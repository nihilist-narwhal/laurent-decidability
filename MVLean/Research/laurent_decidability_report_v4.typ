#set document(
  title: "On the First-Order Theory of F_p((t)): Six-Wave Structural Cartography & Complete Research Report (v4)",
  author: "Prepared for Mariana Vicaría",
)

#set page(
  paper: "us-letter",
  margin: (top: 0.64in, bottom: 0.64in, left: 0.74in, right: 0.74in),
  numbering: "1",
  number-align: center,
  header: context {
    if counter(page).get().first() > 1 [
      #set text(size: 8.2pt, fill: luma(100))
      #smallcaps[On the First-Order Theory of $FF_p ((t))$ --- Six-Wave Report (v4)]
      #h(1fr)
      #smallcaps[November 2026]
      #v(-4pt)
      #line(length: 100%, stroke: 0.4pt + luma(180))
    ]
  },
)

#set text(
  font: "New Computer Modern",
  size: 9.5pt,
  lang: "en",
)

#show math.equation: set text(font: "New Computer Modern Math", size: 9.5pt)
#set par(justify: true, leading: 0.57em, first-line-indent: 0pt, spacing: 0.56em)
#set heading(numbering: "1.1.")

// Mathematical shorthand macros
#let Fp = $FF_p$
#let Fq = $FF_q$
#let F2 = $FF_2$
#let F3 = $FF_3$
#let F4 = $FF_4$
#let F8 = $FF_8$
#let Qp = $QQ_p$
#let Zp = $ZZ_p$
#let Ocal = $cal(O)$
#let Acal = $cal(A)$
#let Ccal = $cal(C)$
#let Hcal = $cal(H)$
#let Ical = $cal(I)$
#let Rcal = $cal(R)$
#let Tcal = $cal(T)$
#let Ucal = $cal(U)$
#let mfrak = $frak(m)$
#let wp = $℘$
#let varpi = $pi.alt$
#let varphi = $phi$
#let perf = $sans("perf")$
#let hahn = $sans("Hahn")$
#let half = $sans("half")$
#let sing = $sans("sing")$
#let IP = $sans("IP")$
#let NIP = $sans("NIP")$
#let TP2 = $sans("TP")_2$
#let LU = $sans("LU")$
#let Coll = $op("Coll")$
#let Stab = $op("Stab")$
#let Rad = $op("Rad")$
#let Ann = $op("Ann")$
#let Aut = $op("Aut")$
#let End = $op("End")$
#let Gal = $op("Gal")$
#let Hom = $op("Hom")$
#let Span = $op("span")$
#let Spec = $op("Spec")$
#let trdeg = $op("trdeg")$
#let ratrk = $op("rat.rk")$
#let res = $op("res")$
#let Th = $op("Th")$
#let RV = $op("RV")$
#let Bal = $op("Bal")$
#let Heis = $op("Heis")$
#let UT = $op("UT")$
#let equivT = $scripts(equiv)_T$
#let leT = $scripts(<=)_T$
#let Lval = $cal(L)_("val")$
#let Lring = $cal(L)_("ring")$
#let Loag = $cal(L)_("oag")$

// Clean clickable citations (always upright, even inside italic theorems)
#let c(k) = link(label("ref-" + k))[#text(style: "normal")[[#k]]]
#let cs(a, b) = [#link(label("ref-" + a))[#text(style: "normal")[[#a]]], #link(label("ref-" + b))[#text(style: "normal")[[#b]]]]
#let cs3(a, b, d) = [#link(label("ref-" + a))[#text(style: "normal")[[#a]]], #link(label("ref-" + b))[#text(style: "normal")[[#b]]], #link(label("ref-" + d))[#text(style: "normal")[[#d]]]]

// Subtle verification badges (non-intrusive for pen-and-paper reading)
#let lv-raw = box[#text(size: 7.5pt, fill: rgb("#2d5a3c"), weight: "regular", style: "normal")[\[#smallcaps[Lean-verified]\]]]
#let pv-raw = box[#text(size: 7.5pt, fill: rgb("#4a5568"), weight: "regular", style: "normal")[\[#smallcaps[paper + comp.]\]]]
#let lv = [#h(0.26em)#lv-raw]
#let pv = [#h(0.26em)#pv-raw]
#let lvt = text(size: 6.7pt, fill: rgb("#2d5a3c"), weight: "regular", style: "normal")[\[#smallcaps[Lean]\]]
#let pvt = text(size: 6.7pt, fill: rgb("#4a5568"), weight: "regular", style: "normal")[\[#smallcaps[paper + comp.]\]]

// Theorem counter reset per section
#let thm-counter = counter("thm")

#show heading.where(level: 1): it => {
  thm-counter.update(0)
  v(0.86em, weak: true)
  block(breakable: false)[
    #set text(size: 11.1pt, weight: "bold")
    #it
    #v(0.10em)
  ]
}

#show heading.where(level: 2): it => {
  v(0.64em, weak: true)
  block(breakable: false)[
    #set text(size: 9.8pt, weight: "bold")
    #it
    #v(0.06em)
  ]
}

// Theorem-like environments (kept intact across page breaks; upright citations preserved)
#let env-box(kind, title: none, tag: none, accent: rgb("#2b4c7e"), bg: rgb("#f7f9fc"), italic: true, breakable: false, body) = {
  thm-counter.step()
  block(
    width: 100%,
    inset: (left: 8pt, right: 7.5pt, top: 4.8pt, bottom: 4.8pt),
    stroke: (left: 2pt + accent),
    fill: bg,
    radius: (right: 2pt),
    breakable: breakable,
    above: 0.54em,
    below: 0.54em,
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
  block(above: 0.20em, below: 0.54em, inset: (left: 7.5pt), breakable: true)[
    #emph[#title.]#h(0.26em)#body
  ]
}
#let caveat(title: "Scope caveat", body) = {
  block(above: 0.16em, below: 0.52em, inset: (left: 7.5pt), breakable: true)[
    #emph[#title.]#h(0.26em)#text(fill: luma(45))[#body]
  ]
}
#let remark(title: "Remark", breakable: false, body) = {
  block(
    width: 100%,
    inset: (x: 8.5pt, y: 5.2pt),
    stroke: (left: 2pt + rgb("#3b6064")),
    fill: rgb("#f5f9f9"),
    radius: (right: 2pt),
    breakable: breakable,
    above: 0.48em,
    below: 0.52em,
  )[
    *#title.* #body
  ]
}
#let openq(label-str, title, body) = {
  block(
    width: 100%,
    inset: (x: 8.5pt, y: 5.2pt),
    stroke: 0.7pt + rgb("#b07d2b"),
    fill: rgb("#fffcf5"),
    radius: 3pt,
    breakable: false,
    above: 0.50em,
    below: 0.50em,
  )[
    #text(weight: "bold", fill: rgb("#7c5310"))[#label-str --- #title.] #body
  ]
}

// ==================== TITLE BLOCK ====================
#align(center)[
  #text(size: 13.2pt, weight: "bold")[
    On the First-Order Theory of $Fp((t))$:\
    Six-Wave Structural Cartography & Complete Research Report (v4)
  ]
  #v(0.14em)
  #text(size: 9.0pt, style: "italic", fill: luma(60))[
    Multivariable All-Length Witt & Zero-Gap Heisenberg QE Over $L$, $R_1$ Anti-Hahn Cartography,\
    Unconditional $exists forall_(d <= 3)$ Transfer, and the Complete Sealed Negative Kill Suite
  ]
  #v(0.16em)
  #text(size: 8.6pt)[
    Self-Contained Pen-and-Paper Synthesis for Mariana Vicaría #h(0.7em)$dot.c$#h(0.7em) 29 November 2026
  ]
]

#v(0.14em)

// ==================== EXECUTIVE SCORECARD ====================
#block(
  width: 100%,
  inset: (x: 8.5pt, y: 4.5pt),
  stroke: 0.7pt + rgb("#2b4c7e"),
  fill: rgb("#f7f9fc"),
  radius: 2.5pt,
  breakable: false,
)[
  #set text(size: 8.85pt)
  #set par(leading: 0.50em, spacing: 0.36em)
  *Honest Calibration & Six-Wave Synthesis.*
  Neither $Th(Fp((t)))$ nor $Th(R_1)$ (equivalently $Th(Fp((t))^(perf, and))$, $Th(Qp(p^(1\/p^oo)))$, and $Th(Qp(zeta_(p^oo)))$) has been proved decidable or undecidable; both overarching problems remain open. Across six coordinated positive/negative waves, however, *twenty independently axiom-audited Lean modules* ($77,441$ total lines; Wave 6 adds $25,057$ lines and $346\/346$ audited public declarations depending solely on standard Lean axioms `[propext, Classical.choice, Quot.sound]`, paired with $21\/21$ exact Python stress-test probes) seal almost every open Wave-5 caveat and sharpen both problems to razor-thin walls:
  #v(0.12em)
  #align(center)[
    #block(width: 98%, inset: (x: 6.5pt, y: 3.2pt), fill: white, stroke: 0.5pt + rgb("#b8c8dc"), radius: 2pt)[
      #emph[Over perfect $L$, every multivariable all-length Witt system $W_n$ ($n >= 1$) on open polydisks and every general $(f_1, f_2, f_3)$ or Regime-I simultaneous 2-curve Heisenberg system obeys an exact coset or zero-gap dichotomy; inside truncated $R_1$, Nottingham Swan-conductor rigidity, sharp $k$-fold density, a 4-tier $omega$-Hahn hierarchy, and mutual embeddings $R_1 arrow.r.hook R_half arrow.r.hook R_1$ pinpoint the Tier 1 vs. Tier 2 fork; and over imperfect $Fp((t))$, unconditional parameterized $Fp(t)^h scripts(prec)_(exists forall_(d <= 3))^(Lval(t)) Fp((t))$, the Compactness--Krasner $exists forall exists$ Barrier, and complete closure of all $S_4$/cross-coupled/depth-$D$/collision-zone/moving-depth Heisenberg attacks converge onto one wall: dimension-$>= 4$ local uniformization vs. unbounded-pole or non-Krasner-open $exists forall exists$ coding.]
    ]
  ]
  #v(0.10em)
  #set text(size: 8.4pt)
  *Convention:* We use *additive valuations $v$* throughout ($v(t) = 1$, $Ocal = \{v >= 0\}$, $mfrak = \{v > 0\}$, $v(a) <= v(b) <==> b in a Ocal$, open ball $B^circle.small (x_0, r) = \{v(x - x_0) > r\}$, closed ball $overline(B)(x_0, r) = \{v(x - x_0) >= r\}$; when citing Lean modules in multiplicative convention $v_("mul")$, we translate explicitly). Tags #lv-raw mark independently axiom-audited machine proofs; tags #pv-raw mark pen-and-paper/cited proofs and exact computational probes.
]

#v(0.14em)

// Complete 20-module scorecard across Waves 1-6
#align(center)[
  #block(breakable: false)[
    #set text(size: 7.05pt)
    #set par(justify: false, leading: 0.44em)
    #table(
      columns: (2.7em, 6.2em, 1fr, auto),
      inset: (x: 3.5pt, y: 1.55pt),
      stroke: 0.35pt + luma(175),
      fill: (x, y) => if y == 0 { luma(236) } else if y >= 17 { rgb("#f0f6f2") } else if calc.odd(y) { none } else { luma(249) },
      align: (center, center, left, center),
      [*Wave*], [*Module / Pod*], [*Headline Result (Complete 20-Module Six-Wave Cartography --- 77,441 Lean Lines)*], [*Status*],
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
      [W6], [Pod 1 ($R_1$)], [Top-end $beta$-rigidity & Swan threshold $m <= p^N$; sharp $k$-fold density ($r < 1 - V_max$); 4-tier $omega$-Hahn & 3-way $exists forall$ sep.; $R_1 arrow.r.hook R_half arrow.r.hook R_1$], [#smallcaps[Lean] + #smallcaps[paper]],
      [W6], [Pod 2 ($L$)], [Zero-gap general $(f_1, f_2, f_3)$ dichotomy & odd-$p$ quadratic resonance; 2 simultaneous nonlinear curves; *multivariable all-length $W_n$ polydisks* vs. $F2((t))$], [#smallcaps[Lean] + #smallcaps[comp.]],
      [W6], [Pod 3 (Kill)], [Exact $k = 3$ $S_4$ stabilizer transition & universal $K^(p^(k-2))$ law; 5-eq cross-coupled on $K^(p^(11))$; depth-$D$ $UT_(D+1)$ on $K^(p^(2D+3))$; all 4 escape hatches killed], [#smallcaps[Lean] + #smallcaps[comp.]],
      [W6], [Pod 4 (LU)], [Uniform all-$p$ $Ocal_v$-def; $d = 1$ LU transfer in Lean & unconditional $Fp(t)^h scripts(prec)_(exists forall_(d <= 3))^(Lval(t)) Fp((t))$; Christol collapse; *Compactness--Krasner $exists forall exists$ Barrier*], [#smallcaps[Lean] + #smallcaps[paper]],
    )
  ]
]

// ==================== SECTION 1 ====================
= Perfectoid & Perfect Rank-1 Fields $(L, v)$: Multivariable All-Length Witt & Complete Heisenberg QE (Waves 1, 3, 5, 6)

Let $K = Fp((t))$, $H = Fp(t)^h$, $P = K^perf$, $H^perf = Fp(t)^(h,perf)$, $L = hat(P)$, and $R_1 = Ocal_L \/ t Ocal_L = Fp[t^(1\/p^oo)] \/ (t)$. By Jahnke--Kartas #c("JK25") (§§4.4--5.1) and Kartas #c("Kar24") (Thm. A), the entire mixed- and equal-characteristic perfectoid decidability program collapses to the single countable chain ring $R_1$ via the *Six-Way Turing Equivalence*:
$ Th_(Lval)(Qp(p^(1\/p^oo))) equivT Th_(Lval)(Qp(zeta_(p^oo))) equivT Th_(Lval(t))(H^perf) equivT Th_(Lval(t))(P) equivT Th_(Lval(t))(L) equivT Th_(Lring)(R_1). $
Moreover, $R_1$ is strictly separated from its decidable tame twin $R_hahn = Ocal_(Fp((t^(ZZ[1\/p])))) \/ t Ocal$ (Kuhlmann #c("Kuh16")) already at the parameter-free $exists forall$ level by $Theta'_("AS") equiv exists alpha, forall z, (alpha^p = 0 and z^p - alpha^(p-1) z != 1)$ #lv (witnessed by $alpha = t^(1\/p)$ in $R_1$, false in $R_hahn$). Waves 1, 3, 5, and 6 (Pod 2) now close Frontier B across both multivariable all-length abelian Witt systems and general non-abelian Heisenberg systems over perfect rank-$1$ fields $(L, v)$.

== Flagship Univariate & Multivariable All-Length $W_n$ ($n >= 1$) Open-Polydisk Theorem

Let $(L, v)$ be *any* perfect characteristic-$p$ field with a nontrivial rank-$1$ additive valuation satisfying $mfrak_L subset.eq wp_1 (L)$ (*zero completeness assumption*---simultaneously covering $P$, $L = hat(P)$, and maximal Hahn fields). For every finite length $n >= 1$, let $W_n (R)$ denote the ring of $p$-typical length-$n$ truncated Witt vectors with Frobenius $F$, Verschiebung $V$, truncation $op("trunc")_k : W_n -> W_k$, and Artin--Schreier--Witt operator $wp_n = F - op("id")$, writing $x scripts(equiv)_n y$ for $x - y in wp_n (W_n (L))$. Then $W_n (L)\/wp_n (W_n (L))$ is a $ZZ\/p^n ZZ$-module fitting into exact sequences $0 -> W_(n-1) (L)\/wp_(n-1) -> W_n (L)\/wp_n -> L\/wp_1 -> 0$ with $p^k dot.c [x]_n = [V^k (op("trunc")_(n-k) (x))]_n$ and $mfrak_L^n subset.eq wp_n (W_n (L))$.

For any $m$-tuple of $k$-variable polynomial Witt vectors $W_1, dots, W_m in W_n (L[X_1, dots, X_k])$ and any open polydisk $B^circle.small (bold(x)_0, bold(r)) = \{bold(x) in L^k : forall j, med v(x_j - x_(0,j)) > r_j\}$ ($bold(r) in RR^k$ of *arbitrary signs*---pure negative, mixed $r_1 > 0 > r_2$, boundary $r_1 = 0 > r_2$, or positive!), iteratively Artin--Schreier-reducing coordinates $0, 1, dots, n-1$ yields a canonical reduced polynomial Witt vector; a combination $c in (ZZ\/p^n ZZ)^m$ lies in the *$W_n$-collapsed submodule* $V^((n))(bold(x)_0, bold(r)) <= (ZZ\/p^n ZZ)^m$ iff every reduced coordinate of $sum c_i W_i (bold(x)_0 + bold(delta))$ collapses into $mfrak_L$ on $B^circle.small (bold(0), bold(r))$. Wave 6 (Pod 2) resolves the make-or-break multivariable polydisk question decisively in the positive---lifting Wave 5's univariate all-length theorem verbatim to *arbitrary $k >= 1$ variables and all radius regimes*:

#theorem(title: "Exact Multivariable All-Length " + $W_n$ + " Open-Polydisk Images Over Perfect " + $L$, tag: lv)[
  For every prime $p$, every finite Witt length $n >= 1$, every $k, m >= 0$, every $m$-tuple $W_1, dots, W_m in W_n (L[X_1, dots, X_k])$, every center $bold(x)_0 in L^k$, and every radius vector $bold(r) in RR^k$:
  + *Exact $ZZ\/p^n ZZ$-Submodule Coset Image (All $k, n >= 1$, All Radius Signs):* The joint image of $(W_1, dots, W_m)$ on $B^circle.small (bold(x)_0, bold(r))$ in $(W_n (L)\/wp_n (W_n (L)))^m$ is *precisely* the single coset cut out by $V^((n))(bold(x)_0, bold(r)) <= (ZZ\/p^n ZZ)^m$:
    $ (exists bold(x) in B^circle.small (bold(x)_0, bold(r)), med forall i, med W_i (bold(x)) scripts(equiv)_n xi_i) <==> forall c in V^((n))(bold(x)_0, bold(r)), med sum_(i=1)^m c_i [W_i (bold(x)_0)]_n = sum_(i=1)^m c_i [xi_i]_n. $
    In particular, multivariable $W_1$ and all-length $W_n$ on open polydisks *never* birth a non-affine or $IP$ image over perfect $L$: e.g. for $(X, Y, X Y)$ on $B^circle.small ((0, 0), (r_1, r_2))$ with $r_2 < 0$ and $r_1 + r_2 < 0$, the image is all of $(L\/wp)^3$ when $r_1 < 0$ and $\{[0]\} times (L\/wp)^2$ when $r_1 >= 0$.
  + *Monotone Shifted Critical Radii & Single-Row $(n+1)$-Way Trichotomy ($k = 1$):* For a single univariate row $w in W_n (L[X])$, there exist monotone critical radii $rho_0 <= rho_1 <= dots <= rho_(n-1)$ partitioning $(w, x_0, r)$ into a unique regime $j in \{0, 1, dots, n\}$ with exact image $[w(x_0)]_n + V^j (W_(n-j) (L)\/wp_(n-j))$. At $n = 2$ for $(a_0 + a_1 X, 0)$ with $v(a_0) < 0$, the carry $-S_1 (a_0, a_1 X)$ strictly shifts $rho_1 = -v(a_1) + (p-1)(-v(a_0)) > rho_0 = -v(a_1)$.
  + *Full Mixed Positive/Negative Boolean Decidability:* Whenever $L\/wp_1 (L)$ is infinite (sharp: false over maximal Hahn fields where $|L\/wp_1 (L)| = p$), *B. H. Neumann's Lemma* #c("Neu54") implies that any finite conjunction of positive $W_n$-equations and negated $W_n$-inequalities on $B^circle.small (bold(x)_0, bold(r))$ is solvable iff the positive system is solvable and no single negated clause holds identically on its coset.
]

#idea[
  Univariately ($k = 1$, Wave 5), four engines eliminate manual higher-carry formulas: *subring functoriality* of $W_n$ on the ball-bounded polynomial subring $\{f in L[X] : forall j, med v(f_j) + j r >= 0\}$, *Smith Normal Form* over $ZZ\/p^n ZZ$, *mixed-length strong induction* bridging length-$k$ demotions to length-$2$ *Affine-Slope Automatic Demotion*, and *top-Verschiebung shifts* $V^(n-1)(L\/wp_1)$. To lift to arbitrary $k >= 1$ variables with *zero carry-tracking* (Wave 6), construct recursive monomial-curve weights $w_i in NN_(> 0)$ via $S := D sum_(j < i) w_j$, $w_i := p^(S+1) (p (D S + 1) + 1)$, proving airtight weight-scaling uniqueness: $p^e sum d_1 (i) w_i = sum d_2 (i) w_i ==> d_2 = p^e d_1$ on $\{0, dots, D\}^k$. Pulling back along $varphi : X_i |-> a_i T^(w_i)$ ($r_i < v(a_i) < r_i + epsilon_a$) maps the polydisk ball-subring uniformly into $Ocal_(L[T], 0)$ regardless of radius signs while preserving non-collapse of the first active coordinate of every $c in.not V^((n))$; splitting via $I + V^(i_0)(T)$ transfers directly to the univariate $k = 1$ theorem on $B^circle.small (0, 0)$!
]

#counterexample(title: "Sharp Imperfect Failures: Univariate " + $W_1, W_2$ + " & Multivariable " + $F2((t))$ + " Bilinear Hyperquadric", tag: lv)[
  Perfection is strictly indispensable at every level:
  + *Univariate $W_1$ ($F3((t))$):* $(X, X^2)$ on $B^circle.small (t^(-2), -2)$ cuts out the non-affine quadratic hypersurface $psi_(-2)(beta) = psi_(-1)(alpha)^2 + 2 alpha_0 mod 3$ (and $(t^(-5) X, t^(-7) X^3)$ on $B^circle.small (t, 1)$ over $F2((t))$ has truncated image size $12$, not a power of $2$ #pv).
  + *Univariate $W_2$ ($F2((t))$, already at $m = 1$ linear!):* For $(t^(-2) X, 0)$ on $mfrak$, the $W_1$-image hits all poles $t^(-1)$, yet the fiber over $pi_1 = 0$ in $W_2 (F2((t)))\/wp_2$ collapses to $0$: $[(0, 1)]_2$ is *never hit* (whereas over perfect $L$, $x = t + t^(3\/2)$ hits a nontrivial $V$-class).
  + *Multivariable $W_1$ Bilinear Hyperquadric Contrast ($F2((t))$ vs. Perfect $L$):* Over *imperfect* $K_2 = F2((t))$, the $2$-variable system $(t^(-2) X, t^(-2) Y, t^(-3) X Y)$ on $mfrak_(K_2) times mfrak_(K_2)$ cuts out the *exact non-affine, $IP$ bilinear hyperquadric*
    $ (exists x, y in mfrak_(K_2), med t^(-2) x scripts(equiv)_wp a t^(-1) and t^(-2) y scripts(equiv)_wp b t^(-1) and t^(-3) x y scripts(equiv)_wp c t^(-1)) <==> c = a dot.c b wide (a, b, c in F2), $
    missing the affine combination $(t^(-1), t^(-1), 0)$. Over *any* perfect rank-$1$ char-$2$ $(L, v)$ with $mfrak_L subset.eq wp(L)$, the *exact same* system $(pi^(-2) X, pi^(-2) Y, pi^(-3) X Y)$ on $mfrak_L times mfrak_L$ surjects onto *all of $(L\/wp(L))^3$* (explicitly in $F2((t))^perf$, $x = y = t^(7\/4) in mfrak_L$ hits $([t^(-1)], [t^(-1)], [0])$ since $t^(-2) t^(7\/4) = t^(-1\/4) scripts(equiv)_wp t^(-1)$ and $t^(-3) t^(7\/2) = t^(1\/2) in mfrak_L subset.eq wp(L)$).
]

== Complete Zero-Gap Heisenberg Dichotomy & Two Simultaneous Nonlinear Curves Over Perfect $(L, v)$

Stepping past abelian $W_n$ to the non-abelian wild #box[pro-$p$] Heisenberg system on an open ball $B^circle.small (x_0, r) subset.eq L$,
$ wp(z_1) = f_1 (x) - alpha, wide wp(z_(2,i)) = z_1 f_(2,i) (x) + f_(3,i) (x) - beta_i wide (1 <= i <= m), $
Wave 5 identified three clean breaks of single-affine QE alongside positive Chord--Newton surjectivity for $f_3 = 0$. Wave 6 (Pod 2) now uncovers a *brand-new odd-prime quadratic $Z_1$-resonance obstruction*, seals Wave 5's general-$(f_1, f_2, f_3)$ caveat into an exact *zero-gap dichotomy*, and proves *two simultaneous uncollapsed nonlinear Artin--Schreier curves* surject jointly onto $(L\/wp(L))^2$:

#counterexample(title: "Four Clean Breaks of Single-Affine / Unconditional Surjectivity Over Perfect " + $L$, tag: lv)[
  Over any perfect rank-$1$ char-$p$ valued field $(L, v)$ with nontrivial valuation and $mfrak_L subset.eq wp(L)$:
  + *Joint $(alpha, beta)$ Non-Affineness:* Even for linear $(X, pi^(-1) X, 0)$ on $B^circle.small (0, v(pi))$ ($v(pi) > 0$), the joint $(alpha, beta)$-locus breaks $3$-point affineness and fails to descend to $(L\/wp(L))^2$. For uncollapsed $f_1 (X) = X^d$ ($d >= 2, p divides.not d, r < 0$), $wp(z_1) = x^d - alpha, med wp(z_2) = z_1 (x - x^p) - x^(d+p) - beta$ jumps from $\{[0]\}$ at $alpha = 0$ to *all of $L\/wp(L)$* at $alpha = 1$.
  + *Fixed-$alpha$ Open-Ball Multi-Row $p$-Line Union ($m = 2$, all $p >= 2$):* On $B^circle.small (0, v(pi)\/2)$ at $alpha = 0$, $wp(z_1) = x^2, med wp(z_(2,1)) = z_1 (pi^(-1) x) - beta_1, med wp(z_(2,2)) = pi^(-1) x - beta_2$ cuts out the non-affine $p$-line union $union.big_(k in Fp) \{(k gamma, gamma)\}$.
  + *Exact Critical Boundary $r = rho(X^2) = 0$ (odd $p >= 3$, residue field $Fp$, $alpha = 1$):* For $wp(z_1) = x^2 - 1, med wp(z_(2,1)) = z_1 - beta_1, med wp(z_(2,2)) = z_1 x - beta_2$, $B^circle.small (0, 0)$ is empty while $overline(B)(0, 0)$ cuts out the non-affine $2$-line union $\{(k, plus.minus k)\}$ of size $2p - 1$.
  + *Odd-Prime Quadratic $Z_1$-Resonance Collapse ($p >= 3$, Wave 6 Discovery):* For every *odd* prime $p >= 3$, every uncollapsed $f_1$ with minimal non-$p$-divisible Newton edge at $r$, every $alpha in L$, and every $c in Fp^times$, setting
    $ f_2 := 2 c (f_1 - alpha), wide f_3 := c (f_1 - alpha)^2 $
    yields a *strictly uncollapsed, supercritical* system whose Row-2 image collapses identically to the *singleton $\{[0]\}$* via the exact identity $wp(c z_1^2) = 2 c z_1 wp(z_1) + c wp(z_1)^2$! (In sharp contrast, at $p = 2$, $2 = 0$ kills this resonance and a cubic rescue forces full surjectivity.)
]

#theorem(title: "Complete Zero-Gap Heisenberg Dichotomy & Two Simultaneous Nonlinear AS Curves Over Perfect " + $L$, tag: lv)[
  Over any perfect rank-$1$ char-$p$ valued field $(L, v)$ with nontrivial valuation and $mfrak_L subset.eq wp(L)$:
  + *Collapsed-$f_2$ Complete $z_1$-Elimination (All $m >= 1$, Zero Hensel-Root Assumption):* For arbitrary $f_1$ (collapsed or uncollapsed) and any $m >= 1$ coupled rows whose $f_(2,i)$ are $W_1$-collapsed on $B^circle.small (x_0, r)$ with $f_(2,i)(x_0) in wp(L)$, iterated Leibniz peeling $wp(gamma_i z_1) = gamma_i^p wp(z_1) + z_1 wp(gamma_i)$ and shrinking-ball stabilization eliminate $z_1$ identically into an explicit $(m+1)$-row abelian $W_1$ system on $B^circle.small (x_0, r^*)$, yielding an *exact affine $Fp$-subspace* image (capturing both Wave 5's positive-valuation $f_(2,i)$ theorem and Wave 5's singleton caveat $f_2 = c - c^p, f_3 = -c^p f_1 |-> \{[-c^p alpha]\}$). For collapsed $f_1$ and arbitrary $m >= 1$ rows at fixed $alpha$, the image is empty or an exact union of $<= p$ affine subspaces (tight by Counterexample 1.3(2)).
  + *Complete Zero-Gap Dichotomy for General $(f_1, f_2, f_3)$ (under simple-root Henselianity of $Ocal_L$):* For *all* primes $p >= 2$, *all* uncollapsed $f_1 in L[X]$ on $B^circle.small (x_0, r)$, *arbitrary* $f_2, f_3 in L[X]$, and *every* $alpha in L$, the Row-2 image in $L\/wp(L)$ is *either an exact singleton $\{[beta_0]\}$ or all of $L\/wp(L)$*:
    - *Full surjectivity* holds whenever $f_2 in.not Fp f_1 + Coll(r)$, or $f_2 in Coll(r)$ with $f_2 (x_0) in.not wp(L)$, or $p = 2$ with $f_2 - f_1 in Coll(r)$ (char-$2$ *cubic rescue*: $z_1 (wp(z_1) + c_"shift") equiv A^3 + C_"lin" A + "const" mod wp$);
    - *Singleton collapse* occurs *only* when (after shifting $z'_2 = z_2 - (c\/2) z_1^2$ for odd $p >= 3$ if $f_2 in c f_1 + Coll(r)$) the reduced $f_(2,"new")(x_0) in wp(L)$ and the Leibniz-eliminated Row 2 lies in $Fp f_1 + Coll(r^*)$ (at the stabilized radius $r^* > r$).
  + *Two Simultaneous Uncollapsed Nonlinear Artin--Schreier Curves (under simple-root Henselianity of $Ocal_L$):* Consider $wp(z_1) = f_1 (x) - alpha_1, med wp(z_2) = g_1 (x) - alpha_2, med z_1 h_1 (x) scripts(equiv)_wp beta_1, med z_2 h_2 (x) scripts(equiv)_wp beta_2$ on $B^circle.small (x_0, r)$ where $f_1 (x_0 + Z), g_1 (x_0 + Z)$ have minimal non-$p$-divisible Newton edges $d_1, d_2 >= 1$ ($p divides.not d_1, d_2$, arbitrary non-power leading coefficients) of Gauss valuations $mu_1 (r), mu_2 (r) < 0$:
    - *Regime I --- All distinct degrees & unit multipliers (arbitrarily deep $alpha_1, alpha_2, beta_1, beta_2$):* Whenever $d_1 != d_2$ and $h_1 = c_1, h_2 = c_2 in Ocal_L^times$, the system surjects jointly onto *all of $(L\/wp(L))^2$* for every $(alpha_1, alpha_2, beta_1, beta_2) in L^4$ (via constant-multiplier Freeze-and-Solve for $mu_1 (r)\/p + v(c_1) < 0$, $mu_2 (r) - mu_1 (r) + max(0, -v(c_1)) < 0$, and $(mu_2 (r) - mu_1 (r) + max(0, -v(c_1)))\/p + v(c_2) < 0$).
    - *Regime I --- General nonconstant multipliers $h_1, h_2 in L[X]$:* Whenever $h_1, h_2$ have Gauss valuations $nu_1 (r), nu_2 (r)$ satisfying $mu_1 (r)\/p + nu_1 (r) < 0$, $mu_2 (r) - mu_1 (r) + max(0, -nu_1 (r)) < 0$, $nu_2 (r) < 0$, and $alpha_1, alpha_2$ are shallow ($v(alpha_1 - f_1 (x_0)) > mu_1 (r)$, $v(alpha_2 - g_1 (x_0)) > mu_2 (r)$), the system surjects jointly onto *all of $(L\/wp(L))^2$* for all $beta_1, beta_2 in L$. (Recall also Wave 5's nonlinear curve + independent $W_1$ row surjectivity #lv.)
    - *Regime II (consecutive degrees with non-ordered Gauss valuations, e.g. $p = 5, f_1 = X^2, g_1 = X^3, h_1 = h_2 = X$):* Verified computationally via strict linear-coeff valuation separation ($-4\/25$ vs. $-29\/25$, gap $+1 > 0$) #pv.
]

#idea[
  In (2), Bézout's identity $p e = 1 + m d$ avoids $d$-th root extraction while algebraic *Chord--Newton iteration* approximates the curve on a shell $r_0 in (r, r + epsilon)$ avoiding finitely many slope-tie radii; applying the $Fp$-sheet shift $z_1 |-> z_1 + 1$ takes the difference of two sheet polynomials $Q_1 - Q_0 = tilde(f)_2 (x_0 + Z_K (delta))$, cancelling arbitrary $f_3$ completely! In (3), Step 1 uses exact-shell Chord--Newton coupled with the auxiliary $W_1$ row $g_1$ to construct a basepoint $(x_*, z_(1,*), z_(2,*))$; Step 2 recenters on $B^circle.small (x_*, rho_*)$, where Hensel *freezes* Curve 1 and Row 1 identically mod $wp(L)$ while $G_2 (x) = g_1 (x) - g_1 (x_*)$ becomes strictly *linear-dominant*, allowing (2)'s dichotomy to finish Curve 2 (ruling out the subtle $h_2 (x_*) in wp(L)$ singleton branch on a sub-ball $B^circle.small (x_*, rho_"small")$).
]

#caveat[
  All Wave-5 Frontier-B caveats are now sealed (general $(f_1, f_2, f_3)$, multivariable all-length $W_n$ polydisks, and Regime-I simultaneous 2-curve systems are Lean-verified; Regime-II equal/consecutive-degree nonconstant multipliers are verified #pv). The next higher-dimensional frontier over perfect $L$ is multi-row ($m >= 2$) uncollapsed coupled Heisenberg systems and non-polydisk algebraic varieties.
]

// ==================== SECTION 2 ====================
= Truncated Ring $R_1$: Explicit $IP\/TP2$ Wildness, Arithmetic Collapse, & Anti-Hahn Cartography (Waves 3--6)

To attack $Th_(Lring)(R_1)$ (and hence all six theories in §1) directly against its decidable tame twin $R_hahn$ #c("Kuh16"), Waves 3--6 mapped the complete hierarchy of single-row, coupled, higher-degree Moore, multi-parameter Heisenberg, depth-$d$, Nottingham automorphism, $k$-fold density, $forall$-stabilizer, and intermediate $omega$-Hahn structures inside $R_1 = Fp[t^(1\/p^oo)] \/ (t)$. Write $Acal_beta (z) := z^p - beta z mod t$, $beta := t^(1 - 1\/p)$, $H := op("im")(Acal_beta)$, and $H_x := \{w in R_1 : x w in H\}$.

== Six-Regime Single-Row Law, Subcritical Coupled Survival, & Degree-$4$ Moore Wall

#theorem(title: "Six-Regime Law, Subcritical Coupled Survival, & Higher-Degree Moore Wall in " + $R_1$, tag: lv)[
  + *Complete 6-Regime Single-Row Classification:* Writing nonzero $beta_0 = u_0 t^alpha tilde(u)$ ($u_0 in Fp^times$, $tilde(u) in 1 + mfrak_(R_1)$) and removing $tilde(u)$ via Hensel $(p-1)$-th roots, set $B := alpha\/(p-1)$, $E := p B$:
    - *Zero ($beta_0 = 0$) & Supercritical ($alpha > 1 - 1\/p$):* Surjective ($dim = 0$) in both $R_1$ and $R_hahn$.
    - *Unit ($alpha = 0$):* Identical codimension $<= 1$ in both ($tilde(c)_0 = 0$ if $u_0 = 1$).
    - *Critical ($alpha = 1 - 1\/p$), Subcritical non-$ZZ[1\/p]$ ($B in.not ZZ[1\/p]$), and Subcritical $ZZ[1\/p]$ ($0 < B < 1\/p$):* $dim_(Fp)(R_hahn \/ Acal_(beta_0)) <= 1$, whereas $dim_(Fp)(R_1 \/ Acal_(beta_0)) = oo$, cut out precisely by twisted ray invariants $Psi_(u_0, delta_0)^((E))(tilde(c)) = sum_(k >= 0) u_0^(-k) tilde(c)_(E - delta_0\/p^k) = 0$ ($delta_0 in (B, E]$) plus $tilde(c)_E = 0$ when $E < 1, u_0 = 1$. Across the critical shell $v(varpi) = 1\/p$, $(exists z in R_1, med z^p - varpi^(p-1) z equiv 1 mod t) <==> varpi^(-1) in wp(L) + Ocal_L$, and $Theta''_("AS") equiv exists b, forall z, (b^p = 0 and z^p - b z != 1)$ separates $R_1$ from $R_hahn$.
  + *Positive Survival of Coupled Valuation-Bounded AS in $R_1$:* For any fixed subcritical $0 < v(varpi_i) < 1\/p$ and integral polynomials $g_1, dots, g_m in Ocal_L [X]$, the transfer $z^p - varpi_i^(p-1) z equiv g_i (x) - c_i mod t <==> varpi_i^(-p)(g_i (x) - c_i) in wp(L)$ transports Theorem 1.1 verbatim into $R_1$: on every open ball in $Ocal_L$, the joint image is an *exact affine $Fp$-subspace* (and on all of $R_1$ a union of $<= p$ affine subspaces, decidable for Boolean combinations via B. H. Neumann #c("Neu54")).
  + *Higher-Degree Moore Wall:* Every degree-$p^n$ Moore polynomial $z^(p^n) + sum_(k < n) beta_k z^(p^k) equiv c mod t$ is unconditionally surjective on $R_1$ once $v(beta_k) > 1 - p^(-(n-k))$. At the irreducible double-critical degree-$4$ equation $z^4 + t^(1\/2) z^2 + t^(3\/4) z equiv c mod t$ over $F2$, solvability in $R_1$ is governed by a *3-periodic $F4$-valued ray invariant* ($S_0 = S_1 = S_2$, codimension $2$ per ray), while $c = 1$ fails in $R_1$ yet admits the explicit Fibonacci Hahn root $sum_(k >= 2, thin k equiv.not 1 mod 3) t^(1\/4 - 2^(-k))$ in $R_hahn$.
]

== All-Prime Phase Boundary, Explicit $IP$ & $TP2$ in $R_1$ and Completed Perfectoid Fields, & Depth-$3$ Massey Wall

#theorem(title: "All-Prime 3-Parameter Phase Boundary, Explicit " + $IP$ + " & " + $TP2$ + ", & Depth-3 Massey Separation", tag: lv)[
  For every prime $p$ and all $B, B_1, B_2 in (0, 1\/p] inter ZZ[1\/p]$:
  + *Exact Kernel & Universal 3-Parameter Phase Boundary:* $ker(Acal_(t^((p-1)B))) = Fp t^B + mfrak_(R_1)^(1 - (p-1)B)$. The $2$-step nested system $Acal_(t^((p-1)B_1)) (z_1) equiv c_1, med Acal_(t^((p-1)B_2)) (z_2) equiv z_1 c_2 mod t$ has a sharp phase boundary at $gamma_"crit" (B_1, B_2) := (p - 1) B_1 + p B_2 - 1$: shallow ($v(c_2) < gamma_"crit"$) collapses unconditionally to full solvability; deep ($v(c_2) > gamma_"crit"$, or $>=$ when $p B_2 = 1$) reduces to a finite $Fp$-coset with an all-prime Massey obstruction ($B_1 = 1\/p^2, B_2 = 1\/p, gamma = (p-1)\/p^2$) separating $R_1$ from $R_hahn$.
  + *Explicit Parameter-Free All-Prime $IP$ and $TP2$ in $R_1$:* For $phi_(IP)(c_1; b, c_2) equiv exists z_1, z_2, med (Acal_b (z_1) = c_1 and Acal_b (z_2) = z_1 c_2)$ and $phi_(TP2)(c_1; b, c_2, d) equiv exists z_1, z_2, med (Acal_b (z_1) = c_1 and Acal_b (z_2) = z_1 c_2 - d)$ at $b = beta$:
    - *$IP$:* For every $N in NN$, $c_1 (0), dots, c_1 (N-1) in R_1$ are shattered across all $2^N$ subsets $S$ by single deep parameters $c_2 (S) in R_1$;
    - *$TP2$:* There exist $c_2 (r), d(r, s) in R_1$ with every row $2$-inconsistent and every finite path realized by a single $c_1 in R_1$ (whereas in $R_hahn$, $c_1 = 0$ solves the entire infinite array).
  + *All-Prime Depth-$3$ Massey Separation:* For $c_1 = 1 - t^(1-1\/p)$ and $c_2 = c_3 = t^(1-1\/p) - t^(1-1\/p^2)$, Rows 1--2 are solvable in $R_1$, yet no depth-$3$ solution $(z_1, z_2, z_3) in R_1^3$ exists (while a solution exists in $R_hahn^3$).
]

#remark(title: [Why Completed Perfectoid Fields Inherit Explicit #IP and #TP2])[
  Because $t Ocal_P$ is an open ideal in the rank-$1$ $t$-adic topology on $P = Fp((t))^perf$, Cauchy completion leaves the quotient unchanged: $Ocal_(hat(P)) \/ t Ocal_(hat(P)) tilde.equiv R_1$ (matching $P prec hat(P)$ by Jahnke--Kartas #c("JK25") Cor. 5.2.2(i)). Thus *every structure in the Six-Way Turing Equivalence---including completed $L = Fp((t))^(perf, and)$ and $Qp(p^(1\/p^oo))^and$---inherits explicit all-prime $IP$ and $TP2$ from Theorem 2.2(2)*. Only spherically complete $Fp((t^(ZZ[1\/p])))$ dissolves them.
]

== Nottingham Swan-Conductor Rigidity, Complete Pheidas Collapse, & Sharp $k$-Fold Density (Waves 5--6)

Waves 5 and 6 (Pod 1, Targets 1A--1B) completely seal off Pheidas $A = p^k B$ encodings inside $R_1$ and map out the *exact* rigidity vs. mobility dictionary under the Nottingham group $N(Fp) <= Aut_op("ring")(R_1)$:

#theorem(title: "Nottingham Automorphisms, Arbitrary-Depth Washout, Density, & " + $forall$ + "-Stabilizers in " + $R_1$, tag: lv)[
  Set $E(c_1, c_2) equiv exists z_1, z_2 in R_1, med (Acal_beta (z_1) = c_1 and Acal_beta (z_2) = z_1 c_2)$:
  + *Nottingham Automorphisms & All-Quantifier Kill of Pure Monomials:* Every $F(t) = t + sum_(j >= 2) F(j) t^j in Fp[[t]]$ induces a bijective ring automorphism $sigma_F in Aut_op("ring")(R_1)$ preserving exact leading valuations (whereas naive fractional twists like $1 + t^(1\/4)$ at $p = 2$ are *not* surjective on $R_1$, as compositional inverses accumulate at $1\/3 < 1$ inside $R_hahn without R_1$). Any finite parameter tuple $overline(a) in R_1^r$ lies in $Fp[t^(1\/p^N)]\/(t)$, fixed pointwise by $G_N = \{t dot.c g(t^(p^N)) : g(0) = 1\}$, yet every $x$ of leading exponent $1\/p^(N+k)$ has orbit size $|G_N dot.c x| >= p^(p^k - 1)$; hence *no first-order formula of any quantifier rank can define the pure monomials $\{c t^q\}$ or any bounded valuation cross-section in $R_1$*.
  + *Arbitrary Depth-$d$ Linear & Cross-Coupled Depth-$3$ Washout:* For every $p, d in NN$, $a in [0, 1\/p) inter ZZ[1\/p]$, and deep unit-twisted $c_i = t^(1-1\/p) u_i$ ($u_i in R_1^times$), both linear depth-$d$ chains and cross-coupled depth-$3$ chains ($Acal_beta (z_2) = z_1 c_2, med Acal_beta (z_3) = z_1 z_2 c_3$, splitting at $a = 1\/(p(p+1))$) admit solutions with $v(z_0) = a$ (resp. $v(z_1) = a$).
  + *Valuation-Topology Density & Exact $forall$-Stabilizers:* $H + mfrak_(R_1)^(> 1 - epsilon) = R_1$ ($epsilon > 0$), collapsing both unit-invariant Pheidas filters $F_1 (x, y) equiv exists u in R_1^times, med x u + y in H$ and $F_2 (x, y) equiv exists m in mfrak_(R_1), med x + y + y m in H$ identically to True. For $c_1 = Acal_beta (z_1)$ ($v(z_1) = a in [0, 1\/p)$): $Stab_R (c_1) = (Fp^times + mfrak_(R_1)^(1\/p - a)) union mfrak_(R_1)^(1 - a)$ (100% unit-invariant); $(forall x, med E(c_1, x) -> E(c'_1, x)) <==> z'_1 in Fp z_1 mod mfrak_(R_1)^(1\/p)$; and $Stab_L (t^(1-alpha) u_2)$ contains the $1$-step Frobenius shift $t^(1 - p alpha) u_2^p$ ($alpha in (0, 1\/p^2]$), whereas the $2$-step shift $t^(1 - p^2 alpha)$ *fails* ($alpha in (0, 1\/p^3]$).
]

#theorem(title: "Top-End " + $beta$ + "-Rigidity, Exact Swan-Conductor Dictionary, & Sharp " + $k$ + "-Fold Density (Wave 6)", tag: lv)[
  For every prime $p$ inside $R_1$:
  + *Pure-Ring $beta$-Definability & Pointwise Rigidity of Top-End Ray Elements:* Despite the sharp odd-prime subtlety that $z^(p-1) = beta$ does *not* pin $t^(1\/p)$ for $p >= 3$ ($z_1 = t^(1\/p) != z_2 = t^(1\/p) + t^(2\/p)$ both satisfy $z^(p-1) = beta$), every top-end ray element $t^(1 - 1\/p^n)$ ($n >= 1$) is *uniformly $beta$-definable* in pure-ring $R_1$:
    $ x = t^(1 - 1\/p^n) <==> exists y in R_1, med (y^(p^n - p^(n-1)) = beta and x = y^(p^n - 1)) <==> exists y, z in R_1, med (z^(p-1) = beta and y^(p^(n-1)) = z and x = y^(p^n - 1)). $
    Consequently, *every* ring endomorphism $sigma in End_op("ring")(R_1 \/ beta)$ (hence every $sigma in Aut_op("ring")(R_1 \/ beta)$) fixes $t^(1 - 1\/p^n)$ pointwise for all $n >= 1$.
  + *Exact Swan-Conductor Threshold & Fixed Rings $R_1^(G_N)$, $R_1^(N(Fp))$:* Every $q in (0, 1) inter ZZ[1\/p]$ has a unique Swan-conductor representation $q = 1 - m\/p^n$ ($n >= 1, 1 <= m < p^n, p divides.not m$). For every $N >= 0$, the $p^N$-sparse Nottingham subgroup $G_N = \{t dot.c g(t^(p^N)) : g(0) = 1\}$ satisfies the exact threshold
    $ G_N "fixes" t^(1 - m\/p^n) <==> m <= p^N, $
    yielding the exact fixed ring $R_1^(G_N) = Fp plus.o plus.o.big_(q = 1 - m\/p^n, thin m <= p^N) Fp dot.c t^q$, and at $N = 0$ ($G_0 = N(Fp)$):
    $ R_1^(N(Fp)) = Fp plus.o plus.o.big_(n >= 1) Fp dot.c t^(1 - 1\/p^n). $
  + *Subcritical Density & Sharp Multiplication Law:* For every $0 < B <= 1\/p$ in $ZZ[1\/p]$, $mfrak_(R_1)^(> p B) subset.eq op("im")(Acal_(t^((p-1)B)))$ and $op("im")(Acal_(t^((p-1)B))) + mfrak_(R_1)^(> r) = R_1$ for all $r < p B$. For every $0 < epsilon < 1$ in $ZZ[1\/p]$, $t^(1 - epsilon) H = mfrak_(R_1)^(>= 1 - epsilon)$ (sharp edge failure at $epsilon = 1$: $1 in.not t^0 H = H$).
  + *Sharp $k$-Fold Multiplier-Subspace Intersection Density & Unconditional Sum Biconditional:* For any $Fp$-linearly independent $x_1, dots, x_k in R_1$, set $V_max := max_(c in Fp^k without \{0\}) v(sum_(i=1)^k c_i x_i) < 1$. Then
    $ (H_(x_1) inter dots inter H_(x_k)) + mfrak_(R_1)^(> r) = R_1 wide "for every" r < 1 - V_max, $
    and this threshold is *exact*: whenever some $y = sum c_i x_i$ has leading valuation $V < 1$ and $r >= 1 - V$, $(H_(x_1) inter dots inter H_(x_k)) + mfrak_(R_1)^(> r) subset.neq R_1$ (refuting the naive bound $1 - max_i v(x_i)$ via $x_0 = 1, x_1 = 1 + t^(1\/p)$, where $V_max = 1\/p$). Moreover, for every nonzero $z in R_1$ (*zero valuation assumption on $z$!*):
    $ (H_(x_1) inter dots inter H_(x_k)) + H_z = R_1 <==> z in.not Span_(Fp)(x_1, dots, x_k) $
    (specializing at $k = 1$ to $H_x + H_y = R_1$ for all $Fp$-independent $x, y in R_1$).
]

#idea[
  In (1), $y^(p^n - p^(n-1)) = beta$ forces $y = c t^(1\/p^n) + u$ ($c in Fp^times$, $v(u) >= 2\/p^n$), so every $j >= 1$ binomial term in $y^(p^n - 1)$ has valuation $>= (p^n - 1 + j)\/p^n >= 1$ and vanishes mod $t$, while $c^(p^n - 1) = 1$ cancels the unit! In (2), $m > p^N$ is moved by the explicit shift $F_d (t) = t + t^(d+1) in G_N$ with $d = floor((m-1)\/p^N) p^N$. In (4), $Fp$-valuation-echelonization transforms $(x_1, dots, x_k)$ into strictly increasing valuations $a_0 < dots < a_(k-1) = V_max$, enabling triangular back-substitution; for the sum biconditional, adjoining $z in.not Span_(Fp)(x_1, dots, x_k)$ applies $(k+1)$-fold simultaneous surjectivity to $(x_1, dots, x_k, z)$ with target $(0, dots, 0, z f)$.
]

== 4-Tier Intermediate $omega$-Hahn Cartography & the $R_1$ vs. $R_half$ Collapse (Wave 6)

To probe what *does* distinguish $R_1$ from its decidable Hahn twin $R_hahn$ (and test candidate non-$NIP$ axioms for $Th(R_1)$!), Wave 6 (Pod 1, Target 1C & Probe 1D) mapped four intermediate perfect subfields $L subset.eq M subset.eq Fp((t^(ZZ[1\/p])))$ and their quotient rings $R(M) = Ocal_M \/ t Ocal_M$:

#align(center)[
  #block(breakable: false)[
    #set text(size: 7.7pt)
    #set par(justify: false, leading: 0.45em)
    #table(
      columns: (2.6em, 1fr, 5.5em, 5.5em, 5.8em, 5.5em, 5.9em),
      inset: (x: 3.8pt, y: 2.6pt),
      stroke: 0.35pt + luma(175),
      fill: (x, y) => if y == 0 { luma(236) } else if calc.odd(y) { none } else { luma(249) },
      align: (center, left, center, center, center, center, center),
      [*Tier*], [*Representative Ring $R(M)$*], [$Th_exists$ vs. $R_1$], [$Th_(forall exists)$ vs. $R_1$], [$Theta_("Moore"_4)$ ($p=2$)], [$Theta'_("AS")$], [$Phi_N$ (all $N >= 1$)],
      [1], [$R_1 = R(L)$ ($L = Fp((t))^perf$)], [$=$], [$=$], [*True*\ #lvt], [*True*\ #lvt], [*True*\ #lvt],
      [2], [$R_half = R(M_half)$ ($p = 2$, AS-split $m equiv 1 mod 6$)], [$=$\ #pvt], [$supset.eq$\ #pvt], [*True*\ #pvt], [*True*\ #pvt], [*True*\ #pvt],
      [3], [$R(M_(M 4))$ (`RM4Quot`, $p = 2$, Moore-$4$ tower closure)], [$=$\ #pvt], [open], [*False*\ #lvt], [*True*\ #lvt], [open],
      [4], [$R(M_"alg") prec R_hahn$ ($M_"alg" = L^"alg" inter Fp((t^(ZZ[1\/p])))$)], [$=$\ #pvt], [$supset.eq$\ #pvt], [*False*\ #lvt], [*False*\ #lvt], [*False*\ #lvt],
    )
  ]
]

#theorem(title: "Finite-Extension Collapse, Directed-Union " + $forall exists$ + "-Barrier, 3-Way " + $exists forall$ + " Separation, & " + $Phi_N$, tag: lv)[
  + *Explicit Finite-Extension Collapse & Non-Elementary Endomorphism:* Adjoining $w = alpha_"AS"$ solving $w^p - w = t^(-1)$ to $L$ ($s := w^(-1)$, $t = s^p \/(1 - s^(p-1))$, $(t) = (s^p)$ in $Ocal_(L(alpha_"AS"))$) gives an explicit ring isomorphism $R(L(alpha_"AS")) tilde.equiv Fp[s^(1\/p^oo)]\/(s^p) tilde.equiv R_1$ (via scaling $Fp[s^(1\/p^oo)]\/(s^(p^k)) tilde.equiv R_1$ for all $k in ZZ$), inducing a strictly injective *non-elementary* ring endomorphism $psi : R_1 arrow.r.hook R_1$ sending $t^(1\/p^n) |-> u^(1\/p^n)(1 - u^((p-1)\/p^(n+1)))^(-1)$ that kills critical AS ($not exists z, med z^p - beta z = 1$ yet $exists z, med z^p - psi(beta) z = 1$).
  + *General Directed-Union $forall exists$-Barrier & $Th_exists (R_1) = Th_exists (R_hahn)$:* In *any* first-order language, if $M = union.big_i S_i$ is a directed union of substructures $S_i tilde.equiv R$, then $Th_exists (R) = Th_exists (M)$ and $Th_(forall exists)(R) subset.eq Th_(forall exists)(M)$ (`directed_union_ae_preservation`, `directed_union_exists_eq`). Applying this to $M_"alg" := L^"alg" inter Fp((t^(ZZ[1\/p])))$ (a directed union of finite subextensions $M_i = K_i^perf$ with $R(M_i) tilde.equiv R_1$, tame by Kuhlmann #c("Kuh16") Lemma 3.7 and $M_"alg" prec Fp((t^(ZZ[1\/p])))$ by Kuhlmann #c("Kuh16") Thm. 1.4 #pv, bridged via `R1_Th_exists_eq_RHahn_of_alg_model` #lv) proves $Th_exists (R_1) = Th_exists (R_hahn)$ and $Th_(forall exists)(R_1) subset.eq Th_(forall exists)(R_hahn)$!
  + *Zero-Axiom Construction of $R(M_(M 4))$ & Pairwise Parameter-Free $exists forall$ 3-Way Separation ($p = 2$):* Explicitly building $M_(M 4) <= F2((t^QQ))$ as the directed union of complete Moore-$4$ towers over $F2((t^(1\/2^N)))$ (using $Hom_(C_3)(F4, F2) = 0$ to prove every Moore-$4$ adjunction preserves $t^(-1) in.not wp(E)$), the two parameter-free $exists forall$ ring sentences $Theta_("Moore"_4) equiv exists alpha, med (alpha^4 = 0 and forall z, med z^4 + alpha^2 z^2 + alpha^3 z != 1)$ and $Theta'_("AS")(p)$ separate $R_1$, $R(M_(M 4))$ (`RM4Quot`), and $R_hahn$ pairwise: (True, True), (False, True), (False, False) (with all-prime $R_hahn tack.rr.not Theta'_("AS")(p)$).
  + *All-Prime, All-$N$ Finite-Layer Non-Leakage Schema $Phi_N$:* For every prime $p$ and every $N >= 1$, the single parameter-free $exists forall$ ring sentence
    $ Phi_N equiv exists y, med y^(p^N) = 0 and y^(p^N - 1) != 0 and \
      and.big_(c in Fp^(p^N)) [(exists z, med z^p - y^(p^N - p^(N-1)) z = P_c (y)) -> (exists d in Fp^(p^N), med P_d (y)^p - y^(p^N - p^(N-1)) P_d (y) = P_c (y))] $
    (where $P_c (y) = sum_(k < p^N) c_k y^k$) *holds* in $R_1$ (witnessed by $y = t^(1\/p^N)$) and *fails* in $R_hahn$ (for all $p$ and all $N >= 1$).
]

#remark(title: [Probe 1D --- Decisive Collapse of $R_1$ vs. $R_half$ & Explicit Mutual Embeddings $R_1 arrow.r.hook R_half arrow.r.hook R_1$ #pv], breakable: true)[
  At $p = 2$, define the partial-AS-split intermediate ring $R_half := Ocal_(M_half)\/t Ocal_(M_half)$ where $M_half := L(\{w_m : m equiv 1 mod 6, med w_m^2 + w_m = t^(-m)\})$. Remarkably, *not a single tested first-order invariant*---$Th_exists, Th_(forall exists), Theta'_("AS"), Phi_N$ (for *all* $N >= 1$), $Theta_("Moore"_4)$, irreducible/reducible Moore-$8$, $W_2$, $2$- & $3$-step Heisenberg/Massey, $3$-element $IP$ shattering, $TP2$, $Stab_R, Stab_L, Stab_times (H) = F2$, or $k$-fold $H_x$ density---separates $R_1$ from $R_half$! Four structural obstructions explain the total collapse:
  + *Directed-Union $forall exists$-Barrier:* Writing $R_half = union.big_(K >= 1) R(M_K)$ with each $R(M_K) tilde.equiv R_1$ (iterating the $1$-step `asExtTruncEquiv` #lv-raw on paper) and feeding into the general barrier `R1_directed_union_ring_barrier` #lv-raw gives $Th_exists (R_half) = Th_exists (R_1)$ and $Th_(forall exists)(R_1) subset.eq Th_(forall exists)(R_half)$.
  + *Galois Linear Disjointness:* $Gal(M_half \/ L) tilde.equiv product F2$, so every finite Galois extension with $Hom(G, F2) = 0$---including Moore-$4$ ($A_4$) and irreducible Moore-$8$ ($F8 times.r C_7$)---stays linearly disjoint from $M_half$.
  + *Unconditional Proof that $R_half models Phi_N$ for ALL $N >= 1$ + Full-Rank $S_4$-Subcopy:* Choosing $4^K > 2^N$ and $s_N := t\/(1 + t^(1\/4^K))$ ($y_N := s_N^(1\/2^N)$), the $j = m$ binomial term of $s_N^(-m)$ ($1 <= m < 2^N$ odd) has odd exponent numerator $(4^K - 1) m equiv 3 mod 6$ (unsplit in $M_half$) lying in strictly separated bands $((m-1) 4^K, m 4^K)$, forcing full $F2$-linear independence and hence $R_half models Phi_N$ unconditionally for *all* $N >= 1$! Moreover, the single fixed parameter $s = t\/(1 + t^(1\/4))$ yields $Gal(L^"gal"\/L_s) = S_4$ with $ker(L_s\/wp -> L\/wp) = 0$ and full rank $250\/250$ on odd $m < 500$ in $M_half\/(wp + Ocal)$.
  + *Explicit Mutual Ring Embeddings $R_1 arrow.r.hook R_half arrow.r.hook R_1$:* Inside the $t$-adic completion $hat(L)$ (which has $Ocal_(hat(L))\/t Ocal_(hat(L)) = R_1$), inductively constructing $v = sum_(k >= 0) v_k t^k in Ocal_(hat(L))^times$ ($v_0 = 1 + t^(1\/2)$, even $v_(2j) in R_1$ prescribing $[S^(-m)] mod (wp + Ocal)$ for $S := t v^(-1)$, odd $v_(2j+1) in F2$ annihilating constant terms $c_0 (S^(-m)) = 0$) realizes $M_half arrow.r.hook hat(L)$ and hence an explicit injective ring embedding $R_half arrow.r.hook R_1$ (verified computationally through $m <= 13$, where $v_13 = 1$ is genuinely required to kill $c_0 (S^(-13))$!).
]

// ==================== SECTION 3 ====================
= Imperfect $Fp((t))$ Positive Structure: Ferocious Coarsening, Unconditional $exists forall_(d <= 3)$ Transfer, & the $exists forall exists$ Barrier (Waves 1, 3, 6)

Turning to imperfect $K = Fp((t))$ and its elementary extensions $N succ Fp((t))$, recall from Wave 1 why the Jahnke--Kartas #c("JK25") (Lemmas 4.1.1--4.1.2) small-different mechanism separates perfect from imperfect fields: over perfect $(P, v)$, #box[$p^r$-th] roots shrink derivative valuations arbitrarily ($v_E ((f^((r)))'(u^(1\/p^r))) = v_E (f'(u))\/p^r -> 0$), making coarsening $(N_P, w)$ unramified and tame#lv\; over imperfect $K = Fp((t))$, $X^p - t$ has zero derivative and the Artin--Schreier Hasse--Arf different floor refutes $"Wild"_1$ on $(N, w)$ #lv. Yet coarsening turns $Fp(t)^h equiv Fp((t))$ into a direct, non-circular test because both $N succ Fp((t))$ and any $aleph_1$-saturated $H^* succ Fp(t)^h$ share literally the same coarsened residue field $k_w tilde.equiv Fp((t))$!

== Coarsening Parity, Degree-$p$ Ferocity, Naive REL Counterexample, & Hahn $R_1$-Invariance (Waves 1 & 3)

#theorem(title: "Coarsening Parity, Cartier Compatibility, & General Degree-" + $p$ + " Ferocity", tag: lv)[
  Let $(M, v)$ be any char-$p$ Henselian valued field with maximal uniformizer $t$, $ZZ$-group $Gamma_v$, residue field $Fp$, and countable $t$-adic digit realization (capturing *both* $N succ Fp((t))$ and $aleph_1$-saturated $H^* succ Fp(t)^h$), and set $w := v \/ ZZ v(t)$.
  + *Exact Coarsening Parity:* $(M, w)$ is Henselian with divisible value group $Gamma_w = Gamma_v \/ ZZ v(t)$, $Ocal_w = Ocal_v [1\/t]$, $mfrak_w = inter.big_(m >= 1) t^m Ocal_v$, $Ocal_v \/ (mfrak_w inter Ocal_v) tilde.equiv Fp[[t]]$, and $k_w tilde.equiv Fp((t))$ sending $res_w (t) |-> t$. Both $(N, w)$ and $(H^*, w)$ are completely $w$-defectless ($d_w = e_w = 1$) #pv.
  + *Cartier $lambda$-Orthogonality & Coefficient Fields:* Cartier coordinates $x = sum_(j=0)^(p-1) lambda_j (x)^p t^j$ satisfy $v(x) = min_j (p v(lambda_j (x)) + j)$, preserve $Ocal_v, Ocal_w, mfrak_w$, and commute with $res_w$. *Artin--Greenberg existential closure* #cs("Gre66", "Art69") lifts $Fp((t))$ into a $lambda$-closed coefficient field $sigma(Fp((t))) subset Ocal_(H^*, w)$ in any $(2^(aleph_0))^+$-saturated $H^*$ #pv, and every coefficient field mapping onto $k_w$ is automatically *relatively algebraically closed*.
  + *General Degree-$p$ Ferocious Derivative Non-Cancellation:* Every monic $f(Z) = Z^p + sum_(j=1)^(p-1) a_j Z^j - c in Ocal_w [Z]$ with $a_j in mfrak_w$ and $overline(c) in.not k_w^p$ is irreducible over $M$. After a single $lambda_0$-shift making $v(c) in.not p Gamma_M$, any root $theta$ satisfies $p v_E (theta) = v(c)$, forcing all $p-1$ derivative summands $j a_j theta^(j-1)$ into pairwise distinct cosets of $Gamma_M$ with zero cancellation: $w_E (f'(theta)) = min_(1 <= j < p) w(a_j) > 0$.
]

Neither $(N, w)$ nor $(H^*, w)$ is *separably tame* in the sense of Kuhlmann--Pal #c("KP16") (which requires perfect $k_w$), and naive $lambda$-closed REL fails outright because subfield defect disappears ambiguously into ferocity:

#counterexample(title: "Explicit Ultraproduct Counterexample to Naive Ferocious REL & " + $forall exists$ + " Barrier")[
  + *Failure of Naive $lambda$-Closed REL* (#lv-raw finite-level arithmetic; #pv-raw ultraproduct): In a nonprincipal ultrapower $N = Fp((t))_Ucal$, the three elements (with $m = floor(n\/3)$)
    $ a_1^* := ((t^(-p) - t^(-1))^(p^n))_Ucal, quad a_2^* := (t^(-p^(n+1)))_Ucal, quad a_3^* := (t^(-p^(n+1)) + (t^(-1 - p^m))^(p^m))_Ucal $
    together with their $p^k$-th roots $r_(i,k)^*$ generate *pairwise isomorphic Henselian, $lambda$-closed, $p$-divisible-$Gamma_w$* valued subfields $F_1^((i)) = Fp((t))(r_(i,0)^*, r_(i,1)^*, dots)^h subset N$ with $k_w = Fp((t))$---yet their identical defect-$p$ equation $Y^p - Y = a_i^*$ disappears inside $N$ in all *three* incompatible modes: *splitting* ($a_1^* in wp(N)$), *$w$-unramified* ($a_2^* equiv t^(-1)$), and *$w$-ferocious* ($a_3^* equiv t^(-1) + t^(-1-p^m)$)!
  + *Sharp $forall exists$ Empty-Interior Barrier* (#lv-raw + #pv-raw): Because $Fp(t)^h scripts(prec)_exists Fp((t))$ #cs("Gre66", "Art69") (matching #cs("AF16", "AK14")), every $forall exists$ sentence true in $Fp((t))$ holds in $Fp(t)^h$, so any $forall exists$ separator must fail on a subset of $Fp((t))$ with empty valuation interior and (for closed matrices) unbounded pole depth $v(arrow(x)_n) -> -oo$.
]

#theorem(title: "Hahn Truncation-Ring Invariance --- Resolving Point 1 (" + $L^("eq")$ + " vs. " + $R_1^("eq")$ + ")", tag: lv)[
  For *any* valued field $(L, v)$ with $0 < v(t) < oo$ and *any* linearly ordered abelian group $G$, $L((s^G))$ with composite valuation $v^* = v compose v_s$ satisfies $Ocal_(v^*) \/ t Ocal_(v^*) tilde.equiv Ocal_v \/ t Ocal_v$, while every $g > 0$ creates a new coarse Archimedean class. Taking $L = Fp((t))^(perf, and)$ and $G = QQ^((kappa))$ gives $(L, v_t, t) prec (L((s^(QQ^((kappa))))), v^*, t)$ by Jahnke--Kartas AKE #c("JK25") with *unchanged countable $R_1$* while $|Gamma|, |L\/Ocal_L|, |RV|, |Bal| >= kappa$: hence *none of $Gamma, L\/Ocal_L, RV, Bal$ is internal to $R_1$ inside $L^("eq")$* #pv.
]

== Unconditional Parameterized $Fp(t)^h scripts(prec)_(exists forall_(d <= 3))^(Lval(t)) Fp((t))$ & One-Sided $Sigma_3\/Pi_3$ Barriers (Wave 6)

Wave 6 (Pod 4, Target 4A) transforms the coarsening framework into a major positive transfer theorem in the *full valued-field language* $Lval(t) = \{0, 1, +, -, dot.c, t, Ocal_v\}$ (with arbitrarily many valuation atoms and arbitrarily many outer existential quantifiers $overline(y)$, bounding only the inner universal arity $d <= 3$). First, all syntactic, model-theoretic, and dimension-$1$ algebraic-geometry engines are Lean-verified unconditionally for all primes $p >= 2$:

#theorem(title: "Uniform All-Prime " + $Ocal_v$ + "-Definability, " + $trdeg$ + "-Elimination, Exact " + $Sigma_2$ + " Saturation, & " + $d = 1$ + " Transfer", tag: lv)[
  Fix any prime $p >= 2$ and set $ell := ell(p)$ equal to $3$ if $p = 2$ and $2$ if $p > 2$ (more generally, any integer $ell >= 2$ with $p divides.not ell$).
  + *Uniform 1-Line $exists$- & $forall$-Definitions (Zero Division, Zero Case Splits):* Over *any* char-$p$ Henselian valued field $(K, v)$ with maximal uniformizer $t$ (no $ZZ$-group divisibility needed; in additive valuation $v(a) <= v(b) <==> b in a Ocal_v$):
    $ x in Ocal_v <==> exists y, med y^ell = 1 + t x^ell <==> forall z, med z^ell != (t x)^ell + t, \
      x in mfrak_v <==> exists y, med t^(ell - 1) y^ell = t^(ell - 1) + x^ell <==> forall z, med z^ell != x^ell + t, \
      v(a) <= v(b) med (b in a Ocal_v) <==> exists y, med (a y)^ell = a^ell + t b^ell <==> (b != 0 ==> forall z, med z^ell != (t b)^ell + t a^ell). $
    _(In `PosLUBarrier.lean`'s multiplicative convention $v_("mul")(a) <= v_("mul")(b) <==> a in b Ocal_v$, the letters $a, b$ are exchanged.)_
  + *Algebraicity & $trdeg$-Preserving $Lval(t) -> Lring(K_0)$ Elimination:* Adjoining $ell$-th root witnesses $w_i^ell in K_0 (overline(x))$ is algebraic, so $trdeg_(K_0) K_0 (overline(x), overline(w)) = trdeg_(K_0) K_0 (overline(x)) <= d$. Every quantifier-free $Lval(t)$-formula $varphi(overline(y), overline(x))$ (with arbitrarily many valuation atoms!) eliminates faithfully to a finite polynomial system `eqs = 0`, `neqs != 0` over $K_0$ satisfying $trdeg_(K_0) K_0 (overline(x), overline(w)) <= d$ (`ValQFFormula.elim_to_ringSystem`).
  + *Exact Fixed-$d$ $Sigma_2$ Saturation Equivalence ($<==>$) & One-Sided $Sigma_3\/Pi_3$ Barriers:* Because $forall x_1 dots x_d$ distributes over finite conjunctions *without increasing $d$*, for every fixed $d in NN$, $H scripts(prec)_exists K$, and $|K|^+$-saturated $H^* succ H$:
    $ H equiv_(exists forall_d)^(Lval(t)) K <==> exists "valued-field embedding" sigma : K arrow.r.hook H^* "with" sigma(K) scripts(prec)_(exists_d)^(Lval(t)) H^*. $
    Moreover, whenever $sigma$ fixes $H$ pointwise, $sigma(K) scripts(prec)_(exists_d)^(Lval(t)) H^*$ yields *parameterized transfer* $H scripts(prec)_(exists forall_d)^(Lval(t)) K$, the *One-Sided $Sigma_3$ Barrier* ($H models exists overline(z) forall overline(y) exists x_1 dots x_d, med varphi ==> K models exists overline(z) forall overline(y) exists x_1 dots x_d, med varphi$), and the *One-Sided $Pi_3$ Barrier* ($K models forall overline(z) exists overline(y) forall x_1 dots x_d, med varphi ==> H models forall overline(z) exists overline(y) forall x_1 dots x_d, med varphi$).
  + *Complete Unconditional $d = 1$ Transfer in Lean:* For every prime $p >= 2$, $sigma(Fp((t))) scripts(prec)_(exists_1)^(Lval(t)) H^*$, yielding unconditionally $Fp(t)^h scripts(prec)_(exists forall_1)^(Lval(t)) Fp((t))$ and the $d = 1$ One-Sided $Sigma_3\/Pi_3$ Barriers (proved self-containedly in Lean via Abhyankar dim-$1$ discreteness, formal Laurent embedding $F arrow.r.hook K_0 ((pi))$, unconditional char-$p$ separability over imperfect $K_0$ using Frobenius-linear functionals, and bivariate Newton--Hensel specialization).
]

Feeding the Lean-verified pipeline of Theorem 3.4(1)--(3) into positive-characteristic resolution of singularities in dimensions $2$ and $3$ plus Pop's largeness delivers the unconditional $d <= 3$ theorem:

#theorem(title: "Unconditional Parameterized " + $exists forall_(d <= 3)$ + " Transfer, All-" + $d$ + " Abhyankar Transfer, & Conditional " + $d >= 4$, tag: pv)[
  For every prime $p >= 2$ (including $p = 2$):
  + *Unconditional $exists forall_(d <= 3)$ & $forall exists_(d <= 3)$ Transfer:* For every $d in \{0, 1, 2, 3\}$ and any $|K|^+$-saturated $H^* succ Fp(t)^h$, there exists a valued-field embedding $sigma : Fp((t)) arrow.r.hook H^*$ fixing $Fp(t)^h$ pointwise with $sigma(Fp((t))) scripts(prec)_(exists_d)^(Lval(t)) H^*$, yielding unconditionally ($d = 0, 1$ #lv-raw\; $d = 2, 3$ #pv-raw):
    $ Fp(t)^h scripts(prec)_(exists forall_(d <= 3))^(Lval(t)) Fp((t)) wide "and" wide Fp(t)^h equiv_(forall exists_(d <= 3))^(Lval(t)) Fp((t)), $
    together with the One-Sided $Sigma_3$ and $Pi_3$ Barriers of Theorem 3.4(3) for all $d <= 3$.
  + *Unconditional All-$d$ Abhyankar Transfer ($d >= 1$):* For *every* $d >= 1$ and every tuple $overline(x) in (H^*)^d$ whose coarsened valuation $w|_(K_0 (overline(x)))$ is Abhyankar ($ratrk(Gamma_(w|_(K_0 (overline(x))))) = trdeg_(K_0) K_0 (overline(x))$), every quantifier-free $Lval(t)$-formula realized by $overline(x)$ over $sigma(K)$ transfers to $Fp((t))$ (via Knaf--Kuhlmann #c("KK05") & Kuhlmann #c("Kuh10")).
  + *Conditional $d >= 4$ Transfer:* For $d >= 4$, $sigma(Fp((t))) scripts(prec)_(exists_d)^(Lval(t)) H^*$ and $Fp(t)^h scripts(prec)_(exists forall_d)^(Lval(t)) Fp((t))$ follow unconditionally from Weak Local Uniformization $LU_d$ over $K_0 = Fp((t))$ (matching Kuhlmann #c("Kuh04") & Anscombe--Fehm #c("AF16")).
]

#idea[
  After Theorem 3.4(2) reduces $varphi(sigma(overline(y)), overline(x))$ to a finite pure-ring system `(eqs, neqs)` with $F = K_0 (overline(x), overline(w))$ of $e = trdeg_(K_0) F <= 3$ and coarsened residue field $k_(w_F) = K_0$, take the projective closure $overline(V)$ of $V = Spec K_0 [overline(x), overline(w)]$ (excellent over the field $K_0 = Fp((t))$ by EGA IV#sub[2] Prop. 7.8.3 #c("EGA4")). Resolve $overline(V)$ by a proper birational regular model $pi : tilde(V) -> overline(V)$---via Abhyankar #cs("Abh56", "Abh66") & Lipman #c("Lip78") at $e = 2$, and Cossart--Piltant #cs3("CP08", "CP09", "CP19") (Thm. 1.1) at $e = 3$. By the Valuative Criterion of Properness (Stacks Tags `0BX5`, `01KF` #c("Stacks")), $w_F$ has a unique center $P in tilde(V)$ satisfying $K_0 subset.eq kappa(P) subset.eq k_(w_F) = K_0$, so $P$ is *$K_0$-rational*! Crucially, even though $K_0 = Fp((t))$ is imperfect, $kappa(P) = K_0$ is trivially separable over $K_0$, so regularity of $Ocal_(tilde(V), P)$ implies *smoothness* of $tilde(V) -> Spec K_0$ at $P$ (EGA IV#sub[4] Prop. 17.15.1 #c("EGA4") / Stacks Tags `00TV`, `038X` #c("Stacks"))! Since Henselian $K_0$ is large (Pop #c("Pop96") Prop. 1.1), $tilde(V)(K_0)$ is Zariski-dense in $tilde(V)$, pulling back a $K_0$-point into $U(K_0)$.
]

== Partial REL Obstructions & the Compactness--Krasner $exists forall exists$ Barrier (Wave 6)

Can one bypass $d >= 4$ Local Uniformization by restricting REL to finite Christol rank or Abhyankar subfields, or conversely separate $Fp(t)^h$ from $Fp((t))$ at $exists forall exists$? Wave 6 (Pod 4, Probe 4B) seals both routes tightly---starting with two Lean-verified barriers:

#theorem(title: "Finite-Christol-Rank Collapse to " + $K_0$ + " & Compactness--Krasner " + $exists forall exists$ + " Barrier", tag: lv)[
  + *Cartier Separability & Collapse of Finite Christol Rank to $K_0$:* Let $(M, v, t)$ be a char-$p$ valued field with maximal uniformizer $t$, standard coarsening $w = v\/ZZ v(t)$, and a $lambda$-closed coefficient field $K_0 subset.eq Ocal_w$ surjecting onto $k_w (M)$. Then $K_0 inter M^p = K_0^p$ (so $M\/K_0$ is regular), and *every* $x in M without K_0$ generates an infinite Cartier branch $(b_k)_(k in NN)$ ($b_0 = x$, $b_(k+1) = lambda_(d_k)(b_k)$) that is *strictly $K_0$-linearly independent* in $M$ (with strictly monotone coarse valuations on the shifted branch $epsilon_k$ approaching $0$). Hence the *only* finite-$K_0$-linear-Christol-rank $lambda$-closed subfield containing $K_0$ is $K_0$ itself (`finite_cartier_rank_collapses_to_coeffField`).
  + *Compactness--Krasner $exists forall exists$ Transfer Barrier (`compact_krasner_exists_forall_exists_transfer`):* Let $Z, Y$ be topological spaces (in our application $Z = K^r$ and $Y = Ocal_K^m$ or $(PP^1 (K))^m$ with the $t$-adic product topology), let $S_z, H subset.eq Z$, $S_y subset.eq Y$, $S_(y H) subset.eq Y_H$, let $iota_Y : Y_H -> Y$ satisfy $iota_Y (S_(y H)) subset.eq S_y$, and let $R : Z -> Y -> X -> op("Prop")$, $R_H : Z -> Y_H -> X_H -> op("Prop")$ satisfy:
    - *(Compactness of the $forall$-domain)* $S_y subset.eq Y$ is compact (`hSy_compact`);
    - *(Density of $H$ in $S_z$)* every open neighborhood $U subset.eq Z$ of any $z in S_z$ meets $H inter S_z$ (`hH_dense`);
    - *(Explicit Krasner-openness hypothesis `hOpen`)* the existential locus $\{(z, y) in Z times Y : exists x in X, med R(z, y, x)\}$ is *open* in the product topology on $Z times Y$ (`hOpen : IsOpen { p : Z × Y | ∃ x : X, R p.1 p.2 x }`);
    - *(Greenberg--Artin existential closedness $H scripts(prec)_exists K$)* for all $h in H inter S_z$ and $y in S_(y H)$, $(exists x in X, med R(h, iota_Y (y), x)) ==> (exists x_H in X_H, med R_H (h, y, x_H))$ (`hEC`).
    Then $exists forall exists$ transfers unconditionally from $K$ down to $H$:
    $ (exists z in S_z, med forall y in S_y, med exists x in X, med R(z, y, x)) ==> (exists h in H inter S_z, med forall y in S_(y H), med exists x_H in X_H, med R_H (h, y, x_H)). $
]

#idea[
  In (2), if $z in S_z$ witnesses $forall y in S_y, med exists x, med R(z, y, x)$, then $\{z\} times S_y$ lies inside the open set $\{(z', y') : exists x, med R(z', y', x)\}$. By the *Generalized Tube Lemma* (using compactness of $S_y$ and openness `hOpen`), there exist open neighborhoods $U in.rev z$ and $V supset.eq S_y$ with $U times V$ contained in the existential locus; density picks $h in H inter S_z inter U$, and existential closedness `hEC` pulls witnesses down to $H$ uniformly for all $y in S_(y H)$.
]

#caveat(title: "Sharp Scope of the Compactness--Krasner Barrier & Probe 4B Obstructions")[
  Because `hOpen` is an explicit hypothesis of Theorem 3.6(2), any compact-domain $exists forall exists$ separator for $Fp(t)^h$ vs. $Fp((t))$ must *either break Krasner-openness* (e.g., via a non-open / singular existential locus where `hOpen` fails) *or leave compact $forall$-domains for unbounded poles*! Furthermore, Probe 4B #pv closes three adjacent paths:
  + *Cartier-Tree 4-Regime Trichotomy & Algebraic Catch:* By Christol #c("Chr79"), $sum t^(p^n)$ is *algebraic* in $Fp(t)^h$ ($y^p - y = -t$, $|Tcal_oo| = 3$), and rational spoofs like $1\/(1 + t + t^7) in F2(t)$ match all $2^5 = 32$ full binary leaves at depth $5$. Among transcendentals, Regime II ($sum t^(p^(n^2)), sum t^(n!)$) has infinite Christol rank yet constant $trdeg = 1$, while Regime III (interleaved Beatty, primes $sum t^(p_n)$) jumps $trdeg$ to $4$ at depth $2$--$3$, exiting $d <= 3$.
  + *Cartier-Depth-2 Abhyankar Breakdown:* Although Abhyankar tuples transfer in all dimensions (Theorem 3.5(2)), taking $s = sum_(r=0)^(p^2 - 1) u_r^(p^2) t^r$ (with $u_r$ algebraically independent over $K_0$ of identical coarse valuation $w(u_r) = gamma_0$) gives $trdeg = 1 = ratrk$ at depth $0$ yet jumps $trdeg$ from $1 -> p^2 >= 4$ at Cartier depth $2$ while $ratrk = 1$---simultaneously destroying Abhyankarity and exiting Cossart--Piltant's $d <= 3$ horizon! (Meanwhile, single-branch infinite $lambda_0$-closure retains $ratrk = trdeg = 1$ yet loses finite generation and hits Counterexample 3.2(1).)
  + *Unbounded-Pole AS Pair-Multiplier Collapse:* The natural unbounded-pole $exists forall exists$ prototype $R_1 inter R_z := \{y in K : y in wp(K) and z y in wp(K)\}$ ($z in Ocal_K^times$) collapses identically across algebraic and transcendental units: $dim = 0$ for every unit with $p divides.not v(z - c_0)$, and exact identical growth $dim = max(0, floor((D - 2)\/4))$ over $F2((t))$ ($D = 1..16$) for every square unit $z = w^2$ with $w in 1 + t F2[[t]]^times$ (whether $1 + t^2$, algebraic $1 + sum_(n >= 1) t^(2^n)$, or transcendental $1 + sum_(n >= 2) t^(n!)$, $1 + sum_(n >= 1) t^(2^(n^2))$).
]

// ==================== SECTION 4 ====================
= Imperfect $Fp((t))$ Negative Track: The Complete Sealed Four-Layer Kill Suite (Waves 1, 2, 4, 6)

On the negative (undecidability) side over imperfect $K = Fp((t))$, every candidate strategy to define a Pheidas $p$-power predicate $H := \{t^(-p^k)\}$ or divisibility $v(a) divides v(b)$ was stress-tested against the *four benchmark spoof families*:
$ S_1 : t^(-m) med (p divides.not m), quad S_2 : (t^(-1) + wp(t^(-d)))^(p^k), quad S_3 : (1 + c t^(p^r)) t^(-p^n), \
  S_4 : (t^(-p) + t^(-1))^(p^k) med ("odd" thin p) wide "and" wide S_4^((2)) : (t^(-4) + t^(-2) + t^(-1))^(2^(k-2)) med (p = 2, thin k >= 2). $
Across Waves 1, 2, 4, and 6 (Pod 3), *all four negative-track layers*---abelian $W_1$/$W_2$, non-abelian $2$-step Heisenberg & arbitrary depth-$D$ $UT_(D+1)$ nilpotent towers, split-multiplicative Tate curves $E_a$, and rank-$2$ Drinfeld modules $phi_T$---are now completely sealed!

== Layer 1: Abelian $W_1, W_2$ Two-Scale Decoupling & Scale-Locked Nonlinear Kill (Waves 1--2)

#theorem(title: "Abelian " + $W_1, W_2$ + " Two-Scale Decoupling, Rigid-Step Invariance, & Stratified-Cone Collapse", tag: lv)[
  Over $K = Fp((t))$ for every prime $p >= 2$:
  + *Abelian $W_1$ & $W_2$ Kernel Collapse:* At $W_1$, $R_y + R_z$ collapses uniformly on $K^p without Ocal$, and Two-Scale Reciprocal-Linear Decoupling defeats all bounded-depth $W_1$ moving-multiplier probes on $K^(p^6) without Ocal$. At $W_2$, $(y, 0) in.not wp_2 (W_2 (K))$ whenever $v(y) = -M < 0$ with $p^2 divides.not M$; for $y = y_0^(p^2), z = z_0^(p^2) in K^(p^2) without Ocal$ with $v(z) < v(y) = -p^2 m_0$, $(R_y^((2)) + R_z^((2))) mod mfrak^(p^2 m_0 + 1)$ collapses uniformly to an explicit $(p, m_0)$-only-dependent subset of $K^(p^2) mod mfrak^(p^2 m_0 + 1)$.
  + *Decisive Kill of All 4 Coupled $W_2$ Equations on $K^(p^(12))$:* For any $y in K^(p^(12)) without Ocal$ and any fixed inner conductor bound $B >= 0$, there exists an outer commitment $u in K^(p^8)$ such that for *any* four $W_2$-targets $beta_1, dots, beta_4$ of depth $<= B$, there exists $w = w_0 + eta^((1)) + eta^((2)) in K$ ($v(w) < v(u)$, exact margin $(3p^2 - 5p + 1)\/(2p^2) >= 3\/8$) simultaneously solving
    $ [(w, 0)]_2 = [beta_1]_2, quad [(y w, 0)]_2 = [beta_2]_2, quad [(u^2 w^(-1), 0)]_2 = [beta_3]_2, quad [(y u^2 w^(-1), 0)]_2 = [beta_4]_2. $
  + *Rigid-Step Invariance ($v(delta) = 1 - M$) & Stratified-Cone Collapse on $R_(z^p)$:* Whenever $v(y_2 - y_1) >= D - M$ ($D >= 2$), the ultrametric shell $\{x : v(x - y_i) = 1 - M\}$ is identical, the joint image translates by $([y_1 - y_2], [y_1^d - y_2^d])$ (leaving bounded-pole slices $B <= M$ invariant #pv), and rigid-step zero-fibers vanish for $p divides M$. For $y = z^p in K^p without Ocal$ ($v(z) = -m$) and $g(u) = c_d u^d + dots in Fp[u]$ ($d >= 2, c_d in Fp^times, p divides.not d$), $\{[g(u) y] : u in R_y\}$ is a *unit-invariant stratified cone* depending solely on $(p, d, m, c_d z_(-m))$ (sharp outside $K^p$ via $y_("bad") = (1+t) t^(-12) in.not K^3$).
]

#caveat[
  Both Wave-2 caveats to Theorem 4.1---odd-$p$ shifted $W_2$ collision-zone coordinates $(w - u, u - u^2 w^(-1))$ and existentially coupled multi-degree slices $([u^2 y]_1, [u^3 y]_1)$ with one coordinate at moving depth $Theta(m)$---are now killed in Wave 6 (Theorem 4.3(4) below).
]

== Layer 2: Non-Abelian Heisenberg & Arbitrary Depth-$D$ $UT_(D+1)$ Nilpotent Towers Sealed (Waves 4 & 6)

Define the pure-ring $2$-step non-abelian Heisenberg predicate over $K = Fp((t))$ by
$ Hcal_p (a, b, c) <==> exists z_1, z_2 in K, wide z_1^p - z_1 = a and z_2^p - z_2 = z_1 b + c, $
together with the self-coupled kernel $R_y^((Heis, 1)) := \{u in mfrak : Hcal_p (u y, y, 0)\}$, its stabilizer $Stab(R_y^((Heis, 1))) := \{h in Ocal : h R_y^((Heis, 1)) subset.eq R_y^((Heis, 1))\}$, the inter-scale transporter $T(y) := \{h in Ocal : h R_y^((Heis, 1)) subset.eq R_(y^p)^((Heis, 1))\}$, and the bilinear radicals $Rad_L (y) := \{u in mfrak : forall v in mfrak, med Hcal_p (u y, v y, 0)\}$, $Rad_R (y) := \{v in mfrak : forall u in R_y, med Hcal_p (u y, v y, 0)\}$. Wave 4 established the first genuine break of same-depth unit-rigidity ($H$ vs. $S_3$) alongside radical rigidity and 4-equation decoupling:

#theorem(title: "Unit-Rigidity Break, Pure-Valuation Bilinear Radicals, & 4-Equation Two-Scale Kill (Wave 4)", tag: lv)[
  Over $K = Fp((t))$ for every prime $p >= 2$:
  + *First Break of Same-Depth Unit-Rigidity:* $R_y^((Heis, 1))$ is an $Fp$-subspace of $R_y$ containing $mfrak^(2d+1)$ ($d = -v(y)$), with $mfrak^(2d) subset.eq R_y^((Heis, 1)) <==> y in Fp^times + wp(K)$ (and at $p = 2$, $Hcal_2 (a, a, c) <==> (a, c) in wp_2 (W_2 (K))$). Unlike both $W_1$ and $W_2$, $R_y^((Heis, 1))$ *breaks same-depth stabilizer rigidity* ($p = 3, d = 3$ and $p = 2, d = 4$: separating $H : t^(-d)$ from $S_3 : (1+t) t^(-d)$).
  + *Complete Pole-Depth Rigidity of Both Bilinear Radicals:* For every $y in K without Ocal$ of pole depth $d = -v(y) >= 1$,
    $ Rad_L (y) = mfrak^(2d), wide Rad_R (y) = cases(mfrak^d & quad (1 <= d <= p), mfrak^(d + floor((d-1)\/p) + 1) & quad (d > p)). $
  + *4-Equation Non-Abelian Two-Scale Decoupling on $K^(p^(10))$:* Uniformly for all $p >= 2$, $y = y_0^(p^(10)) in K^(p^(10)) without Ocal$ ($d_0 = -v(y_0) >= 1$), and targets $c_1, c_2, c_3$ of depth $B < p d_0$, a $3$-stage witness $w$ ($v(w) = -(2 - 1\/p^2) d$) simultaneously solves $Hcal_p (w y, y, c_1), Hcal_p (w^(-1) y, y, c_2), Hcal_p (w y, w y, c_3)$, and $Hcal_p (w^(-1) y, w^(-1) y, 0)$.
]

Wave 6 (Pod 3) now seals *all three* Wave-4 caveats---uncovering an exact $k = 3$ stabilizer phase transition on $S_4$ yet proving identical universal $K^(p^(k-2))$ Frobenius-sum stabilizer laws, extending decoupling to 5 cross-coupled equations and *arbitrary depth-$D$ $UT_(D+1)$ towers*, and closing all four collision-zone and moving-depth ($c = t y$) escape hatches:

#theorem(title: "Exact " + $k = 3$ + " " + $S_4$ + " Transition, 5-Eq Cross-Coupled, Arbitrary Depth-" + $D$ + " " + $UT_(D+1)$ + " Towers, & Escape-Hatch Kills (Wave 6)", tag: lv)[
  Over $K = Fp((t))$:
  + *Exact $k = 3$ Stabilizer Phase Transition & Universal $K^(p^(k-2))$ Frobenius-Sum Law:*
    - *Odd primes $p >= 3$ ($H_k = t^(-p^k)$ vs. $S_(4,k) = t^(-p^k) + t^(-p^(k-1))$):* At $k = 1$, $R_(S_(4,1))^((Heis,1)) = R_(H_1)^((Heis,1)) = Fp t^(2p-1) + mfrak^(2p+1)$, $Stab = Fp + mfrak^2$, and the inter-scale transporter collides literally ($T(S_(4,1)) = T(H_1)$). At $k = 2$, $R_(S_(4,2))^((Heis,1))$ and $R_(H_2)^((Heis,1))$ agree identically on $mfrak^(p^2 + p + 1)$ and *stabilizers still collide literally* for all odd $p >= 3$ (while kernels differ at elements $u$ of order $p^2 + p$ in the $t^(2p^2)$ digit, and $T(H_2) != T(S_(4,2))$ at $p = 3$ #pv). At *all $k >= 3$*, literal stabilizer equality breaks via the Frobenius-sum inverse $h_H (p, k) := (sum_(j=0)^k t^(-p^j))^(-1) in Stab(R_(H_k)^((Heis,1))) without Stab(R_(S_(4,k))^((Heis,1)))$.
    - *Characteristic-$2$ proper $S_4$ benchmark:* Naive 2-term $(t^(-2) + t^(-1))^(2^k)$ and $(t^(-4) + t^(-1))^(2^k)$ lie in $wp(K_2)$. The minimal proper char-$2$ spoof $S_(4,k)^((2)) := (t^(-4) + t^(-2) + t^(-1))^(2^(k-2)) in.not wp(K_2)$ ($k >= 2$) obeys the *exact same transition*: literal collision at $k = 2$ and literal stabilizer break at all $k >= 3$ via $h_H (2, k)$.
    - *Universal $K^(p^(k-2))$ Frobenius-Sum Stabilizer Law (Zero Definable Separation):* For *every* prime $p >= 2$, every $k >= 2$, and *every* $y_0 in K$ of pole depth $p^2$ (simultaneously covering $H_k$, odd-$p$ $S_(4,k)$, and char-$2$ $S_(4,k)^((2))$!), setting $y := y_0^(p^(k-2))$ gives $(sum_(j=0)^(k-2) y_0^(p^j))^(-1) in Stab(R_y^((Heis,1)))$! Dimension, valuation spectra, $Stab inter K^p$ spectra, and $Stab inter mfrak^(p^k + 1)$ match identically through $p = 3, k = 4$ ($d = 81$) and $p = 2, k = 5$ ($d = 32$) #pv.
  + *5-Equation Cross-Coupled Heisenberg Decoupling on $K^(p^(11)) without Ocal$:* Uniformly for all $p >= 2$, $y = y_0^(p^(11)) in K^(p^(11)) without Ocal$ ($d_0 = -v(y_0) >= 1$), and targets $c_1, c_2, c_3, c_5$ of depth $B < p d_0$, a single witness $w != 0$ (at universal scale $alpha = 1 + 1\/p + 1\/p^2 in (1 + 1\/p, (p+1)\/(p-1))$) solves all four Wave-4 equations *plus cross-coupled $Hcal_p (w y, w^(-1) y, c_5)$* simultaneously (`heis_twoscale_5eq_Kp11`), rendering all 5 equations indistinguishable across $H$ and $S_1$--$S_4$.
  + *Arbitrary Depth-$D$ Nonlinear Frobenius Invariance & $UT_(D+1)$ Tower Decoupling on $K^(p^(2D+3)) without Ocal$:* For *every* $p >= 2$ and *every* depth $D >= 1$, arbitrary nonlinear strictly-triangular polynomial towers $wp(z_i) = F_i (z_0, dots, z_(i-1))$ are Frobenius-invariant (`triPolyTower_frob_pow_iff`), and depth-$D$ nilpotent chains linearize and collapse (`nilpChain_small_fst_linearize`, `nilpChain_small_collapse`). Moreover, for every $y = y_0^(p^(2D+3)) in K^(p^(2D+3)) without Ocal$, every Frobenius-lifted upper-triangular matrix $A_0$ with super-diagonal $y_0$ and entry depths $<= d_0$, and arbitrary targets $c_1, dots, c_(D-1), c_"rec"$ of depth $B < p d_0$, a single $w != 0$ simultaneously solves the full cross-coupled $UT_(D+1)$ tower $wp(z_0) = w y, med wp(z_i) = sum_(j < i) z_j A_(0,i,j)^(p^(2D+3)) + c_i$ alongside $Hcal_p (w^(-1) y, y, c_"rec")$ and $Hcal_p (w^(-1) y, w^(-1) y, 0)$ (via a finite $(D-1)$-step perturbation + forward $mfrak$-root cascade with zero infinite series).
  + *Closure of All Four Collision-Zone & Moving-Depth ($c = t y$) Escape Hatches:*
    - *Unbounded cross-coupled Hensel surjectivity:* For every $p >= 2$, $y != 0$, and *arbitrary* $c in K$ (zero bound, including $c = t y, t y^2$), $exists w != 0, med Hcal_p (w y, w^(-1) y, c)$ (via constructive finite $(p-1)$-th root approximation).
    - *Linear coset shift:* $Hcal_p (u y, y, f y) <==> Hcal_p ((u + y^(-1) wp(f)) y, y, 0)$, reducing $c = t y$ to an affine translate of $R_y^((Heis, 1))$.
    - *Sharp valuation-trapping wall & uniform 0-solution collapse:* For every $p >= 2$ and $y = y_0^p in K^p without Ocal$ of depth $d = p d_0 >= 3$, every nonzero solution $w$ of the symmetric pair $Hcal_p (w y, y, t y) and Hcal_p (w^(-1) y, y, t y)$ is *strictly trapped* in $-(d + 1) <= v(w) <= d + 1$ (`heis_ty_pair_trapped`, genuinely blocking all deep two-scale witnesses!)---*yet* exhaustive search over the entire trapped band finds *0 solutions uniformly across $H, S_4, S_3, S_1$* (all $2^(14) = 16,384$ unit masks at $p = 2, d = 6$, plus $d = 4, 8$) #pv.
    - *Remaining collision-zone & slice kills* #pv: Odd-$p$ shifted $W_2$ $(w - u, u - u^2 w^(-1))$ decouples cleanly for all odd $p >= 3$ via 3-stage lifting at $alpha = 3\/2$; Heisenberg collision-zone $w = 1 + u in 1 + mfrak$ collapses identically ($K_("coll", 1)$ matches between $H, S_4$, and $Hcal_p ((1+u) y, u y, c)$ attains full linear rank up to depth $Theta(d)$ across $H, S_4, S_3, S_1$); $W_2 (u y, t y)$ and multi-degree slices $([u^2 y]_1, [u^3 y]_1)$ collide identically at $p = 3, 5$ ($d = 9, 25, 27$) and flood asymptotically at $p = 2, d = 32$ (all four candidates explode to $16$ fiber values).
]

== Layers 3 & 4: Arithmetic Geometry Sealed --- Split-Multiplicative Tate Curves $E_a$ & Rank-$2$ Drinfeld Modules $phi_T$ (Waves 1, 2, 4)

Wave 1 proved a *$Qp$ characteristic-independence litmus wall* on the split-multiplicative Tate curve $E_a : y^2 + x y = x^3 + a$ ($v(a) = n > 0$, including $p = 2, 3$); Wave 2 sealed the genuinely char-$p$ infinite-dimensional $p^k$-descent quotient $E_a (K)\/[p^k] E_a (K) tilde.equiv K^times \/ chevron.l (K^times)^(p^k), q(a) chevron.r$; and Wave 4 factored the sole char-$p$-only escape hatch---rank-$2$ Drinfeld modules---directly back into $2$-step Heisenberg:

#theorem(title: "Split-Multiplicative Tate Curves " + $E_a$ + ": Unconditional " + $V_2, V_3$ + " Surjectivity & Node-Chart Closure", tag: lv)[
  + *All-Prime Frobenius & Unconditional Henselian $V_2, V_3$ Surjectivity:* Pure-field criteria determine the exact image of $F_p : E_a (K) -> E_(a^p) (K)$ for every prime $p$; over any char-$2$ or char-$3$ Henselian valued field, $V_2 : E_(a^2) (K) -> E_a (K)$ and $V_3 : E_(a^3) (K) -> E_a (K)$ are *unconditionally surjective across every stratum* (including midpoint $v(U) = n\/2$, $2$-torsion, and $E_a^0$).
  + *Zero-Error Char-$2$ Node-Chart Descent Law:* On the entire singular tube $E_a^sing (K) tilde.equiv \{U in mfrak : v(U) < n\}$, $P in [2] E_a (K) <==> U(P) in K^2 or a U(P) in K^2$ with zero error term and zero Tate series.
  + *Four N2 Closure Theorems:* $(1+mfrak)\/(1+mfrak)^(p^k)$ is completely uniform in $a$; $chevron.l q(a) chevron.r$ is blind to moduli coprime to $p$ (making $b_1 = J(t^(q r)), b_2 = J(t^(q r + p^k))$ indistinguishable for $p divides.not q$); and the char-$2$ descent-AS annihilator ideal collapses over $F2((t))$ to $mfrak^(2 floor((n-1)\/2) + 1)$ #pv (pure Presburger!).
]

#theorem(title: "Rank-2 Drinfeld Modules: Henselian Ore Factorization, All-" + $K$ + " Heisenberg Reduction, & Deep Erasure", tag: lv)[
  Over *any* Henselian char-$p$ valued field $(K, v)$, consider $phi_T (X) = theta X + g X^p + Delta X^(p^2)$ ($theta, Delta != 0$):
  + *All-Prime Henselian Ore Factorization:* Throughout the split-slope regime $v(Delta) + p v(theta) > (p+1) v(g)$ ($lambda := Delta theta^p \/ g^(p+1) in mfrak$), $W^(p+1) - W^p + lambda = 0$ yields a unique $U in 1 + mfrak$ ($v(U - 1) = v(lambda)$) and an exact Ore factorization $phi_T = psi_2 compose psi_1$ in $K\{tau\}$ with $psi_1 (X) = (theta\/g) U X + X^p$ and $psi_2 (Y) = (g\/U) Y + Delta Y^p$.
  + *Exact All-$K$ Reduction to $2$-Step Heisenberg:* Whenever both Ore factors split ($-gamma = c_1^(p-1)$, $-alpha\/Delta = c_2^(p-1)$), for *every* $y in K$ (arbitrarily deep poles and intermediate band!),
    $ y in phi_T (K) <==> Hcal_p (y\/(Delta c_2^p), M, 0), wide M := c_2 \/ c_1^p, quad M^(p-1) = (U - 1)^(-1), $
    with exact char-$2$ identity $M - (g^3\/(Delta theta^2) + 1) = lambda U^4 in mfrak$ and odd-$p$ Henselian bound $M - zeta mu^(-1) in wp(K)$.
  + *Deep $Ocal_K$-Slice $Delta$-Erasure & Supersingular Rigidity:* For $v(g) = 0, v(theta) > 0, v(Delta) > (p\/(p-1)) v(theta)$: non-split $psi_2$ erases $Delta$ identically on $Ocal_K$, and at $p = 2$, $y in phi_T (K) inter Ocal_K <==> g y\/theta^2 in wp_2 (K) or g y\/theta^2 + g^3\/(Delta theta^2) + 1 in wp_2 (K)$ (erasing $Delta$ whenever $g^3\/(Delta theta^2) + 1 in.not theta^(-2) Ocal_K + wp_2 (K)$). In the non-split / supersingular regime $(p+1) v(g) > v(Delta) + p v(theta)$ with $(p^2 - 1) divides.not (v(theta) - v(Delta))$, $phi_T$ has zero $T$-torsion and pure Presburger valuation behavior. _(Iterated $phi_(T^2)$ likewise collapses on $Ocal_K$ #pv.)_
]

// ==================== SECTION 5 ====================
= Errata Summary, Post-Wave-6 Frontiers, & Questions for Reaction

== Two Corrections to Note v1 (Retained for Reference)

#block(
  width: 100%,
  inset: (x: 9pt, y: 5.5pt),
  stroke: 0.6pt + rgb("#8c2f39"),
  fill: rgb("#fdf9f9"),
  radius: 2.5pt,
  breakable: false,
)[
  + *Erratum 1 --- $L^("eq")$ vs. $R_1^("eq")$ (Note v1 Prop. 1.7(3)):* By Theorem 3.3 ($L prec L((s^(QQ^((kappa)))))$ with unchanged countable $R_1$), *none* of $Gamma, L\/Ocal_L, RV, Bal$ is internal to $R_1$ inside $L^("eq")$; standalone pure-ring interpretability of $ZZ[1\/p]$ or $K_0 equiv Fp((t))$ inside $R_1^("eq")$ stays genuinely open, while the Six-Way Turing Equivalence is unaffected since $Th_(Loag)(ZZ[1\/p], 1)$ is independently decidable.
  + *Erratum 2 --- Witt Carry vs. Frobenius Invariance in $W_2$ (Note v1 Question N1):* Simultaneous Frobenius invariance $[F(x)]_2 = [x]_2$ holds *verbatim* in $W_2 (K)\/wp_2 (W_2 (K))$; what $S_1 (w_0, eta)$ breaks is *additive superposition* of first-coordinate lifts, while $[F^2 (x)]_2 = [x]_2$ powers the kill in Theorem 4.1(2).
]

== The Sharpened Post-Wave-6 Landscape & Three Updated Questions for Your Reaction

Wave 6 resolves *every* open technical caveat flagged in v3 across Frontiers A, B, and C, compressing the entire program onto three razor-sharp walls:
+ *Frontier B (Perfect Rank-$1$ $L$) --- Substantially Closed:* Multivariable all-length $W_n$ ($n >= 1$) on open polydisks (Theorem 1.1), the zero-gap general $(f_1, f_2, f_3)$ Heisenberg dichotomy with odd-$p$ quadratic resonance vs. char-$2$ cubic rescue (Theorem 1.4(2)), and Regime-I simultaneous 2-curve surjectivity (Theorem 1.4(3)) are all Lean-verified. Only higher-dimensional non-polydisk varieties and multi-row ($m >= 2$) uncollapsed coupled Heisenberg systems remain.
+ *Frontier A (Perfectoid / Truncated $R_1$) --- The Tier 1 vs. Tier 2 Fork ($R_1$ vs. $R_half$):* Nottingham Swan-conductor rigidity and sharp $k$-fold density (Theorem 2.4) reinforce the total collapse of Pheidas coding in $R_1$, while the 4-tier $omega$-Hahn hierarchy (Theorem 2.5) separates $R_1, R(M_(M 4)), R_hahn$ cleanly at $exists forall$---yet *every* tested invariant (including all $Phi_N$, $Theta_("Moore"_4)$, $IP\/TP2$, stabilizers, and $k$-fold density) collapses identically between $R_1$ and $R_half$, backed by explicit mutual embeddings $R_1 arrow.r.hook R_half arrow.r.hook R_1$! Determining whether $Th(R_1) = Th(R_half)$ is now the cleanest litmus test for any candidate non-$NIP$ axiomatization of $Th(R_1)$.
+ *Frontier C (Imperfect $Fp((t))$) --- Single Converged Wall:* On the *negative side*, all three Wave-4 Heisenberg caveats ($S_4$ stabilizers, 5-eq cross-coupled on $K^(p^(11))$, depth-$D$ $UT_(D+1)$ on $K^(p^(2D+3))$) and all four collision-zone / moving-depth ($c = t y$) escape hatches are closed (Theorem 4.3). On the *positive side*, unconditional parameterized $Fp(t)^h scripts(prec)_(exists forall_(d <= 3))^(Lval(t)) Fp((t))$ and the One-Sided $Sigma_3\/Pi_3$ Barrier (Theorems 3.4--3.5), together with the Compactness--Krasner $exists forall exists$ Barrier (Theorem 3.6(2)) and Cartier-depth-$2$ Abhyankar breakdown ($trdeg : 1 -> p^2 >= 4$), push *both* positive and negative sides onto the *exact same wall*: dimension-$>= 4$ Local Uniformization $LU_d$ over $Fp((t))$ vs. a $K$-true / $H$-false $exists forall exists$ separator that either breaks Krasner-openness (`hOpen`) on a compact domain or uses unbounded poles to drive unbounded Frobenius/Cartier iteration depth!

We would be deeply grateful for your reaction on three updated questions:

#openq("Q1", "Tier 1 vs. Tier 2 (" + $Th(R_1) = Th(R_half)$ + ") & Non-" + $NIP$ + " Axioms for " + $R_1$)[
  Given Theorem 2.4 (Nottingham fixed ring $R_1^(N(Fp)) = Fp plus.o plus.o.big Fp t^(1-1\/p^n)$ and sharp $k$-fold density), Theorem 2.5 ($Th_exists (R_1) = Th_exists (R_hahn)$, 3-way $exists forall$ separation of $R_1, R(M_(M 4)), R_hahn$, all-$N$ $Phi_N$), and Probe 1D's mutual embeddings $R_1 arrow.r.hook R_half arrow.r.hook R_1$ with $R_half models Phi_N$ for all $N >= 1$: do you expect $Th(R_1) = Th(R_half)$ (suggesting an axiomatization of $Th(R_1)$ insensitive to partial Artin--Schreier splitting along sparse odd ray classes), or can you see a higher-alternation / non-uniform ray-cardinality sentence separating Tier 1 from Tier 2?
]

#openq("Q2", "Escaping " + $exists forall_(d <= 3)$ + " & the Compactness--Krasner Barrier for " + $Fp(t)^h equiv Fp((t))$)[
  Given unconditional $Fp(t)^h scripts(prec)_(exists forall_(d <= 3))^(Lval(t)) Fp((t))$ (Theorems 3.4--3.5), the One-Sided $Sigma_3\/Pi_3$ Barrier, Finite-Christol-Rank Collapse (Theorem 3.6(1)), Cartier-depth-$2$ Abhyankar breakdown ($1 -> p^2 >= 4$), and the Compactness--Krasner $exists forall exists$ Barrier (Theorem 3.6(2)): do you view a *non-Krasner-open* (singular existential locus) compact-domain $exists forall exists$ formula as a genuine path to separating $Fp(t)^h$ from $Fp((t))$, or does the convergence of both sides reinforce $Fp(t)^h equiv Fp((t))$ (via $LU_d$ for $d >= 4$)?
]

#openq("Q3", "Past the Sealed Nilpotent Wall Over Imperfect " + $Fp((t))$ + ": Moving-Depth Non-Homogeneous Coding")[
  With abelian $W_1, W_2$, $5$-eq cross-coupled Heisenberg ($K^(p^(11))$), arbitrary depth-$D$ $UT_(D+1)$ towers ($K^(p^(2D+3))$), universal $K^(p^(k-2))$ $S_4$ stabilizers, Tate curves $E_a$, and rank-$2$ Drinfeld modules $phi_T$ all sealed (Theorems 4.1--4.5), the *sole* surviving mechanism that genuinely defeated two-scale Frobenius lifting is the non-Frobenius-homogeneous target $c = t y$, which trapped valuations strictly in $[-(d+1), d+1]$ (Theorem 4.3(4)) before collapsing uniformly to $0$ solutions. Do you see a non-Frobenius-homogeneous moving-depth template (with $t$ breaking $K^p$-homogeneity) that both traps valuations *and* retains non-trivial, spoof-separating solutions, or is the pure-field undecidability route now genuinely blocked?
]

#v(0.20em)

// ==================== BIBLIOGRAPHY ====================
#heading(level: 1, numbering: none)[References]
#set text(size: 8.3pt)
#set par(leading: 0.54em, spacing: 0.34em)

#let refrow(key, body) = (
  [*[#key]*#label("ref-" + key)],
  body,
)

#grid(
  columns: (4.6em, 1fr),
  column-gutter: 0.42em,
  row-gutter: 0.38em,
  align: (left, left),
  ..refrow("Abh56")[S. S. Abhyankar, _Local uniformization on algebraic surfaces over ground fields of characteristic $p != 0$_, Ann. of Math. *63* (1956), 491--526.],
  ..refrow("Abh66")[S. S. Abhyankar, _Resolution of singularities of embedded algebraic surfaces_, Academic Press, New York, 1966.],
  ..refrow("AF16")[S. Anscombe and A. Fehm, _The existential theory of equicharacteristic henselian valued fields_, Algebra & Number Theory *10* (2016), 665--683 (`arXiv:1501.04522`).],
  ..refrow("AK14")[S. Anscombe and J. Koenigsmann, _An existential $emptyset$-definition of $Fp[[t]]$ in $Fp((t))$_, J. Symbolic Logic *79* (2014), 1336--1343 (`arXiv:1306.6760`).],
  ..refrow("Art69")[M. Artin, _Algebraic approximation of structures over complete local rings_, Publ. Math. IHÉS *36* (1969), 23--58.],
  ..refrow("Chr79")[G. Christol, _Ensembles presque périodiques $k$-reconnaissables_, Theor. Comput. Sci. *9* (1979), 141--145.],
  ..refrow("CP08")[V. Cossart and O. Piltant, _Resolution of singularities of threefolds in positive characteristic I_, J. Algebra *320* (2008), 1051--1082.],
  ..refrow("CP09")[V. Cossart and O. Piltant, _Resolution of singularities of threefolds in positive characteristic II_, J. Algebra *321* (2009), 1836--1976.],
  ..refrow("CP19")[V. Cossart and O. Piltant, _Resolution of singularities of arithmetical threefolds_, J. Algebra *529* (2019), 268--535 (Thm. 1.1).],
  ..refrow("EGA4")[A. Grothendieck, _Éléments de géométrie algébrique IV: Étude locale des schémas et des morphismes de schémas_, Publ. Math. IHÉS *24* (1965), Prop. 7.8.3 & *32* (1967), Prop. 17.15.1.],
  ..refrow("Gre66")[M. J. Greenberg, _Rational points in Henselian discrete valuation rings_, Publ. Math. IHÉS *31* (1966), 59--64.],
  ..refrow("JK25")[F. Jahnke and K. Kartas, _Beyond the Fontaine--Wintenberger theorem_, J. Amer. Math. Soc. *38* (2025), no. 4, 997--1047 (`arXiv:2304.05881`).],
  ..refrow("Kar24")[K. Kartas, _Decidability via the tilting correspondence_, Algebra & Number Theory *18* (2024) (`arXiv:2001.04424`).],
  ..refrow("KK05")[H. Knaf and F.-V. Kuhlmann, _Abhyankar places admit local uniformization in any characteristic_, Ann. Sci. ÉNS *38* (2005), 833--846.],
  ..refrow("KP16")[F.-V. Kuhlmann and K. Pal, _The model theory of separably tame fields_, J. Algebra *447* (2016), 74--108 (`arXiv:1203.1645`).],
  ..refrow("Kuh04")[F.-V. Kuhlmann, _Places of algebraic function fields in arbitrary characteristic_, Adv. Math. *188* (2004), 399--424.],
  ..refrow("Kuh10")[F.-V. Kuhlmann, _Elimination of ramification I: The generalized stability theorem_, Trans. Amer. Math. Soc. *362* (2010), 5697--5727.],
  ..refrow("Kuh16")[F.-V. Kuhlmann, _The algebra and model theory of tame valued fields_, J. Reine Angew. Math. *719* (2016), 1--43 (`arXiv:1304.0194`).],
  ..refrow("Lip78")[J. Lipman, _Desingularization of two-dimensional schemes_, Ann. of Math. *107* (1978), 151--207.],
  ..refrow("Neu54")[B. H. Neumann, _Groups covered by permutable subsets_, J. London Math. Soc. *29* (1954), 236--248.],
  ..refrow("Pop96")[F. Pop, _Embedding problems over large fields_, Ann. of Math. *144* (1996), 1--34 (Prop. 1.1).],
  ..refrow("Stacks")[The Stacks Project Authors, _Stacks Project_, `https://stacks.math.columbia.edu` (Tags `00TV` [Lemma 10.140.5], `038X` [Lemma 33.12.6], `0BX5`, `01KF`).],
)
