#set document(
  title: "On the First-Order Theory of F_p((t)): Dual-Track Progress Beyond the November 2026 Frontier",
  author: "Prepared for Mariana Vicaría",
)

#set page(
  paper: "us-letter",
  margin: (top: 0.88in, bottom: 0.88in, left: 0.95in, right: 0.95in),
  numbering: "1",
  number-align: center,
  header: context {
    if counter(page).get().first() > 1 [
      #set text(size: 8.5pt, fill: luma(100))
      #smallcaps[On the First-Order Theory of $FF_p ((t))$]
      #h(1fr)
      #smallcaps[Research Note --- November 2026]
      #v(-4pt)
      #line(length: 100%, stroke: 0.4pt + luma(180))
    ]
  },
)

#set text(
  font: "New Computer Modern",
  size: 10.1pt,
  lang: "en",
)

#show math.equation: set text(font: "New Computer Modern Math", size: 10.1pt)
#set par(justify: true, leading: 0.65em, first-line-indent: 0pt, spacing: 0.72em)
#set heading(numbering: "1.1.")

// Mathematical shorthand macros
#let Fp = $FF_p$
#let Fq = $FF_q$
#let F2 = $FF_2$
#let F3 = $FF_3$
#let Qp = $QQ_p$
#let Q2 = $QQ_2$
#let Zp = $ZZ_p$
#let Ocal = $cal(O)$
#let mfrak = $frak(m)$
#let Dfrak = $frak(D)$
#let Ecal = $cal(E)$
#let Tcal = $cal(T)$
#let Rcal = $cal(R)$
#let wp = $℘$
#let varpi = $pi.alt$
#let perf = $sans("perf")$
#let hahn = $sans("Hahn")$
#let sing = $sans("sing")$
#let prim = $sans("prim")$
#let TP2 = $sans("TP")_2$
#let Stab = $op("Stab")$
#let Ann = $op("Ann")$
#let Tr = $op("Tr")$
#let disc = $op("disc")$
#let conv = $op("conv")$
#let res = $op("res")$
#let Th = $op("Th")$
#let lcm = $op("lcm")$
#let Der = $op("Der")$
#let Aut = $op("Aut")$
#let RV = $op("RV")$
#let GL = $op("GL")$
#let equivT = $scripts(equiv)_T$
#let leT = $scripts(<=)_T$
#let Lval = $cal(L)_("val")$
#let Lring = $cal(L)_("ring")$
#let Loag = $cal(L)_("oag")$

// Clean clickable citations
#let c(k) = link(label("ref-" + k))[[#k]]
#let cs(a, b) = [#link(label("ref-" + a))[[#a]], #link(label("ref-" + b))[[#b]]]

// Subtle verification badges (non-intrusive for pen-and-paper reading)
#let lv = [#h(0.35em)#box[#text(size: 8pt, fill: rgb("#2d5a3c"), weight: "regular", style: "normal")[\[#smallcaps[Lean-verified]\]]]]
#let pv = [#h(0.35em)#box[#text(size: 8pt, fill: rgb("#4a5568"), weight: "regular", style: "normal")[\[#smallcaps[paper + comp.]\]]]]

// Theorem counter reset per section
#let thm-counter = counter("thm")

#show heading.where(level: 1): it => {
  thm-counter.update(0)
  v(1.1em, weak: true)
  block(breakable: false)[
    #set text(size: 11.8pt, weight: "bold")
    #it
    #v(0.18em)
  ]
}

#show heading.where(level: 2): it => {
  v(0.82em, weak: true)
  block(breakable: false)[
    #set text(size: 10.4pt, weight: "bold")
    #it
    #v(0.12em)
  ]
}

// Theorem-like environments (kept intact across page breaks)
#let env-box(kind, title: none, tag: none, accent: rgb("#2b4c7e"), bg: rgb("#f7f9fc"), italic: true, breakable: false, body) = {
  thm-counter.step()
  block(
    width: 100%,
    inset: (left: 9pt, right: 8pt, top: 6pt, bottom: 6pt),
    stroke: (left: 2pt + accent),
    fill: bg,
    radius: (right: 2pt),
    breakable: breakable,
    above: 0.75em,
    below: 0.75em,
  )[
    #strong[#kind #context {
      let s = counter(heading).get().first()
      [#s.#thm-counter.display()]
    }]#if title != none [ (#title)]#strong[.]#if tag != none [#tag]
    #h(0.25em)
    #if italic [#emph(body)] else [#body]
  ]
}

#let theorem(title: none, tag: none, breakable: false, body) = env-box("Theorem", title: title, tag: tag, breakable: breakable, body)
#let proposition(title: none, tag: none, breakable: false, body) = env-box("Proposition", title: title, tag: tag, accent: rgb("#3b6064"), bg: rgb("#f7faf9"), breakable: breakable, body)
#let corollary(title: none, tag: none, breakable: false, body) = env-box("Corollary", title: title, tag: tag, accent: rgb("#3b6064"), bg: rgb("#f7faf9"), breakable: breakable, body)
#let counterexample(title: none, tag: none, breakable: false, body) = env-box("Counterexample", title: title, tag: tag, accent: rgb("#8c2f39"), bg: rgb("#fdf7f7"), italic: false, breakable: breakable, body)
#let remark(title: none, body) = {
  thm-counter.step()
  block(above: 0.62em, below: 0.62em, breakable: true)[
    #emph[Remark #context {
      let s = counter(heading).get().first()
      [#s.#thm-counter.display()]
    }]#if title != none [ (#title)]#emph[.]#h(0.3em)#body
  ]
}
#let proof(title: "Proof", body) = {
  block(above: 0.35em, below: 0.75em, breakable: true)[
    #emph[#title.]#h(0.35em)#body #h(1fr) $square$
  ]
}

#let openq(label-str, title, body) = {
  block(
    width: 100%,
    inset: (x: 10pt, y: 7pt),
    stroke: 0.7pt + rgb("#b07d2b"),
    fill: rgb("#fffcf5"),
    radius: 3pt,
    breakable: false,
    above: 0.72em,
    below: 0.72em,
  )[
    #text(weight: "bold", fill: rgb("#7c5310"))[#label-str --- #title.] #body
  ]
}

// ==================== TITLE BLOCK ====================
#align(center)[
  #text(size: 14.8pt, weight: "bold")[
    On the First-Order Theory of $Fp((t))$:\
    Dual-Track Progress Beyond the November 2026 Frontier
  ]
  #v(0.28em)
  #text(size: 10.2pt, style: "italic", fill: luma(60))[
    With a Closing Note on Mixed-Characteristic $(0,p)$ Imaginary Ax--Kochen--Ershov
  ]
  #v(0.38em)
  #text(size: 9.4pt)[
    Research Note for Mariana Vicaría #h(0.8em)$dot.c$#h(0.8em) 28 November 2026
  ]
]

#v(0.45em)

// ==================== EXECUTIVE OVERVIEW ====================
#block(
  width: 100%,
  inset: (x: 11pt, y: 8pt),
  stroke: 0.6pt + luma(160),
  fill: luma(250),
  radius: 2pt,
)[
  *Executive Summary & Honest Calibration.*
  The complete pure-ring first-order theory $Th(Fp((t)))$ remains open in both directions: this note reports neither a decision procedure nor an undecidability proof. Starting strictly from the November 25 baseline review and the Jahnke--Kartas tilting framework #cs("JK25", "Kar24"), we ran two *strictly independent* positive (decidability) tracks and two negative (undecidability) tracks, followed by an independent mathematical and formal audit. Four headline advances emerge:
  + *Perfectoid Collapse & Imperfect Ferocity (Section 1).* All six perfectoid/tilted theories---$Qp(p^(1\/p^oo))$, $Qp(zeta_(p^oo))$, $Fp(t)^(h,perf)$, $Fp((t))^perf$, $Fp((t))^(perf, and)$, and the semiperfect chain ring $R_1 = Fp[t^(1\/p^oo)]\/(t)$---are mutually Turing-equivalent, and $R_1$ already separates from the decidable tame Hahn truncation at a single parameter-free $exists forall$ ring sentence $Theta'_("AS")$. Meanwhile, the standard coarsening $(N, w)$ of $N succ Fp((t))$ is *completely defectless* ($d_w = e_w = 1$); tameness and $"Wild"_1$ fail solely via _ferocity_ (purely inseparable residue extensions forced by an explicit Hasse--Arf different floor).
  + *Resolution of the Coupled Multi-Row Artin--Schreier Open Boundary (Section 2).* Over any perfect rank-$1$ characteristic-$p$ valued field $(L,v)$ with $mfrak_L subset.eq wp(L)$, the joint image of _any_ $m$ coupled polynomial Artin--Schreier rows $y_i^p - y_i = f_i (x)$ on an open ball $B^circle.small (x_0,r)$ is _precisely_ an affine $Fp$-subspace (no nonlinear coupling survives, even at resonant boundaries). Over imperfect $F3((t))$, however, $(X, X^2)$ on $B^circle.small (t^(-2), -2)$ cuts out a genuine non-affine quadratic hypersurface.
  + *Universal $K^p$ Collapse & Two-Scale Reciprocal-Linear Decoupling (Section 3).* Attacking moving marked Artin--Schreier multipliers (Referee Rec. A), we prove that $R_y + R_z$ collapses uniformly across all of $K^p without Ocal$, and discover a two-scale reciprocal-linear Moore decoupling mechanism defeating strengthened nested collision-zone probes on all of $K^(p^6) without Ocal$.
  + *The $Qp$ Characteristic-Independence Litmus Wall for Tate Curves (Section 4).* Attacking split-multiplicative Tate curves $E_a : y^2 + x y = x^3 + a$ (Referee Rec. B), we prove that the entire characteristic-agnostic $E_a$ / node-chart / component-group package holds verbatim in decidable $Qp$ (including $p=2,3$), forcing any viable divisibility bridge into strictly characteristic-$p$, unbounded-period phenomena; we also obtain closed-form characteristic-$2,3$ Verschiebung maps and sharp periodicity/Kummer barriers.

  Although run in strict isolation, both sides unexpectedly converged onto the same engine---*Moore linearized-polynomial decoupling vs. rigid integer-valuation imperfection* (Section 5)---leaving four sharp, falsifiable next questions (*P1*, *P2*, *N1*, *N2*) for your guidance. Section 6 appends a short note on our parallel work on *Mixed-Characteristic $(0,p)$ Imaginary AKE*. Results marked #smallcaps[Lean-verified] have complete, axiom-audited machine proofs (no gaps or non-standard axioms); other results are pen-and-paper proofs corroborated by exact computation.
]

#v(0.25em)

// ==================== SECTION 1 ====================
= Positive Track I: Jahnke--Kartas Tilting, $R_1$, and Imperfect Coarsening

#block(breakable: false)[
  Let $K = Fp((t))$, $H = Fp(t)^h$, $P = K^perf = union.big_(n >= 0) Fp((t^(1\/p^n)))$, $H^perf = Fp(t)^(h,perf)$, and $L = hat(P)$, equipped with the $t$-adic valuation $v_t$ (we use additive valuations $v$ throughout this note). Define the countable semiperfect local chain ring
  $ R_1 := Fp[t^(1\/p^oo)] \/ (t) = union.big_(n >= 0) Fp[t^(1\/p^n)] \/ (t). $
]

In the November 25 baseline review, combining Jahnke--Kartas #c("JK25") (Lemmas 4.1.1--4.1.2, Fact 3.3.13) with Kuhlmann's tame AKE theorem #c("Kuh16") established that $P$ and $L$ satisfy the recursive scheme $"Wild"_d$ (all $d >= 1$), are $t$-minimal and geometric, and neither define nor (for uncountable $K$ inside concrete $L$) interpret $K$. However, the recursive stratifier $T_p$ built from $"Wild"_d$ is incomplete and does not decide $P$ or $L$.

== Collapse of the Perfectoid Tilting Program to $R_1$

#theorem(title: "Six-Way Turing Equivalence")[
  For every prime $p$, the following six complete first-order theories are mutually Turing-equivalent:
  $ Th_(Lval)(Qp(p^(1\/p^oo))) equivT Th_(Lval)(Qp(zeta_(p^oo))) equivT Th_(Lval(t))(H^perf) equivT Th_(Lval(t))(P) equivT Th_(Lval(t))(L) equivT Th_(Lring)(R_1). $
  In particular, no complete recursively enumerable axiomatization is currently known for $Th(Qp(p^(1\/p^oo)))$ or $Th(Qp(zeta_(p^oo)))$, and finding one is algorithmically equivalent to axiomatizing the single countable characteristic-$p$ chain ring $R_1$.
]

#proof[
  By Jahnke--Kartas #c("JK25") (Cor. 5.2.2(i)), $(H^perf, v_t, t) prec (P, v_t, t) prec (L, v_t, t)$, giving equality along the characteristic-$p$ tower. Since $R_1 = Ocal_L \/ t Ocal_L$ is $emptyset$-interpretable in $(L, v_t, t)$, we have $Th_(Lring)(R_1) leT Th_(Lval(t))(L)$. Conversely, by the Jahnke--Kartas AKE principle for deeply ramified fields (#c("JK25"), §§4.4--5.1), $Th_(Lval(t))(L)$ is completely axiomatized by the r.e. class-$cal(C)$ axioms together with $Th_(Lring)(R_1)$ and the decidable theory $Th_(Loag)(ZZ[1\/p], 1)$, yielding $Th_(Lval(t))(L) leT Th_(Lring)(R_1)$.

  For the completion $F_1 := Qp(p^(1\/p^oo))^and equiv Qp(p^(1\/p^oo))$, the Fontaine kernel is generated by $xi_1 = p - [t] in W(Ocal_L)$, so $F_1$ is an $Fp[t]$-computable untilt of $L$; Kartas #c("Kar24") (Thm. A) gives $Th_(Lval)(F_1) leT Th_(Lval(t))(L)$, while $Ocal_(F_1)\/p Ocal_(F_1) tilde.equiv R_1$ is $emptyset$-interpretable in $(F_1, v_p)$. For $F_2 := Qp(zeta_(p^oo))^and equiv Qp(zeta_(p^oo))$, $F_2$ is an $Fp[s]$-computable untilt of $L = Fp((s))^(perf, and)$ via $epsilon = 1 + s^p$ and $xi_2 = Phi_p ([1+s])$, giving $Th_(Lval)(F_2) leT Th_(Lval(s))(L)$. For the reverse reduction at odd $p$, note the ramification subtlety: $v_p (zeta_(p^n)-1) = 1\/((p-1)p^(n-1))$, so $Ocal_(F_2)\/p Ocal_(F_2) tilde.equiv R_(p-1) := Fp[s^(1\/p^oo)]\/(s^(p-1))$ rather than $R_1$. Nevertheless, the principal ideal $(zeta_p - 1) Ocal_(F_2) = \{x in Ocal_(F_2) : (p-1) v_p (x) >= v_p (p)\}$ is *$emptyset$-definable* in $(F_2, v_p)$, and its quotient is $Ocal_(F_2)\/(zeta_p - 1) Ocal_(F_2) tilde.equiv R_1$.
]

#remark(title: "Distinct untilts and distinct cutoffs")[
  Despite sharing the same tilt $L$ and value group $ZZ[1\/p]$, $Qp(p^(1\/p^oo)) equiv.not Qp(zeta_(p^oo))$ (for odd $p$, $zeta_p in.not Qp(p^(1\/p^oo))$; for $p=2$, $i in.not Q2(2^(1\/2^oo))$). Moreover, in equal characteristic $p$, changing the truncation cutoff from $t$ to $t^a$ ($p divides.not a$, $a >= 2$) changes the ring theory of $R_a = Ocal_L \/ t^a Ocal_L$: for surjective $v$, the condition $x^a in (pi) and forall y in Ocal, (y x^(a-1) in (pi) <==> y in (x))$ holds iff $a v(x) = v(pi)$ #lv, so $Phi_ell equiv exists x != 0 med (x^ell = 0 and Ann(x^(ell-1)) = (x))$ separates $R_ell$ from $R_1$ for every prime $ell != p$.
]

== The Exact $exists$ vs. $exists forall$ Logical Gap on $R_1$

While Kartas #c("Kar24") (Thm. B) proved that $Th_exists^(Lring)(R_1)$ is unconditionally decidable---transparently, because density of $ZZ[1\/p]$ embeds $Fp[u]\/(u^N)$ into $R_1$ for every $N >= 1$, whence $Th_exists^(Lring)(R_1) = union.big_(N >= 1) Th_exists^(Lring)(Fp[u]\/(u^N))$ reduces directly to Anscombe--Fehm's unconditional existential decidability of $(Fp((t)), v_t)$ #c("AF16")---this collapses already at *one quantifier alternation* ($exists forall$, parameter-free):

#proposition(title: "Sharp " + $exists forall$ + " Separation from the Tame Hahn Truncation", tag: lv)[
  Let $M_hahn = Fp((t^(ZZ[1\/p])))$ be the tame Hahn field (which satisfies all axioms of $T_p$, has $k = Fp$, $Gamma = ZZ[1\/p]$, and is decidable by Kuhlmann #c("Kuh16")), with truncation ring $R_hahn = Ocal_(M_hahn) \/ t Ocal_(M_hahn)$. Consider the parameter-free $exists forall$ ring sentence
  $ Theta'_("AS") equiv exists varpi, forall z, med (varpi^p = 0 and z^p - varpi^(p-1) z != 1). $
  Then $R_1 models Theta'_("AS")$, whereas $R_hahn models not Theta'_("AS")$.
]

#proof[
  In $R_1$, take $varpi = t^(1\/p)$. Any lift $Z in k[t^(QQ_(>= 0))]$ (for _any_ characteristic-$p$ field $k$, proved in Lean) of a root of $z^p - t^(1-1\/p) z equiv 1 mod t$ is forced by induction on $m >= 0$ to have nonzero coefficient at every $gamma_m = 1\/p - 1\/p^(m+1) in [0, 1\/p)$, since $p gamma_(m+1) = (1 - 1\/p) + gamma_m = 1 - 1\/p^(m+1) < 1$, contradicting finiteness of $op("supp")(Z)$.

  Conversely, in $R_hahn$, let $varpi in R_hahn$ satisfy $varpi^p = 0$, lifting to $tilde(varpi) in Ocal_(M_hahn)$ with $v(tilde(varpi)) >= 1\/p$. If $varpi = 0$, $z = 1$ solves the equation. If $v(tilde(varpi)) > 1\/p$, the _finite_ sum $z = sum_(k=0)^N tilde(varpi)^(1 - p^(-k))$ satisfies $z^p - tilde(varpi)^(p-1) z = 1 - tilde(varpi)^(p - p^(-N)) equiv 1 mod t$ once $(p - p^(-N)) v(tilde(varpi)) >= 1$. Finally, if $v(tilde(varpi)) = 1\/p$, write $tilde(varpi) = u t^(1\/p)$ ($u in Ocal_(M_hahn)^times$) and let $a_(<0)$ be the strictly negative-support part of $u^(-p) t^(-1)$. Since $S = op("supp")(a_(<0)) subset (-oo, 0)$ is well-ordered, $union.big_(k >= 1) p^(-k) S$ is well-ordered with finite multiplicities, so $y := sum_(k=1)^oo a_(<0)^(1\/p^k) in M_hahn$ exists with $v(y) = -1\/p$ and $y^p - y = a_(<0) equiv u^(-p) t^(-1) mod Ocal_(M_hahn)$; setting $z := u t^(1\/p) y in Ocal_(M_hahn)^times$ yields $z^p - varpi^(p-1) z equiv 1 mod t$.
]

#remark(title: "Why finite layers do not pass to the limit")[
  Although each finite layer $K_n = Qp(p^(1\/p^n))$ is uniformly decidable, for any non-principal ultrafilter $cal(U)$ on $NN$ we have $product_(cal(U)) K_n equiv.not Qp(p^(1\/p^oo))$: its value group $product_(cal(U)) ZZ$ is a $ZZ$-group (not $p$-divisible), and $product_(cal(U)) Fp[u]\/(u^(p^n))$ is not semiperfect---in fact its quotient by $inter.big_(k >= 1) (u^k)$ is $Fp[[u]]$, encoding the _imperfect_ field $Fp((u))$ rather than $L$. What $T_p$ misses for $R_1$ is precisely the nonabelian wild ramification encoded in the free pro-$p$ wild inertia $hat(F)_omega (p)$ of $G_L tilde.equiv G_K$ (together with $R_1$'s $TP2$ structure).
]

== Exact Structure of the Standard Coarsening of $N succ Fp((t))$: Defectlessness vs. Ferocity

Let $(N, v_N) succ (K, v_K)$ be a $|K|^+$-saturated elementary extension of $K = Fp((t))$, let $Delta := conv_(Gamma_N)(Gamma_K) = ZZ dot.c v_N (t)$, and let $w := v_N \/ Delta$ be the standard coarsening ($Ocal_w = Ocal_(v_N)[1\/t]$, $mfrak_w = inter.big_(m >= 1) t^m Ocal_(v_N)$).

#theorem(title: "Complete Defectlessness of the Standard Coarsening " + $(N, w)$)[
  + $(N, w)$ is Henselian of characteristic $p$ (proved in Lean for convex coarsenings in all characteristics #lv).
  + The value group $Gamma_w = Gamma_N \/ Delta$ is *completely divisible* (a nontrivial $QQ$-vector space) #lv, so $e_w (E\/N) = 1$ for every finite extension $E\/N$.
  + The residue field $k_w = Ocal_w \/ mfrak_w$ is *literally equal to $K = Fp((t))$* (with coefficient field $K subset Ocal_(N,w)$ and induced valuation $overline(v)_N = v_t$).
  + $(N, w)$ is *completely defectless*: every finite extension $E\/N$ (separable or inseparable) satisfies $d_w (E\/N) = 1$, $e_w (E\/N) = 1$, and $[k_(E,w) : k_w] = [E : N]$.
]

#proof[
  (1) and (2) hold because Henselianity passes to convex coarsenings and $Gamma_N$ is a $ZZ$-group with least positive element $v_N (t) in Delta$. For (3), finiteness of $k_(v_N) = Fp$ gives unique standard digits $c_i in Fp$ for every $b in Ocal_(v_N)$ with $b - sum_(i < m) c_i t^i in t^m Ocal_(v_N)$ for all $m in NN$, placing $b - sum_(i=0)^oo c_i t^i in mfrak_w$. For (4), completeness of $(K, v_K)$ makes $(K, v_K)$ defectless; for each fixed degree $n$, defectlessness of a Henselian DVR is first-order (Delon/Kuhlmann), hence transfers to $(N, v_N)$. By multiplicativity of defect under valuation composition $v_N = overline(v)_N compose w$, $1 = d_(v_N)(E\/N) = d_w (E\/N) dot.c d_(overline(v)_N)(k_(E,w)\/k_w)$, forcing $d_w (E\/N) = 1$.
]

Thus, contrary to naive expectation, $(N, w)$ has *zero defect extensions* (even the unique purely inseparable degree-$p$ extension $N(t^(1\/p))\/N$ has $f_w = p, d_w = 1$). Tameness and $"Wild"_1$ fail *solely via ferocity*---separable extensions whose residue extension over imperfect $k_w = Fp((t))$ is purely inseparable:

#theorem(title: "Sharp Different Floor, Ferocity, and Surviving " + $w$ + "-Unramified Extensions")[
  + *Refutation of $"Wild"_1$ on $K = Fp((t))$* #lv: For every $r >= 1$ with $p divides.not r$, the separable Artin--Schreier extension $E_r = K(alpha_r)$ ($alpha_r^p - alpha_r = t^(-r)$) has uniformizer $pi_E$, exact Hasse--Arf jump $v_E (sigma(pi_E) - pi_E) = (r+1)\/p$, and for every integral primitive generator $u in Ocal_K [pi_E] = Ocal_(E_r)$,
    $ v_E (f_u ' (u)) >= ((p-1)(r+1)) / p --> oo quad (r -> oo). $
    Thus no fixed bound $v_K (t_0)$ witnesses $"Wild"_1$ even on separable cyclic degree-$p$ extensions. Moreover, $K^p$ has empty interior in $K$ #lv, directly witnessing failure of $t$-minimality.
  + *Cyclic degree-$p$ dichotomy in $(N, w)$* #lv: A reduced Artin--Schreier extension $alpha^p - alpha = a_0$ of conductor $r_a = -v_N (a_0) > 0$ ($p divides.not r_a$) is $w$-unramified iff $r_a in Delta$. If $r_a > Delta$, writing $r_a = r_0 + p gamma$ ($1 <= r_0 < p$, $gamma > Delta$) and $v_N (s) = gamma$, the normalized generator $z = s alpha in Ocal_(E,w)^times$ satisfies $z^p - s^(p-1) z = s^p a_0$, reducing mod $mfrak_(E,w)$ to $overline(z)^p = overline(s^p a_0) in.not K^p$: $E\/N$ is *$w$-ferocious* (for $a = (t s^p)^(-1)$, $k_(E,w) = K(t^(1\/p))$).
  + *4-Way Characterization of $w$-Unramified Separable Extensions:* For any finite separable $E\/N$ of degree $n$, the following are equivalent: (i) $E\/N$ is $w$-unramified; (ii) $v_E (Dfrak_(E\/N)) in conv_(Gamma_E)(Delta)$ (bounded fine different); (iii) $E tilde.equiv N times.o_K E_0$ descends to $K$; (iv) $w(disc(Ocal_(E,w)\/Ocal_(N,w))) = 0$ (well-defined because $Ocal_(E,w)$ is free over $Ocal_(N,w)$ by $e_w = d_w = 1$). In particular, *every finite extension $E\/N$ of degree prime to $p$ is $w$-unramified and descends to $K$*.
]

#align(center)[
  #block(breakable: false)[
    #table(
      columns: (auto, auto, auto),
      inset: 5pt,
      stroke: 0.4pt + luma(170),
      fill: (x, y) => if y == 0 { luma(240) } else { none },
      [*Property of $(N, w)$*], [*Perfect Hull $P = Fp((t))^perf$*], [*Imperfect $K = Fp((t))$*],
      [Value group $Gamma_w$], [$p$-divisible, torsion-free], [*Completely divisible* ($Gamma_N\/ZZ$)],
      [Residue field $k_w$], [Perfect, $P arrow.r.hook k_w$], [*Exactly $K = Fp((t))$* ($[k_w : k_w^p] = p$)],
      [Defect $d_w$ & ramification $e_w$], [$d_w = 1$, $e_w = 1$], [*$d_w = 1$, $e_w = 1$* (zero defect!)],
      [Residue extension $k_(E,w)\/k_w$], [Always separable], [Can be *purely inseparable (ferocious)*],
      [Tame / $"Wild"_d$ / $t$-minimal?], [Yes (all $d >= 1$)], [No ($"Wild"_1$ fails on separable AS; $K^p$ empty int.)],
    )
  ]
]

#proposition(title: "Mixed-Characteristic Lifting Barriers for Imperfect " + $K$)[
  + *Cohen ring $Ecal = op("Frac")(C(K)) = Zp((T))^and$:* By Anscombe--Jahnke #c("AJ22") and Anscombe--Koenigsmann #c("AK14") ($emptyset$-definability of $Fp[[t]]$ in $Fp((t))$), $Th_(Lring)(Fp((t))) equivT Th_(Lval)(Ecal, v_p) equivT Th_(Lval)(Ecal, v_2)$ where $v_2 = v_t compose v_p$ has finite residue field $Fp$ and dp-minimal value group $ZZ plus.o_("lex") ZZ$. However, $v_2 (p) = (1, 0)$ lies above $\{0\} plus.o ZZ$, so $(Ecal, v_2)$ is *infinitely ramified* with non-Artinian truncation ring $Ocal_(v_2)\/p Ocal_(v_2) = Fp[[t]]$ (hitting the exact Mixed-Char Counterexample of Section 6).
  + *Non-definability in $W(L)[1\/p]$:* Embedding $Ecal arrow.r.hook W(L)[1\/p]$ via a Teichmüller lift $T = [t]$, relative QE down to $W_m (L)$ (each $emptyset$-interpretable in pure $L$) makes $L$ purely stably embedded in $(W(L)[1\/p], v_p)$. Hence $Ecal$ is *not definable* in $(W(L)[1\/p], v_p)$ even with arbitrary finite parameters (else $K = res_(v_p)(Ecal inter W(Ocal_L))$ would be definable in $L$).
  + *Perfectoid untilts $F in \{Qp(p^(1\/p^oo))^and, Qp(zeta_(p^oo))^and\}$:* Coarsening an elementary extension of $F$ by $conv(v_F (F))$ yields an equicharacteristic-zero tame coarsening ($w(p)=0$), transferring $t$-minimality, geometricity, and countable ball-internality of $0$-dimensional imaginaries verbatim to $F$. Any hypothetical interpretation of a countable elementary copy $K_0 equiv Fp((t))$ in $L$ or $F$ must therefore live inside $0$-dimensional imaginaries of $R_1^("eq")$.
]

// ==================== SECTION 2 ====================
= Positive Track II: Coupled Polynomial Artin--Schreier Rows

The November 25 baseline summary solved the exact Artin--Schreier image of a *single* polynomial row $y^p - y = f(x)$ over $L = Fq((t))^(perf, and)$, and ended with the explicit open boundary: _"Controlling one row is not the same as controlling genuinely coupled rows with shared witnesses."_ We resolve this boundary completely over perfect $L$, and exhibit a sharp nonlinear obstruction over imperfect $K = Fq((t))$.

== Exact Multi-Row Affine Image Theorem Over Perfect Rank-1 Valued Fields

Let $(L, v)$ be *any* perfect field of prime characteristic $p$ with a nontrivial rank-$1$ additive valuation $v : L -> RR union \{+oo\}$ satisfying $mfrak_L subset.eq wp(L)$ (note: *completeness is not needed*, so the theorem covers both $Fq((t))^(perf, and)$ and $Fq((t))^perf$). For $f = sum_n a_n X^n in L[X]$, write each $n >= 1$ as $n = p^(e(n)) k(n)$ with $p divides.not k(n)$, and define the $Fp$-linear idempotent *Artin--Schreier reduction*
$ Rcal_X (f) := a_0 + sum_(n >= 1) a_n^(p^(-e(n))) X^(k(n)) in L[X], $
so $f - Rcal_X (f) in wp(X L[X])$. Say $f$ is _collapsed at radius $r in RR$_ if every term $b_j X^j$ ($j >= 1, p divides.not j$) of $Rcal_X (f)$ satisfies $v(b_j) + j r >= 0$; equivalently, the critical radius $rho(f) := max_(j >= 1, thin b_j != 0) (-v(b_j)\/j)$ satisfies $rho(f) <= r$. For $f_1, dots, f_m in L[X]$ and an open ball $B^circle.small (x_0, r) := \{x in L : v(x - x_0) > r\}$, define the *collapsed directional subspace*
$ V(x_0, r) := \{ c in Fp^m : rho(sum_(i=1)^m c_i f_i (x_0 + delta)) <= r \} <= Fp^m. $

#theorem(title: "Exact Coupled Polynomial Artin--Schreier Image Over " + $L$, tag: lv)[
  For every $m >= 1$, every $f_1, dots, f_m in L[X]$, and every open ball $B^circle.small (x_0, r) subset.eq L$, the joint image of $(f_1, dots, f_m)$ in $(L \/ wp(L))^m$ is *precisely* the affine $Fp$-subspace cut out by $V(x_0, r)$:
  $ \{ ([f_1 (x)], dots, [f_m (x)]) : x in B^circle.small (x_0, r) \} = \{ alpha in (L\/wp(L))^m : forall c in V(x_0, r), med sum_(i=1)^m c_i alpha_i = [sum_(i=1)^m c_i f_i (x_0)] \}. $
  In particular:
  + *No nonlinear coupling survives over $L$, even at resonant boundaries $r = rho(c)$.*
  + *Simultaneous non-resonant surjectivity:* Whenever $r < R_min (x_0) := min_(c != 0) rho(sum c_i f_i (x_0 + delta))$, every target tuple $alpha in (L\/wp(L))^m$ is realized simultaneously by one shared witness $x in B^circle.small (x_0, r)$.
  + *Shell-ball center-invariance:* For every shell ball $x = t^r (lambda + Z)$ ($v(x_0) >= r$), $V(x_0, r) = V(0, r)$ is independent of $lambda$, recovering the single-row trichotomy verbatim at $m = 1$.
]

#proof(title: "Proof architecture (bottom-up lexicographic induction)")[
  Inclusion ($subset.eq$) is immediate: if $c in V(x_0, r)$ and $v(delta) > r$, then every nonconstant term of $Rcal_delta (sum c_i f_i (x_0 + delta))$ has valuation $> 0$, hence lands in $mfrak_L subset.eq wp(L)$.

  For surjectivity, quotienting by $V(x_0, r)$ and translating to $x_0 = 0$ reduces to the non-resonant case $h_i (0) = 0$ with $V(0, sigma) = \{0\}$. Crucially, *naive top-down induction fails*: over $FF_5$, for $(t^(-1\/5) Z, t^(-2) Z^4, t^(-1) Z)$ ($rho = 1\/5, 1\/2, 1$), shifting $t^(-2) Z^4$ at a coarse $v(z_0) = 1\/2 - epsilon$ creates a linear term $4 t^(-2) z_0^3 delta$ of shifted critical radius $1\/2 + 3 epsilon > 1$ once $epsilon > 1\/6$, inverting the row order.

  Instead, we induct strongly on $m$ from the *bottom up* in the lexicographic pair $(rho(c), kappa(c))$, where $kappa(c) := max\{j : -v((Rcal_X h_c)_j)\/j = rho(c)\}$:
  - _Step 1 (Linear open-ball interpolation via Moore adjoints)._ Given $a_1, dots, a_m in L$ with $v(sum c_i a_i) < -sigma$ for all $c != 0$, form for each $j$ the iterated Moore linearized polynomial $L_d (Y) = sum_(r=0)^d beta_r Y^(p^r)$ ($d = m - 1$) vanishing on $Fp$-combinations of $\{a_i^(p^(-d)) : i != j\}$, and define its *adjoint* $Q(u) := sum_(r=0)^d (beta_r u)^(p^(d-r))$. Because $[a Q(u)] = [L_d (a^(p^(-d))) u]$ mod $wp(L)$ identically, $Z = Q(u)$ kills every coordinate $i != j$; taking $u = alpha_j^(p^(-N)) \/ L_d (a_j^(p^(-d)))$ for $N >> 0$ solves $[a_j Z] = [alpha_j]$ with $v(Z) > sigma$ via an ultrametric gap lemma. Applying $L_m$ to all $m$ vectors yields an exact-valuation kernel perturbation avoiding the $z_1 = 0$ zero-target trap.
  - _Step 2 (Bottom lexicographic block $V_1$)._ Let $tau_1 := min_(c != 0) rho(c) > sigma$, $K_1 := min_(rho(c)=tau_1) kappa(c)$ ($p divides.not K_1$), and let $V_1 <= Fp^m$ be the subspace of directions with $rho <= tau_1$ and all terms of degree $> K_1$ strictly subcritical at $tau_1$. Split $Fp^m = V_1 plus.o W_1$. Choose $epsilon > 0$ small relative to both the high-degree margin and the radius gap $delta tau$. Solve Block 1 at exact valuation $v(z_1) = tau_1 - epsilon'$ (directly by Step 1 + kernel perturbation if $K_1 = 1$; by linearizing $g_1 (z_("base") + delta_1)$ at $v(delta_1) > tau_1 + (K_1 - 3\/2) epsilon$ if $K_1 >= 2$, where all non-linear terms fall into $mfrak_L subset.eq wp(L)$).
  - _Step 3 (Freeze Block 1 and preserve $W_1$)._ Set $sigma_1 := tau_1 + (K_1 - 3\/4) epsilon'$. Every direction in $V_1$ is now collapsed at $sigma_1$, freezing Block 1 under any future perturbation $v(delta_2) > sigma_1$. Meanwhile, no nonzero $w in W_1$ can collapse at $sigma_1$: if $rho(w) > tau_1$, an elementary *3-line translation bound* (collapse of $h(z_1 + delta)$ at $sigma_1$ forces $rho(h) <= sigma_1 + (D-1)(sigma_1 - v(z_1)) < tau_1 + delta tau$) forbids collapse; if $rho(w) = tau_1$, then $K := kappa(w) > K_1$, so the shifted reduced linear term is strictly dominated by $K (Rcal_X h_w)_K z_1^(K-1)$ (even after Frobenius peelings from $n = p^e >= 2$), of valuation $-tau_1 - (K-1) epsilon' < -sigma_1$. Recurse on $W_1$ at radius $sigma_1$ and set $Z = z_1 + delta_2$.
]

#corollary(title: "Decidability of Boolean Combinations on Open Balls Over " + $L$)[
  For effectively presented inputs over $L$ (e.g., coefficients in a finite perfection layer $Fq((t^(1\/p^(n_0))))$ with valuation and AS-membership oracles), both positive existential systems $exists x in B^circle.small (x_0, r), med and.big_(i in I) f_i (x) - alpha_i in wp(L)$ and mixed positive/negative systems $exists x in B^circle.small (x_0, r), med (and.big_(i in I) f_i (x) - alpha_i in wp(L)) and (and.big_(j in J) f_j (x) - alpha_j in.not wp(L))$ are decidable. Indeed, each nontrivial negated clause $w_j = [alpha_j]$ cuts out a coset of *infinite index* (since $L\/wp(L)$ is infinite) inside the positive affine locus $A_I tilde.equiv (L\/wp(L))^d$, so by *B. H. Neumann's Lemma* (a group cannot be covered by finitely many cosets of infinite-index subgroups), the mixed system is solvable iff $A_I != emptyset$ and no single negated clause holds identically on $A_I$.
]

== Sharp Refutation Over Imperfect $K = Fq((t))$ and Coupled Angular Jets

Over imperfect $K = Fq((t))$, Theorem 2.1 *fails sharply* already for the simplest nonlinear pair $(X, X^2)$:

#counterexample(title: "Non-Affine Quadratic Coupling in " + $F3((t))$ + " and Cardinality 12 in " + $F2((t))$, tag: lv)[
  + Over $K = F3((t))$, let $f_1 (X) = X$, $f_2 (X) = X^2$, and consider $B^circle.small (t^(-2), -2) = \{x = t^(-2) + a t^(-1) + b + O(t)\}$. For each negative primitive index $k$ ($3 divides.not k$), the telescoping ray sum $psi_k (g) := sum_(e >= 0) g_(3^e k) in F3$ and constant term $g_0$ are Artin--Schreier invariants. Since $x^2 = t^(-4) + 2 a t^(-3) + (a^2 + 2 b) t^(-2) + O(t^(-1))$, *every* target pair $(alpha, beta) in F3((t))^2$ with $alpha equiv x$ and $beta equiv x^2 mod wp(K)$ satisfies the exact quadratic hypersurface law
    $ psi_(-2)(beta) = psi_(-1)(alpha)^2 + 2 alpha_0 mod 3. $
    Explicitly, $x_0 = t^(-2)$ and $x_1 = t^(-2) + t^(-1)$ yield images $v_0, v_1$ whose $F3$-affine combination $2 v_1 - v_0$ violates the quadratic law (the full active image has exact size $81 = 3^4$).
  + Over $F2((t))$, $(t^(-5) X, t^(-7) X^3)$ on $B^circle.small (t, 1)$ has exact truncated Artin--Schreier image cardinality *$12$* #pv --- not a power of $2$, hence not even equinumerous to any affine $F2$-subspace.
]

The conceptual mechanism is transparent: over $L$, fractional exponents $t^(-2 + epsilon)$ allow Moore polynomials to decouple linear and quadratic shifts inside $(-2, -1)$; over imperfect $K$, rigidity of $Gamma_K = ZZ$ forces $v(x - t^(-2)) >= -1$, locking $a t^(-1)$ and $b$ into the single integer collision $a^2 + 2 b$ at exponent $-2$.

Finally, extending the all-prime single-row angular-jet theorem of the November 25 baseline to $m+1$ coupled rows $y_i^p - t^((p-1)H) y_i + sum_(j=1)^(p-1) t^j x_(i,j)^p equiv F_i mod t^L$ over any finite field $k$ of characteristic $p$:

#proposition(title: "Coupled Multi-Row Angular-Jet Factorizations Over " + $k[[t]]\/(t^L)$, tag: lv)[
  At common depth $H$:
  - *Type B (shared free $p$-basis lanes $x_1, dots, x_(p-1)$, separate $y_0, dots, y_m$):* Solvability is equivalent to Row 0's trace cutoff ($L <= p H or Tr_(k\/Fp)(c_(p H)(F_0)) = 0$) _and_ $m$ unassisted $Fp$-linear AS difference equations $w_i^p - t^((p-1)H) w_i equiv F_i - F_0 mod t^L$ (codimension stabilizing at $(p-1)H + 1$ for $L > p H$).
  - *Type A (shared $y$, separate free lanes, common depth $H$):* Solvability is equivalent to Row 0's trace cutoff _and_ coefficient equality $c_(p n)(F_i) = c_(p n)(F_0)$ for all $p n < L$.
  - *Type A at distinct depths ($H_1 < H_2$)* #pv: Whenever $p H_1 < (p-1) H_2 < L$, row 2 pins $c_(H_1)(y)^p = c_(p H_1)(F_2)$, forcing the explicit non-trace Frobenius compatibility
    $ (c_(p H_1)(F_2) - c_(p H_1)(F_1))^p = c_(p H_1)(F_2). $
]

// ==================== SECTION 3 ====================
= Negative Track A: Moving Marked Artin--Schreier Multipliers

We turn to *Referee Recommendation A* of the November 25 referee summary. Recall the baseline anchor: let $Ocal = Fp[[t]]$, $mfrak = t Ocal$, $Q = K\/Ocal$, and $H := union.big_(n >= 0) F^n L_1 subset Q$ (where $L_1 = Fp dot.c t^(-1) mod Ocal$). The expansion $(K, H)$ has the exact many-one degree of full standard second-order arithmetic, and defining $H$ in pure $K$ would simultaneously refute $Fp(t)^h equiv Fp((t))$. For $y in K$, write the pure-ring definable zero-kernel $R_y := \{u in mfrak : u y in wp(K)\}$ and stabilizer $Stab(S) := \{h in Ocal : h S subset.eq S\}$.

In the November 25 notes, Cartier duality already established $Stab(R_y) = Fp + mfrak^(p floor((M-1)\/p)+1)$ and $R_y subset.eq R_z <==> z in Fp y + t^(-((M-1) mod p)) Ocal$ for a depth-$M$ pole $y$ (which we re-proved elementarily without duality and formalized in Lean, along with simultaneous $Ocal$-module orbit rigidity $R_(a y) = a^(-1) R_y$ and Hensel tame-power rigidity for $Q_(y,m) = \{u in mfrak : u^m y in wp(K)\}$, $p divides.not m$). We tested *twelve* classes of moving-multiplier, Frobenius-coupled, kernel-sum, kernel-intersection, and nested collision-zone probes against all mandatory §5A spoofs---non-$p$-power monomials $t^(-m)$, AS-equivalent spoofs $(t^(-1) + wp(t^(-d)))^(p^k)$, $K^p$-unit twists $(1 + c t^(p^r)) t^(-p^n)$, and multi-digit Frobenius iterates $(t^(-p) + t^(-1))^(p^k)$. *Every probe collapsed.* Three new unconditional theorems explain precisely why.

#theorem(title: "Exact Frobenius-Pullback Dichotomy", tag: lv)[
  Let $F^(-1)(R_y) := \{u in mfrak : u^p y in wp(K)\}$. For every $z in K$, $F^(-1)(R_(z^p)) = R_z$. By contrast, for every pole $y$ of depth $M >= 1$ with $p divides.not M$, $F^(-1)(R_y) = mfrak^(floor(M\/p)+1)$ is an exact ideal independent of $y$'s digits.
]

#theorem(title: "Universal " + $K^p$ + " Kernel-Sum Collapse", tag: lv)[
  For $M = p m_0$ ($m_0 >= 1$), set $N(M) := M - m_0$ if $p divides (M - m_0)$ and $N(M) := M - m_0 + 1$ otherwise, and define $Tcal_N := (mfrak inter Ocal^p) + mfrak^N$. Then for *every* pair $y = y_0^p, z = z_0^p in K^p without Ocal$ with $v(z) < v(y) = -M < 0$,
  $ R_y + R_z = Tcal_(N(M)), $
  completely independent of $z$ and of all digits of $y$ beyond $M$, with exact stabilizer $Stab(Tcal_N) = Ocal^p + mfrak^(N-p)$ whenever $N > p$. In particular, $R_(y^m) + R_(y^n) = Tcal_(N(m M))$ for all $1 <= m < n$.
]

#proof[
  For containment, scaling by $y_0 = c t^(-m_0)$ ($c in Ocal^times$) reduces to $y = t^(-M)$, where any $v_i != 0$ ($1 <= i < N(M)$, $p divides.not i$) produces a singleton primitive pole of $v t^(-M)$ at $-(M-i)$, impossible in $wp(K)$; since $c^(-p) Tcal_N = Tcal_N$, $R_y subset.eq Tcal_(N(M))$. For surjectivity, given $u = a^p + b in Tcal_(N(M))$, reduce $u y_0^p$ mod $wp(K)$ to a shallow representative $tilde(b)$ with $v(tilde(b)) >= 1 - m_0$. Setting $Delta := y_0 - y_0^p z_0 z_0^(-p)$ (which has exact valuation $-m_0$ since $v(z_0) < v(y_0)$), $w_1 := tilde(b) Delta^(-1) in mfrak$, $w_0 := -z_0 z_0^(-p) w_1 in mfrak$, $u_2 := w_0 + w_1^p$, and $u_1 := u - u_2$ gives $u_2 z_0^p equiv w_0 z_0^p + w_1 z_0 = 0$ and $u_2 y_0^p equiv w_0 y_0^p + w_1 y_0 = tilde(b) equiv u y_0^p mod wp(K)$, so $u_1 in R_y$ and $u_2 in R_z$.
]

Most decisively, we attacked the sole remaining open Artin--Schreier collision challenge from the November 25 marked Artin--Schreier collision note (§6): the $forall c exists d forall a exists b$ two-mark formula comparing $s = t^(-1)$ against $y$ via rational combinations of $(S, C, A)$ on colliding pairs $c = s + t^M, a = c + epsilon$. First, the three original §6 ratios $S\/(A-C), C\/(A-S), S C\/(A(A-C))$ are degree-$0$ homogeneous and are trivially bypassed in isolation by $d = y(c\/s)^(p^n), b = y(a\/s)^(p^n)$. Second, *even after strengthening §6 with inhomogeneous reciprocals $1\/(A-C), 1\/(A-S)$*---which on the collision zone forces a single inner variable $w := (b - d)^(-1) + u$ ($d = y + u^(-1)$) to solve four simultaneous linear and reciprocal Artin--Schreier equations---the probe still fails on all of $K^(p^6) without Ocal$:

#theorem(title: "Two-Scale Reciprocal-Linear Frobenius--Moore Decoupling", tag: lv)[
  Let $y = y_0^(p^6) in K^(p^6) without Ocal$ ($v(y_0) = -d <= -1$), let $M >= 1$, and fix any pole-depth bound $B >= 0$. Put $y_("base") := y_0^(p^2)$ (depth $d_y = p^2 d$).
  + There exists $u_("base")$ of pole depth $d_u >= 8 + 16 p(d_y + B)$ such that $u := u_("base")^(p^4) in K^(p^4)$ solves $[u] = [t^(-M)]$ and $[y u] = [t^(-(M+1))]$ (giving outer commitment $d_("pt") := y + u^(-1)$).
  + For *any* four targets $beta_1, beta_2, beta_3, beta_4 in K$ of pole depth $<= B$, there exists $w = zeta^(-p^2) + eta in K$ with $v(w) < v(u)$ solving all four coupled equations simultaneously:
    $ [w] = [beta_1], quad [y w] = [beta_2], quad [u^2 w^(-1)] = [beta_3], quad [y u^2 w^(-1)] = [beta_4]. $
]

#proof[
  Put $L := floor(3 d_u \/ 2)$, $u_2 := u_("base")^(p^2)$, and $y_2 := y_("base")^(p^2)$. First solve $[u_2^2 zeta] = [beta_3]$ and $[y_2 u_2^2 zeta] = [beta_4]$ via a #box[$3$-column] positive Moore system $zeta = zeta_0 + zeta_1^p + t^(p^2 L)$ of exact valuation $p^2 L$, and set $w_0 := zeta^(-p^2)$. Notice the *scale decoupling*: $w_0$ has giant pole depth $p^4 L approx (3\/2) U$ (where $U = p^4 d_u$), while its Swan conductor is at most $p^2 L approx (3\/(2p^2)) U$ because $w_0 in K^(p^2)$! Next solve $[eta] = [beta_1 - zeta^(-1)]$ and $[y eta] = [beta_2 - y_2 zeta^(-1)]$ via a #box[$2$-column] Moore system $eta = alpha_0 + alpha_1^p$ of pole depth $<= p(B + p^2 d_y + p^2 L) approx (3\/(2p)) U$. Setting $w := w_0 + eta$ preserves $[w] = [beta_1]$ and $[y w] = [beta_2]$ since $[w_0] = [zeta^(-1)]$ and $[y w_0] = [y_2 zeta^(-1)]$, while the nonlinear reciprocal perturbation $-y u^2 eta (w_0 w)^(-1)$ has valuation $>= 2 p^4 L - p^4 d_y - 2 p^4 d_u - p(B + p^2 d_y + p^2 L) >= 1$, falling straight into $mfrak subset.eq wp(K)$!
]

#remark(title: "Exact scope of the collision-zone defeat")[
  Two nuances audited by the referee should be kept sharp: (i) In the formalized statement, the bound $B$ is fixed before $d_("pt")$; in the full $forall c exists d forall a exists b$ quantifier order where $v(epsilon)$ can exceed $2M + 1$ after $d_("pt")$ is frozen, $(a - s)^(-1) equiv t^(-M)$ and $c(a-s)^(-1) equiv t^(-(M+1)) + 1 mod mfrak$, collapsing $beta_3, beta_4$ into $mfrak$ so pure $2$-slope linear Moore interpolation still defeats the unbounded tail on paper. (ii) Matching the quadratic terms $[y b_("pt")] = [s^2]$ is automatic at $p = 2$ (where $[y^2] = [y]$) for any AS-equivalent spoof $y_0 = t^(-1) + wp(t^(-d))$, whereas for odd $p >= 3$ one takes a multi-digit spoof $y_0$ simultaneously matching $[y_0] = [s]$ and $[y_0^2] = [s^2]$.
]

// ==================== SECTION 4 ====================
= Negative Track B: Split-Multiplicative Tate Curves $E_a$

We turn to *Referee Recommendation B* and push strictly beyond the November 25 post-referee Tate-curve note. For $a in mfrak without \{0\}$, consider the universal minimal integral Tate family
$ E_a : y^2 + x y = x^3 + a, $
which has $c_4 (E_a) = 1$, $Delta(E_a) = -a(1 + 432 a)$, $v(Delta) = v(a) = n > 0$, nodal reduction $y^2 + x y = x^3$ with unique singular point $(0,0)$ and split tangent cone $y(y+x) = 0$ in *every* characteristic (including $p = 2, 3$ and mixed characteristic $(0,2), (0,3)$), uniformly definable identity component $E_a^0 (K)$, and cyclic component group $Phi_a := E_a (K)\/E_a^0 (K) tilde.equiv ZZ\/n ZZ$. Uniformly defining unrestricted divisibility $v(a) divides v(b)$ (or the Grothendieck pairing zero locus $n divides i j$, which yields divisibility via annihilators and multiplication via $lcm(n, n+1) = n^2 + n$ #lv) would yield first-order arithmetic without needing $H$ or Artin--Schreier theory.

== The $Qp$ Characteristic-Independence Litmus Wall

Over *any* valued field $(K, v)$ of *any* characteristic (no Henselian, DVR, or $op("char") != 2, 3$ hypotheses), four characteristic-free Vieta chord/tangent identities prove that the formal group $E_a^1 (K)$ ($v(x) < 0$) and nonsingular locus $E_a^0 (K)$ ($v(x) <= 0$) are genuine subgroups $E_a^1 (K) <= E_a^0 (K) <= E_a (K)$ #lv. Over *any* Henselian valued field of *any* characteristic, the inverse node-chart equation $h(h+1)(1+2h) = d$ lifts uniformly via the *monic reciprocal polynomial*
$ H(W) = W^3 - W^2 - 3 d W - 2 d^2 quad (h = d\/w, thick w in 1 + mfrak), $
since $H(1) in mfrak$ and $H'(1) = 1 - 3d in Ocal^times$ in every characteristic (including $p = 2, 3$!). This gives a ring-definable bijection $E_a^sing (K) tilde.equiv \{(U, V) in mfrak^2 : U V = a\}$ intertwining negation with $(U, V) |-> (-V, -U)$ #lv, and exact leading addition law on components $i = v(U) in (0, n)$ #pv:
$ U(P_1 plus.o P_2) equiv cases(-U_1 U_2 & "if" i + j < n, +(U_1 U_2 \/ a) & "if" i + j > n) thick mod "higher order", $
landing in $E_a^0 (K)$ when $i + j = n$ (and in $E_a^1 (K)$ iff $U_1 U_2 equiv -a mod a mfrak$).

#theorem(title: $Qp$ + " Characteristic-Independence Litmus Obstruction")[
  Every characteristic-agnostic algebraic structure of $E_a$---invariants $c_4 = 1$, $v(Delta) = v(a)$, $E_a^1 (K) <= E_a^0 (K) <= E_a (K)$, the exact Hensel node chart $(x, y) <--> (U, V)$, Tate uniformization $E_a (K) tilde.equiv K^times \/ q(a)^ZZ$, and the cyclic component groups $Phi_a tilde.equiv ZZ\/v(a) ZZ$---holds *verbatim in $Qp$ for every prime $p$ including $p = 2$ and $p = 3$* (verified in Lean on concrete $Q2, QQ_3$ #lv). Since $Th(Qp)$ is decidable and its value group $ZZ$ is stably embedded as a pure Presburger group (no definable divisibility), *no characteristic-agnostic first-order formula built from $E_a$, its group law, $E_a^0$, the node chart, or shared-coordinate fibers $E_a times_(PP^1) E_b$ can define $v(a) divides v(b)$*.
]

== Characteristic-$p$ Probes and Three Sharp Structural Barriers

Forced into strictly characteristic-$p$ geometry by Theorem 4.1, we computed and tested explicit Frobenius, Verschiebung, and $q(a)$ probes:

#proposition(title: "Frobenius, Closed-Form Verschiebung, and Modular-Form Dichotomy")[
  + *Frobenius* #lv: For every prime $p$, $F_p (x, y) = (x^p, y^p)$ is a homomorphism $E_a (K) -> E_(a^p)(K)$ preserving and reflecting $E_a^0 (K)$ and acting on the node chart by $(U, V) |-> (U^p, V^p)$ ($i mod n |-> p i mod p n$).
  + *Closed-form Verschiebung ($p = 2, 3$):*
    - At $p = 2$ #lv: $E_a (K)[2] != 0 <==> a in K^2$; on $E_(a^2)$, $ker(V_2) = \{Ocal, (0, a)\}$ and
      $ V_2 (X, Y) = (X + a / X, thick Y + a + (a(X + Y + a)) / X^2) $
      satisfies $V_2 compose F_2 = [2]_(E_a)$ identically (proved in Lean) and $c_a (V_2 (P)) = c_(a^2)(P) mod n$.
    - At $p = 3$: on $E_(a^3)$, $ker(V_3) = \{Ocal, (-a, 0), (-a, a)\}$ is $K$-rational and
      $ V_3 (X, Y) = (X + a - a / (X + a) + a^2 / (X + a)^2, thick Y + a + a / (X + a) + (a(a+Y)) / (X+a)^2 + (a^2(a+Y)) / (X+a)^3) $
      maps $E_(a^3)(K) -> E_a (K)$ #lv and satisfies $V_3 compose F_3 = [3]_(E_a)$ and $c_a (V_3 (P)) = c_(a^3)(P) mod n$ (verified computationally to $O(t^(57))$ #pv).
  + *Mod-$p$ $J(q)$ dichotomy & formal-group depth collapse* #pv: From Jacobi's product identities, $J(q) = Delta(q)\/E_4 (q)^3$ satisfies $J(q)\/q in (K^times)^8$ ($p=2$) and $(K^times)^3$ ($p=3$), whereas $J(q)\/q in.not (K^times)^p$ for $p >= 5$ (e.g., $J(q)\/q equiv sum p(k) q^k mod (K^times)^5$ at $p=5$). Nevertheless, trying to extract $q(a)$ via maximal formal-group $p$-divisibility depth $D_p (a)$ collapses to $d_p (q(a)) - n = d_p (a) - n$ (where $d_p (f) := min\{m : p divides.not m, f_m != 0\} = v(d f \/ d t) + 1$) by the chain rule, because $q'(a) in Ocal^times$.
]

Three further barriers close off all remaining bounded-complexity Tate probes:

#theorem(title: "Three Barriers for Bounded-Complexity Tate Probes", tag: lv)[
  + *Uniform $(B, P)$-Periodicity Subgroup Barrier:* Because the node chart identifies component $i in (0, n)$ with the entire $Ocal^times$-orbit $\{U : v(U) = i\}$, every bounded-degree rational valuation inequality, Kummer test, one-row Artin--Schreier test, Boolean combination of finite curve images, and fixed-order $F^r, V^r$ pullback projects onto a uniformly $(B, P)$-piecewise-periodic subset of $(0, n)$ #pv. Combinatorially, for any uniform $(B, P)$, taking a prime $q > P$ and $n = q(B + 3)$ gives a cyclic subgroup $q ZZ\/n ZZ$ with strictly more than $B$ periodicity failures at shift $P$ #lv.
  + *All-$N$ Characteristic-$p$ Kummer Spoof (Including $p divides N$):* Unconditionally (without Henselian), $1 + mfrak$ is torsion-free in any valued field of characteristic $p$. Hence for *every* $N >= 1$ (including $p^r divides N$) and $w in (1 + mfrak) without \{1\}$, $s' = q^n w^N$ matches $s = q^n$ in valuation, fppf Kummer class in $K^times\/(K^times)^N$ (hence marked finite flat $N$-torsion group scheme $E_s [N] tilde.equiv E_(s')[N]$ and $F^k, V^k$ up to level $r$), and arbitrary relative precision, while remaining non-isogenous to $E_q$ (formalizing and strengthening §6 of the post-referee Tate note).
  + *Bounded-Period Character Vanishing:* Every homomorphism $chi : ZZ\/n ZZ -> A$ whose image has exponent dividing $B$ vanishes whenever $gcd(n, B) = 1$, obstructing bounded-period local duality realizations of the Grothendieck pairing.
]

// ==================== SECTION 5 ====================
= Cross-Track Synthesis & Four Next Questions for Guidance

Although the Positive and Negative tracks ran in complete isolation, they converged onto a single unified structural picture of $Fp((t))$:

+ *One Engine on Both Sides --- Moore Linearization vs. Rigid Integer Imperfection.* On the Positive Track, Theorem 2.1 proved that over perfect $L$, dense fractional valuations $ZZ[1\/p]$ allow Moore linearized-polynomial adjoints to completely linearize arbitrary coupled polynomial Artin--Schreier systems on open balls. Independently, on the Negative Track, Theorem 3.3 rediscovered the exact same Moore engine _inside imperfect $Fp((t))$:_ whenever an unconstrained existential quantifier can descend into $K^(p^N)$, Frobenius invariance $[x^(p^N)] = [x]$ decouples pole depth from Swan conductor and linearizes even reciprocal couplings $u^2 w^(-1)$. Conversely, *rigid imperfection ($Gamma_K = ZZ$, $t in.not K^p$) breaks this linearization wherever scales are pinned*---simultaneously creating the quadratic non-affine hypersurface in Counterexample 2.3, the Hasse--Arf different floor refuting $"Wild"_1$ in Theorem 1.6, and ferocity of the defectless coarsening $(N, w)$ in Theorem 1.5.
+ *The Characteristic-$p$ Funnel.* On the positive side, the entire mixed- and equal-characteristic perfectoid tilting program collapses to the single countable non-Artinian $TP2$ chain ring $R_1 = Fp[t^(1\/p^oo)]\/(t)$, with any reduction of $Fp((t))$ to $L$ or its mixed-char untilts trapped inside $0$-dimensional imaginaries of $R_1^("eq")$. On the negative side, the $Qp$ litmus wall and Theorems 3.3 & 4.3 eliminate every characteristic-agnostic Tate bridge, every fixed-level $N$-torsion/Verschiebung probe, and every unconstrained pure-$wp(K)$ moving-multiplier probe.

This sharpens the attack into *four concrete, falsifiable next questions*---we would love your instinct on which one(s) look most promising to pursue next:

#openq("P1", "Positive Frontier --- Axiomatizing " + $R_1$ + " & Coupled AS Beyond Open Balls")[
  By Theorem 1.1, axiomatizing $R_1 = Fp[t^(1\/p^oo)]\/(t)$ simultaneously decides $H^perf, P, L, Qp(p^(1\/p^oo))$, and $Qp(zeta_(p^oo))$. As a concrete intermediate step past Theorem 2.1, can we characterize the joint Artin--Schreier image over $L$ when (i) $x$ is restricted to a *positive-codimension curve* $g(x_1, x_2) = 0$, or (ii) simultaneous valuation bounds are placed on both $x$ and $y_1, dots, y_m$ (which directly probe $R_1$)?
]

#openq("P2", "Positive Frontier --- Ferocious AKE for " + $(N, w)$ + " and the " + $R_1^("eq")$ + " Loophole")[
  Because the standard coarsening $(N, w)$ of $N succ Fp((t))$ is already *completely defectless* with divisible $Gamma_w$ and residue field $k_w = Fp((t))$ (Theorem 1.5), can enriching $(N, w)$ with $p$-basis / Cartier-coordinate predicates control ferocious extensions into an imperfect relative AKE principle? Separately, can one prove that *no* imperfect characteristic-$p$ field (even countable!) is interpretable in $R_1^("eq")$, closing the last loophole for reducing $Th(Fp((t)))$ to $Th(L)$?
]

#openq("N1", "Negative Frontier --- Locked-Scale Nonlinear AS or Length-2 Witt " + $W_2 (K)\/wp(W_2 (K))$)[
  Because Theorem 3.3 kills unconstrained pure-$wp(K)$ moving-multiplier probes on $K^(p^6)$, any surviving Artin--Schreier undecidability attack must break pole-vs.-conductor decoupling---either by (a) harnessing *scale-locked nonlinear imperfect AS hypersurfaces* (building directly on Counterexample 2.3 where rigid integer valuation prevents $K^(p^N)$ decoupling), or (b) moving to *length-2 Artin--Schreier--Witt cohomology* $W_2 (K)\/wp(W_2 (K))$, where the Witt carry polynomial breaks $[x^p] = [x]$.
]

#openq("N2", "Negative Frontier --- Infinite-Dimensional Characteristic-" + $p$ + " Tate Descent")[
  To escape the $Qp$ litmus wall and Theorems 4.3(1)--(3) on $E_a$, the unique remaining corridor is an alternating formula coupling the *infinite-dimensional* characteristic-$p$ descent quotient $E_a (K)\/p E_a (K)$ (which is finite in $Qp$, hence invisible to the $Qp$ litmus test!) with $K\/wp(K)$ across pairs $(E_a, E_b)$---sitting at the exact intersection of Referee Recommendations A and B.
]

// ==================== SECTION 6 ====================
= Closing Note: Parallel Progress on Mixed-Characteristic $(0,p)$ Imaginary AKE

In parallel with the $Fp((t))$ decidability campaign, we also built and verified the algebraic, geometric-sort, coarsening, and counterexample foundation for *Imaginary Ax--Kochen--Ershov in finitely ramified mixed-characteristic $(0,p)$ Henselian valued fields*---extending Rideau-Kikuchi--Vicaría #c("RKV26") alongside Hils--Rideau-Kikuchi #c("HRK26") and De Mase #c("DeM26"). (To be fully transparent: the core model-theoretic relative-QE / definable-type saturation step remains isolated as an explicit type-coding hypothesis, matching the architecture of our equicharacteristic-zero formalization; everything listed below is proved unconditionally and machine-checked in Lean 4.)

+ *Sharp #box[$n$-th] Root Lifting Thresholds & Torsion-Freeness* #lv: Deriving full Newton--Hensel lifting directly from monic Henselianity (via the characteristic-free monic reciprocal polynomial), we show that $U_(v(p)) := \{x in K^times : v(x - 1) > v(p)\}$ is *completely torsion-free* for all primes $p$ and all ramification indices (sharp at $p = 2$ via $-1 in 1 + 2 ZZ_2$). Decomposing $n = p^r m$ ($p divides.not m$) and iterating #box[$p$-th] root lifting gives the sharp threshold
  $ m^*(p, n) := cases(v_p (n) + 1 & "if" p divides n, 0 & "if" p divides.not n) <= 2 v_p (n), $
  strictly sharper than naive Newton--Hensel ($2 v_p (n)$) for $v_p (n) >= 2$, giving $K^times\/(K^times)^n tilde.equiv RV_m \/ RV_m^n$ for all $m >= m^*(p, n)$. Concrete counterexamples certify exact sharpness: $1 + 2^(r+1) in.not (Q2^times)^(2^r)$ for *every* $r >= 1$, level-$1$ $RV_1$ fails in $Qp$ for every $p$ ($1 + p in.not (Qp^times)^p$), no $U_gamma$ ($gamma >= v(p)$) is ever $p$-divisible (ruling out Baer-criterion splitting even in $CC_p$), and a unified Artin--Schreier barrier at $(p\/(p-1)) v(p)$ shows $m^*(p,p)=2$ cannot drop to $1$ even for odd $p$ once $(p-1) divides e$ (e.g., $Qp(zeta_p)$).
+ *$Delta_p$-Coarsening Bridge to Equicharacteristic Zero* #lv: Under finite ramification (finiteness of the interval $[0, v(p)] subset Gamma$, independent of dp-minimality of $Gamma$), the convex subgroup $Delta_p tilde.equiv ZZ$ generated by the minimal positive value yields a coarsened valuation $(K, v_(Delta_p))$ whose residue field has *characteristic zero* and whose valuation ring is *Henselian*---placing $(K, v_(Delta_p))$ directly inside the equicharacteristic-zero framework of #c("RKV26").
+ *Sharp Power-Index Dichotomy (The $Qp^("unr")$ Trap)* #lv: Unlike equicharacteristic zero, bounded inertia ($[k^times : (k^times)^n] < oo$) plus dp-minimal $Gamma$ does *not* imply finiteness of $K^times\/(K^times)^p$ in mixed characteristic: for any finitely ramified mixed-char $(0,p)$ field with surjective $v$, $c |-> [1 + pi b(c)]$ gives an explicit injection $k arrow.r.hook K^times\/(K^times)^p$, forcing $K^times\/(K^times)^p$ to be *infinite* in $Qp^("unr")$ (despite $k = overline(Fp)$ and $Gamma = ZZ$!). Under finite ramification + Henselianity, we obtain the exact characterization
  $ (forall n >= 1, med [K^times : (K^times)^n] < oo) <==> (|k| < oo and forall n >= 1, med [Gamma : n Gamma] < oo). $
+ *Higher Geometric Sorts & Failure of Vieta Finite-Set Coding on $R_m$* #lv: The local rings $R_m = Ocal\/p^m mfrak$ are Artinian PIRs iff finitely ramified (infinitely ramified fields with strictly ascending valuation chains in $(0, v(p^m))$ yield non-Artinian $R_m$), every lattice reduction $Lambda\/p^m mfrak Lambda tilde.equiv R_m^n$ is free of rank $n$, and $GL_n (Ocal)\/(1 + p^m mfrak M_n (Ocal)) tilde.equiv GL_n (R_m)$ governs the higher torsor bundles $T_(n,m), B_(n,m)$ (with the primitive locus $T_(1,m)^prim tilde.equiv RV_m$). Crucially, *naive Vieta polynomial finite-set coding fails on $R_m$* because of nilpotents: in $ZZ\/p^3 ZZ tilde.equiv R_2 (Qp)$, the disjoint $2$-element subsets $\{0, p+p^2\}$ and $\{p, p^2\}$ share the identical monic polynomial $X^2 - (p+p^2) X$ for every prime $p$. When $R_m$ is finite, constant-naming / linear orders bypass this cleanly; over infinite $R_m$ (and imperfect $k$, where $Aut(R_1\/k) tilde.equiv Der_(Fp)(k, k) != 1$ prevents reducing $R_m$-linear imaginaries to $k$-linear ones), finite-set coding and minimal canonical sorts remain genuinely open.

#v(0.45em)

// ==================== BIBLIOGRAPHY ====================
#heading(level: 1, numbering: none)[References]
#set text(size: 8.9pt)
#set par(leading: 0.56em, spacing: 0.4em)

#let refrow(key, body) = (
  [*[#key]*#label("ref-" + key)],
  body,
)

#grid(
  columns: (4.8em, 1fr),
  column-gutter: 0.45em,
  row-gutter: 0.45em,
  align: (left, left),
  ..refrow("AF16")[S. Anscombe and A. Fehm, _The existential theory of equicharacteristic henselian valued fields_, Algebra & Number Theory *10* (2016), 665--683 (`arXiv:1501.04522`).],
  ..refrow("AJ22")[S. Anscombe and F. Jahnke, _The model theory of Cohen rings_, Confluentes Math. *14* (2022), 1--28 (`arXiv:1904.08297`).],
  ..refrow("AK14")[S. Anscombe and J. Koenigsmann, _An existential $emptyset$-definition of $Fp[[t]]$ in $Fp((t))$_, J. Symbolic Logic *79* (2014), 1336--1343 (`arXiv:1306.6760`).],
  ..refrow("DeM26")[A. De Mase, _Relative model completeness of henselian valued fields with finite ramification and various value groups_, Arch. Math. Logic (2026), `arXiv:2311.00411`.],
  ..refrow("HRK26")[M. Hils and S. Rideau-Kikuchi, _Un principe d'Ax--Kochen--Ershov imaginaire_, J. Eur. Math. Soc. *28* (2026), no. 3, 1009--1080 (`arXiv:2109.12189`).],
  ..refrow("JK25")[F. Jahnke and K. Kartas, _Beyond the Fontaine--Wintenberger theorem_, J. Amer. Math. Soc. *38* (2025), no. 4, 997--1047 (`arXiv:2304.05881`).],
  ..refrow("Kar24")[K. Kartas, _Decidability via the tilting correspondence_, Algebra & Number Theory *18* (2024) (`arXiv:2001.04424`).],
  ..refrow("Kuh16")[F.-V. Kuhlmann, _The algebra and model theory of tame valued fields_, J. Reine Angew. Math. *719* (2016), 1--43 (`arXiv:1304.0194`).],
  ..refrow("RKV26")[S. Rideau-Kikuchi and M. Vicaría, _Imaginaries in equicharacteristic zero henselian fields_, Forum of Mathematics, Sigma *14* (2026), e96 (`arXiv:2311.00657`).],
)
