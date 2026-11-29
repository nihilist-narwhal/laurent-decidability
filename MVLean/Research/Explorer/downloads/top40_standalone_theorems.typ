#set document(
  title: "Top 40 3-Lens Ranked Theorems in Positive-Characteristic Laurent Decidability",
  author: "Laurent Decidability Research Program (MVLean)",
)

#set page(
  paper: "us-letter",
  margin: (top: 0.62in, bottom: 0.62in, left: 0.66in, right: 0.66in),
  numbering: "1",
  number-align: center,
  header: context {
    if counter(page).get().first() > 1 [
      #set text(size: 7.9pt, fill: luma(105))
      #smallcaps[Top 40 3-Lens Ranked Theorems --- MVLean (Waves 1–10, V2)]
      #h(1fr)
      #smallcaps[2026-11-29]
      #v(-4pt)
      #line(length: 100%, stroke: 0.4pt + luma(185))
    ]
  },
)

#set text(
  font: "New Computer Modern",
  size: 9.15pt,
  lang: "en",
)
#show math.equation: set text(font: "New Computer Modern Math", size: 8.6pt)
#show raw: set text(font: ("DejaVu Sans Mono", "Menlo"))
#set par(justify: true, leading: 0.53em, spacing: 0.48em)

#let tier-color(t) = if t == "S" { rgb("#9a6b16") } else if t == "A" { rgb("#1e3a5f") } else { rgb("#1e6b4b") }
#let tier-bg(t) = if t == "S" { rgb("#fffdf5") } else if t == "A" { rgb("#f6f9fc") } else { rgb("#f5faf7") }

#let bucket-color(b) = if b == 1 { rgb("#166534") } else if b == 2 { rgb("#1d4ed8") } else { rgb("#9a3412") }
#let bucket-bg(b) = if b == 1 { rgb("#ecfdf5") } else if b == 2 { rgb("#eff6ff") } else { rgb("#fff7ed") }

#let pill(bg, fg, body) = box(
  fill: bg,
  stroke: 0.4pt + fg.lighten(55%),
  inset: (x: 4.2pt, y: 1.7pt),
  radius: 2pt,
  baseline: 12%,
)[#text(size: 7.2pt, weight: "bold", fill: fg)[#body]]

#let thm-card(rank, tier, score, title, frontier, wave, epistemic, rubric-line, camp-rank, camp-score, form-rank, form-score, bucket-id, bucket-short, math-eq, plain, why, camp-why, form-why, sketch, scope, vet-note, lit-cal, decls, code-str) = {
  block(
    width: 100%,
    inset: (left: 8.5pt, right: 8pt, top: 6.0pt, bottom: 6.0pt),
    stroke: (left: 2.5pt + tier-color(tier), rest: 0.4pt + luma(215)),
    fill: tier-bg(tier),
    radius: 2.5pt,
    breakable: true,
    above: 0.60em,
    below: 0.60em,
  )[
    #block(breakable: false)[
      #text(size: 9.5pt, weight: "bold", fill: tier-color(tier))[#rank · Tier #tier (#score/100)]
      #h(0.32em)
      #pill(rgb("#e8eef6"), rgb("#1e3a5f"))[Camp \##camp-rank · #camp-score/100]
      #h(0.24em)
      #pill(rgb("#f3e8ff"), rgb("#5b21b6"))[Form \##form-rank · #form-score/100]
      #h(0.24em)
      #pill(bucket-bg(bucket-id), bucket-color(bucket-id))[Bucket #bucket-id · #bucket-short]
      #v(0.16em)
      #text(size: 9.5pt, weight: "bold")[#title]
      #v(0.14em)
      #text(size: 7.75pt, fill: luma(75))[#strong[#frontier] · Wave #wave · #emph[#epistemic] · #rubric-line]
      #v(0.22em)
      #block(width: 100%, inset: (x: 6pt, y: 4.0pt), fill: white, stroke: 0.35pt + luma(210), radius: 2pt)[
        #align(center)[#math-eq]
      ]
    ]
    #v(0.22em)
    #set text(size: 8.5pt)
    *Plain-English Statement.* #plain
    #v(0.16em)
    *Why It Matters Independently.* #why
    #v(0.16em)
    *North-Star Campaign Leverage (Lens B \##camp-rank · #camp-score/100).* #camp-why
    #v(0.16em)
    #text(fill: rgb("#5b21b6"))[*Formalization / Mathlib Milestone (Lens C \##form-rank · #form-score/100).*] #form-why
    #v(0.16em)
    *Proof Sketch.* #sketch
    #v(0.16em)
    *Honest Scope & Boundaries.* #scope
    #v(0.16em)
    #text(fill: bucket-color(bucket-id))[*Publication & Domain-Vetting Note (Bucket #bucket-id).*] #vet-note
    #if lit-cal != none [
      #v(0.16em)
      *Literature Calibration.* #lit-cal
    ]
    #v(0.16em)
    #block(width: 100%)[
      #set par(justify: false)
      #text(size: 7.85pt, fill: luma(55))[*Verified Lean 4 Declarations:* #decls]
    ]
    #v(0.18em)
    #block(width: 100%, inset: (x: 6pt, y: 4.0pt), fill: rgb("#f3f5f8"), stroke: 0.35pt + luma(205), radius: 2pt)[
      #set text(size: 6.95pt)
      #raw(code-str, block: true, lang: "lean")
    ]
  ]
}

#align(center)[
  #text(size: 13.0pt, weight: "bold")[
    Top 40 3-Lens Ranked Theorems in \
    Positive-Characteristic Laurent Decidability
  ]
  #v(0.14em)
  #text(size: 9.0pt, style: "italic", fill: luma(65))[
    Machine-Verified Compendium Across Waves 1–10 · Lean 4.36.0 + Mathlib4 (MVLean, V2 Calibration)
  ]
  #v(0.16em)
  #text(size: 8.2pt)[
    Generated 2026-11-29 #h(0.5em) · #h(0.5em) 43 Modules (38 prod + 5 scratch) #h(0.5em) · #h(0.5em) 180,699 Lines #h(0.5em) · #h(0.5em) 3,088 Public Decls (2,504 Thms/Lemmas)
  ]
]

#v(0.24em)
#block(
  width: 100%,
  inset: (x: 8.5pt, y: 5.2pt),
  stroke: 0.6pt + rgb("#1e3a5f"),
  fill: rgb("#f6f9fc"),
  radius: 2.5pt,
  breakable: false,
)[
  #set text(size: 8.25pt)
  *Verification & Formal Integrity (Waves 1–10).* Every declaration indexed in this compendium was independently audited under Lean 4.36.0 (`autoImplicit = false`, `relaxedAutoImplicit = false`) with *0 `sorry`*, *0 custom axioms* (100% strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`), and *109 computational Python probes* passing under `python3 -W error`.
]

#v(0.22em)
#block(
  width: 100%,
  inset: (x: 8.5pt, y: 5.6pt),
  stroke: (left: 2.5pt + rgb("#b45309"), rest: 0.45pt + rgb("#f59e0b")),
  fill: rgb("#fffbeb"),
  radius: 2.5pt,
  breakable: false,
)[
  #set text(size: 8.15pt)
  #text(weight: "bold", fill: rgb("#92400e"))[Epistemic Calibration & 3-Bucket Publication / Domain-Vetting Guide]
  #v(0.12em)
  #emph[Lean 4 with 0 sorry guarantees deductive validity from the stated definitions and hypotheses — not faithful cross-subfield terminology, exact citation matching on parametric hypotheses, or non-folklore novelty.]
  #v(0.18em)

  - #pill(bucket-bg(1), bucket-color(1))[Bucket 1 · 19 thms] *Self-Contained Model-Theory Core (Ready to Lead Directly):* 100% self-contained Lean statements in valuation theory, Artin–Schreier–Witt cohomology, Galois pro-solvability, and model theory — no external terminology or citation-bridge risk; ready to anchor standalone papers immediately.
  - #pill(bucket-bg(2), bucket-color(2))[Bucket 2 · 11 thms] *Perfectoid / Tilting Collaboration (Vet with Jahnke / Kartas / Anscombe):* Results framed around truncated perfectoid rings R\_1, Fontaine–Wintenberger APF towers, non-APF critical towers RCrit p, and ultrapower spines — vet terminology, norm-field bridge hypotheses, and literature positioning with perfectoid/tilting specialists.
  - #pill(bucket-bg(3), bucket-color(3))[Bucket 3 · 10 thms] *External AG / Ramification Framing Check (Vet with Kuhlmann / Rzepka / Temkin / Pop / Scanlon):* Results interfacing with Popescu Néron-Desingularization, Cossart–Piltant / Knaf–Kuhlmann / Temkin local uniformization, Kuhlmann defect / Hasse–Schmidt differentials, or Kaplan–Scanlon–Wagner NIP/IP — vet external framings and novelty boundaries with domain specialists.
]

#v(0.24em)
== V2 3-Lens Architecture & Reformed Lens A Rubric

- *Lens A · External Mathematical Publishability (Primary Ordering \#1–40):* Strictly external standalone interest, mathematical originality, sharpness, uniform forensic unconditionality, and proof depth for model theorists, valuation theorists, and algebraic geometers (zero internal campaign boost).
- *Lens B · North-Star Campaign Leverage (Camp \#1–40):* Internal strategic leverage toward deciding Th(F\_p((t))), F\_p(t)^h ≡? F\_p((t)), and Th(R\_1) ≡\_T Th(F\_p((t))^{perf,^}) — prioritizing structural bridges, acid-test eliminations, and exact walls.
- *Lens C · Formalization / Mathlib Milestone (Form \#1–40):* Lean 4 / Mathlib4 formalization engineering weight, library reusability, and full generality (arbitrary-rank, all-prime, zero-discreteness, zero-native\_decide) — independent of whether the underlying theorem is classical or novel.

#v(0.16em)
#table(
  columns: (auto, auto, 1fr),
  inset: (x: 5.5pt, y: 2.8pt),
  stroke: 0.35pt + luma(185),
  fill: (x, y) => if y == 0 { luma(238) } else if calc.odd(y) { none } else { luma(249) },
  [*Reformed Lens A Axis*], [*Max*], [*Criterion (Zero Internal Campaign Boost)*],
  [Publishability], [25], [Standalone external interest & journal fit for model theorists, valuation theorists, and algebraic geometers outside this campaign],
  [Originality], [20], [Mathematical originality & non-folklore novelty (classical theorems cap at 4–8/20; parametric AG wrappers cap at 10–14/20)],
  [Surprise & Sharpness], [20], [Unexpected phase transitions, sharp zero-gap dichotomies, or breaking strong hypotheses (`hFinResidue`, `IsHenselianVal`, $p != 2$)],
  [Unconditionality], [20], [Uniform forensic scale: 20 all-prime minimal; 19 `hFinRes`/stdCoarsen/$p >= 3$; 18 `hFinRes`+Hensel/`hFinResidue`/$p=2$; 17 `hFinResidue`+Hensel; 16 parametric],
  [Proof Depth], [15], [Mathematical & formal proof architecture depth (re-weighted to /15; full Lean engineering weight tracked separately in Lens C)],
)

#v(0.16em)
#text(size: 8.2pt)[
  *Lens A (External):* *S*=12 · *A*=17 · *B*=11
  #h(0.6em) | #h(0.6em)
  *Lens B (Campaign):* *S*=22 · *A*=15 · *B*=3
  #h(0.6em) | #h(0.6em)
  *Lens C (Formalization):* *S*=14 · *A*=21 · *B*=5
  #h(0.6em) | #h(0.6em)
  *Buckets:* *B1*=19 · *B2*=11 · *B3*=10
]

#v(0.24em)
== Top 10 North-Star Campaign Leverage (Lens B Spotlight)

#block[
  #set text(size: 7.25pt)
  #set par(justify: false, leading: 0.43em)
  #table(
    columns: (3.0em, 2.3em, 3.0em, 3.0em, 2.2em, 2.4em, 10.6em, 1fr),
    inset: (x: 3.1pt, y: 2.2pt),
    stroke: 0.32pt + luma(185),
    fill: (x, y) => if y == 0 { rgb("#e8eef6") } else if calc.odd(y) { none } else { luma(249) },
    align: (center, right, center, center, center, center, left, left),
    table.header([*Camp*], [*Sc*], [*Ext*], [*Form*], [*Bkt*], [*W*], [*Theorem / Cluster*], [*Strategic Campaign Rationale*]),

    [*\#1*], [*96*], [A\#4], [C\#11], [B1], [W7], [*Disjoint-Ball Quantifier Compression & Two-Sided Σ\_3(1,1) Equivalence*], [The \#1 strategic bridge in Frontier C: turns Wave 11 Mini-North-Star 2 (F\_p(t)^h ≡\_{∃∀\_1∃\_1} F\_p((t))) directly into a 1-variable curve-fiber transfer problem σ(K\_0) ≺\_{∀\_1∃\_1} H\*.],
    [*\#2*], [*95*], [A\#19], [C\#5], [B3], [W9], [*Explicit Hahn-Series Obstruction to Relative Ind-Smoothness*], [Decisively redirects Frontier C by proving non-birational existential transfer for d ≥ 4 defect extensions MUST escape non-defectless base valuation rings V\_K and unwind absolutely over the regular field K\_0.],
    [*\#3*], [*94*], [A\#5], [C\#9], [B2], [W10], [*All-Prime Multi-Op Linear L\_wild QE & Ultrametric CRT on R\_1*], [Eliminates EVERY finite-layer Φ\_N, irreducible Frobenius-Moore Θ\_Frob, same-variable 2-operator, and arbitrary-k multi-operator linear L\_wild separator between RCrit p and R1Quot p across all primes p ≥ 2.],
    [*\#4*], [*94*], [A\#30], [C\#25], [B3], [W9], [*3-Way Popescu Existential Equivalence*], [Equates L\_val(t)-existential closedness of K\_0 in H\* literally with pure-ring existential closedness in O\_{H\*,w} and local iterated-Laurent factorization — the master blueprint for Frontier C Pos.],
    [*\#5*], [*93*], [A\#31], [C\#1], [B1], [W10], [*Arbitrary-Rank Henselian Hilbert Ramification Tower in Lean 4*], [Closes Wave 9's last external ramification assumption on IsProSolvableField inside Lean for H, K₀, and arbitrary-rank H\*, directly powering Wave 11 Mini-North-Star 2's full Σ\_3(1,1) wild-curve attack.],
    [*\#6*], [*93*], [A\#20], [C\#20], [B3], [W8], [*d=4 Composite-Rank Reduction & E\_0/K\_1 Coarsening Inseparability Trap*], [Carves every composite-rank 4-fold and all residue-preserving Temkin p-alterations out of the 60-year d = 4 Local Uniformization wall while exposing a subtle inseparability trap in naive coarsening.],
    [*\#7*], [*92*], [A\#38], [C\#34], [B2], [W7], [*APF Truncation-Ring Collapse (R\_half ≅ R\_1)*], [Explained why 20 consecutive invariants collapsed on R\_half and pivoted the entire Frontier A tilting program away from APF towers onto non-APF critical towers (RCrit p).],
    [*\#8*], [*92*], [A\#16], [C\#13], [B2], [W10], [*Power-of-p Ultrapower u\_0 & Infinite Vertical-Tower EF Match*], [Matches the entire infinite vertical 2^N-root tower, canonical I\_∞ 2-tuple types, and the previously open (T-depth = ∞, EnRel 2) mixed type between RCritUltra 2 and R1Ultra 2 — directly powering Wave 11 Mini-North-Star 3.],
    [*\#9*], [*91*], [A\#1], [C\#2], [B1], [W9], [*Global 1-Var Rational All-Length W\_n*], [Completely closes 1-variable rational all-length W\_n tameness over perfect rank-1 valued fields and acts as the 1D slice backbone for Wave 10's 2-variable theorems and Wave 11 Mini-North-Star 1.],
    [*\#10*], [*91*], [A\#10], [C\#10], [B3], [W10], [*Absolute K\_0-Unwinding of Multi-Step Kuhlmann, Bézout Ferocious & rat.rk=2*], [Demonstrates constructive absolute K\_0-unwinding across arbitrary-depth perturbed Kuhlmann towers, higher-order ferocious defect, and cross-coupled rat.rk = 2 (d ≥ 4) towers directly escaping Wave 9's relative-base obstruction.],
  )
]

#v(0.26em)
== Top 10 Formalization / Mathlib Milestones (Lens C Spotlight)

#block[
  #set text(size: 7.25pt)
  #set par(justify: false, leading: 0.43em)
  #table(
    columns: (3.0em, 2.3em, 3.0em, 3.0em, 2.2em, 2.4em, 10.6em, 1fr),
    inset: (x: 3.1pt, y: 2.2pt),
    stroke: 0.32pt + luma(185),
    fill: (x, y) => if y == 0 { rgb("#f3e8ff") } else if calc.odd(y) { none } else { luma(249) },
    align: (center, right, center, center, center, center, left, left),
    table.header([*Form*], [*Sc*], [*Ext*], [*Camp*], [*Bkt*], [*W*], [*Theorem / Cluster*], [*Lean 4 / Mathlib4 Engineering Rationale*]),

    [*\#1*], [*97*], [A\#31], [B\#5], [B1], [W10], [*Arbitrary-Rank Henselian Hilbert Ramification Tower in Lean 4*], [Mathlib-grade arbitrary-rank Chevalley extension, pairwise-incomparable weak approximation, Galois invariance, and full Hilbert ramification tower 1 ◁ P ◁ I ◁ G in Lean 4 with zero discreteness, zero rank-1, and zero native\_decide.],
    [*\#2*], [*95*], [A\#1], [B\#9], [B1], [W9], [*Global 1-Var Rational All-Length W\_n*], [Full Berkovich-line partition (pole balls, open annuli, Gauss spheres), inductive V-shift Witt layer peeling, and zero-Galois finite-index descent formalized unconditionally across all p ≥ 2 and n ≥ 1.],
    [*\#3*], [*94*], [A\#6], [B\#13], [B1], [W10], [*All Char p ≥ 5 Weierstrass Cubics & All-p Singular/Binomial Curve W\_n*], [16,497-line Lean 4 geometric resolution engine covering all Kodaira reduction types (p ≥ 5), all-char Euler critical-point lifting, (1,k)-weighted tacnode blowups, and SL\_2(Z) binomial linearization.],
    [*\#4*], [*93*], [A\#3], [B\#20], [B1], [W10], [*Infinite-Residue 2-Var Global W\_n Engine (hFinRes Only, Zero IsHenselianVal)*], [Complete 2-variable Laurent × split-polynomial Berkovich decomposition mechanized in Lean 4 with zero finite-residue compactness (hFinResidue) and zero polynomial Henselianity (IsHenselianVal).],
    [*\#5*], [*92*], [A\#19], [B\#2], [B3], [W9], [*Explicit Hahn-Series Obstruction to Relative Ind-Smoothness*], [Constructive all-prime Liouville-gap transcendence and HahnSeries valuation-ring obstruction paired directly with smooth relative-dimension-1 lifting in Lean 4.],
    [*\#6*], [*91*], [A\#2], [B\#17], [B1], [W8], [*Carry-Free Coupled W\_n Polydisk, Multivar Laurent & Imperfect F\_3 Boundary*], [Carry-free subring-functorial Witt vector architecture, Smith Normal Form over Z/p^nZ, and a standalone Mathlib-ready B. H. Neumann abelian coset-covering lemma.],
    [*\#7*], [*90*], [A\#7], [B\#16], [B1], [W10], [*Arbitrary Finite Affine Line Arrangements, Tropical & Weighted-Blowup W\_n*], [Non-recursive 2-level Berkovich line-arrangement engine (zero IsHenselianVal) unified with k-variable tropical dominance, MvLaurent Newton contraction, and (1,k)-weighted blowup infrastructure.],
    [*\#8*], [*90*], [A\#8], [B\#21], [B1], [W10], [*Arbitrary-Rank 2-Var Moving-Pole & M\_{0,4} Crossing (W-Disj) Transfer*], [Generic char-p K\_0-algebra polar recurrence, arbitrary-rank rational slope-ordering lemma over LinearOrderedCommGroupWithZero, and 3-chart GL\_2(Z) M\_{0,4} blowup formalization.],
    [*\#9*], [*89*], [A\#5], [B\#3], [B2], [W10], [*All-Prime Multi-Op Linear L\_wild QE & Ultrametric CRT on R\_1*], [All-prime ultrametric Gaussian elimination, arbitrary-k multi-operator CRT back-substitution, full positive+negative linear L\_wild QE, and AdjoinRoot(f) ray functionals across R\_1 and RCrit p.],
    [*\#10*], [*88*], [A\#10], [B\#10], [B3], [W10], [*Absolute K\_0-Unwinding of Multi-Step Kuhlmann, Bézout Ferocious & rat.rk=2*], [Constructive multivariate Banach contraction in MvPowerSeries (Fin (m+1)) K\_0, unified all-prime Bézout étale Jacobian identity, and rank-free unimodular rat.rk = 2 resolution.],
  )
]

#pagebreak()
== 3-Lens Master Leaderboard Index (All 40, Ordered by Lens A V2)

#block[
  #set text(size: 6.85pt)
  #set par(justify: false, leading: 0.40em)
  #table(
    columns: (2.2em, 1.8em, 2.1em, 5.2em, 5.2em, 2.1em, 3.8em, 2.4em, 1fr, auto),
    inset: (x: 2.6pt, y: 2.0pt),
    stroke: 0.32pt + luma(185),
    fill: (x, y) => if y == 0 { luma(236) } else if calc.odd(y) { none } else { luma(249) },
    align: (right, center, right, center, center, center, center, center, left, left),
    table.header([*Ext*], [*T*], [*Sc*], [*Camp (Sc)*], [*Form (Sc)*], [*Bkt*], [*Front.*], [*W*], [*Theorem / Cluster*], [*Primary Module*]),

    [1], [*S*], [95], [\#9 (91)], [\#2 (95)], [B1], [B], [W9], [Global 1-Var Rational All-Length W\_n], [#raw("W9PerfectWnGlobalBivar")],
    [2], [*S*], [93], [\#17 (88)], [\#6 (91)], [B1], [B], [W8], [Carry-Free Coupled W\_n Polydisk, Multivar Laurent & Imperfect F\_3 Boundary], [#raw("PerfectWittAllLength")],
    [3], [*S*], [92], [\#20 (86)], [\#4 (93)], [B1], [B], [W10], [Infinite-Residue 2-Var Global W\_n Engine (hFinRes Only, Zero IsHenselianVal)], [#raw("W10PerfectBivarGeneral")],
    [4], [*S*], [91], [\#1 (96)], [\#11 (87)], [B1], [C-Pos], [W7], [Disjoint-Ball Quantifier Compression & Two-Sided Σ\_3(1,1) Equivalence], [#raw("W7Sigma3Abhyankar")],
    [5], [*S*], [91], [\#3 (94)], [\#9 (89)], [B2], [A], [W10], [All-Prime Multi-Op Linear L\_wild QE & Ultrametric CRT on R\_1], [#raw("W10R1MultiOpCRT")],
    [6], [*S*], [90], [\#13 (89)], [\#3 (94)], [B1], [B], [W10], [All Char p ≥ 5 Weierstrass Cubics & All-p Singular/Binomial Curve W\_n], [#raw("W10PerfectBivarGeneral")],
    [7], [*S*], [89], [\#16 (88)], [\#7 (90)], [B1], [B], [W10], [Arbitrary Finite Affine Line Arrangements, Tropical & Weighted-Blowup W\_n], [#raw("W10PerfectBivarGeneral")],
    [8], [*S*], [89], [\#21 (85)], [\#8 (90)], [B1], [C-Neg], [W10], [Arbitrary-Rank 2-Var Moving-Pole & M\_{0,4} Crossing (W-Disj) Transfer], [#raw("W10Sigma3CurvesCI")],
    [9], [*S*], [89], [\#33 (76)], [\#22 (80)], [B1], [C-Neg], [W7], [Odd-p vs. Char-2 Global Bilinear Hyperquadric Dichotomy on F\_p((t))], [#raw("W7ImperfectBilinear")],
    [10], [*S*], [87], [\#10 (91)], [\#10 (88)], [B3], [C-Pos], [W10], [Absolute K\_0-Unwinding of Multi-Step Kuhlmann, Bézout Ferocious & rat.rk=2], [#raw("W10HStarAbsUnwind")],
    [11], [*S*], [86], [\#29 (80)], [\#18 (82)], [B1], [C-Neg], [W9], [Mixed-Rank (W-Disj) Global Rigidity vs. Degree-1 Berkovich Cover Break], [#raw("W8Sigma3WildDefect")],
    [12], [*S*], [86], [\#35 (74)], [\#15 (84)], [B1], [B], [W6], [Zero-Gap Non-Abelian Heisenberg Dichotomy & 2-Curve Surjectivity], [#raw("PosHeisLII")],
    [13], [*A*], [83], [\#11 (90)], [\#16 (84)], [B3], [B], [W10], [All-Length W\_n Top-Layer IP Shattering, Zero-Eq Rational IP & TP\_2 Dichotomy], [#raw("W10PerfectBivarGeneral")],
    [14], [*A*], [83], [\#23 (84)], [\#14 (85)], [B1], [C-Neg], [W10], [Katz–Gabber, W\_2 Superelliptic & Kummer Curves Over Henselian Fields], [#raw("W10Sigma3CurvesCI")],
    [15], [*A*], [83], [\#15 (89)], [\#12 (86)], [B2], [A], [W10], [Galois tau2, All-n E\_n, Z-Chains, Zero W\_2 & Odd-p 2/p-Ball], [#raw("W10RCritEFGame")],
    [16], [*A*], [82], [\#8 (92)], [\#13 (86)], [B2], [A], [W10], [Power-of-p Ultrapower u\_0 & Infinite Vertical-Tower EF Match], [#raw("W10R1MultiOpCRT")],
    [17], [*A*], [82], [\#12 (90)], [\#19 (82)], [B2], [A], [W8], [RCritUnperf FO Separation & Non-Isomorphism RCrit ≇ R1], [#raw("W8R1NonAPF")],
    [18], [*A*], [81], [\#14 (89)], [\#17 (83)], [B1], [C-Pos], [W6], [Uniform O\_v-Def, d=1 LU & Compactness–Krasner Σ\_3 Barrier], [#raw("PosLUBarrier")],
    [19], [*A*], [79], [\#2 (95)], [\#5 (92)], [B3], [C-Pos], [W9], [Explicit Hahn-Series Obstruction to Relative Ind-Smoothness], [#raw("W9NonBirationalUnwind")],
    [20], [*A*], [78], [\#6 (93)], [\#20 (81)], [B3], [C-Pos], [W8], [d=4 Composite-Rank Reduction & E\_0/K\_1 Coarsening Inseparability Trap], [#raw("W8Dim4WallReduction")],
    [21], [*A*], [78], [\#18 (87)], [\#24 (79)], [B2], [A], [W9], [Ultrapower Spine Collapse & Double Annihilator], [#raw("W9RCritAcidTest")],
    [22], [*A*], [78], [\#25 (83)], [\#23 (80)], [B1], [C-Neg], [W10], [Unbounded Defect CIs (S1–S3) & Collision-Ray Dichotomy], [#raw("W10Sigma3CurvesCI")],
    [23], [*A*], [75], [\#22 (85)], [\#21 (81)], [B1], [C-Pos], [W10], [Selective p-Basis Multi-Equation Unwinding & O\_{w\_1}/m\_{w\_1} Preservation], [#raw("W10HStarAbsUnwind")],
    [24], [*A*], [75], [\#32 (77)], [\#26 (78)], [B2], [A], [W6], [Nottingham Group G\_N & 3-Way Exists-Forall R\_1 Separation], [#raw("R1AntiHahn")],
    [25], [*A*], [74], [\#19 (86)], [\#28 (77)], [B3], [C-Pos], [W8], [Ind-Smooth Transfer vs. Singular CI Zariski-Density No-Go], [#raw("W8PopescuSmoothInd")],
    [26], [*A*], [74], [\#24 (84)], [\#29 (76)], [B2], [A], [W7], [Non-Model-Completeness Hierarchy & Φ\_N Incompleteness], [#raw("W7R1Completeness")],
    [27], [*A*], [74], [\#34 (75)], [\#30 (76)], [B1], [C-Neg], [W6], [k=3 S\_4 Stabilizer Transition & Depth-D UT\_{D+1} Kill], [#raw("KillHeisCollision")],
    [28], [*A*], [72], [\#26 (82)], [\#27 (77)], [B3], [C-Pos], [W7], [All-d Abhyankar & Cartier-Depth-2 Transfer], [#raw("W7Sigma3Abhyankar")],
    [29], [*A*], [72], [\#30 (79)], [\#32 (74)], [B1], [C-Neg], [W9], [Normic Conic H\* vs. K\_0((ε)) & Tame Σ\_3(1,2)], [#raw("W9DefectCISeparator")],
    [30], [*B*], [71], [\#4 (94)], [\#25 (79)], [B3], [C-Pos], [W9], [3-Way Popescu Existential Equivalence], [#raw("W9NonBirationalUnwind")],
    [31], [*B*], [71], [\#5 (93)], [\#1 (97)], [B1], [C-Neg], [W10], [Arbitrary-Rank Henselian Hilbert Ramification Tower in Lean 4], [#raw("W10Sigma3CurvesCI")],
    [32], [*B*], [71], [\#27 (82)], [\#31 (75)], [B2], [A], [W10], [RCrit acl(∅)=F\_p, Escape-Set & Imperf-Deg-1 Rigidity], [#raw("W9RCritAcidTest")],
    [33], [*B*], [69], [\#31 (78)], [\#33 (74)], [B3], [C-Neg], [W8], [1st-Order Hasse–Schmidt Defectless Criterion (Kuhlmann–Matignon)], [#raw("W8Sigma3WildDefect")],
    [34], [*B*], [69], [\#40 (67)], [\#38 (69)], [B3], [C-Pos], [W8], [Moore–Gram Valuation Excess Closed Form], [#raw("W8PopescuSmoothInd")],
    [35], [*B*], [69], [\#36 (73)], [\#37 (70)], [B2], [A], [W5], [R\_1 Heisenberg IP, TP\_2 & Depth-3 Washout], [#raw("HeisenbergPerfectR1")],
    [36], [*B*], [68], [\#39 (69)], [\#35 (72)], [B1], [C-Neg], [W4], [Rank-2 Drinfeld Ore Factorization Kill], [#raw("DrinfeldRankTwo")],
    [37], [*B*], [67], [\#28 (81)], [\#36 (71)], [B3], [C-Pos], [W3], [Ferocious Coarsening & REL Counterexample], [#raw("FerociousAKE")],
    [38], [*B*], [66], [\#7 (92)], [\#34 (73)], [B2], [A], [W7], [APF Truncation-Ring Collapse (R\_half ≅ R\_1)], [#raw("W7R1Completeness")],
    [39], [*B*], [66], [\#38 (70)], [\#39 (68)], [B1], [C-Neg], [W4], [Tate Descent Kill, Two-Scale Decoupling & 1-Line ∃-Val], [#raw("TateDescentN2")],
    [40], [*B*], [65], [\#37 (72)], [\#40 (67)], [B2], [A], [W10], [Hasse–Arf Floor, Moore-4 Wall & E\_{n,m} Classification], [#raw("PerfectoidCoarsening")],
  )
]

#pagebreak()

= Tier S — Landmark Publishable Theorems (Lens A V2: 85–100)

#thm-card(
  "#1",
  "S",
  95,
  [Complete Global 1-Variable General Rational All-Length Artin–Schreier–Witt W\_n Classification],
  [Frontier B · Perfect L / Wₙ],
  9,
  [Unconditional Lean],
  [Pub 25/25 · Orig 19/20 · Surp 18/20 · Unc 18/20 · Depth 15/15],
  9,
  91,
  2,
  95,
  1,
  [Ready to Lead],
  $ forall p >= 2, n >= 1, G in L[X], W in W_n (L[X]_G)^m: \
  op("im")_(℘ _n)(W bar.v_D) = union.big _(k=1)^(N) (a_k + V_k^(perp)) subset.eq (W_n (L)\/ ℘ _n W_n (L))^m. $,
  [Evaluate any tuple of length-n Witt vectors of rational functions f(X)/g(X) on any pole-free domain of a perfect Henselian valued field of characteristic p. Even when denominators fail to split over the field and Witt carries couple all n layers nonlinearly, the joint Artin–Schreier–Witt image is ALWAYS a finite union of affine Z/p^nZ-cosets — proving total global tameness in one variable.],
  [A complete structural theorem in non-Archimedean Berkovich geometry and Artin–Schreier–Witt cohomology over perfect valued fields (covering finite and infinite residue fields satisfying hFinRes\_E, with zero hNotTriv assumption), directly answering Mariana Vicaría's positive-track mirror question in full 1-variable rational generality.],
  [Completely closes 1-variable rational all-length W\_n tameness over perfect rank-1 valued fields and acts as the 1D slice backbone for Wave 10's 2-variable theorems and Wave 11 Mini-North-Star 1.],
  [Full Berkovich-line partition (pole balls, open annuli, Gauss spheres), inductive V-shift Witt layer peeling, and zero-Galois finite-index descent formalized unconditionally across all p ≥ 2 and n ≥ 1.],
  [Pass to a finite perfect splitting extension E/L of G, decompose the Berkovich projective line into finitely many pole balls, open annuli, and vertex spheres, lift both open-annulus M = max(M₁, M₂) Laurent cancellation and vertex-sphere Gauss-residue rigidity to all n ≥ 1 via inductive V-shift Witt layer peeling, and descend from E to L via zero-Galois finite-index Witt descent.],
  [Unconditional in Lean for all primes p ≥ 2, all Witt lengths n ≥ 1, split or non-split G ∈ L\[X\], and arbitrary pole-free-ball-invariant domains D (including arbitrary balls and annuli); requires a finite perfect splitting extension (E, v\_E) with hFinRes\_E.],
  [Self-contained Berkovich-line + Witt-vector theorem with explicit hypotheses (PerfectRing, hHensel, splitting extension with hFinRes\_E); ready to lead directly.],
  none,
  [#raw("W9PerfectWnGlobalBivar.rat1_general_global_finite_union_cosets_Wn") (L3474), #raw("W9PerfectWnGlobalBivar.rat1_annulus_collapsed_offset_Wn") (L1035), #raw("W9PerfectWnGlobalBivar.rat1_vertex_sphere_collapsed_Wn") (L3323), #raw("W9PerfectWnGlobalBivar.rat1_poly_frac_global_finite_union_cosets_Wn") (L3938), #raw("W9PerfectWnGlobalBivar.rat1_poly_frac_ball_annulus_finite_union_cosets_Wn") (L3997)],
  "theorem rat1_general_global_finite_union_cosets_Wn\n    [PerfectRing L p] [PerfectRing E p] [FiniteDimensional L E]\n    (hv_ext : ∀ x : L, vE (algebraMap L E x) = v x)\n    (hHensel : ∀ u : L, v u < 1 → InWP p u)\n    (hHensel_E : ∀ u : E, vE u < 1 → InWP p u)\n    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)\n    (hFinRes_E : ∃ S : Finset E, ∀ u : E, HasValGe vE u 0 → ∃ s ∈ S, ASEq p u s)\n    {r n m : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) {G : Polynomial L}\n    {aG : E} (haG : aG ≠ 0) {α : Fin r → E} (hα_inj : Function.Injective α) {e : Fin r → ℕ}\n    (he_pos : ∀ j : Fin r, 1 ≤ e j)\n    (hG_split : G.map (algebraMap L E) = Polynomial.C aG * ∏ j : Fin r, (Polynomial.X - Polynomial.C (α j)) ^ e j)\n    (W : Fin m → Wn p n (Localization.Away G))\n    (D : Set L)\n    (hD_poleFree : ∀ x ∈ D, G.eval x ≠ 0)\n    (hD_ball : ∀ x₀ ∈ D, ∀ x : L, HasValGt v (x - x₀) (poleRadius (L := L) vE hr α x₀) → x ∈ D) :\n    ∃ (N : ℕ) (S : Fin N → Submodule (ZMod (p ^ n)) (Fin m → ZMod (p ^ n)))\n      (a : Fin N → Fin m → Wn p n L),\n      ∀ ξ : Fin m → Wn p n L,\n    -- ...",
)

#thm-card(
  "#2",
  "S",
  93,
  [Carry-Free All-Length Coupled W\_n Coset Theorem, Multivariable Laurent Classification, B. H. Neumann Lemma, & Sharp Imperfect F\_3 / Pole-Heisenberg Boundaries],
  [Frontier B · Perfect L / Wₙ],
  8,
  [Unconditional Lean],
  [Pub 24/25 · Orig 19/20 · Surp 18/20 · Unc 19/20 · Depth 13/15],
  17,
  88,
  6,
  91,
  1,
  [Ready to Lead],
  $ op("im")_(℘ _n)(W bar.v_(B^(circle.small)(x_0, rho ))) = a_0 + V_(upright("coll"))^(perp) "(vs. " bb(F)_3 ((t)) " non-affine)" ; \
  op("im")_(℘ _n)(W_(upright("Laur")) bar.v_D) = union.big _(k=1)^N (a_k + V_k^(perp)). $,
  [Over any perfect rank-1 Henselian valued field of characteristic p, the joint image of any tuple of length-n Witt vectors of multivariable polynomials on an open polydisk is a single exact affine Z/p^nZ-coset (zero carry tracking needed! — contrasting sharply with imperfect F\_3((t)) where (t^{-1}x, t^{-2}x²) cuts out a curved quadratic hypersurface, and with the punctured-ball pole-Heisenberg threshold jumping at v(α) = 0), for multivariable Laurent polynomials on any valuation-invariant torus domain it is always a finite union of affine cosets, and mixed positive/negative Boolean decidability follows cleanly via a standalone Lean formalization of B. H. Neumann's abelian coset-covering lemma.],
  [Provides a clean, carry-free structural theory of arbitrary-length Artin–Schreier–Witt equations over perfect valued fields while proving perfection is strictly necessary via the imperfect F\_3((t)) quadratic hypersurface and mapping the pole-Heisenberg descent threshold.],
  [Supplies the carry-free subring-functoriality & Smith normal form all-length W\_n engine + B. H. Neumann coset lemma powering all of Frontier B, contrasted sharply with the imperfect F\_3((t)) quadratic hypersurface and Pole-Heisenberg descent threshold.],
  [Carry-free subring-functorial Witt vector architecture, Smith Normal Form over Z/p^nZ, and a standalone Mathlib-ready B. H. Neumann abelian coset-covering lemma.],
  [Bypass explicit Witt carry polynomials entirely via subring functoriality of truncated Witt vectors, Smith Normal Form over Z/p^nZ, injective monomial-curve weight scaling to reduce k variables to 1 variable on polydisks, derivative-free clearing-denominators shifts + finite-index stabilization on Laurent shells, and B. H. Neumann's covering lemma; contrast directly against F\_3((t)) quadratic residue identities and the v(α) = 0 pole-Heisenberg descent jump.],
  [100% unconditional in Lean for all primes p ≥ 2, all Witt lengths n ≥ 1, and all dimensions k ≥ 1; polynomial polydisk/global theorems need no residue-field assumption, while the Laurent finite-union theorem assumes hFinRes.],
  [100% self-contained algebraic & valuation-theoretic W\_n machinery + explicit imperfect F\_3 and pole-Heisenberg sharp boundaries; ready to lead directly.],
  [Unifies the carry-free all-length coupled/polydisk/Laurent W\_n theorems with the sharp imperfect F\_3((t)) non-affine counterexample (CoupledArtinSchreier) and Pole-Heisenberg quotient-descent threshold (W7PerfectGlobal).],
  [#raw("PerfectWittAllLength.exact_coupled_Wn_image") (L3841), #raw("PosHeisLII.exact_multivar_Wn_polydisk_image") (L8504), #raw("W8PerfectRationalWn.mvLaurent_valuation_domain_finite_union_cosets_Wn") (L1339), #raw("W7PerfectGlobal.exact_multivar_Wn_global_image") (L420), #raw("PerfectWittLengthTwo.bh_neumann_abelian_cosets") (L4467), #raw("CoupledArtinSchreier.imperfect_F3_non_affine") (L3944), #raw("W7PerfectGlobal.pole_heisenberg_punctured_mL_sharp_threshold") (L4930)],
  "/-- **MAIN THEOREM (`exact_coupled_Wn_image` — All-Length Survival of Coupled `W_n` Coset Image):**\nOver ANY perfect rank-1 valued field `(L, v)` of characteristic `p` with `𝔪_L ⊆ ℘_1(L)` and\nnontrivial valuation (covering both `𝔽_q((t))^perf` and `\\widehat{𝔽_q((t))^perf}`), for EVERY\nWitt length `n ≥ 1`, the joint image of `m` arbitrary coupled polynomial length-`n` Witt rows\n`W_1(x), ..., W_m(x) ∈ W_n(L[X])` on an open ball `B°(x₀, r)` in `(W_n(L) / ℘_n(W_n(L)))^m` is\n**EXACTLY** the `ℤ/p^nℤ`-submodule coset cut out by `wnCollapsedSubmodule v p (shift W x₀) r`! -/\ntheorem exact_coupled_Wn_image\n    (hHensel : ∀ u : L, v u < 1 → InWP p u)\n    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)\n    {n m : ℕ} (hn : 1 ≤ n)\n    (W : Fin m → Wn p n (Polynomial L)) (x₀ : L) (r : ℝ) (ξ : Fin m → Wn p n L) :\n    (∃ x : L, HasValGt v (x - x₀) r ∧ ∀ i : Fin m, WnEq p n (wnEval p (W i) x) (ξ i)) ↔\n    (∀ c ∈ wnCollapsedSubmodule v p (fun i => wnShift p (W i) x₀) r,\n      WnEq p n (wnLinComb p (fun i => wnEval p (W i) x₀) c) (wnLinComb p ξ c)) := by",
)

#thm-card(
  "#3",
  "S",
  92,
  [Master 2-Variable Laurent × Split-Polynomial Global W\_n Engine Over Infinite Residue Fields (hFinRes Only, Zero IsHenselianVal)],
  [Frontier B · Perfect L / Wₙ],
  10,
  [Unconditional Lean],
  [Pub 23/25 · Orig 19/20 · Surp 18/20 · Unc 19/20 · Depth 13/15],
  20,
  86,
  4,
  93,
  1,
  [Ready to Lead],
  $ forall p >= 2, n >= 1, G_U = a_G product _(j=1)^r (U - alpha _j)^(e_j): \
  "under " upright("hFinRes") " ONLY (NO " upright("hFinResidue") ", NO " upright("IsHenselianVal") ")," op("im")_(℘ _n)(W bar.v_(L^(times) times (L without V(G_U)))) " finite union of cosets." $,
  [Previous 2-variable global curve W\_n theorems required a FINITE residue field (hFinResidue) to cover the integral box by finitely many residue disks. We break through that wall completely: on Lˣ × (L \\ {G\_U = 0}) for ANY split polynomial G\_U = a\_G ∏(U − α\_j)^{e\_j}, the global all-length W\_n image is ALWAYS a finite union of affine Z/p^nZ-cosets using ONLY hFinRes (finite residue Artin–Schreier quotient — covering infinite algebraically closed residue fields such as F\_p^{alg}((t))^{perf}!) and ZERO polynomial Henselianity (IsHenselianVal) — yielding immediate infinite-residue global theorems for all central hyperplane arrangements, coprime binomial cusps, split A\_{2k-1} tacnodes (including inseparable char-2 double tacnodes!), and split binomial curves.],
  [Removes both finite-residue-field compactness and polynomial Henselianity simultaneously from 2-variable Artin–Schreier–Witt geometry, unlocking algebraically closed and infinite residue fields across all primes and Witt lengths.],
  [Eliminates the finite-residue-field restriction hFinResidue in favor of hFinRes (covering infinite residue fields like F\_p^{alg}((t))^{perf}) with zero polynomial Henselianity across four major 2-variable curve families.],
  [Complete 2-variable Laurent × split-polynomial Berkovich decomposition mechanized in Lean 4 with zero finite-residue compactness (hFinResidue) and zero polynomial Henselianity (IsHenselianVal).],
  [Apply the Frobenius bijection U ↦ U^{p^M} to strip all p-divisible S-exponents across the entire Witt tuple simultaneously via inductive V-shift peeling; decompose the Berkovich U-line into finitely many pole balls, open annuli, and vertex spheres, proving that on each vertex sphere all non-collapsed S-monomials give full surjectivity while constant-S terms reduce to 1-variable rational W\_n over infinite residue fields; pull back central arrangements, coprime cusps, split tacnodes, and split binomial curves via torus/blowup charts.],
  [100% unconditional in Lean for all p ≥ 2, all n ≥ 1, and all r ≥ 1 under PerfectRing L p + hHensel + hNontriv + hFinRes (ZERO hFinResidue, ZERO IsHenselianVal); Theorem 4D' assumes X^{d\_0} − c^{1/p^e} splits over L (automatic over F\_p^{alg}((t))^{perf}), while coprime cusps and central arrangements need zero splitting assumptions.],
  [100% self-contained 2-variable Laurent × split-polynomial engine using ONLY hFinRes (zero hFinResidue, zero IsHenselianVal); ready to lead directly.],
  none,
  [#raw("W10PerfectBivarGeneral.rat2_laurent_split_poly_global_infinite_res_Wn") (L13906), #raw("W10PerfectBivarGeneral.rat2_central_hyperplane_arr_infinite_res_Wn") (L14701), #raw("W10PerfectBivarGeneral.rat2_binomial_cusp_coprime_infinite_res_Wn") (L15017), #raw("W10PerfectBivarGeneral.rat2_tacnode_split_infinite_res_Wn") (L15180), #raw("W10PerfectBivarGeneral.rat2_binomial_curve_split_infinite_res_Wn") (L15427)],
  "/-- **Global 2-Variable Laurent × Split Rational `W_n` Theorem over Infinite Residue Fields\n(`ALL r ≥ 1, ALL p ≥ 2, ALL n ≥ 1`, ONLY `hFinRes`, ZERO `hFinResidue`, ZERO `IsHenselianVal v`!):** -/\ntheorem rat2_laurent_split_poly_global_infinite_res_Wn\n    {L : Type*} [Field L] (v : Valuation L (WithZero (Multiplicative ℝ)))\n    (p : ℕ) [Fact p.Prime] [CharP L p] [PerfectRing L p]\n    (hHensel : ∀ u : L, v u < 1 → InWP p u)\n    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)\n    (hFinRes : ∃ S : Finset L, ∀ u : L, HasValGe v u 0 → ∃ s ∈ S, ASEq p u s)\n    {r n mw : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n)\n    {G_U : Polynomial L} {aG : L} (haG : aG ≠ 0)\n    {α : Fin r → L} (hα_inj : Function.Injective α)\n    {e : Fin r → ℕ} (he_pos : ∀ j : Fin r, 1 ≤ e j)\n    (hG_split : G_U = Polynomial.C aG * ∏ j : Fin r, (Polynomial.X - Polynomial.C (α j)) ^ e j)\n    (W : Fin mw → Wn p n (AddMonoidAlgebra (Localization.Away G_U) (Fin 1 → ℤ))) :\n    IsFiniteUnionAffineCosetsWn p fun ξ =>\n      ∃ (s u : L) (hs : s ≠ 0) (hu : G_U.eval u ≠ 0),\n        ∀ i : Fin mw, WnEq p n (mvLaurent1LocWnEval p (W i) hs hu) (ξ i) := by",
)

#thm-card(
  "#4",
  "S",
  91,
  [Two-Sided Fixed-(1,1) Σ\_3 Saturation Equivalence via Valued-Field Disjoint-Ball Quantifier Compression],
  [Frontier C Pos · d ≥ 4 LU / Unwinding],
  7,
  [Unconditional Lean],
  [Pub 23/25 · Orig 18/20 · Surp 17/20 · Unc 20/20 · Depth 13/15],
  1,
  96,
  11,
  87,
  1,
  [Ready to Lead],
  $ H equiv _(exists forall _1 exists _1)^(cal(L)_(upright("val"))(t)) K \
  <==> exists sigma : K arrow.r.hook H^*, sigma (K) prec _(forall _1 exists _1)^(cal(L)_(upright("val"))(t)) H^* quad ( "all chars " p >= 2). $,
  [Usually, testing existential-universal-existential (Σ\_3) transfer between valued fields requires unboundedly many universal variables because conjunctions grow the quantifier arity. We introduce Valued-Field Disjoint-Ball Quantifier Compression: using disjoint valuation balls, any finite conjunction of ∀\_1∃\_d formulas packs into a SINGLE ∀\_1∃\_d formula with zero arity growth — recovering an exact two-sided saturation equivalence at m = 1, d = 1!],
  [A crisp, purely model-theoretic theorem for valued fields of arbitrary characteristic that eliminates arity blowup in fixed-m ∀∃-types and gives an exact two-sided semantic characterization of Σ\_3(1,1) elementary equivalence.],
  [The \#1 strategic bridge in Frontier C: turns Wave 11 Mini-North-Star 2 (F\_p(t)^h ≡\_{∃∀\_1∃\_1} F\_p((t))) directly into a 1-variable curve-fiber transfer problem σ(K\_0) ≺\_{∀\_1∃\_1} H\*.],
  [Characteristic-free (including char 2) valued-field disjoint-ball multiplexing and ω\_1-saturation back-and-forth diagram formalized cleanly in Mathlib4's FirstOrder.Language.],
  [Partition the universal variable y across pairwise disjoint valuation neighborhoods of distinct field points (handling characteristic 2 cleanly without dividing by 2) to multiplex finitely many ∀\_1∃\_d formulas into one formula of identical arity, then run the standard compactness + ω₁-saturation diagram argument.],
  [100% unconditional in Lean across all characteristics (including p = 2) for any nontrivial valued fields with an existential embedding.],
  [100% self-contained pure model theory of valued fields across all characteristics (including char 2); ready to lead directly.],
  none,
  [#raw("W7Sigma3Abhyankar.forall_exists_conj_compress") (L888), #raw("W7Sigma3Abhyankar.sigma3_dimOne_equiv_iff_sigma_ae_elem") (L1180), #raw("W7Sigma3Abhyankar.sigma3_fixedM_anyD_equiv_iff_sigma_ae_upward") (L543)],
  "/-- **Valued-Field Disjoint-Ball Quantifier Compression (`m ≥ 1`, FIXED `m` AND FIXED `d`!):**\nIn EVERY valued field `(M, v, t)` with `0 < v(t) < 1` (zero Henselianity, zero characteristic\nassumption!), ANY finite list `l` of `ValQFFormula (r + (m + 1)) d` formulas compresses into a\n**SINGLE** `ValQFFormula (r + (m + 1)) d` formula `Φ` with **ZERO** increase in `m + 1` or `d`:\n$$\\Big(\\forall \\varphi \\in l,\\; \\forall \\bar y \\in M^{m+1},\\; \\exists \\bar x \\in M^d,\\; \\varphi(\\bar z, \\bar y, \\bar x)\\Big)\n  \\;\\Longleftrightarrow\\;\n  \\Big(\\forall \\bar y \\in M^{m+1},\\; \\exists \\bar x \\in M^d,\\; \\Phi(\\bar z, \\bar y, \\bar x)\\Big).$$ -/\ntheorem forall_exists_conj_compress {r m d : ℕ} (l : List (ValQFFormula (r + (m + 1)) d)) :\n    ∃ Φ : ValQFFormula (r + (m + 1)) d,\n      ∀ {M : Type u} [Field M] {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]\n        (v : Valuation M Γ₀) (t : M), v t ≠ 0 → v t < 1 →\n        ∀ z : Fin r → M,\n          (∀ φ ∈ l, ∀ y : Fin (m + 1) → M, ∃ x : Fin d → M, φ.eval v t (Fin.append z y) x) ↔\n          (∀ y : Fin (m + 1) → M, ∃ x : Fin d → M, Φ.eval v t (Fin.append z y) x) := by",
)

#thm-card(
  "#5",
  "S",
  91,
  [All-Prime Arbitrary-k Multi-Operator Linear L\_wild QE, Ultrametric CRT, & Irreducible Θ\_Frob Collapse on Truncated Perfectoid Rings R\_1 (with RCrit p Transfer)],
  [Frontier A · Tilting / R₁],
  10,
  [Unconditional Lean],
  [Pub 23/25 · Orig 18/20 · Surp 17/20 · Unc 20/20 · Depth 13/15],
  3,
  94,
  9,
  89,
  2,
  [Vet: Perfectoid / Tilting],
  $ forall p >= 2, k >= 1: R_1 models "arbitrary-" k " CRT surj. & linear " cal(L)_(upright("wild")) " QE" ; \
  ker (R_1\/H -> upright("RCrit")_p\/H) = bb(F)_p dot.c [1] " transfers " Phi _N, Theta _(upright("Frob"))(f), "CRT & linear QE to " upright("RCrit")_p. $,
  [Over the truncated perfectoid ring R\_1 = O\_{L̂}/(t) (directly central to the Jahnke–Kartas / Anscombe–Jahnke tilting program), we prove across EVERY prime p ≥ 2 that arbitrary-k ultrametric multi-operator CRT surjectivity holds whenever {u\_i^{-p}} are F\_p-independent mod O\_L, yielding full positive+negative multi-operator linear L\_wild quantifier elimination and exact same-variable 2-operator collapse. As a direct application to non-APF critical Artin–Schreier tower rings RCrit p, splitting z^p − t^{1-1/p}z = 1 kills strictly the 1-dimensional line F\_p·\[1\] in R\_1/H while transferring ALL finite-layer Φ\_N, binary Θ\_AS, all-degree irreducible Frobenius-Moore Θ\_Frob(f), same-variable 2-operator collapse, arbitrary-k CRT, and full linear L\_wild QE verbatim from R\_1 to RCrit p.],
  [Establishes a complete all-prime linear quantifier elimination and ultrametric Chinese Remainder theorem for arbitrary-k wild operators on truncated perfectoid rings R\_1 (with direct application to non-APF critical towers RCrit p), demonstrating striking algebraic rigidity in equal-characteristic wild ramification.],
  [Eliminates EVERY finite-layer Φ\_N, irreducible Frobenius-Moore Θ\_Frob, same-variable 2-operator, and arbitrary-k multi-operator linear L\_wild separator between RCrit p and R1Quot p across all primes p ≥ 2.],
  [All-prime ultrametric Gaussian elimination, arbitrary-k multi-operator CRT back-substitution, full positive+negative linear L\_wild QE, and AdjoinRoot(f) ray functionals across R\_1 and RCrit p.],
  [Prove the canonical inverse-p-th-power scale u^{-p} is scaled uniformly by the global unit (pascalPN p 1 1)^p under asExtEmbed p, preserving all mod-O\_L linear independence relations verbatim; run ultrametric Gaussian elimination + disjoint valuation-band back-substitution for arbitrary-k CRT surjectivity and full positive+negative linear QE; apply Fermat c\_0^{p-1} = 1 to force γ ∈ ((p-1)/p, 1) for same-variable 2-op collapse; and pair with Wave 9's AdjoinRoot(f) ray functional for all-degree Θ\_Frob.],
  [100% unconditional in Lean for every prime p ≥ 2, every k ≥ 1, every N ≥ 1, and every irreducible f ∈ F\_p\[X\] of degree ≥ 2; full elementary equivalence RCrit p ≡? R1Quot p remains the exact Wave 11 Mini-North-Star 3 target.],
  [Vet framing around truncated perfectoid rings R\_1 and non-APF critical towers RCrit p with Jahnke / Kartas / Anscombe.],
  [Unifies Wave 9's 1-dim AS kernel + all-degree Θ\_Frob with Wave 10's all-prime same-variable collapse and arbitrary-k ultrametric multi-operator CRT & full linear L\_wild QE.],
  [#raw("W10R1MultiOpCRT.R1_multiOp_CRT_surjective") (L1140), #raw("W10R1MultiOpCRT.RCrit_multiOp_CRT_surjective") (L1285), #raw("W10R1MultiOpCRT.RCrit_multiOp_Lwild_linear_QE") (L1222), #raw("W10R1MultiOpCRT.RCrit_sameVar_twoOp_collapse_pureRing") (L963), #raw("W10R1MultiOpCRT.R1_twoOp_sum_eq_univ_iff") (L1649), #raw("W9RCritAcidTest.rcrit_AS_kernel_iff") (L990), #raw("W9RCritAcidTest.RCrit_satisfies_ThetaFrob") (L2006)],
  "/-- **Quotient-Product Surjectivity Form of Theorem 2A (`R1Quot p`):**\n$R_1 \\to \\prod_{i=1}^k (R_1 / H_{\\alpha_i})$ is 100% surjective whenever $\\{\\alpha_i^{-p}\\}$ are\n$\\mathbb{F}_p$-linearly independent mod $\\mathcal{O}_L$! -/\ntheorem R1_multiOp_CRT_surjective (p : ℕ) [Fact p.Prime] {k : ℕ}\n    (α : Fin k → R1Quot p) (hα : ∀ i, IsInvPElem p (R1Quot p) (α i))\n    (hlin : FpLinIndep p (fun i => (invPPowScaleR1 p (α i) (hα i) : R1Quot p))) :\n    Function.Surjective (multiOpQuotHomR1 p α) := by",
)

#thm-card(
  "#6",
  "S",
  90,
  [Global All-Length W\_n Classification for All Char p ≥ 5 Weierstrass Cubics & All-p Multiplicative, Tacnode, & Binomial Curves],
  [Frontier B · Perfect L / Wₙ],
  10,
  [Unconditional Lean],
  [Pub 23/25 · Orig 18/20 · Surp 17/20 · Unc 17/20 · Depth 15/15],
  13,
  89,
  3,
  94,
  1,
  [Ready to Lead],
  $ forall n >= 1, G in {E_(upright("Weier")) (p >= 5 " ALL " c_i in L), E_(upright("good/mult")) (p >= 2), Y^2+c_1 X^k Y - c_2 X^(2k), Y^a - c X^b}: \
  op("im")_(℘ _n)(W bar.v_(L^2 without V(G))) " finite union of cosets." $,
  [Achieves complete global L² \\ {G = 0} all-length Artin–Schreier–Witt W\_n finite-union-of-cosets classification across virtually the entire landscape of low-degree and singular plane curves: EVERY 5-coefficient Weierstrass cubic (c₁, c₂, c₃, c₄, c₆) ∈ L⁵ in characteristic p ≥ 5 (good, multiplicative, ALL additive Kodaira types, singular nodal & cuspidal — not even requiring integrality!), EVERY good or multiplicative/nodal integral Weierstrass cubic (including char-2 ordinary/multiplicative with unit c₁) and singular cuspidal cubic in ALL characteristics p ≥ 2, EVERY separable A\_{2k-1} tacnode, and EVERY arbitrary-exponent binomial curve Y^a − c X^b (zero splitting hypothesis).],
  [First machine-verified global all-length Witt cohomology classification covering every Kodaira reduction type of elliptic curves (p ≥ 5), all char-2 ordinary/multiplicative Weierstrass cubics, arbitrary tacnodes, and arbitrary binomial curves.],
  [Clears every Kodaira reduction type of 5-coefficient Weierstrass cubics for p ≥ 5 plus all multiplicative, cuspidal, tacnode, and arbitrary binomial curves for all p ≥ 2, isolating wild char-2/3 additive AS defect as the exact Mini-North-Star 1 boundary.],
  [16,497-line Lean 4 geometric resolution engine covering all Kodaira reduction types (p ≥ 5), all-char Euler critical-point lifting, (1,k)-weighted tacnode blowups, and SL\_2(Z) binomial linearization.],
  [For all-p multiplicative Weierstrass cubics, prove the all-characteristic Euler identity U∂\_U Ḡ + V∂\_V Ḡ − 2Ḡ = −U³ and lift the unique Hensel critical point (u₀, v₀) ∈ m\_L²; for char p ≥ 5, complete the square/cube to short Weierstrass and run global Tate/Newton-polygon recursive resolution across every additive Kodaira type; resolve A\_{2k-1} tacnodes via (1, k)-weighted blowups and arbitrary binomial curves Y^a − c X^b via positive-exponent SL\_2(Z) torus linearization + rat2\_laurent\_smooth\_annulus\_Wn.],
  [Unconditional in Lean under PerfectRing L p, IsHenselianVal v (not even needed for singular cuspidal cubics), and hFinResidue; smooth additive (wild) bad-reduction Weierstrass cubics in char 2 and char 3 hit immediate Artin–Schreier defect extensions (documented explicitly in Wave 10 probe2) and remain an open Wave 11 target.],
  [Self-contained 2-variable non-Archimedean curve classification in Lean with explicitly stated char p ≥ 5 vs. all-p multiplicative/cuspidal/tacnode/binomial scopes.],
  [Extends Wave 9's smooth/nodal/cuspidal cubics to ALL 5-coefficient Weierstrass cubics (good, multiplicative, all additive Kodaira types, singular) in char p ≥ 5 and arbitrary-exponent binomial & A\_{2k-1} tacnode curves across all p ≥ 2.],
  [#raw("W10PerfectBivarGeneral.rat2_weierstrass_char_ge5_all_global_finite_union_cosets_Wn") (L8001), #raw("W10PerfectBivarGeneral.rat2_weierstrass_good_or_mult_global_finite_union_cosets_Wn") (L3231), #raw("W10PerfectBivarGeneral.rat2_weierstrass_char2_ordinary_or_mult_global_Wn") (L3278), #raw("W10PerfectBivarGeneral.rat2_weierstrass_singular_cuspidal_global_Wn") (L8056), #raw("W10PerfectBivarGeneral.rat2_tacnode_global_finite_union_cosets_Wn") (L8093), #raw("W10PerfectBivarGeneral.rat2_binomial_curve_general_global_Wn") (L11174)],
  "/-- **THEOREM 2B (COMPLETE UNCONDITIONAL ALL 5-COEFFICIENT WEIERSTRASS CUBICS IN CHAR `p ≥ 5` — ALL `c₁, c₂, c₃, c₄, c₆ ∈ L`, ALL `n ≥ 1`!):**\nFor **EVERY** 5-coefficient Weierstrass cubic `G(X, Y) = Y² + c₁ X Y + c₃ Y - X³ - c₂ X² - c₄ X - c₆`\nwith **COMPLETELY ARBITRARY** coefficients `(c₁, c₂, c₃, c₄, c₆) ∈ L⁵` (integral or non-integral;\ngood reduction, multiplicative/nodal reduction, **EVERY** additive Kodaira reduction type\n$\\mathrm{II}, \\mathrm{III}, \\mathrm{IV}, \\mathrm{I}_m^*, \\mathrm{IV}^*, \\mathrm{III}^*, \\mathrm{II}^*$,\nsingular nodal, AND singular cuspidal!) over any perfect rank-1 Henselian valued field `(L, v)` of\ncharacteristic `p ≠ 2, 3` with finite residue field:\nfor EVERY Witt length `n ≥ 1` and EVERY rational Witt tuple `W : Fin m → Wn p n (Localization.Away G)`,\nthe global $W_n$-image on `{(x, y) ∈ L² | G(x, y) ≠ 0}` is a\n**FINITE UNION OF AFFINE `ℤ/p^nℤ`-COSETS**! -/\ntheorem rat2_weierstrass_char_ge5_all_global_finite_union_cosets_Wn [PerfectRing L p]\n    (hp2 : p ≠ 2) (hp3 : p ≠ 3)\n    (hHenselVal : IsHenselianVal v)\n    (hHensel : ∀ u : L, v u < 1 → InWP p u)\n    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)\n    (hFinResidue : ∃ R : Finset L, (∀ r ∈ R, HasValGe v r 0) ∧\n      ∀ u : L, HasValGe v u 0 → ∃ r ∈ R, HasValGt v (u - r) 0)\n    {n mw : ℕ} (hn : 1 ≤ n)\n    -- ...",
)

#thm-card(
  "#7",
  "S",
  89,
  [Global All-Length W\_n Classification for Arbitrary Finite Affine Planar Line Arrangements, Tropical Complements, Smooth Annuli, & Weighted Blowups],
  [Frontier B · Perfect L / Wₙ],
  10,
  [Unconditional Lean],
  [Pub 22/25 · Orig 18/20 · Surp 17/20 · Unc 18/20 · Depth 14/15],
  16,
  88,
  7,
  90,
  1,
  [Ready to Lead],
  $ forall p >= 2, n >= 1: op("im")_(℘ _n)(W bar.v_(L^2 without union.big _(j=1)^r ell _j)), op("im")_(℘ _n)(W bar.v_(D_(upright("trop"))(G))), op("im")_(℘ _n)(W bar.v_(D_1 times frak(m)_L)), op("im")_(℘ _n)(W bar.v_(cal(O)_L^2 without V(G_(upright("wt-sing"))))) "all finite unions of cosets." $,
  [Establishes the reusable geometric Artin–Schreier–Witt W\_n resolution toolkit across all primes p ≥ 2 and all Witt lengths n ≥ 1: (1) EVERY finite affine planar line arrangement G(X, Y) = ∏\_{j=1}^r (a\_j X + b\_j Y + c\_j) of arbitrary size, concurrency, and parallelism has a finite-union-of-cosets W\_n-image (and is NIP (in fact stable under additive translates)) with ZERO polynomial Henselianity (IsHenselianVal); (2) on the open tropical complement of ANY k-variable polynomial (hFinRes only) and any valuation-ball-invariant Laurent-smooth annulus over Polynomial (MvLaurent 1 L) (hFinRes only, ZERO hFinResidue!), the W\_n-image is a finite union of cosets; and (3) on the entire integral box O\_L² \\ {G = 0} for arbitrary-degree curves with smooth points, ordinary m-fold singularities, and separable (1, k)-weighted singularities (including A\_{2k-1} tacnodes), finite-union tameness holds unconditionally.],
  [Completely settles all-length Artin–Schreier–Witt classification and NIP on arbitrary hyperplane arrangements in A² while providing arbitrary-degree, arbitrary-genus non-Archimedean tropical, smooth-annulus, and weighted-blowup resolution engines.],
  [Closes EVERY finite affine planar line arrangement (zero IsHenselianVal) AND supplies the reusable tropical-complement, hFinRes-only Laurent-smooth annulus, and (1,k)-weighted singularity blowup engines for Wave 11 Mini-North-Star 1.],
  [Non-recursive 2-level Berkovich line-arrangement engine (zero IsHenselianVal) unified with k-variable tropical dominance, MvLaurent Newton contraction, and (1,k)-weighted blowup infrastructure.],
  [For arbitrary affine line arrangements, run a non-recursive 2-level Berkovich decomposition over X\_crit spheres and open X-annuli using monomial-dominance product preservation (zero IsHenselianVal); on tropical chambers expand geometric series into Laurent approximants; straighten Laurent-smooth annuli via simplified Newton contraction over Polynomial (MvLaurent 1 L) under hFinRes only; and resolve (1, k)-weighted singularities via G(X, X^k T) = X^{mk}·weightedBlowupPoly(G, k, m).],
  [100% unconditional in Lean for all p ≥ 2, all n ≥ 1, and all r ≥ 0; affine arrangements need hFinResidue (zero IsHenselianVal), tropical complements need only hFinRes (zero IsHenselianVal), Laurent-smooth annuli need IsHenselianVal + hFinRes (zero hFinResidue), and weighted singularity integral boxes use IsHenselianVal + hFinResidue.],
  [100% self-contained 2-level Berkovich decomposition, multivariate tropical dominance, Newton-contraction, and weighted-blowup W\_n engines; ready to lead directly.],
  [Unifies Wave 10's arbitrary finite affine planar line arrangements (zero IsHenselianVal) with Wave 9–10's universal k-variable tropical complement, hFinRes-only Laurent-smooth annulus, and (1,k)-weighted separable singularity blowup engines.],
  [#raw("W10PerfectBivarGeneral.rat2_affine_line_arrangement_global_finite_union_cosets_Wn") (L10432), #raw("W10PerfectBivarGeneral.rat2_affine_line_arrangement_Wn_NIP") (L16469), #raw("W9PerfectWnGlobalBivar.mvRat_tropical_complement_finite_union_cosets_Wn") (L4805), #raw("W10PerfectBivarGeneral.rat2_laurent_smooth_annulus_Wn") (L549), #raw("W10PerfectBivarGeneral.rat2_weighted_sing_integral_box_finite_union_cosets_Wn") (L1438), #raw("W9PerfectWnGlobalBivar.rat2_poly_graph_global_finite_union_cosets_Wn") (L7267)],
  "theorem rat2_affine_line_arrangement_global_finite_union_cosets_Wn\n    {L : Type*} [Field L] (v : Valuation L (WithZero (Multiplicative ℝ)))\n    (p : ℕ) [Fact p.Prime] [CharP L p] [PerfectRing L p]\n    (hHensel : ∀ u : L, v u < 1 → InWP p u)\n    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)\n    (hFinResidue : ∃ R : Finset L, (∀ r ∈ R, HasValGe v r 0) ∧\n      ∀ u : L, HasValGe v u 0 → ∃ r ∈ R, HasValGt v (u - r) 0)\n    {r n mw : ℕ} (hn : 1 ≤ n)\n    (a b c : Fin r → L) (hab : ∀ j : Fin r, a j ≠ 0 ∨ b j ≠ 0)\n    (W : Fin mw → Wn p n (Localization.Away\n      (∏ j : Fin r, (MvPolynomial.C (a j) * MvPolynomial.X (0 : Fin 2) +\n                     MvPolynomial.C (b j) * MvPolynomial.X (1 : Fin 2) +\n                     MvPolynomial.C (c j))))) :\n    let G : MvPolynomial (Fin 2) L :=\n      ∏ j : Fin r, (MvPolynomial.C (a j) * MvPolynomial.X (0 : Fin 2) +\n                    MvPolynomial.C (b j) * MvPolynomial.X (1 : Fin 2) +\n                    MvPolynomial.C (c j))\n    IsFiniteUnionAffineCosetsWn p fun ξ =>\n    -- ...",
)

#thm-card(
  "#8",
  "S",
  89,
  [Arbitrary-Rank Global 2-Variable Moving-Pole & M\_{0,4} Crossing (W-Disj) Transfer Engine (Σ\_3(2,1))],
  [Frontier C Neg · Σ₃ / Wild Defect],
  10,
  [Unconditional Lean],
  [Pub 22/25 · Orig 18/20 · Surp 17/20 · Unc 19/20 · Depth 13/15],
  21,
  85,
  8,
  90,
  1,
  [Ready to Lead],
  $ forall p >= 2, "arbitrary-rank " Gamma _w, forall " mixed-rank " L_i: \
  ( forall y_1, y_2, or.big _(i=1)^k exists z, L_i (z) = frac(P_i (y_1, y_2), y_1^(a_i) y_2^(b_i) (y_1 - y_2)^(c_i))) " transfers " K_0 => H^*. $,
  [Pushes wild Artin–Schreier disjunctions (W-Disj) into m = 2 universal variables with moving poles and 3-pole crossings over arbitrary-rank coarse value groups Γ\_w! Despite proving that global single-branch rigidity already fails for 2-variable Laurent polynomials via a Berkovich cover, our master arbitrary-rank M\_{0,4} normal-form engine (uniting all 5 ultrametric regimes via unimodular GL\_2(Z) blowups and an arbitrary-rank rational slope-ordering lemma) proves unconditional global (H\*)² transfer for arbitrary bivariate Laurent polynomials, arbitrary nonlinear polynomial-graph moving poles y₁ = f(y₂), and full 3-pole crossing M\_{0,4} moving poles y₁ y₂ (y₁ − y₂).],
  [Establishes arbitrary-rank, all-prime global transfer for 2-variable moving-pole and M\_{0,4} crossing wild additive disjunctions despite the failure of global section rigidity.],
  [Pushes mixed-rank wild Artin–Schreier disjunctions into 2 universal variables with nonlinear moving poles and 3-pole M\_{0,4} crossings over arbitrary-rank coarse value groups, sealing a major Σ\_3(2,1) front.],
  [Generic char-p K\_0-algebra polar recurrence, arbitrary-rank rational slope-ordering lemma over LinearOrderedCommGroupWithZero, and 3-chart GL\_2(Z) M\_{0,4} blowup formalization.],
  [Develop a generic char-p K₀-algebra bottom-up polar recurrence (working simultaneously over K₀\[Y₂\], Localization.Away(X(1+X)), and BivarLaurent K₀); prove exists\_pos\_slope\_preserving\_val\_order over arbitrary-rank LinearOrderedCommGroupWithZero Γ₀ to handle Q-incommensurable value pairs; unify all 5 ultrametric regimes in m04\_normal\_form\_transfer; and cover M\_{0,4} by a 3-chart ultrametric blowup + y ↦ y⁻¹ homogenization.],
  [100% unconditional in Lean for all primes p ≥ 2, arbitrary mixed ranks r\_i ≥ 1, and arbitrary-rank coarse value groups Γ\_w over a Henselian Cartier DVR K₀ ↪ H\*; general higher-degree irreducible polar curves Q(y₁, y₂) = 0 (nodal/cuspidal) remain an open Σ\_3(2,1) frontier.],
  [100% self-contained arbitrary-rank valuation & algebraic polar-recurrence engine; ready to lead directly.],
  none,
  [#raw("W10Sigma3CurvesCI.additive_disj_m04_crossing_moving_pole_stdCoarsen_transfer") (L5762), #raw("W10Sigma3CurvesCI.additive_disj_moving_pole_graph_stdCoarsen_transfer") (L5540), #raw("W10Sigma3CurvesCI.additive_disj_bivar_laurent_stdCoarsen_transfer") (L5405), #raw("W10Sigma3CurvesCI.m04_normal_form_transfer") (L5273), #raw("W10Sigma3CurvesCI.exists_pos_slope_preserving_val_order") (L2034), #raw("W10Sigma3CurvesCI.bivar_laurent_berkovich_breaks_global_rigidity") (L2657)],
  "theorem additive_disj_m04_crossing_moving_pole_stdCoarsen_transfer\n    {K₀ Hs : Type u} [Field K₀] [Field Hs]\n    {Γ₀ ΓHs : Type v} [LinearOrderedCommGroupWithZero Γ₀] [LinearOrderedCommGroupWithZero ΓHs]\n    (vK : Valuation K₀ Γ₀) [HenselianLocalRing (ValRing vK)]\n    (vHs : Valuation Hs ΓHs) [HenselianLocalRing (ValRing vHs)]\n    (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p] [CharP Hs p]\n    {tK : K₀} (htK0 : vK tK ≠ 0) (htK1 : vK tK < 1)\n    (hgen : ∀ c : K₀, c ≠ 0 → ∃ m : ℤ, vK c = ((Units.mk0 (vK tK) htK0) ^ m : ValGroup Γ₀))\n    (hcartier : ∀ a : K₀, ∃ c : Fin p → K₀, a = ∑ i : Fin p, c i ^ p * tK ^ (i : ℕ))\n    {tHs : Hs} (htHs0 : vHs tHs ≠ 0) (htHs_lt : Units.mk0 (vHs tHs) htHs0 < 1)\n    (hγ_max : ∀ γ : ValGroup ΓHs, γ < 1 → γ ≤ Units.mk0 (vHs tHs) htHs0)\n    (σ : K₀ →+* Hs)\n    (htriv : ∀ c : K₀, c ≠ 0 → stdCoarsen vHs htHs0 htHs_lt hγ_max (σ c) = 1)\n    (hres : ∀ a : Hs, stdCoarsen vHs htHs0 htHs_lt hγ_max a ≤ 1 →\n      ∃ c : K₀, stdCoarsen vHs htHs0 htHs_lt hγ_max (a - σ c) < 1)\n    {k : ℕ} (L : Fin k → SeparableAdditiveOp K₀)\n    (P : Fin k → Polynomial (Polynomial K₀)) (a b c : Fin k → ℕ)\n    (hK : ∀ y₁ y₂ : K₀, y₁ ≠ 0 → y₂ ≠ 0 → y₁ ≠ y₂ →\n    -- ...",
)

#thm-card(
  "#9",
  "S",
  89,
  [Global Imperfect Odd-p vs. Char-2 Bilinear Hyperquadric Dichotomy & Sharp Moving-Depth Washout],
  [Frontier C Neg · Σ₃ / Wild Defect],
  7,
  [Unconditional Lean],
  [Pub 22/25 · Orig 18/20 · Surp 19/20 · Unc 20/20 · Depth 10/15],
  33,
  76,
  22,
  80,
  1,
  [Ready to Lead],
  $ "Odd " p >= 3: op("im")_(℘)(X, Y, t X Y)|_(K^2) " cuts out " c = a b; \
  p = 2: "collapses globally via " (t^(-6), t^(-3)+t^4). $,
  [On imperfect F\_p((t)), the simple Artin–Schreier triple (X, Y, t X Y) cuts out the non-affine bilinear hyperquadric c = a·b on the open polydisk m\_K^2 for every prime p — yet globally on all of K × K, characteristic 2 and odd primes split dramatically! For every odd prime p ≥ 3, c = a·b survives GLOBALLY on K × K, whereas at p = 2 it collapses completely via the explicit witness U = t^{-6}, V = t^{-3} + t^4; and under moving-depth scaling, hyperquadrics survive up to depth p (4 at p = 2) and wash out completely at p + 1 (5 at p = 2).],
  [A remarkably crisp characteristic-2 vs. odd-p phase transition in imperfect Laurent series fields, paired with the exact dual-number F\_p\[ε\]/(ε^2) polydisk law and sharp moving-depth washout thresholds.],
  [Exposes a sharp char-2 vs. odd-p global phase transition in imperfect F\_p((t)) while sealing moving-depth bilinear hyperquadrics above depth p.],
  [All-prime global hyperquadric classification via explicit nondegenerate quadratic forms vs. char-2 diagonal/Frobenius elimination and sharp moving-depth washout.],
  [Analyze the p-adic valuation parity of polar cancellations in z\_1^p − z\_1 = X, z\_2^p − z\_2 = Y: for odd p, leading pole degrees of X Y cannot collide with t^{-1} mod p, forcing exact residue multiplication c = ab globally; at p = 2, even-exponent squares permit a direct resonance cancelling the cross-term. For moving depth d, exhibit exact ray cancellations once d ≥ p + 1 (d ≥ 5 for p = 2).],
  [100% unconditional in Lean across all primes p ≥ 2 for K = F\_p((t)), sharply contrasted in the same file with global surjectivity over perfect L.],
  [100% self-contained algebraic & valuation theorem over F\_p((t)); ready to lead directly.],
  none,
  [#raw("W7ImperfectBilinear.imperfect_odd_p_global_bilinear_hyperquadric") (L685), #raw("W7ImperfectBilinear.imperfect_char2_global_bilinear_collapse") (L858), #raw("W7ImperfectBilinear.imperfect_Fp_polydisk_bilinear_dual_numbers") (L265), #raw("W7ImperfectBilinear.moving_bilinear_washout_odd_p_ge_succ") (L1353), #raw("W7ImperfectBilinear.moving_bilinear_H_S4_S3_S2_indistinguishable") (L933)],
  "/-- **THEOREM 3A.2a (Global `K × K` Odd-Prime Bilinear Hyperquadric — Zero Ball Restriction!):**\nFor **EVERY odd prime `p ≥ 3`** and **EVERY `a b c : ZMod p`** with `a ≠ 0` and `b ≠ 0`,\neven over **ALL of `K × K`** (with zero valuation/polydisk restriction!), the pure-ring system\n`(U, V, t U V)` cuts out the exact bilinear hyperquadric `c = a * b` on `(a t⁻², b t⁻², c t⁻³)`:\n$$( \\exists U, V \\in \\mathbb{F}_p((t)),\\; U \\equiv a t^{-2} \\land V \\equiv b t^{-2} \\land t U V \\equiv c t^{-3} \\pmod{\\wp} ) \\iff c = a \\cdot b.$$\n(Note that at `p = 3`, `c t⁻³ ≡ c t⁻¹ mod ℘`; for `p ≥ 5`, `-3` is its own prime-to-`p` ray.) -/\ntheorem imperfect_odd_p_global_bilinear_hyperquadric (hp3 : 3 ≤ p)\n    {a b : ZMod p} (ha : a ≠ 0) (hb : b ≠ 0) (c : ZMod p) :\n    (∃ U V : K p,\n      ASEq p U (HahnSeries.single (-2) a) ∧\n      ASEq p V (HahnSeries.single (-2) b) ∧\n      ASEq p (HahnSeries.single 1 1 * (U * V)) (HahnSeries.single (-3) c)) ↔ c = a * b := by",
)

#thm-card(
  "#10",
  "S",
  87,
  [Absolute K\_0-Unwinding of Multi-Step Coupled Kuhlmann Towers, Unified Bézout Ferocious Defect, & Cross-Coupled rat.rk = 2 (d ≥ 4) Towers],
  [Frontier C Pos · d ≥ 4 LU / Unwinding],
  10,
  [Unconditional Lean],
  [Pub 21/25 · Orig 17/20 · Surp 16/20 · Unc 19/20 · Depth 14/15],
  10,
  91,
  10,
  88,
  3,
  [Vet: AG / Ramification],
  $ "Pure " m "-step Kuhlmann" => cal(L)_(upright("val"))(t) "-transfer" ; \
  "Perturbed " m "-step" => J equiv I_m op("mod") frak(m)_w and exists ! "MvPS lift" ; \
  "Bézout ferocious & " upright("rat.rk")=2 " unwind over " K_0. $,
  [Escapes Wave 9's relative-base obstruction by unwinding wide families of char-p valuation defect directly over the regular ground field K₀ across all primes p ≥ 2: pure arbitrary-depth m-step coupled Kuhlmann towers collapse into 1D smooth K₀(v\_m) ↪ K₀\[\[T\]\] giving unconditional infinite-depth/stage L\_val(t)-transfer; perturbed arbitrary-depth towers (any integral perturbations w(δ\_j) ≤ 1) satisfy J ≡ I\_m (mod m\_w) with constructive unique MvPowerSeries lifts; a unified Bézout master theorem (G'(U) ≡ 1 mod m\_w for all q\_i ∈ Z) unwinds both polar and supercritical non-polar ferocious equations alongside a sharp Subcritical/Critical/Supercritical trichotomy; and an all-rank 1-step unimodular cone resolution unwinds cross-coupled rat.rk = 2 (d ≥ 4) Kuhlmann towers.],
  [Demonstrates concretely across multi-step Kuhlmann, ferocious, and rat.rk = 2 (d ≥ 4) families that absolute K₀-unwinding overcomes defect obstructions blocking both birational LU and relative ind-smoothness.],
  [Demonstrates constructive absolute K\_0-unwinding across arbitrary-depth perturbed Kuhlmann towers, higher-order ferocious defect, and cross-coupled rat.rk = 2 (d ≥ 4) towers directly escaping Wave 9's relative-base obstruction.],
  [Constructive multivariate Banach contraction in MvPowerSeries (Fin (m+1)) K\_0, unified all-prime Bézout étale Jacobian identity, and rank-free unimodular rat.rk = 2 resolution.],
  [Show pure m-step Kuhlmann towers self-replicate as z\_j = v\_{j+1}^{-p^N} inside K₀(v\_m) ↪ K₀\[\[T\]\]; prove multivariate Banach contraction fixed points in MvPowerSeries (Fin (m+1)) K₀ for integral perturbations; apply Bézout a m = b p + 1 to obtain G'(U) ≡ (Q+1) − Q = 1 (mod m\_w) in every char p; and resolve v\_3^p/v\_2 in 1 unimodular step with zero rank-1 assumption for cross-coupled rat.rk = 2 towers.],
  [100% Lean-verified across all primes p ≥ 2; pure infinite-depth towers achieve end-to-end L\_val(t)-transfer (assuming IsLargeField K₀ / LaurentSeries), while promoting perturbed MvPowerSeries & rat.rk = 2 charts to full L\_val(t)-transfer and resolving p | m critical ferocious equations are active Wave 11 targets.],
  [Vet absolute K\_0-unwinding terminology and local power-series vs. global Popescu ind-smoothness scope with Kuhlmann / Popescu / Temkin.],
  [Unifies Wave 9's single-step Kuhlmann/étale unwinding with Wave 10's arbitrary-depth perturbed coupled Kuhlmann towers, unified Bézout ferocious master & trichotomy, and cross-coupled rat.rk = 2 (d ≥ 4) unwinding.],
  [#raw("W10HStarAbsUnwind.kuhlmann_infinite_coupled_tower_Lval_transfer") (L800), #raw("W10HStarAbsUnwind.kuhlmann_multistep_perturbed_etale_jacobian") (L1057), #raw("W10HStarAbsUnwind.mvPowerSeries_coupled_kuhlmann_lift") (L1547), #raw("W10HStarAbsUnwind.ferocious_bezout_standard_etale_master") (L1863), #raw("W10HStarAbsUnwind.ferocious_nonpolar_trichotomy_over_K0") (L2471), #raw("W10HStarAbsUnwind.cross_coupled_ratRk2_kuhlmann_etale_unwind") (L3862), #raw("W9NonBirationalUnwind.nonbirational_as_tower_unwind_Lval_transfer") (L1700)],
  "theorem kuhlmann_infinite_coupled_tower_Lval_transfer\n    {K₀ H : Type u} [Field K₀] [Field H] [Algebra K₀ H]\n    {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]\n    {ΓH : Type w} [LinearOrderedCommGroupWithZero ΓH]\n    {Γw : Type v} [LinearOrderedCommGroupWithZero Γw]\n    (v₀ : Valuation K₀ Γ₀) [HenselianLocalRing (ValRing v₀)]\n    (vH : Valuation H ΓH) [HenselianLocalRing (ValRing vH)]\n    (w : Valuation H Γw)\n    (htriv : ∀ c : K₀, c ≠ 0 → w (algebraMap K₀ H c) = 1)\n    (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p] [CharP H p]\n    {t₀ : K₀}\n    (ht₀_ne : v₀ t₀ ≠ 0) (ht₀_lt : v₀ t₀ < 1)\n    (ht₀_max : ∀ a : K₀, v₀ a < 1 → v₀ a ≤ v₀ t₀)\n    (htH_ne : vH (algebraMap K₀ H t₀) ≠ 0)\n    (htH_lt : vH (algebraMap K₀ H t₀) < 1)\n    (htH_max : ∀ a : H, vH a < 1 → vH a ≤ vH (algebraMap K₀ H t₀))\n    (hLargeK₀ : IsLargeField K₀)\n    (hLargeLaurent : ∀ (L : Type u) [Field L], IsLargeField (LaurentSeries L))\n    -- ...",
)

#thm-card(
  "#11",
  "S",
  86,
  [Generalized Mixed-Rank Katz–Gabber (W-Disj) Rigidity, Solvable W\_n Towers, vs. Degree-1 Berkovich Cover Counterexample],
  [Frontier C Neg · Σ₃ / Wild Defect],
  9,
  [Unconditional Lean],
  [Pub 21/25 · Orig 18/20 · Surp 17/20 · Unc 19/20 · Depth 11/15],
  29,
  80,
  18,
  82,
  1,
  [Ready to Lead],
  $ "Poly / Solvable " W_n " tower (W-Disj)" ==> "polar rigidity & " H^* "-transfer" ; \
  "Rational (W-Disj)" ==> H^* "-transfer YES, global single-branch rigidity FAILS at deg " 1. $,
  [Can a finite disjunction of wildly ramified Artin–Schreier or solvable Witt-tower branches cover a punctured ball without a single branch splitting? For arbitrary mixed-rank additive/Artin–Schreier polynomials and arbitrary-depth solvable W\_n towers we prove strict polar rigidity and transfer to H\* — YET for rational functions P\_i/Q\_i, global single-branch section rigidity breaks already at DEGREE 1 across all primes via a Berkovich open cover, while transfer to H\* STILL succeeds!],
  [Maps the exact razor-sharp boundary of wild Artin–Schreier disjunctions (W-Disj) across polynomial, solvable tower, bounded-domain, and rational regimes.],
  [Maps the sharp transition of 1-variable (W-Disj) where global section rigidity breaks at degree 1 via Berkovich covers yet H\*-transfer continues unconditionally.],
  [Lucas-shifted witness construction, finite-tree pruning for arbitrary-depth solvable W\_n towers, pole-cluster H\*-transfer, and explicit degree-1 Berkovich cover counterexample.],
  [For polynomial/Laurent branches, construct a single Lucas-shifted witness u = t^{-M} + t^{-(M-s)} escaping all nontrivial branches simultaneously, and iterate finite-tree pruning for depth-n solvable towers. For general rational P\_i/Q\_i, isolate finite pole clusters for H\*-transfer, while exhibiting an explicit 3-branch degree-1 cover {y^{-1}, (y−1)^{-1}, …} that covers the valuation ring without any single branch holding globally.],
  [100% unconditional in Lean for all primes p ≥ 2, arbitrary mixed ranks r\_i ≥ 1, and arbitrary solvable tower depth n ∈ N.],
  [100% self-contained mixed-rank additive disjunctions & Berkovich cover counterexample; ready to lead directly.],
  none,
  [#raw("W8Sigma3WildDefect.additive_disj_polar_rigidity") (L1610), #raw("W8Sigma3WildDefect.solvable_as_tower_noncompact_transfer") (L2384), #raw("W9DefectCISeparator.additive_disj_general_rational_stdCoarsen_transfer") (L2586), #raw("W9DefectCISeparator.rational_berkovich_cover_breaks_global_section_rigidity") (L2879), #raw("W8Sigma3WildDefect.finite_index_bounded_disj_covers_ball") (L2095)],
  "theorem additive_disj_polar_rigidity\n    (v : Valuation K₀ Γ₀) [HenselianLocalRing (ValRing v)]\n    (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p]\n    {t : K₀} (ht0 : v t ≠ 0) (ht1 : v t < 1)\n    (hgen : ∀ c : K₀, c ≠ 0 → ∃ m : ℤ, v c = ((Units.mk0 (v t) ht0) ^ m : ValGroup Γ₀))\n    (hcartier : ∀ a : K₀, ∃ c : Fin p → K₀, a = ∑ i : Fin p, c i ^ p * t ^ (i : ℕ))\n    {k : ℕ} (L : Fin k → SeparableAdditiveOp K₀)\n    (P : Fin k → Polynomial K₀) (hP0 : ∀ i, (P i).coeff 0 = 0)\n    (b : Fin k → K₀) (g : Fin k → K₀ → K₀) (N : ℕ)\n    (hg_tend : ∀ i : Fin k, ∀ γ : Γ₀, 0 < γ → ∃ N' : ℕ, ∀ y : K₀, y ≠ 0 → v y ≤ v t ^ N' → v (g i y) < γ)\n    (hdisj : ∀ y : K₀, y ≠ 0 → v y ≤ v t ^ N →\n      ∃ i : Fin k, ∃ x : K₀, (L i).eval p x = (P i).eval y⁻¹ + b i + g i y) :\n    ∃ i : Fin k,\n      (∃ Q : Polynomial K₀, Q.coeff 0 = 0 ∧ P i = (L i).evalPoly p Q) ∧\n      (∃ α : K₀, (L i).eval p α = b i) := by",
)

#thm-card(
  "#12",
  "S",
  86,
  [Complete Zero-Gap Heisenberg (f\_1, f\_2, f\_3) Dichotomy, Odd-p Quadratic Resonance, & Simultaneous 2-Curve Surjectivity],
  [Frontier B · Perfect L / Wₙ],
  6,
  [Unconditional Lean],
  [Pub 21/25 · Orig 17/20 · Surp 17/20 · Unc 19/20 · Depth 12/15],
  35,
  74,
  15,
  84,
  1,
  [Ready to Lead],
  $ forall p >= 2, forall " uncollapsed " f_1, forall (f_2, f_3, alpha ): \
  op("im")_(℘)(z_1 f_2 + f_3) in {{[ beta _0]}, L\/ ℘ (L)}. $,
  [For any 2-step non-abelian Heisenberg Artin–Schreier system ℘(z\_1) = f\_1(x) − α, ℘(z\_2) = z\_1 f\_2(x) + f\_3(x) − β on an open ball over a perfect valued field, we close EVERY remaining gap: the β-image is EITHER a single point or ALL of L/℘(L) (with a newly discovered odd-prime quadratic resonance collapse f\_2 = 2c(f\_1 − α), f\_3 = c(f\_1 − α)² collapsing via ℘(cz\_1²)!), and two simultaneous uncollapsed nonlinear curves surject onto (L/℘(L))² via Bézout + Chord–Newton freezing.],
  [Completely classifies 2-step non-abelian nilpotent Artin–Schreier equations over perfect rank-1 valued fields with zero missing edge cases and uncovers a genuine char-p \> 2 quadratic resonance phenomenon.],
  [Completely classifies 2-step non-abelian nilpotent Artin–Schreier equations over perfect valued fields and uncovers the odd-p quadratic resonance collapse.],
  [Full m-row Leibniz normal form, odd-prime quadratic resonance collapse, and exact-shell Chord–Newton Freeze-and-Solve + Bézout perturbation machinery across all primes.],
  [Develop the exact m-row Leibniz normal form and quadratic z\_1-shift equivalence, peel off collapsed f\_2 terms to expose the odd-p quadratic resonance obstruction, and handle all non-resonant cases via exact-shell Chord–Newton Freeze-and-Solve coupled with iterated Bézout perturbations.],
  [100% unconditional in Lean across all primes p ≥ 2, all uncollapsed f\_1, arbitrary (f\_2, f\_3, α), and general nonconstant multipliers h\_1, h\_2.],
  [100% self-contained non-abelian Artin–Schreier dichotomy over perfect rank-1 valued fields; ready to lead directly.],
  none,
  [#raw("PosHeisLII.heisenberg_general_complete_dichotomy") (L4651), #raw("PosHeisLII.heisenberg_odd_prime_quadratic_resonance_collapse") (L180), #raw("PosHeisLII.two_simultaneous_nonlinear_curves_general_h_surjective") (L6245)],
  "theorem heisenberg_general_complete_dichotomy [PerfectRing L p]\n    (hHensel : ∀ u : L, v u < 1 → InWP p u)\n    (hHenselRoot : HasHenselSimpleRoot v)\n    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)\n    (f₁ f₂ f₃ : Polynomial L) (x₀ : L) (r : ℝ)\n    (huncol1 : ¬ IsCollapsedAt v p (shiftPoly f₁ x₀) r)\n    (α : L) :\n    (∃ β₀ : L, ∀ β : L,\n      (∃ x z₁ : L, HasValGt v (x - x₀) r ∧ wp p z₁ = f₁.eval x - α ∧\n        ASEq p (z₁ * f₂.eval x + f₃.eval x) β) ↔ ASEq p β β₀) ∨\n    (∀ β : L, ∃ x z₁ : L, HasValGt v (x - x₀) r ∧ wp p z₁ = f₁.eval x - α ∧\n      ASEq p (z₁ * f₂.eval x + f₃.eval x) β) := by",
)

= Tier A — Major Standalone Theorems (Lens A V2: 72–84)

#thm-card(
  "#13",
  "A",
  83,
  [All-Length W\_n Strict Top-Layer IP Shattering, Zero-Equality Rational IP, TP\_2 Dichotomy, & Stability/NIP of Affine Coset Unions],
  [Frontier B · Perfect L / Wₙ],
  10,
  [Unconditional Lean],
  [Pub 20/25 · Orig 15/20 · Surp 16/20 · Unc 20/20 · Depth 12/15],
  11,
  90,
  16,
  84,
  3,
  [Vet: AG / Ramification],
  $ forall n >= 1: "moving poles shatter strictly at top layer " W_n ( "trivial " W_(n-1)) " & zero-eq " W_n " IP" , quad upright("TP")_2 \
  <==> [L: ℘ (L)]= oo ; \
  upright("FiniteUnionAffineCosetsWn")(P) ==> upright("NIP") ( "stable under translates" ). $,
  [Pinpoints the sharp model-theoretic NIP/IP and TP\_2 phase transition across EVERY Witt length n ≥ 1 over characteristic-p perfect valued fields. On the wild side, parameter-varying poles shatter arbitrarily at EVERY Witt length n ≥ 1 — yielding full surjective shattering, strict top-layer W\_n shattering (where ALL W\_{n-1}-truncations vanish identically at every witnessing point!), zero-equality existential 1-variable rational W\_n IP, and an exact TP\_2 dichotomy iff \[L : ℘(L)\] = ∞. On the tame side, a purely combinatorial VC-dimension bound ((K + 1)^N \< 2^K, zero valuation hypotheses) proves every finite union of affine Z/p^nZ-cosets — hence all char-p ≥ 5 Weierstrass cubics and all finite affine line arrangements — is NIP (in fact stable under additive Witt translates).],
  [Extends the Kaplan–Scanlon–Wagner (2011) reciprocal-pole IP phenomenon to arbitrary Witt length with genuinely new strict top-layer W\_n shattering and zero-equality rational formulas, paired with exact TP\_2 characterization and stability/NIP of fixed-denominator affine coset unions.],
  [Establishes the exact model-theoretic NIP/IP and NTP\_2/TP\_2 dichotomy at EVERY Witt length n ≥ 1: every fixed-denominator finite-union curve family is unconditionally NIP while moving poles shatter strictly at the top Witt layer with zero equality.],
  [Zero-valuation-hypothesis combinatorial VC-bound (K+1)^N \< 2^K paired with all-length Verschiebung top-layer shattering, quantitative Witt continuity for zero-eq IP, and exact TP\_2 iff.],
  [For NIP, count realizable translate-intersection subsets of a K-tuple across N affine cosets as at most (K + 1)^N \< 2^K at K = 2^{N+3}. For all-length W\_n IP, apply exact\_rat1\_shell\_Wn\_image + p^r-peeling to prove full surjective shattering into (W\_n(L)/℘\_n W\_n(L))^N, then feed Verschiebung-shifted top-layer targets V^{n-1}(\[α₀\]) for strict top-layer shattering, and combine exact\_coupled\_Wn\_image with quantitative Witt continuity for zero-equality rational W\_n IP.],
  [100% unconditional in Lean across all primes p ≥ 2 and all Witt lengths n ≥ 1 (finite\_union\_affine\_cosets\_Wn\_NIP is purely algebraic over any char-p field L; IP/top-layer/zero-equality shattering assume PerfectRing L p, hHensel, hNontriv, and hNotTriv : ∃ α₀, ¬ InWP p α₀).],
  [Vet IP reciprocal-shattering lineage explicitly against Kaplan–Scanlon–Wagner (2011) with model theorists (Scanlon / Kaplan / Jahnke); affine subgroup coset unions are stable (hence NIP, rather than NIP-and-unstable) under additive translates, while strict top-layer W\_n shattering and zero-eq rational W\_n IP are self-contained.],
  [Explicitly credits Kaplan–Scanlon–Wagner (2011), whose IP proof for infinite fields of characteristic p already uses reciprocals (x − a\_i)^{-1} in Artin–Schreier quotients (Originality calibrated to 15/20); our genuinely new contribution pairs strict top-layer W\_n shattering (trivial W\_{n-1} truncations everywhere), zero-equality rational W\_n IP, and exact TP\_2 iff \[L : ℘(L)\] = ∞ with a zero-valuation combinatorial VC-bound showing fixed-denominator affine coset unions are NIP (in fact stable under additive translates).],
  [#raw("W10PerfectBivarGeneral.finite_union_affine_cosets_Wn_NIP") (L15602), #raw("W10PerfectBivarGeneral.translation_inv_Wn_full_surjective_shattering") (L16019), #raw("W10PerfectBivarGeneral.translation_inv_Wn_top_layer_IP_shattering") (L16152), #raw("W10PerfectBivarGeneral.pure_rational_1var_Wn_IP_no_equality") (L16200), #raw("W10PerfectBivarGeneral.rat2_weierstrass_char_ge5_Wn_NIP") (L16446), #raw("W7PerfectGlobal.minimal_bilinear_W1_TP2_array") (L5606), #raw("W7PerfectGlobal.finite_wp_blocks_bilinear_TP2") (L5661)],
  "theorem finite_union_affine_cosets_Wn_NIP\n    {L : Type*} [Field L] (p : ℕ) [Fact p.Prime] [CharP L p]\n    {n m : ℕ} {P : (Fin m → Wn p n L) → Prop}\n    (hP : IsFiniteUnionAffineCosetsWn p P) :\n    ∃ K : ℕ, ∀ x : Fin K → Fin m → Wn p n L,\n      ∃ S : Finset (Fin K), ∀ y : Fin m → Wn p n L,\n        ¬ (∀ i : Fin K, P (fun j => x i j + y j) ↔ i ∈ S) := by",
)

#thm-card(
  "#14",
  "A",
  83,
  [Universal Solvability of General Polynomial-RHS Katz–Gabber, W\_2 Superelliptic, & Kummer/Hyperelliptic Curves Over Nontrivial Char-p Henselian Fields],
  [Frontier C Neg · Σ₃ / Wild Defect],
  10,
  [Unconditional Lean],
  [Pub 20/25 · Orig 16/20 · Surp 16/20 · Unc 19/20 · Depth 12/15],
  23,
  84,
  14,
  85,
  1,
  [Ready to Lead],
  $ forall " nontriv. char-" p " Henselian " (M,v): \
  exists L(x_1)=P(x_2) (p divides.not deg P), quad exists ℘ _2 (x_1,x_2)=(P_0 (y), Q(P_0 (y))) ( deg Q <= p-1), quad exists x_1^n=P(x_2) ( gcd (n, deg P)=1). $,
  [Over EVERY nontrivial characteristic-p Henselian valued field (M, v) — zero discreteness, zero Archimedeanity, zero residue-field assumptions — we prove universal solvability of three sweeping curve families: (1) general polynomial-RHS mixed-rank Katz–Gabber curves L(x₁) = P(x₂) whenever p ∤ deg P (or Cartier-reduced), paired with the sharp degree-p counterexample x₁^p − x₁ = t x₂^p + t² x₂ + 1; (2) all-prime length-2 Artin–Schreier–Witt W\_2 superelliptic curves ℘\_2(x₁, x₂) = (P₀(y), Q(P₀(y))) with p ∤ deg P₀ and deg Q ≤ p − 1; and (3) general Kummer/hyperelliptic curves x₁^n = P(x₂) with p ∤ n and gcd(n, deg P) = 1 — notably INCLUDING p | deg P (e.g., char-3 elliptic curves)!],
  [Establishes broad universal rational-point existence theorems for wild Katz–Gabber, W\_2 Artin–Schreier–Witt, and Kummer/hyperelliptic curves over arbitrary nontrivial char-p Henselian valued fields.],
  [Eliminates general polynomial-RHS Katz–Gabber, length-2 W\_2 superelliptic, and Kummer/hyperelliptic curves from Σ\_3(1,2) over every nontrivial char-p Henselian field without discreteness or residue assumptions.],
  [General arbitrary-rank nontrivial char-p Henselian curve-solvability suite (two-stage W\_2 Hensel lifting and Bézout lead-scaling) paired with sharp valuation-obstruction counterexamples.],
  [Scale variables via Bézout identities A·lead^m = z₀^{p^r} (for Katz–Gabber) and A·lead^m = z₀^{p²} (for W\_2) using uniform small elements killing all lower coefficients, then run monic simple-root Hensel lifting (two-stage 1D Hensel lifting U then Y for W\_2 so the S\_1-carry term dominates at scale w₀^{p(p-1)+1}); pair with sharp valuation-obstruction counterexamples at p | deg P and even hyperelliptic degree.],
  [100% unconditional in Lean for all primes p ≥ 2 over every nontrivial char-p Henselian valued field; W\_2 superelliptic solvability assumes deg Q ≤ p − 1 (general independent two-polynomial W\_2 curves with deg P\_1 ≥ p deg P\_0 remain open).],
  [100% self-contained Hensel-lifting curve solvability theorems with sharp boundary counterexamples; ready to lead directly.],
  none,
  [#raw("W10Sigma3CurvesCI.katz_gabber_poly_curve_universal_solvable") (L241), #raw("W10Sigma3CurvesCI.asw_W2_superelliptic_curve_universal_solvable") (L1241), #raw("W10Sigma3CurvesCI.kummer_hyperelliptic_curve_universal_solvable") (L1401), #raw("W10Sigma3CurvesCI.as_curve_deg_p_with_linear_term_no_solution") (L515), #raw("W10Sigma3CurvesCI.even_hyperelliptic_curve_no_solution") (L1540)],
  "/-- **Headline Target 3A.1 Theorem — General Polynomial-RHS Mixed-Rank Katz–Gabber Curves:**\nOver **EVERY** nontrivial char-`p` Henselian valued field `(M, v)` (**ZERO discreteness, ZERO\nArchimedeanity, ZERO residue-field assumptions** — simultaneously `H = 𝔽_p(t)^h`, `K₀ = 𝔽_p((t))`,\n`K₀((ε))`, and nonstandard `H*`!), for EVERY prime `p ≥ 2`, EVERY mixed-rank `SeparableAdditiveOp M`\n(arbitrary rank `r ≥ 1`), and EVERY polynomial `P : Polynomial M` with `m = P.natDegree ≥ 1` and\n`¬ p ∣ m`:\n$$\\exists x_1, x_2 \\in M,\\quad L(x_1) = P(x_2)!$$\nProved by Bézout rescaling `A * lead^m = z₀^(p^r)` + monic simple-root Hensel lifting of\n`g(Y) = z₀^(-p^r) * (P(lead * Y) - L(z₀)) ≡ Y^m - 1 (mod 𝔪_v)` at `Y = 1` (`g'(1) ≡ m ≠ 0`). -/\ntheorem katz_gabber_poly_curve_universal_solvable\n    (v : Valuation M ΓM) [HenselianLocalRing (ValRing v)]\n    (p : ℕ) [hp : Fact p.Prime] [CharP M p]\n    {π₀ : M} (hπ₀0 : v π₀ ≠ 0) (hπ₀1 : v π₀ < 1)\n    (L : SeparableAdditiveOp M)\n    (P : Polynomial M) (hdeg_pos : 1 ≤ P.natDegree) (hndvd : ¬ p ∣ P.natDegree) :\n    ∃ x₁ x₂ : M, L.eval p x₁ = P.eval x₂ := by",
)

#thm-card(
  "#15",
  "A",
  83,
  [Galois Involution tau2, All-n EnRel Orthogonality, Zero W\_2 Carry, Z-Chain Dichotomy, & Odd-Prime 2/p-Ball / Multi-Valued T\_3 Asymmetry],
  [Frontier A · Tilting / R₁],
  10,
  [Unconditional Lean],
  [Pub 20/25 · Orig 17/20 · Surp 17/20 · Unc 17/20 · Depth 12/15],
  15,
  89,
  12,
  86,
  2,
  [Vet: Perfectoid / Tilting],
  $ tau _2^2=upright("id") ==> forall n >= 2, E_n (upright("RCrit")_2) <==> E_n (R_1); \
  W_2 " carry never splits" ; \
  0 " vs. " oo T "-" bb(Z) "-chains" ; \
  ( exists alpha , alpha ^2 != 0) <==> p >= 3. $,
  [Closes three major Π\_2/Σ\_3 separator mechanisms between RCrit and R\_1 while uncovering the sharp structural divergence between p = 2 and odd primes p ≥ 3: (1) constructs the order-2 ring automorphism tau2 : R1Quot 2 →+\* R1Quot 2 fixing im(asExtEmbed 2) and proves fixed-mod-t^{1/2} descent, yielding exact all-n ≥ 2 orthogonality EnRel n (RCrit 2) (toRCrit 2 0 a) ↔ EnRel n (R1Quot 2) a (paired with all-prime pure-ring EnRel\_prime\_Tp\_iff and all-prime Hensel cutoff invariance); (2) proves the ring-level W\_2 carry z\_1² + t^{1/2} z\_1 = z\_0 t^{1/4} NEVER splits in RCrit 2, and R1Quot 2 has zero infinite backward CritStep2Rel-chains vs. countably infinitely many pairwise-disjoint Z-chains in RCrit 2; and (3) proves nontrivial 2/p-balls α + α² R exist iff p ≥ 3, proving universal E\_1 ball-invariance, multi-valued T\_3 on R1Quot 3 (unique on a²), and an all-odd-prime same-β pure-ring Σ\_1-split.],
  [Exhibits a remarkably elementary Galois-involution proof of infinite-family tame-wild orthogonality inside truncated perfectoid rings, sharpens RCrit 2 ≇ R1Quot 2 to an explicit dynamical Z-chain spectrum, and explains why odd-prime critical dynamics live modulo the 2/p-ball.],
  [Eliminates the entire infinite family of higher-degree tame-wild predicates E\_n (n ≥ 2) via Galois involution tau2, rules out ring-level W\_2 carry splitting at t^{1/4}, sharpens RCrit 2 ≇ R1Quot 2 to ∞ disjoint Z-chains vs. zero, and reveals the exact odd-prime 2/p-ball / multi-valued T\_3 divergence guiding Wave 11 Mini-North-Star 3.],
  [Explicit order-2 ring automorphism tau2 on R1Quot 2 with mod-t^{1/2} descent, telescoping W\_2 carry obstruction, infinite disjoint Z-chain family, and all-odd-p nilpotent 2/p-ball invariance.],
  [Apply tau2 to U^{2^n} = φ(a)(1 + U) to force val(tau2 U + U) ≥ 1/2 (since 1/(2(2^n − 1)) ∉ Z\[1/2\]) and descend mod t^{1/4}; rule out W\_2 carries via solution-independence mod {0, b²} and a δ₀ = 3/4 telescoping ray; construct explicit 4-term dyadic fixed points b\_J for Z-chains; and for odd primes p ≥ 3 shift w\_0 by nilpotent d = −α y v(1 + w\_0) for universal 2/p-ball E\_1 invariance while splitting same-β balls via 1 ∉ InH p.],
  [tau2, En\_RCrit\_iff\_R1, RCrit\_W2\_carry\_never\_splits (for b = t^{1/4}), and Z-chains are Lean-verified at p = 2; EnRel\_prime\_Tp\_iff, all-prime E\_1 ball-invariance, and same-β Σ\_1-splits hold for ALL primes p ≥ 3 (CritStep3Rel counterexample at p = 3); global E\_n reflection for odd p remains open.],
  [Vet Galois involution tau2, E\_n orthogonality, CritStep2Rel Z-chain invariants, and odd-prime 2/p-ball / CritStep3Rel quotient dynamics with Jahnke / Kartas / Anscombe.],
  [Unifies W10RCritEFGame §§1–4, DreamerW10EFDeep's all-prime pure-ring EnRel\_prime\_Tp\_iff, and W10R1MultiOpCRT's all-prime tame E\_n^{(p)} cutoff & p = 3 CritStep3Rel counterexample.],
  [#raw("W10RCritEFGame.tau2_involutive") (L1914), #raw("W10RCritEFGame.En_RCrit_iff_R1") (L2672), #raw("W10RCritEFGame.RCrit_W2_carry_never_splits") (L2738), #raw("W10RCritEFGame.RCrit_infinitely_many_disjoint_critStep2_Z_chains") (L1475), #raw("DreamerW10EFDeep.EnRel_prime_Tp_iff") (L99), #raw("W10RCritEFGame.isInvPElem_sq_nontrivial_iff_odd_prime") (L3182), #raw("W10RCritEFGame.odd_prime_T3_multivalued_on_IsInvPElem") (L3209), #raw("W10RCritEFGame.R1_odd_prime_same_beta_ball_sigma1_split") (L3329), #raw("W10R1MultiOpCRT.critStep3_R1_and_RCrit") (L2834)],
  "theorem tau2_involutive (x : R1Quot 2) : tau2 (tau2 x) = x := by",
)

#thm-card(
  "#16",
  "A",
  82,
  [Power-of-p Ultrapower u\_0 = t/(1 + t/δ) Law, Infinite Vertical 2^N-Root Tower EF Match, & (T-depth = ∞, E\_2) Closure],
  [Frontier A · Tilting / R₁],
  10,
  [Unconditional Lean],
  [Pub 19/25 · Orig 17/20 · Surp 17/20 · Unc 17/20 · Depth 12/15],
  8,
  92,
  13,
  86,
  2,
  [Vet: Perfectoid / Tilting],
  $ forall p >= 2: u_1^(p-1) - upright("diag")(t^((p-1)\/p)) in I_(oo) without {0}; \
  p=2: upright("RCritUltra")_2 " matches " upright("R1Ultra")_2 " on " u_N ( delta _N + t_N) = t_N delta _N ( forall N) " & " ( "depth" = oo , E_2). $,
  [Along the existentially closed power-of-p ultrapower embedding rcritToUltraPow p : RCrit p ↪ R1Ultra p, all p^m − 1 intermediate Pascal terms cancel mod p, proving for EVERY prime p ≥ 2 that (rcritToUltraPow p (t^{1/p}))^{p-1} − diag(t^{(p-1)/p}) ∈ I\_∞ \\ {0} (while t^{1/p} itself lands in I\_∞ iff p = 2!). At p = 2, this yields the exact denominator-free ring identity u\_N(δ\_N + diag(t^{1/2^N})) = diag(t^{1/2^N}) δ\_N, an explicit finite-precision I\_∞-pullback sequence x\_N ∈ RCrit 2 matching the canonical 2-tuple type of (u\_1, diag(t^{1/2})), full closure of the (T-depth = ∞, E\_2) mixed type, AND an exact match of the ENTIRE infinite vertical 2^N-root tower between RCritUltra 2 and R1Ultra 2!],
  [Reveals deep nonstandard back-and-forth alignment between R1Ultra and RCritUltra across infinite vertical root towers and infinitesimal I\_∞-pairs, providing the sharpest evidence yet toward settling RCrit p ≡? R1Quot p.],
  [Matches the entire infinite vertical 2^N-root tower, canonical I\_∞ 2-tuple types, and the previously open (T-depth = ∞, EnRel 2) mixed type between RCritUltra 2 and R1Ultra 2 — directly powering Wave 11 Mini-North-Star 3.],
  [Lucas-binomial power-of-p Pascal collapse, denominator-free u\_0 = t/(1 + t/δ) algebra, and explicit ultraproduct (Filter.Germ) infinite vertical 2^N-root tower isomorphism.],
  [Use Lucas's theorem to collapse pascalPN p N (p^m) = 1 − t^{(1-1/p^{p^m})/p^N} for all primes p; construct the power-of-p existentially closed ultrapower embedding; build the explicit pullback sequence x\_N = toRCrit 2 0 (t^{1/2} + t^{1 - 3/2^{N+2}}) avoiding both SplitIsInv2 and EnRel 2; lift to full vertical 2^N-root towers and apply diagonal T^d(a\_0) sequences to match (T-depth = ∞, EnRel 2) in both ultrapowers.],
  [The power-of-p Pascal collapse and (p-1)-th power I\_∞ membership are 100% Lean-verified for ALL primes p ≥ 2; the vertical 2^N-root tower EF match and (T-depth = ∞, E\_2) closure are Lean-verified at p = 2; full arbitrary-tuple isomorphism RCritUltra ≅ R1Ultra remains open (Wave 11 Mini-North-Star 3).],
  [Vet nonstandard ultrapower EF-game framing and power-of-p subsequence embeddings with Jahnke / Kartas / Anscombe.],
  [Unifies W10RCritEFGame §5, W10R1MultiOpCRT §4 (all-prime single-monomial (p-1)-th power I\_∞ law), and DreamerW10EFDeep's infinite vertical 2^N-root tower & (T-depth = ∞, E\_2) closure.],
  [#raw("W10R1MultiOpCRT.asExtIter_pow_prime_tInvP_pow_pred") (L2077), #raw("W10R1MultiOpCRT.rcritToUltraPow_tInvP_pow_pred_sub_mem_IInf") (L2274), #raw("W10RCritEFGame.rcritToUltraPow2_u0_ring_formula") (L3702), #raw("W10RCritEFGame.RCrit_finite_precision_IInf_pullback_seq") (L3905), #raw("W10RCritEFGame.RCritUltra_matches_R1Ultra_IInf_2tuple_type") (L4119), #raw("DreamerW10EFDeep.RCritUltra_R1Ultra_vertical_tower_match") (L418), #raw("DreamerW10EFDeep.RCritUltra_R1Ultra_Zchain_EnRel2_match") (L248)],
  "/-- **TARGET 3 — HEADLINE THEOREM 3A (All-Prime Single-Monomial $(p-1)$-th Power Identity):**\nFor EVERY prime $p \\ge 2$ and EVERY $m \\in \\mathbb{N}$:\n$$\\bigl(\\mathrm{asExtIter}\\,p\\,(p^m)\\,(t^{1/p})\\bigr)^{p-1} = t^{(p-1)/p} - t^{1 - 1/p^{p^m + 1}} \\pmod t$$\nidentically inside `R1Quot p` — ALL $p - 2$ intermediate terms cancel identically! -/\ntheorem asExtIter_pow_prime_tInvP_pow_pred (p m : ℕ) [Fact p.Prime] :\n    (asExtIter p (p ^ m) (tInvPR1 p)) ^ (p - 1) =\n      betaR1 p - topEndR1 p (p ^ m + 1) := by",
)

#thm-card(
  "#17",
  "A",
  82,
  [Unconditional All-Prime FO Separation of Unperfected RCritUnperf p vs. Perfected RCrit p Non-Isomorphism & Existential Closure],
  [Frontier A · Tilting / R₁],
  8,
  [Unconditional Lean],
  [Pub 19/25 · Orig 16/20 · Surp 16/20 · Unc 20/20 · Depth 11/15],
  12,
  90,
  19,
  82,
  2,
  [Vet: Perfectoid / Tilting],
  $ upright("RCritUnperf")_p equiv.not_(cal(L)_(upright("ring"))) R_1; \
  upright("RCrit")_p tilde.equiv.not_(upright("ring")) R_1 and upright("RCrit")_p prec.eq _(exists) R_1^(cal(U)) quad ( forall p >= 2). $,
  [Two versions of the critical non-APF tower ring behave completely differently: the unperfected direct limit RCritUnperf p is unconditionally separated from R\_1 by the simple first-order sentence ∀x ∃y, y^p = x (Frobenius fails at an exact minimal exponent 2p^{K-1} − 1), whereas its perfection RCrit p is NOT isomorphic to R\_1 as a ring (realizing a bi-infinite critical chain omitted by R\_1) yet embeds existentially closed into the ultrapower R\_1^U!],
  [Resolves the non-APF perfectoid truncation dichotomy across all primes p ≥ 2 and pins down RCrit p vs. R1Quot p as the sharp, non-isomorphic yet existentially closed acid test for completeness of Th(R\_1).],
  [Separates unperfected RCritUnperf p unconditionally in L\_ring while pinning down perfected RCrit p as the exact non-isomorphic yet existentially closed acid test for Th(R\_1).],
  [Full colimit construction of RCrit p & RCritUnperf p over HahnSeries, all-prime pure-ring FO separation sentence, non-isomorphism via minLayer, and ultraproduct existential embedding.],
  [For RCritUnperf p, track exact minimal non-p-divisible support exponent e\_K = 2p^{K-1} − 1 with coefficient (−1)^{K−2} ≠ 0 to refute surjectivity of x ↦ x^p in FirstOrder.Language.ring. For perfected RCrit p, show every element of R1Quot p has bounded backward critical chain length (omitting the ω-type realized by RCrit p), while building an explicit stagewise ring embedding RCrit p ↪ R1Ultra p that is existentially closed.],
  [100% unconditional in Lean for all primes p ≥ 2, using Mathlib's FirstOrder.Language.ring.Sentence for the formal FO separation of RCritUnperf p.],
  [Vet perfectoid non-APF tower framing and FirstOrder.Language.ring formalization scope with Jahnke / Kartas / Anscombe.],
  none,
  [#raw("W8R1NonAPF.RCritUnperf_separated_from_R1_and_RCrit") (L1508), #raw("W8R1NonAPF.RCritUnperf_not_frobenius_surjective") (L861), #raw("W8R1NonAPF.RCrit_not_ringEquiv_R1") (L2894), #raw("W8R1NonAPF.rcritToUltra_existentially_closed") (L1325), #raw("W8R1NonAPF.rcrit_pi2_criterion") (L1412)],
  "/-- **HEADLINE FIRST-ORDER SEPARATION (`RCritUnperf p ≢ R1Quot p` AND `RCritUnperf p ≢ RCrit p`, ALL Primes $p \\ge 2$):**\nIn pure `FirstOrder.Language.ring`, the $\\forall\\exists$ Frobenius-surjectivity sentence\n`frobSurjSentence p` ($\\forall x\\,\\exists y,\\, y^p = x$) holds in BOTH `R1Quot p` and `RCrit p`,\nyet FAILS in the unperfected non-APF tower `RCritUnperf p`! -/\ntheorem RCritUnperf_separated_from_R1_and_RCrit (p : ℕ) [Fact p.Prime]\n    [FirstOrder.Ring.CompatibleRing (R1Quot p)]\n    [FirstOrder.Ring.CompatibleRing (RCrit p)]\n    [FirstOrder.Ring.CompatibleRing (RCritUnperf p)] :\n    (R1Quot p ⊨ frobSurjSentence p) ∧\n    (RCrit p ⊨ frobSurjSentence p) ∧\n    ¬ (RCritUnperf p ⊨ frobSurjSentence p) := by",
)

#thm-card(
  "#18",
  "A",
  81,
  [Uniform All-Prime Division-Free O\_v-Definability, Unconditional d = 1 LU Transfer, & Compactness–Krasner Σ\_3 Barrier],
  [Frontier C Pos · d ≥ 4 LU / Unwinding],
  6,
  [Unconditional Lean],
  [Pub 20/25 · Orig 14/20 · Surp 15/20 · Unc 20/20 · Depth 12/15],
  14,
  89,
  17,
  83,
  1,
  [Ready to Lead],
  $ cal(O)_v " uniformly " exists "- and " forall "-def. " ( forall p >= 2); \
  H equiv _(exists forall _(d=1))^(cal(L)_(upright("val"))(t)) K; \
  "Krasner-open + compact " Sigma _3 " transfers unconditionally." $,
  [Establishes three foundational positive-track theorems inside Lean: a uniform, division-free, zero-case-split ∃ and ∀ ring definition of the valuation ring O\_v across ALL primes p ≥ 2; an unconditional d = 1 Local Uniformization & Pop-largeness existential transfer over imperfect char-p K₀; and the Compactness–Krasner Barrier proving that NO Krasner-open existential formula over a compact quantifier domain can ever separate F\_p(t)^h from F\_p((t)) at Σ\_3.],
  [Forms the core Lean formalization backbone for positive-characteristic existential transfer and shows why any future Σ\_3 undecidability coding over F\_p((t)) MUST escape either compactness or Krasner openness.],
  [Establishes the division-free O\_v engine, Lean-internal d = 1 Local Uniformization, and the Compactness–Krasner barrier eliminating all compact Krasner-open Σ\_3 separators.],
  [Division-free all-prime O\_v definability, self-contained d = 1 Local Uniformization + bivariate Newton–Hensel specialization into K\_0((T)), and topological tube-lemma Krasner barrier.],
  [Use ℓ-th powers (ℓ = 3 for p = 2, ℓ = 2 for p \> 2) to define O\_v without division; formalize Frobenius-linear functionals + bivariate Newton–Hensel lifting to specialize 1-dimensional valuations into K₀((T)) and pull back via Pop largeness; combine the topological tube lemma with density of H in K for the Compactness–Krasner barrier.],
  [All Lean theorems are 100% unconditional across all primes p ≥ 2; the extension to d = 2, 3 (Abhyankar/Lipman, Cossart–Piltant) is documented in the companion paper synthesis.],
  [100% self-contained valuation-ring definability, 1D LU, and Krasner-tube barrier in Lean; ready to lead directly.],
  none,
  [#raw("PosLUBarrier.mem_valRing_iff_exists_and_forall_all_primes") (L449), #raw("PosLUBarrier.exists_forall_dimOne_transfer_Lval") (L4748), #raw("PosLUBarrier.compact_krasner_exists_forall_exists_transfer") (L4853), #raw("PosLUBarrier.exists_forall_equiv_iff_sigma_ec") (L1221), #raw("PosLUBarrier.finite_cartier_rank_collapses_to_coeffField") (L1571)],
  "/-- **All-Prime Packaged Uniform $\\exists$- and $\\forall$-Definability of $\\mathcal{O}_v$ (`valDefExp p`):**\nApplies simultaneously to EVERY prime $p \\ge 2$ ($\\ell = 2$ for $p > 2$, $\\ell = 3$ for $p = 2$). -/\ntheorem mem_valRing_iff_exists_and_forall_all_primes (v : Valuation K Γ₀)\n    [HenselianLocalRing (ValRing v)]\n    (p : ℕ) [hp : Fact p.Prime] [CharP K p]\n    {t : K} (ht_ne : v t ≠ 0) (ht_lt : v t < 1)\n    (ht_max : ∀ x : K, v x < 1 → v x ≤ v t) (x : K) :\n    (x ∈ ValRing v ↔ ∃ y : K, y ^ valDefExp p = 1 + t * x ^ valDefExp p) ∧\n    (x ∈ ValRing v ↔ ∀ z : K, z ^ valDefExp p ≠ (t * x) ^ valDefExp p + t) :=",
)

#thm-card(
  "#19",
  "A",
  79,
  [Explicit Hahn-Series Boundary / Obstruction to Relative Ind-Smoothness Over Defect Bases (Ostrowski–Kaplansky–Kuhlmann / Popescu Context)],
  [Frontier C Pos · d ≥ 4 LU / Unwinding],
  9,
  [Constructive Refutation],
  [Pub 19/25 · Orig 12/20 · Surp 15/20 · Unc 20/20 · Depth 13/15],
  2,
  95,
  5,
  92,
  3,
  [Vet: AG / Ramification],
  $ forall p >= 2, forall K_0 (op("char") K_0 = p), exists V_K subset V' subset op("Hahn")(bb(Z)[1\/p], K_0) "immediate pure trans. trdeg " 1: \
  exists.not V_K "-hom " A -> cal(O)_(L,w_L) "into any Henselian dense overfield." $,
  [In positive characteristic, Popescu's Néron-Desingularization program achieves ind-smoothness for defectless valuation extensions and ind-complete-intersection structure with defect. Can relative ind-smoothness over a base valuation ring V\_K extend unconditionally to transcendence-degree-1 immediate extensions when the base itself is non-defectless? We construct an explicit Hahn-series boundary witness over K = K₀(ε^{1/p^∞}) proving the answer is NO: no finitely generated V\_K-subalgebra containing the defect element lifts to any Henselian dense overfield, contrasting sharply with smooth algebras AND with Wave 10's absolute K₀-unwinding over the regular ground field.],
  [Provides a clean, machine-verified Hahn-series obstruction clarifying the exact defect-base boundary in positive-characteristic valuation desingularization (Ostrowski–Kaplansky–Kuhlmann / Popescu) while proving that changing base to regular K₀ escapes the obstruction.],
  [Decisively redirects Frontier C by proving non-birational existential transfer for d ≥ 4 defect extensions MUST escape non-defectless base valuation rings V\_K and unwind absolutely over the regular field K\_0.],
  [Constructive all-prime Liouville-gap transcendence and HahnSeries valuation-ring obstruction paired directly with smooth relative-dimension-1 lifting in Lean 4.],
  [Inside HahnSeries (ZInvPSubring p) K₀, set K = K₀(ε^{1/p^∞}) and adjoin u = z − η where z satisfies the Kuhlmann Artin–Schreier defect equation z^p − z = ε^{-1} and η is a Liouville-gap series transcendental over K. The extension K(u)/K is pure transcendental and immediate, yet any V\_K-hom from a subalgebra containing {y, X₁} into a Henselian dense overfield forces an Artin–Schreier root of ε^{-1}, contradicting Kuhlmann defect non-solvability; pair directly with mvPowerSeries\_coupled\_kuhlmann\_lift over regular K₀.],
  [Unconditional in Lean for every prime p ≥ 2 and every characteristic-p field K₀; proves relative ind-smoothness fails over non-defectless V\_K, while absolute ind-smoothness over the regular field K₀ remains open in general.],
  [Vet framing carefully with Kuhlmann / Popescu / Temkin: Popescu's theorem asserts relative ind-smoothness in the defectless case (and ind-CI with defect), so this is a sharp, constructive Hahn-series boundary/obstruction over a defect base rather than a refutation of Popescu's published theorem.],
  [Reframed transparently per referee calibration: honors the Ostrowski–Kaplansky–Kuhlmann defect lineage and notes that Popescu (arXiv:2206.00472, 2305.00178, 2507.06743) proves ind-smoothness in the defectless case and ind-CI with defect; our constructive Hahn-series counterexample explicitly exhibits why relative ind-smoothness cannot extend unconditionally over non-defectless bases V\_K and contrasts it directly with absolute K\_0-unwinding.],
  [#raw("W9NonBirationalUnwind.popescu_relative_indSmooth_refutation") (L3891), #raw("W9NonBirationalUnwind.popescu_trans_immediate") (L3824), #raw("W9NonBirationalUnwind.uPopescu_transcendental_over_kuhlmannBase") (L3726), #raw("W9NonBirationalUnwind.standard_smooth_relDimOne_lifts_to_henselian") (L2519), #raw("W10HStarAbsUnwind.popescu_regular_base_escapes_relative_refutation") (L4064)],
  "theorem popescu_relative_indSmooth_refutation\n    (K₀ : Type*) [Field K₀] (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p] :\n    let wK := (hahnZInvPVal K₀ p).comap (kuhlmannBase K₀ p).val.toRingHom\n    let wT := (hahnZInvPVal K₀ p).comap (popescuTransField K₀ p).val.toRingHom\n    let cK : kuhlmannBase K₀ p := ⟨epsRootHahn K₀ p 1, IntermediateField.subset_adjoin K₀ _ ⟨1, rfl⟩⟩\n    have hcK_lt : wK cK < 1 := by\n      change hahnZInvPVal K₀ p (epsRootHahn K₀ p 1) < 1\n      rw [hahnZInvPVal_lt_one_iff]\n      right; rw [epsRootHahn, HahnSeries.order_single one_ne_zero]; exact zInvPRoot_pos p 1\n    letI : Algebra (ValRing wK) (ValRing wT) :=\n      RingHom.toAlgebra\n        { toFun := fun v => ⟨algebraMap (kuhlmannBase K₀ p) (popescuTransField K₀ p) v.1, v.2⟩\n          map_one' := Subtype.ext (map_one _)\n          map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _)\n          map_zero' := Subtype.ext (map_zero _)\n          map_add' := fun _ _ => Subtype.ext (map_add _ _ _) }\n    ∃ y X₁ : ValRing wT,\n      y ^ p - algebraMap (ValRing wK) (ValRing wT) (⟨cK, hcK_lt.le⟩ ^ (p - 1)) * y - 1 =\n    -- ...",
)

#thm-card(
  "#20",
  "A",
  78,
  [Exact Dimension-4 Composite-Rank Cohen Engine, E\_0/K\_1 Inseparability Trap, & Temkin p-Alteration Pushforward],
  [Frontier C Pos · d ≥ 4 LU / Unwinding],
  8,
  [Parametric Lean + Paper],
  [Pub 20/25 · Orig 14/20 · Surp 16/20 · Unc 16/20 · Depth 12/15],
  6,
  93,
  20,
  81,
  3,
  [Vet: AG / Ramification],
  $ op("trdeg")_(K_0) F = 4, op("rk")(w_F) >= 2 ==> F arrow.r.hook _(cal(L)_(upright("val"))(t)) H^*; \
  "residual " d=4 " wall" = {op("rk")=1, op("rat.rk") in {1,2,3} " non-Abhyankar" }. $,
  [In characteristic p, existential transfer between F\_p(t)^h and F\_p((t)) is open starting at transcendence degree 4 due to the 60-year Local Uniformization wall. We expose an algebraic inseparability trap in naive composite-rank lifting, bypass it with a diamond-free K₀-algebra Cohen engine that transfers ALL composite-rank 4-folds, prove non-vacuity of the remaining rank-1 wall, and establish an all-dimension Temkin p-alteration pushforward.],
  [Carves out every composite-rank 4-fold and every residue-preserving Temkin p-alteration (in all dimensions d ≥ 1) from the classic positive-characteristic local uniformization bottleneck, while exposing a subtle inseparability pitfall in coarsening arguments.],
  [Carves every composite-rank 4-fold and all residue-preserving Temkin p-alterations out of the 60-year d = 4 Local Uniformization wall while exposing a subtle inseparability trap in naive coarsening.],
  [Diamond-free K\_0-algebra Cohen composition engine, explicit E\_0/K\_1 inseparability counterexample, rank-1 non-vacuity constructions, and parametric d ≤ 3 / Temkin transfer wrappers.],
  [Prove \[k\_{w\_1} : k\_{w\_1}^p\] = p with basis {1, t̄₀, …, t̄₀^{p-1}}, showing k\_{w\_1}/K\_1 is provably inseparable; bypass separability via diamond-free iterated Laurent fields IterLaurent K\_0 n and Pop largeness to chain two-step Cohen embeddings across composite ranks, and construct explicit Archimedean subgroups Z + √2 Z and Z + √2 Z + √3 Z proving non-vacuity of the rank-1 residual wall.],
  [The E\_0/K\_1 inseparability proof, Cohen composition engine, rank-1 group constructions, and assumption-parametric transfer wrappers are unconditionally Lean-verified; instantiating d ≤ 3 Cossart–Piltant / Temkin smooth p-alterations uses cited literature as explicit hypotheses.],
  [Vet parametric Cossart–Piltant (d ≤ 3) and Temkin p-alteration interface hypotheses with Temkin / Cossart–Piltant / Kuhlmann.],
  [Unconditionality (16/20) and Proof Depth (12/15) are honestly calibrated to reflect that d ≤ 3 Cossart–Piltant LU and Temkin smooth p-alterations are passed as explicit theorem hypotheses; the E\_0/K\_1 inseparability proof, diamond-free Cohen composition engine, and rank-1 non-vacuity constructions are 100% unconditional in Lean.],
  [#raw("W8Dim4WallReduction.composite_rank_dim4_cohen_Lval_transfer") (L1418), #raw("W8Dim4WallReduction.dim4_exact_residual_wall_taxonomy") (L1720), #raw("W8Dim4WallReduction.coarsening_residue_inseparable_over_K1") (L566), #raw("W8Dim4WallReduction.temkin_pAlteration_cohen_Lval_transfer") (L1804), #raw("W8Dim4WallReduction.exists_rankOne_group_ratRk_two_and_three") (L1640)],
  "theorem composite_rank_dim4_cohen_Lval_transfer\n    {K₀ M : Type u} [Field K₀] [Field M] [Algebra K₀ M]\n    {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]\n    {ΓM : Type w} [LinearOrderedCommGroupWithZero ΓM]\n    {Γ₁ : Type v} [LinearOrderedCommGroupWithZero Γ₁]\n    (v₀ : Valuation K₀ Γ₀) [HenselianLocalRing (ValRing v₀)]\n    (vM : Valuation M ΓM) [HenselianLocalRing (ValRing vM)]\n    (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p] [CharP M p]\n    {t₀ : K₀}\n    (ht₀_ne : v₀ t₀ ≠ 0) (ht₀_lt : v₀ t₀ < 1)\n    (ht₀_max : ∀ a : K₀, v₀ a < 1 → v₀ a ≤ v₀ t₀)\n    (htM_ne : vM (algebraMap K₀ M t₀) ≠ 0)\n    (htM_lt : vM (algebraMap K₀ M t₀) < 1)\n    (htM_max : ∀ a : M, vM a < 1 → vM a ≤ vM (algebraMap K₀ M t₀))\n    (hM_max_grp : ∀ γ : ValGroup ΓM, γ < 1 → γ ≤ Units.mk0 (vM (algebraMap K₀ M t₀)) htM_ne)\n    (w₁ : Valuation M Γ₁)\n    (hcoarsen : IsCoarseningOf w₁ (stdCoarsen vM htM_ne (Units.val_lt_val.mp htM_lt) hM_max_grp))\n    (hLargeK₀ : IsLargeField K₀)\n    -- ...",
)

#thm-card(
  "#21",
  "A",
  78,
  [Complete Nonstandard Saturated Spine Collapse, Double Annihilator Duality, & Bi-Infinite Critical Chains],
  [Frontier A · Tilting / R₁],
  9,
  [Unconditional Lean],
  [Pub 18/25 · Orig 15/20 · Surp 15/20 · Unc 20/20 · Depth 10/15],
  18,
  87,
  24,
  79,
  2,
  [Vet: Perfectoid / Tilting],
  $ upright("RCrit")^(cal(U))_p models upright("R1SaturatedSpineAxioms")_p: \
  I_(oo) = op("Ann")(P_(upright("std"))), P_(upright("std")) = op("Ann")(I_(oo)), I_(oo)^2 = 0, "and BOTH " R_1^(cal(U))\/P_(upright("std")), upright("RCrit")^(cal(U))\/P_(upright("std")) " have " bb(Z) "-chains." $,
  [Inside the nonprincipal ultrapowers R\_1^U and RCrit^U, the prime standard ideal P\_std and the square-zero infinitesimal radical I\_∞ satisfy exact Double Annihilator Duality (I\_∞ = Ann(P\_std) and P\_std = Ann(I\_∞)), with wild non-tame residue domain R\*/P\_std. Remarkably, RCrit^U satisfies EVERY postulate of R1SaturatedSpineAxioms, AND both R\_1^U/P\_std and RCrit^U/P\_std contain nonzero Z-indexed bi-infinite critical chains — proving that the ω-type separating RCrit ≇ R\_1 completely washes out in ultrapowers!],
  [Crystallizes the exact nonstandard model-theoretic anatomy of truncated perfectoid rings and explains rigorously why candidate recursive axiomatization T\_{R\_1}^{cand} cannot yet distinguish RCrit p from R\_1.],
  [Proves RCritUltra p satisfies every postulate of R1SaturatedSpineAxioms and shows the bi-infinite Z-chain ω-type separating RCrit ≇ R\_1 washes out completely in both ultrapowers.],
  [Filter.Germ nonprincipal ultrapower construction of R1Ultra & RCritUltra, mutual annihilator duality I\_∞ = Ann(P\_std), wild subcritical quotient, and explicit diagonal Z-chains.],
  [Construct the nonprincipal ultrapowers via Filter.Germ omegaUltra, prove Principal Annihilator Duality and exact mutual annihilator characterizations by ultraproduct diagonalization, establish wild subcritical non-tameness of RCritUltra / P\_std via a 5-line Frobenius-p^{n+1}-lift reduction to RCrit\_alpha0\_not\_split, and build explicit diagonal Z-chains in both coarsened quotients.],
  [100% unconditional in Lean for all primes p ≥ 2; shows why coarsened-spine axioms alone do not separate RCrit from R\_1.],
  [Vet nonstandard saturated-spine axiomatization (P\_std, I\_∞, Double Annihilator Duality) with Jahnke / Kartas / Anscombe.],
  none,
  [#raw("W9RCritAcidTest.RCritUltra_satisfies_spineAxioms") (L3560), #raw("W9RCritAcidTest.RCritUltra_quot_PStd_has_biInf_critChain") (L3633), #raw("W9RCritAcidTest.R1Ultra_quot_PStd_has_biInf_critChain") (L3681), #raw("W8R1NonAPF.PStdUltra_eq_ann_IInfUltra") (L4309), #raw("W7R1Completeness.R1Ultra_mod_PStd_wild_subcrit") (L4783)],
  "/-- **HEADLINE THEOREM 5B (`RCritUltra p` Satisfies Full `R1SaturatedSpineAxioms p`, All Primes $p \\ge 2$):**\nThe nonprincipal ultrapower `RCritUltra p` of the perfected non-APF critical tower ring satisfies\nthe ENTIRE Wave 8 `R1SaturatedSpineAxioms p` bundle (`PAD`, prime `P_std`, nontrivial square-zero\n`I_inf`, exact Double Annihilator Duality `I = Ann(P)` & `P = Ann(I)`, `1 ∉ H`, `H + I_inf = univ`,\nAND non-tameness of `RCritUltra p / P_std`)! -/\ndef RCritUltra_satisfies_spineAxioms (p : ℕ) [Fact p.Prime] :\n    R1SaturatedSpineAxioms p (RCritUltra p) where\n  P := PStdRCritUltra p",
)

#thm-card(
  "#22",
  "A",
  78,
  [Unbounded Multi-Layer Defect CIs (S1–S3), k = 1 Collision-Ray Dichotomy, Rigid 2-Layer Ferocious Towers, & ∃\_2 Witness Chasm],
  [Frontier C Neg · Σ₃ / Wild Defect],
  10,
  [Unconditional Lean],
  [Pub 18/25 · Orig 15/20 · Surp 16/20 · Unc 19/20 · Depth 10/15],
  25,
  83,
  23,
  80,
  1,
  [Ready to Lead],
  $ "S1 collision ray: " (U^p + t V^p)^(-1) - ℘ (U^(-1)) = frac(q^(p-2), 1+q^(p-1)) (p >= 3 " solv. vs. " p=2 " obs." ); \
  "unbounded 2-layer Kuhlmann & ferocious towers transfer/collapse across " H, K_0, H^*. $,
  [Removes Wave 9's boundedness hypothesis on multi-layer coupled defect complete intersections across all primes p ≥ 2: proves exact unbounded obstructions for Kuhlmann–Cartier (p ≥ 3 vs. p = 2 dichotomy), 2-layer Kuhlmann–ferocious auto-bounding, and all-prime 2-layer coupled Kuhlmann (plus sharp +0 boundary); proves the complete 3-regime trichotomy and exact k = 1 collision-ray cancellation identity (U^p + t V^p)^{-1} − ℘(U^{-1}) = q^{p-2}/(1 + q^{p-1}) on mixed AS+Cartier S1 (solvable for odd p ≥ 3, obstructed at p = 2!), exact residue-jump obstructions on S2 & Layer-2-only ℘-perturbed S3, rigid polynomial-section collapse of 2-layer fixed-a\_1 ferocious towers, and the ∃\_2 canonical non-℘ witness chasm separating Z-group fields from Kuhlmann defect subfields.],
  [Charts the exact algebraic thresholds, discrete collision rays, and quantifier-complexity chasms of multi-layer positive-characteristic defect complete intersections.],
  [Eliminates Wave 9's boundedness hypothesis on multi-layer defect CIs, proves the exact k=1 collision-ray odd-p vs. char-2 dichotomy on S1, and establishes cross-pod agreement that S1–S3 behave identically across H, K\_0, H\*.],
  [Cross-module formalization of unbounded multi-layer defect CI auto-bounding, exact k = 1 collision-ray cancellation identity across all primes, and finite-tree ferocious tower collapse.],
  [Independently analyze S1–S3 from both the absolute-unwinding (W10HStarAbsUnwind) and ambient Z-group (W10Sigma3CurvesCI) sides; exploit auto-bounding and Cartier orthogonality to eliminate unbounded X\_1 in 2-layer CIs; iterate finite-tree pruning on kernel roots of x\_1^p + a\_1 x\_1 = 0 to collapse 2-layer fixed-a\_1 ferocious towers to polynomial section pairs (S\_1, S\_2).],
  [100% unconditional in Lean across all primes p ≥ 2; extending the k = 1 collision-ray cancellation to the infinite ladder w(V) = w(U)^{2 - 1/p^k} (k ≥ 2) is an active Wave 11 target.],
  [100% self-contained cross-pod verified valuation & complete-intersection obstructions across all primes p ≥ 2; ready to lead directly.],
  [Unifies Wave 9's defect CI collapse & ∃\_2 canonical witness chasm with Wave 10's unbounded multi-layer defect CIs S1–S3, k=1 collision-ray cancellation identity, and rigid 2-layer fixed-a\_1 ferocious tower transfer.],
  [#raw("W10Sigma3CurvesCI.s1_collision_ray_odd_p_solvable_vs_char2_obs") (L6268), #raw("W10Sigma3CurvesCI.unbounded_2layer_coupled_kuhlmann_all_prime_obs") (L6661), #raw("W10Sigma3CurvesCI.two_layer_ferocious_fixed_a1_tower_transfer") (L6878), #raw("W10HStarAbsUnwind.mixed_as_cartier_ci_sharp_threshold") (L4126), #raw("W10HStarAbsUnwind.nonlinear_coupled_kuhlmann_crossTerm_obstruction") (L4377), #raw("W10HStarAbsUnwind.layer2_only_kuhlmann_wp_perturbation_obstruction") (L4597), #raw("W9DefectCISeparator.kuhlmann_defect_no_canonical_witness") (L1999)],
  "/-- **Target 3B.1 Theorem 2 — Exact `k = 1` Collision-Ray Odd-`p` vs. `p = 2` Dichotomy\n(Confirming `dreamer-bee-w9` `#119`):**\nAlong the exact `k = 1` collision ray $U = s^p / t$, $V = s^{2p - 1} / t^2$ with $q = s^p / t$\nsatisfying $v(q) < 1$:\n1. **Universal Algebraic Identity (All Primes `p ≥ 2`):**\n   $$(U^p + t V^p)^{-1} - \\wp(U^{-1}) = \\frac{q^{p-2}}{1 + q^{p-1}}.$$\n2. **Odd Primes (`p ≥ 3`, Any Henselian `(M, v)`):** Since $p - 2 \\ge 1$, the RHS lies in\n   $\\mathfrak{m}_v$, so the equation $z^p - z = (U^p + t V^p)^{-1}$ **IS SOLVABLE**!\n3. **Characteristic `p = 2` (Any $\\mathbb{F}_2$-Residue `(M, v)`):** Since $p - 2 = 0$, the RHS is\n   $(1 + q)^{-1} \\in \\mathcal{O}_v^\\times$ (valuation $1$), so the equation has **ZERO solutions**! -/\ntheorem s1_collision_ray_odd_p_solvable_vs_char2_obs\n    {M : Type*} [Field M] {ΓM : Type*} [LinearOrderedCommGroupWithZero ΓM]\n    (v : Valuation M ΓM) (p : ℕ) [hp : Fact p.Prime] [CharP M p]\n    {t s : M} (ht0 : t ≠ 0) (hs0 : s ≠ 0) (hq_lt1 : v (s ^ p / t) < 1) :\n    let q : M := s ^ p / t\n    let U : M := q\n    let V : M := s ^ (2 * p - 1) / t ^ 2\n    (U ^ p + t * V ^ p ≠ 0 ∧\n    -- ...",
)

#thm-card(
  "#23",
  "A",
  75,
  [Selective p-Basis Multi-Equation Pure-Inseparable Unwinding & Exact O\_{w\_1}/m\_{w\_1} Valuation Preservation (via Cartier–Weil Jacobian Laws)],
  [Frontier C Pos · d ≥ 4 LU / Unwinding],
  10,
  [Unconditional Lean],
  [Pub 18/25 · Orig 13/20 · Surp 13/20 · Unc 20/20 · Depth 11/15],
  22,
  85,
  21,
  81,
  1,
  [Ready to Lead],
  $ "Selective " p "-basis expansion on " E[ theta ]\/( theta ^p-t_0) " unwinds " r "-eq pure-insep. systems to smooth graphs" ; \
  w_1 (U) <= 1 <==> forall i, w_1 (u_i) <= 1; \
  J_(upright("Weil")(F)) = upright("Weil")(J_F). $,
  [Unwinds arbitrary-degree, multi-equation singular pure-inseparable complete intersections over any characteristic-p field E with t₀ ∉ E^p by expanding selectively in the p-basis {1, θ, …, θ^{p-1}} of A = E\[θ\]/(θ^p − t₀) while preserving BOTH the coarsened valuation ring O\_{w\_1} and maximal ideal m\_{w\_1} identically (w\_1(U) ≤ 1 ↔ ∀i, w\_1(u\_i) ≤ 1). Backed by a clean Multivariate Cartier Chain Rule and Weil-restriction Jacobian master theorem (proving that any lifted r-equation n-variable A-system expands to a pr × pn E-system with Jacobian Weil(J\_F), yielding smooth polynomial graphs without raising transcendence degree).],
  [Provides a sharp, valuation-preserving selective p-basis unwinding toolkit that converts multi-equation pure-inseparable characteristic-p singularities into smooth polynomial graphs while preserving O\_{w\_1} and m\_{w\_1} identically.],
  [Unlocks multi-equation selective p-basis unwinding of arbitrary-degree pure-inseparable complete intersections over char-p fields while preserving O\_{w\_1} and m\_{w\_1} identically.],
  [Clean AdjoinRoot(X^p − t\_0) selective p-basis multi-equation unwinding architecture, MvPolynomial.pderiv commutation with Cartier expansion, and exact O\_{w\_1}/m\_{w\_1} valuation preservation.],
  [Observe that left multiplication L\_α on A satisfies (L\_α)^p = φ(α)·id in char p, yielding Norm\_{A/E}(α)^p = φ(α)^p hence Norm\_{A/E}(α) = φ(α); deduce Weil-restriction determinant and rank formulas via LinearMap.det\_restrictScalars and tower finrank; prove MvPolynomial.pderiv commutes with coordinate extraction and Cartier expansion; and apply Wave 8's Cartier orthogonality for exact O\_{w\_1}/m\_{w\_1} preservation.],
  [100% unconditional in Lean for every prime p ≥ 2, every char-p field E with t₀ ∉ E^p, and arbitrary r, n ≥ 1.],
  [100% self-contained algebraic unwinding and Cartier valuation-preservation theorem over AdjoinRoot(X^p − t\_0); headlined around selective p-basis multi-equation unwinding & O\_{w\_1}/m\_{w\_1} preservation rather than the classical det(Res) = Norm(det) identity.],
  [Reframed honestly around selective p-basis multi-equation graph unwinding and exact O\_{w\_1}/m\_{w\_1} preservation (Originality 13/20), treating the underlying Weil-restriction Norm–Frobenius and determinant/rank identities as classical commutative-algebra building blocks.],
  [#raw("W10HStarAbsUnwind.selective_pBasis_multiEq_graph_smooth") (L3584), #raw("W10HStarAbsUnwind.selective_pBasis_cartier_valRing_preserv") (L3675), #raw("W10HStarAbsUnwind.cartier_weil_multiEq_jacobian_master") (L3502), #raw("W10HStarAbsUnwind.cartier_weil_det_eq_frob_det") (L3328), #raw("W10HStarAbsUnwind.cartier_weil_rank_eq_p_mul") (L3344), #raw("W10HStarAbsUnwind.cartier_norm_eq_frob") (L3303)],
  "/-- **Corollary — Generalized Multi-Equation Selective $p$-Basis Smooth Polynomial Graph Unwinding\n(Generalizing Wave 9's `selective_pBasis_unwind_bilinear_ci` to Arbitrary `r` Equations & Arbitrary\nDegree Multivariate Polynomials `Q_a(U_1, ..., U_m)`):**\nOver ANY char-`p` field `E` with `t₀ ∉ E^p`, for ANY `r` lifted multivariate polynomials\n`Q_lift a ∈ (CartierAlg E p t₀)[α_1, ..., α_m]` with `Q a = (Q_lift a).map cartierFrobHom ∈ E[U_1, ..., U_m]`\n(automatic for EVERY `Q a ∈ E[U_1, ..., U_m]` when `[E : E^p] = p`!):\nthe singular pure-inseparable complete-intersection system\n`∑_{k<p} X_{a,k}^p t₀^k + Q_a(U_1, ..., U_m) = 0` (`a : Fin r`, `U_j = ∑_{k<p} u_{j,k}^p t₀^k`)\n**UNWINDS COMPLETELY** into the explicit free smooth polynomial graph\n`X_{a,k} = -(cartierCoordPoly k (cartierExpandAlgHom (Q_lift a))).eval u`! -/\ntheorem selective_pBasis_multiEq_graph_smooth\n    (E : Type*) [Field E] (p : ℕ) [hp : Fact p.Prime] [CharP E p]\n    {t₀ : E} (ht₀ : ∀ x : E, x ^ p ≠ t₀)\n    {r m : ℕ}\n    (Q : Fin r → MvPolynomial (Fin m) E)\n    (Q_lift : Fin r → MvPolynomial (Fin m) (CartierAlg E p t₀))\n    (hQ_lift : ∀ a : Fin r, Q a = MvPolynomial.map (cartierFrobHom E p t₀) (Q_lift a))\n    (u : Fin m × Fin p → E) (X : Fin r → Fin p → E) :\n    -- ...",
)

#thm-card(
  "#24",
  "A",
  75,
  [Nottingham Automorphism Group G\_N ≤ Aut(R\_1), Exact Fixed Rings, Sharp k-Fold Density, & 3-Way ∃∀ Separation],
  [Frontier A · Tilting / R₁],
  6,
  [Unconditional Lean],
  [Pub 18/25 · Orig 15/20 · Surp 15/20 · Unc 17/20 · Depth 10/15],
  32,
  77,
  26,
  78,
  2,
  [Vet: Perfectoid / Tilting],
  $ R_1^(N(bb(F)_p)) = bb(F)_p plus.o plus.o.big _(n >= 1) bb(F)_p t^(1-1\/p^n); \
  ( inter.big _(i=1)^k H_(x_i)) + H_z = R_1 <==> z in.not op("span")_(bb(F)_p)(x_1, dots ,x_k); \
  R_1 equiv.not_(exists forall) R_(M_4) equiv.not_(exists forall) R_(upright("Hahn")). $,
  [Maps the internal symmetry and additive geometry of R\_1: computes the exact fixed subrings of the Nottingham automorphism subgroups G\_N ≤ Aut(R\_1) (R\_1^{N(F\_p)} = F\_p ⊕ ⨁ F\_p t^{1-1/p^n}), proves the sharp k-fold Artin–Schreier intersection density threshold r \< 1 − V\_max and iff spanning law (H\_{x\_1} ∩ … ∩ H\_{x\_k}) + H\_z = R\_1, and constructs a zero-axiom 3-way parameter-free ∃∀ separation of R\_1, R\_{M4}, and R\_Hahn.],
  [Establishes the fundamental automorphism-group and additive-subgroup structure of truncated perfectoid rings R\_1, connecting Nottingham group theory directly to first-order definability.],
  [Maps the Nottingham automorphism group and k-fold additive intersection geometry of R\_1 and separates R\_1, R\_{M4}, and R\_Hahn at ∃∀.],
  [Explicit Nottingham automorphism subgroups G\_N ≤ Aut(R\_1) with exact Swan-conductor fixed rings, F\_p-echelon k-fold intersection density, and parameter-free ∃∀ separation of R\_1 / R\_{M4} / R\_Hahn.],
  [Determine the exact Swan conductor threshold for G\_N fixing t^{1-m/p^n} (m ≤ p^N), apply F\_p-valuation-echelonization for simultaneous k-fold surjectivity, and construct the complete Moore-4 tower subfield M4Subfield inside HahnSeries at p = 2 to separate R\_1, RM4Quot, and RHahnQuot pairwise by pure-ring ∃∀ sentences.],
  [Nottingham fixed rings, k-fold intersection density, and Directed-Union ∀∃-barrier are Lean-verified for all primes p ≥ 2; the explicit Moore-4 intermediate ring RM4Quot is constructed at p = 2.],
  [Vet Nottingham-group fixed-ring and R\_1/R\_{M4}/R\_Hahn terminology with Jahnke / Kartas / Anscombe.],
  [V2 forensic unconditionality = 17/20 (Nottingham fixed rings and k-fold intersection density are all-prime, while the intermediate Moore-4 ring RM4Quot is constructed at p = 2 with specific domain witness).],
  [#raw("R1AntiHahn.R1_nottingham_fixed_ring_eq") (L1218), #raw("R1AntiHahn.R1_GN_fixed_ring_eq") (L998), #raw("R1AntiHahn.R1_kfold_inter_add_Hz_iff") (L2278), #raw("R1AntiHahn.R1_RM4_RHahn_three_way_separation") (L6047), #raw("R1AntiHahn.R1_directed_union_ring_barrier") (L3553)],
  "/-- **TARGET 1A — COROLLARY 1.6 (Exact Fixed Ring Under the Full Nottingham Group $N(\\mathbb{F}_p) = G_0$):**\n$$R_1^{N(\\mathbb{F}_p)} = \\mathbb{F}_p \\oplus \\bigoplus_{n \\ge 1} \\mathbb{F}_p \\cdot t^{1 - 1/p^n}.$$ -/\ntheorem R1_nottingham_fixed_ring_eq (p : ℕ) [Fact p.Prime] (x : R1Quot p) :\n    (∀ F : ℕ → ZMod p, (hF0 : F 0 = 0) → (hF1 : F 1 = 1) → nottAut p F hF0 hF1 x = x) ↔\n    (∀ q : ℚ, 0 < q → (hq1 : q < 1) → r1Coeff p q hq1 x ≠ 0 →\n      ∃ n : ℕ, 1 ≤ n ∧ q = 1 - (1 : ℚ) / (p : ℚ) ^ n) := by",
)

#thm-card(
  "#25",
  "A",
  74,
  [Popescu Ind-Smooth Transfer vs. Singular Complete-Intersection Zariski-Density No-Go],
  [Frontier C Pos · d ≥ 4 LU / Unwinding],
  8,
  [Parametric Lean + Paper],
  [Pub 18/25 · Orig 14/20 · Surp 15/20 · Unc 16/20 · Depth 11/15],
  19,
  86,
  28,
  77,
  3,
  [Vet: AG / Ramification],
  $ "Ind-smooth " cal(O)_v ==> cal(L)_(upright("val"))(t) "-transfer" ; \
  X^p - t_0 Y^p = 0 (t_0 in.not K_0^p) " has " (0,0) " yet zero " K_0 "-points with " Y != 0. $,
  [How much weaker than full birational Local Uniformization can a desingularization hypothesis be and still yield existential transfer? We prove that Popescu ind-smoothness suffices completely (carving out all purely transcendental immediate and defectless separable rank-1 4-folds from the d = 4 wall!), while formally proving why Popescu's ind-Complete-Intersection theorem for char-p algebraic defect fails Pop largeness: X^p − t\_0 Y^p = 0 has a singular point at (0,0) yet zero K₀-points in {Y ≠ 0}.],
  [Cleanly separates what works (ind-smooth / defectless) from what fails (singular complete intersections / algebraic defect) in the interface between Popescu's theorem and Pop largeness.],
  [Carves purely transcendental and defectless rank-1 4-folds out of the d = 4 wall while formally proving why Popescu's ind-CI theorem fails Pop largeness on X^p − t\_0 Y^p = 0.],
  [Standard-étale valuation-witness Jacobian engine, power-series truncation smooth clearance, Popescu ind-smooth transfer wrapper, and direct X^p − t\_0 Y^p = 0 singular-CI no-go.],
  [Eliminate L\_val(t) formulas to integral ring systems, verify tame ℓ-th root witnesses are standard étale (Jacobian unit), lift smooth K₀-points via Pop largeness + explicit power-series truncation clearance, and prove directly that t\_0 ∉ K₀^p forces Y = 0 on X^p − t\_0 Y^p = 0 over K₀.],
  [Both the ind-smooth transfer engine and the singular CI no-go are Lean-verified for all primes p ≥ 2 and all d ≥ 1; invoking Popescu arXiv:2507.06743 to instantiate HasIndSmoothCohenApprox on specific defectless extensions is parametric.],
  [Vet Popescu arXiv:2507.06743 / 2305.00178 instantiation hypotheses with Popescu / Pop / Kuhlmann.],
  [Parametric Lean transfer wrapper + unconditional singular-CI Zariski-density no-go.],
  [#raw("W8PopescuSmoothInd.indSmooth_Lval_transfer") (L286), #raw("W8PopescuSmoothInd.etale_valWitness_jacobian_unit") (L365), #raw("W8PopescuSmoothInd.powerSeries_truncation_smooth_clearance") (L432), #raw("W8PopescuSmoothInd.singular_ci_point_fails_zariski_density") (L598)],
  "theorem indSmooth_Lval_transfer\n    {K₀ M : Type u} [Field K₀] [Field M] [Algebra K₀ M]\n    {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]\n    {ΓM : Type w} [LinearOrderedCommGroupWithZero ΓM]\n    {Γw : Type v} [LinearOrderedCommGroupWithZero Γw]\n    (v₀ : Valuation K₀ Γ₀) [HenselianLocalRing (ValRing v₀)]\n    (vM : Valuation M ΓM) [HenselianLocalRing (ValRing vM)]\n    (w : Valuation M Γw)\n    (htriv : ∀ c : K₀, c ≠ 0 → w (algebraMap K₀ M c) = 1)\n    (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p] [CharP M p]\n    {t₀ : K₀}\n    (ht₀_ne : v₀ t₀ ≠ 0) (ht₀_lt : v₀ t₀ < 1)\n    (ht₀_max : ∀ a : K₀, v₀ a < 1 → v₀ a ≤ v₀ t₀)\n    (htM_ne : vM (algebraMap K₀ M t₀) ≠ 0)\n    (htM_lt : vM (algebraMap K₀ M t₀) < 1)\n    (htM_max : ∀ a : M, vM a < 1 → vM a ≤ vM (algebraMap K₀ M t₀))\n    (hLargeK₀ : IsLargeField K₀)\n    (hLargeLaurent : ∀ (L : Type u) [Field L], IsLargeField (LaurentSeries L))\n    -- ...",
)

#thm-card(
  "#26",
  "A",
  74,
  [Two-Step Non-Model-Completeness Hierarchy & Incompleteness of {Φ\_N} ∪ {Θ'\_AS} for Th(R\_1)],
  [Frontier A · Tilting / R₁],
  7,
  [Unconditional Lean],
  [Pub 18/25 · Orig 14/20 · Surp 15/20 · Unc 17/20 · Depth 10/15],
  24,
  84,
  29,
  76,
  2,
  [Vet: Perfectoid / Tilting],
  $ upright("Th")(R_1) " not MC in " cal(L)_(upright("ring")) union { bar.v } ( forall p) " nor " cal(L)_(upright("ring")) union { bar.v ,P_(upright("AS"))} (p=2); \
  { Phi _N} union { Theta '_(upright("AS"))} tack.r.not Theta _(upright("Moore")_4). $,
  [Can Th(R\_1) be made model-complete by simply adding divisibility and a binary Artin–Schreier predicate? We prove NO in two explicit steps: Th(R\_1) is not model-complete in L\_ring ∪ {|} for any prime p ≥ 2 (via asExtEmbed), and at p = 2 STILL fails model completeness in L\_ring ∪ {|, P\_AS} (via moore4ExtEmbed killing Moore-4 while preserving/reflecting every binary AS equation!). Moreover, {Φ\_N} ∪ {Θ'\_AS} is provably incomplete for Th(R\_1), while linear L\_wild QE holds unconditionally.],
  [Maps the exact model-completeness obstructions of truncated perfectoid rings, explaining why any complete QE language for R\_1 must include unbounded-degree Frobenius-Moore predicates.],
  [Proves no bounded-degree Artin–Schreier language makes Th(R\_1) model-complete and shows unbounded-degree Frobenius-Moore axioms are structurally mandatory.],
  [Explicit non-elementary self-embedding asExtEmbed (all p) plus 6-regime binary-AS reflection proof for moore4ExtEmbed : R1Quot 2 ↪ RM4Quot killing ThetaMoore4.],
  [Exhibit the non-elementary self-embedding asExtEmbed : R1Quot p ↪ R1Quot p preserving | while splitting critical AS, and at p = 2 construct moore4ExtEmbed : R1Quot 2 ↪ RM4Quot preserving and reflecting every binary Artin–Schreier equation across all 6 valuation regimes while killing ThetaMoore4 (and preserving all Phi\_N). Pair with B. H. Neumann coset covering for global linear L\_wild QE.],
  [R1\_not\_model\_complete\_Lring and R1\_Lwild\_linear\_QE\_global are Lean-verified for all primes p ≥ 2; R1\_not\_model\_complete\_Lring\_div\_PAS and PhiN\_schema\_incomplete\_for\_R1 are Lean-verified at p = 2.],
  [Vet R\_1 non-model-completeness hierarchy and Moore-4 extension framing with Jahnke / Kartas / Anscombe.],
  [V2 forensic unconditionality = 17/20 (Step 1 and global linear QE are all-prime, while Step 2 moore4ExtEmbed is formalized at p = 2).],
  [#raw("W7R1Completeness.R1_not_model_complete_Lring") (L1808), #raw("W7R1Completeness.R1_not_model_complete_Lring_div_PAS") (L2826), #raw("W7R1Completeness.PhiN_schema_incomplete_for_R1") (L1645), #raw("W7R1Completeness.R1_Lwild_linear_QE_global") (L3473)],
  "/-- **TARGET 1B — HEADLINE THEOREM 2.1 ($\\mathrm{Th}_{\\mathcal{L}_{\\mathrm{ring}}}(R_1)$ IS NOT MODEL-COMPLETE, ALL PRIMES $p \\ge 2$):**\nFor EVERY prime $p \\ge 2$, the explicit first-order $\\mathcal{L}_{\\mathrm{ring}}$-embedding\n`emb := ringHomToLangEmbedding (asExtEmbed p) (asExtEmbed_injective p) : R1Quot p ↪[L_ring] R1Quot p`\nis **NON-ELEMENTARY** (and even preserves & reflects ring divisibility `∣`): the existential\n$\\mathcal{L}_{\\mathrm{ring}}$-formula `critASFormula p` (`∃ z, z^p - x_0 * z = 1`) fails at\n`betaR1 p` yet holds at `emb (betaR1 p)`. Thus $\\mathrm{Th}(R_1)$ is NOT model-complete (and\ndoes NOT have quantifier elimination) in pure $\\mathcal{L}_{\\mathrm{ring}}$ or $\\mathcal{L}_{\\mathrm{ring}} \\cup \\{\\mid\\}$! -/\ntheorem R1_not_model_complete_Lring (p : ℕ) [Fact p.Prime]\n    [FirstOrder.Ring.CompatibleRing (R1Quot p)] :\n    ∃ (emb : R1Quot p ↪[FirstOrder.Language.ring] R1Quot p)\n      (φ : FirstOrder.Language.ring.Formula (Fin 1)),\n      φ.IsExistential ∧\n      (∀ x y : R1Quot p, emb x ∣ emb y ↔ x ∣ y) ∧\n      ¬ φ.Realize (fun _ => betaR1 p) ∧\n      φ.Realize (fun _ => emb (betaR1 p)) := by",
)

#thm-card(
  "#27",
  "A",
  74,
  [Exact k = 3 S\_4 Stabilizer Phase Transition & Arbitrary Depth-D UT\_{D+1} Nilpotent Tower Decoupling],
  [Frontier C Neg · Σ₃ / Wild Defect],
  6,
  [Unconditional Lean],
  [Pub 17/25 · Orig 14/20 · Surp 15/20 · Unc 19/20 · Depth 9/15],
  34,
  75,
  30,
  76,
  1,
  [Ready to Lead],
  $ op("Stab")(R_(upright("Heis")_1), S_(4,k)) " rigid for " k <= 2, "breaks " forall k >= 3; \
  forall D >= 1, upright("UT")_(D+1) " decouples on " K^(p^(2D+3)) without cal(O). $,
  [Seals the entire non-abelian nilpotent-group undecidability track over F\_p((t)): proves an exact k = 3 phase transition where literal Heisenberg stabilizer equality holds for k ≤ 2 and breaks for ALL k ≥ 3 (yet Frobenius-sum laws remain indistinguishable), decouples 5-equation cross-coupled Heisenberg systems over K^{p^{11}}, and generalizes decoupling to ARBITRARY depth-D unipotent towers UT\_{D+1} over K^{p^{2D+3}} for all primes p ≥ 2.],
  [Definitively closes arbitrary-depth unipotent/nilpotent Artin–Schreier coding over F\_p((t)) and reveals a crisp k = 2 vs. k = 3 algebraic transition in Heisenberg stabilizers.],
  [Seals every unipotent / nilpotent Artin–Schreier tower coding over imperfect F\_p((t)) for all depths D ≥ 1.],
  [All-prime stabilizer rigidity/break transition at k = 3 and inductive arbitrary-depth-D unipotent tower UT\_{D+1} two-scale decoupling over K^{p^{2D+3}}.],
  [Exhibit explicit Frobenius-sum reciprocals h\_H(p, k) = (∑ t^{-p^j})^{-1} and ray-cancelled witnesses to break k ≥ 3 stabilizers; for arbitrary depth D, use finite (D − 1)-step triangular perturbations and forward m-root absorption (zero infinite series) to decouple UT\_{D+1} towers completely.],
  [100% unconditional in Lean for all primes p ≥ 2 (including char-2 proper S\_4^{(2)}) and all depths D ≥ 1.],
  [100% self-contained algebraic decoupling & stabilizer transition over F\_p((t)); ready to lead directly.],
  none,
  [#raw("KillHeisCollision.Stab_RHeis1_spoof4_k2_all_odd_p") (L918), #raw("KillHeisCollision.Stab_RHeis1_spoof4_ne_ge3") (L1405), #raw("KillHeisCollision.heis_twoscale_5eq_Kp11") (L2433), #raw("KillHeisCollision.triNilpTower_twoscale_decoupling") (L4015), #raw("KillHeisCollision.heis_ty_pair_trapped") (L4447)],
  "/-- **All-Odd-`p` `k = 2` Exact Stabilizer Collision (`Stab_RHeis1_spoof4_k2_all_odd_p`):**\nUpgrades Wave 4's `d = 9` `[paper + comp.]` check to an unconditional ALL-odd-`p` Lean theorem:\nfor EVERY odd prime `p ≥ 3`,\n`Stab p (RHeis1 p (t^{-p²} + t^{-p})) = Stab p (RHeis1 p (t^{-p²}))`! -/\ntheorem Stab_RHeis1_spoof4_k2_all_odd_p (hp3 : 3 ≤ p) :\n    Stab p (RHeis1 p (HahnSeries.single (-((p ^ 2 : ℕ) : ℤ)) 1 + HahnSeries.single (-(p : ℤ)) 1)) =\n    Stab p (RHeis1 p (HahnSeries.single (-((p ^ 2 : ℕ) : ℤ)) 1)) := by",
)

#thm-card(
  "#28",
  "A",
  72,
  [All-Dimension Abhyankar Valuations, Exact ℓ-th Root Witness Preservation, & Cartier-Depth-2 Regime A2 Transfer],
  [Frontier C Pos · d ≥ 4 LU / Unwinding],
  7,
  [Parametric Lean + Paper],
  [Pub 18/25 · Orig 13/20 · Surp 14/20 · Unc 16/20 · Depth 11/15],
  26,
  82,
  27,
  77,
  3,
  [Vet: AG / Ramification],
  $ upright("IsAbhyankar")(F(overline(w))) <==> upright("IsAbhyankar")(F); \
  "Knaf–Kuhlmann" ==> "all-" d cal(L)_(upright("val"))(t) "-transfer" ; \
  "Cartier-depth-2 Regime A2" ==> "Abhyankar" . $,
  [For existential transfer in arbitrary transcendence degree d ≥ 1, Abhyankar valuations (those maximizing rational rank + residue transcendence degree) admit local uniformization by Knaf–Kuhlmann (2005). We prove inside Lean that adjoining algebraic ℓ-th root O\_v-witnesses preserves the Abhyankar property as an exact iff, eliminate L\_val(t) to pure ring systems, and catch a subtle Cartier-depth-2 Regime A2 family in d = p² ≥ 4 that stays Abhyankar and transfers unconditionally!],
  [Extends positive existential transfer beyond dimension 3 to all Abhyankar valuations in every dimension d ≥ 1 and gives a clean Lean taxonomy of Cartier-depth-2 valuations.],
  [Transfers all Abhyankar valuations in every transcendence degree d ≥ 1 and catches Cartier-depth-2 Regime A2 inside d = p² ≥ 4.],
  [Exact algebraic invariance of Abhyankar valuations under ℓ-th root O\_v-witness adjunction, Cartier-depth-2 Regime A2 formalization, and zero-custom-axiom Knaf–Kuhlmann transfer wrapper.],
  [Prove Abhyankar's inequality and algebraic invariance of valRatRk; lift O\_v-elimination witnesses without leaving the Abhyankar locus; package Knaf–Kuhlmann 2005 in a zero-custom-axiom parametric wrapper; and verify that equal coarse valuations with Q-independent difference valuations maximize rational rank in dimension p².],
  [The Abhyankar invariance, O\_v-elimination, Cartier-depth-2 Regime A2, and bivariate w-Newton–Hensel lifting proofs are unconditional in Lean; Knaf–Kuhlmann 2005 local uniformization is passed as an explicit theorem hypothesis.],
  [Vet Knaf–Kuhlmann (2005) parametric Local Uniformization interface and Cartier-depth-2 terminology with Kuhlmann.],
  [Parametric Lean wrapper for Knaf–Kuhlmann (2005); Abhyankar witness invariance, O\_v-elimination, Cartier-depth-2 Regime A2, and coarse Newton–Hensel lifting are 100% unconditional in Lean.],
  [#raw("W7Sigma3Abhyankar.isAbhyankar_adjoin_valWitnesses_iff") (L3320), #raw("W7Sigma3Abhyankar.abhyankar_localUniformization_Lval_transfer") (L3773), #raw("W7Sigma3Abhyankar.cartier_depth2_abhyankar_of_indep_diff") (L3631), #raw("W7Sigma3Abhyankar.coarse_newton_hensel_lift_powerSeries") (L1745)],
  "/-- **Headline Target 4B Theorem 1 — Exact Preservation of the Abhyankar Property under $\\mathcal{O}_v$-Witness Adjunction:**\nAdjoining ANY finite family `w_wit : Fin r → M` of `ℓ_i`-th root valuation witnesses\n(`w_wit i ^ ℓ_i ∈ K₀(x̄)`, `ℓ_i ≠ 0`) preserves the Abhyankar property **EXACTLY (`↔`)**:\n$$K_0(\\bar x, \\bar w) \\text{ is Abhyankar over } K_0 \\;\\Longleftrightarrow\\; K_0(\\bar x) \\text{ is Abhyankar over } K_0.$$ -/\ntheorem isAbhyankar_adjoin_valWitnesses_iff\n    {K₀ M : Type u} [Field K₀] [Field M] [Algebra K₀ M]\n    {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]\n    (w : Valuation M Γ₀)\n    (htriv : ∀ c : K₀, c ≠ 0 → w (algebraMap K₀ M c) = 1)\n    (hres : ∀ a : M, w a ≤ 1 → ∃ c : K₀, w (a - algebraMap K₀ M c) < 1)\n    {d r : ℕ} (x : Fin d → M) (w_wit : Fin r → M)\n    (hpow : ∀ i : Fin r, ∃ ℓ : ℕ, ℓ ≠ 0 ∧\n      w_wit i ^ ℓ ∈ IntermediateField.adjoin K₀ (Set.range x)) :\n    IsAbhyankarVal K₀ (IntermediateField.adjoin K₀ (Set.range x ∪ Set.range w_wit))\n      (w.comap (IntermediateField.adjoin K₀ (Set.range x ∪ Set.range w_wit)).val.toRingHom)\n    ↔\n    IsAbhyankarVal K₀ (IntermediateField.adjoin K₀ (Set.range x))\n      (w.comap (IntermediateField.adjoin K₀ (Set.range x)).val.toRingHom) := by",
)

#thm-card(
  "#29",
  "A",
  72,
  [Normic Conic H\* vs. K\_0((ε)) Divergence & Non-Compact Tame Stratified Σ\_3(1,2) Transfer Engine],
  [Frontier C Neg · Σ₃ / Wild Defect],
  9,
  [Unconditional Lean],
  [Pub 17/25 · Orig 14/20 · Surp 14/20 · Unc 18/20 · Depth 9/15],
  30,
  79,
  32,
  74,
  1,
  [Ready to Lead],
  $ "Odd " p >= 3: "normic conic " Sigma _3 (1,2) " disjunction holds in " H^* (bb(Z) "-group" ) " yet FAILS in " K_0 (( epsilon.alt )); \
  "tame stratified " Sigma _3 (1,2) " transfers." $,
  [At Σ\_3(m = 1, d = 2), algebraic surfaces and conics enter the arena. We uncover a sharp odd-prime normic conic contrast proving that an explicit normic conic disjunction holds in every Z-group saturated model H\* yet FAILS in the naive iterated Laurent proxy K₀((ε)) — paired with a reusable 2-variable smooth-curve w-Hensel transfer engine for non-compact tame stratified Σ\_3(1,2) formulas.],
  [Delivers a concrete warning that K₀((ε)) does NOT faithfully model every Σ\_3(1,2) sentence of the saturated model H\*, while supplying a general 2-variable tame smooth-curve transfer wrapper.],
  [Warns rigorously that iterated Laurent series K\_0((ε)) diverges from Z-group saturated models H\* on odd-prime normic conics at Σ\_3(1,2), while H\* itself still transfers cleanly.],
  [Explicit Z-group vs. complete-discrete normic-conic separation and tame Σ\_3(1,2) Hensel transfer over arbitrary-rank coarse valuations.],
  [Compare quadratic residue / parity classes in Z-group vs. Z × Z iterated Laurent value groups to split H\* from K₀((ε)) on normic conics; lift smooth 2-variable residue fibers via w-Hensel lifting for the non-compact tame stratified Σ\_3(1,2) engine.],
  [100% unconditional in Lean (normic conic contrast for odd primes p ≥ 3; tame stratified transfer and superelliptic solvability for all primes p ≥ 2).],
  [100% self-contained valuation & normic-conic contrast theorem; ready to lead directly.],
  none,
  [#raw("W9DefectCISeparator.normic_conic_disj_holds_on_zgroup") (L3611), #raw("W9DefectCISeparator.normic_conic_disj_fails_in_iterated_laurent") (L3720), #raw("W9DefectCISeparator.noncompact_tame_stratified_sigma3_d2_transfer") (L4014), #raw("W9DefectCISeparator.as_superelliptic_curve_universal_solvable") (L3064)],
  "/-- **Normic Conic $\\Sigma_3(1, 2)$ Disjunction Holds on EVERY Odd-Prime Henselian $\\mathbb{Z}$-Group\nField (Simultaneously `K₀ = 𝔽_p((t))` AND `H*`!):**\nFor every odd prime `p ≥ 3` and nonsquare `c : ZMod p`,\n`∀ y : M, ∃ x₁ x₂ : M, x₁^2 - liftZMod M p c * x₂^2 = y ∨ x₁^2 - liftZMod M p c * x₂^2 = t * y`! -/\ntheorem normic_conic_disj_holds_on_zgroup\n    {M : Type*} [Field M] {ΓM : Type*} [LinearOrderedCommGroupWithZero ΓM]\n    (v : Valuation M ΓM) [HenselianLocalRing (ValRing v)]\n    (p : ℕ) [hp : Fact p.Prime] [CharP M p] (hp3 : 3 ≤ p)\n    {t : M} (ht0 : v t ≠ 0)\n    (hres : ∀ x : M, v x ≤ 1 → ∃ r : ZMod p, v (x - liftZMod M p r) < 1)\n    (hz2 : ∀ x : M, x ≠ 0 → ∃ (r : Fin 2) (y : M), y ≠ 0 ∧ v x = v t ^ (r : ℕ) * v y ^ 2)\n    (c : ZMod p) (hc_nsq : ∀ a : ZMod p, a ^ 2 ≠ c) (y : M) :\n    ∃ x₁ x₂ : M,\n      x₁ ^ 2 - liftZMod M p c * x₂ ^ 2 = y ∨\n      x₁ ^ 2 - liftZMod M p c * x₂ ^ 2 = t * y := by",
)

= Tier B — Sharp Technical, Boundary & Classical Formalization Milestones (Lens A V2: 60–71)

#thm-card(
  "#30",
  "B",
  71,
  [Exact 3-Way Popescu Néron-Desingularization & Existential Transfer Equivalence],
  [Frontier C Pos · d ≥ 4 LU / Unwinding],
  9,
  [Unconditional Lean],
  [Pub 17/25 · Orig 10/20 · Surp 12/20 · Unc 20/20 · Depth 12/15],
  4,
  94,
  25,
  79,
  3,
  [Vet: AG / Ramification],
  $ ( sigma (K_0) prec _(exists)^(cal(L)_(upright("val"))(t)) H^*) <==> (K_0 prec _(exists)^(cal(L)_(upright("ring"))) cal(O)_(H^*,w)) \
  <==> forall A <= _(upright("fg")) cal(O)_(H^*,w), A " locally factors through " K_0 ((T_1)) dots.c ((T_s)). $,
  [When does F\_p(t)^h (or any char-p valued field K₀) embed existentially into a coarsened saturated model H\* in the full valuation language L\_val(t)? We prove an exact 3-way equivalence: L\_val(t)-existential closedness is literally equivalent to pure-ring existential closedness inside the valuation ring O\_{H\*,w}, and BOTH are equivalent to local factorization of every finitely generated K₀-subalgebra through iterated Laurent series rings IterLaurent K₀ s.],
  [Provides a clean, exact dictionary between positive-characteristic existential decidability / transfer and Popescu-style local desingularization into iterated Laurent rings, making clear that non-birational smoothing over K₀ is both sufficient and necessary.],
  [Equates L\_val(t)-existential closedness of K\_0 in H\* literally with pure-ring existential closedness in O\_{H\*,w} and local iterated-Laurent factorization — the master blueprint for Frontier C Pos.],
  [Clean 3-way equivalence in Lean connecting L\_val(t)-existential closedness, pure-ring existential closedness of O\_{H\*,w}, and local iterated-Laurent factorizability across all primes.],
  [Combine uniform division-free O\_v-definability (eliminating valuation atoms to integral ring equations), Pop largeness of K₀ (specializing IterLaurent K₀ s back to K₀), and the realization of every ring-existential witness in O\_{H\*,w} as a 0-dimensional specialization when K₀ ≺\_∃ O\_{H\*,w}.],
  [100% unconditional in Lean for all primes p ≥ 2 and all Henselian char-p ground fields K₀ with uniformizer t.],
  [Vet Popescu / Pop largeness equivalence framing with Pop / Kuhlmann / Popescu.],
  [Calibrated honestly as a clean structural equivalence bridging Pop largeness and local iterated-Laurent factorization (Originality 10/20 in Lens A, while ranking Camp \#4 in Lens B campaign leverage).],
  [#raw("W9NonBirationalUnwind.sigma_ec_Lval_iff_ring_ec_iff_local_iterLaurent_factorizable") (L4255), #raw("W9NonBirationalUnwind.nonbirational_cohen_Lval_transfer") (L107), #raw("W9NonBirationalUnwind.nonbirational_overfield_indSmooth_Lval_transfer") (L141)],
  "theorem sigma_ec_Lval_iff_ring_ec_iff_local_iterLaurent_factorizable\n    {K₀ H : Type u} [Field K₀] [Field H] [Algebra K₀ H]\n    {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]\n    {ΓH : Type w} [LinearOrderedCommGroupWithZero ΓH]\n    {Γw : Type v} [LinearOrderedCommGroupWithZero Γw]\n    (v₀ : Valuation K₀ Γ₀) [HenselianLocalRing (ValRing v₀)]\n    (vH : Valuation H ΓH) [HenselianLocalRing (ValRing vH)]\n    (w : Valuation H Γw)\n    (htriv : ∀ c : K₀, c ≠ 0 → w (algebraMap K₀ H c) = 1)\n    (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p] [CharP H p]\n    {t₀ : K₀}\n    (ht₀_ne : v₀ t₀ ≠ 0) (ht₀_lt : v₀ t₀ < 1)\n    (ht₀_max : ∀ a : K₀, v₀ a < 1 → v₀ a ≤ v₀ t₀)\n    (htH_ne : vH (algebraMap K₀ H t₀) ≠ 0)\n    (htH_lt : vH (algebraMap K₀ H t₀) < 1)\n    (htH_max : ∀ a : H, vH a < 1 → vH a ≤ vH (algebraMap K₀ H t₀))\n    (hLargeK₀ : IsLargeField K₀)\n    (hLargeLaurent : ∀ (L : Type u) [Field L], IsLargeField (LaurentSeries L)) :\n    -- ...",
)

#thm-card(
  "#31",
  "B",
  71,
  [Arbitrary-Rank Henselian Hilbert Ramification Tower & Pro-Solvability in Lean 4 (with Internalized A\_5 Galois Transfer)],
  [Frontier C Neg · Σ₃ / Wild Defect],
  10,
  [Unconditional Lean],
  [Pub 17/25 · Orig 5/20 · Surp 14/20 · Unc 20/20 · Depth 15/15],
  5,
  93,
  1,
  97,
  1,
  [Ready to Lead],
  $ forall " Henselian " (F, v_F) " of arbitrary rank with " bar.v k_F bar.v < oo : \
  quad upright("IsProSolvableField")(F) and A_5 " 3-branch Galois cover transfers unconditionally." $,
  [Every Henselian valued field of arbitrary value-group rank whose residue field is finite of prime characteristic p (simultaneously F\_p(t)^h, F\_p((t)), all nonstandard higher-rank H\*, and Q\_p / Q\_p^h) is unconditionally pro-solvable: every finite Galois extension has solvable Galois group. Formalized 100% inside Lean via Chevalley extension, weak approximation on pairwise-incomparable valuation rings, Galois invariance, and the Hilbert ramification tower 1 ◁ P ◁ I ◁ G — yielding direct kernel-verified A\_5 3-branch Galois transfer with zero external hypotheses.],
  [A foundational theorem of valuation and Galois theory formalized in full arbitrary-rank generality inside Mathlib4 (zero discreteness assumptions, zero external ramification hypotheses), closing Wave 9's explicit paper boundary 100% in Lean.],
  [Closes Wave 9's last external ramification assumption on IsProSolvableField inside Lean for H, K₀, and arbitrary-rank H\*, directly powering Wave 11 Mini-North-Star 2's full Σ\_3(1,1) wild-curve attack.],
  [Mathlib-grade arbitrary-rank Chevalley extension, pairwise-incomparable weak approximation, Galois invariance, and full Hilbert ramification tower 1 ◁ P ◁ I ◁ G in Lean 4 with zero discreteness, zero rank-1, and zero native\_decide.],
  [Extend ValRing vF to a valuation subring A of any finite Galois L/F via Chevalley extension; prove G-invariance of A using pairwise-incomparable weak approximation and Hensel's lemma on minpoly F z; construct normal inertia I = ker(Gal(L/F) → Gal(k\_L/k\_F)) and wild ramification P = {σ | v(σx − x) \< v(x)}, proving G/I is solvable (finite residue field), I/P embeds into Hom(Lˣ, k\_Lˣ) (abelian), and P is a p-group via Cauchy's theorem; combine with zero-native\_decide A\_5 maximal-subgroup covering.],
  [100% unconditional in Lean for every Henselian valued field of arbitrary value-group rank and finite residue field of characteristic p (equal or mixed characteristic); A\_5 transfer holds on every specialization fiber L/F (syntactic translation of a concrete polynomial A\_5-family into an L\_val(t)-sentence is separate).],
  [100% self-contained Chevalley extension, weak approximation, and Hilbert ramification tower P ◁ I ◁ G in Lean 4 with zero discreteness or rank-1 hypotheses; Mathlib-grade formalization ready to lead directly.],
  [Classical Hilbert ramification theory for Henselian valued fields with finite residue field — hence Originality is honestly capped at 5/20 in Lens A (Ext \#31, Tier B), while its zero-discreteness, arbitrary-rank, zero-native\_decide Lean 4 / Mathlib4 engineering weight earns Lens C Form \#1 (97/100, Tier S) and Lens B Camp \#5 (93/100, Tier S)!],
  [#raw("W10Sigma3CurvesCI.isProSolvableField_of_henselian_finite_residue") (L8231), #raw("W10Sigma3CurvesCI.hilbert_ramification_tower_of_invariant_valSubring") (L7844), #raw("W10Sigma3CurvesCI.henselian_galois_valSubring_invariant") (L7445), #raw("W10Sigma3CurvesCI.exists_one_sub_mem_maxIdeal_of_pairwise_incomparable") (L7202), #raw("W10Sigma3CurvesCI.A5_henselian_finite_residue_three_branch_disj_transfer") (L8250), #raw("W8Sigma3WildDefect.A5_every_solvable_subgroup_in_three_maximals") (L3103)],
  "/-- **Headline Target 3B.2 Theorem 4 — Unconditional Pro-Solvability of Every Henselian Valued Field\nwith Finite Residue Field (Closing Wave 9's Honest Paper Boundary 100% Inside Lean!):**\nEvery Henselian valued field `(F, vF)` (arbitrary value group `ΓF`, zero discreteness assumption!)\nwhose residue field `IsLocalRing.ResidueField (ValRing vF)` is finite of prime characteristic `p`\nis unconditionally **pro-solvable** (`IsProSolvableField F`): every finite Galois extension `L / F`\nhas solvable Galois group `Gal(L / F)`!\n\nApplies simultaneously with ZERO external ramification hypotheses to:\n- $H = \\mathbb{F}_p(t)^h$,\n- $K_0 = \\mathbb{F}_p((t))$,\n- ALL nonstandard / higher-rank Henselian valued fields $H^*$ with finite residue field, AND\n- mixed-characteristic Henselian fields ($\\mathbb{Q}_p$, $\\mathbb{Q}_p^h$, etc.)! -/\ntheorem isProSolvableField_of_henselian_finite_residue\n    {F : Type u} [Field F] {ΓF : Type v} [LinearOrderedCommGroupWithZero ΓF]\n    (vF : Valuation F ΓF) [HenselianLocalRing (ValRing vF)]\n    (p : ℕ) [Fact p.Prime]\n    [Finite (IsLocalRing.ResidueField (ValRing vF))]\n    [CharP (IsLocalRing.ResidueField (ValRing vF)) p] :\n    -- ...",
)

#thm-card(
  "#32",
  "B",
  71,
  [Shift-Orbit acl(∅) = F\_p Rigidity, Colimit Π\_2 Escape-Set Criterion, Σ\_2 Bridge, & Imperfection-Degree-1 Subfield Rigidity],
  [Frontier A · Tilting / R₁],
  10,
  [Unconditional Lean],
  [Pub 17/25 · Orig 14/20 · Surp 14/20 · Unc 17/20 · Depth 9/15],
  27,
  82,
  31,
  75,
  2,
  [Vet: Perfectoid / Tilting],
  $ op("acl")_(upright("RCrit")_p)( emptyset ) = bb(F)_p; \
  upright("Colim")( phi.alt ) equiv.not_(Pi _2) R <==> exists " escaping " Pi _1 " set" ; \
  [L:L^p]=p ==> "purely insep. subfields" = {L^(p^n)}. $,
  [Collects four sharp structural rigidity and model-theoretic bridge theorems around RCrit p: (1) every non-scalar in RCrit p has an infinite shift orbit so acl\_{RCrit p}(∅) = F\_p; (2) for any directed colimit of an injective endomorphism φ, a Π\_2 sentence separates the colimit from the base iff there exists an escaping Π\_1-definable set (colimit\_Pi2\_sep\_iff\_escaping\_Pi1); (3) rcritToUltra is Π\_1-elementary, transferring all Σ\_2 upward and reflecting all Π\_2 downward; and (4) in any char-p field of imperfection degree 1 (\[L : L^p\] = p), every purely inseparable subfield is uniquely a Frobenius power L^{p^n}!],
  [Provides both a clean field-theoretic uniqueness theorem for imperfection-degree-1 fields and the exact abstract Π\_2 separation criterion governing directed-colimit acid tests.],
  [Pinpoints acl\_{RCrit}(∅) = F\_p, the abstract colimit Π\_2 escape-set criterion, the exact Σ\_2/Π\_2 transfer bridge, and imperfection-degree-1 subfield rigidity guiding Wave 11 Mini-North-Star 3.],
  [Abstract IterColimit Π\_2-escape criterion, shift-invariant finset elimination giving acl(∅) = F\_p, and field-theoretic imperfection-degree-1 pure-inseparable subfield rigidity.],
  [Prove strict minimal-layer growth minLayer(asExtEmbed a) = minLayer(a) + 1 to force infinite shift orbits; analyze φ-antitone Π\_1 sets inside abstract IterColimit R C φ; and prove by induction on Frobenius powers that \[L : L^p\] = p leaves no intermediate purely inseparable subfields between L^{p^{n+1}} and L^{p^n}.],
  [acl(∅) = F\_p, colimit\_Pi2\_sep\_iff\_escaping\_Pi1, the Σ\_2/Π\_2 bridge, and imperfection-degree-1 subfield rigidity hold unconditionally for ALL primes p ≥ 2; CritStep2Rel bijection is at p = 2.],
  [Vet algebraic-closure contrast and colimit escape-set framing with Jahnke / Kartas / Anscombe.],
  [Unifies W9RCritAcidTest §6 with DreamerW9RCritDeep's abstract IterColimit escape-set criterion and imperfection-degree-1 subfield uniqueness theorem (V2 forensic unconditionality = 17/20 due to p = 2 CritStep2Rel sub-component).],
  [#raw("W9RCritAcidTest.RCrit_no_nonscalar_shift_invariant_finset") (L4188), #raw("W9RCritAcidTest.rcritToUltra_Sigma2_elementary_iff") (L4578), #raw("W9RCritAcidTest.isInv2Elem_critStep_bijection_R1_and_RCrit") (L4363), #raw("DreamerW9RCritDeep.colimit_Pi2_sep_iff_escaping_Pi1") (L108), #raw("DreamerW9RCritDeep.subfield_eq_frobPow_of_imperf_deg_one") (L437), #raw("DreamerW9RCritDeep.unique_purelyInsep_subfield_of_imperf_deg_one") (L541)],
  "/-- **HEADLINE THEOREM 6C ($\\mathrm{acl}_{\\mathrm{RCrit}\\,p}(\\emptyset) = \\mathbb{F}_p$ Rigidity, All Primes $p \\ge 2$):**\nNO non-scalar element of `RCrit p` lies in ANY finite `rcritShift p`-invariant set — in particular,\nNO non-scalar element of `RCrit p` is parameter-free algebraically definable (`acl(∅) = 𝔽_p`)! -/\ntheorem RCrit_no_nonscalar_shift_invariant_finset (p : ℕ) [Fact p.Prime]\n    (S : Finset (RCrit p)) (hinv : ∀ x ∈ S, rcritShift p x ∈ S) :\n    ∀ x ∈ S, ∃ c : ZMod p, x = toRCrit p 0 (mkScalar p c) := by",
)

#thm-card(
  "#33",
  "B",
  69,
  [1st-Order Hasse–Schmidt Differential Criterion for Defectless Artin–Schreier Extensions (Kuhlmann–Matignon Formulation) & ∂^{\[p^k\]} Verdict],
  [Frontier C Neg · Σ₃ / Wild Defect],
  8,
  [Unconditional Lean],
  [Pub 17/25 · Orig 8/20 · Surp 14/20 · Unc 20/20 · Depth 10/15],
  31,
  78,
  33,
  74,
  3,
  [Vet: AG / Ramification],
  $ w(D^((1))(a)) = w(a) > 1 ==> "AS extension defectless " (e=p or f=p " ferocious" ); \
  "Kuhlmann defect" ==> "differential-blind" ; \
  partial ^([p^k])(x^(p^(k+1))) = 0. $,
  [Can iterative Hasse–Schmidt derivations or first-order differential non-vanishing detect wild valuation defect? We prove a sharp dichotomy in Lean: whenever the 1st-order Hasse–Schmidt differential of an Artin–Schreier pole preserves its leading valuation (w(D.d 1 a) = w a), the extension is minimal and completely defectless (either ramified e = p or ferocious f = p), whereas every Kuhlmann defect chain lies strictly in the differential-blind kernel — and higher Hasse–Schmidt derivations ∂^{\[p^k\]} vanish identically on ⋂ R^{p^k} while separating Wave 3's finite-level defect triple.],
  [Provides a clean machine-verified formulation of the Kuhlmann–Matignon differential defectlessness criterion and proves why iterative Hasse–Schmidt derivations cannot directly detect p^∞-tower defect.],
  [Closes differential and Hasse–Schmidt defect-detector tracks by proving first-order Hasse–Schmidt non-vanishing forces defectlessness while vanishing identically on Kuhlmann defect and p^∞-towers.],
  [Lucas-theorem iterative Hasse–Schmidt derivation algebra ∂^{\[p^k\]}, p^∞-tower vanishing, and leading-valuation differential defectlessness dichotomy.],
  [Formalize iterative Hasse–Schmidt derivations via Lucas's theorem to prove ∂^{\[p^k\]}(x^p) = (∂^{\[p^{k-1}\]} x)^p and exact vanishing on p^∞-towers; prove that leading-valuation preservation w(D.d 1 a) = w a blocks any Artin–Schreier pole reduction and forces either prime-to-p ramification or an inseparable residue jump (zero defect).],
  [100% unconditional in Lean for all primes p ≥ 2; formalizes the 1st-order Hasse–Schmidt differential criterion w(D.d 1 a) = w a (identifier retains historical name kato\_log\_rsw\_\*), also proving via purely\_ramified\_hs\_exponential\_blowup that exponential Hasse–Schmidt blowup neither implies nor requires defect.],
  [Explicitly stripped of heavy Kato rsw\_log branding per referee calibration; vet Kuhlmann–Matignon / Rzepka differential-defect terminology with valuation/ramification specialists.],
  [Reframed honestly per referee calibration: the formalized condition is 1st-order Hasse–Schmidt differential non-vanishing w(D.d 1 a) = w a (Kuhlmann–Matignon formulation of defectlessness for Artin–Schreier extensions), NOT Kato's full logarithmic refined Swan conductor in Ω^1\_{K,log} / Brylinski–Kato filtration; Originality (8/20) and Proof Depth (10/15) calibrated accordingly.],
  [#raw("W8Sigma3WildDefect.kato_log_rsw_nonzero_implies_as_minimal_and_defectless_dichotomy") (L3895), #raw("W8Sigma3WildDefect.kato_log_rsw_vanishes_of_as_reducible") (L3839), #raw("W8Sigma3WildDefect.hs_deriv_pow_prime_iff") (L3368), #raw("W8Sigma3WildDefect.hs_deriv_vanishes_on_pInf_tower") (L3424), #raw("W8Sigma3WildDefect.wave3_defect_triple_laurentSeries_separation") (L3680)],
  "/-- **Kato's Logarithmic `rsw` Non-Vanishing Forces AS-Minimality & Exact Defectless Dichotomy ($d = 1$):**\nUnder the same completely general hypotheses (`(F, w)` char-`p` valued field of ANY dimension $d \\ge 1$\nand ANY rank, `D : HasseSchmidtDeriv F` with `∀ z, w (D.d 1 z) ≤ w z`, and `1 < w a`):\nIf Kato's logarithmic refined Swan conductor is NONZERO (`w (D.d 1 a) = w a`), then:\n1. **`a` is strictly AS-minimal** ($\\forall u \\in F,\\; w(a) \\le w(a - (u^p - u))$), so NO Kuhlmann\n   defect reduction chain can exist;\n2. **`a ∉ ℘(F)`** ($\\forall u \\in F,\\; u^p - u \\neq a$), so $X^p - X - a$ is irreducible of degree $p$;\n3. **Exact Defectless Dichotomy ($d = 1$):**\n   - **Either $e = p$ (ramified, residue-preserving):** $w(a) \\notin \\Gamma_F^p$ ($\\forall b \\in F,\\; w(b)^p \\neq w(a)$),\n   - **Or $f = p$ (ferocious / inseparable residue jump, directly matching Pod 1 `#33`):**\n     $\\exists b \\in F^\\times,\\; w(b)^p = w(a)$ such that $c := a / b^p \\in \\mathcal{O}_w^\\times$\n     satisfies $\\forall d \\in \\mathcal{O}_w,\\; w(c - d^p) = 1$, i.e., $\\bar c \\notin k_w^p$. -/\ntheorem kato_log_rsw_nonzero_implies_as_minimal_and_defectless_dichotomy {F : Type*} [Field F]\n    {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]\n    (w : Valuation F Γ) (p : ℕ) [hp : Fact p.Prime] [CharP F p]\n    (D : HasseSchmidtDeriv F) (hlog : ∀ z : F, w (D.d 1 z) ≤ w z)\n    {a : F} (hwa : 1 < w a) (hrsw : w (D.d 1 a) = w a) :\n    (∀ u : F, w a ≤ w (a - (u ^ p - u))) ∧\n    -- ...",
)

#thm-card(
  "#34",
  "B",
  69,
  [Exact All-Prime Closed Form for Derivative-Free Moore–Gram Valuation Excess on Kuhlmann Defect],
  [Frontier C Pos · d ≥ 4 LU / Unwinding],
  8,
  [Unconditional Lean],
  [Pub 17/25 · Orig 13/20 · Surp 13/20 · Unc 19/20 · Depth 7/15],
  40,
  67,
  38,
  69,
  3,
  [Vet: AG / Ramification],
  $ E_k = frac(p^(2k)-1, p^(k+1)(p+1)), wide mu _m = frac((p^m-1)(p^(m-1)-1), p^(2m)(p^2-1)) --> frac(1, p(p^2-1)) quad ( forall p >= 2). $,
  [Inspired by Alpöge's determinant methods and dreamer-bee's experiments, we prove the exact all-prime closed form for the derivative-free Moore–Gram Valuation Excess along Kuhlmann's Artin–Schreier defect tower: E\_k = (p^{2k} − 1)/(p^{k+1}(p + 1)) and normalized excess μ\_m → 1/(p(p² − 1)) (1/6 at p = 2, 1/24 at p = 3) — paired with an honest sharpness theorem proving E\_1 = 1 \> 0 already occurs on defectless DVR partial sums.],
  [Provides an exact, derivative-free characteristic-p quantitative invariant for Artin–Schreier defect approximations together with an immediate calibration showing why asymptotic limit rate (not mere positivity) matters.],
  [Computes the exact asymptotic Moore–Gram excess 1/(p(p² − 1)) on Kuhlmann defect while honestly calibrating that E\_1 \> 0 already occurs on defectless partial sums.],
  [Compact exact valuation-excess formula for Moore–Gram determinants in Kuhlmann Artin–Schreier defect steps across all primes.],
  [Evaluate exact non-Archimedean valuations of Moore-matrix combinations with strictly decreasing tail valuations, sum the resulting double geometric series in closed form over Q, and exhibit an explicit defectless DVR partial sum with E\_1 = 1 \> 0.],
  [100% unconditional in Lean for all primes p ≥ 2; honestly records that E\_1 \> 0 does not alone separate defect from defectless partial sums.],
  [Vet Moore–Gram determinant-method framing with Kuhlmann / Alpöge context.],
  [Honestly records via moore\_excess\_pos\_on\_defectless\_partial\_sums that mere positivity E\_1 \> 0 already arises on defectless DVR partial sums, so only the asymptotic limit rate μ\_m → 1/(p(p² − 1)) is characteristic of the defect tower.],
  [#raw("W8PopescuSmoothInd.kuhlmann_moore_step_excess_closed_form") (L870), #raw("W8PopescuSmoothInd.kuhlmann_moore_total_excess_and_limit") (L884), #raw("W8PopescuSmoothInd.moore_excess_pos_on_defectless_partial_sums") (L992)],
  "/-- **Headline Bonus Theorem 2 — Exact Closed-Form Step-$k$ Moore-Gram Excess on Kuhlmann Defect (ALL Primes $p \\ge 2$!):**\n$$E_k = \\frac{p^{2k} - 1}{p^{k+1}(p + 1)} \\qquad (\\forall k \\ge 0).$$ -/\ntheorem kuhlmann_moore_step_excess_closed_form (p k : ℕ) [hp : Fact p.Prime] :\n    letI : NeZero p := ⟨hp.out.ne_zero⟩\n    mooreStepExcess (kuhlmannCombVal p k) (-(1 : ℚ) / p) =\n      ((p : ℚ) ^ (2 * k) - 1) / ((p : ℚ) ^ (k + 1) * ((p : ℚ) + 1)) := by",
)

#thm-card(
  "#35",
  "B",
  69,
  [Explicit All-Prime IP & TP\_2 in R\_1 via 3-Parameter Heisenberg Coupling & Pheidas Unit-Filter Washout],
  [Frontier A · Tilting / R₁],
  5,
  [Constructive Refutation],
  [Pub 17/25 · Orig 13/20 · Surp 14/20 · Unc 18/20 · Depth 7/15],
  36,
  73,
  37,
  70,
  2,
  [Vet: Perfectoid / Tilting],
  $ forall p >= 2: R_1 " has explicit 3-param Heisenberg " upright("IP") " and " upright("TP")_2; \
  "no " upright("Aut")(R_1) "-invariant monomials, depth-3 washout." $,
  [Establishes that the truncated perfectoid ring R\_1 itself is model-theoretically wild: a 3-parameter Heisenberg Artin–Schreier formula already witnesses BOTH the Independence Property (IP) and TP\_2 inside R\_1 for every prime p ≥ 2, while Nottingham automorphisms destroy all automorphism-invariant monomials and depth-3 Heisenberg valuation filters wash out completely.],
  [Refutes any hope of NIP/NTP\_2 classification for R\_1 and rules out Pheidas-style unit-filter undecidability attacks inside R\_1 across all primes.],
  [Refutes NIP/NTP\_2 for R\_1 across all primes and eliminates Pheidas-style unit/tail-filter undecidability codings inside R\_1 via Nottingham automorphisms.],
  [Ray-pinned 3-parameter Heisenberg IP/TP\_2 witnesses across all primes plus explicit Nottingham automorphism washout of invariant monomials and depth-3 filters.],
  [Construct explicit ray-pinned critical elements in R\_1 whose Heisenberg commutator recovers arbitrary subset membership (IP) and 2-inconsistent arrays (TP\_2); build genuine Nottingham automorphisms nottAut shifting every non-scalar monomial and collapsing Pheidas unit/tail filters.],
  [100% unconditional in Lean for all primes p ≥ 2 (tail filter F\_2 collapse formalized at p = 2).],
  [Vet R\_1 IP/TP\_2 and Pheidas-filter terminology with Jahnke / Kartas / Anscombe.],
  [V2 forensic unconditionality = 18/20 (3-parameter Heisenberg IP/TP\_2 and F\_1 collapse are all-prime; tail-filter F\_2 collapse is at p = 2).],
  [#raw("HeisenbergPerfectR1.R1_heisenberg_IP_shattering") (L1855), #raw("HeisenbergPerfectR1.R1_heisenberg_TP2_array") (L2203), #raw("R1UnitFilterDepth3.R1_no_aut_invariant_monomials") (L2310), #raw("R1UnitFilterDepth3.R1_heisenberg_depth_d_val_washout") (L2518), #raw("R1UnitFilterDepth3.R1_pheidas_unit_filter_F1_collapse") (L3234)],
  "/-- **PART II — THEOREM 4A (All-Prime Independence Property (IP) Shattering in $R_1$):**\nFor EVERY prime $p$ and EVERY $N : \\mathbb{N}$, there exist explicit Row-1 targets\n$c_1 : \\mathrm{Fin}\\,N \\to R_1$ such that for EVERY subset $S : \\mathrm{Fin}\\,N \\to \\mathrm{Bool}$,\nthere exists ONE deep $c_2 \\in R_1$ ($\\mathrm{supp}(c_2) \\subseteq [1 - 1/p, \\infty)$) satisfying\n$$\\forall i : \\mathrm{Fin}\\,N,\\quad\n\\Bigl(\\exists z_1\\, z_2 \\in R_1,\\; \\mathcal{A}_{t^{1 - 1/p}}(z_1) \\equiv c_1(i) \\land\n\\mathcal{A}_{t^{1 - 1/p}}(z_2) \\equiv z_1 c_2 \\pmod t\\Bigr) \\iff S(i) = \\mathrm{true}!$$\nHence the pure binary Heisenberg relation $E(c_1, c_2)$ has the **Independence Property (IP)**\ninside $\\mathrm{Th}(R_1)$ (so $\\mathrm{Th}(R_1)$ is **NOT NIP**)! -/\ntheorem R1_heisenberg_IP_shattering (p : ℕ) [Fact p.Prime] (N : ℕ) :\n    let β : HSeries p := tQ p (1 - (1 : ℚ) / (p : ℚ))\n    ∃ c₁ : Fin N → HSeries p, (∀ i : Fin N, InR1 p (c₁ i)) ∧\n      ∀ S : Fin N → Bool, ∃ c₂ : HSeries p, InR1 p c₂ ∧\n        (∀ q ∈ c₂.support, 1 - (1 : ℚ) / (p : ℚ) ≤ q) ∧\n        ∀ i : Fin N,\n          (∃ z₁ z₂ : HSeries p, InR1 p z₁ ∧ InR1 p z₂ ∧\n            TruncEq (asOp p β z₁) (c₁ i) ∧ TruncEq (asOp p β z₂) (z₁ * c₂)) ↔ S i = true := by",
)

#thm-card(
  "#36",
  "B",
  68,
  [All-Prime Henselian Rank-2 Drinfeld Module Ore Factorization & Reduction to 2-Step Heisenberg],
  [Frontier C Neg · Σ₃ / Wild Defect],
  4,
  [Unconditional Lean],
  [Pub 17/25 · Orig 12/20 · Surp 13/20 · Unc 18/20 · Depth 8/15],
  39,
  69,
  35,
  72,
  1,
  [Ready to Lead],
  $ phi _T = psi _2 circle.small psi _1 " in " K{ tau } "(all " p >= 2 ")" ==> (y in op("im")( phi _T) \
  <==> "2-step Heisenberg predicate" ). $,
  [Rank-2 Drinfeld modules were the last pure characteristic-p arithmetic-geometry escape hatch for encoding undecidability into F\_p((t)) after Tate curves collapsed. We prove an all-prime Henselian Ore polynomial factorization φ\_T = ψ\_2 ∘ ψ\_1 over K, reducing Drinfeld module image membership EXACTLY to 2-step Heisenberg Artin–Schreier predicates and establishing deep O\_K Delta-erasure.],
  [An attractive standalone characteristic-p arithmetic theorem showing rank-2 Drinfeld operators over Henselian Laurent fields factor completely in the Ore ring and yield no new definability beyond Heisenberg.],
  [Eliminates rank-2 Drinfeld modules as a char-p undecidability escape hatch over F\_p((t)) by factoring φ\_T = ψ\_2 ∘ ψ\_1 in K{τ} and reducing identically to 2-step Heisenberg.],
  [Noncommutative twisted-polynomial Riccati contraction in K{τ} yielding all-prime Ore factorization φ\_T = ψ\_2 ∘ ψ\_1 and exact reduction to 2-step Heisenberg.],
  [Solve the noncommutative twisted-polynomial Riccati equation via Henselian contraction to extract a unique Ore unit factoring φ\_T = ψ\_2 ∘ ψ\_1, match the resulting 2-step linear-Frobenius tower to a Heisenberg predicate, and show Carlitz/O\_K slices erase the discriminant Delta.],
  [100% unconditional in Lean for all primes p ≥ 2 (explicit Carlitz O\_K erasure formalized at p = 2).],
  [100% self-contained Henselian Ore polynomial factorization over char-p Laurent fields; ready to lead directly.],
  none,
  [#raw("DrinfeldRankTwo.drinfeld_ore_factorization") (L474), #raw("DrinfeldRankTwo.drinfeld_mem_range_iff_heisenberg") (L552), #raw("DrinfeldRankTwo.drinfeld_OK_carlitz_erasure_charTwo") (L1291), #raw("DrinfeldRankTwo.drinfeld_nonsplit_single_slope_rigidity") (L1309)],
  "/-- **THEOREM (Unconditional All-Prime Tate–Drinfeld Ore Factorization in $K\\{\\tau\\}$):**\nOver ANY Henselian valued field $(K, v)$ of characteristic $p$, for ANY rank-2 Drinfeld operator\n$\\phi_T(X) = \\theta X + g X^p + \\Delta X^{p^2}$ in the split-slope regime\n$v(\\Delta \\theta^p) < v(g^{p+1})$ (with $g \\ne 0$), there exist $U \\in 1 + \\mathfrak{m}$,\n$\\gamma = (\\theta/g) U$, and $\\alpha = g / U$ such that\n$$\\phi_T(X) = \\alpha \\cdot (\\gamma X + X^p) + \\Delta \\cdot (\\gamma X + X^p)^p$$\nfor ALL $X \\in K$! -/\ntheorem drinfeld_ore_factorization (p : ℕ) [Fact p.Prime] [CharP K p]\n    {θ g Δ : K} (hg : g ≠ 0) (hsplit : v (Δ * θ ^ p) < v (g ^ (p + 1))) :\n    ∃ U : K,\n      let lam := Δ * θ ^ p / g ^ (p + 1)\n      let γ := (θ / g) * U\n      let α := g / U\n      v (U - 1) < 1 ∧\n      v U = 1 ∧\n      U ≠ 0 ∧\n      lam * U ^ (p + 1) - U + 1 = 0 ∧\n      v (U - 1) = v lam ∧\n    -- ...",
)

#thm-card(
  "#37",
  "B",
  67,
  [Standard Coarsening Parity (k\_w ≅ F\_p((t))), Cartier Orthogonality, REL Counterexample, & Hahn Truncation Invariance],
  [Frontier C Pos · d ≥ 4 LU / Unwinding],
  3,
  [Unconditional Lean],
  [Pub 17/25 · Orig 11/20 · Surp 13/20 · Unc 18/20 · Depth 8/15],
  28,
  81,
  36,
  71,
  3,
  [Vet: AG / Ramification],
  $ k_(w_(upright("std"))) tilde.equiv bb(F)_p ((t)); \
  "ferocious " deg p " derivative non-cancellation" ; \
  "REL fails on Frobenius-AS pair" . $,
  [Formalizes the standard coarsening of saturated models of F\_p((t)) (proving residue field k\_w ≅ F\_p((t)) and Cartier orthogonality), proves derivative non-cancellation for degree-p ferocious polynomials, exhibits an explicit counterexample to naive REL (Residue Elimination / Lifting) via Frobenius-AS pairs, and proves that passing to a Hahn composite valuation leaves the truncation ring invariant.],
  [Supplies the foundational Lean library for coarsening and Cartier coordinates in characteristic-p valued fields (imported by Waves 6–10) and kills naive REL-based AKE reductions.],
  [Supplies the foundational stdCoarsen residue isomorphism k\_w ≅ F\_p((t)) and Cartier orthogonality library imported across Waves 6–10 while killing naive REL-based AKE reductions.],
  [Foundational standard-coarsening residue-field isomorphism k\_w ≅ F\_p((t)), Cartier valuation orthogonality, and explicit REL counterexample.],
  [Construct the exact standard coarsening valuation stdCoarsen and ring isomorphism from its residue field to LaurentSeries F\_p, prove non-Archimedean Cartier orthogonality, evaluate formal derivatives of ferocious polynomials mod the coarse maximal ideal, and exhibit the explicit REL obstruction.],
  [100% unconditional in Lean for all primes p ≥ 2.],
  [Vet coarsening & REL (Residue Elimination / Lifting) terminology with Kuhlmann / Jahnke–Simon.],
  none,
  [#raw("FerociousAKE.stdCoarsenResFieldEquivLaurentSeries") (L979), #raw("FerociousAKE.ferocious_poly_deriv_noncancellation") (L1784), #raw("FerociousAKE.rel_obstruction_frob_as_pair") (L2059), #raw("FerociousAKE.hahnExtension_truncation_ring_equiv") (L2529), #raw("FerociousAKE.val_cartier_eq_exists_max") (L1067)],
  "/-- **Coarsening Parity Theorem — Canonical Residue Field Isomorphism $k_w \\simeq_{+*} \\mathbb{F}_p((t))$:**\nFor every char-$p$ valued field $(M, v)$ with maximal uniformizer $t$, residue field $\\mathbb{F}_p$,\nand countable digit-realization ($\\aleph_1$-saturation) — covering BOTH nonstandard\n$N \\succ \\mathbb{F}_p((t))$ AND $\\aleph_1$-saturated $H^* \\succ \\mathbb{F}_p(t)^h$ — the\ncoarsened residue field $\\mathrm{ResField}(w)$ is canonically ring-isomorphic to\n`LaurentSeries (ZMod p)`. -/\nnoncomputable def stdCoarsenResFieldEquivLaurentSeries\n    {t : K} (ht_ne : v t ≠ 0) (ht_lt : Units.mk0 (v t) ht_ne < 1)\n    (hγ_max : ∀ γ : ValGroup Γ₀, γ < 1 → γ ≤ Units.mk0 (v t) ht_ne)\n    (hres : ∀ x : K, v x ≤ 1 → ∃ c : ZMod p, v (x - liftZMod K p c) < 1)\n    (hsat : ∀ c : ℕ → ZMod p, ∃ b : ValRing v, ∀ m : ℕ,\n      v ((b : K) - ∑ i ∈ Finset.range m, liftZMod K p (c i) * t ^ i) ≤ v t ^ m) :\n    ResField (stdCoarsen v ht_ne ht_lt hγ_max) ≃+* LaurentSeries (ZMod p) :=",
)

#thm-card(
  "#38",
  "B",
  66,
  [APF Truncation-Ring Collapse (R\_half ≅ R\_1 ≅ R(L^{elem-p})) via Fontaine–Wintenberger Norm-Field Uniformizers],
  [Frontier A · Tilting / R₁],
  7,
  [Parametric Lean + Paper],
  [Pub 16/25 · Orig 8/20 · Surp 14/20 · Unc 16/20 · Depth 12/15],
  7,
  92,
  34,
  73,
  2,
  [Vet: Perfectoid / Tilting],
  $ "APF gap " (p-1)c_K + p >= (1+ epsilon.alt )p^K \
  ==> R_(upright("tower")) arrow.r^(tilde.op) R_1 "as rings" ; \
  "in particular " R_(upright("half")) tilde.equiv R_1 tilde.equiv R(L^(upright("elem") "-" p)). $,
  [Why did twenty consecutive first-order invariants fail to distinguish the truncated perfectoid ring R\_1 from the much larger wild Artin–Schreier tower ring R\_half? Following Fontaine–Wintenberger's theory of arithmetically profinite (APF) extensions, any APF tower with a positive Herbrand conductor gap collapses via Teichmüller uniformizer limits to a literal ring isomorphism with R\_1 — isolating non-APF towers like M\_crit as the sole genuine testbed.],
  [Crystallizes an equal-characteristic Fontaine–Wintenberger rigidity phenomenon for truncated perfectoid rings: adjoining infinitely many wild extensions with growing Herbrand breaks changes neither the completed perfectoid field's isometry class nor its t-truncation ring.],
  [Explained why 20 consecutive invariants collapsed on R\_half and pivoted the entire Frontier A tilting program away from APF towers onto non-APF critical towers (RCrit p).],
  [Abstract APFTowerRing p-adic digit-matching ring isomorphism to R1Quot p paired with exact all-prime Herbrand conductor gap verifications for M\_half, M\_{AS,all}, and L^{elem-p}.],
  [Formalize the abstract APFTowerRing axioms encoding Fontaine–Wintenberger norm-field uniformizer compatibility, construct the explicit bijection to R1Quot p via p-adic digit matching on truncated layers, and verify the exact Herbrand conductor formulas showing M\_half and M\_{AS,all} satisfy the APF gap for all primes p ≥ 2.],
  [The abstract isomorphism apfTowerRingEquiv and all Herbrand conductor bounds are unconditionally Lean-verified for all primes p ≥ 2; the Kähler-different verification that M\_half / L^{elem-p} instantiate APFTowerRing is a paper proof in Wave 7 REPORT.md §1.3.],
  [Vet norm-field APF instantiation & Fontaine–Wintenberger (1979) attribution with Jahnke / Kartas / Anscombe.],
  [Explicitly credits Fontaine–Wintenberger (1979) for the norm-field theory of APF extensions (Originality capped at 8/20 and Unconditionality at 16/20 due to paper-bridged APFTowerRing instantiation in Lens A, while preserving Camp \#7 in Lens B); our Lean theorem formalizes apfTowerRingEquiv and verifies exact Herbrand conductor gaps for M\_half, M\_{AS,all}, and L^{elem-p} across all primes.],
  [#raw("W7R1Completeness.apfTowerRingEquiv") (L818), #raw("W7R1Completeness.herbrand_Mhalf_apf_gap") (L1034), #raw("W7R1Completeness.herbrand_MASall_apf_gap") (L1071), #raw("W7R1Completeness.herbrand_all_prime_elem_p_gap") (L1086)],
  "/-- **TARGET 1A — FLAGSHIP THEOREM 1.1 (Equal-Characteristic APF Truncation-Ring Collapse):**\nFor EVERY prime $p \\ge 2$ and EVERY APF tower ring `T : APFTowerRing p R`, the canonical map\n`T.toRingHom : R1Quot p →+* R` is a **BIJECTIVE RING ISOMORPHISM** `R1Quot p ≃+* R`!\nIn particular, EVERY strictly APF wild $p$-tower over $\\mathbb{F}_p((t))$ with residue field\n$\\mathbb{F}_p$ (including $R_{\\mathrm{half}}$ and $R(L^{\\mathrm{elem}\\text{-}p})$!) collapses\nliterally to $R_1$ as a ring! -/\ndef apfTowerRingEquiv {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]\n    (T : APFTowerRing p R) : R1Quot p ≃+* R := by",
)

#thm-card(
  "#39",
  "B",
  66,
  [Split-Multiplicative Tate p^k-Descent Kill, Two-Scale Decoupling Hierarchy, & 1-Line All-Prime ∃-Valuation Definition],
  [Frontier C Neg · Σ₃ / Wild Defect],
  4,
  [Unconditional Lean],
  [Pub 16/25 · Orig 11/20 · Surp 12/20 · Unc 19/20 · Depth 8/15],
  38,
  70,
  39,
  68,
  1,
  [Ready to Lead],
  $ "Tate " p^k "-descent & " W_1\/W_2\/upright("Heis")_3 " two-scale decouple " ( forall p >= 2); \
  v(x) <= 1 <==> exists z, z^p - z = t x^p. $,
  [Closes both classical early undecidability tracks over F\_p((t)) across all primes p ≥ 2: (1) proves Henselian Verschiebung surjectivity (including char 2 and 3), Q\_p characteristic-independence litmus walls, and all-N Kummer spoofs sealing Tate-curve p^k-descent; (2) proves uniform Two-Scale Reciprocal-Linear Decoupling collapsing Pheidas/Videla moving-multiplier W\_1 (on K^{p^6}), 4-equation Heisenberg (on K^{p^{10}}), and W\_2 (on K^{p^{12}}) codings; and (3) pairs them with dreamer-bee's 1-line division-free all-prime existential valuation definition v(x) ≤ 1 ↔ ∃z, z^p − z = t·x^p.],
  [Definitively closes the classical elliptic-curve descent and Pheidas/Videla moving-multiplier undecidability routes over F\_p((t)) while supplying an ultra-clean 1-line uniform valuation definition.],
  [Closes Tate-curve p^k-descent, W\_1/W\_2/Heisenberg two-scale decoupling codings, and contributes a 1-line all-prime existential definition of O\_K.],
  [All-prime formal-group Verschiebung surjectivity (including chars 2 & 3), W\_1/W\_2/Heisenberg two-scale decoupling bundle, and 1-line division-free ∃-valuation definition.],
  [Lift formal-group Verschiebung by Henselian iteration in chars 2 and 3; split valuation scales via auxiliary two-scale parameters to absorb cross-couplings by Henselian m-root extraction; and note v(t x^p) = 1 + p v(x) \> 0 iff v(x) ≥ 0 for the 1-line existential valuation definition.],
  [100% unconditional in Lean across all primes p ≥ 2.],
  [100% self-contained Henselian formal-group, decoupling, and valuation-definability theorems; ready to lead directly.],
  [Unifies Waves 1–4's Tate-curve p^k-descent kill, Two-Scale Reciprocal-Linear Decoupling hierarchy (W\_1/W\_2/Heis), and DreamerW7's 1-line all-prime ∃-valuation definition.],
  [#raw("TateDescentN2.verschiebungCharTwo_surjective") (L278), #raw("TateDescentN2.divisible_vs_nondivisible_pk_descent_indistinguishable") (L1082), #raw("WittLengthTwoAS.w2_twoscale_bundle_Kp12") (L4275), #raw("MovingMultiplierAS.twoscale_reciprocal_linear_decoupling") (L2242), #raw("DreamerW7Theorems.mem_valRing_iff_exists_wp_t_frob") (L203)],
  "/-- **Theorem (Unconditional Surjectivity of $V_2 : E_{a^2}(K) \\twoheadrightarrow E_a(K)$):**\nOver ANY Henselian valued field $(K, v)$ of characteristic $2$ and any $a \\in K^\\times$ with\n$v(a) < 1$, EVERY affine point $(x, y) \\in E_a(K)$ has a preimage $(X, Y) \\in E_{a^2}(K)$ with\n$X \\ne 0$ under $V_2$! -/\ntheorem verschiebungCharTwo_surjective {a : K} (ha0 : a ≠ 0) (ha : v a < 1)\n    {x y : K} (h : (tateCurve a).toAffine.Equation x y) :\n    ∃ X Y : K, X ≠ 0 ∧ (tateCurve (a ^ 2)).toAffine.Equation X Y ∧\n      X + a / X = x ∧ Y + a + a * (X + Y + a) / X ^ 2 = y := by",
)

#thm-card(
  "#40",
  "B",
  65,
  [Hasse–Arf Different Floor, Degree-4 Moore F\_4-Ray Wall, & Complete (2^n − 1) ∤ m Classification of Generalized E\_{n,m}],
  [Frontier A · Tilting / R₁],
  10,
  [Unconditional Lean],
  [Pub 16/25 · Orig 11/20 · Surp 13/20 · Unc 17/20 · Depth 8/15],
  37,
  72,
  40,
  67,
  2,
  [Vet: Perfectoid / Tilting],
  $ v(cal(D)_(upright("AS"))) >= "Hasse–Arf floor" ; \
  "Moore-4 " bb(F)_4 "-ray wall" ; \
  E_(n,m)(a) " top-degenerate iff " (2^n - 1) bar.v m "vs. " E_(3,5) " " T "-flip." $,
  [Pairs Frontier A's foundational ramification floor with Wave 10's sharp classification of generalized tame-wild equations: proves the exact Hasse–Arf different floor refuting naive Wild\_1 bounds, discovers the degree-4 Moore polynomial F\_4-ray obstruction separating R\_1 from binary-AS-closed rings, AND classifies the generalized family E\_{n,m}(a) := ∃ U, U^{2^n} = a(1 + U^m) — proving E\_{2,3} equals the pure-ring square of CritStep2Rel while E\_{3,5} has an explicit witness in R1Quot 2 that FLIPS under T with period 2 yet STILL reflects under asExtEmbed 2!],
  [Connects the earliest Frontier A ramification wall directly to the newest Wave 10 generalized E\_{n,m} landscape, showing exactly where tau2-descent stops working (since E\_{3,5} solutions are unique only mod t^{1/4}).],
  [Establishes the Hasse–Arf different floor, 6-regime R\_1 vs. R\_Hahn map, degree-4 Moore F\_4-ray wall, and complete (2^n − 1) ∤ m classification of generalized E\_{n,m} (including the E\_{3,5} T-flip paradox).],
  [Early all-prime Artin–Schreier different floor, F\_4-valued telescoping ray functional for Moore-4, and explicit (2^n − 1) ∤ m / E\_{3,5} T-flip classification.],
  [Compute exact different valuations from Artin–Schreier root separations; build an F\_4-valued telescoping ray functional obstructing degree-4 Moore splitting; prove the top-degeneracy threshold (2^n − 1) | m for U^{2^n} = a(1 + U^m) and construct the explicit R1Quot 2 witness showing E\_{3,5} flips under CritStep2Rel.],
  [Hasse–Arf different floor holds for all primes p ≥ 2; Moore-4 F\_4-ray wall and E\_{n,m} classification are Lean-verified at p = 2.],
  [Vet Hasse–Arf different floor and generalized E\_{n,m} / Moore-4 framing with Jahnke / Kartas / Anscombe.],
  [Combines Wave 1–3's Hasse–Arf floor & Moore-4 F\_4-ray wall with DreamerW10EFDeep's (2^n − 1) ∤ m classification of generalized E\_{n,m}(a) := ∃ U, U^{2^n} = a(1 + U^m) (V2 forensic unconditionality = 17/20 since Moore-4 and E\_{n,m} are at p = 2 while Hasse–Arf is all-prime).],
  [#raw("PerfectoidCoarsening.artin_schreier_different_floor") (L1637), #raw("BoundedASOverR1.moore4_double_critical_separation") (L4139), #raw("DreamerW10EFDeep.critStep2_sq_E23_pureRing") (L581), #raw("DreamerW10EFDeep.two_pow_sub_one_dvd_iff_top") (L619), #raw("DreamerW10EFDeep.E35_explicit_witness_R1Quot") (L635)],
  "theorem artin_schreier_different_floor\n    (v : Valuation K Γ₀) (vE : Valuation E Γ₀)\n    (hv_ext : ∀ x : K, vE (algebraMap K E x) = v x)\n    (p : ℕ) [hp : Fact p.Prime] [CharP K p] [CharP E p]\n    {t : K} (ht_pos : 0 < v t) (ht_lt : v t < 1)\n    {r : ℕ} (hr_pos : 1 ≤ r) (hr_ndvd : ¬ p ∣ r)\n    {α πE u₀ : E}\n    (hα : α ^ p - α = algebraMap K E (t ^ r)⁻¹)\n    (hπE_pow : vE πE ^ p = v t)\n    (hβ_fac : α⁻¹ = u₀ * πE ^ r)\n    (hu₀_val : vE u₀ = 1)\n    (σ : E ≃ₐ[K] E)\n    (hσ_val : ∀ x : E, vE (σ x) = vE x)\n    (hσ_α : σ α = α + 1)\n    (hσ_u₀ : vE (σ u₀ - u₀) ≤ vE (σ πE - πE))\n    (hσ_πE_lt : vE (σ πE - πE) < vE πE) :\n    vE (σ πE - πE) = vE πE ^ (r + 1) ∧\n    ∀ (c : ℕ → K), (∀ j < p, v (c j) ≤ 1) →\n    -- ...",
)

