#set document(
  title: "Top 40 Standalone Ranked Theorems in Positive-Characteristic Laurent Decidability",
  author: "Laurent Decidability Research Program (MVLean)",
)

#set page(
  paper: "us-letter",
  margin: (top: 0.66in, bottom: 0.66in, left: 0.72in, right: 0.72in),
  numbering: "1",
  number-align: center,
  header: context {
    if counter(page).get().first() > 1 [
      #set text(size: 8.0pt, fill: luma(105))
      #smallcaps[Top 40 Standalone Ranked Theorems --- MVLean (Waves 1–9)]
      #h(1fr)
      #smallcaps[2026-11-29]
      #v(-4pt)
      #line(length: 100%, stroke: 0.4pt + luma(185))
    ]
  },
)

#set text(
  font: "New Computer Modern",
  size: 9.4pt,
  lang: "en",
)
#show math.equation: set text(font: "New Computer Modern Math", size: 8.8pt)
#show raw: set text(font: ("DejaVu Sans Mono", "Menlo"))
#set par(justify: true, leading: 0.56em, spacing: 0.54em)

#let tier-color(t) = if t == "S" { rgb("#9a6b16") } else if t == "A" { rgb("#1e3a5f") } else { rgb("#1e6b4b") }
#let tier-bg(t) = if t == "S" { rgb("#fffdf5") } else if t == "A" { rgb("#f6f9fc") } else { rgb("#f5faf7") }

#let thm-card(rank, tier, score, title, frontier, wave, epistemic, rubric-line, math-eq, plain, why, sketch, scope, decls, code-str) = {
  block(
    width: 100%,
    inset: (left: 8.5pt, right: 8pt, top: 6.5pt, bottom: 6.5pt),
    stroke: (left: 2.5pt + tier-color(tier), rest: 0.4pt + luma(215)),
    fill: tier-bg(tier),
    radius: 2.5pt,
    breakable: true,
    above: 0.68em,
    below: 0.68em,
  )[
    #block(breakable: false)[
      #text(size: 9.8pt, weight: "bold", fill: tier-color(tier))[#rank · Tier #tier (#score/100)]
      #h(0.45em)
      #text(size: 9.8pt, weight: "bold")[#title]
      #v(0.18em)
      #text(size: 7.9pt, fill: luma(75))[#strong[#frontier] · Wave #wave · #emph[#epistemic] · #rubric-line]
      #v(0.26em)
      #block(width: 100%, inset: (x: 6pt, y: 4.5pt), fill: white, stroke: 0.35pt + luma(210), radius: 2pt)[
        #align(center)[#math-eq]
      ]
    ]
    #v(0.28em)
    #set text(size: 8.65pt)
    *Plain-English Statement.* #plain
    #v(0.20em)
    *Why It Matters Independently.* #why
    #v(0.20em)
    *Proof Sketch.* #sketch
    #v(0.20em)
    *Honest Scope & Boundaries.* #scope
    #v(0.20em)
    #block(width: 100%)[
      #set par(justify: false)
      #text(size: 8.0pt, fill: luma(55))[*Verified Lean 4 Declarations:* #decls]
    ]
    #v(0.22em)
    #block(width: 100%, inset: (x: 6pt, y: 4.5pt), fill: rgb("#f3f5f8"), stroke: 0.35pt + luma(205), radius: 2pt)[
      #set text(size: 7.1pt)
      #raw(code-str, block: true, lang: "lean")
    ]
  ]
}

#align(center)[
  #text(size: 13.8pt, weight: "bold")[
    Top 40 Standalone Ranked Theorems in Positive-Characteristic Laurent Decidability
  ]
  #v(0.16em)
  #text(size: 9.2pt, style: "italic", fill: luma(65))[
    Machine-Verified Compendium Across Waves 1–9 · Lean 4.36.0 + Mathlib4 (MVLean)
  ]
  #v(0.18em)
  #text(size: 8.4pt)[
    Generated 2026-11-29 #h(0.6em) · #h(0.6em) 36 Modules (33 prod + 3 scratch) #h(0.6em) · #h(0.6em) 142,002 Lines #h(0.6em) · #h(0.6em) 2,771 Public Decls (2,243 Thms/Lemmas)
  ]
]

#v(0.35em)
#block(
  width: 100%,
  inset: (x: 9pt, y: 6pt),
  stroke: 0.6pt + rgb("#1e3a5f"),
  fill: rgb("#f6f9fc"),
  radius: 2.5pt,
  breakable: false,
)[
  #set text(size: 8.55pt)
  *Verification & Epistemic Integrity.* Every declaration indexed in this compendium was audited under Lean 4.36.0 (`autoImplicit = false`, `relaxedAutoImplicit = false`) with *0 `sorry`*, *0 custom axioms* (100% strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`), and *94 computational Python probes* passing under `python3 -W error`. Every theorem below explicitly separates unconditional machine-verified results from assumption-parametric literature bridges.
]

#v(0.35em)
== Scoring Rubric & Tier Breakdown

#table(
  columns: (auto, auto, 1fr),
  inset: (x: 6pt, y: 3.5pt),
  stroke: 0.35pt + luma(185),
  fill: (x, y) => if y == 0 { luma(238) } else if calc.odd(y) { none } else { luma(249) },
  [*Axis*], [*Max*], [*Criterion*],
  [Publishability], [25], [Standalone interest to model theorists, valuation theorists, and algebraic geometers outside this project],
  [Unconditionality], [20], [Unconditional Lean proof vs. assumption-parametric, all primes $p >= 2$, minimal hypotheses],
  [Surprise & Sharpness], [20], [Unexpected dichotomy, sharp phase transition, or counterexample refuting folklore/literature],
  [Proof Depth], [20], [Conceptual ingenuity and formal proof engineering depth],
  [Cross-Frontier Impact], [15], [Unlocks, redirects, or connects multiple frontiers toward the three North Star open problems],
)

#v(0.25em)
*Tiers:* *Tier S* (85–100, Landmark Publishable): *12* · *Tier A* (72–84, Major Standalone): *16* · *Tier B* (60–71, Sharp Technical / Boundary): *12*.

#v(0.35em)
== Master Leaderboard Summary (Top 40)

#block[
  #set text(size: 7.45pt)
  #set par(justify: false, leading: 0.45em)
  #table(
    columns: (2.2em, 2.8em, 3.4em, 4.4em, 3.0em, 1fr, auto),
    inset: (x: 4pt, y: 2.3pt),
    stroke: 0.32pt + luma(185),
    fill: (x, y) => if y == 0 { luma(236) } else if calc.odd(y) { none } else { luma(249) },
    align: (right, center, right, center, center, left, left),
    [*\#*], [*Tier*], [*Score*], [*Front.*], [*Wave*], [*Theorem / Cluster*], [*Primary Module*],

    [1], [*S*], [95], [C-Pos], [W9], [Refutation of Relative Ind-Smoothness], [#raw("W9NonBirationalUnwind")],
    [2], [*S*], [94], [B], [W9], [Global 1-Var Rational All-Length W\_n], [#raw("W9PerfectWnGlobalBivar")],
    [3], [*S*], [93], [A], [W7], [APF Truncation-Ring Collapse (R\_half ≅ R\_1)], [#raw("W7R1Completeness")],
    [4], [*S*], [92], [B], [W8], [All-Length Coupled & Multivariable Laurent W\_n], [#raw("PerfectWittAllLength")],
    [5], [*S*], [91], [B], [W8], [Minimal Pure-Rational & Plane-Curve IP / TP\_2], [#raw("W8PerfectRationalWn")],
    [6], [*S*], [90], [C-Pos], [W8], [d = 4 Composite-Rank Reduction & E\_0/K\_1 Trap], [#raw("W8Dim4WallReduction")],
    [7], [*S*], [89], [A], [W9], [1-Dim AS Kernel, Theta\_Frob & Linear QE in RCrit], [#raw("W9RCritAcidTest")],
    [8], [*S*], [88], [C-Neg], [W8], [Kato rsw Defect Dichotomy & Hasse–Schmidt Verdict], [#raw("W8Sigma3WildDefect")],
    [9], [*S*], [88], [C-Pos], [W7], [Disjoint-Ball Compression & Two-Sided Σ\_3(1,1)], [#raw("W7Sigma3Abhyankar")],
    [10], [*S*], [87], [A], [W8], [RCritUnperf FO Separation & RCrit ≇ R1], [#raw("W8R1NonAPF")],
    [11], [*S*], [86], [C-Pos], [W9], [3-Way Popescu Existential Equivalence], [#raw("W9NonBirationalUnwind")],
    [12], [*S*], [85], [C-Neg], [W7], [Odd-p vs. Char-2 Global Hyperquadric Dichotomy], [#raw("W7ImperfectBilinear")],
    [13], [*A*], [84], [C-Pos], [W6], [Uniform O\_v-Def, d = 1 LU & Krasner Σ\_3 Barrier], [#raw("PosLUBarrier")],
    [14], [*A*], [84], [B], [W9], [Tropical Complement & Smooth Curve Box W\_n], [#raw("W9PerfectWnGlobalBivar")],
    [15], [*A*], [83], [A], [W9], [Ultrapower Spine Collapse & Double Annihilator], [#raw("W9RCritAcidTest")],
    [16], [*A*], [82], [C-Pos], [W8], [Ind-Smooth Transfer vs. Singular CI No-Go], [#raw("W8PopescuSmoothInd")],
    [17], [*A*], [82], [C-Neg], [W9], [Mixed-Rank (W-Disj) Rigidity vs. Berkovich Break], [#raw("W8Sigma3WildDefect")],
    [18], [*A*], [81], [B], [W9], [Global Elliptic & Cubic Curve W\_n Theorems], [#raw("W9PerfectWnGlobalBivar")],
    [19], [*A*], [80], [B], [W9], [Perfection Boundary on Bad-Reduction Elliptic], [#raw("W9PerfectWnGlobalBivar")],
    [20], [*A*], [80], [A], [W7], [Non-Model-Completeness & Phi\_N Incompleteness], [#raw("W7R1Completeness")],
    [21], [*A*], [79], [B], [W6], [Zero-Gap Heisenberg Dichotomy & 2-Curve Surj.], [#raw("PosHeisLII")],
    [22], [*A*], [79], [C-Pos], [W9], [Absolute K\_0-Unwinding & Étalé AS Towers], [#raw("W9NonBirationalUnwind")],
    [23], [*A*], [78], [A], [W6], [Nottingham Group G\_N & 3-Way R\_1 Separation], [#raw("R1AntiHahn")],
    [24], [*A*], [77], [C-Neg], [W9], [A\_5 Pro-Solvable Transfer & Solvability Boundary], [#raw("W8Sigma3WildDefect")],
    [25], [*A*], [76], [C-Pos], [W7], [All-d Abhyankar & Cartier-Depth-2 Transfer], [#raw("W7Sigma3Abhyankar")],
    [26], [*A*], [75], [C-Neg], [W9], [Defect CI Collapse & ∃\_2 Canonical Witness Chasm], [#raw("W9DefectCISeparator")],
    [27], [*A*], [74], [C-Neg], [W9], [Genus-≥ 1 Superelliptic Σ\_3(1,2) & Normic Conic], [#raw("W9DefectCISeparator")],
    [28], [*A*], [73], [C-Neg], [W6], [k = 3 S\_4 Transition & Depth-D UT\_{D+1} Kill], [#raw("KillHeisCollision")],
    [29], [*B*], [71], [A], [W9], [RCrit acl(∅)=F\_p, CritStep2 & Σ\_2 Bridge], [#raw("W9RCritAcidTest")],
    [30], [*B*], [71], [B], [W3], [Coupled W\_2 Cosets & B. H. Neumann Lemma], [#raw("PerfectWittLengthTwo")],
    [31], [*B*], [70], [B], [W9], [Global 2-Var Graphs, Insep. Lines & Arrangements], [#raw("W9PerfectWnGlobalBivar")],
    [32], [*B*], [69], [A], [W4], [R\_1 Heisenberg IP, TP\_2 & Depth-3 Washout], [#raw("HeisenbergPerfectR1")],
    [33], [*B*], [69], [C-Pos], [W8], [Moore-Gram Valuation Excess Closed Form], [#raw("W8PopescuSmoothInd")],
    [34], [*B*], [68], [C-Pos], [W3], [Ferocious Coarsening & REL Counterexample], [#raw("FerociousAKE")],
    [35], [*B*], [68], [B], [W1], [Coupled W\_1 Affine Image vs. Imperfect F\_3], [#raw("CoupledArtinSchreier")],
    [36], [*B*], [67], [B], [W8], [Pole-Heisenberg Threshold & Multi-Coset Break], [#raw("W7PerfectGlobal")],
    [37], [*B*], [66], [C-Neg], [W4], [Rank-2 Drinfeld Ore Factorization Kill], [#raw("DrinfeldRankTwo")],
    [38], [*B*], [65], [A], [W3], [Hasse–Arf Floor & Degree-4 Moore Wall], [#raw("PerfectoidCoarsening")],
    [39], [*B*], [64], [C-Neg], [W4], [Two-Scale Decoupling Hierarchy (W\_1, W\_2, Heis)], [#raw("MovingMultiplierAS")],
    [40], [*B*], [63], [C-Neg], [W2], [Tate Curve Descent Kill & 1-Line ∃-Val Def], [#raw("TateDescentN2")],
  )
]

#pagebreak()

= Tier S — Landmark Publishable Theorems (85–100)

#thm-card(
  "#1",
  "S",
  95,
  [Constructive Hahn-Series Refutation of Unconditional Relative Ind-Smoothness Over Non-Defectless Bases],
  [Frontier C Pos · d ≥ 4 LU / Unwinding],
  9,
  [Constructive Refutation],
  [Pub 24/25 · Unc 20/20 · Surp 20/20 · Depth 17/20 · Imp 14/15],
  $ forall p >= 2, forall K_0 (op("char") K_0 = p), exists V_K subset V' subset op("Hahn")(bb(Z)[1\/p], K_0) "immediate pure trans. trdeg " 1: \
  exists.not V_K "-hom " A -> cal(O)_(L,w_L) "into any Henselian dense overfield." $,
  [In positive characteristic, can every immediate valuation extension of transcendence degree 1 be written as a filtered union of smooth subalgebras over its base valuation ring? We construct an explicit Hahn-series counterexample over K = K₀(ε^{1/p^∞}) showing the answer is NO when the base is non-defectless: no finitely generated V\_K-subalgebra containing the defect element lifts to any Henselian dense overfield, contrasting sharply with smooth algebras.],
  [Directly sharpens Popescu's recent Néron–Desingularization program (arXiv:2206.00472, 2507.06743) in positive characteristic by exhibiting a concrete, machine-verified trdeg-1 immediate counterexample where relative ind-smoothness over a non-defectless valuation ring fails completely.],
  [Inside HahnSeries (ZInvPSubring p) K₀, set K = K₀(ε^{1/p^∞}) and adjoin u = z − η where z satisfies the Kuhlmann Artin–Schreier defect equation z^p − z = ε^{-1} and η is a Liouville-gap series transcendental over K. The extension K(u)/K is pure transcendental and immediate, yet any V\_K-hom from a subalgebra containing {y, X₁} into a Henselian dense overfield forces an Artin–Schreier root of ε^{-1}, contradicting Kuhlmann defect non-solvability.],
  [Unconditional in Lean for every prime p ≥ 2 and every characteristic-p field K₀; refutes relative ind-smoothness over non-defectless V\_K, while leaving open absolute ind-smoothness over the regular ground field K₀.],
  [#raw("W9NonBirationalUnwind.popescu_relative_indSmooth_refutation") (L3891), #raw("W9NonBirationalUnwind.popescu_trans_immediate") (L3824), #raw("W9NonBirationalUnwind.uPopescu_transcendental_over_kuhlmannBase") (L3726), #raw("W9NonBirationalUnwind.standard_smooth_relDimOne_lifts_to_henselian") (L2519)],
  "theorem popescu_relative_indSmooth_refutation\n    (K₀ : Type*) [Field K₀] (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p] :\n    let wK := (hahnZInvPVal K₀ p).comap (kuhlmannBase K₀ p).val.toRingHom\n    let wT := (hahnZInvPVal K₀ p).comap (popescuTransField K₀ p).val.toRingHom\n    let cK : kuhlmannBase K₀ p := ⟨epsRootHahn K₀ p 1, IntermediateField.subset_adjoin K₀ _ ⟨1, rfl⟩⟩\n    have hcK_lt : wK cK < 1 := by\n      change hahnZInvPVal K₀ p (epsRootHahn K₀ p 1) < 1\n      rw [hahnZInvPVal_lt_one_iff]\n      right; rw [epsRootHahn, HahnSeries.order_single one_ne_zero]; exact zInvPRoot_pos p 1\n    letI : Algebra (ValRing wK) (ValRing wT) :=\n      RingHom.toAlgebra\n        { toFun := fun v => ⟨algebraMap (kuhlmannBase K₀ p) (popescuTransField K₀ p) v.1, v.2⟩\n          map_one' := Subtype.ext (map_one _)\n          map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _)\n          map_zero' := Subtype.ext (map_zero _)\n          map_add' := fun _ _ => Subtype.ext (map_add _ _ _) }\n    ∃ y X₁ : ValRing wT,\n      y ^ p - algebraMap (ValRing wK) (ValRing wT) (⟨cK, hcK_lt.le⟩ ^ (p - 1)) * y - 1 =\n    -- ...",
)

#thm-card(
  "#2",
  "S",
  94,
  [Complete Global 1-Variable General Rational All-Length Artin–Schreier–Witt W\_n Classification],
  [Frontier B · Perfect L / Wₙ],
  9,
  [Unconditional Lean],
  [Pub 24/25 · Unc 19/20 · Surp 18/20 · Depth 20/20 · Imp 13/15],
  $ forall p >= 2, n >= 1, G in L[X], W in W_n (L[X]_G)^m: \
  op("im")_(℘ _n)(W bar.v_D) = union.big _(k=1)^(N) (a_k + V_k^(perp)) subset.eq (W_n (L)\/ ℘ _n W_n (L))^m. $,
  [Evaluate any tuple of length-n Witt vectors of rational functions f(X)/g(X) on any pole-free domain of a perfect Henselian valued field of characteristic p. Even when denominators fail to split over the field and Witt carries couple all n layers nonlinearly, the joint Artin–Schreier–Witt image is ALWAYS a finite union of affine Z/p^nZ-cosets — proving total global tameness in one variable.],
  [A complete structural theorem in non-Archimedean Berkovich geometry and Artin–Schreier–Witt cohomology over perfect valued fields (covering finite and infinite residue fields satisfying hFinRes\_E, with zero hNotTriv assumption), directly answering Mariana Vicaría's positive-track mirror question in full 1-variable rational generality.],
  [Pass to a finite perfect splitting extension E/L of G, decompose the Berkovich projective line into finitely many pole balls, open annuli, and vertex spheres, lift both open-annulus M = max(M₁, M₂) Laurent cancellation and vertex-sphere Gauss-residue rigidity to all n ≥ 1 via inductive V-shift Witt layer peeling, and descend from E to L via zero-Galois finite-index Witt descent.],
  [Unconditional in Lean for all primes p ≥ 2, all Witt lengths n ≥ 1, split or non-split G ∈ L\[X\], and arbitrary pole-free-ball-invariant domains D (including arbitrary balls and annuli); requires a finite perfect splitting extension (E, v\_E) with hFinRes\_E.],
  [#raw("W9PerfectWnGlobalBivar.rat1_general_global_finite_union_cosets_Wn") (L3474), #raw("W9PerfectWnGlobalBivar.rat1_annulus_collapsed_offset_Wn") (L1035), #raw("W9PerfectWnGlobalBivar.rat1_vertex_sphere_collapsed_Wn") (L3323), #raw("W9PerfectWnGlobalBivar.rat1_poly_frac_global_finite_union_cosets_Wn") (L3938), #raw("W9PerfectWnGlobalBivar.rat1_poly_frac_ball_annulus_finite_union_cosets_Wn") (L3997)],
  "theorem rat1_general_global_finite_union_cosets_Wn\n    [PerfectRing L p] [PerfectRing E p] [FiniteDimensional L E]\n    (hv_ext : ∀ x : L, vE (algebraMap L E x) = v x)\n    (hHensel : ∀ u : L, v u < 1 → InWP p u)\n    (hHensel_E : ∀ u : E, vE u < 1 → InWP p u)\n    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)\n    (hFinRes_E : ∃ S : Finset E, ∀ u : E, HasValGe vE u 0 → ∃ s ∈ S, ASEq p u s)\n    {r n m : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) {G : Polynomial L}\n    {aG : E} (haG : aG ≠ 0) {α : Fin r → E} (hα_inj : Function.Injective α) {e : Fin r → ℕ}\n    (he_pos : ∀ j : Fin r, 1 ≤ e j)\n    (hG_split : G.map (algebraMap L E) = Polynomial.C aG * ∏ j : Fin r, (Polynomial.X - Polynomial.C (α j)) ^ e j)\n    (W : Fin m → Wn p n (Localization.Away G))\n    (D : Set L)\n    (hD_poleFree : ∀ x ∈ D, G.eval x ≠ 0)\n    (hD_ball : ∀ x₀ ∈ D, ∀ x : L, HasValGt v (x - x₀) (poleRadius (L := L) vE hr α x₀) → x ∈ D) :\n    ∃ (N : ℕ) (S : Fin N → Submodule (ZMod (p ^ n)) (Fin m → ZMod (p ^ n)))\n      (a : Fin N → Fin m → Wn p n L),\n      ∀ ξ : Fin m → Wn p n L,\n    -- ...",
)

#thm-card(
  "#3",
  "S",
  93,
  [APF Truncation-Ring Collapse: R\_half ≅ R\_1 and R(L^{elem-p}) ≅ R\_1 Literally as Rings],
  [Frontier A · Tilting / R₁],
  7,
  [Parametric Lean + Paper],
  [Pub 24/25 · Unc 17/20 · Surp 20/20 · Depth 18/20 · Imp 14/15],
  $ "APF gap " (p-1)c_K + p >= (1+ epsilon.alt )p^K \
  ==> R_(upright("tower")) arrow.r^(tilde.op) R_1 "as rings" ; \
  "in particular " R_(upright("half")) tilde.equiv R_1 tilde.equiv R(L^(upright("elem") "-" p)). $,
  [Why did twenty consecutive first-order invariants fail to distinguish the truncated perfectoid ring R\_1 from the much larger wild Artin–Schreier tower ring R\_half? Because any arithmetically profinite (APF) tower with a positive Herbrand conductor gap collapses via Teichmüller uniformizer limits to a literal ring isomorphism with R\_1 — isolating non-APF towers like M\_crit as the sole genuine testbed.],
  [Reveals an unexpected equal-characteristic Fontaine–Wintenberger rigidity theorem for truncated perfectoid rings: adjoining infinitely many wild extensions with growing Herbrand breaks changes neither the isometry class of the completed perfectoid field nor its t-truncation ring.],
  [Formalize the abstract APFTowerRing axioms encoding the Fontaine–Wintenberger norm-field uniformizer compatibility, construct the explicit bijection to R1Quot p via p-adic digit matching on truncated layers, and verify the exact Herbrand conductor formulas showing M\_half and M\_{AS,all} satisfy the APF gap for all primes p ≥ 2.],
  [The abstract isomorphism apfTowerRingEquiv and all Herbrand conductor bounds are unconditionally Lean-verified for all primes p ≥ 2; the Kähler-different verification that M\_half / L^{elem-p} instantiate APFTowerRing is a paper proof in Wave 7 REPORT.md §1.3.],
  [#raw("W7R1Completeness.apfTowerRingEquiv") (L818), #raw("W7R1Completeness.herbrand_Mhalf_apf_gap") (L1034), #raw("W7R1Completeness.herbrand_MASall_apf_gap") (L1071), #raw("W7R1Completeness.herbrand_all_prime_elem_p_gap") (L1086)],
  "/-- **TARGET 1A — FLAGSHIP THEOREM 1.1 (Equal-Characteristic APF Truncation-Ring Collapse):**\nFor EVERY prime $p \\ge 2$ and EVERY APF tower ring `T : APFTowerRing p R`, the canonical map\n`T.toRingHom : R1Quot p →+* R` is a **BIJECTIVE RING ISOMORPHISM** `R1Quot p ≃+* R`!\nIn particular, EVERY strictly APF wild $p$-tower over $\\mathbb{F}_p((t))$ with residue field\n$\\mathbb{F}_p$ (including $R_{\\mathrm{half}}$ and $R(L^{\\mathrm{elem}\\text{-}p})$!) collapses\nliterally to $R_1$ as a ring! -/\ndef apfTowerRingEquiv {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]\n    (T : APFTowerRing p R) : R1Quot p ≃+* R := by",
)

#thm-card(
  "#4",
  "S",
  92,
  [Exact Coupled All-Length Artin–Schreier–Witt W\_n Coset Theorem & Multivariable Polydisk / Laurent Classification],
  [Frontier B · Perfect L / Wₙ],
  8,
  [Unconditional Lean],
  [Pub 23/25 · Unc 20/20 · Surp 17/20 · Depth 19/20 · Imp 13/15],
  $ op("im")_(℘ _n)(W bar.v_(B^(circle.small)(x_0, rho ))) = a_0 + V_(upright("coll"))^(perp) subset.eq (W_n (L)\/ ℘ _n W_n (L))^m, quad op("im")_(℘ _n)(W_(upright("Laur")) bar.v_D) = union.big _(k=1)^N (a_k + V_k^(perp)). $,
  [Over any perfect rank-1 Henselian valued field of characteristic p, the joint image of any tuple of length-n Witt vectors of multivariable polynomials on an open polydisk is a single exact affine Z/p^nZ-coset (zero carry tracking needed!), and for multivariable Laurent polynomials on any valuation-invariant torus domain it is always a finite union of affine cosets.],
  [Provides a clean, carry-free structural theory of arbitrary-length Artin–Schreier–Witt equations over perfect valued fields, unifying 1-variable polynomials, multivariable polydisks, global L^k, and multivariable Laurent tori across all primes p ≥ 2 and all n ≥ 1.],
  [Bypass explicit Witt carry polynomials entirely via subring functoriality of truncated Witt vectors, Smith Normal Form over Z/p^nZ, injective monomial-curve weight scaling to reduce k variables to 1 variable on polydisks, and derivative-free clearing-denominators shifts + finite-index stabilization on Laurent shells.],
  [100% unconditional in Lean for all primes p ≥ 2, all Witt lengths n ≥ 1, and all dimensions k ≥ 1; Laurent finite-union theorem assumes finite residue Artin–Schreier quotient hFinRes.],
  [#raw("PerfectWittAllLength.exact_coupled_Wn_image") (L3841), #raw("PosHeisLII.exact_multivar_Wn_polydisk_image") (L8504), #raw("W8PerfectRationalWn.mvLaurent_valuation_domain_finite_union_cosets_Wn") (L1339), #raw("W7PerfectGlobal.exact_multivar_Wn_global_image") (L420), #raw("PerfectWittAllLength.exact_coupled_Wn_mixed_boolean_iff") (L4638)],
  "/-- **MAIN THEOREM (`exact_coupled_Wn_image` — All-Length Survival of Coupled `W_n` Coset Image):**\nOver ANY perfect rank-1 valued field `(L, v)` of characteristic `p` with `𝔪_L ⊆ ℘_1(L)` and\nnontrivial valuation (covering both `𝔽_q((t))^perf` and `\\widehat{𝔽_q((t))^perf}`), for EVERY\nWitt length `n ≥ 1`, the joint image of `m` arbitrary coupled polynomial length-`n` Witt rows\n`W_1(x), ..., W_m(x) ∈ W_n(L[X])` on an open ball `B°(x₀, r)` in `(W_n(L) / ℘_n(W_n(L)))^m` is\n**EXACTLY** the `ℤ/p^nℤ`-submodule coset cut out by `wnCollapsedSubmodule v p (shift W x₀) r`! -/\ntheorem exact_coupled_Wn_image\n    (hHensel : ∀ u : L, v u < 1 → InWP p u)\n    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)\n    {n m : ℕ} (hn : 1 ≤ n)\n    (W : Fin m → Wn p n (Polynomial L)) (x₀ : L) (r : ℝ) (ξ : Fin m → Wn p n L) :\n    (∃ x : L, HasValGt v (x - x₀) r ∧ ∀ i : Fin m, WnEq p n (wnEval p (W i) x) (ξ i)) ↔\n    (∀ c ∈ wnCollapsedSubmodule v p (fun i => wnShift p (W i) x₀) r,\n      WnEq p n (wnLinComb p (fun i => wnEval p (W i) x₀) c) (wnLinComb p ξ c)) := by",
)

#thm-card(
  "#5",
  "S",
  91,
  [Sharp Pure-Rational Zero-Equality IP, Plane-Curve 1-Step W\_1 IP, & Exact TP\_2 Dichotomy Over Perfect L],
  [Frontier B · Perfect L / Wₙ],
  8,
  [Constructive Refutation],
  [Pub 24/25 · Unc 20/20 · Surp 20/20 · Depth 14/20 · Imp 13/15],
  $ ((x-y)^(-1) in ℘ (L)) "and" ( exists y, y^p - a^(p-1)y = a^(p+1) and b y in ℘ (L)) "have " upright("IP") <==> L != ℘ (L); \
  (x y - d in ℘ (L)) "has " upright("TP")_2 <==> [L: ℘ (L)] = oo . $,
  [While every fixed-denominator rational W\_n system is tame (a finite union of affine cosets), allowing a pole to move with a parameter immediately shatters arbitrary finite sets: even the single parameter-free rational atom (x − y)^{-1} ∈ ℘(L), or a single existential quantifier on a nodal curve with one W\_1 atom, has the Independence Property (IP) whenever L ≠ ℘(L), and TP\_2 holds iff \[L : ℘(L)\] = ∞.],
  [Pinpoints the exact model-theoretic NIP/IP and NTP\_2/TP\_2 phase transition in characteristic-p valued fields (complementing Kaplan–Scanlon–Wagner 2011), showing IP arises with zero field-equality atoms and separating F\_p((t))^{perf} from Hahn fields via TP\_2.],
  [For any subset S ⊆ Fin n, choose exponentially separated valuation scales using a non-Artin–Schreier witness α₀ ∉ ℘(L) and construct explicit parameters whose pairwise differences isolate α₀ precisely on indices in S while pushing all other terms into 𝔪\_L ⊆ ℘(L) (for TP\_2, use infinitely many F\_p-independent non-℘ witnesses, and conversely apply Pigeonhole when \[L : ℘(L)\] \< ∞).],
  [100% unconditional in Lean for all primes p ≥ 2 over any rank-1 char-p Henselian valued field (perfect or imperfect) with nontrivial valuation.],
  [#raw("W8PerfectRationalWn.translation_inv_W1_IP_shattering") (L8838), #raw("W8PerfectRationalWn.pure_rational_1var_W1_IP_no_equality") (L9165), #raw("W7PerfectGlobal.plane_curve_single_W1_IP_shattering") (L5462), #raw("W7PerfectGlobal.minimal_bilinear_W1_IP_shattering") (L5250), #raw("W7PerfectGlobal.minimal_bilinear_W1_TP2_array") (L5606), #raw("W7PerfectGlobal.finite_wp_blocks_bilinear_TP2") (L5661)],
  "/-- **THEOREM 5D (Sharp Pure-Rational `IP` Boundary #1 — Parameter-Free Translation-Inversion Atom):**\nOver EVERY perfect rank-1 valued field `(L, v)` of characteristic `p ≥ 2` (arbitrary residue field!)\nwith `hHensel`, `hNontriv`, and `∃ α₀, ¬ InWP p α₀`, the SINGLE parameter-free pure-rational atom\n$$\\psi(x; y) \\;\\equiv\\; (x \\ne y \\;\\land\\; (x - y)^{-1} \\in \\wp(L))$$\nhas the **Independence Property (`IP`)** — shattering EVERY finite set `Fin n` (`n : ℕ`)!\nContrast with Theorem 4D: fixing the poles gives a finite union of affine cosets (zero IP),\nwhereas letting a single pole vary as a parameter `x` immediately births full `IP`! -/\ntheorem translation_inv_W1_IP_shattering [PerfectRing L p]\n    (hHensel : ∀ u : L, v u < 1 → InWP p u)\n    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)\n    (hNotTriv : ∃ α₀ : L, ¬ InWP p α₀)\n    (n : ℕ) :\n    ∃ a : Fin n → L, ∀ S : Finset (Fin n), ∃ y : L,\n      ∀ i : Fin n, y ≠ a i ∧ (InWP p (y - a i)⁻¹ ↔ i ∈ S) := by",
)

#thm-card(
  "#6",
  "S",
  90,
  [Exact Dimension-4 Composite-Rank Cohen Engine, E\_0/K\_1 Inseparability Trap, & Temkin p-Alteration Pushforward],
  [Frontier C Pos · d ≥ 4 LU / Unwinding],
  8,
  [Parametric Lean + Paper],
  [Pub 22/25 · Unc 17/20 · Surp 18/20 · Depth 19/20 · Imp 14/15],
  $ op("trdeg")_(K_0) F = 4, op("rk")(w_F) >= 2 ==> F arrow.r.hook _(cal(L)_(upright("val"))(t)) H^*; \
  "residual " d=4 " wall" = {op("rk")=1, op("rat.rk") in {1,2,3} " non-Abhyankar" }. $,
  [In characteristic p, existential transfer between F\_p(t)^h and F\_p((t)) is open starting at transcendence degree 4 due to the 60-year Local Uniformization wall. We expose an algebraic inseparability trap in naive composite-rank lifting, bypass it with a diamond-free K\_0-algebra Cohen engine that transfers ALL composite-rank 4-folds, prove non-vacuity of the remaining rank-1 wall, and establish an all-dimension Temkin p-alteration pushforward.],
  [Carves out every composite-rank 4-fold and every residue-preserving Temkin p-alteration (in all dimensions d ≥ 1) from the classic positive-characteristic local uniformization bottleneck, while exposing a subtle inseparability pitfall in coarsening arguments.],
  [Prove \[k\_{w\_1} : k\_{w\_1}^p\] = p with basis {1, t̄₀, …, t̄₀^{p-1}}, showing k\_{w\_1}/K\_1 is provably inseparable; bypass separability via diamond-free iterated Laurent fields IterLaurent K\_0 n and Pop largeness to chain two-step Cohen embeddings across composite ranks, and construct explicit Archimedean subgroups Z + √2 Z and Z + √2 Z + √3 Z proving non-vacuity of the rank-1 residual wall.],
  [The E\_0/K\_1 inseparability proof, Cohen composition engine, rank-1 group constructions, and assumption-parametric transfer wrappers are unconditionally Lean-verified; instantiating d ≤ 3 Cossart–Piltant / Temkin smooth p-alterations uses cited literature as explicit hypotheses.],
  [#raw("W8Dim4WallReduction.composite_rank_dim4_cohen_Lval_transfer") (L1418), #raw("W8Dim4WallReduction.dim4_exact_residual_wall_taxonomy") (L1720), #raw("W8Dim4WallReduction.coarsening_residue_inseparable_over_K1") (L566), #raw("W8Dim4WallReduction.temkin_pAlteration_cohen_Lval_transfer") (L1804), #raw("W8Dim4WallReduction.exists_rankOne_group_ratRk_two_and_three") (L1640)],
  "theorem composite_rank_dim4_cohen_Lval_transfer\n    {K₀ M : Type u} [Field K₀] [Field M] [Algebra K₀ M]\n    {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]\n    {ΓM : Type w} [LinearOrderedCommGroupWithZero ΓM]\n    {Γ₁ : Type v} [LinearOrderedCommGroupWithZero Γ₁]\n    (v₀ : Valuation K₀ Γ₀) [HenselianLocalRing (ValRing v₀)]\n    (vM : Valuation M ΓM) [HenselianLocalRing (ValRing vM)]\n    (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p] [CharP M p]\n    {t₀ : K₀}\n    (ht₀_ne : v₀ t₀ ≠ 0) (ht₀_lt : v₀ t₀ < 1)\n    (ht₀_max : ∀ a : K₀, v₀ a < 1 → v₀ a ≤ v₀ t₀)\n    (htM_ne : vM (algebraMap K₀ M t₀) ≠ 0)\n    (htM_lt : vM (algebraMap K₀ M t₀) < 1)\n    (htM_max : ∀ a : M, vM a < 1 → vM a ≤ vM (algebraMap K₀ M t₀))\n    (hM_max_grp : ∀ γ : ValGroup ΓM, γ < 1 → γ ≤ Units.mk0 (vM (algebraMap K₀ M t₀)) htM_ne)\n    (w₁ : Valuation M Γ₁)\n    (hcoarsen : IsCoarseningOf w₁ (stdCoarsen vM htM_ne (Units.val_lt_val.mp htM_lt) hM_max_grp))\n    (hLargeK₀ : IsLargeField K₀)\n    -- ...",
)

#thm-card(
  "#7",
  "S",
  89,
  [Total Collapse of Linear, Frobenius-Moore, & Finite-Layer Separators in Non-APF RCrit p (All Primes p ≥ 2)],
  [Frontier A · Tilting / R₁],
  9,
  [Unconditional Lean],
  [Pub 22/25 · Unc 20/20 · Surp 18/20 · Depth 17/20 · Imp 12/15],
  $ ker (R_1\/H -> upright("RCrit")_p\/H) = bb(F)_p dot.c [1] \
  ==> upright("RCrit")_p models Phi _N and Theta _(upright("AS")) and Theta _(upright("Frob"))(f) ( forall N >= 1, forall f " irred." , deg f >= 2) and upright("QE")(cal(L)_(upright("wild"))^(upright("lin"))). $,
  [Passing to the perfected non-APF critical Artin–Schreier tower ring RCrit p splits the critical equation z^p − t^{1-1/p}z = 1, yet we prove it kills NOTHING ELSE in R\_1/H: the kernel is strictly 1-dimensional (F\_p·\[1\]). Consequently, every finite-layer Phi\_N, binary Theta\_AS, every degree-p^d irreducible Frobenius-Moore sentence Theta\_Frob, AND global linear L\_wild quantifier elimination all hold identically in RCrit p and R\_1 for every prime p ≥ 2.],
  [Demonstrates an extraordinary algebraic rigidity phenomenon in equal-characteristic wild ramification: splitting a critical non-APF Artin–Schreier tower leaves every linear, finite-layer, and irreducible Frobenius-Moore first-order invariant completely intact across all primes.],
  [Establish the all-prime, all-N Pascal cancellation identity asExtIter p K (t^{1/p^N}) \* pascalPN p N K = t^{1/p^N}, extract exact dominant Artin–Schreier telescoping rays proving the 1-dim kernel, evaluate an AdjoinRoot(f)-valued ray functional where (1 − ω^{-1})^K ≠ 0 to preserve every irreducible Frobenius-Moore sentence, and push one stage forward to kill the scalar kernel and recover verbatim global linear L\_wild QE.],
  [100% unconditional in Lean for every prime p ≥ 2, every N ≥ 1, and every irreducible f ∈ F\_p\[X\] of degree ≥ 2; full first-order elementary equivalence RCrit p ≡? R1Quot p remains open (narrowed to nonlinear coupled wild-inertia Sigma\_2/Pi\_2 pullback).],
  [#raw("W9RCritAcidTest.rcrit_AS_kernel_iff") (L990), #raw("W9RCritAcidTest.RCrit_satisfies_PhiN") (L1565), #raw("W9RCritAcidTest.RCrit_satisfies_ThetaAS") (L1888), #raw("W9RCritAcidTest.RCrit_satisfies_ThetaFrob") (L2006), #raw("W9RCritAcidTest.RCrit_Lwild_linear_QE_global") (L2619)],
  "/-- **HEADLINE THEOREM 2 (All-Prime Exact 1-Dimensional Artin–Schreier Kernel Theorem):**\nFor EVERY prime $p \\ge 2$ and EVERY $c \\in \\mathrm{R1Quot}\\,p$, the critical Artin–Schreier\nequation $z^p - \\mathrm{toRCrit}\\,p\\,0\\,(\\beta) \\cdot z = \\mathrm{toRCrit}\\,p\\,0\\,c$ is\nsolvable in `RCrit p` **IF AND ONLY IF** $c \\in H(\\beta) + \\mathbb{F}_p \\cdot 1$ in `R1Quot p`! -/\ntheorem rcrit_AS_kernel_iff (p : ℕ) [Fact p.Prime] (c : R1Quot p) :\n    (∃ z : RCrit p, z ^ p - toRCrit p 0 (betaR1 p) * z = toRCrit p 0 c) ↔\n    ∃ lam : ZMod p, InH p (c - mkScalar p lam) := by",
)

#thm-card(
  "#8",
  "S",
  88,
  [Kato Logarithmic Refined Swan Conductor Defect-Zero Dichotomy & Hasse–Schmidt ∂^{\[p^k\]} Verdict],
  [Frontier C Neg · Σ₃ / Wild Defect],
  8,
  [Unconditional Lean],
  [Pub 23/25 · Unc 19/20 · Surp 18/20 · Depth 16/20 · Imp 12/15],
  $ upright("rsw")_(log)(a) != 0 ==> "defectless " (e=p or f=p " ferocious" ); \
  "Kuhlmann defect" ==> upright("rsw")_(log) = 0; \
  partial ^([p^k])(x^(p^(k+1))) = 0. $,
  [Can higher Hasse–Schmidt derivations or Kato's logarithmic refined Swan conductor detect wild valuation defect? We prove both a sharp positive and negative verdict: nonzero logarithmic rsw forces the Artin–Schreier extension to be minimal and completely defectless (either ramified e = p or ferocious f = p), while vanishing identically on every Kuhlmann defect chain — and Hasse–Schmidt derivations vanish identically on ⋂ R^{p^k} while separating Wave 3's finite-level defect triple.],
  [Settles a natural cross-disciplinary question linking Kato's wild ramification theory and Kuhlmann's valuation defect theory: logarithmic rsw is an exact detector of defectlessness, proving that defect extensions live strictly in the rsw-blind kernel.],
  [Formalize iterative Hasse–Schmidt derivations via Lucas's theorem to prove ∂^{\[p^k\]}(x^p) = (∂^{\[p^{k-1}\]} x)^p and exact vanishing on p^∞-towers; define Kato's logarithmic rsw via leading pole differential non-vanishing and prove that non-vanishing implies irreducibility with either prime-to-p ramification or inseparable residue jump (zero defect).],
  [100% unconditional in Lean for all primes p ≥ 2; also formally proves via purely\_ramified\_hs\_exponential\_blowup that exponential Hasse–Schmidt blowup is neither necessary for defect nor sufficient for residue-field enlargement.],
  [#raw("W8Sigma3WildDefect.kato_log_rsw_nonzero_implies_as_minimal_and_defectless_dichotomy") (L3895), #raw("W8Sigma3WildDefect.kato_log_rsw_vanishes_of_as_reducible") (L3839), #raw("W8Sigma3WildDefect.hs_deriv_pow_prime_iff") (L3368), #raw("W8Sigma3WildDefect.hs_deriv_vanishes_on_pInf_tower") (L3424), #raw("W8Sigma3WildDefect.wave3_defect_triple_laurentSeries_separation") (L3680)],
  "/-- **Kato's Logarithmic `rsw` Non-Vanishing Forces AS-Minimality & Exact Defectless Dichotomy ($d = 1$):**\nUnder the same completely general hypotheses (`(F, w)` char-`p` valued field of ANY dimension $d \\ge 1$\nand ANY rank, `D : HasseSchmidtDeriv F` with `∀ z, w (D.d 1 z) ≤ w z`, and `1 < w a`):\nIf Kato's logarithmic refined Swan conductor is NONZERO (`w (D.d 1 a) = w a`), then:\n1. **`a` is strictly AS-minimal** ($\\forall u \\in F,\\; w(a) \\le w(a - (u^p - u))$), so NO Kuhlmann\n   defect reduction chain can exist;\n2. **`a ∉ ℘(F)`** ($\\forall u \\in F,\\; u^p - u \\neq a$), so $X^p - X - a$ is irreducible of degree $p$;\n3. **Exact Defectless Dichotomy ($d = 1$):**\n   - **Either $e = p$ (ramified, residue-preserving):** $w(a) \\notin \\Gamma_F^p$ ($\\forall b \\in F,\\; w(b)^p \\neq w(a)$),\n   - **Or $f = p$ (ferocious / inseparable residue jump, directly matching Pod 1 `#33`):**\n     $\\exists b \\in F^\\times,\\; w(b)^p = w(a)$ such that $c := a / b^p \\in \\mathcal{O}_w^\\times$\n     satisfies $\\forall d \\in \\mathcal{O}_w,\\; w(c - d^p) = 1$, i.e., $\\bar c \\notin k_w^p$. -/\ntheorem kato_log_rsw_nonzero_implies_as_minimal_and_defectless_dichotomy {F : Type*} [Field F]\n    {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]\n    (w : Valuation F Γ) (p : ℕ) [hp : Fact p.Prime] [CharP F p]\n    (D : HasseSchmidtDeriv F) (hlog : ∀ z : F, w (D.d 1 z) ≤ w z)\n    {a : F} (hwa : 1 < w a) (hrsw : w (D.d 1 a) = w a) :\n    (∀ u : F, w a ≤ w (a - (u ^ p - u))) ∧\n    -- ...",
)

#thm-card(
  "#9",
  "S",
  88,
  [Two-Sided Fixed-(1,1) Σ\_3 Saturation Equivalence via Valued-Field Disjoint-Ball Quantifier Compression],
  [Frontier C Pos · d ≥ 4 LU / Unwinding],
  7,
  [Unconditional Lean],
  [Pub 22/25 · Unc 20/20 · Surp 17/20 · Depth 16/20 · Imp 13/15],
  $ H equiv _(exists forall _1 exists _1)^(cal(L)_(upright("val"))(t)) K \
  <==> exists sigma : K arrow.r.hook H^*, sigma (K) prec _(forall _1 exists _1)^(cal(L)_(upright("val"))(t)) H^* quad ( "all chars " p >= 2). $,
  [Usually, testing existential-universal-existential (Σ\_3) transfer between valued fields requires unboundedly many universal variables because conjunctions grow the quantifier arity. We introduce Valued-Field Disjoint-Ball Quantifier Compression: using disjoint valuation balls, any finite conjunction of ∀\_1∃\_d formulas packs into a SINGLE ∀\_1∃\_d formula with zero arity growth — recovering an exact two-sided saturation equivalence at m = 1, d = 1!],
  [A crisp, purely model-theoretic theorem for valued fields of arbitrary characteristic that eliminates arity blowup in fixed-m ∀∃-types and gives an exact two-sided semantic characterization of Σ\_3(1,1) elementary equivalence.],
  [Partition the universal variable y across pairwise disjoint valuation neighborhoods of distinct field points (handling characteristic 2 cleanly without dividing by 2) to multiplex finitely many ∀\_1∃\_d formulas into one formula of identical arity, then run the standard compactness + ω₁-saturation diagram argument.],
  [100% unconditional in Lean across all characteristics (including p = 2) for any nontrivial valued fields with an existential embedding.],
  [#raw("W7Sigma3Abhyankar.forall_exists_conj_compress") (L888), #raw("W7Sigma3Abhyankar.sigma3_dimOne_equiv_iff_sigma_ae_elem") (L1180), #raw("W7Sigma3Abhyankar.sigma3_fixedM_anyD_equiv_iff_sigma_ae_upward") (L543)],
  "/-- **Valued-Field Disjoint-Ball Quantifier Compression (`m ≥ 1`, FIXED `m` AND FIXED `d`!):**\nIn EVERY valued field `(M, v, t)` with `0 < v(t) < 1` (zero Henselianity, zero characteristic\nassumption!), ANY finite list `l` of `ValQFFormula (r + (m + 1)) d` formulas compresses into a\n**SINGLE** `ValQFFormula (r + (m + 1)) d` formula `Φ` with **ZERO** increase in `m + 1` or `d`:\n$$\\Big(\\forall \\varphi \\in l,\\; \\forall \\bar y \\in M^{m+1},\\; \\exists \\bar x \\in M^d,\\; \\varphi(\\bar z, \\bar y, \\bar x)\\Big)\n  \\;\\Longleftrightarrow\\;\n  \\Big(\\forall \\bar y \\in M^{m+1},\\; \\exists \\bar x \\in M^d,\\; \\Phi(\\bar z, \\bar y, \\bar x)\\Big).$$ -/\ntheorem forall_exists_conj_compress {r m d : ℕ} (l : List (ValQFFormula (r + (m + 1)) d)) :\n    ∃ Φ : ValQFFormula (r + (m + 1)) d,\n      ∀ {M : Type u} [Field M] {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]\n        (v : Valuation M Γ₀) (t : M), v t ≠ 0 → v t < 1 →\n        ∀ z : Fin r → M,\n          (∀ φ ∈ l, ∀ y : Fin (m + 1) → M, ∃ x : Fin d → M, φ.eval v t (Fin.append z y) x) ↔\n          (∀ y : Fin (m + 1) → M, ∃ x : Fin d → M, Φ.eval v t (Fin.append z y) x) := by",
)

#thm-card(
  "#10",
  "S",
  87,
  [Unconditional All-Prime FO Separation of Unperfected RCritUnperf p vs. Perfected RCrit p Non-Isomorphism],
  [Frontier A · Tilting / R₁],
  8,
  [Unconditional Lean],
  [Pub 21/25 · Unc 20/20 · Surp 19/20 · Depth 15/20 · Imp 12/15],
  $ upright("RCritUnperf")_p equiv.not_(cal(L)_(upright("ring"))) R_1; \
  upright("RCrit")_p tilde.equiv.not_(upright("ring")) R_1 and upright("RCrit")_p prec.eq _(exists) R_1^(cal(U)) quad ( forall p >= 2). $,
  [Two versions of the critical non-APF tower ring behave completely differently: the unperfected direct limit RCritUnperf p is unconditionally separated from R\_1 by the simple first-order sentence ∀x ∃y, y^p = x (Frobenius fails at an exact minimal exponent 2p^{K-1} − 1), whereas its perfection RCrit p is NOT isomorphic to R\_1 as a ring (realizing a bi-infinite critical chain omitted by R\_1) yet embeds existentially closed into the ultrapower R\_1^U!],
  [Resolves the non-APF perfectoid truncation dichotomy across all primes p ≥ 2 and pins down RCrit p vs. R1Quot p as the sharp, non-isomorphic yet existentially closed acid test for completeness of Th(R\_1).],
  [For RCritUnperf p, track exact minimal non-p-divisible support exponent e\_K = 2p^{K-1} − 1 with coefficient (−1)^{K−2} ≠ 0 to refute surjectivity of x ↦ x^p in FirstOrder.Language.ring. For perfected RCrit p, show every element of R1Quot p has bounded backward critical chain length (omitting the ω-type realized by RCrit p), while building an explicit stagewise ring embedding RCrit p ↪ R1Ultra p that is existentially closed.],
  [100% unconditional in Lean for all primes p ≥ 2, using Mathlib's FirstOrder.Language.ring.Sentence for the formal FO separation of RCritUnperf p.],
  [#raw("W8R1NonAPF.RCritUnperf_separated_from_R1_and_RCrit") (L1508), #raw("W8R1NonAPF.RCritUnperf_not_frobenius_surjective") (L861), #raw("W8R1NonAPF.RCrit_not_ringEquiv_R1") (L2894), #raw("W8R1NonAPF.rcritToUltra_existentially_closed") (L1325), #raw("W8R1NonAPF.rcrit_pi2_criterion") (L1412)],
  "/-- **HEADLINE FIRST-ORDER SEPARATION (`RCritUnperf p ≢ R1Quot p` AND `RCritUnperf p ≢ RCrit p`, ALL Primes $p \\ge 2$):**\nIn pure `FirstOrder.Language.ring`, the $\\forall\\exists$ Frobenius-surjectivity sentence\n`frobSurjSentence p` ($\\forall x\\,\\exists y,\\, y^p = x$) holds in BOTH `R1Quot p` and `RCrit p`,\nyet FAILS in the unperfected non-APF tower `RCritUnperf p`! -/\ntheorem RCritUnperf_separated_from_R1_and_RCrit (p : ℕ) [Fact p.Prime]\n    [FirstOrder.Ring.CompatibleRing (R1Quot p)]\n    [FirstOrder.Ring.CompatibleRing (RCrit p)]\n    [FirstOrder.Ring.CompatibleRing (RCritUnperf p)] :\n    (R1Quot p ⊨ frobSurjSentence p) ∧\n    (RCrit p ⊨ frobSurjSentence p) ∧\n    ¬ (RCritUnperf p ⊨ frobSurjSentence p) := by",
)

#thm-card(
  "#11",
  "S",
  86,
  [Exact 3-Way Popescu Néron-Desingularization & Existential Transfer Equivalence],
  [Frontier C Pos · d ≥ 4 LU / Unwinding],
  9,
  [Unconditional Lean],
  [Pub 22/25 · Unc 20/20 · Surp 16/20 · Depth 15/20 · Imp 13/15],
  $ ( sigma (K_0) prec _(exists)^(cal(L)_(upright("val"))(t)) H^*) <==> (K_0 prec _(exists)^(cal(L)_(upright("ring"))) cal(O)_(H^*,w)) \
  <==> forall A <= _(upright("fg")) cal(O)_(H^*,w), A " locally factors through " K_0 ((T_1)) dots.c ((T_s)). $,
  [When does F\_p(t)^h (or any char-p valued field K\_0) embed existentially into a coarsened saturated model H\* in the full valuation language L\_val(t)? We prove an exact 3-way equivalence: L\_val(t)-existential closedness is literally equivalent to pure-ring existential closedness inside the valuation ring O\_{H\*,w}, and BOTH are equivalent to local factorization of every finitely generated K\_0-subalgebra through iterated Laurent series rings IterLaurent K\_0 s.],
  [Provides a clean, exact dictionary between positive-characteristic existential decidability / transfer and Popescu-style local desingularization into iterated Laurent rings, making clear that non-birational smoothing over K\_0 is both sufficient and necessary.],
  [Combine uniform division-free O\_v-definability (eliminating valuation atoms to integral ring equations), Pop largeness of K\_0 (specializing IterLaurent K\_0 s back to K\_0), and the realization of every ring-existential witness in O\_{H\*,w} as a 0-dimensional specialization when K\_0 ≺\_∃ O\_{H\*,w}.],
  [100% unconditional in Lean for all primes p ≥ 2 and all Henselian char-p ground fields K\_0 with uniformizer t.],
  [#raw("W9NonBirationalUnwind.sigma_ec_Lval_iff_ring_ec_iff_local_iterLaurent_factorizable") (L4255), #raw("W9NonBirationalUnwind.nonbirational_cohen_Lval_transfer") (L107), #raw("W9NonBirationalUnwind.nonbirational_overfield_indSmooth_Lval_transfer") (L141)],
  "theorem sigma_ec_Lval_iff_ring_ec_iff_local_iterLaurent_factorizable\n    {K₀ H : Type u} [Field K₀] [Field H] [Algebra K₀ H]\n    {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]\n    {ΓH : Type w} [LinearOrderedCommGroupWithZero ΓH]\n    {Γw : Type v} [LinearOrderedCommGroupWithZero Γw]\n    (v₀ : Valuation K₀ Γ₀) [HenselianLocalRing (ValRing v₀)]\n    (vH : Valuation H ΓH) [HenselianLocalRing (ValRing vH)]\n    (w : Valuation H Γw)\n    (htriv : ∀ c : K₀, c ≠ 0 → w (algebraMap K₀ H c) = 1)\n    (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p] [CharP H p]\n    {t₀ : K₀}\n    (ht₀_ne : v₀ t₀ ≠ 0) (ht₀_lt : v₀ t₀ < 1)\n    (ht₀_max : ∀ a : K₀, v₀ a < 1 → v₀ a ≤ v₀ t₀)\n    (htH_ne : vH (algebraMap K₀ H t₀) ≠ 0)\n    (htH_lt : vH (algebraMap K₀ H t₀) < 1)\n    (htH_max : ∀ a : H, vH a < 1 → vH a ≤ vH (algebraMap K₀ H t₀))\n    (hLargeK₀ : IsLargeField K₀)\n    (hLargeLaurent : ∀ (L : Type u) [Field L], IsLargeField (LaurentSeries L)) :\n    -- ...",
)

#thm-card(
  "#12",
  "S",
  85,
  [Global Imperfect Odd-p vs. Char-2 Bilinear Hyperquadric Dichotomy & Sharp Moving-Depth Washout],
  [Frontier C Neg · Σ₃ / Wild Defect],
  7,
  [Unconditional Lean],
  [Pub 21/25 · Unc 20/20 · Surp 20/20 · Depth 13/20 · Imp 11/15],
  $ "Odd " p >= 3: op("im")_(℘)(X, Y, t X Y)|_(K^2) " cuts out " c = a b; \
  p = 2: "collapses globally via " (t^(-6), t^(-3)+t^4). $,
  [On imperfect F\_p((t)), the simple Artin–Schreier triple (X, Y, t X Y) cuts out the non-affine bilinear hyperquadric c = a·b on the open polydisk m\_K^2 for every prime p — yet globally on all of K × K, characteristic 2 and odd primes split dramatically! For every odd prime p ≥ 3, c = a·b survives GLOBALLY on K × K, whereas at p = 2 it collapses completely via the explicit witness U = t^{-6}, V = t^{-3} + t^4; and under moving-depth scaling, hyperquadrics survive up to depth p (4 at p = 2) and wash out completely at p + 1 (5 at p = 2).],
  [A remarkably crisp characteristic-2 vs. odd-p phase transition in imperfect Laurent series fields, paired with the exact dual-number F\_p\[ε\]/(ε^2) polydisk law and sharp moving-depth washout thresholds.],
  [Analyze the p-adic valuation parity of polar cancellations in z\_1^p − z\_1 = X, z\_2^p − z\_2 = Y: for odd p, leading pole degrees of X Y cannot collide with t^{-1} mod p, forcing exact residue multiplication c = ab globally; at p = 2, even-exponent squares permit a direct resonance cancelling the cross-term. For moving depth d, exhibit exact ray cancellations once d ≥ p + 1 (d ≥ 5 for p = 2).],
  [100% unconditional in Lean across all primes p ≥ 2 for K = F\_p((t)), sharply contrasted in the same file with global surjectivity over perfect L.],
  [#raw("W7ImperfectBilinear.imperfect_odd_p_global_bilinear_hyperquadric") (L685), #raw("W7ImperfectBilinear.imperfect_char2_global_bilinear_collapse") (L858), #raw("W7ImperfectBilinear.imperfect_Fp_polydisk_bilinear_dual_numbers") (L265), #raw("W7ImperfectBilinear.moving_bilinear_washout_odd_p_ge_succ") (L1353), #raw("W7ImperfectBilinear.moving_bilinear_H_S4_S3_S2_indistinguishable") (L933)],
  "/-- **THEOREM 3A.2a (Global `K × K` Odd-Prime Bilinear Hyperquadric — Zero Ball Restriction!):**\nFor **EVERY odd prime `p ≥ 3`** and **EVERY `a b c : ZMod p`** with `a ≠ 0` and `b ≠ 0`,\neven over **ALL of `K × K`** (with zero valuation/polydisk restriction!), the pure-ring system\n`(U, V, t U V)` cuts out the exact bilinear hyperquadric `c = a * b` on `(a t⁻², b t⁻², c t⁻³)`:\n$$( \\exists U, V \\in \\mathbb{F}_p((t)),\\; U \\equiv a t^{-2} \\land V \\equiv b t^{-2} \\land t U V \\equiv c t^{-3} \\pmod{\\wp} ) \\iff c = a \\cdot b.$$\n(Note that at `p = 3`, `c t⁻³ ≡ c t⁻¹ mod ℘`; for `p ≥ 5`, `-3` is its own prime-to-`p` ray.) -/\ntheorem imperfect_odd_p_global_bilinear_hyperquadric (hp3 : 3 ≤ p)\n    {a b : ZMod p} (ha : a ≠ 0) (hb : b ≠ 0) (c : ZMod p) :\n    (∃ U V : K p,\n      ASEq p U (HahnSeries.single (-2) a) ∧\n      ASEq p V (HahnSeries.single (-2) b) ∧\n      ASEq p (HahnSeries.single 1 1 * (U * V)) (HahnSeries.single (-3) c)) ↔ c = a * b := by",
)

= Tier A — Major Standalone Theorems (72–84)

#thm-card(
  "#13",
  "A",
  84,
  [Uniform All-Prime Division-Free O\_v-Definability, Unconditional d = 1 LU Transfer, & Compactness–Krasner Σ\_3 Barrier],
  [Frontier C Pos · d ≥ 4 LU / Unwinding],
  6,
  [Unconditional Lean],
  [Pub 21/25 · Unc 20/20 · Surp 15/20 · Depth 16/20 · Imp 12/15],
  $ cal(O)_v " uniformly " exists "- and " forall "-def. " ( forall p >= 2); \
  H equiv _(exists forall _(d=1))^(cal(L)_(upright("val"))(t)) K; \
  "Krasner-open + compact " Sigma _3 " transfers unconditionally." $,
  [Establishes three foundational positive-track theorems inside Lean: a uniform, division-free, zero-case-split ∃ and ∀ ring definition of the valuation ring O\_v across ALL primes p ≥ 2; an unconditional d = 1 Local Uniformization & Pop-largeness existential transfer over imperfect char-p K\_0; and the Compactness–Krasner Barrier proving that NO Krasner-open existential formula over a compact quantifier domain can ever separate F\_p(t)^h from F\_p((t)) at Σ\_3.],
  [Forms the core Lean formalization backbone for positive-characteristic existential transfer and shows why any future Σ\_3 undecidability coding over F\_p((t)) MUST escape either compactness or Krasner openness.],
  [Use ℓ-th powers (ℓ = 3 for p = 2, ℓ = 2 for p \> 2) to define O\_v without division; formalize Frobenius-linear functionals + bivariate Newton–Hensel lifting to specialize 1-dimensional valuations into K\_0((T)) and pull back via Pop largeness; combine the topological tube lemma with density of H in K for the Compactness–Krasner barrier.],
  [All Lean theorems are 100% unconditional across all primes p ≥ 2; the extension to d = 2, 3 (Abhyankar/Lipman, Cossart–Piltant) is documented in the companion paper synthesis.],
  [#raw("PosLUBarrier.mem_valRing_iff_exists_and_forall_all_primes") (L449), #raw("PosLUBarrier.exists_forall_dimOne_transfer_Lval") (L4748), #raw("PosLUBarrier.compact_krasner_exists_forall_exists_transfer") (L4853), #raw("PosLUBarrier.exists_forall_equiv_iff_sigma_ec") (L1221), #raw("PosLUBarrier.finite_cartier_rank_collapses_to_coeffField") (L1571)],
  "/-- **All-Prime Packaged Uniform $\\exists$- and $\\forall$-Definability of $\\mathcal{O}_v$ (`valDefExp p`):**\nApplies simultaneously to EVERY prime $p \\ge 2$ ($\\ell = 2$ for $p > 2$, $\\ell = 3$ for $p = 2$). -/\ntheorem mem_valRing_iff_exists_and_forall_all_primes (v : Valuation K Γ₀)\n    [HenselianLocalRing (ValRing v)]\n    (p : ℕ) [hp : Fact p.Prime] [CharP K p]\n    {t : K} (ht_ne : v t ≠ 0) (ht_lt : v t < 1)\n    (ht_max : ∀ x : K, v x < 1 → v x ≤ v t) (x : K) :\n    (x ∈ ValRing v ↔ ∃ y : K, y ^ valDefExp p = 1 + t * x ^ valDefExp p) ∧\n    (x ∈ ValRing v ↔ ∀ z : K, z ^ valDefExp p ≠ (t * x) ^ valDefExp p + t) :=",
)

#thm-card(
  "#14",
  "A",
  84,
  [Universal k-Variable Tropical Complement & Arbitrary-Degree Residually Smooth Curve Box W\_n Engines],
  [Frontier B · Perfect L / Wₙ],
  9,
  [Unconditional Lean],
  [Pub 21/25 · Unc 19/20 · Surp 15/20 · Depth 18/20 · Imp 11/15],
  $ forall k, n >= 1, G in L[X_1, dots ,X_k]: \
  op("im")_(℘ _n)(W bar.v_(D_(upright("trop"))(G))) " finite union of cosets" ; \
  forall " smooth " G in cal(O)_L[X,Y]: \
  op("im")_(℘ _n)(W bar.v_(cal(O)_L^2 without V(G))) " finite union of cosets." $,
  [Extending 1-variable rational W\_n classification to higher dimensions requires two completely general engines: (1) on the open tropical complement of ANY polynomial G in k variables (arbitrary degree, smooth or singular), the joint W\_n-image is ALWAYS a finite union of affine Z/p^nZ-cosets (not even needing Henselianity beyond hHensel); and (2) via simplified Newton contraction, the same holds on the ENTIRE integral box O\_L^2 \\ {G = 0} for EVERY residually smooth 2-variable curve of arbitrary degree and genus!],
  [Provides reusable multivariate non-Archimedean tropical and Hensel-smooth straightening machinery for arbitrary-length Witt cohomology over perfect valued fields.],
  [For tropical complements, write G = c·X^q·(1 + Δ) with Δ strictly positive valuation on each monomial-dominance chamber and expand geometric series into Laurent approximants. For smooth curves on O\_L^2, cover by finitely many residue polydisks via hFinResidue, straighten smooth points via simplified Newton polynomials Y\_M(X, Z) with contraction val(Y\_M(x, G(x,y)) − y) ≥ (M+1)ε, and apply the abstract Laurent-approximable family W\_n engine.],
  [100% unconditional in Lean for all primes p ≥ 2, all n ≥ 1, and arbitrary degree/genus; Theorem 3B uses only hFinRes (no IsHenselianVal), while smooth integral box Theorem 3E uses IsHenselianVal v + hFinResidue.],
  [#raw("W9PerfectWnGlobalBivar.mvRat_tropical_complement_finite_union_cosets_Wn") (L4805), #raw("W9PerfectWnGlobalBivar.rat2_smooth_integral_box_finite_union_cosets_Wn") (L6934), #raw("W9PerfectWnGlobalBivar.mvLaurent_approx_family_finite_union_cosets_Wn") (L4965), #raw("W9PerfectWnGlobalBivar.hensel_smooth_newton_contraction") (L5704)],
  "/-- **COROLLARY 3A' (Universal Multivariable Open Tropical-Complement $W_n$ Theorem — ALL `k ≥ 1`, ALL `n ≥ 1`!):**\nFor **EVERY** dimension `k`, **EVERY** Witt length `n ≥ 1`, **EVERY** nonzero polynomial\n`G : MvPolynomial (Fin k) L` (arbitrary degree, smooth, singular, elliptic, wild inseparable, or\nhyperplane arrangement!), and **EVERY** rational Witt tuple `W : Fin m → Wn p n (Localization.Away (mvPolyToLaurent G))`:\non the ENTIRE open tropical-complement domain `D_trop(G) ⊆ (Lˣ)^k` where `G` has a unique minimal-valuation\nmonomial, the joint $W_n$-image of `W` is **ALWAYS** a **FINITE UNION OF AFFINE `ℤ/p^nℤ`-COSETS**! -/\ntheorem mvRat_tropical_complement_finite_union_cosets_Wn [PerfectRing L p]\n    (hHensel : ∀ u : L, v u < 1 → InWP p u)\n    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)\n    (hFinRes : ∃ S : Finset L, ∀ u : L, HasValGe v u 0 → ∃ s ∈ S, ASEq p u s)\n    {n k m : ℕ} (hn : 1 ≤ n)\n    (G : MvPolynomial (Fin k) L)\n    (W : Fin m → Wn p n (Localization.Away (mvPolyToLaurent G))) :\n    let H : MvLaurent k L := mvPolyToLaurent G\n    let D_trop : Set (Fin k → L) :=\n      {x : Fin k → L | (∀ j : Fin k, x j ≠ 0) ∧\n        ∃ q ∈ H.coeff.support, ∀ q' ∈ H.coeff.support, q' ≠ q →\n          addVal v (H.coeff q) + mvLaurentDotR q (fun j => addVal v (x j)) <\n    -- ...",
)

#thm-card(
  "#15",
  "A",
  83,
  [Complete Nonstandard Saturated Spine Collapse, Double Annihilator Duality, & Bi-Infinite Critical Chains],
  [Frontier A · Tilting / R₁],
  9,
  [Unconditional Lean],
  [Pub 20/25 · Unc 20/20 · Surp 17/20 · Depth 15/20 · Imp 11/15],
  $ upright("RCrit")^(cal(U))_p models upright("R1SaturatedSpineAxioms")_p: \
  I_(oo) = op("Ann")(P_(upright("std"))), P_(upright("std")) = op("Ann")(I_(oo)), I_(oo)^2 = 0, "and BOTH " R_1^(cal(U))\/P_(upright("std")), upright("RCrit")^(cal(U))\/P_(upright("std")) " have " bb(Z) "-chains." $,
  [Inside the nonprincipal ultrapowers R\_1^U and RCrit^U, the prime standard ideal P\_std and the square-zero infinitesimal radical I\_∞ satisfy exact Double Annihilator Duality (I\_∞ = Ann(P\_std) and P\_std = Ann(I\_∞)), with wild non-tame residue domain R\*/P\_std. Remarkably, RCrit^U satisfies EVERY postulate of R1SaturatedSpineAxioms, AND both R\_1^U/P\_std and RCrit^U/P\_std contain nonzero Z-indexed bi-infinite critical chains — proving that the ω-type separating RCrit ≇ R\_1 completely washes out in ultrapowers!],
  [Crystallizes the exact nonstandard model-theoretic anatomy of truncated perfectoid rings and explains rigorously why candidate recursive axiomatization T\_{R\_1}^{cand} cannot yet distinguish RCrit p from R\_1.],
  [Construct the nonprincipal ultrapowers via Filter.Germ omegaUltra, prove Principal Annihilator Duality and exact mutual annihilator characterizations by ultraproduct diagonalization, establish wild subcritical non-tameness of RCritUltra / P\_std via a 5-line Frobenius-p^{n+1}-lift reduction to RCrit\_alpha0\_not\_split, and build explicit diagonal Z-chains in both coarsened quotients.],
  [100% unconditional in Lean for all primes p ≥ 2; shows why coarsened-spine axioms alone do not separate RCrit from R\_1, isolating coupled nonlinear wild-inertia types in R\*/P\_std as the exact completeness frontier.],
  [#raw("W9RCritAcidTest.RCritUltra_satisfies_spineAxioms") (L3560), #raw("W9RCritAcidTest.RCritUltra_quot_PStd_has_biInf_critChain") (L3633), #raw("W9RCritAcidTest.R1Ultra_quot_PStd_has_biInf_critChain") (L3681), #raw("W8R1NonAPF.PStdUltra_eq_ann_IInfUltra") (L4309), #raw("W7R1Completeness.R1Ultra_mod_PStd_wild_subcrit") (L4783)],
  "/-- **HEADLINE THEOREM 5B (`RCritUltra p` Satisfies Full `R1SaturatedSpineAxioms p`, All Primes $p \\ge 2$):**\nThe nonprincipal ultrapower `RCritUltra p` of the perfected non-APF critical tower ring satisfies\nthe ENTIRE Wave 8 `R1SaturatedSpineAxioms p` bundle (`PAD`, prime `P_std`, nontrivial square-zero\n`I_inf`, exact Double Annihilator Duality `I = Ann(P)` & `P = Ann(I)`, `1 ∉ H`, `H + I_inf = univ`,\nAND non-tameness of `RCritUltra p / P_std`)! -/\ndef RCritUltra_satisfies_spineAxioms (p : ℕ) [Fact p.Prime] :\n    R1SaturatedSpineAxioms p (RCritUltra p) where\n  P := PStdRCritUltra p",
)

#thm-card(
  "#16",
  "A",
  82,
  [Popescu Ind-Smooth Transfer vs. Singular Complete-Intersection Zariski-Density No-Go],
  [Frontier C Pos · d ≥ 4 LU / Unwinding],
  8,
  [Parametric Lean + Paper],
  [Pub 21/25 · Unc 17/20 · Surp 17/20 · Depth 15/20 · Imp 12/15],
  $ "Ind-smooth " cal(O)_v ==> cal(L)_(upright("val"))(t) "-transfer" ; \
  X^p - t_0 Y^p = 0 (t_0 in.not K_0^p) " has " (0,0) " yet zero " K_0 "-points with " Y != 0. $,
  [How much weaker than full birational Local Uniformization can a desingularization hypothesis be and still yield existential transfer? We prove that Popescu ind-smoothness suffices completely (carving out all purely transcendental immediate and defectless separable rank-1 4-folds from the d = 4 wall!), while formally proving why Popescu's ind-Complete-Intersection theorem for char-p algebraic defect fails Pop largeness: X^p − t\_0 Y^p = 0 has a singular point at (0,0) yet zero K\_0-points in {Y ≠ 0}.],
  [Cleanly separates what works (ind-smooth / defectless) from what fails (singular complete intersections / algebraic defect) in the interface between Popescu's theorem and Pop largeness.],
  [Eliminate L\_val(t) formulas to integral ring systems, verify tame ℓ-th root witnesses are standard étale (Jacobian unit), lift smooth K\_0-points via Pop largeness + explicit power-series truncation clearance, and prove directly that t\_0 ∉ K\_0^p forces Y = 0 on X^p − t\_0 Y^p = 0 over K\_0.],
  [Both the ind-smooth transfer engine and the singular CI no-go are Lean-verified for all primes p ≥ 2 and all d ≥ 1; invoking Popescu arXiv:2507.06743 to instantiate HasIndSmoothCohenApprox on specific defectless extensions is parametric.],
  [#raw("W8PopescuSmoothInd.indSmooth_Lval_transfer") (L286), #raw("W8PopescuSmoothInd.etale_valWitness_jacobian_unit") (L365), #raw("W8PopescuSmoothInd.powerSeries_truncation_smooth_clearance") (L432), #raw("W8PopescuSmoothInd.singular_ci_point_fails_zariski_density") (L598)],
  "theorem indSmooth_Lval_transfer\n    {K₀ M : Type u} [Field K₀] [Field M] [Algebra K₀ M]\n    {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]\n    {ΓM : Type w} [LinearOrderedCommGroupWithZero ΓM]\n    {Γw : Type v} [LinearOrderedCommGroupWithZero Γw]\n    (v₀ : Valuation K₀ Γ₀) [HenselianLocalRing (ValRing v₀)]\n    (vM : Valuation M ΓM) [HenselianLocalRing (ValRing vM)]\n    (w : Valuation M Γw)\n    (htriv : ∀ c : K₀, c ≠ 0 → w (algebraMap K₀ M c) = 1)\n    (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p] [CharP M p]\n    {t₀ : K₀}\n    (ht₀_ne : v₀ t₀ ≠ 0) (ht₀_lt : v₀ t₀ < 1)\n    (ht₀_max : ∀ a : K₀, v₀ a < 1 → v₀ a ≤ v₀ t₀)\n    (htM_ne : vM (algebraMap K₀ M t₀) ≠ 0)\n    (htM_lt : vM (algebraMap K₀ M t₀) < 1)\n    (htM_max : ∀ a : M, vM a < 1 → vM a ≤ vM (algebraMap K₀ M t₀))\n    (hLargeK₀ : IsLargeField K₀)\n    (hLargeLaurent : ∀ (L : Type u) [Field L], IsLargeField (LaurentSeries L))\n    -- ...",
)

#thm-card(
  "#17",
  "A",
  82,
  [Generalized Mixed-Rank Katz–Gabber (W-Disj) Rigidity, Solvable W\_n Towers, vs. Degree-1 Berkovich Cover Counterexample],
  [Frontier C Neg · Σ₃ / Wild Defect],
  9,
  [Unconditional Lean],
  [Pub 20/25 · Unc 19/20 · Surp 18/20 · Depth 15/20 · Imp 10/15],
  $ "Poly / Solvable " W_n " tower (W-Disj)" ==> "polar rigidity & " H^* "-transfer" ; \
  "Rational (W-Disj)" ==> H^* "-transfer YES, global single-branch rigidity FAILS at deg " 1. $,
  [Can a finite disjunction of wildly ramified Artin–Schreier or solvable Witt-tower branches cover a punctured ball without a single branch splitting? For arbitrary mixed-rank additive/Artin–Schreier polynomials and arbitrary-depth solvable W\_n towers we prove strict polar rigidity and transfer to H\* — YET for rational functions P\_i/Q\_i, global single-branch section rigidity breaks already at DEGREE 1 across all primes via a Berkovich open cover, while transfer to H\* STILL succeeds!],
  [Maps the exact razor-sharp boundary of wild Artin–Schreier disjunctions (W-Disj) across polynomial, solvable tower, bounded-domain, and rational regimes.],
  [For polynomial/Laurent branches, construct a single Lucas-shifted witness u = t^{-M} + t^{-(M-s)} escaping all nontrivial branches simultaneously, and iterate finite-tree pruning for depth-n solvable towers. For general rational P\_i/Q\_i, isolate finite pole clusters for H\*-transfer, while exhibiting an explicit 3-branch degree-1 cover {y^{-1}, (y−1)^{-1}, …} that covers the valuation ring without any single branch holding globally.],
  [100% unconditional in Lean for all primes p ≥ 2, arbitrary mixed ranks r\_i ≥ 1, and arbitrary solvable tower depth n ∈ N.],
  [#raw("W8Sigma3WildDefect.additive_disj_polar_rigidity") (L1610), #raw("W8Sigma3WildDefect.solvable_as_tower_noncompact_transfer") (L2384), #raw("W9DefectCISeparator.additive_disj_general_rational_stdCoarsen_transfer") (L2586), #raw("W9DefectCISeparator.rational_berkovich_cover_breaks_global_section_rigidity") (L2879), #raw("W8Sigma3WildDefect.finite_index_bounded_disj_covers_ball") (L2095)],
  "theorem additive_disj_polar_rigidity\n    (v : Valuation K₀ Γ₀) [HenselianLocalRing (ValRing v)]\n    (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p]\n    {t : K₀} (ht0 : v t ≠ 0) (ht1 : v t < 1)\n    (hgen : ∀ c : K₀, c ≠ 0 → ∃ m : ℤ, v c = ((Units.mk0 (v t) ht0) ^ m : ValGroup Γ₀))\n    (hcartier : ∀ a : K₀, ∃ c : Fin p → K₀, a = ∑ i : Fin p, c i ^ p * t ^ (i : ℕ))\n    {k : ℕ} (L : Fin k → SeparableAdditiveOp K₀)\n    (P : Fin k → Polynomial K₀) (hP0 : ∀ i, (P i).coeff 0 = 0)\n    (b : Fin k → K₀) (g : Fin k → K₀ → K₀) (N : ℕ)\n    (hg_tend : ∀ i : Fin k, ∀ γ : Γ₀, 0 < γ → ∃ N' : ℕ, ∀ y : K₀, y ≠ 0 → v y ≤ v t ^ N' → v (g i y) < γ)\n    (hdisj : ∀ y : K₀, y ≠ 0 → v y ≤ v t ^ N →\n      ∃ i : Fin k, ∃ x : K₀, (L i).eval p x = (P i).eval y⁻¹ + b i + g i y) :\n    ∃ i : Fin k,\n      (∃ Q : Polynomial K₀, Q.coeff 0 = 0 ∧ P i = (L i).evalPoly p Q) ∧\n      (∃ α : K₀, (L i).eval p α = b i) := by",
)

#thm-card(
  "#18",
  "A",
  81,
  [Global 2-Variable Elliptic & Singular Cubic Curve All-Length W\_n Classifications],
  [Frontier B · Perfect L / Wₙ],
  9,
  [Unconditional Lean],
  [Pub 21/25 · Unc 19/20 · Surp 14/20 · Depth 18/20 · Imp 9/15],
  $ forall p >= 2, n >= 1, G in {E_(upright("Weier,smooth")), Y^2-X^3, Y^2-X^3-X^2}: \
  op("im")_(℘ _n)(W bar.v_(L^2 without V(G))) = union.big _(k=1)^N (a_k + V_k^(perp)). $,
  [Moves the Artin–Schreier–Witt classification from affine lines to genuine algebraic curves of genus 0 and 1! For EVERY residually smooth integral 5-coefficient Weierstrass cubic — including char-2 supersingular good-reduction curves Y² + Y = X³ + aX + b, residually smooth char-2 ordinary curves, and odd-p good-reduction elliptic curves — as well as the singular cuspidal cubic Y² = X³ and nodal cubic Y² = X³ + X² in ALL characteristics p ≥ 2, the FULL GLOBAL W\_n-image on L² \\ {G = 0} is a finite union of affine Z/p^nZ-cosets.],
  [First machine-verified global all-length Artin–Schreier–Witt classification on genus-1 elliptic curves and singular plane cubics over perfect valued fields across every characteristic p ≥ 2.],
  [Cover the exterior of every integral 5-coefficient Weierstrass cubic uniformly via the formal-group infinity chart X = S^{-2}U, Y = S^{-3}U + tropical dominance + Hensel straightening at U = 1; glue with Theorem 3E on O\_L^2 (using the resultant identity for odd-p good reduction, ∂\_Y ≡ 1 for char-2 supersingular, and explicit blowup Y = XT linearizing the node at (0,0) for the nodal cubic).],
  [100% unconditional in Lean for all p ≥ 2 and all n ≥ 1 under PerfectRing L p, IsHenselianVal v (not even needed for cuspidal cubic), and hFinResidue.],
  [#raw("W9PerfectWnGlobalBivar.rat2_weierstrass_smooth_global_finite_union_cosets_Wn") (L10408), #raw("W9PerfectWnGlobalBivar.rat2_weierstrass_exterior_finite_union_cosets_Wn") (L9896), #raw("W9PerfectWnGlobalBivar.rat2_elliptic_char2_global_finite_union_cosets_Wn") (L10465), #raw("W9PerfectWnGlobalBivar.rat2_elliptic_odd_good_red_global_finite_union_cosets_Wn") (L10530), #raw("W9PerfectWnGlobalBivar.rat2_nodal_cubic_global_finite_union_cosets_Wn") (L10683), #raw("W9PerfectWnGlobalBivar.rat2_cuspidal_cubic_global_finite_union_cosets_Wn") (L8107)],
  "theorem rat2_weierstrass_smooth_global_finite_union_cosets_Wn [PerfectRing L p]\n    (hHenselVal : IsHenselianVal v)\n    (hHensel : ∀ u : L, v u < 1 → InWP p u)\n    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)\n    (hFinResidue : ∃ R : Finset L, (∀ r ∈ R, HasValGe v r 0) ∧\n      ∀ u : L, HasValGe v u 0 → ∃ r ∈ R, HasValGt v (u - r) 0)\n    {n m : ℕ} (hn : 1 ≤ n)\n    {c₁ c₂ c₃ c₄ c₆ : L}\n    (hc₁ : HasValGe v c₁ 0) (hc₂ : HasValGe v c₂ 0) (hc₃ : HasValGe v c₃ 0)\n    (hc₄ : HasValGe v c₄ 0) (hc₆ : HasValGe v c₆ 0)\n    (hSmooth : ∀ x₀ y₀ : L, HasValGe v x₀ 0 → HasValGe v y₀ 0 →\n      HasValGt v (MvPolynomial.eval ![x₀, y₀] (weierstrassPoly c₁ c₂ c₃ c₄ c₆)) 0 →\n      let Gs : MvPolynomial (Fin 2) L :=\n        MvPolynomial.bind₁ ![MvPolynomial.C x₀ + MvPolynomial.X (0 : Fin 2),\n          MvPolynomial.C y₀ + MvPolynomial.X (1 : Fin 2)] (weierstrassPoly c₁ c₂ c₃ c₄ c₆)\n      (Gs.coeff (Finsupp.single 1 1) ≠ 0 ∧ addVal v (Gs.coeff (Finsupp.single 1 1)) = 0) ∨\n      (Gs.coeff (Finsupp.single 0 1) ≠ 0 ∧ addVal v (Gs.coeff (Finsupp.single 0 1)) = 0))\n    (W : Fin m → Wn p n (Localization.Away (weierstrassPoly c₁ c₂ c₃ c₄ c₆))) :\n    -- ...",
)

#thm-card(
  "#19",
  "A",
  80,
  [Sharp All-Prime Perfection vs. Imperfect Boundary on a Fixed-Denominator Bad-Reduction Elliptic Family],
  [Frontier B · Perfect L / Wₙ],
  9,
  [Constructive Refutation],
  [Pub 20/25 · Unc 20/20 · Surp 19/20 · Depth 11/20 · Imp 10/15],
  $ "Perfect " (L,v) ==> F(s,u) = (frac(s, pi ^2),frac(s^p, G_(pi)(s,u))) " globally " W_1 "-surjective" ; \
  bb(Z) "-valued imperfect" ==> frac(s, pi ^2) equiv _(℘) a => frac(s^p, G_(pi)) in cal(O)_L + ℘ (L). $,
  [Is perfection genuinely needed for global 2-variable rational W\_1 collapse on a fixed curve, or is it just a proof artifact? On the explicit bad-reduction elliptic family G\_π(S, U) = S^p(U^p − U) + π^{-2}S^{p+1} − 2π^{-1}S^p + 1, we prove an exact all-prime dichotomy: over ANY perfect valued field (no Henselianity beyond hHensel, no finite residue field!), F(s, u) = (s/π², s^p/G\_π) is GLOBALLY W\_1-surjective onto (L/℘(L))², whereas over ANY Z-valued imperfect field (like F\_p((t))), every target with pole order ≥ 2 forces the second coordinate into O\_L + ℘(L)!],
  [Delivers a crystal-clear, self-contained 2-variable demonstration that perfection is strictly essential for Artin–Schreier tameness even on a fixed-denominator rational map.],
  [Use the all-prime identity G\_π(s, u)/s^p = (u + s^{-1})^p − (u + s^{-1}) + (s − π)²/(π² s). Over perfect L, iterated p^{-k}-th roots shrink any target ξ₁ − π⁻¹ into valuation \> −v(π)/2 so the error lies in m\_L ⊆ ℘(L), yielding global surjectivity. Over Z-valued imperfect fields, discreteness of v(s) forces either v(s/π²) ≥ −v(π) or v(2π⁻¹ − s⁻¹) ≥ −v(π), blocking deep poles.],
  [100% unconditional in Lean for every prime p ≥ 2; minimal hypotheses (no IsHenselianVal v, no hFinRes needed on either side).],
  [#raw("W9PerfectWnGlobalBivar.rat2_bad_red_elliptic_perfection_surjective_W1") (L11329), #raw("W9PerfectWnGlobalBivar.rat2_bad_red_elliptic_imperfect_obstruction") (L11492)],
  "/-- **THEOREM 4I.1 (Perfection-Driven Global $W_1$-Surjectivity on Bad-Reduction Elliptic Curve, ALL `p ≥ 2`!):**\nConsider the bad-reduction rational pair on `G_π(S, U) = S^p (U^p - U) + π⁻² S^{p+1} - 2 π⁻¹ S^p + 1`\n(which in char `2` specializes identically to `S²(U² - U) - π⁻² S³ + 1`):\n`F(S, U) = (S / π², S^p / G_π(S, U))`.\nOver ANY **perfect** valued field `(L, v)` of char `p ≥ 2` with `hHensel` and nontrivial uniformizer `π ∈ 𝔪_L \\ {0}`\n(NO `IsHenselianVal v` and NO `hFinRes` needed!), the map `F` is **GLOBALLY SURJECTIVE** onto `(L / ℘(L))²`\nvia iterated Frobenius root shrinking `frobInv p k`! -/\ntheorem rat2_bad_red_elliptic_perfection_surjective_W1 [PerfectRing L p]\n    (hHensel : ∀ u : L, v u < 1 → InWP p u)\n    {π : L} (hπ_ne : π ≠ 0) (hπ_lt : v π < 1) :\n    ∀ ξ₁ ξ₂ : L, ∃ s u : L,\n      let G : L := s ^ p * (u ^ p - u) + π⁻¹ ^ 2 * s ^ (p + 1) - 2 * π⁻¹ * s ^ p + 1\n      s ≠ 0 ∧ G ≠ 0 ∧ ASEq p (s / π ^ 2) ξ₁ ∧ ASEq p (s ^ p / G) ξ₂ := by",
)

#thm-card(
  "#20",
  "A",
  80,
  [Two-Step Non-Model-Completeness Hierarchy & Incompleteness of {Φ\_N} ∪ {Θ'\_AS} for Th(R\_1)],
  [Frontier A · Tilting / R₁],
  7,
  [Unconditional Lean],
  [Pub 20/25 · Unc 19/20 · Surp 16/20 · Depth 15/20 · Imp 10/15],
  $ upright("Th")(R_1) " not MC in " cal(L)_(upright("ring")) union { bar.v } ( forall p) " nor " cal(L)_(upright("ring")) union { bar.v ,P_(upright("AS"))} (p=2); \
  { Phi _N} union { Theta '_(upright("AS"))} tack.r.not Theta _(upright("Moore")_4). $,
  [Can Th(R\_1) be made model-complete by simply adding divisibility and a binary Artin–Schreier predicate? We prove NO in two explicit steps: Th(R\_1) is not model-complete in L\_ring ∪ {|} for any prime p ≥ 2 (via asExtEmbed), and at p = 2 STILL fails model completeness in L\_ring ∪ {|, P\_AS} (via moore4ExtEmbed killing Moore-4 while preserving/reflecting every binary AS equation!). Moreover, {Φ\_N} ∪ {Θ'\_AS} is provably incomplete for Th(R\_1), while linear L\_wild QE holds unconditionally.],
  [Maps the exact model-completeness obstructions of truncated perfectoid rings, explaining why any complete QE language for R\_1 must include unbounded-degree Frobenius-Moore predicates.],
  [Exhibit the non-elementary self-embedding asExtEmbed : R1Quot p ↪ R1Quot p preserving | while splitting critical AS, and at p = 2 construct moore4ExtEmbed : R1Quot 2 ↪ RM4Quot preserving and reflecting every binary Artin–Schreier equation across all 6 valuation regimes while killing ThetaMoore4 (and preserving all Phi\_N). Pair with B. H. Neumann coset covering for global linear L\_wild QE.],
  [R1\_not\_model\_complete\_Lring and R1\_Lwild\_linear\_QE\_global are Lean-verified for all primes p ≥ 2; the second step R1\_not\_model\_complete\_Lring\_div\_PAS and PhiN\_schema\_incomplete\_for\_R1 are Lean-verified at p = 2 (with all-prime paper generalization via prime-degree Frobenius groups).],
  [#raw("W7R1Completeness.R1_not_model_complete_Lring") (L1808), #raw("W7R1Completeness.R1_not_model_complete_Lring_div_PAS") (L2826), #raw("W7R1Completeness.PhiN_schema_incomplete_for_R1") (L1645), #raw("W7R1Completeness.R1_Lwild_linear_QE_global") (L3473)],
  "/-- **TARGET 1B — HEADLINE THEOREM 2.1 ($\\mathrm{Th}_{\\mathcal{L}_{\\mathrm{ring}}}(R_1)$ IS NOT MODEL-COMPLETE, ALL PRIMES $p \\ge 2$):**\nFor EVERY prime $p \\ge 2$, the explicit first-order $\\mathcal{L}_{\\mathrm{ring}}$-embedding\n`emb := ringHomToLangEmbedding (asExtEmbed p) (asExtEmbed_injective p) : R1Quot p ↪[L_ring] R1Quot p`\nis **NON-ELEMENTARY** (and even preserves & reflects ring divisibility `∣`): the existential\n$\\mathcal{L}_{\\mathrm{ring}}$-formula `critASFormula p` (`∃ z, z^p - x_0 * z = 1`) fails at\n`betaR1 p` yet holds at `emb (betaR1 p)`. Thus $\\mathrm{Th}(R_1)$ is NOT model-complete (and\ndoes NOT have quantifier elimination) in pure $\\mathcal{L}_{\\mathrm{ring}}$ or $\\mathcal{L}_{\\mathrm{ring}} \\cup \\{\\mid\\}$! -/\ntheorem R1_not_model_complete_Lring (p : ℕ) [Fact p.Prime]\n    [FirstOrder.Ring.CompatibleRing (R1Quot p)] :\n    ∃ (emb : R1Quot p ↪[FirstOrder.Language.ring] R1Quot p)\n      (φ : FirstOrder.Language.ring.Formula (Fin 1)),\n      φ.IsExistential ∧\n      (∀ x y : R1Quot p, emb x ∣ emb y ↔ x ∣ y) ∧\n      ¬ φ.Realize (fun _ => betaR1 p) ∧\n      φ.Realize (fun _ => emb (betaR1 p)) := by",
)

#thm-card(
  "#21",
  "A",
  79,
  [Complete Zero-Gap Heisenberg (f\_1, f\_2, f\_3) Dichotomy, Odd-p Quadratic Resonance, & Simultaneous 2-Curve Surjectivity],
  [Frontier B · Perfect L / Wₙ],
  6,
  [Unconditional Lean],
  [Pub 19/25 · Unc 20/20 · Surp 16/20 · Depth 16/20 · Imp 8/15],
  $ forall p >= 2, forall " uncollapsed " f_1, forall (f_2, f_3, alpha ): \
  op("im")_(℘)(z_1 f_2 + f_3) in {{[ beta _0]}, L\/ ℘ (L)}. $,
  [For any 2-step non-abelian Heisenberg Artin–Schreier system ℘(z\_1) = f\_1(x) − α, ℘(z\_2) = z\_1 f\_2(x) + f\_3(x) − β on an open ball over a perfect valued field, we close EVERY remaining gap: the β-image is EITHER a single point or ALL of L/℘(L) (with a newly discovered odd-prime quadratic resonance collapse f\_2 = 2c(f\_1 − α), f\_3 = c(f\_1 − α)² collapsing via ℘(cz\_1²)!), and two simultaneous uncollapsed nonlinear curves surject onto (L/℘(L))² via Bézout + Chord–Newton freezing.],
  [Completely classifies 2-step non-abelian nilpotent Artin–Schreier equations over perfect rank-1 valued fields with zero missing edge cases and uncovers a genuine char-p \> 2 quadratic resonance phenomenon.],
  [Develop the exact m-row Leibniz normal form and quadratic z\_1-shift equivalence, peel off collapsed f\_2 terms to expose the odd-p quadratic resonance obstruction, and handle all non-resonant cases via exact-shell Chord–Newton Freeze-and-Solve coupled with iterated Bézout perturbations.],
  [100% unconditional in Lean across all primes p ≥ 2, all uncollapsed f\_1, arbitrary (f\_2, f\_3, α), and general nonconstant multipliers h\_1, h\_2.],
  [#raw("PosHeisLII.heisenberg_general_complete_dichotomy") (L4651), #raw("PosHeisLII.heisenberg_odd_prime_quadratic_resonance_collapse") (L180), #raw("PosHeisLII.two_simultaneous_nonlinear_curves_general_h_surjective") (L6245)],
  "theorem heisenberg_general_complete_dichotomy [PerfectRing L p]\n    (hHensel : ∀ u : L, v u < 1 → InWP p u)\n    (hHenselRoot : HasHenselSimpleRoot v)\n    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)\n    (f₁ f₂ f₃ : Polynomial L) (x₀ : L) (r : ℝ)\n    (huncol1 : ¬ IsCollapsedAt v p (shiftPoly f₁ x₀) r)\n    (α : L) :\n    (∃ β₀ : L, ∀ β : L,\n      (∃ x z₁ : L, HasValGt v (x - x₀) r ∧ wp p z₁ = f₁.eval x - α ∧\n        ASEq p (z₁ * f₂.eval x + f₃.eval x) β) ↔ ASEq p β β₀) ∨\n    (∀ β : L, ∃ x z₁ : L, HasValGt v (x - x₀) r ∧ wp p z₁ = f₁.eval x - α ∧\n      ASEq p (z₁ * f₂.eval x + f₃.eval x) β) := by",
)

#thm-card(
  "#22",
  "A",
  79,
  [Absolute K\_0-Unwinding of Kuhlmann Defect, Arbitrary-Depth Étalé AS Towers, & Selective p-Basis Unwinding],
  [Frontier C Pos · d ≥ 4 LU / Unwinding],
  9,
  [Unconditional Lean],
  [Pub 19/25 · Unc 19/20 · Surp 15/20 · Depth 15/20 · Imp 11/15],
  $ K_0 ( pi _N, z) " 1D smooth" , K_0 ( pi _N, u) " 2D std-étale " ( partial _(pi _N) H equiv 1 op("mod") frak(m)_w); \
  "étale AS towers & selective " p "-basis CIs unwind over " K_0. $,
  [Although relative ind-smoothness over non-defectless V\_K fails, breaking out to the regular ground field K\_0 works! We prove that finite stages of Kuhlmann's Artin–Schreier defect element z AND its transcendental perturbation u unwind absolutely over K\_0 into 1D smooth and 2D standard-étale charts, prove arbitrary-depth étale AS tower unwinding, selective p-basis unwinding of bilinear complete intersections, and simultaneous unwinding of coupled AS chains via single ℘^{k+1}-preimages.],
  [Provides the first concrete positive families proving that non-birational absolute K\_0-unwinding inside (H\*, w) genuinely overcomes char-p defect obstructions that stop birational local uniformization.],
  [Write the finite-stage Kuhlmann defect equations with respect to the uniformizer π\_N so ∂\_{π\_N} H ≡ 1 (mod m\_w) becomes a valuation unit; construct constructive multivariate power-series Artin–Schreier roots to iterate étale tower embeddings into IterLaurent K\_0 s; and expand selective p-basis coordinates to linearize bilinear complete intersections.],
  [100% unconditional in Lean for all primes p ≥ 2, all stages N ≥ 1, and all chain depths k ≥ 0; multi-step coupled Kuhlmann/ferocious towers remain an active Wave 10 target.],
  [#raw("W9NonBirationalUnwind.kuhlmann_finiteStage_z_smooth_param") (L1800), #raw("W9NonBirationalUnwind.kuhlmann_finiteStage_u_etale_jacobian_unit") (L1864), #raw("W9NonBirationalUnwind.nonbirational_as_tower_unwind_Lval_transfer") (L1700), #raw("W9NonBirationalUnwind.selective_pBasis_unwind_bilinear_ci") (L2112), #raw("W9NonBirationalUnwind.as_coupled_chain_cascade_and_preimage_unwind") (L2240)],
  "/-- **Absolute `K₀`-Unwinding of Kuhlmann Artin–Schreier Defect (`K₀(π_N, z)` Smooth 1D Chart!):**\nEven though `K(z)/K` (`K = K₀(ε^{1/p^∞})`, `z^p - z = ε⁻¹`) is a genuine degree-`p` Artin–Schreier\ndefect extension (non-ind-smooth over `O_{K, w}`!), breaking out of `O_{K, w}` over `K₀` unwinds\nEVERY finite stage `K₀(π_N, z)` (`π_N^{p^N} = ε`) into a 1-dimensional smooth localized polynomial\nring `K₀[v_N]_{(1 - v_N^{p-1})}` via `v_N := (z - e_N)⁻¹`:\n1. `w v_N < 1` and `w (1 - v_N^{p-1}) = 1` (unit denominator!),\n2. `π_N = v_N^p / (1 - v_N^{p-1})` and `ε = (v_N^p / (1 - v_N^{p-1}))^{p^N}`! -/\ntheorem kuhlmann_finiteStage_z_smooth_param\n    {F : Type*} [Field F] {Γw : Type*} [LinearOrderedCommGroupWithZero Γw]\n    (w : Valuation F Γw) (p : ℕ) [hp : Fact p.Prime] [CharP F p]\n    {ε π_N z : F} {N : ℕ}\n    (hπ_ne : π_N ≠ 0) (hπ_lt : w π_N < 1)\n    (hπ_pow : π_N ^ (p ^ N) = ε)\n    (hz : z ^ p - z = ε⁻¹) :\n    let e_N : F := ∑ k ∈ Finset.range N, (π_N ^ (p ^ k))⁻¹\n    let v_N : F := (z - e_N)⁻¹\n    w v_N < 1 ∧ w (1 - v_N ^ (p - 1)) = 1 ∧\n      π_N = v_N ^ p / (1 - v_N ^ (p - 1)) ∧\n    -- ...",
)

#thm-card(
  "#23",
  "A",
  78,
  [Nottingham Automorphism Group G\_N ≤ Aut(R\_1), Exact Fixed Rings, Sharp k-Fold Density, & 3-Way ∃∀ Separation],
  [Frontier A · Tilting / R₁],
  6,
  [Unconditional Lean],
  [Pub 20/25 · Unc 20/20 · Surp 15/20 · Depth 15/20 · Imp 8/15],
  $ R_1^(N(bb(F)_p)) = bb(F)_p plus.o plus.o.big _(n >= 1) bb(F)_p t^(1-1\/p^n); \
  ( inter.big _(i=1)^k H_(x_i)) + H_z = R_1 <==> z in.not op("span")_(bb(F)_p)(x_1, dots ,x_k); \
  R_1 equiv.not_(exists forall) R_(M_4) equiv.not_(exists forall) R_(upright("Hahn")). $,
  [Maps the internal symmetry and additive geometry of R\_1: computes the exact fixed subrings of the Nottingham automorphism subgroups G\_N ≤ Aut(R\_1) (R\_1^{N(F\_p)} = F\_p ⊕ ⨁ F\_p t^{1-1/p^n}), proves the sharp k-fold Artin–Schreier intersection density threshold r \< 1 − V\_max and iff spanning law (H\_{x\_1} ∩ … ∩ H\_{x\_k}) + H\_z = R\_1, and constructs a zero-axiom 3-way parameter-free ∃∀ separation of R\_1, R\_{M4}, and R\_Hahn.],
  [Establishes the fundamental automorphism-group and additive-subgroup structure of truncated perfectoid rings R\_1, connecting Nottingham group theory directly to first-order definability.],
  [Determine the exact Swan conductor threshold for G\_N fixing t^{1-m/p^n} (m ≤ p^N), apply F\_p-valuation-echelonization for simultaneous k-fold surjectivity, and construct the complete Moore-4 tower subfield M4Subfield inside HahnSeries at p = 2 to separate R\_1, RM4Quot, and RHahnQuot pairwise by pure-ring ∃∀ sentences.],
  [Nottingham fixed rings, k-fold intersection density, and Directed-Union ∀∃-barrier are Lean-verified for all primes p ≥ 2; the explicit Moore-4 intermediate ring RM4Quot is constructed at p = 2.],
  [#raw("R1AntiHahn.R1_nottingham_fixed_ring_eq") (L1218), #raw("R1AntiHahn.R1_GN_fixed_ring_eq") (L998), #raw("R1AntiHahn.R1_kfold_inter_add_Hz_iff") (L2278), #raw("R1AntiHahn.R1_RM4_RHahn_three_way_separation") (L6047), #raw("R1AntiHahn.R1_directed_union_ring_barrier") (L3553)],
  "/-- **TARGET 1A — COROLLARY 1.6 (Exact Fixed Ring Under the Full Nottingham Group $N(\\mathbb{F}_p) = G_0$):**\n$$R_1^{N(\\mathbb{F}_p)} = \\mathbb{F}_p \\oplus \\bigoplus_{n \\ge 1} \\mathbb{F}_p \\cdot t^{1 - 1/p^n}.$$ -/\ntheorem R1_nottingham_fixed_ring_eq (p : ℕ) [Fact p.Prime] (x : R1Quot p) :\n    (∀ F : ℕ → ZMod p, (hF0 : F 0 = 0) → (hF1 : F 1 = 1) → nottAut p F hF0 hF1 x = x) ↔\n    (∀ q : ℚ, 0 < q → (hq1 : q < 1) → r1Coeff p q hq1 x ≠ 0 →\n      ∃ n : ℕ, 1 ≤ n ∧ q = 1 - (1 : ℚ) / (p : ℚ) ^ n) := by",
)

#thm-card(
  "#24",
  "A",
  77,
  [Zero-native\_decide A\_5 Pro-Solvable Galois Transfer & Solvability Boundary of (W-Disj)],
  [Frontier C Neg · Σ₃ / Wild Defect],
  9,
  [Parametric Lean + Paper],
  [Pub 19/25 · Unc 17/20 · Surp 16/20 · Depth 15/20 · Imp 10/15],
  $ forall H < A_5, H subset.eq M_1 union M_2 union M_3 "(breaks rigidity)" , "yet" upright("ProSolvable")(upright("Gal")(K)) \
  ==> "3-branch " A_5 " " forall _1 exists _1 "-cover transfers to " H^*. $,
  [Every proper subgroup of the simple group A\_5 lies inside one of three maximal subgroups (A\_4, D\_5, S\_3), breaking single-branch section rigidity for non-solvable Galois covers. Yet inside Lean (with zero native\_decide!), we prove BOTH the purely structural group theory of A\_5 AND the surprising flip side: because the absolute Galois group of F\_p((t)) is pro-solvable (via Hilbert's ramification filtration), the 3-branch A\_5 cover STILL transfers unconditionally to H\*!],
  [Pinpoints solvability as the exact group-theoretic boundary of (W-Disj) section rigidity while showing how pro-solvability of local fields neutralizes non-solvable finite-group obstructions to Σ\_3 transfer.],
  [Give a purely structural (no brute-force native\_decide) Lean proof via Sylow and conjugacy-class analysis that every proper/solvable subgroup of A\_5 falls into the 3 maximal subgroups A\_4, D\_5, S\_3; then prove that any finite Galois cover of a pro-solvable field factors into a solvable subgroup, forcing the 3-branch A\_5 disjunction to hold automatically.],
  [The A\_5 subgroup covering and pro-solvable transfer theorems are 100% Lean-verified with zero native\_decide; instantiating IsProSolvableField for F\_p((t)) takes Hilbert's ramification tower as an explicit hypothesis (isProSolvableField\_of\_ramification\_tower).],
  [#raw("W8Sigma3WildDefect.A5_not_isSolvable") (L2686), #raw("W8Sigma3WildDefect.A5_every_solvable_subgroup_in_three_maximals") (L3103), #raw("W9DefectCISeparator.proSolvable_galois_disj_transfer") (L2203), #raw("W9DefectCISeparator.A5_proSolvable_three_branch_disj_transfer") (L2253)],
  "/-- `A₅ = alternatingGroup (Fin 5)` is NOT solvable! -/\ntheorem A5_not_isSolvable : ¬ Group.IsSolvable (alternatingGroup (Fin 5)) := by",
)

#thm-card(
  "#25",
  "A",
  76,
  [All-Dimension Abhyankar Valuations, Exact ℓ-th Root Witness Preservation, & Cartier-Depth-2 Regime A2 Transfer],
  [Frontier C Pos · d ≥ 4 LU / Unwinding],
  7,
  [Parametric Lean + Paper],
  [Pub 19/25 · Unc 17/20 · Surp 15/20 · Depth 15/20 · Imp 10/15],
  $ upright("IsAbhyankar")(F(overline(w))) <==> upright("IsAbhyankar")(F); \
  "Knaf–Kuhlmann" ==> "all-" d cal(L)_(upright("val"))(t) "-transfer" ; \
  "Cartier-depth-2 Regime A2" ==> "Abhyankar" . $,
  [For existential transfer in arbitrary transcendence degree d ≥ 1, Abhyankar valuations (those maximizing rational rank + residue transcendence degree) admit local uniformization by Knaf–Kuhlmann (2005). We prove inside Lean that adjoining algebraic ℓ-th root O\_v-witnesses preserves the Abhyankar property as an exact iff, eliminate L\_val(t) to pure ring systems, and catch a subtle Cartier-depth-2 Regime A2 family in d = p² ≥ 4 that stays Abhyankar and transfers unconditionally!],
  [Extends positive existential transfer beyond dimension 3 to all Abhyankar valuations in every dimension d ≥ 1 and gives a clean Lean taxonomy of Cartier-depth-2 valuations.],
  [Prove Abhyankar's inequality and algebraic invariance of valRatRk; lift O\_v-elimination witnesses without leaving the Abhyankar locus; package Knaf–Kuhlmann 2005 in a zero-custom-axiom parametric wrapper; and verify that equal coarse valuations with Q-independent difference valuations maximize rational rank in dimension p².],
  [The Abhyankar invariance, O\_v-elimination, Cartier-depth-2 Regime A2, and bivariate w-Newton–Hensel lifting proofs are unconditional in Lean; Knaf–Kuhlmann 2005 local uniformization is passed as an explicit theorem hypothesis.],
  [#raw("W7Sigma3Abhyankar.isAbhyankar_adjoin_valWitnesses_iff") (L3320), #raw("W7Sigma3Abhyankar.abhyankar_localUniformization_Lval_transfer") (L3773), #raw("W7Sigma3Abhyankar.cartier_depth2_abhyankar_of_indep_diff") (L3631), #raw("W7Sigma3Abhyankar.coarse_newton_hensel_lift_powerSeries") (L1745)],
  "/-- **Headline Target 4B Theorem 1 — Exact Preservation of the Abhyankar Property under $\\mathcal{O}_v$-Witness Adjunction:**\nAdjoining ANY finite family `w_wit : Fin r → M` of `ℓ_i`-th root valuation witnesses\n(`w_wit i ^ ℓ_i ∈ K₀(x̄)`, `ℓ_i ≠ 0`) preserves the Abhyankar property **EXACTLY (`↔`)**:\n$$K_0(\\bar x, \\bar w) \\text{ is Abhyankar over } K_0 \\;\\Longleftrightarrow\\; K_0(\\bar x) \\text{ is Abhyankar over } K_0.$$ -/\ntheorem isAbhyankar_adjoin_valWitnesses_iff\n    {K₀ M : Type u} [Field K₀] [Field M] [Algebra K₀ M]\n    {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]\n    (w : Valuation M Γ₀)\n    (htriv : ∀ c : K₀, c ≠ 0 → w (algebraMap K₀ M c) = 1)\n    (hres : ∀ a : M, w a ≤ 1 → ∃ c : K₀, w (a - algebraMap K₀ M c) < 1)\n    {d r : ℕ} (x : Fin d → M) (w_wit : Fin r → M)\n    (hpow : ∀ i : Fin r, ∃ ℓ : ℕ, ℓ ≠ 0 ∧\n      w_wit i ^ ℓ ∈ IntermediateField.adjoin K₀ (Set.range x)) :\n    IsAbhyankarVal K₀ (IntermediateField.adjoin K₀ (Set.range x ∪ Set.range w_wit))\n      (w.comap (IntermediateField.adjoin K₀ (Set.range x ∪ Set.range w_wit)).val.toRingHom)\n    ↔\n    IsAbhyankarVal K₀ (IntermediateField.adjoin K₀ (Set.range x))\n      (w.comap (IntermediateField.adjoin K₀ (Set.range x)).val.toRingHom) := by",
)

#thm-card(
  "#26",
  "A",
  75,
  [Non-Krasner-Open Defect Complete-Intersection Collapse & Exact ∃\_2 Canonical Non-℘ Witness Chasm],
  [Frontier C Neg · Σ₃ / Wild Defect],
  9,
  [Unconditional Lean],
  [Pub 18/25 · Unc 20/20 · Surp 16/20 · Depth 12/20 · Imp 9/15],
  $ "Singular & Ferocious CIs violate Krasner openness yet transfer to " H^*; \
  bb(Z) "-group " K " has " exists _2 "-witness for " c in.not ℘ (K) "vs. NONE on Kuhlmann defect subfields." $,
  [Since singular and ferocious complete intersections violate Krasner openness, they looked like prime candidates to slip past the Compactness–Krasner Σ\_3 barrier and separate F\_p(t)^h from F\_p((t)). We prove they STILL collapse uniformly across H, K\_0, and H\* (even degenerating ferocious families Z^p + (y−a)^m Z = P(y) for all p ≥ 2, m ≥ 1!), while discovering a sharp ∃\_2 chasm: discrete Z-group fields admit a canonical existential witness for c ∉ ℘(K), whereas Kuhlmann p-divisible defect subfields admit NONE.],
  [Demonstrates that breaking Krasner openness alone does not break Σ\_3 transfer, and exposes a subtle quantifier-complexity separation (∃\_2 canonical witnesses) between Z-valued ambient fields and p-divisible defect subfields.],
  [Construct explicit valuation-dense failure sequences proving non-Krasner-openness of singular/ferocious CIs, yet show their standard-coarsening reductions collapse onto transferable Artin–Schreier / pure-inseparable fibers; for the ∃\_2 chasm, prove every c ∉ ℘(K) in a Z-group F\_p-residue field reduces to an odd/prime-to-p pole with an exact witness, whereas Kuhlmann p-divisible valuations erase minimal pole orders.],
  [100% unconditional in Lean for all primes p ≥ 2 and all degeneration orders m ≥ 1.],
  [#raw("W9DefectCISeparator.ferocious_ci_non_krasner_open") (L560), #raw("W9DefectCISeparator.singular_ci_non_krasner_open") (L524), #raw("W9DefectCISeparator.degenerating_ferocious_ci_stdCoarsen_transfer") (L861), #raw("W9DefectCISeparator.as_not_mem_wp_iff_canonical_witness") (L1827), #raw("W9DefectCISeparator.kuhlmann_defect_no_canonical_witness") (L1999)],
  "/-- **Strict Non-Krasner-Openness of the Ferocious Defect Hypersurface $Z^p + a_1 Z = c$:**\nOver ANY char-`p` rank-1 valued field `(K₀, v, t)` with `0 < v t < 1` and `v(t)`-generated value group:\n1. `(a₁, c) = (0, 0)` IS in the existential locus (`z = 0`), YET\n2. For EVERY `N : ℕ`, `a₁' = t^(p * N + 2)` and `c' = t^(p * N + 1)` satisfy\n   `v a₁' ≤ v t ^ N`, `v c' ≤ v t ^ N`, AND `∀ z : K₀, z^p + a₁' * z ≠ c'`!\nHence the ferocious defect CI locus strictly fails `hOpen` in\n`PosLUBarrier.compact_krasner_exists_forall_exists_transfer`. -/\ntheorem ferocious_ci_non_krasner_open\n    (v : Valuation K₀ Γ₀) (p : ℕ) [hp : Fact p.Prime]\n    {t : K₀} (ht0 : v t ≠ 0) (ht1 : v t < 1)\n    (hgen : ∀ c : K₀, c ≠ 0 → ∃ k : ℤ, v c = ((Units.mk0 (v t) ht0) ^ k : ValGroup Γ₀)) :\n    (∃ z : K₀, z ^ p + (0 : K₀) * z = 0) ∧\n    ∀ N : ℕ, ∃ a₁' c' : K₀,\n      v a₁' ≤ v t ^ N ∧ v c' ≤ v t ^ N ∧ ∀ z : K₀, z ^ p + a₁' * z ≠ c' := by",
)

#thm-card(
  "#27",
  "A",
  74,
  [Unconditional All-Prime Genus-≥ 1 Artin–Schreier Superelliptic Σ\_3(1,2) Solvability & Normic Conic H\* vs. K\_0((ε)) Contrast],
  [Frontier C Neg · Σ₃ / Wild Defect],
  9,
  [Unconditional Lean],
  [Pub 18/25 · Unc 19/20 · Surp 15/20 · Depth 14/20 · Imp 8/15],
  $ forall p >= 2, m >= 2 (p divides.not m), A,B in K: exists x_1,x_2, x_1^p - x_1 = A x_2^m + B; \
  "normic conic disj. holds in " H^* " yet fails in " K_0 (( epsilon.alt )). $,
  [At Σ\_3(m = 1, d = 2), algebraic curve fibers of higher genus enter the arena. We prove that EVERY genus-≥ 1 Artin–Schreier superelliptic curve x\_1^p − x\_1 = A x\_2^m + B (p ∤ m, m ≥ 2) is unconditionally solvable over every nontrivial char-p Henselian valued field (with exact char-2 binomial correction!), establish a 2-variable smooth curve w-Hensel transfer engine, and uncover a sharp odd-prime normic conic contrast that holds in H\* (Z-group) yet FAILS in iterated Laurent series K\_0((ε))!],
  [Closes a broad genus-≥ 1 family at Σ\_3(1,2) and gives a concrete warning that K\_0((ε)) does NOT faithfully model every Σ\_3(1,2) normic sentence of the saturated model H\*.],
  [For superelliptic curves, rescale x\_2 by a high uniformizer power to force A x\_2^m + B into m\_K or match a shifted p-th power (handling p = 2's binomial coefficient c\_{j2} explicitly); for normic conics, compare quadratic residue classes in Z-group vs. Z × Z iterated Laurent value groups.],
  [100% unconditional in Lean for all primes p ≥ 2 (normic conic contrast for odd primes p ≥ 3), paired with sharp p | m and bounded-x\_2 boundary theorems.],
  [#raw("W9DefectCISeparator.as_superelliptic_curve_universal_solvable") (L3064), #raw("W9DefectCISeparator.normic_conic_disj_holds_on_zgroup") (L3611), #raw("W9DefectCISeparator.normic_conic_disj_fails_in_iterated_laurent") (L3720), #raw("W9DefectCISeparator.noncompact_tame_stratified_sigma3_d2_transfer") (L4014)],
  "/-- **Master Target 2B.3 Theorem — All-Prime Genus-$g \\ge 1$ Artin–Schreier Superelliptic Curve\nUniversal Solvability (All Primes $p \\ge 2$, All $m \\ge 2$ with $p \\nmid m$, Arbitrary Rank!):**\nOver **EVERY** char-`p` Henselian valued field `(M, v)` possessing ANY element `0 < v π₀ < 1`\n(requiring ZERO discreteness, ZERO Archimedeanity, ZERO residue-field assumption — covering\n`H = 𝔽_p(t)^h`, `K₀ = 𝔽_p((t))`, `K₀((ε))`, AND nonstandard `H*` simultaneously!):\nFor **EVERY** `m ≥ 2` with `¬ p ∣ m` (covering supersingular elliptic curves `x₁² + x₁ = A x₂³ + B`\nin char 2, genus-1 curves `x₁³ - x₁ = A x₂² + B` in char 3, and arbitrary genus\n`g = (p - 1)(m - 1)/2 ≥ 1`!), **EVERY** `A ≠ 0`, and **EVERY** `B ∈ M`:\n$$\\exists x_1, x_2 \\in M,\\qquad x_1^p - x_1 = A \\cdot x_2^m + B!!$$ -/\ntheorem as_superelliptic_curve_universal_solvable\n    {M : Type*} [Field M] {ΓM : Type*} [LinearOrderedCommGroupWithZero ΓM]\n    (v : Valuation M ΓM) [HenselianLocalRing (ValRing v)]\n    (p : ℕ) [hp : Fact p.Prime] [CharP M p]\n    {π₀ : M} (hπ₀0 : v π₀ ≠ 0) (hπ₀1 : v π₀ < 1)\n    {m : ℕ} (hm2 : 2 ≤ m) (hndvd : ¬ p ∣ m)\n    {A : M} (hA : A ≠ 0) (B : M) :\n    ∃ x₁ x₂ : M, x₁ ^ p - x₁ = A * x₂ ^ m + B := by",
)

#thm-card(
  "#28",
  "A",
  73,
  [Exact k = 3 S\_4 Stabilizer Phase Transition & Arbitrary Depth-D UT\_{D+1} Nilpotent Tower Decoupling],
  [Frontier C Neg · Σ₃ / Wild Defect],
  6,
  [Unconditional Lean],
  [Pub 17/25 · Unc 20/20 · Surp 16/20 · Depth 13/20 · Imp 7/15],
  $ op("Stab")(R_(upright("Heis")_1), S_(4,k)) " rigid for " k <= 2, "breaks " forall k >= 3; \
  forall D >= 1, upright("UT")_(D+1) " decouples on " K^(p^(2D+3)) without cal(O). $,
  [Seals the entire non-abelian nilpotent-group undecidability track over F\_p((t)): proves an exact k = 3 phase transition where literal Heisenberg stabilizer equality holds for k ≤ 2 and breaks for ALL k ≥ 3 (yet Frobenius-sum laws remain indistinguishable), decouples 5-equation cross-coupled Heisenberg systems over K^{p^{11}}, and generalizes decoupling to ARBITRARY depth-D unipotent towers UT\_{D+1} over K^{p^{2D+3}} for all primes p ≥ 2.],
  [Definitively closes arbitrary-depth unipotent/nilpotent Artin–Schreier coding over F\_p((t)) and reveals a crisp k = 2 vs. k = 3 algebraic transition in Heisenberg stabilizers.],
  [Exhibit explicit Frobenius-sum reciprocals h\_H(p, k) = (∑ t^{-p^j})^{-1} and ray-cancelled witnesses to break k ≥ 3 stabilizers; for arbitrary depth D, use finite (D − 1)-step triangular perturbations and forward m-root absorption (zero infinite series) to decouple UT\_{D+1} towers completely.],
  [100% unconditional in Lean for all primes p ≥ 2 (including char-2 proper S\_4^{(2)}) and all depths D ≥ 1.],
  [#raw("KillHeisCollision.Stab_RHeis1_spoof4_k2_all_odd_p") (L918), #raw("KillHeisCollision.Stab_RHeis1_spoof4_ne_ge3") (L1405), #raw("KillHeisCollision.heis_twoscale_5eq_Kp11") (L2433), #raw("KillHeisCollision.triNilpTower_twoscale_decoupling") (L4015), #raw("KillHeisCollision.heis_ty_pair_trapped") (L4447)],
  "/-- **All-Odd-`p` `k = 2` Exact Stabilizer Collision (`Stab_RHeis1_spoof4_k2_all_odd_p`):**\nUpgrades Wave 4's `d = 9` `[paper + comp.]` check to an unconditional ALL-odd-`p` Lean theorem:\nfor EVERY odd prime `p ≥ 3`,\n`Stab p (RHeis1 p (t^{-p²} + t^{-p})) = Stab p (RHeis1 p (t^{-p²}))`! -/\ntheorem Stab_RHeis1_spoof4_k2_all_odd_p (hp3 : 3 ≤ p) :\n    Stab p (RHeis1 p (HahnSeries.single (-((p ^ 2 : ℕ) : ℤ)) 1 + HahnSeries.single (-(p : ℤ)) 1)) =\n    Stab p (RHeis1 p (HahnSeries.single (-((p ^ 2 : ℕ) : ℤ)) 1)) := by",
)

= Tier B — Sharp Technical, Boundary & Counterexample Theorems (60–71)

#thm-card(
  "#29",
  "B",
  71,
  [Shift-Orbit acl(∅) = F\_p Rigidity, Definable CritStep2Rel Bijection, Σ\_1 Split, & Exact Σ\_2 Transfer Bridge],
  [Frontier A · Tilting / R₁],
  9,
  [Unconditional Lean],
  [Pub 17/25 · Unc 20/20 · Surp 14/20 · Depth 11/20 · Imp 9/15],
  $ op("acl")_(upright("RCrit")_p)( emptyset ) = bb(F)_p; \
  upright("CritStep2Rel") : upright("IsInv2") arrow.r^(tilde.op) upright("SplitIsInv2"); \
  upright("RCrit")_p prec.eq _(Pi _1) R_1^(cal(U)) "and" Sigma _2 arrow.t \/ Pi _2 arrow.b . $,
  [Maps the fine structural contrasts and quantifier-transfer funnel between RCrit p and R\_1: every non-scalar in RCrit p has an infinite shift orbit so acl\_{RCrit p}(∅) = F\_p; at p = 2 the pure-ring formula CritStep2Rel defines an exact bijection IsInvPElem 2 ≃ SplitIsInv2 in BOTH rings; t^{1/2} and α\_0 already split at Σ\_1 inside R\_1; and rcritToUltra is Π\_1-elementary, transferring ALL Σ\_2 upward and reflecting ALL Π\_2 downward.],
  [Pinpoints the exact algebraic-closure contrast between Aut(R\_1) and Aut(RCrit) and narrows Σ\_2-elementarity of RCrit p ↪ R1Ultra p to an exact witness-pullback criterion.],
  [Prove exact strict layer growth minLayer(asExtEmbed a) = minLayer(a) + 1 (leading new term at (pr\_0 + p − 1)/p^{M+1}) to force infinite shift orbits; prove CritStep2Rel bijectivity via char-2 Frobenius surjectivity; force infinite support e\_n = (1/6)(1 − 4^{-(n+1)}) for U^4 = t^{1/2}(1+U); and derive the Σ\_2/Π\_2 transfer bridge directly from existential closedness.],
  [acl(∅) = F\_p and the Π\_1/Σ\_2/Π\_2 bridge hold for all primes p ≥ 2; CritStep2Rel bijection and R1\_t12\_vs\_alpha0\_sigma1\_split are formalized at p = 2.],
  [#raw("W9RCritAcidTest.RCrit_no_nonscalar_shift_invariant_finset") (L4188), #raw("W9RCritAcidTest.asExtEmbed_minLayer_strict_growth") (L3980), #raw("W9RCritAcidTest.isInv2Elem_critStep_bijection_R1_and_RCrit") (L4363), #raw("W9RCritAcidTest.R1_t12_vs_alpha0_sigma1_split") (L4413), #raw("W9RCritAcidTest.rcritToUltra_Sigma2_elementary_iff") (L4578)],
  "/-- **HEADLINE THEOREM 6C ($\\mathrm{acl}_{\\mathrm{RCrit}\\,p}(\\emptyset) = \\mathbb{F}_p$ Rigidity, All Primes $p \\ge 2$):**\nNO non-scalar element of `RCrit p` lies in ANY finite `rcritShift p`-invariant set — in particular,\nNO non-scalar element of `RCrit p` is parameter-free algebraically definable (`acl(∅) = 𝔽_p`)! -/\ntheorem RCrit_no_nonscalar_shift_invariant_finset (p : ℕ) [Fact p.Prime]\n    (S : Finset (RCrit p)) (hinv : ∀ x ∈ S, rcritShift p x ∈ S) :\n    ∀ x ∈ S, ∃ c : ZMod p, x = toRCrit p 0 (mkScalar p c) := by",
)

#thm-card(
  "#30",
  "B",
  71,
  [Exact Coupled Length-2 Artin–Schreier–Witt Image Over Perfect L & B. H. Neumann Abelian Coset Theorem],
  [Frontier B · Perfect L / Wₙ],
  3,
  [Unconditional Lean],
  [Pub 17/25 · Unc 20/20 · Surp 13/20 · Depth 14/20 · Imp 7/15],
  $ op("im")_(℘ _2)(W bar.v_(B^(circle.small))) = a_0 + V^(perp) subset.eq (W_2 (L)\/ ℘ _2 W_2 (L))^m "(exact " bb(Z)\/p^2bb(Z) "-coset)" , quad "failing over " bb(F)_2 ((t)). $,
  [The Wave 3 breakthrough that first broke open length-2 Witt cohomology over perfect rank-1 valued fields: proves the exact Z/p²Z-coset image of coupled W\_2 polynomials via Affine-Slope Automatic Demotion, formalizes B. H. Neumann's abelian group coset-covering lemma for mixed positive/negative Boolean combinations, and contrasts with the exact failure over imperfect F\_2((t)).],
  [Launched the entire all-length Witt vector classification program and contributed a clean, standalone Lean formalization of B. H. Neumann's abelian coset-covering theorem reused across Frontiers A and B.],
  [Track the length-2 Witt carry polynomial and prove that whenever the top coordinate collapses on a ball, automatic slope demotion reduces the carry to a linear Z/pZ constraint; pair with B. H. Neumann's covering lemma for finite unions of cosets.],
  [100% unconditional in Lean for all primes p ≥ 2; subsequently generalized to all lengths n ≥ 1 in Wave 5–9.],
  [#raw("PerfectWittLengthTwo.exact_coupled_W2_image") (L3947), #raw("PerfectWittLengthTwo.bh_neumann_abelian_cosets") (L4467), #raw("PerfectWittLengthTwo.exact_coupled_W2_mixed_boolean_iff") (L4631), #raw("PerfectWittLengthTwo.imperfect_F2_W2_not_hit_V_one") (L5158)],
  "/-- **MAIN THEOREM (OPTION A — Full Survival of Coupled `W_2` Coset Image over Perfect `L`):**\nOver ANY perfect rank-1 valued field `(L, v)` of characteristic `p` with `𝔪_L ⊆ ℘_1(L)` and\nnontrivial valuation (covering both `𝔽_q((t))^perf` and `\\widehat{𝔽_q((t))^perf}`), the joint image\nof `m` arbitrary coupled polynomial length-2 Witt rows `W_1(x), ..., W_m(x) ∈ W_2(L[X])` on an open\nball `B°(x₀, r)` in `(W_2(L) / ℘_2(W_2(L)))^m` is **EXACTLY** the `ℤ/p^2ℤ`-submodule coset cut out by\n`w2CollapsedSubmodule v p (fun i => w2Shift (W i) x₀) r`! -/\ntheorem exact_coupled_W2_image\n    (hHensel : ∀ u : L, v u < 1 → InWP p u)\n    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)\n    {m : ℕ} (W : Fin m → W2 (Polynomial L)) (x₀ : L) (r : ℝ) (ξ : Fin m → W2 L) :\n    (∃ x : L, HasValGt v (x - x₀) r ∧ ∀ i : Fin m, W2Eq p (w2Eval (W i) x) (ξ i)) ↔\n    (∀ c ∈ w2CollapsedSubmodule v p (fun i => w2Shift (W i) x₀) r,\n      W2Eq p (w2LinComb p (fun i => w2Eval (W i) x₀) c) (w2LinComb p ξ c)) := by",
)

#thm-card(
  "#31",
  "B",
  70,
  [Global 2-Variable Polynomial Graphs, Wild Inseparable Lines, & Central / 3-Line Triangle Arrangements (All W\_n)],
  [Frontier B · Perfect L / Wₙ],
  9,
  [Unconditional Lean],
  [Pub 17/25 · Unc 20/20 · Surp 12/20 · Depth 14/20 · Imp 7/15],
  $ forall p >= 2, n >= 1, G in {Y-P(X), a Y^(p^k)+b X^(p^k)+c, product (a_j X+b_j Y), X Y(X+Y-1)}: \
  op("im")_(℘ _n)(W bar.v_(L^2 without V(G))) " finite union of cosets." $,
  [Proves complete global L² \\ {G = 0} all-length W\_n finite-union-of-cosets classifications for four sweeping 2-variable families WITHOUT needing IsHenselianVal v: arbitrary polynomial graphs Y − P(X), wild purely inseparable curves a Y^{p^k} + b X^{p^k} + c, arbitrary finite central hyperplane arrangements ∏(a\_j X + b\_j Y), and the non-concurrent 3-line triangle arrangement X·Y·(X + Y − 1).],
  [Demonstrates that non-concurrent intersections and arbitrary wild purely inseparable multiplicities do not break global all-length Artin–Schreier–Witt finiteness over perfect valued fields.],
  [Straighten polynomial graphs via Laurent shearing, factor inseparable lines via Frobenius inverse \[PerfectRing L p\], project central arrangements to 1D projective ratios plus residue balls, and decompose the non-concurrent triangle into 9 normal-crossing valuation strata grouped into 7 charts.],
  [100% unconditional in Lean for all primes p ≥ 2 and all n ≥ 1; Graphs and Wild Inseparable Lines need only hFinRes, while Central and Triangle Arrangements use hFinResidue (all without IsHenselianVal v).],
  [#raw("W9PerfectWnGlobalBivar.rat2_poly_graph_global_finite_union_cosets_Wn") (L7267), #raw("W9PerfectWnGlobalBivar.rat2_wild_inseparable_line_global_finite_union_cosets_Wn") (L7408), #raw("W9PerfectWnGlobalBivar.rat2_central_hyperplane_arr_global_finite_union_cosets_Wn") (L7568), #raw("W9PerfectWnGlobalBivar.rat2_triangle_hyperplane_arr_global_finite_union_cosets_Wn") (L9031)],
  "/-- **THEOREM 4A (Arbitrary Polynomial-Graph Curve `G(X, Y) = Y - P(X)`, ALL `n ≥ 1`, ALL `p ≥ 2`!):**\nFor ANY 1-variable polynomial `P : Polynomial L` of arbitrary degree, under ONLY `PerfectRing L p`,\n`hHensel`, `hNontriv`, `hFinRes` (NO `IsHenselianVal v` and NO `hFinResidue`!), the global\n$W_n$-image of ANY rational Witt tuple `W : Fin m → Wn p n (Localization.Away (Y - P(X)))` on\n`{(x, y) ∈ L² | y ≠ P(x)}` is a **FINITE UNION OF AFFINE `ℤ/p^nℤ`-COSETS**! -/\ntheorem rat2_poly_graph_global_finite_union_cosets_Wn [PerfectRing L p]\n    (hHensel : ∀ u : L, v u < 1 → InWP p u)\n    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)\n    (hFinRes : ∃ S : Finset L, ∀ u : L, HasValGe v u 0 → ∃ s ∈ S, ASEq p u s)\n    {n m : ℕ} (hn : 1 ≤ n) (P : Polynomial L)\n    (W : Fin m → Wn p n (Localization.Away\n      (MvPolynomial.X (1 : Fin 2) - Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) P))) :\n    let G : MvPolynomial (Fin 2) L :=\n      MvPolynomial.X (1 : Fin 2) - Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) P\n    IsFiniteUnionAffineCosetsWn p fun ξ =>\n      ∃ (x y : L) (hG : MvPolynomial.eval ![x, y] G ≠ 0),\n        ∀ i : Fin m, WnEq p n (mvPolyLocWnEval p (W i) hG) (ξ i) := by",
)

#thm-card(
  "#32",
  "B",
  69,
  [Explicit All-Prime IP & TP\_2 in R\_1 via 3-Parameter Heisenberg Coupling & Depth-3 Washout],
  [Frontier A · Tilting / R₁],
  4,
  [Constructive Refutation],
  [Pub 18/25 · Unc 20/20 · Surp 15/20 · Depth 10/20 · Imp 6/15],
  $ forall p >= 2: R_1 " has explicit 3-param Heisenberg " upright("IP") " and " upright("TP")_2; \
  "no " upright("Aut")(R_1) "-invariant monomials, depth-3 washout." $,
  [Establishes that the truncated perfectoid ring R\_1 itself is model-theoretically wild: a 3-parameter Heisenberg Artin–Schreier formula already witnesses BOTH the Independence Property (IP) and TP\_2 inside R\_1 for every prime p ≥ 2, while Nottingham automorphisms destroy all automorphism-invariant monomials and depth-3 Heisenberg valuation filters wash out completely.],
  [Refutes any hope of NIP/NTP\_2 classification for R\_1 and rules out Pheidas-style unit-filter undecidability attacks inside R\_1 across all primes.],
  [Construct explicit ray-pinned critical elements in R\_1 whose Heisenberg commutator recovers arbitrary subset membership (IP) and 2-inconsistent arrays (TP\_2); build genuine Nottingham automorphisms nottAut shifting every non-scalar monomial and collapsing Pheidas unit/tail filters.],
  [100% unconditional in Lean for all primes p ≥ 2 (tail filter F\_2 collapse formalized at p = 2).],
  [#raw("HeisenbergPerfectR1.R1_heisenberg_IP_shattering") (L1855), #raw("HeisenbergPerfectR1.R1_heisenberg_TP2_array") (L2203), #raw("R1UnitFilterDepth3.R1_no_aut_invariant_monomials") (L2310), #raw("R1UnitFilterDepth3.R1_heisenberg_depth_d_val_washout") (L2518), #raw("R1UnitFilterDepth3.R1_pheidas_unit_filter_F1_collapse") (L3234)],
  "/-- **PART II — THEOREM 4A (All-Prime Independence Property (IP) Shattering in $R_1$):**\nFor EVERY prime $p$ and EVERY $N : \\mathbb{N}$, there exist explicit Row-1 targets\n$c_1 : \\mathrm{Fin}\\,N \\to R_1$ such that for EVERY subset $S : \\mathrm{Fin}\\,N \\to \\mathrm{Bool}$,\nthere exists ONE deep $c_2 \\in R_1$ ($\\mathrm{supp}(c_2) \\subseteq [1 - 1/p, \\infty)$) satisfying\n$$\\forall i : \\mathrm{Fin}\\,N,\\quad\n\\Bigl(\\exists z_1\\, z_2 \\in R_1,\\; \\mathcal{A}_{t^{1 - 1/p}}(z_1) \\equiv c_1(i) \\land\n\\mathcal{A}_{t^{1 - 1/p}}(z_2) \\equiv z_1 c_2 \\pmod t\\Bigr) \\iff S(i) = \\mathrm{true}!$$\nHence the pure binary Heisenberg relation $E(c_1, c_2)$ has the **Independence Property (IP)**\ninside $\\mathrm{Th}(R_1)$ (so $\\mathrm{Th}(R_1)$ is **NOT NIP**)! -/\ntheorem R1_heisenberg_IP_shattering (p : ℕ) [Fact p.Prime] (N : ℕ) :\n    let β : HSeries p := tQ p (1 - (1 : ℚ) / (p : ℚ))\n    ∃ c₁ : Fin N → HSeries p, (∀ i : Fin N, InR1 p (c₁ i)) ∧\n      ∀ S : Fin N → Bool, ∃ c₂ : HSeries p, InR1 p c₂ ∧\n        (∀ q ∈ c₂.support, 1 - (1 : ℚ) / (p : ℚ) ≤ q) ∧\n        ∀ i : Fin N,\n          (∃ z₁ z₂ : HSeries p, InR1 p z₁ ∧ InR1 p z₂ ∧\n            TruncEq (asOp p β z₁) (c₁ i) ∧ TruncEq (asOp p β z₂) (z₁ * c₂)) ↔ S i = true := by",
)

#thm-card(
  "#33",
  "B",
  69,
  [Exact All-Prime Closed Form for Derivative-Free Moore-Gram Valuation Excess on Kuhlmann Defect],
  [Frontier C Pos · d ≥ 4 LU / Unwinding],
  8,
  [Unconditional Lean],
  [Pub 18/25 · Unc 20/20 · Surp 14/20 · Depth 10/20 · Imp 7/15],
  $ E_k = frac(p^(2k)-1, p^(k+1)(p+1)), wide mu _m = frac((p^m-1)(p^(m-1)-1), p^(2m)(p^2-1)) --> frac(1, p(p^2-1)) quad ( forall p >= 2). $,
  [Inspired by Alpöge's determinant methods and dreamer-bee's experiments, we prove the exact all-prime closed form for the derivative-free Moore-Gram Valuation Excess along Kuhlmann's Artin–Schreier defect tower: E\_k = (p^{2k} − 1)/(p^{k+1}(p + 1)) and normalized excess μ\_m → 1/(p(p² − 1)) (1/6 at p = 2, 1/24 at p = 3) — paired with an honest sharpness theorem proving E\_1 = 1 \> 0 already occurs on defectless DVR partial sums.],
  [Provides an exact, derivative-free characteristic-p quantitative invariant for Artin–Schreier defect approximations together with an immediate calibration showing why asymptotic limit rate (not mere positivity) matters.],
  [Evaluate exact non-Archimedean valuations of Moore-matrix combinations with strictly decreasing tail valuations, sum the resulting double geometric series in closed form over Q, and exhibit an explicit defectless DVR partial sum with E\_1 = 1 \> 0.],
  [100% unconditional in Lean for all primes p ≥ 2; honestly records that E\_1 \> 0 does not alone separate defect from defectless partial sums.],
  [#raw("W8PopescuSmoothInd.kuhlmann_moore_step_excess_closed_form") (L870), #raw("W8PopescuSmoothInd.kuhlmann_moore_total_excess_and_limit") (L884), #raw("W8PopescuSmoothInd.moore_excess_pos_on_defectless_partial_sums") (L992)],
  "/-- **Headline Bonus Theorem 2 — Exact Closed-Form Step-$k$ Moore-Gram Excess on Kuhlmann Defect (ALL Primes $p \\ge 2$!):**\n$$E_k = \\frac{p^{2k} - 1}{p^{k+1}(p + 1)} \\qquad (\\forall k \\ge 0).$$ -/\ntheorem kuhlmann_moore_step_excess_closed_form (p k : ℕ) [hp : Fact p.Prime] :\n    letI : NeZero p := ⟨hp.out.ne_zero⟩\n    mooreStepExcess (kuhlmannCombVal p k) (-(1 : ℚ) / p) =\n      ((p : ℚ) ^ (2 * k) - 1) / ((p : ℚ) ^ (k + 1) * ((p : ℚ) + 1)) := by",
)

#thm-card(
  "#34",
  "B",
  68,
  [Ferocious Coarsening Parity, Derivative Non-Cancellation, REL Counterexample, & Hahn Truncation Invariance],
  [Frontier C Pos · d ≥ 4 LU / Unwinding],
  3,
  [Unconditional Lean],
  [Pub 18/25 · Unc 19/20 · Surp 14/20 · Depth 11/20 · Imp 6/15],
  $ k_(w_(upright("std"))) tilde.equiv bb(F)_p ((t)); \
  "ferocious " deg p " derivative non-cancellation" ; \
  "REL fails on Frobenius-AS pair" . $,
  [Formalizes the standard coarsening of saturated models of F\_p((t)) (proving residue field k\_w ≅ F\_p((t)) and Cartier orthogonality), proves derivative non-cancellation for degree-p ferocious polynomials, exhibits an explicit counterexample to naive REL (Residue Elimination / Lifting) via Frobenius-AS pairs, and proves that passing to a Hahn composite valuation leaves the truncation ring invariant.],
  [Supplies the foundational Lean library for coarsening and Cartier coordinates in characteristic-p valued fields (imported by Waves 6–9) and kills naive REL-based AKE reductions.],
  [Construct the exact standard coarsening valuation stdCoarsen and ring isomorphism from its residue field to LaurentSeries F\_p, prove non-Archimedean Cartier orthogonality, evaluate formal derivatives of ferocious polynomials mod the coarse maximal ideal, and exhibit the explicit REL obstruction.],
  [100% unconditional in Lean for all primes p ≥ 2.],
  [#raw("FerociousAKE.stdCoarsenResFieldEquivLaurentSeries") (L979), #raw("FerociousAKE.ferocious_poly_deriv_noncancellation") (L1784), #raw("FerociousAKE.rel_obstruction_frob_as_pair") (L2059), #raw("FerociousAKE.hahnExtension_truncation_ring_equiv") (L2529), #raw("FerociousAKE.val_cartier_eq_exists_max") (L1067)],
  "/-- **Coarsening Parity Theorem — Canonical Residue Field Isomorphism $k_w \\simeq_{+*} \\mathbb{F}_p((t))$:**\nFor every char-$p$ valued field $(M, v)$ with maximal uniformizer $t$, residue field $\\mathbb{F}_p$,\nand countable digit-realization ($\\aleph_1$-saturation) — covering BOTH nonstandard\n$N \\succ \\mathbb{F}_p((t))$ AND $\\aleph_1$-saturated $H^* \\succ \\mathbb{F}_p(t)^h$ — the\ncoarsened residue field $\\mathrm{ResField}(w)$ is canonically ring-isomorphic to\n`LaurentSeries (ZMod p)`. -/\nnoncomputable def stdCoarsenResFieldEquivLaurentSeries\n    {t : K} (ht_ne : v t ≠ 0) (ht_lt : Units.mk0 (v t) ht_ne < 1)\n    (hγ_max : ∀ γ : ValGroup Γ₀, γ < 1 → γ ≤ Units.mk0 (v t) ht_ne)\n    (hres : ∀ x : K, v x ≤ 1 → ∃ c : ZMod p, v (x - liftZMod K p c) < 1)\n    (hsat : ∀ c : ℕ → ZMod p, ∃ b : ValRing v, ∀ m : ℕ,\n      v ((b : K) - ∑ i ∈ Finset.range m, liftZMod K p (c i) * t ^ i) ≤ v t ^ m) :\n    ResField (stdCoarsen v ht_ne ht_lt hγ_max) ≃+* LaurentSeries (ZMod p) :=",
)

#thm-card(
  "#35",
  "B",
  68,
  [Exact Coupled Polynomial W\_1 Affine Image Over Perfect L vs. Imperfect F\_3((t)) Quadratic Hypersurface],
  [Frontier B · Perfect L / Wₙ],
  1,
  [Unconditional Lean],
  [Pub 17/25 · Unc 20/20 · Surp 14/20 · Depth 11/20 · Imp 6/15],
  $ "Perfect " L: op("im")_(℘)((f_1, dots ,f_m) bar.v_(B^(circle.small))) = a_0 + V^(perp); \
  bb(F)_3 ((t)): (t^(-1)x, t^(-2)x^2) " is strictly non-affine." $,
  [The Wave 1 cornerstone of Frontier B: for any tuple of univariate polynomials over a perfect rank-1 Henselian valued field (L, v), the joint Artin–Schreier image on any open ball is a SINGLE exact F\_p-affine coset, contrasting sharply with the imperfect field F\_3((t)) where (t^{-1}x, t^{-2}x²) already cuts out a curved non-affine quadratic hypersurface!],
  [Cleanly establishes the fundamental perfection-driven affine rigidity principle that scaled across Waves 1–9 all the way to multivariable all-length W\_n rational curves.],
  [Reduce each polynomial via asReduce into prime-to-p degrees, use perfection (p-th root extraction) to decouple independent prime-to-p monomials on open balls by valuation dominance, and contrast directly with the rigid quadratic residue identity over imperfect F\_3((t)).],
  [100% unconditional in Lean for all primes p ≥ 2 and all tuple sizes m ≥ 1.],
  [#raw("CoupledArtinSchreier.exact_coupled_AS_image") (L3435), #raw("CoupledArtinSchreier.imperfect_F3_quadratic_coupling") (L3832), #raw("CoupledArtinSchreier.imperfect_F3_non_affine") (L3944)],
  "/-- **MAIN THEOREM — Exact Joint Image of Coupled Polynomial Artin–Schreier Rows:**\nOver any perfect rank-1 valued field `(L, v)` of characteristic `p` with `𝔪_L ⊆ wp(L)` and\nnontrivial valuation (including the completed perfection `widehat{𝔽_q((t))^perf}` and Henselian\nperfection `𝔽_q((t))^perf`), the joint image of `m` coupled polynomial Artin–Schreier rows\n`f_1(x), ..., f_m(x)` on an open ball `B°(x₀, r)` in `(L / wp(L))^m` is **EXACTLY** the affine\n`𝔽_p`-subspace defined by the collapsed subspace `V(x₀, r)`:\n`∀ c ∈ V(x₀, r), ∑ c_i [f_i(x)] = [∑ c_i f_i(x₀)]`! -/\ntheorem exact_coupled_AS_image\n    (hHensel : ∀ u : L, v u < 1 → InWP p u)\n    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)\n    {m : ℕ} (f : Fin m → Polynomial L) (x₀ : L) (r : ℝ) (α : Fin m → L) :\n    (∃ x : L, HasValGt v (x - x₀) r ∧ ∀ i : Fin m, ASEq p ((f i).eval x) (α i)) ↔\n    (∀ c ∈ collapsedSubspace v p (fun i => shiftPoly (f i) x₀) r,\n      ASEq p (∑ i : Fin m, zcast p (c i) * (f i).eval x₀)\n             (∑ i : Fin m, zcast p (c i) * α i)) := by",
)

#thm-card(
  "#36",
  "B",
  67,
  [Pole-Heisenberg Quotient-Descent Threshold, All-Length 2-Var Surjectivity, & Anisotropic Quadratic Multi-Coset Break],
  [Frontier B · Perfect L / Wₙ],
  8,
  [Unconditional Lean],
  [Pub 17/25 · Unc 20/20 · Surp 14/20 · Depth 10/20 · Imp 6/15],
  $ ℘ (z_1)=x^(-1)- alpha , z_1 x equiv _(℘) beta " jumps at " v( alpha )=0; \
  (x^(-1),y^(-1),(x-y)^(-1)) " " W_n "-surj. on " frak(m)_L^2 without Delta . $,
  [Charts the sharp intermediate layers of Frontier B's 4-layer hierarchy: a 2-step pole-Heisenberg system on m\_L \\ {0} exhibits a sharp threshold at v(α) = 0 breaking descent to (L/℘(L))²; the 3-pole 2-variable map (x^{-1}, y^{-1}, (x − y)^{-1}) is ALREADY all-length W\_n-surjective on m\_L² \\ {x = y}; and anisotropic quadratic denominators X² + aXY + bY² produce genuine multi-coset finite unions (strictly non-affine yet tame).],
  [Pinpoints the exact boundary between single-coset affineness (Layer 0), multi-coset finite unions (Layer 1), and quotient-descent failure (Layer 2) in characteristic-p Artin–Schreier–Witt theory.],
  [For pole-Heisenberg, contrast α\_1 = 0 vs. α\_2 = ℘(π^{-1}) to witness quotient-descent failure without any Hensel-root hypothesis; for (x^{-1}, y^{-1}, (x − y)^{-1}), perform explicit W\_n ball perturbations along x − y; for anisotropic quadratics, partition by residual valuation cones.],
  [100% unconditional in Lean for all primes p ≥ 2 (and all Witt lengths n ≥ 1 for rat2\_invX\_invY\_invXsubY\_mL\_surjective\_Wn).],
  [#raw("W7PerfectGlobal.pole_heisenberg_punctured_mL_sharp_threshold") (L4930), #raw("W8PerfectRationalWn.rat2_invX_invY_invXsubY_mL_surjective_Wn") (L8239), #raw("W8PerfectRationalWn.rat2_anisotropic_denom_finite_union_cosets") (L8510), #raw("W8PerfectRationalWn.rat2_X_Y_XdivWpYsubX_surjective") (L7845)],
  "/-- **THEOREM 4C (Pole-Heisenberg Sharp Valuation Threshold on `𝔪_L \\ {0}` & Failure of Quotient Descent):**\nOver ANY perfect rank-1 char-`p` valued field `(L, v)` with `𝔪_L ⊆ ℘(L)` and nontrivial valuation\n(ALL primes `p ≥ 2`, ZERO Hensel-root hypothesis!), consider the 2-step coupled pole-Heisenberg system\non the punctured ball `x ∈ 𝔪_L \\ {0}`:\n$$\\wp(z_1) = x^{-1} - \\alpha, \\qquad z_1 x \\equiv_{\\wp} \\beta.$$\n1. **Integer Regime (`v(α) ≥ 0`):** The Row-2 image is the **exact singleton `{[0]}`** (`β ∈ ℘(L)`).\n2. **Pole Regime (`v(α) < 0`):** The Row-2 image **SURJECTS ONTO ALL OF `L / ℘(L)`**!\n   (Proved uniformly via `k = 3`, `u = -(α^{1/p} + α^{1/p²} + α^{1/p³})`, `C = α^{1/p³}`,\n   `r_δ = (3/4)(p² - 2) η` + linear open-ball surjectivity on `δ ↦ (u/C² - (u/C²)^{1/p}) δ`!)\n3. **Failure of Quotient Descent to `(L / ℘(L))²`:** Even though `α₁ = 0` and `α₂ = ℘(π⁻¹)` represent\n   the **EXACT SAME class `[0] ∈ L / ℘(L)`**, `α₁` collapses Row 2 to `{[0]}` while `α₂` surjects\n   Row 2 onto ALL of `L / ℘(L)`! -/\ntheorem pole_heisenberg_punctured_mL_sharp_threshold [PerfectRing L p]\n    (hHensel : ∀ u : L, v u < 1 → InWP p u)\n    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1) :\n    (∀ α : L, HasValGe v α 0 →\n      ∀ β : L, (∃ x z₁ : L, x ≠ 0 ∧ HasValGt v x 0 ∧ wp p z₁ = x⁻¹ - α ∧ ASEq p (z₁ * x) β) ↔\n        InWP p β) ∧\n    -- ...",
)

#thm-card(
  "#37",
  "B",
  66,
  [All-Prime Henselian Rank-2 Drinfeld Module Ore Factorization & Reduction to 2-Step Heisenberg],
  [Frontier C Neg · Σ₃ / Wild Defect],
  4,
  [Unconditional Lean],
  [Pub 18/25 · Unc 19/20 · Surp 13/20 · Depth 11/20 · Imp 5/15],
  $ phi _T = psi _2 circle.small psi _1 " in " K{ tau } "(all " p >= 2 ")" ==> (y in op("im")( phi _T) \
  <==> "2-step Heisenberg predicate" ). $,
  [Rank-2 Drinfeld modules were the last pure characteristic-p arithmetic-geometry escape hatch for encoding undecidability into F\_p((t)) after Tate curves collapsed. We prove an all-prime Henselian Ore polynomial factorization φ\_T = ψ\_2 ∘ ψ\_1 over K, reducing Drinfeld module image membership EXACTLY to 2-step Heisenberg Artin–Schreier predicates and establishing deep O\_K Delta-erasure.],
  [An attractive standalone characteristic-p arithmetic theorem showing rank-2 Drinfeld operators over Henselian Laurent fields factor completely in the Ore ring and yield no new definability beyond Heisenberg.],
  [Solve the noncommutative twisted-polynomial Riccati equation via Henselian contraction to extract a unique Ore unit factoring φ\_T = ψ\_2 ∘ ψ\_1, match the resulting 2-step linear-Frobenius tower to a Heisenberg predicate, and show Carlitz/O\_K slices erase the discriminant Delta.],
  [100% unconditional in Lean for all primes p ≥ 2.],
  [#raw("DrinfeldRankTwo.drinfeld_ore_factorization") (L474), #raw("DrinfeldRankTwo.drinfeld_mem_range_iff_heisenberg") (L552), #raw("DrinfeldRankTwo.drinfeld_OK_carlitz_erasure_charTwo") (L1291), #raw("DrinfeldRankTwo.drinfeld_nonsplit_single_slope_rigidity") (L1309)],
  "/-- **THEOREM (Unconditional All-Prime Tate–Drinfeld Ore Factorization in $K\\{\\tau\\}$):**\nOver ANY Henselian valued field $(K, v)$ of characteristic $p$, for ANY rank-2 Drinfeld operator\n$\\phi_T(X) = \\theta X + g X^p + \\Delta X^{p^2}$ in the split-slope regime\n$v(\\Delta \\theta^p) < v(g^{p+1})$ (with $g \\ne 0$), there exist $U \\in 1 + \\mathfrak{m}$,\n$\\gamma = (\\theta/g) U$, and $\\alpha = g / U$ such that\n$$\\phi_T(X) = \\alpha \\cdot (\\gamma X + X^p) + \\Delta \\cdot (\\gamma X + X^p)^p$$\nfor ALL $X \\in K$! -/\ntheorem drinfeld_ore_factorization (p : ℕ) [Fact p.Prime] [CharP K p]\n    {θ g Δ : K} (hg : g ≠ 0) (hsplit : v (Δ * θ ^ p) < v (g ^ (p + 1))) :\n    ∃ U : K,\n      let lam := Δ * θ ^ p / g ^ (p + 1)\n      let γ := (θ / g) * U\n      let α := g / U\n      v (U - 1) < 1 ∧\n      v U = 1 ∧\n      U ≠ 0 ∧\n      lam * U ^ (p + 1) - U + 1 = 0 ∧\n      v (U - 1) = v lam ∧\n    -- ...",
)

#thm-card(
  "#38",
  "B",
  65,
  [Perfectoid Coarsening Hasse–Arf Floor, 6-Regime R\_1 vs. R\_Hahn Classification, & Degree-4 Moore F\_4-Ray Wall],
  [Frontier A · Tilting / R₁],
  3,
  [Unconditional Lean],
  [Pub 17/25 · Unc 19/20 · Surp 13/20 · Depth 10/20 · Imp 6/15],
  $ v(cal(D)_(upright("AS"))) >= "Hasse–Arf floor" ; \
  "degree-4 Moore " bb(F)_4 "-ray obstruction separates " R_1 " at " v(c_2) = 1\/2. $,
  [Establishes the early Frontier A bedrock: proves the exact Hasse–Arf different floor refuting naive Wild\_1 perfectoid bounds, classifies all 6 valuation regimes of coupled Artin–Schreier equations in R\_1 vs. R\_Hahn, and discovers the degree-4 Moore polynomial F\_4-ray obstruction separating R\_1 from binary-AS-closed rings.],
  [Seeded the entire Frontier A non-model-completeness and irreducible Frobenius-Moore program (ThetaMoore4 → ThetaFrob).],
  [Compute exact different valuations from Artin–Schreier root separations, characterize the critical kernel in R\_1, and construct an F\_4-valued telescoping ray functional obstructing degree-4 Moore splitting at the critical threshold.],
  [100% unconditional in Lean (Hasse–Arf floor and critical kernel for all primes p ≥ 2; explicit degree-4 Moore separation at p = 2, later generalized to all primes and degrees in Wave 9).],
  [#raw("PerfectoidCoarsening.artin_schreier_different_floor") (L1637), #raw("BoundedASOverR1.moore4_double_critical_separation") (L4139), #raw("BoundedASOverR1.R1_critical_kernel_eq") (L4291), #raw("BoundedASOverR1.nested_heisenberg_deep_separation_F2") (L4381)],
  "theorem artin_schreier_different_floor\n    (v : Valuation K Γ₀) (vE : Valuation E Γ₀)\n    (hv_ext : ∀ x : K, vE (algebraMap K E x) = v x)\n    (p : ℕ) [hp : Fact p.Prime] [CharP K p] [CharP E p]\n    {t : K} (ht_pos : 0 < v t) (ht_lt : v t < 1)\n    {r : ℕ} (hr_pos : 1 ≤ r) (hr_ndvd : ¬ p ∣ r)\n    {α πE u₀ : E}\n    (hα : α ^ p - α = algebraMap K E (t ^ r)⁻¹)\n    (hπE_pow : vE πE ^ p = v t)\n    (hβ_fac : α⁻¹ = u₀ * πE ^ r)\n    (hu₀_val : vE u₀ = 1)\n    (σ : E ≃ₐ[K] E)\n    (hσ_val : ∀ x : E, vE (σ x) = vE x)\n    (hσ_α : σ α = α + 1)\n    (hσ_u₀ : vE (σ u₀ - u₀) ≤ vE (σ πE - πE))\n    (hσ_πE_lt : vE (σ πE - πE) < vE πE) :\n    vE (σ πE - πE) = vE πE ^ (r + 1) ∧\n    ∀ (c : ℕ → K), (∀ j < p, v (c j) ≤ 1) →\n    -- ...",
)

#thm-card(
  "#39",
  "B",
  64,
  [Two-Scale Reciprocal-Linear Decoupling Hierarchy (W\_1 on K^{p^6}, W\_2 on K^{p^{12}}, Heisenberg on K^{p^{10}})],
  [Frontier C Neg · Σ₃ / Wild Defect],
  4,
  [Unconditional Lean],
  [Pub 16/25 · Unc 20/20 · Surp 12/20 · Depth 11/20 · Imp 5/15],
  $ W_1 " on " K^(p^6) without cal(O), quad upright("Heis")_3 " (4-eq) on " K^(p^(10)) without cal(O), quad W_2 " on " K^(p^(12)) without cal(O): \
  "full two-scale decoupling & spoof indistinguishability." $,
  [Kills the Pheidas/Videla-style moving-multiplier undecidability strategy across length-1 Artin–Schreier, length-2 Witt vectors, scale-locked cones, and 4-equation non-abelian Heisenberg systems over F\_p((t)): in every case, two-scale reciprocal-linear perturbations decouple the coupled equations completely on deep Frobenius powers K^{p^6}, K^{p^{10}}, K^{p^{12}} \\ O.],
  [Provides a systematic, uniform no-go engine showing why classical p-power multiplier codings collapse over F\_p((t)) across W\_1, W\_2, and Heisenberg.],
  [Introduce an auxiliary two-scale parameter splitting valuation bands cleanly so Henselian m-root absorption absorbs cross-couplings while keeping the spoof exponent intact, yielding unconditional decoupling across all primes p ≥ 2.],
  [100% unconditional in Lean across all primes p ≥ 2.],
  [#raw("MovingMultiplierAS.twoscale_reciprocal_linear_decoupling") (L2242), #raw("WittLengthTwoAS.w2_twoscale_bundle_Kp12") (L4275), #raw("HeisenbergImperfectAS.heis_twoscale_4eq_Kp10") (L2163), #raw("LockedScaleAS.spoof4_Ry_exact_collapse") (L2563)],
  "/-- **Theorem 5b (Two-Scale Reciprocal-Linear Frobenius–Moore Decoupling)**:\nFor ANY `y = y_base^{p^4}` (pole depth `D = p^4 d_y`) and ANY outer commitment `u = u_base^{p^4}`\n(pole depth `U = p^4 d_u`) with `d_u ≥ 8 + 16 * p * (d_y + B)`, and ANY four targets\n`β₁, β₂, β₃, β₄ ∈ K` of pole depth `≤ B`, there exists a single `w ∈ K^×` with `w.order < u.order`\nsimultaneously solving ALL FOUR linear + reciprocal Artin–Schreier equations:\n`[w] = [β₁]`, `[y w] = [β₂]`, `[u² w⁻¹] = [β₃]`, and `[y u² w⁻¹] = [β₄]`. -/\ntheorem twoscale_reciprocal_linear_decoupling\n    {y_base u_base : K p} {d_y d_u B : ℕ}\n    (hdy : 1 ≤ d_y) (hyb : y_base ≠ 0) (hyb_ord : y_base.order = -(d_y : ℤ))\n    (hub : u_base ≠ 0) (hub_ord : u_base.order = -(d_u : ℤ))\n    (hdu_large : 8 + 16 * p * (d_y + B) ≤ d_u)\n    {β₁ β₂ β₃ β₄ : K p}\n    (hβ₁ : wt (-(B : ℤ)) ≤ β₁.orderTop) (hβ₂ : wt (-(B : ℤ)) ≤ β₂.orderTop)\n    (hβ₃ : wt (-(B : ℤ)) ≤ β₃.orderTop) (hβ₄ : wt (-(B : ℤ)) ≤ β₄.orderTop) :\n    ∃ w : K p, w ≠ 0 ∧ w.order < (u_base ^ (p ^ 4)).order ∧\n      ASEq p w β₁ ∧\n      ASEq p (y_base ^ (p ^ 4) * w) β₂ ∧\n      ASEq p ((u_base ^ (p ^ 4)) ^ 2 * w⁻¹) β₃ ∧\n    -- ...",
)

#thm-card(
  "#40",
  "B",
  63,
  [Split-Multiplicative Tate Curve p^k-Descent Closure, Char-2 Node Law, & 1-Line All-Prime ∃-Valuation Definition],
  [Frontier C Neg · Σ₃ / Wild Defect],
  2,
  [Unconditional Lean],
  [Pub 16/25 · Unc 20/20 · Surp 12/20 · Depth 10/20 · Imp 5/15],
  $ "Tate " p^k "-descent indistinguishable on " E_a (bb(F)_p ((t))); \
  v(x) <= 1 <==> exists z, z^p - z = t x^p ( forall p >= 2, "zero division" ). $,
  [Closes the Tate-curve divisibility and p^k-descent undecidability track (Frontiers Neg-B & N2) across all primes — proving Verschiebung surjectivity on formal groups, Q\_p characteristic-independence litmus walls, and exact node-chart indistinguishability — paired with dreamer-bee's elegant 1-line all-prime existential definition of the valuation ring: v(x) ≤ 1 ↔ ∃z, z^p − z = t·x^p.],
  [Closes the elliptic-curve divisibility/descent route to undecidability of F\_p((t)) and contributes an exceptionally slick uniform all-prime existential definition of O\_K.],
  [Lift formal-group Verschiebung by Henselian iteration in chars 2 and 3, construct all-N Kummer spoofs exploiting torsion-freeness of principal units in char p, and note that v(t x^p) = 1 + p v(x) \> 0 iff v(x) ≥ 0 for the 1-line Artin–Schreier valuation definition.],
  [100% unconditional in Lean across all primes p ≥ 2 (with explicit char-2 and char-3 Verschiebung proofs).],
  [#raw("TateDescentN2.verschiebungCharTwo_surjective") (L278), #raw("TateDescentN2.divisible_vs_nondivisible_pk_descent_indistinguishable") (L1082), #raw("TateCurveDivisibility.charP_kummer_spoof") (L2008), #raw("DreamerW7Theorems.mem_valRing_iff_exists_wp_t_frob") (L203)],
  "/-- **Theorem (Unconditional Surjectivity of $V_2 : E_{a^2}(K) \\twoheadrightarrow E_a(K)$):**\nOver ANY Henselian valued field $(K, v)$ of characteristic $2$ and any $a \\in K^\\times$ with\n$v(a) < 1$, EVERY affine point $(x, y) \\in E_a(K)$ has a preimage $(X, Y) \\in E_{a^2}(K)$ with\n$X \\ne 0$ under $V_2$! -/\ntheorem verschiebungCharTwo_surjective {a : K} (ha0 : a ≠ 0) (ha : v a < 1)\n    {x y : K} (h : (tateCurve a).toAffine.Equation x y) :\n    ∃ X Y : K, X ≠ 0 ∧ (tateCurve (a ^ 2)).toAffine.Equation X Y ∧\n      X + a / X = x ∧ Y + a + a * (X + Y + a) / X ^ 2 = y := by",
)

