-- Layer 1: Transitive Model-Theoretic & Valued-Field Foundations
import MVLean.ModelTheory.ManySorted.Basic
import MVLean.ModelTheory.Imaginaries.Basic
import MVLean.Algebra.ValuedFields.Basic
import MVLean.Algebra.ValuedFields.RVSorts
import MVLean.Algebra.ValuedFields.Henselian
import MVLean.Research.MixedCharEI.HigherRV

-- Wave 1: Foundations & First Kills
import MVLean.Research.LaurentDecidability.CoupledArtinSchreier
import MVLean.Research.LaurentDecidability.MovingMultiplierAS
import MVLean.Research.LaurentDecidability.PerfectoidCoarsening
import MVLean.Research.LaurentDecidability.TateCurveDivisibility

-- Wave 2: Sealing N1 & N2
import MVLean.Research.LaurentDecidability.LockedScaleAS
import MVLean.Research.LaurentDecidability.TateDescentN2
import MVLean.Research.LaurentDecidability.WittLengthTwoAS

-- Wave 3: Length-2 Witt, R_1 Regimes & Coarsening
import MVLean.Research.LaurentDecidability.BoundedASOverR1
import MVLean.Research.LaurentDecidability.FerociousAKE
import MVLean.Research.LaurentDecidability.PerfectWittLengthTwo

-- Wave 4: Drinfeld Kill & Non-Abelian Heisenberg
import MVLean.Research.LaurentDecidability.DrinfeldRankTwo
import MVLean.Research.LaurentDecidability.HeisenbergImperfectAS
import MVLean.Research.LaurentDecidability.HeisenbergPerfectR1

-- Wave 5: All-Length W_n & Nottingham Automorphisms
import MVLean.Research.LaurentDecidability.NonlinearHeisenbergL
import MVLean.Research.LaurentDecidability.PerfectWittAllLength
import MVLean.Research.LaurentDecidability.R1UnitFilterDepth3

-- Wave 6: Six-Wave Synthesis & Positive LU Backbone
import MVLean.Research.LaurentDecidability.KillHeisCollision
import MVLean.Research.LaurentDecidability.PosHeisLII
import MVLean.Research.LaurentDecidability.PosLUBarrier
import MVLean.Research.LaurentDecidability.R1AntiHahn

-- Wave 7: APF Collapse, Global Perfect L, Hyperquadrics & Abhyankar
import MVLean.Research.LaurentDecidability.W7ImperfectBilinear
import MVLean.Research.LaurentDecidability.W7PerfectGlobal
import MVLean.Research.LaurentDecidability.W7R1Completeness
import MVLean.Research.LaurentDecidability.W7Sigma3Abhyankar

-- Wave 8: Dimension-4 Wall, Hasse–Schmidt, Non-APF & Global Rational W_1
import MVLean.Research.LaurentDecidability.W8Dim4WallReduction
import MVLean.Research.LaurentDecidability.W8PerfectRationalWn
import MVLean.Research.LaurentDecidability.W8PopescuSmoothInd
import MVLean.Research.LaurentDecidability.W8R1NonAPF
import MVLean.Research.LaurentDecidability.W8Sigma3WildDefect

-- Wave 9: Non-Birational Obstruction, Defect CIs, Acid Test & Global Bivar W_n
import MVLean.Research.LaurentDecidability.W9DefectCISeparator
import MVLean.Research.LaurentDecidability.W9NonBirationalUnwind
import MVLean.Research.LaurentDecidability.W9PerfectWnGlobalBivar
import MVLean.Research.LaurentDecidability.W9RCritAcidTest

-- Wave 10 (Round X): Hilbert Tower, Char >= 5 Weierstrass, Infinite-Res W_n, Multi-Op CRT & EF Tower
import MVLean.Research.LaurentDecidability.W10HStarAbsUnwind
import MVLean.Research.LaurentDecidability.W10PerfectBivarGeneral
import MVLean.Research.LaurentDecidability.W10R1MultiOpCRT
import MVLean.Research.LaurentDecidability.W10RCritEFGame
import MVLean.Research.LaurentDecidability.W10Sigma3CurvesCI

-- Wave 11 (Round XI — Mini-North-Star Round): Unconditional Σ_3(1,1), 2D Curve Resolution, psiUltra & S1-S3 Transfer
import MVLean.Research.LaurentDecidability.W11BivarCurveResolution
import MVLean.Research.LaurentDecidability.W11DefectS1S3Unwind
import MVLean.Research.LaurentDecidability.W11RCritEquivAttack
import MVLean.Research.LaurentDecidability.W11Sigma3DimOneCurves

-- Wave 12 (Round XII): Full Unconditional L_val Σ_3(1,1) & 2D Surfaces, All-Char Conics & Witt-Carry Staircase, Surgical Psi, p-Basis & Mixed-Char Tilting
import MVLean.Research.LaurentDecidability.W12PBasisAndTilt
import MVLean.Research.LaurentDecidability.W12RCritSurgicalPsi
import MVLean.Research.LaurentDecidability.W12Sigma3LvalSurfaces
import MVLean.Research.LaurentDecidability.W12WildWnStaircase

/-!
# MVLean — Laurent Decidability Standalone Corpus (Waves 1–12)

Root import for the Lean 4.36.0 + Mathlib4 formalization of the positive-characteristic
Laurent series decidability research program (`Th(𝔽_p((t)))`, `𝔽_p(t)^h ≡? 𝔽_p((t))`,
and `Th(𝔽_p((t))^{perf,^}) ≡_T Th(R_1)`), together with its exact transitive valued-field
and model-theoretic dependencies.
-/
