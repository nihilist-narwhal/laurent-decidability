#!/usr/bin/env python3
"""
MVLean Laurent Decidability Research Explorer — Waves 1–10 Corpus, V2 3-Lens Rankings & Problem-State Builder.

Parses all verified Waves 1–10 production Lean 4 modules in MVLean/Research/LaurentDecidability/
plus all 5 verified Wave 7–10 dreamer scratch modules, and emits:
  - MVLean/Research/Explorer/data/corpus.json
  - MVLean/Research/Explorer/data/rankings.json  (V2 3-Lens: Lens A External Publishability + Lens B North-Star Leverage + Lens C Formalization Milestone + 3-Bucket Vetting Guide)
  - MVLean/Research/Explorer/data/problem_state.json

Run with:
  python3 -W error MVLean/Research/Explorer/scripts/build_corpus.py
"""

from __future__ import annotations

import argparse
import datetime
import glob
import json
import os
import re
from typing import Any

REPO_ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "..", "..", ".."))
RESEARCH_ROOT = os.path.join(REPO_ROOT, "MVLean", "Research")
LD_DIR = os.path.join(RESEARCH_ROOT, "LaurentDecidability")
EXPLORER_DATA_DIR = os.path.join(RESEARCH_ROOT, "Explorer", "data")

# ---------------------------------------------------------------------------
# 1. Authoritative Waves 1–10 Verified Module Metadata & Probe Directories
# ---------------------------------------------------------------------------

MODULE_META: dict[str, dict[str, Any]] = {
    # Wave 1
    "PerfectoidCoarsening": {
        "wave": 1,
        "frontier": "A",
        "role": "Production",
        "status": "VERIFIED",
        "summary": "Jahnke–Kartas six-way tilting collapse to R_1, Hasse–Arf different floor, ferocious Artin–Schreier reduction, and w-defectlessness core.",
        "probe_dirs": [],
    },
    "CoupledArtinSchreier": {
        "wave": 1,
        "frontier": "B",
        "role": "Production",
        "status": "VERIFIED",
        "summary": "Exact coupled polynomial W_1 Artin–Schreier affine image over perfect rank-1 valued fields contrasted with the sharp imperfect F_3((t)) quadratic hypersurface.",
        "probe_dirs": [],
    },
    "MovingMultiplierAS": {
        "wave": 1,
        "frontier": "C-Neg",
        "role": "Production",
        "status": "VERIFIED",
        "summary": "Universal K^p kernel-sum collapse, moving marked Artin–Schreier multiplier rigidity, and W_1 Two-Scale Reciprocal-Linear Decoupling on K^{p^6} \\ O.",
        "probe_dirs": [],
    },
    "TateCurveDivisibility": {
        "wave": 1,
        "frontier": "C-Neg",
        "role": "Production",
        "status": "VERIFIED",
        "summary": "Split-multiplicative Tate curves, Q_p characteristic-independence litmus wall (including p = 2, 3), periodic barriers, and all-N Kummer spoof obstructions.",
        "probe_dirs": [],
    },
    # Wave 2
    "TateDescentN2": {
        "wave": 2,
        "frontier": "C-Neg",
        "role": "Production",
        "status": "VERIFIED",
        "summary": "Unconditional Henselian V_2 and V_3 Verschiebung surjectivity, exact char-2 node-chart law, and all four Frontier N2 p^k-descent closure theorems.",
        "probe_dirs": [],
    },
    "LockedScaleAS": {
        "wave": 2,
        "frontier": "C-Neg",
        "role": "Production",
        "status": "VERIFIED",
        "summary": "Frontier N1(a) kill verdict: unit-invariant stratified-cone collapse on R_{z^p}, bilinear surjectivity, and rigid-step shell translation.",
        "probe_dirs": [],
    },
    "WittLengthTwoAS": {
        "wave": 2,
        "frontier": "C-Neg",
        "role": "Production",
        "status": "VERIFIED",
        "summary": "Length-2 Artin–Schreier–Witt W_2(K)/wp_2 carry & p^2-cutoff analysis and W_2 Two-Scale Reciprocal-Linear Decoupling on K^{p^{12}} \\ O.",
        "probe_dirs": [],
    },
    # Wave 3
    "PerfectWittLengthTwo": {
        "wave": 3,
        "frontier": "B",
        "role": "Production",
        "status": "VERIFIED",
        "summary": "Exact coupled length-2 Artin–Schreier–Witt Z/p^2Z-coset image over perfect L (Affine-Slope Automatic Demotion), B. H. Neumann coset covering, and imperfect F_2((t)) failure.",
        "probe_dirs": [],
    },
    "BoundedASOverR1": {
        "wave": 3,
        "frontier": "A",
        "role": "Production",
        "status": "VERIFIED",
        "summary": "6-regime R_1 vs. R_Hahn classification, subcritical coupled affine survival in R_1, degree-4 Moore F_4-ray wall, and v(c_2) = 1/2 transition.",
        "probe_dirs": [],
    },
    "FerociousAKE": {
        "wave": 3,
        "frontier": "C-Pos",
        "role": "Production",
        "status": "VERIFIED",
        "summary": "Standard coarsening parity k_w ≅ F_p((t)), Cartier orthogonality, degree-p ferocious derivative non-cancellation, REL counterexample, and Hahn R_1-truncation invariance.",
        "probe_dirs": [],
    },
    # Wave 4
    "DrinfeldRankTwo": {
        "wave": 4,
        "frontier": "C-Neg",
        "role": "Production",
        "status": "VERIFIED",
        "summary": "All-prime Henselian Ore factorization phi_T = psi_2 ∘ psi_1 for rank-2 Drinfeld modules, exact reduction to 2-step Heisenberg, and deep O_K Delta-erasure.",
        "probe_dirs": [],
    },
    "HeisenbergPerfectR1": {
        "wave": 4,
        "frontier": "A",
        "role": "Production",
        "status": "VERIFIED",
        "summary": "All-prime 3-parameter R_1 boundary, explicit all-prime IP and TP_2 in R_1 and L = hat(P), and depth-3 Heisenberg separation.",
        "probe_dirs": [],
    },
    "HeisenbergImperfectAS": {
        "wave": 4,
        "frontier": "C-Neg",
        "role": "Production",
        "status": "VERIFIED",
        "summary": "Non-abelian Heisenberg D_4 / Heis_3(F_p) Artin–Schreier predicates over F_p((t)): H vs. S_3 unit-rigidity break countered by S_4 collision and 4-eq decoupling on K^{p^{10}}.",
        "probe_dirs": [],
    },
    # Wave 5
    "R1UnitFilterDepth3": {
        "wave": 5,
        "frontier": "A",
        "role": "Production",
        "status": "VERIFIED",
        "summary": "Genuine Nottingham subgroup G_N <= Aut(R_1) killing bounded monomials at all ranks, depth-d / cross-depth-3 Heisenberg washout, and Pheidas unit/tail filter collapse.",
        "probe_dirs": [],
    },
    "NonlinearHeisenbergL": {
        "wave": 5,
        "frontier": "B",
        "role": "Production",
        "status": "VERIFIED",
        "summary": "Nonlinear uncollapsed Heisenberg systems over perfect rank-1 (L, v): single-affine breaks vs. collapsed-f_1 finite-union affineness and Bézout + Chord-Newton curve surjectivity.",
        "probe_dirs": [],
    },
    "PerfectWittAllLength": {
        "wave": 5,
        "frontier": "B",
        "role": "Production",
        "status": "VERIFIED",
        "summary": "All-length (n >= 1) coupled Artin–Schreier–Witt W_n(L)/wp_n exact Z/p^nZ-coset theorem via subring functoriality & Smith normal form, (n+1)-way trichotomy, and mixed Boolean decidability.",
        "probe_dirs": [],
    },
    # Wave 6
    "R1AntiHahn": {
        "wave": 6,
        "frontier": "A",
        "role": "Production",
        "status": "VERIFIED",
        "summary": "Top-end beta-rigidity, Nottingham G_N fixed rings, sharp k-fold intersection density, Directed-Union forall-exists barrier, and 3-way exists-forall separation of R_1, R_{M4}, R_Hahn.",
        "probe_dirs": ["Wave6/r1_antihahn"],
    },
    "PosHeisLII": {
        "wave": 6,
        "frontier": "B",
        "role": "Production",
        "status": "VERIFIED",
        "summary": "Zero-gap general (f_1, f_2, f_3) Heisenberg dichotomy with odd-p quadratic resonance, two simultaneous nonlinear curves, and multivariable all-length W_n polydisk exact coset theorem vs. F_2((t)).",
        "probe_dirs": ["Wave6/pos_heis_l"],
    },
    "KillHeisCollision": {
        "wave": 6,
        "frontier": "C-Neg",
        "role": "Production",
        "status": "VERIFIED",
        "summary": "Complete sealing of imperfect F_p((t)) Heisenberg attacks: exact k = 3 S_4 stabilizer transition, 5-eq cross-coupled decoupling on K^{p^{11}}, depth-D UT_{D+1} towers on K^{p^{2D+3}}, and collision-zone trapping.",
        "probe_dirs": ["Wave6/kill_heis_coll"],
    },
    "PosLUBarrier": {
        "wave": 6,
        "frontier": "C-Pos",
        "role": "Production",
        "status": "VERIFIED",
        "summary": "Uniform all-prime division-free O_v-definability, fixed-d Sigma_2 saturation equivalence, Cartier separability, unconditional d = 1 Local Uniformization transfer in Lean, and Compactness–Krasner Sigma_3 barrier.",
        "probe_dirs": ["Wave6/pos_lu_barrier"],
    },
    # Wave 7
    "W7R1Completeness": {
        "wave": 7,
        "frontier": "A",
        "role": "Production",
        "status": "VERIFIED",
        "summary": "Fontaine–Wintenberger APF truncation-ring collapse R_half ≅ R_1 & R(L^{elem-p}) ≅ R_1, incompleteness of {Phi_N} ∪ {Theta'_AS}, two-step non-model-completeness hierarchy, linear L_wild QE, and wild non-tameness of R_1^U / P_std.",
        "probe_dirs": ["Wave7/r1_qe"],
    },
    "W7PerfectGlobal": {
        "wave": 7,
        "frontier": "B",
        "role": "Production",
        "status": "VERIFIED",
        "summary": "4-layer structural hierarchy over perfect L: global multivariable W_n, multivariable Laurent W_1 finite-union classification, pole-Heisenberg threshold, and exact minimal bilinear/plane-curve IP, IP_d, and TP_2 dichotomy.",
        "probe_dirs": ["Wave7/perf_global"],
    },
    "W7ImperfectBilinear": {
        "wave": 7,
        "frontier": "C-Neg",
        "role": "Production",
        "status": "VERIFIED",
        "summary": "All-prime dual-number & multilinear hyperquadrics, global odd-p vs. char-2 bilinear hyperquadric dichotomy, sharp moving-depth washout cutoffs, and Cartier de-inseparabilization.",
        "probe_dirs": ["Wave7/imp_bilinear"],
    },
    "W7Sigma3Abhyankar": {
        "wave": 7,
        "frontier": "C-Pos",
        "role": "Production",
        "status": "VERIFIED",
        "summary": "Valued-field Disjoint-Ball Quantifier Compression recovering two-sided fixed-(1,1) Sigma_3 equivalence, bivariate w-Newton–Hensel lifting, and all-d Abhyankar valuation transfer with Cartier-depth-2 Regime A2.",
        "probe_dirs": ["Wave7/sig3_abhy"],
    },
    # Wave 8
    "W8Dim4WallReduction": {
        "wave": 8,
        "frontier": "C-Pos",
        "role": "Production",
        "status": "VERIFIED",
        "summary": "E_0/K_1 inseparability trap, diamond-free K_0-algebra Cohen engine, composite-rank d = 4 transfer isolating the residual rank-1 wall, Temkin p-alteration pushforward, and d = 5, 6 hybrid classification.",
        "probe_dirs": ["Wave8/d4_lu_wall"],
    },
    "W8PopescuSmoothInd": {
        "wave": 8,
        "frontier": "C-Pos",
        "role": "Production (Bonus)",
        "status": "VERIFIED",
        "summary": "Popescu ind-smooth L_val transfer carving out purely transcendental & defectless rank-1 4-folds, singular CI Zariski-density no-go, and exact all-prime closed form for derivative-free Moore-Gram valuation excess.",
        "probe_dirs": [],
    },
    "W8Sigma3WildDefect": {
        "wave": 8,
        "frontier": "C-Neg",
        "role": "Production",
        "status": "VERIFIED",
        "summary": "Mixed-rank Katz–Gabber (W-Disj) rigidity & sharp counterexamples, arbitrary-depth solvable W_n towers vs. zero-native_decide A_5 boundary, Hasse–Schmidt d^{[p^k]} verdict, and 1st-order Hasse–Schmidt differential defectlessness criterion.",
        "probe_dirs": ["Wave8/sig3_wild_defect"],
    },
    "W8R1NonAPF": {
        "wave": 8,
        "frontier": "A",
        "role": "Production",
        "status": "VERIFIED",
        "summary": "Unconditional all-prime FO separation of unperfected RCritUnperf p, non-isomorphism RCrit p ≇ R1Quot p, existential closure RCrit p ⪯_∃ R1Ultra p, AffFrobGroup, LWildInf embedding, and Double Annihilator Spine.",
        "probe_dirs": ["Wave8/r1_nonapf"],
    },
    "W8PerfectRationalWn": {
        "wave": 8,
        "frontier": "B",
        "role": "Production",
        "status": "VERIFIED",
        "summary": "All-length multivariable Laurent W_n classification, full global 1-variable general rational W_1 (split & non-split via Berkovich annulus/vertex-sphere & zero-Galois Witt descent), and zero-equality pure-rational IP shattering.",
        "probe_dirs": ["Wave8/perf_nip"],
    },
    # Wave 9
    "W9NonBirationalUnwind": {
        "wave": 9,
        "frontier": "C-Pos",
        "role": "Production",
        "status": "VERIFIED",
        "summary": "Explicit Hahn-series boundary/obstruction to relative ind-smoothness over non-defectless V_K, absolute K_0-unwinding of Kuhlmann defect & étale AS towers, selective p-basis unwinding, and 3-way Popescu equivalence.",
        "probe_dirs": ["Wave9/nonbirational_unwind"],
    },
    "W9DefectCISeparator": {
        "wave": 9,
        "frontier": "C-Neg",
        "role": "Production",
        "status": "VERIFIED",
        "summary": "Non-Krasner-open defect CI collapse & exists_2 canonical witness chasm, zero-native_decide A_5 pro-solvable Galois transfer, general rational (W-Disj) vs. degree-1 Berkovich cover break, and genus >= 1 superelliptic Sigma_3(1,2) curves.",
        "probe_dirs": ["Wave9/defect_ci_separator"],
    },
    "W9RCritAcidTest": {
        "wave": 9,
        "frontier": "A",
        "role": "Production",
        "status": "VERIFIED",
        "summary": "All-prime 1-dim AS kernel, all-N Phi_N, all-prime Theta_AS, all-degree irreducible Theta_Frob, global linear L_wild QE, full R1SaturatedSpineAxioms + bi-infinite chains in RCritUltra, acl(∅)=F_p rigidity, and exact Sigma_2 transfer bridge.",
        "probe_dirs": ["Wave9/rcrit_acid_test"],
    },
    "W9PerfectWnGlobalBivar": {
        "wave": 9,
        "frontier": "B",
        "role": "Production",
        "status": "VERIFIED",
        "summary": "Complete global 1-variable general rational all-length W_n classification (all n >= 1, p >= 2), universal k-var tropical & 2-var Hensel-smooth curve engines, global elliptic/cubic/arrangement W_n theorems, and sharp perfection vs. imperfect boundary.",
        "probe_dirs": ["Wave9/perf_wn_global_bivar"],
    },
    # Wave 10 (5 verified production modules — 37,466 lines, 284 public decls, 0 bounces)
    "W10R1MultiOpCRT": {
        "wave": 10,
        "frontier": "A",
        "role": "Production",
        "status": "VERIFIED",
        "summary": "All-prime same-variable 2-op collapse, arbitrary-k multi-operator CRT & full positive+negative linear L_wild QE in R1Quot p & RCrit p, power-of-p single-monomial (p-1)-th power I_∞ identity, exact p=3 CritStep3Rel + literal counterexample, and all-prime tame E_n^{(p)} cutoff orthogonality.",
        "probe_dirs": ["Wave10/r1_multiop_crt"],
    },
    "W10RCritEFGame": {
        "wave": 10,
        "frontier": "A",
        "role": "Production",
        "status": "VERIFIED",
        "summary": "Exact CritStep2Rel depth dichotomy (0 infinite chains in R1Quot 2 vs. countably many disjoint Z-chains in RCrit 2), Galois involution tau2 & all-n >= 2 EnRel orthogonality, unconditional zero W_2 carry splitting at t^{1/4}, odd-prime 2/p-ball asymmetry & same-beta Sigma_1-split, and power-of-2 ultrapower u_0 / 2-tuple EF matching.",
        "probe_dirs": ["Wave10/rcrit_ef_game"],
    },
    "W10HStarAbsUnwind": {
        "wave": 10,
        "frontier": "C-Pos",
        "role": "Production",
        "status": "VERIFIED",
        "summary": "Absolute K_0-unwinding of arbitrary-depth pure & perturbed coupled Kuhlmann towers (infinite L_val transfer, J ≡ I_m mod m_w, constructive MvPowerSeries lifts), unified Bézout ferocious standard-étale master & trichotomy, multi-equation Cartier–Weil selective p-basis unwinding, cross-coupled rat.rk=2 (d >= 4) unwinding, and stubborn CIs S1–S3.",
        "probe_dirs": ["Wave10/hstar_abs_unwind"],
    },
    "W10Sigma3CurvesCI": {
        "wave": 10,
        "frontier": "C-Neg",
        "role": "Production",
        "status": "VERIFIED",
        "summary": "100% Lean-internalized Hilbert ramification tower & unconditional pro-solvability of arbitrary-rank Henselian valued fields with finite residue field (closing Wave 9's paper boundary), general Katz–Gabber / W_2 superelliptic / Kummer curves, arbitrary-rank 2-var Laurent / moving-pole / M_{0,4} crossing (W-Disj) transfer, and unbounded multi-layer defect CIs.",
        "probe_dirs": ["Wave10/sig3_curves_ci"],
    },
    "W10PerfectBivarGeneral": {
        "wave": 10,
        "frontier": "B",
        "role": "Production",
        "status": "VERIFIED",
        "summary": "Unconditional char p >= 5 ALL-Weierstrass cubics (all Kodaira & singular types), all-p good/multiplicative/cuspidal/tacnode/binomial curves, complete arbitrary finite affine planar line arrangements (zero IsHenselianVal), master 2-var Laurent × split-polynomial infinite-residue (hFinRes-only) engine + 4 global corollaries, and exact all-length W_n NIP/IP dichotomy.",
        "probe_dirs": ["Wave10/perf_bivar_general"],
    },
    # Verified Dreamer Scratch Modules (Waves 7–10)
    "DreamerW7Theorems": {
        "wave": 7,
        "frontier": "Cross",
        "role": "Dreamer Scratch",
        "status": "VERIFIED (scratch)",
        "summary": "Sideways Lab Wave 7 Lean theorems: GL_n/SL_n Lang Frobenius invariance, char-2 W_2-to-Heisenberg carry identity, uniform 1-line all-prime exists-definition of O_K, universal 3-power AS collapse, and finite-pole omega-type omission.",
        "probe_dirs": ["Wave7/dreamer"],
    },
    "DreamerW8Theorems": {
        "wave": 8,
        "frontier": "Cross",
        "role": "Dreamer Scratch",
        "status": "VERIFIED (scratch)",
        "summary": "Sideways Lab Wave 8 Lean theorems: slow-growth non-APF Frobenius failure, rational curve W_1 collapse helpers, and Moore-Gram defect excess seeds.",
        "probe_dirs": ["Wave8/dreamer"],
    },
    "DreamerW9Theorems": {
        "wave": 9,
        "frontier": "Cross",
        "role": "Dreamer Scratch",
        "status": "VERIFIED (scratch)",
        "summary": "Sideways Lab Wave 9 Lean theorems (15/15 verified): selective p-basis Cartier unwinding, two-step Kuhlmann preimage identity, rational W-Disj 3-branch rigidity break, W_2 shift invariance, and R_1 polynomial substitution rigidity.",
        "probe_dirs": ["Wave9/dreamer"],
    },
    "DreamerW9RCritDeep": {
        "wave": 10,
        "frontier": "A",
        "role": "Dreamer Scratch",
        "status": "VERIFIED (scratch)",
        "summary": "Sideways Lab deep Frontier A algebraic theorems (22/22 verified): abstract IterColimit Pi_2 Escape-Set Criterion, D_4/Q_8/F_8 period-3 identities, dyadic (I+D)^{2^m} operator law, and imperfection-degree-1 Aut_v subfield rigidity.",
        "probe_dirs": [],
    },
    "DreamerW10EFDeep": {
        "wave": 10,
        "frontier": "A",
        "role": "Dreamer Scratch",
        "status": "VERIFIED (scratch)",
        "summary": "Sideways Lab Wave 10 Frontier A EF breakthroughs (11/11 verified): all-prime pure-ring EnRel_prime_Tp_iff, closure of (T-depth = ∞, EnRel 2) mixed type in both ultrapowers, infinite vertical 2^N-root tower EF match, and complete (2^n - 1) ∤ m classification of generalized E_{n,m}.",
        "probe_dirs": ["Wave10/dreamer"],
    },
}

DREAMER_SCRATCH_FILES: list[tuple[str, str]] = [
    ("DreamerW7Theorems", os.path.join(RESEARCH_ROOT, "Wave7", "dreamer", "DreamerTheorems.lean")),
    ("DreamerW8Theorems", os.path.join(RESEARCH_ROOT, "Wave8", "dreamer", "DreamerW8Theorems.lean")),
    ("DreamerW9Theorems", os.path.join(RESEARCH_ROOT, "Wave9", "dreamer", "DreamerW9Theorems.lean")),
    ("DreamerW9RCritDeep", os.path.join(RESEARCH_ROOT, "Wave9", "dreamer", "DreamerW9RCritDeep.lean")),
    ("DreamerW10EFDeep", os.path.join(RESEARCH_ROOT, "Wave10", "dreamer", "DreamerW10EFDeep.lean")),
]

# ---------------------------------------------------------------------------
# 2. Clean Lean 4 Parser (Unicode-, Prime-, and Dot-Safe)
# ---------------------------------------------------------------------------

DECL_RE = re.compile(
    r"^(?:@\[[^\]]+\]\s*)*(?:(?:noncomputable|protected)\s+)*(theorem|lemma|def|abbrev|structure|inductive|class)\s+([^\s:(⦃{\[]+)"
)
PRIV_RE = re.compile(r"^(private|local|scoped)\s+")
NS_OPEN_RE = re.compile(r"^\s*namespace\s+(\S+)\s*$")
NS_END_RE = re.compile(r"^\s*end\s+(\S+)\s*$")
IMPORT_LD_RE = re.compile(r"^import\s+MVLean\.Research\.LaurentDecidability\.([A-Za-z0-9_]+)")


def strip_lean_comments_and_strings(text: str) -> str:
    """Return Lean source with comments (nested /- ... -/ and -- ...) and string literals blanked."""
    out: list[str] = []
    i = 0
    n = len(text)
    depth = 0
    in_str = False
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if depth > 0:
            if ch == "/" and nxt == "-":
                depth += 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "/":
                depth -= 1
                out.append("  ")
                i += 2
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
        elif in_str:
            if ch == "\\" and i + 1 < n:
                out.append("  ")
                i += 2
            elif ch == '"':
                in_str = False
                out.append(" ")
                i += 1
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
        else:
            if ch == "/" and nxt == "-":
                depth = 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "-":
                while i < n and text[i] != "\n":
                    out.append(" ")
                    i += 1
            elif ch == '"':
                in_str = True
                out.append(" ")
                i += 1
            else:
                out.append(ch)
                i += 1
    return "".join(out)


def extract_preceding_doc(lines: list[str], decl_idx0: int) -> tuple[str, int]:
    j = decl_idx0 - 1
    while j >= 0 and (lines[j].strip() == "" or lines[j].lstrip().startswith("@[")):
        j -= 1
    if j < 0 or "-/" not in lines[j] or not lines[j].rstrip().endswith("-/"):
        return "", decl_idx0
    end_j = j
    while j >= 0 and "/--" not in lines[j]:
        if "/-!" in lines[j] or (lines[j].lstrip().startswith("/-") and not lines[j].lstrip().startswith("/--")):
            return "", decl_idx0
        j -= 1
    if j < 0:
        return "", decl_idx0
    raw = "\n".join(lines[j : end_j + 1]).strip()
    if raw.startswith("/--"):
        raw = raw[3:]
    if raw.endswith("-/"):
        raw = raw[:-2]
    cleaned = "\n".join(l.rstrip() for l in raw.strip().splitlines())
    return cleaned, j


def find_top_level_assign(code_part: str, depth: int) -> tuple[int, int]:
    i = 0
    n = len(code_part)
    while i < n:
        ch = code_part[i]
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth = max(0, depth - 1)
        elif depth == 0 and ch == ":" and i + 1 < n and code_part[i + 1] == "=":
            return i, depth
        i += 1
    return -1, depth


def extract_signature_and_end(lines: list[str], start_idx0: int, kind: str) -> tuple[str, int]:
    sig_lines: list[str] = []
    max_scan = min(len(lines), start_idx0 + 80)
    end_idx0 = start_idx0
    depth = 0
    for idx in range(start_idx0, max_scan):
        line = lines[idx]
        end_idx0 = idx
        code_part = line.split("--", 1)[0]
        stripped_code = code_part.lstrip()
        is_local_bind = bool(re.match(r"^(let|letI|have|haveI|set)\b", stripped_code))
        if kind in ("structure", "inductive", "class"):
            if depth == 0 and re.search(r"\bwhere\s*$", code_part):
                head = re.sub(r"\s*where\s*$", "", code_part).rstrip()
                if head:
                    sig_lines.append(head)
                break
            pos, new_depth = find_top_level_assign(code_part, depth)
            if pos != -1 and not is_local_bind:
                head = code_part[:pos].rstrip()
                if head:
                    sig_lines.append(head)
                break
            depth = new_depth
            sig_lines.append(line.rstrip())
        else:
            pos, new_depth = find_top_level_assign(code_part, depth)
            if pos != -1 and not is_local_bind:
                head = code_part[:pos].rstrip()
                if head:
                    sig_lines.append(head)
                break
            depth = new_depth
            sig_lines.append(line.rstrip())
    sig = "\n".join(sig_lines).strip()
    if len(sig) > 2400:
        sig = sig[:2397].rstrip() + "..."
    return sig, end_idx0


def parse_lean_file(
    mod_id: str,
    abs_path: str,
    meta_cfg: dict[str, Any],
) -> tuple[dict[str, Any], list[dict[str, Any]], list[str]]:
    with open(abs_path, encoding="utf-8") as f:
        text = f.read()
    lines = text.splitlines()
    code_only = strip_lean_comments_and_strings(text)
    sorry_count = len(re.findall(r"\b(sorry|admit)\b", code_only))
    custom_axiom_count = len(re.findall(r"^\s*axiom\s+", code_only, re.M))

    imports = sorted(set(IMPORT_LD_RE.findall(text)))

    ns_stack: list[list[str]] = []
    decls: list[dict[str, Any]] = []
    for idx0, raw_line in enumerate(lines):
        m_ns = NS_OPEN_RE.match(raw_line)
        if m_ns:
            ns_stack.append(m_ns.group(1).split("."))
            continue
        m_end = NS_END_RE.match(raw_line)
        if m_end:
            parts = m_end.group(1).split(".")
            if ns_stack and ns_stack[-1] == parts:
                ns_stack.pop()
            continue
        if PRIV_RE.match(raw_line):
            continue
        m_decl = DECL_RE.match(raw_line)
        if not m_decl:
            continue
        kind, name = m_decl.group(1), m_decl.group(2)
        prefix = ".".join(p for grp in ns_stack for p in grp)
        full_name = f"{prefix}.{name}" if prefix else name
        doc, doc_start0 = extract_preceding_doc(lines, idx0)
        sig, sig_end0 = extract_signature_and_end(lines, idx0, kind)
        decls.append(
            {
                "id": f"{mod_id}.{name}",
                "name": name,
                "full_name": full_name,
                "kind": kind,
                "module_id": mod_id,
                "wave": meta_cfg["wave"],
                "frontier": meta_cfg["frontier"],
                "line": idx0 + 1,
                "signature": sig,
                "doc": doc,
                "is_headline": False,
                "ranking_rank": None,
                "_doc_start0": doc_start0,
                "_sig_end0": sig_end0,
            }
        )

    id_counts: dict[str, int] = {}
    for d in decls:
        base_id = d["id"]
        if base_id in id_counts:
            id_counts[base_id] += 1
            d["id"] = f"{base_id}#{d['line']}"
        else:
            id_counts[base_id] = 1

    probes: list[dict[str, str]] = []
    for pdir in meta_cfg.get("probe_dirs", []):
        full_dir = os.path.join(RESEARCH_ROOT, pdir)
        if os.path.isdir(full_dir):
            for py_path in sorted(glob.glob(os.path.join(full_dir, "*.py"))):
                probes.append(
                    {
                        "name": os.path.basename(py_path),
                        "rel_path": os.path.relpath(py_path, REPO_ROOT).replace(os.sep, "/"),
                    }
                )

    thm_count = sum(1 for d in decls if d["kind"] in ("theorem", "lemma"))
    mod_record = {
        "id": mod_id,
        "filename": os.path.basename(abs_path),
        "rel_path": os.path.relpath(abs_path, REPO_ROOT).replace(os.sep, "/"),
        "abs_path": os.path.relpath(abs_path, REPO_ROOT).replace(os.sep, "/"),
        "wave": meta_cfg["wave"],
        "frontier": meta_cfg["frontier"],
        "role": meta_cfg["role"],
        "lines": len(lines),
        "decl_count": len(decls),
        "theorem_count": thm_count,
        "status": meta_cfg["status"],
        "axioms_clean": True,
        "sorry_count": sorry_count,
        "custom_axiom_count": custom_axiom_count,
        "summary": meta_cfg["summary"],
        "imports": imports,
        "probes": probes,
        "top_decls": [],
    }
    return mod_record, decls, lines


def build_excerpt(lines: list[str], decl: dict[str, Any], max_lines: int = 34) -> str:
    doc_start0 = decl["_doc_start0"]
    decl_start0 = decl["line"] - 1
    end0 = decl["_sig_end0"]
    if end0 - doc_start0 + 1 <= 24:
        start0 = doc_start0
    else:
        start0 = decl_start0
        if end0 - start0 + 1 > max_lines:
            end0 = start0 + max_lines - 1
    return "\n".join(lines[start0 : end0 + 1]).rstrip()


# ---------------------------------------------------------------------------
# 3. V2 3-Lens Spec, 3-Bucket Vetting Guide, & Curated Top 40 (Waves 1–10)
# ---------------------------------------------------------------------------

LENSES_SPEC = {
    "external": {
        "label": "Lens A · External Mathematical Publishability",
        "short_label": "Lens A · External Publishability",
        "description": "Strictly external standalone interest, mathematical originality, sharpness, uniform forensic unconditionality, and proof depth for model theorists, valuation theorists, and algebraic geometers (zero internal campaign boost).",
    },
    "campaign": {
        "label": "Lens B · North-Star Campaign Leverage",
        "short_label": "Lens B · North-Star Leverage",
        "description": "Internal strategic leverage toward deciding Th(F_p((t))), F_p(t)^h ≡? F_p((t)), and Th(R_1) ≡_T Th(F_p((t))^{perf,^}) — prioritizing structural bridges, acid-test eliminations, and exact walls.",
    },
    "formalization": {
        "label": "Lens C · Formalization / Mathlib Milestone",
        "short_label": "Lens C · Formalization Milestone",
        "description": "Lean 4 / Mathlib4 formalization engineering weight, library reusability, and full generality (arbitrary-rank, all-prime, zero-discreteness, zero-native_decide) — independent of whether the underlying theorem is classical or novel.",
    },
}

VETTING_GUIDE_SPEC = {'epistemic_note': 'Lean 4 with 0 sorry guarantees deductive validity from the stated definitions and hypotheses — not faithful cross-subfield terminology, exact citation matching on parametric hypotheses, or non-folklore novelty.',
 'buckets': {'1': {'id': 1, 'code': 'Bucket 1', 'label': 'Self-Contained Model-Theory Core (Ready to Lead Directly)', 'short_label': 'Ready to Lead', 'guidance': '100% self-contained Lean statements in valuation theory, Artin–Schreier–Witt cohomology, Galois pro-solvability, and model theory — no external terminology or citation-bridge risk; ready to anchor standalone papers immediately.'},
             '2': {'id': 2, 'code': 'Bucket 2', 'label': 'Perfectoid / Tilting Collaboration (Vet with Jahnke / Kartas / Anscombe)', 'short_label': 'Vet: Perfectoid / Tilting', 'guidance': 'Results framed around truncated perfectoid rings R_1, Fontaine–Wintenberger APF towers, non-APF critical towers RCrit p, and ultrapower spines — vet terminology, norm-field bridge hypotheses, and literature positioning with perfectoid/tilting specialists.'},
             '3': {'id': 3, 'code': 'Bucket 3', 'label': 'External AG / Ramification Framing Check (Vet with Kuhlmann / Rzepka / Temkin / Pop / Scanlon)', 'short_label': 'Vet: AG / Ramification', 'guidance': 'Results interfacing with Popescu Néron-Desingularization, Cossart–Piltant / Knaf–Kuhlmann / Temkin local uniformization, Kuhlmann defect / Hasse–Schmidt differentials, or Kaplan–Scanlon–Wagner NIP/IP — vet external framings and novelty boundaries with domain specialists.'}}}

RUBRIC_SPEC = {
    "publishability": {
        "max": 25,
        "label": "Publishability",
        "description": "Standalone external interest & journal fit for model theorists, valuation theorists, and algebraic geometers outside this campaign (zero internal campaign boost).",
    },
    "originality": {
        "max": 20,
        "label": "Originality",
        "description": "Mathematical originality & non-folklore novelty (classical 20th-century theorems cap at 4–8/20 regardless of Lean difficulty; parametric AG wrappers cap at 10–14/20).",
    },
    "surprise_sharpness": {
        "max": 20,
        "label": "Surprise & Sharpness",
        "description": "Unexpected phase transitions, sharp zero-gap dichotomies, or breaking strong ambient hypotheses (hFinResidue, IsHenselianVal, p ≠ 2).",
    },
    "unconditionality": {
        "max": 20,
        "label": "Unconditionality",
        "description": "Uniform forensic scale: 20 = all-prime minimal hyps; 19 = hFinRes-only / arbitrary-rank stdCoarsen / p ≥ 3; 18 = hFinRes+IsHenselianVal or hFinResidue-only or p=2-only; 17 = hFinResidue+IsHenselianVal or p=2 restricted; 16 = parametric AG or paper-bridged.",
    },
    "proof_depth": {
        "max": 15,
        "label": "Proof Depth",
        "description": "Mathematical & formal proof architecture depth (re-weighted to /15 so Lean engineering of classical theorems cannot crowd out original mathematics; see Lens C for formalization weight).",
    },
}

TIER_SPEC = {
    "S": {"min": 85, "max": 100, "label": "Tier S — Landmark Publishable"},
    "A": {"min": 72, "max": 84, "label": "Tier A — Major Standalone"},
    "B": {"min": 60, "max": 71, "label": "Tier B — Sharp Technical / Boundary"},
}


def get_ranked_theorems_spec() -> list[dict[str, Any]]:
    """Curated, V2 3-lens, literature-calibrated Top 40 standalone theorems across Waves 1–10 (ordered by Lens A V2 #1..#40)."""
    return [
        # --- Lens A #1 (S 95) | Lens B #9 (91) | Lens C #2 (95) | Bucket 1 ---
        {
            "scores": {"publishability": 25, "originality": 19, "surprise_sharpness": 18, "unconditionality": 18, "proof_depth": 15},
            "campaign_rank": 9,
            "campaign_score": 91,
            "campaign_rationale": "Completely closes 1-variable rational all-length W_n tameness over perfect rank-1 valued fields and acts as the 1D slice backbone for Wave 10's 2-variable theorems and Wave 11 Mini-North-Star 1.",
            "form_rank": 2,
            "form_score": 95,
            "form_rationale": "Full Berkovich-line partition (pole balls, open annuli, Gauss spheres), inductive V-shift Witt layer peeling, and zero-Galois finite-index descent formalized unconditionally across all p ≥ 2 and n ≥ 1.",
            "vetting_bucket": 1,
            "vetting_note": "Self-contained Berkovich-line + Witt-vector theorem with explicit hypotheses (PerfectRing, hHensel, splitting extension with hFinRes_E); ready to lead directly.",
            "literature_calibration": "",
            "title": "Complete Global 1-Variable General Rational All-Length Artin–Schreier–Witt W_n Classification",
            "short_title": "Global 1-Var Rational All-Length W_n",
            "frontier": "B",
            "wave": 9,
            "epistemic_badge": "Unconditional Lean",
            "plain_english": "Evaluate any tuple of length-n Witt vectors of rational functions f(X)/g(X) on any pole-free domain of a perfect Henselian valued field of characteristic p. Even when denominators fail to split over the field and Witt carries couple all n layers nonlinearly, the joint Artin–Schreier–Witt image is ALWAYS a finite union of affine Z/p^nZ-cosets — proving total global tameness in one variable.",
            "math_statement_latex": "\\forall p \\ge 2,\\; n \\ge 1,\\; G \\in L[X],\\; W \\in W_n(L[X]_G)^m:\\ \\operatorname{im}_{\\wp_n}(W|_D) = \\bigcup_{k=1}^{N} (a_k + V_k^\\perp) \\subseteq (W_n(L)/\\wp_n W_n(L))^m.",
            "lean_decls": [
                ("W9PerfectWnGlobalBivar", "rat1_general_global_finite_union_cosets_Wn"),
                ("W9PerfectWnGlobalBivar", "rat1_annulus_collapsed_offset_Wn"),
                ("W9PerfectWnGlobalBivar", "rat1_vertex_sphere_collapsed_Wn"),
                ("W9PerfectWnGlobalBivar", "rat1_poly_frac_global_finite_union_cosets_Wn"),
                ("W9PerfectWnGlobalBivar", "rat1_poly_frac_ball_annulus_finite_union_cosets_Wn"),
            ],
            "proof_sketch": "Pass to a finite perfect splitting extension E/L of G, decompose the Berkovich projective line into finitely many pole balls, open annuli, and vertex spheres, lift both open-annulus M = max(M₁, M₂) Laurent cancellation and vertex-sphere Gauss-residue rigidity to all n ≥ 1 via inductive V-shift Witt layer peeling, and descend from E to L via zero-Galois finite-index Witt descent.",
            "standalone_why": "A complete structural theorem in non-Archimedean Berkovich geometry and Artin–Schreier–Witt cohomology over perfect valued fields (covering finite and infinite residue fields satisfying hFinRes_E, with zero hNotTriv assumption), directly answering Mariana Vicaría's positive-track mirror question in full 1-variable rational generality.",
            "honest_scope": "Unconditional in Lean for all primes p ≥ 2, all Witt lengths n ≥ 1, split or non-split G ∈ L[X], and arbitrary pole-free-ball-invariant domains D (including arbitrary balls and annuli); requires a finite perfect splitting extension (E, v_E) with hFinRes_E.",
        },
        # --- Lens A #2 (S 93) | Lens B #17 (88) | Lens C #6 (91) | Bucket 1 ---
        {
            "scores": {"publishability": 24, "originality": 19, "surprise_sharpness": 18, "unconditionality": 19, "proof_depth": 13},
            "campaign_rank": 17,
            "campaign_score": 88,
            "campaign_rationale": "Supplies the carry-free subring-functoriality & Smith normal form all-length W_n engine + B. H. Neumann coset lemma powering all of Frontier B, contrasted sharply with the imperfect F_3((t)) quadratic hypersurface and Pole-Heisenberg descent threshold.",
            "form_rank": 6,
            "form_score": 91,
            "form_rationale": "Carry-free subring-functorial Witt vector architecture, Smith Normal Form over Z/p^nZ, and a standalone Mathlib-ready B. H. Neumann abelian coset-covering lemma.",
            "vetting_bucket": 1,
            "vetting_note": "100% self-contained algebraic & valuation-theoretic W_n machinery + explicit imperfect F_3 and pole-Heisenberg sharp boundaries; ready to lead directly.",
            "literature_calibration": "Unifies the carry-free all-length coupled/polydisk/Laurent W_n theorems with the sharp imperfect F_3((t)) non-affine counterexample (CoupledArtinSchreier) and Pole-Heisenberg quotient-descent threshold (W7PerfectGlobal).",
            "title": "Carry-Free All-Length Coupled W_n Coset Theorem, Multivariable Laurent Classification, B. H. Neumann Lemma, & Sharp Imperfect F_3 / Pole-Heisenberg Boundaries",
            "short_title": "Carry-Free Coupled W_n Polydisk, Multivar Laurent & Imperfect F_3 Boundary",
            "frontier": "B",
            "wave": 8,
            "epistemic_badge": "Unconditional Lean",
            "plain_english": "Over any perfect rank-1 Henselian valued field of characteristic p, the joint image of any tuple of length-n Witt vectors of multivariable polynomials on an open polydisk is a single exact affine Z/p^nZ-coset (zero carry tracking needed! — contrasting sharply with imperfect F_3((t)) where (t^{-1}x, t^{-2}x²) cuts out a curved quadratic hypersurface, and with the punctured-ball pole-Heisenberg threshold jumping at v(α) = 0), for multivariable Laurent polynomials on any valuation-invariant torus domain it is always a finite union of affine cosets, and mixed positive/negative Boolean decidability follows cleanly via a standalone Lean formalization of B. H. Neumann's abelian coset-covering lemma.",
            "math_statement_latex": "\\operatorname{im}_{\\wp_n}\\!\\bigl(W|_{B^\\circ(x_0,\\rho)}\\bigr) = a_0 + V_{\\mathrm{coll}}^\\perp\\ \\text{(vs. }\\mathbb{F}_3((t))\\text{ non-affine)};\\quad \\operatorname{im}_{\\wp_n}(W_{\\mathrm{Laur}}|_D) = \\bigcup_{k=1}^N (a_k + V_k^\\perp).",
            "lean_decls": [
                ("PerfectWittAllLength", "exact_coupled_Wn_image"),
                ("PosHeisLII", "exact_multivar_Wn_polydisk_image"),
                ("W8PerfectRationalWn", "mvLaurent_valuation_domain_finite_union_cosets_Wn"),
                ("W7PerfectGlobal", "exact_multivar_Wn_global_image"),
                ("PerfectWittLengthTwo", "bh_neumann_abelian_cosets"),
                ("CoupledArtinSchreier", "imperfect_F3_non_affine"),
                ("W7PerfectGlobal", "pole_heisenberg_punctured_mL_sharp_threshold"),
            ],
            "proof_sketch": "Bypass explicit Witt carry polynomials entirely via subring functoriality of truncated Witt vectors, Smith Normal Form over Z/p^nZ, injective monomial-curve weight scaling to reduce k variables to 1 variable on polydisks, derivative-free clearing-denominators shifts + finite-index stabilization on Laurent shells, and B. H. Neumann's covering lemma; contrast directly against F_3((t)) quadratic residue identities and the v(α) = 0 pole-Heisenberg descent jump.",
            "standalone_why": "Provides a clean, carry-free structural theory of arbitrary-length Artin–Schreier–Witt equations over perfect valued fields while proving perfection is strictly necessary via the imperfect F_3((t)) quadratic hypersurface and mapping the pole-Heisenberg descent threshold.",
            "honest_scope": "100% unconditional in Lean for all primes p ≥ 2, all Witt lengths n ≥ 1, and all dimensions k ≥ 1; polynomial polydisk/global theorems need no residue-field assumption, while the Laurent finite-union theorem assumes hFinRes.",
        },
        # --- Lens A #3 (S 92) | Lens B #20 (86) | Lens C #4 (93) | Bucket 1 ---
        {
            "scores": {"publishability": 23, "originality": 19, "surprise_sharpness": 18, "unconditionality": 19, "proof_depth": 13},
            "campaign_rank": 20,
            "campaign_score": 86,
            "campaign_rationale": "Eliminates the finite-residue-field restriction hFinResidue in favor of hFinRes (covering infinite residue fields like F_p^{alg}((t))^{perf}) with zero polynomial Henselianity across four major 2-variable curve families.",
            "form_rank": 4,
            "form_score": 93,
            "form_rationale": "Complete 2-variable Laurent × split-polynomial Berkovich decomposition mechanized in Lean 4 with zero finite-residue compactness (hFinResidue) and zero polynomial Henselianity (IsHenselianVal).",
            "vetting_bucket": 1,
            "vetting_note": "100% self-contained 2-variable Laurent × split-polynomial engine using ONLY hFinRes (zero hFinResidue, zero IsHenselianVal); ready to lead directly.",
            "literature_calibration": "",
            "title": "Master 2-Variable Laurent × Split-Polynomial Global W_n Engine Over Infinite Residue Fields (hFinRes Only, Zero IsHenselianVal)",
            "short_title": "Infinite-Residue 2-Var Global W_n Engine (hFinRes Only, Zero IsHenselianVal)",
            "frontier": "B",
            "wave": 10,
            "epistemic_badge": "Unconditional Lean",
            "plain_english": "Previous 2-variable global curve W_n theorems required a FINITE residue field (hFinResidue) to cover the integral box by finitely many residue disks. We break through that wall completely: on Lˣ × (L \\ {G_U = 0}) for ANY split polynomial G_U = a_G ∏(U − α_j)^{e_j}, the global all-length W_n image is ALWAYS a finite union of affine Z/p^nZ-cosets using ONLY hFinRes (finite residue Artin–Schreier quotient — covering infinite algebraically closed residue fields such as F_p^{alg}((t))^{perf}!) and ZERO polynomial Henselianity (IsHenselianVal) — yielding immediate infinite-residue global theorems for all central hyperplane arrangements, coprime binomial cusps, split A_{2k-1} tacnodes (including inseparable char-2 double tacnodes!), and split binomial curves.",
            "math_statement_latex": "\\forall p \\ge 2,\\; n \\ge 1,\\; G_U = a_G \\prod_{j=1}^r (U - \\alpha_j)^{e_j}:\\ \\text{under } \\mathrm{hFinRes}\\text{ ONLY (NO }\\mathrm{hFinResidue}\\text{, NO }\\mathrm{IsHenselianVal}\\text{),}\\ \\operatorname{im}_{\\wp_n}(W|_{L^\\times \\times (L \\setminus V(G_U))})\\text{ finite union of cosets.}",
            "lean_decls": [
                ("W10PerfectBivarGeneral", "rat2_laurent_split_poly_global_infinite_res_Wn"),
                ("W10PerfectBivarGeneral", "rat2_central_hyperplane_arr_infinite_res_Wn"),
                ("W10PerfectBivarGeneral", "rat2_binomial_cusp_coprime_infinite_res_Wn"),
                ("W10PerfectBivarGeneral", "rat2_tacnode_split_infinite_res_Wn"),
                ("W10PerfectBivarGeneral", "rat2_binomial_curve_split_infinite_res_Wn"),
            ],
            "proof_sketch": "Apply the Frobenius bijection U ↦ U^{p^M} to strip all p-divisible S-exponents across the entire Witt tuple simultaneously via inductive V-shift peeling; decompose the Berkovich U-line into finitely many pole balls, open annuli, and vertex spheres, proving that on each vertex sphere all non-collapsed S-monomials give full surjectivity while constant-S terms reduce to 1-variable rational W_n over infinite residue fields; pull back central arrangements, coprime cusps, split tacnodes, and split binomial curves via torus/blowup charts.",
            "standalone_why": "Removes both finite-residue-field compactness and polynomial Henselianity simultaneously from 2-variable Artin–Schreier–Witt geometry, unlocking algebraically closed and infinite residue fields across all primes and Witt lengths.",
            "honest_scope": "100% unconditional in Lean for all p ≥ 2, all n ≥ 1, and all r ≥ 1 under PerfectRing L p + hHensel + hNontriv + hFinRes (ZERO hFinResidue, ZERO IsHenselianVal); Theorem 4D' assumes X^{d_0} − c^{1/p^e} splits over L (automatic over F_p^{alg}((t))^{perf}), while coprime cusps and central arrangements need zero splitting assumptions.",
        },
        # --- Lens A #4 (S 91) | Lens B #1 (96) | Lens C #11 (87) | Bucket 1 ---
        {
            "scores": {"publishability": 23, "originality": 18, "surprise_sharpness": 17, "unconditionality": 20, "proof_depth": 13},
            "campaign_rank": 1,
            "campaign_score": 96,
            "campaign_rationale": "The #1 strategic bridge in Frontier C: turns Wave 11 Mini-North-Star 2 (F_p(t)^h ≡_{∃∀_1∃_1} F_p((t))) directly into a 1-variable curve-fiber transfer problem σ(K_0) ≺_{∀_1∃_1} H*.",
            "form_rank": 11,
            "form_score": 87,
            "form_rationale": "Characteristic-free (including char 2) valued-field disjoint-ball multiplexing and ω_1-saturation back-and-forth diagram formalized cleanly in Mathlib4's FirstOrder.Language.",
            "vetting_bucket": 1,
            "vetting_note": "100% self-contained pure model theory of valued fields across all characteristics (including char 2); ready to lead directly.",
            "literature_calibration": "",
            "title": "Two-Sided Fixed-(1,1) Σ_3 Saturation Equivalence via Valued-Field Disjoint-Ball Quantifier Compression",
            "short_title": "Disjoint-Ball Quantifier Compression & Two-Sided Σ_3(1,1) Equivalence",
            "frontier": "C-Pos",
            "wave": 7,
            "epistemic_badge": "Unconditional Lean",
            "plain_english": "Usually, testing existential-universal-existential (Σ_3) transfer between valued fields requires unboundedly many universal variables because conjunctions grow the quantifier arity. We introduce Valued-Field Disjoint-Ball Quantifier Compression: using disjoint valuation balls, any finite conjunction of ∀_1∃_d formulas packs into a SINGLE ∀_1∃_d formula with zero arity growth — recovering an exact two-sided saturation equivalence at m = 1, d = 1!",
            "math_statement_latex": "H \\equiv_{\\exists\\forall_1\\exists_1}^{\\mathcal{L}_{\\mathrm{val}}(t)} K \\;\\Longleftrightarrow\\; \\exists\\,\\sigma : K \\hookrightarrow H^*,\\ \\sigma(K) \\prec_{\\forall_1\\exists_1}^{\\mathcal{L}_{\\mathrm{val}}(t)} H^*\\quad (\\text{all chars } p \\ge 2).",
            "lean_decls": [
                ("W7Sigma3Abhyankar", "forall_exists_conj_compress"),
                ("W7Sigma3Abhyankar", "sigma3_dimOne_equiv_iff_sigma_ae_elem"),
                ("W7Sigma3Abhyankar", "sigma3_fixedM_anyD_equiv_iff_sigma_ae_upward"),
            ],
            "proof_sketch": "Partition the universal variable y across pairwise disjoint valuation neighborhoods of distinct field points (handling characteristic 2 cleanly without dividing by 2) to multiplex finitely many ∀_1∃_d formulas into one formula of identical arity, then run the standard compactness + ω₁-saturation diagram argument.",
            "standalone_why": "A crisp, purely model-theoretic theorem for valued fields of arbitrary characteristic that eliminates arity blowup in fixed-m ∀∃-types and gives an exact two-sided semantic characterization of Σ_3(1,1) elementary equivalence.",
            "honest_scope": "100% unconditional in Lean across all characteristics (including p = 2) for any nontrivial valued fields with an existential embedding.",
        },
        # --- Lens A #5 (S 91) | Lens B #3 (94) | Lens C #9 (89) | Bucket 2 ---
        {
            "scores": {"publishability": 23, "originality": 18, "surprise_sharpness": 17, "unconditionality": 20, "proof_depth": 13},
            "campaign_rank": 3,
            "campaign_score": 94,
            "campaign_rationale": "Eliminates EVERY finite-layer Φ_N, irreducible Frobenius-Moore Θ_Frob, same-variable 2-operator, and arbitrary-k multi-operator linear L_wild separator between RCrit p and R1Quot p across all primes p ≥ 2.",
            "form_rank": 9,
            "form_score": 89,
            "form_rationale": "All-prime ultrametric Gaussian elimination, arbitrary-k multi-operator CRT back-substitution, full positive+negative linear L_wild QE, and AdjoinRoot(f) ray functionals across R_1 and RCrit p.",
            "vetting_bucket": 2,
            "vetting_note": "Vet framing around truncated perfectoid rings R_1 and non-APF critical towers RCrit p with Jahnke / Kartas / Anscombe.",
            "literature_calibration": "Unifies Wave 9's 1-dim AS kernel + all-degree Θ_Frob with Wave 10's all-prime same-variable collapse and arbitrary-k ultrametric multi-operator CRT & full linear L_wild QE.",
            "title": "All-Prime Arbitrary-k Multi-Operator Linear L_wild QE, Ultrametric CRT, & Irreducible Θ_Frob Collapse on Truncated Perfectoid Rings R_1 (with RCrit p Transfer)",
            "short_title": "All-Prime Multi-Op Linear L_wild QE & Ultrametric CRT on R_1",
            "frontier": "A",
            "wave": 10,
            "epistemic_badge": "Unconditional Lean",
            "plain_english": "Over the truncated perfectoid ring R_1 = O_{L̂}/(t) (directly central to the Jahnke–Kartas / Anscombe–Jahnke tilting program), we prove across EVERY prime p ≥ 2 that arbitrary-k ultrametric multi-operator CRT surjectivity holds whenever {u_i^{-p}} are F_p-independent mod O_L, yielding full positive+negative multi-operator linear L_wild quantifier elimination and exact same-variable 2-operator collapse. As a direct application to non-APF critical Artin–Schreier tower rings RCrit p, splitting z^p − t^{1-1/p}z = 1 kills strictly the 1-dimensional line F_p·[1] in R_1/H while transferring ALL finite-layer Φ_N, binary Θ_AS, all-degree irreducible Frobenius-Moore Θ_Frob(f), same-variable 2-operator collapse, arbitrary-k CRT, and full linear L_wild QE verbatim from R_1 to RCrit p.",
            "math_statement_latex": "\\forall p \\ge 2,\\; k \\ge 1:\\ R_1 \\models \\text{arbitrary-}k\\text{ CRT surj. \\& linear }\\mathcal{L}_{\\mathrm{wild}}\\text{ QE};\\quad \\ker(R_1/H \\to \\mathrm{RCrit}_p/H) = \\mathbb{F}_p \\cdot [1]\\text{ transfers }\\Phi_N, \\Theta_{\\mathrm{Frob}}(f), \\text{CRT \\& linear QE to }\\mathrm{RCrit}_p.",
            "lean_decls": [
                ("W10R1MultiOpCRT", "R1_multiOp_CRT_surjective"),
                ("W10R1MultiOpCRT", "RCrit_multiOp_CRT_surjective"),
                ("W10R1MultiOpCRT", "RCrit_multiOp_Lwild_linear_QE"),
                ("W10R1MultiOpCRT", "RCrit_sameVar_twoOp_collapse_pureRing"),
                ("W10R1MultiOpCRT", "R1_twoOp_sum_eq_univ_iff"),
                ("W9RCritAcidTest", "rcrit_AS_kernel_iff"),
                ("W9RCritAcidTest", "RCrit_satisfies_ThetaFrob"),
            ],
            "proof_sketch": "Prove the canonical inverse-p-th-power scale u^{-p} is scaled uniformly by the global unit (pascalPN p 1 1)^p under asExtEmbed p, preserving all mod-O_L linear independence relations verbatim; run ultrametric Gaussian elimination + disjoint valuation-band back-substitution for arbitrary-k CRT surjectivity and full positive+negative linear QE; apply Fermat c_0^{p-1} = 1 to force γ ∈ ((p-1)/p, 1) for same-variable 2-op collapse; and pair with Wave 9's AdjoinRoot(f) ray functional for all-degree Θ_Frob.",
            "standalone_why": "Establishes a complete all-prime linear quantifier elimination and ultrametric Chinese Remainder theorem for arbitrary-k wild operators on truncated perfectoid rings R_1 (with direct application to non-APF critical towers RCrit p), demonstrating striking algebraic rigidity in equal-characteristic wild ramification.",
            "honest_scope": "100% unconditional in Lean for every prime p ≥ 2, every k ≥ 1, every N ≥ 1, and every irreducible f ∈ F_p[X] of degree ≥ 2; full elementary equivalence RCrit p ≡? R1Quot p remains the exact Wave 11 Mini-North-Star 3 target.",
        },
        # --- Lens A #6 (S 90) | Lens B #13 (89) | Lens C #3 (94) | Bucket 1 ---
        {
            "scores": {"publishability": 23, "originality": 18, "surprise_sharpness": 17, "unconditionality": 17, "proof_depth": 15},
            "campaign_rank": 13,
            "campaign_score": 89,
            "campaign_rationale": "Clears every Kodaira reduction type of 5-coefficient Weierstrass cubics for p ≥ 5 plus all multiplicative, cuspidal, tacnode, and arbitrary binomial curves for all p ≥ 2, isolating wild char-2/3 additive AS defect as the exact Mini-North-Star 1 boundary.",
            "form_rank": 3,
            "form_score": 94,
            "form_rationale": "16,497-line Lean 4 geometric resolution engine covering all Kodaira reduction types (p ≥ 5), all-char Euler critical-point lifting, (1,k)-weighted tacnode blowups, and SL_2(Z) binomial linearization.",
            "vetting_bucket": 1,
            "vetting_note": "Self-contained 2-variable non-Archimedean curve classification in Lean with explicitly stated char p ≥ 5 vs. all-p multiplicative/cuspidal/tacnode/binomial scopes.",
            "literature_calibration": "Extends Wave 9's smooth/nodal/cuspidal cubics to ALL 5-coefficient Weierstrass cubics (good, multiplicative, all additive Kodaira types, singular) in char p ≥ 5 and arbitrary-exponent binomial & A_{2k-1} tacnode curves across all p ≥ 2.",
            "title": "Global All-Length W_n Classification for All Char p ≥ 5 Weierstrass Cubics & All-p Multiplicative, Tacnode, & Binomial Curves",
            "short_title": "All Char p ≥ 5 Weierstrass Cubics & All-p Singular/Binomial Curve W_n",
            "frontier": "B",
            "wave": 10,
            "epistemic_badge": "Unconditional Lean",
            "plain_english": "Achieves complete global L² \\ {G = 0} all-length Artin–Schreier–Witt W_n finite-union-of-cosets classification across virtually the entire landscape of low-degree and singular plane curves: EVERY 5-coefficient Weierstrass cubic (c₁, c₂, c₃, c₄, c₆) ∈ L⁵ in characteristic p ≥ 5 (good, multiplicative, ALL additive Kodaira types, singular nodal & cuspidal — not even requiring integrality!), EVERY good or multiplicative/nodal integral Weierstrass cubic (including char-2 ordinary/multiplicative with unit c₁) and singular cuspidal cubic in ALL characteristics p ≥ 2, EVERY separable A_{2k-1} tacnode, and EVERY arbitrary-exponent binomial curve Y^a − c X^b (zero splitting hypothesis).",
            "math_statement_latex": "\\forall n \\ge 1,\\; G \\in \\bigl\\{E_{\\mathrm{Weier}}\\ (p \\ge 5\\text{ ALL }c_i \\in L),\\; E_{\\mathrm{good/mult}}\\ (p \\ge 2),\\; Y^2+c_1 X^k Y - c_2 X^{2k},\\; Y^a - c X^b\\bigr\\}:\\ \\operatorname{im}_{\\wp_n}(W|_{L^2 \\setminus V(G)})\\text{ finite union of cosets.}",
            "lean_decls": [
                ("W10PerfectBivarGeneral", "rat2_weierstrass_char_ge5_all_global_finite_union_cosets_Wn"),
                ("W10PerfectBivarGeneral", "rat2_weierstrass_good_or_mult_global_finite_union_cosets_Wn"),
                ("W10PerfectBivarGeneral", "rat2_weierstrass_char2_ordinary_or_mult_global_Wn"),
                ("W10PerfectBivarGeneral", "rat2_weierstrass_singular_cuspidal_global_Wn"),
                ("W10PerfectBivarGeneral", "rat2_tacnode_global_finite_union_cosets_Wn"),
                ("W10PerfectBivarGeneral", "rat2_binomial_curve_general_global_Wn"),
            ],
            "proof_sketch": "For all-p multiplicative Weierstrass cubics, prove the all-characteristic Euler identity U∂_U Ḡ + V∂_V Ḡ − 2Ḡ = −U³ and lift the unique Hensel critical point (u₀, v₀) ∈ m_L²; for char p ≥ 5, complete the square/cube to short Weierstrass and run global Tate/Newton-polygon recursive resolution across every additive Kodaira type; resolve A_{2k-1} tacnodes via (1, k)-weighted blowups and arbitrary binomial curves Y^a − c X^b via positive-exponent SL_2(Z) torus linearization + rat2_laurent_smooth_annulus_Wn.",
            "standalone_why": "First machine-verified global all-length Witt cohomology classification covering every Kodaira reduction type of elliptic curves (p ≥ 5), all char-2 ordinary/multiplicative Weierstrass cubics, arbitrary tacnodes, and arbitrary binomial curves.",
            "honest_scope": "Unconditional in Lean under PerfectRing L p, IsHenselianVal v (not even needed for singular cuspidal cubics), and hFinResidue; smooth additive (wild) bad-reduction Weierstrass cubics in char 2 and char 3 hit immediate Artin–Schreier defect extensions (documented explicitly in Wave 10 probe2) and remain an open Wave 11 target.",
        },
        # --- Lens A #7 (S 89) | Lens B #16 (88) | Lens C #7 (90) | Bucket 1 ---
        {
            "scores": {"publishability": 22, "originality": 18, "surprise_sharpness": 17, "unconditionality": 18, "proof_depth": 14},
            "campaign_rank": 16,
            "campaign_score": 88,
            "campaign_rationale": "Closes EVERY finite affine planar line arrangement (zero IsHenselianVal) AND supplies the reusable tropical-complement, hFinRes-only Laurent-smooth annulus, and (1,k)-weighted singularity blowup engines for Wave 11 Mini-North-Star 1.",
            "form_rank": 7,
            "form_score": 90,
            "form_rationale": "Non-recursive 2-level Berkovich line-arrangement engine (zero IsHenselianVal) unified with k-variable tropical dominance, MvLaurent Newton contraction, and (1,k)-weighted blowup infrastructure.",
            "vetting_bucket": 1,
            "vetting_note": "100% self-contained 2-level Berkovich decomposition, multivariate tropical dominance, Newton-contraction, and weighted-blowup W_n engines; ready to lead directly.",
            "literature_calibration": "Unifies Wave 10's arbitrary finite affine planar line arrangements (zero IsHenselianVal) with Wave 9–10's universal k-variable tropical complement, hFinRes-only Laurent-smooth annulus, and (1,k)-weighted separable singularity blowup engines.",
            "title": "Global All-Length W_n Classification for Arbitrary Finite Affine Planar Line Arrangements, Tropical Complements, Smooth Annuli, & Weighted Blowups",
            "short_title": "Arbitrary Finite Affine Line Arrangements, Tropical & Weighted-Blowup W_n",
            "frontier": "B",
            "wave": 10,
            "epistemic_badge": "Unconditional Lean",
            "plain_english": "Establishes the reusable geometric Artin–Schreier–Witt W_n resolution toolkit across all primes p ≥ 2 and all Witt lengths n ≥ 1: (1) EVERY finite affine planar line arrangement G(X, Y) = ∏_{j=1}^r (a_j X + b_j Y + c_j) of arbitrary size, concurrency, and parallelism has a finite-union-of-cosets W_n-image (and is NIP (in fact stable under additive translates)) with ZERO polynomial Henselianity (IsHenselianVal); (2) on the open tropical complement of ANY k-variable polynomial (hFinRes only) and any valuation-ball-invariant Laurent-smooth annulus over Polynomial (MvLaurent 1 L) (hFinRes only, ZERO hFinResidue!), the W_n-image is a finite union of cosets; and (3) on the entire integral box O_L² \\ {G = 0} for arbitrary-degree curves with smooth points, ordinary m-fold singularities, and separable (1, k)-weighted singularities (including A_{2k-1} tacnodes), finite-union tameness holds unconditionally.",
            "math_statement_latex": "\\forall p \\ge 2,\\; n \\ge 1:\\ \\operatorname{im}_{\\wp_n}(W|_{L^2 \\setminus \\bigcup_{j=1}^r \\ell_j}),\\ \\operatorname{im}_{\\wp_n}(W|_{D_{\\mathrm{trop}}(G)}),\\ \\operatorname{im}_{\\wp_n}(W|_{D_1 \\times \\mathfrak{m}_L}),\\ \\operatorname{im}_{\\wp_n}(W|_{\\mathcal{O}_L^2 \\setminus V(G_{\\mathrm{wt-sing}})})\\ \\text{all finite unions of cosets.}",
            "lean_decls": [
                ("W10PerfectBivarGeneral", "rat2_affine_line_arrangement_global_finite_union_cosets_Wn"),
                ("W10PerfectBivarGeneral", "rat2_affine_line_arrangement_Wn_NIP"),
                ("W9PerfectWnGlobalBivar", "mvRat_tropical_complement_finite_union_cosets_Wn"),
                ("W10PerfectBivarGeneral", "rat2_laurent_smooth_annulus_Wn"),
                ("W10PerfectBivarGeneral", "rat2_weighted_sing_integral_box_finite_union_cosets_Wn"),
                ("W9PerfectWnGlobalBivar", "rat2_poly_graph_global_finite_union_cosets_Wn"),
            ],
            "proof_sketch": "For arbitrary affine line arrangements, run a non-recursive 2-level Berkovich decomposition over X_crit spheres and open X-annuli using monomial-dominance product preservation (zero IsHenselianVal); on tropical chambers expand geometric series into Laurent approximants; straighten Laurent-smooth annuli via simplified Newton contraction over Polynomial (MvLaurent 1 L) under hFinRes only; and resolve (1, k)-weighted singularities via G(X, X^k T) = X^{mk}·weightedBlowupPoly(G, k, m).",
            "standalone_why": "Completely settles all-length Artin–Schreier–Witt classification and NIP on arbitrary hyperplane arrangements in A² while providing arbitrary-degree, arbitrary-genus non-Archimedean tropical, smooth-annulus, and weighted-blowup resolution engines.",
            "honest_scope": "100% unconditional in Lean for all p ≥ 2, all n ≥ 1, and all r ≥ 0; affine arrangements need hFinResidue (zero IsHenselianVal), tropical complements need only hFinRes (zero IsHenselianVal), Laurent-smooth annuli need IsHenselianVal + hFinRes (zero hFinResidue), and weighted singularity integral boxes use IsHenselianVal + hFinResidue.",
        },
        # --- Lens A #8 (S 89) | Lens B #21 (85) | Lens C #8 (90) | Bucket 1 ---
        {
            "scores": {"publishability": 22, "originality": 18, "surprise_sharpness": 17, "unconditionality": 19, "proof_depth": 13},
            "campaign_rank": 21,
            "campaign_score": 85,
            "campaign_rationale": "Pushes mixed-rank wild Artin–Schreier disjunctions into 2 universal variables with nonlinear moving poles and 3-pole M_{0,4} crossings over arbitrary-rank coarse value groups, sealing a major Σ_3(2,1) front.",
            "form_rank": 8,
            "form_score": 90,
            "form_rationale": "Generic char-p K_0-algebra polar recurrence, arbitrary-rank rational slope-ordering lemma over LinearOrderedCommGroupWithZero, and 3-chart GL_2(Z) M_{0,4} blowup formalization.",
            "vetting_bucket": 1,
            "vetting_note": "100% self-contained arbitrary-rank valuation & algebraic polar-recurrence engine; ready to lead directly.",
            "literature_calibration": "",
            "title": "Arbitrary-Rank Global 2-Variable Moving-Pole & M_{0,4} Crossing (W-Disj) Transfer Engine (Σ_3(2,1))",
            "short_title": "Arbitrary-Rank 2-Var Moving-Pole & M_{0,4} Crossing (W-Disj) Transfer",
            "frontier": "C-Neg",
            "wave": 10,
            "epistemic_badge": "Unconditional Lean",
            "plain_english": "Pushes wild Artin–Schreier disjunctions (W-Disj) into m = 2 universal variables with moving poles and 3-pole crossings over arbitrary-rank coarse value groups Γ_w! Despite proving that global single-branch rigidity already fails for 2-variable Laurent polynomials via a Berkovich cover, our master arbitrary-rank M_{0,4} normal-form engine (uniting all 5 ultrametric regimes via unimodular GL_2(Z) blowups and an arbitrary-rank rational slope-ordering lemma) proves unconditional global (H*)² transfer for arbitrary bivariate Laurent polynomials, arbitrary nonlinear polynomial-graph moving poles y₁ = f(y₂), and full 3-pole crossing M_{0,4} moving poles y₁ y₂ (y₁ − y₂).",
            "math_statement_latex": "\\forall p \\ge 2,\\; \\text{arbitrary-rank }\\Gamma_w,\\; \\forall\\text{ mixed-rank } L_i:\\ \\Bigl(\\forall y_1, y_2,\\; \\bigvee_{i=1}^k \\exists z,\\; L_i(z) = \\frac{P_i(y_1, y_2)}{y_1^{a_i} y_2^{b_i} (y_1 - y_2)^{c_i}}\\Bigr)\\text{ transfers } K_0 \\Rightarrow H^*.",
            "lean_decls": [
                ("W10Sigma3CurvesCI", "additive_disj_m04_crossing_moving_pole_stdCoarsen_transfer"),
                ("W10Sigma3CurvesCI", "additive_disj_moving_pole_graph_stdCoarsen_transfer"),
                ("W10Sigma3CurvesCI", "additive_disj_bivar_laurent_stdCoarsen_transfer"),
                ("W10Sigma3CurvesCI", "m04_normal_form_transfer"),
                ("W10Sigma3CurvesCI", "exists_pos_slope_preserving_val_order"),
                ("W10Sigma3CurvesCI", "bivar_laurent_berkovich_breaks_global_rigidity"),
            ],
            "proof_sketch": "Develop a generic char-p K₀-algebra bottom-up polar recurrence (working simultaneously over K₀[Y₂], Localization.Away(X(1+X)), and BivarLaurent K₀); prove exists_pos_slope_preserving_val_order over arbitrary-rank LinearOrderedCommGroupWithZero Γ₀ to handle Q-incommensurable value pairs; unify all 5 ultrametric regimes in m04_normal_form_transfer; and cover M_{0,4} by a 3-chart ultrametric blowup + y ↦ y⁻¹ homogenization.",
            "standalone_why": "Establishes arbitrary-rank, all-prime global transfer for 2-variable moving-pole and M_{0,4} crossing wild additive disjunctions despite the failure of global section rigidity.",
            "honest_scope": "100% unconditional in Lean for all primes p ≥ 2, arbitrary mixed ranks r_i ≥ 1, and arbitrary-rank coarse value groups Γ_w over a Henselian Cartier DVR K₀ ↪ H*; general higher-degree irreducible polar curves Q(y₁, y₂) = 0 (nodal/cuspidal) remain an open Σ_3(2,1) frontier.",
        },
        # --- Lens A #9 (S 89) | Lens B #33 (76) | Lens C #22 (80) | Bucket 1 ---
        {
            "scores": {"publishability": 22, "originality": 18, "surprise_sharpness": 19, "unconditionality": 20, "proof_depth": 10},
            "campaign_rank": 33,
            "campaign_score": 76,
            "campaign_rationale": "Exposes a sharp char-2 vs. odd-p global phase transition in imperfect F_p((t)) while sealing moving-depth bilinear hyperquadrics above depth p.",
            "form_rank": 22,
            "form_score": 80,
            "form_rationale": "All-prime global hyperquadric classification via explicit nondegenerate quadratic forms vs. char-2 diagonal/Frobenius elimination and sharp moving-depth washout.",
            "vetting_bucket": 1,
            "vetting_note": "100% self-contained algebraic & valuation theorem over F_p((t)); ready to lead directly.",
            "literature_calibration": "",
            "title": "Global Imperfect Odd-p vs. Char-2 Bilinear Hyperquadric Dichotomy & Sharp Moving-Depth Washout",
            "short_title": "Odd-p vs. Char-2 Global Bilinear Hyperquadric Dichotomy on F_p((t))",
            "frontier": "C-Neg",
            "wave": 7,
            "epistemic_badge": "Unconditional Lean",
            "plain_english": "On imperfect F_p((t)), the simple Artin–Schreier triple (X, Y, t X Y) cuts out the non-affine bilinear hyperquadric c = a·b on the open polydisk m_K^2 for every prime p — yet globally on all of K × K, characteristic 2 and odd primes split dramatically! For every odd prime p ≥ 3, c = a·b survives GLOBALLY on K × K, whereas at p = 2 it collapses completely via the explicit witness U = t^{-6}, V = t^{-3} + t^4; and under moving-depth scaling, hyperquadrics survive up to depth p (4 at p = 2) and wash out completely at p + 1 (5 at p = 2).",
            "math_statement_latex": "\\text{Odd } p \\ge 3:\\ \\operatorname{im}_{\\wp}(X, Y, tXY)\\big|_{K^2} \\text{ cuts out } c = ab;\\qquad p = 2:\\ \\text{collapses globally via } (t^{-6},\\, t^{-3}+t^4).",
            "lean_decls": [
                ("W7ImperfectBilinear", "imperfect_odd_p_global_bilinear_hyperquadric"),
                ("W7ImperfectBilinear", "imperfect_char2_global_bilinear_collapse"),
                ("W7ImperfectBilinear", "imperfect_Fp_polydisk_bilinear_dual_numbers"),
                ("W7ImperfectBilinear", "moving_bilinear_washout_odd_p_ge_succ"),
                ("W7ImperfectBilinear", "moving_bilinear_H_S4_S3_S2_indistinguishable"),
            ],
            "proof_sketch": "Analyze the p-adic valuation parity of polar cancellations in z_1^p − z_1 = X, z_2^p − z_2 = Y: for odd p, leading pole degrees of X Y cannot collide with t^{-1} mod p, forcing exact residue multiplication c = ab globally; at p = 2, even-exponent squares permit a direct resonance cancelling the cross-term. For moving depth d, exhibit exact ray cancellations once d ≥ p + 1 (d ≥ 5 for p = 2).",
            "standalone_why": "A remarkably crisp characteristic-2 vs. odd-p phase transition in imperfect Laurent series fields, paired with the exact dual-number F_p[ε]/(ε^2) polydisk law and sharp moving-depth washout thresholds.",
            "honest_scope": "100% unconditional in Lean across all primes p ≥ 2 for K = F_p((t)), sharply contrasted in the same file with global surjectivity over perfect L.",
        },
        # --- Lens A #10 (S 87) | Lens B #10 (91) | Lens C #10 (88) | Bucket 3 ---
        {
            "scores": {"publishability": 21, "originality": 17, "surprise_sharpness": 16, "unconditionality": 19, "proof_depth": 14},
            "campaign_rank": 10,
            "campaign_score": 91,
            "campaign_rationale": "Demonstrates constructive absolute K_0-unwinding across arbitrary-depth perturbed Kuhlmann towers, higher-order ferocious defect, and cross-coupled rat.rk = 2 (d ≥ 4) towers directly escaping Wave 9's relative-base obstruction.",
            "form_rank": 10,
            "form_score": 88,
            "form_rationale": "Constructive multivariate Banach contraction in MvPowerSeries (Fin (m+1)) K_0, unified all-prime Bézout étale Jacobian identity, and rank-free unimodular rat.rk = 2 resolution.",
            "vetting_bucket": 3,
            "vetting_note": "Vet absolute K_0-unwinding terminology and local power-series vs. global Popescu ind-smoothness scope with Kuhlmann / Popescu / Temkin.",
            "literature_calibration": "Unifies Wave 9's single-step Kuhlmann/étale unwinding with Wave 10's arbitrary-depth perturbed coupled Kuhlmann towers, unified Bézout ferocious master & trichotomy, and cross-coupled rat.rk = 2 (d ≥ 4) unwinding.",
            "title": "Absolute K_0-Unwinding of Multi-Step Coupled Kuhlmann Towers, Unified Bézout Ferocious Defect, & Cross-Coupled rat.rk = 2 (d ≥ 4) Towers",
            "short_title": "Absolute K_0-Unwinding of Multi-Step Kuhlmann, Bézout Ferocious & rat.rk=2",
            "frontier": "C-Pos",
            "wave": 10,
            "epistemic_badge": "Unconditional Lean",
            "plain_english": "Escapes Wave 9's relative-base obstruction by unwinding wide families of char-p valuation defect directly over the regular ground field K₀ across all primes p ≥ 2: pure arbitrary-depth m-step coupled Kuhlmann towers collapse into 1D smooth K₀(v_m) ↪ K₀[[T]] giving unconditional infinite-depth/stage L_val(t)-transfer; perturbed arbitrary-depth towers (any integral perturbations w(δ_j) ≤ 1) satisfy J ≡ I_m (mod m_w) with constructive unique MvPowerSeries lifts; a unified Bézout master theorem (G'(U) ≡ 1 mod m_w for all q_i ∈ Z) unwinds both polar and supercritical non-polar ferocious equations alongside a sharp Subcritical/Critical/Supercritical trichotomy; and an all-rank 1-step unimodular cone resolution unwinds cross-coupled rat.rk = 2 (d ≥ 4) Kuhlmann towers.",
            "math_statement_latex": "\\text{Pure }m\\text{-step Kuhlmann} \\Rightarrow \\mathcal{L}_{\\mathrm{val}}(t)\\text{-transfer};\\quad \\text{Perturbed }m\\text{-step} \\Rightarrow J \\equiv I_m \\bmod \\mathfrak{m}_w \\land \\exists!\\,\\text{MvPS lift};\\quad \\text{Bézout ferocious \\& }\\mathrm{rat.rk}=2\\text{ unwind over }K_0.",
            "lean_decls": [
                ("W10HStarAbsUnwind", "kuhlmann_infinite_coupled_tower_Lval_transfer"),
                ("W10HStarAbsUnwind", "kuhlmann_multistep_perturbed_etale_jacobian"),
                ("W10HStarAbsUnwind", "mvPowerSeries_coupled_kuhlmann_lift"),
                ("W10HStarAbsUnwind", "ferocious_bezout_standard_etale_master"),
                ("W10HStarAbsUnwind", "ferocious_nonpolar_trichotomy_over_K0"),
                ("W10HStarAbsUnwind", "cross_coupled_ratRk2_kuhlmann_etale_unwind"),
                ("W9NonBirationalUnwind", "nonbirational_as_tower_unwind_Lval_transfer"),
            ],
            "proof_sketch": "Show pure m-step Kuhlmann towers self-replicate as z_j = v_{j+1}^{-p^N} inside K₀(v_m) ↪ K₀[[T]]; prove multivariate Banach contraction fixed points in MvPowerSeries (Fin (m+1)) K₀ for integral perturbations; apply Bézout a m = b p + 1 to obtain G'(U) ≡ (Q+1) − Q = 1 (mod m_w) in every char p; and resolve v_3^p/v_2 in 1 unimodular step with zero rank-1 assumption for cross-coupled rat.rk = 2 towers.",
            "standalone_why": "Demonstrates concretely across multi-step Kuhlmann, ferocious, and rat.rk = 2 (d ≥ 4) families that absolute K₀-unwinding overcomes defect obstructions blocking both birational LU and relative ind-smoothness.",
            "honest_scope": "100% Lean-verified across all primes p ≥ 2; pure infinite-depth towers achieve end-to-end L_val(t)-transfer (assuming IsLargeField K₀ / LaurentSeries), while promoting perturbed MvPowerSeries & rat.rk = 2 charts to full L_val(t)-transfer and resolving p | m critical ferocious equations are active Wave 11 targets.",
        },
        # --- Lens A #11 (S 86) | Lens B #29 (80) | Lens C #18 (82) | Bucket 1 ---
        {
            "scores": {"publishability": 21, "originality": 18, "surprise_sharpness": 17, "unconditionality": 19, "proof_depth": 11},
            "campaign_rank": 29,
            "campaign_score": 80,
            "campaign_rationale": "Maps the sharp transition of 1-variable (W-Disj) where global section rigidity breaks at degree 1 via Berkovich covers yet H*-transfer continues unconditionally.",
            "form_rank": 18,
            "form_score": 82,
            "form_rationale": "Lucas-shifted witness construction, finite-tree pruning for arbitrary-depth solvable W_n towers, pole-cluster H*-transfer, and explicit degree-1 Berkovich cover counterexample.",
            "vetting_bucket": 1,
            "vetting_note": "100% self-contained mixed-rank additive disjunctions & Berkovich cover counterexample; ready to lead directly.",
            "literature_calibration": "",
            "title": "Generalized Mixed-Rank Katz–Gabber (W-Disj) Rigidity, Solvable W_n Towers, vs. Degree-1 Berkovich Cover Counterexample",
            "short_title": "Mixed-Rank (W-Disj) Global Rigidity vs. Degree-1 Berkovich Cover Break",
            "frontier": "C-Neg",
            "wave": 9,
            "epistemic_badge": "Unconditional Lean",
            "plain_english": "Can a finite disjunction of wildly ramified Artin–Schreier or solvable Witt-tower branches cover a punctured ball without a single branch splitting? For arbitrary mixed-rank additive/Artin–Schreier polynomials and arbitrary-depth solvable W_n towers we prove strict polar rigidity and transfer to H* — YET for rational functions P_i/Q_i, global single-branch section rigidity breaks already at DEGREE 1 across all primes via a Berkovich open cover, while transfer to H* STILL succeeds!",
            "math_statement_latex": "\\text{Poly / Solvable } W_n\\text{ tower (W-Disj)} \\implies \\text{polar rigidity \\& } H^*\\text{-transfer};\\qquad \\text{Rational (W-Disj)} \\implies H^*\\text{-transfer YES, global single-branch rigidity FAILS at deg } 1.",
            "lean_decls": [
                ("W8Sigma3WildDefect", "additive_disj_polar_rigidity"),
                ("W8Sigma3WildDefect", "solvable_as_tower_noncompact_transfer"),
                ("W9DefectCISeparator", "additive_disj_general_rational_stdCoarsen_transfer"),
                ("W9DefectCISeparator", "rational_berkovich_cover_breaks_global_section_rigidity"),
                ("W8Sigma3WildDefect", "finite_index_bounded_disj_covers_ball"),
            ],
            "proof_sketch": "For polynomial/Laurent branches, construct a single Lucas-shifted witness u = t^{-M} + t^{-(M-s)} escaping all nontrivial branches simultaneously, and iterate finite-tree pruning for depth-n solvable towers. For general rational P_i/Q_i, isolate finite pole clusters for H*-transfer, while exhibiting an explicit 3-branch degree-1 cover {y^{-1}, (y−1)^{-1}, …} that covers the valuation ring without any single branch holding globally.",
            "standalone_why": "Maps the exact razor-sharp boundary of wild Artin–Schreier disjunctions (W-Disj) across polynomial, solvable tower, bounded-domain, and rational regimes.",
            "honest_scope": "100% unconditional in Lean for all primes p ≥ 2, arbitrary mixed ranks r_i ≥ 1, and arbitrary solvable tower depth n ∈ N.",
        },
        # --- Lens A #12 (S 86) | Lens B #35 (74) | Lens C #15 (84) | Bucket 1 ---
        {
            "scores": {"publishability": 21, "originality": 17, "surprise_sharpness": 17, "unconditionality": 19, "proof_depth": 12},
            "campaign_rank": 35,
            "campaign_score": 74,
            "campaign_rationale": "Completely classifies 2-step non-abelian nilpotent Artin–Schreier equations over perfect valued fields and uncovers the odd-p quadratic resonance collapse.",
            "form_rank": 15,
            "form_score": 84,
            "form_rationale": "Full m-row Leibniz normal form, odd-prime quadratic resonance collapse, and exact-shell Chord–Newton Freeze-and-Solve + Bézout perturbation machinery across all primes.",
            "vetting_bucket": 1,
            "vetting_note": "100% self-contained non-abelian Artin–Schreier dichotomy over perfect rank-1 valued fields; ready to lead directly.",
            "literature_calibration": "",
            "title": "Complete Zero-Gap Heisenberg (f_1, f_2, f_3) Dichotomy, Odd-p Quadratic Resonance, & Simultaneous 2-Curve Surjectivity",
            "short_title": "Zero-Gap Non-Abelian Heisenberg Dichotomy & 2-Curve Surjectivity",
            "frontier": "B",
            "wave": 6,
            "epistemic_badge": "Unconditional Lean",
            "plain_english": "For any 2-step non-abelian Heisenberg Artin–Schreier system ℘(z_1) = f_1(x) − α, ℘(z_2) = z_1 f_2(x) + f_3(x) − β on an open ball over a perfect valued field, we close EVERY remaining gap: the β-image is EITHER a single point or ALL of L/℘(L) (with a newly discovered odd-prime quadratic resonance collapse f_2 = 2c(f_1 − α), f_3 = c(f_1 − α)² collapsing via ℘(cz_1²)!), and two simultaneous uncollapsed nonlinear curves surject onto (L/℘(L))² via Bézout + Chord–Newton freezing.",
            "math_statement_latex": "\\forall p \\ge 2,\\ \\forall\\text{ uncollapsed } f_1,\\ \\forall (f_2, f_3, \\alpha):\\ \\operatorname{im}_{\\wp}(z_1 f_2 + f_3) \\in \\bigl\\{\\{[\\beta_0]\\},\\; L/\\wp(L)\\bigr\\}.",
            "lean_decls": [
                ("PosHeisLII", "heisenberg_general_complete_dichotomy"),
                ("PosHeisLII", "heisenberg_odd_prime_quadratic_resonance_collapse"),
                ("PosHeisLII", "two_simultaneous_nonlinear_curves_general_h_surjective"),
            ],
            "proof_sketch": "Develop the exact m-row Leibniz normal form and quadratic z_1-shift equivalence, peel off collapsed f_2 terms to expose the odd-p quadratic resonance obstruction, and handle all non-resonant cases via exact-shell Chord–Newton Freeze-and-Solve coupled with iterated Bézout perturbations.",
            "standalone_why": "Completely classifies 2-step non-abelian nilpotent Artin–Schreier equations over perfect rank-1 valued fields with zero missing edge cases and uncovers a genuine char-p > 2 quadratic resonance phenomenon.",
            "honest_scope": "100% unconditional in Lean across all primes p ≥ 2, all uncollapsed f_1, arbitrary (f_2, f_3, α), and general nonconstant multipliers h_1, h_2.",
        },
        # --- Lens A #13 (A 83) | Lens B #11 (90) | Lens C #16 (84) | Bucket 3 ---
        {
            "scores": {"publishability": 20, "originality": 15, "surprise_sharpness": 16, "unconditionality": 20, "proof_depth": 12},
            "campaign_rank": 11,
            "campaign_score": 90,
            "campaign_rationale": "Establishes the exact model-theoretic NIP/IP and NTP_2/TP_2 dichotomy at EVERY Witt length n ≥ 1: every fixed-denominator finite-union curve family is unconditionally NIP while moving poles shatter strictly at the top Witt layer with zero equality.",
            "form_rank": 16,
            "form_score": 84,
            "form_rationale": "Zero-valuation-hypothesis combinatorial VC-bound (K+1)^N < 2^K paired with all-length Verschiebung top-layer shattering, quantitative Witt continuity for zero-eq IP, and exact TP_2 iff.",
            "vetting_bucket": 3,
            "vetting_note": "Vet IP reciprocal-shattering lineage explicitly against Kaplan–Scanlon–Wagner (2011) with model theorists (Scanlon / Kaplan / Jahnke); affine subgroup coset unions are stable (hence NIP, rather than NIP-and-unstable) under additive translates, while strict top-layer W_n shattering and zero-eq rational W_n IP are self-contained.",
            "literature_calibration": "Explicitly credits Kaplan–Scanlon–Wagner (2011), whose IP proof for infinite fields of characteristic p already uses reciprocals (x − a_i)^{-1} in Artin–Schreier quotients (Originality calibrated to 15/20); our genuinely new contribution pairs strict top-layer W_n shattering (trivial W_{n-1} truncations everywhere), zero-equality rational W_n IP, and exact TP_2 iff [L : ℘(L)] = ∞ with a zero-valuation combinatorial VC-bound showing fixed-denominator affine coset unions are NIP (in fact stable under additive translates).",
            "title": "All-Length W_n Strict Top-Layer IP Shattering, Zero-Equality Rational IP, TP_2 Dichotomy, & Stability/NIP of Affine Coset Unions",
            "short_title": "All-Length W_n Top-Layer IP Shattering, Zero-Eq Rational IP & TP_2 Dichotomy",
            "frontier": "B",
            "wave": 10,
            "epistemic_badge": "Unconditional Lean",
            "plain_english": "Pinpoints the sharp model-theoretic NIP/IP and TP_2 phase transition across EVERY Witt length n ≥ 1 over characteristic-p perfect valued fields. On the wild side, parameter-varying poles shatter arbitrarily at EVERY Witt length n ≥ 1 — yielding full surjective shattering, strict top-layer W_n shattering (where ALL W_{n-1}-truncations vanish identically at every witnessing point!), zero-equality existential 1-variable rational W_n IP, and an exact TP_2 dichotomy iff [L : ℘(L)] = ∞. On the tame side, a purely combinatorial VC-dimension bound ((K + 1)^N < 2^K, zero valuation hypotheses) proves every finite union of affine Z/p^nZ-cosets — hence all char-p ≥ 5 Weierstrass cubics and all finite affine line arrangements — is NIP (in fact stable under additive Witt translates).",
            "math_statement_latex": "\\forall n \\ge 1:\\ \\text{moving poles shatter strictly at top layer } W_n\\ (\\text{trivial } W_{n-1})\\text{ \\& zero-eq }W_n\\text{ IP},\\quad \\mathrm{TP}_2 \\iff [L:\\wp(L)]=\\infty;\\qquad \\mathrm{FiniteUnionAffineCosetsWn}(P) \\implies \\mathrm{NIP}\\ (\\text{stable under translates}).",
            "lean_decls": [
                ("W10PerfectBivarGeneral", "finite_union_affine_cosets_Wn_NIP"),
                ("W10PerfectBivarGeneral", "translation_inv_Wn_full_surjective_shattering"),
                ("W10PerfectBivarGeneral", "translation_inv_Wn_top_layer_IP_shattering"),
                ("W10PerfectBivarGeneral", "pure_rational_1var_Wn_IP_no_equality"),
                ("W10PerfectBivarGeneral", "rat2_weierstrass_char_ge5_Wn_NIP"),
                ("W7PerfectGlobal", "minimal_bilinear_W1_TP2_array"),
                ("W7PerfectGlobal", "finite_wp_blocks_bilinear_TP2"),
            ],
            "proof_sketch": "For NIP, count realizable translate-intersection subsets of a K-tuple across N affine cosets as at most (K + 1)^N < 2^K at K = 2^{N+3}. For all-length W_n IP, apply exact_rat1_shell_Wn_image + p^r-peeling to prove full surjective shattering into (W_n(L)/℘_n W_n(L))^N, then feed Verschiebung-shifted top-layer targets V^{n-1}([α₀]) for strict top-layer shattering, and combine exact_coupled_Wn_image with quantitative Witt continuity for zero-equality rational W_n IP.",
            "standalone_why": "Extends the Kaplan–Scanlon–Wagner (2011) reciprocal-pole IP phenomenon to arbitrary Witt length with genuinely new strict top-layer W_n shattering and zero-equality rational formulas, paired with exact TP_2 characterization and stability/NIP of fixed-denominator affine coset unions.",
            "honest_scope": "100% unconditional in Lean across all primes p ≥ 2 and all Witt lengths n ≥ 1 (finite_union_affine_cosets_Wn_NIP is purely algebraic over any char-p field L; IP/top-layer/zero-equality shattering assume PerfectRing L p, hHensel, hNontriv, and hNotTriv : ∃ α₀, ¬ InWP p α₀).",
        },
        # --- Lens A #14 (A 83) | Lens B #23 (84) | Lens C #14 (85) | Bucket 1 ---
        {
            "scores": {"publishability": 20, "originality": 16, "surprise_sharpness": 16, "unconditionality": 19, "proof_depth": 12},
            "campaign_rank": 23,
            "campaign_score": 84,
            "campaign_rationale": "Eliminates general polynomial-RHS Katz–Gabber, length-2 W_2 superelliptic, and Kummer/hyperelliptic curves from Σ_3(1,2) over every nontrivial char-p Henselian field without discreteness or residue assumptions.",
            "form_rank": 14,
            "form_score": 85,
            "form_rationale": "General arbitrary-rank nontrivial char-p Henselian curve-solvability suite (two-stage W_2 Hensel lifting and Bézout lead-scaling) paired with sharp valuation-obstruction counterexamples.",
            "vetting_bucket": 1,
            "vetting_note": "100% self-contained Hensel-lifting curve solvability theorems with sharp boundary counterexamples; ready to lead directly.",
            "literature_calibration": "",
            "title": "Universal Solvability of General Polynomial-RHS Katz–Gabber, W_2 Superelliptic, & Kummer/Hyperelliptic Curves Over Nontrivial Char-p Henselian Fields",
            "short_title": "Katz–Gabber, W_2 Superelliptic & Kummer Curves Over Henselian Fields",
            "frontier": "C-Neg",
            "wave": 10,
            "epistemic_badge": "Unconditional Lean",
            "plain_english": "Over EVERY nontrivial characteristic-p Henselian valued field (M, v) — zero discreteness, zero Archimedeanity, zero residue-field assumptions — we prove universal solvability of three sweeping curve families: (1) general polynomial-RHS mixed-rank Katz–Gabber curves L(x₁) = P(x₂) whenever p ∤ deg P (or Cartier-reduced), paired with the sharp degree-p counterexample x₁^p − x₁ = t x₂^p + t² x₂ + 1; (2) all-prime length-2 Artin–Schreier–Witt W_2 superelliptic curves ℘_2(x₁, x₂) = (P₀(y), Q(P₀(y))) with p ∤ deg P₀ and deg Q ≤ p − 1; and (3) general Kummer/hyperelliptic curves x₁^n = P(x₂) with p ∤ n and gcd(n, deg P) = 1 — notably INCLUDING p | deg P (e.g., char-3 elliptic curves)!",
            "math_statement_latex": "\\forall\\text{ nontriv. char-}p\\text{ Henselian }(M,v):\\ \\exists\\, L(x_1)=P(x_2)\\ (p\\nmid\\deg P),\\quad \\exists\\,\\wp_2(x_1,x_2)=(P_0(y), Q(P_0(y)))\\ (\\deg Q \\le p-1),\\quad \\exists\\, x_1^n=P(x_2)\\ (\\gcd(n,\\deg P)=1).",
            "lean_decls": [
                ("W10Sigma3CurvesCI", "katz_gabber_poly_curve_universal_solvable"),
                ("W10Sigma3CurvesCI", "asw_W2_superelliptic_curve_universal_solvable"),
                ("W10Sigma3CurvesCI", "kummer_hyperelliptic_curve_universal_solvable"),
                ("W10Sigma3CurvesCI", "as_curve_deg_p_with_linear_term_no_solution"),
                ("W10Sigma3CurvesCI", "even_hyperelliptic_curve_no_solution"),
            ],
            "proof_sketch": "Scale variables via Bézout identities A·lead^m = z₀^{p^r} (for Katz–Gabber) and A·lead^m = z₀^{p²} (for W_2) using uniform small elements killing all lower coefficients, then run monic simple-root Hensel lifting (two-stage 1D Hensel lifting U then Y for W_2 so the S_1-carry term dominates at scale w₀^{p(p-1)+1}); pair with sharp valuation-obstruction counterexamples at p | deg P and even hyperelliptic degree.",
            "standalone_why": "Establishes broad universal rational-point existence theorems for wild Katz–Gabber, W_2 Artin–Schreier–Witt, and Kummer/hyperelliptic curves over arbitrary nontrivial char-p Henselian valued fields.",
            "honest_scope": "100% unconditional in Lean for all primes p ≥ 2 over every nontrivial char-p Henselian valued field; W_2 superelliptic solvability assumes deg Q ≤ p − 1 (general independent two-polynomial W_2 curves with deg P_1 ≥ p deg P_0 remain open).",
        },
        # --- Lens A #15 (A 83) | Lens B #15 (89) | Lens C #12 (86) | Bucket 2 ---
        {
            "scores": {"publishability": 20, "originality": 17, "surprise_sharpness": 17, "unconditionality": 17, "proof_depth": 12},
            "campaign_rank": 15,
            "campaign_score": 89,
            "campaign_rationale": "Eliminates the entire infinite family of higher-degree tame-wild predicates E_n (n ≥ 2) via Galois involution tau2, rules out ring-level W_2 carry splitting at t^{1/4}, sharpens RCrit 2 ≇ R1Quot 2 to ∞ disjoint Z-chains vs. zero, and reveals the exact odd-prime 2/p-ball / multi-valued T_3 divergence guiding Wave 11 Mini-North-Star 3.",
            "form_rank": 12,
            "form_score": 86,
            "form_rationale": "Explicit order-2 ring automorphism tau2 on R1Quot 2 with mod-t^{1/2} descent, telescoping W_2 carry obstruction, infinite disjoint Z-chain family, and all-odd-p nilpotent 2/p-ball invariance.",
            "vetting_bucket": 2,
            "vetting_note": "Vet Galois involution tau2, E_n orthogonality, CritStep2Rel Z-chain invariants, and odd-prime 2/p-ball / CritStep3Rel quotient dynamics with Jahnke / Kartas / Anscombe.",
            "literature_calibration": "Unifies W10RCritEFGame §§1–4, DreamerW10EFDeep's all-prime pure-ring EnRel_prime_Tp_iff, and W10R1MultiOpCRT's all-prime tame E_n^{(p)} cutoff & p = 3 CritStep3Rel counterexample.",
            "title": "Galois Involution tau2, All-n EnRel Orthogonality, Zero W_2 Carry, Z-Chain Dichotomy, & Odd-Prime 2/p-Ball / Multi-Valued T_3 Asymmetry",
            "short_title": "Galois tau2, All-n E_n, Z-Chains, Zero W_2 & Odd-p 2/p-Ball",
            "frontier": "A",
            "wave": 10,
            "epistemic_badge": "Unconditional Lean",
            "plain_english": "Closes three major Π_2/Σ_3 separator mechanisms between RCrit and R_1 while uncovering the sharp structural divergence between p = 2 and odd primes p ≥ 3: (1) constructs the order-2 ring automorphism tau2 : R1Quot 2 →+* R1Quot 2 fixing im(asExtEmbed 2) and proves fixed-mod-t^{1/2} descent, yielding exact all-n ≥ 2 orthogonality EnRel n (RCrit 2) (toRCrit 2 0 a) ↔ EnRel n (R1Quot 2) a (paired with all-prime pure-ring EnRel_prime_Tp_iff and all-prime Hensel cutoff invariance); (2) proves the ring-level W_2 carry z_1² + t^{1/2} z_1 = z_0 t^{1/4} NEVER splits in RCrit 2, and R1Quot 2 has zero infinite backward CritStep2Rel-chains vs. countably infinitely many pairwise-disjoint Z-chains in RCrit 2; and (3) proves nontrivial 2/p-balls α + α² R exist iff p ≥ 3, proving universal E_1 ball-invariance, multi-valued T_3 on R1Quot 3 (unique on a²), and an all-odd-prime same-β pure-ring Σ_1-split.",
            "math_statement_latex": "\\tau_2^2=\\mathrm{id} \\implies \\forall n\\ge 2,\\, E_n(\\mathrm{RCrit}_2)\\!\\iff\\! E_n(R_1);\\quad W_2\\text{ carry never splits};\\quad 0\\text{ vs. }\\infty\\ T\\text{-}\\mathbb{Z}\\text{-chains};\\quad (\\exists\\alpha,\\,\\alpha^2\\ne 0)\\iff p\\ge 3.",
            "lean_decls": [
                ("W10RCritEFGame", "tau2_involutive"),
                ("W10RCritEFGame", "En_RCrit_iff_R1"),
                ("W10RCritEFGame", "RCrit_W2_carry_never_splits"),
                ("W10RCritEFGame", "RCrit_infinitely_many_disjoint_critStep2_Z_chains"),
                ("DreamerW10EFDeep", "EnRel_prime_Tp_iff"),
                ("W10RCritEFGame", "isInvPElem_sq_nontrivial_iff_odd_prime"),
                ("W10RCritEFGame", "odd_prime_T3_multivalued_on_IsInvPElem"),
                ("W10RCritEFGame", "R1_odd_prime_same_beta_ball_sigma1_split"),
                ("W10R1MultiOpCRT", "critStep3_R1_and_RCrit"),
            ],
            "proof_sketch": "Apply tau2 to U^{2^n} = φ(a)(1 + U) to force val(tau2 U + U) ≥ 1/2 (since 1/(2(2^n − 1)) ∉ Z[1/2]) and descend mod t^{1/4}; rule out W_2 carries via solution-independence mod {0, b²} and a δ₀ = 3/4 telescoping ray; construct explicit 4-term dyadic fixed points b_J for Z-chains; and for odd primes p ≥ 3 shift w_0 by nilpotent d = −α y v(1 + w_0) for universal 2/p-ball E_1 invariance while splitting same-β balls via 1 ∉ InH p.",
            "standalone_why": "Exhibits a remarkably elementary Galois-involution proof of infinite-family tame-wild orthogonality inside truncated perfectoid rings, sharpens RCrit 2 ≇ R1Quot 2 to an explicit dynamical Z-chain spectrum, and explains why odd-prime critical dynamics live modulo the 2/p-ball.",
            "honest_scope": "tau2, En_RCrit_iff_R1, RCrit_W2_carry_never_splits (for b = t^{1/4}), and Z-chains are Lean-verified at p = 2; EnRel_prime_Tp_iff, all-prime E_1 ball-invariance, and same-β Σ_1-splits hold for ALL primes p ≥ 3 (CritStep3Rel counterexample at p = 3); global E_n reflection for odd p remains open.",
        },
        # --- Lens A #16 (A 82) | Lens B #8 (92) | Lens C #13 (86) | Bucket 2 ---
        {
            "scores": {"publishability": 19, "originality": 17, "surprise_sharpness": 17, "unconditionality": 17, "proof_depth": 12},
            "campaign_rank": 8,
            "campaign_score": 92,
            "campaign_rationale": "Matches the entire infinite vertical 2^N-root tower, canonical I_∞ 2-tuple types, and the previously open (T-depth = ∞, EnRel 2) mixed type between RCritUltra 2 and R1Ultra 2 — directly powering Wave 11 Mini-North-Star 3.",
            "form_rank": 13,
            "form_score": 86,
            "form_rationale": "Lucas-binomial power-of-p Pascal collapse, denominator-free u_0 = t/(1 + t/δ) algebra, and explicit ultraproduct (Filter.Germ) infinite vertical 2^N-root tower isomorphism.",
            "vetting_bucket": 2,
            "vetting_note": "Vet nonstandard ultrapower EF-game framing and power-of-p subsequence embeddings with Jahnke / Kartas / Anscombe.",
            "literature_calibration": "Unifies W10RCritEFGame §5, W10R1MultiOpCRT §4 (all-prime single-monomial (p-1)-th power I_∞ law), and DreamerW10EFDeep's infinite vertical 2^N-root tower & (T-depth = ∞, E_2) closure.",
            "title": "Power-of-p Ultrapower u_0 = t/(1 + t/δ) Law, Infinite Vertical 2^N-Root Tower EF Match, & (T-depth = ∞, E_2) Closure",
            "short_title": "Power-of-p Ultrapower u_0 & Infinite Vertical-Tower EF Match",
            "frontier": "A",
            "wave": 10,
            "epistemic_badge": "Unconditional Lean",
            "plain_english": "Along the existentially closed power-of-p ultrapower embedding rcritToUltraPow p : RCrit p ↪ R1Ultra p, all p^m − 1 intermediate Pascal terms cancel mod p, proving for EVERY prime p ≥ 2 that (rcritToUltraPow p (t^{1/p}))^{p-1} − diag(t^{(p-1)/p}) ∈ I_∞ \\ {0} (while t^{1/p} itself lands in I_∞ iff p = 2!). At p = 2, this yields the exact denominator-free ring identity u_N(δ_N + diag(t^{1/2^N})) = diag(t^{1/2^N}) δ_N, an explicit finite-precision I_∞-pullback sequence x_N ∈ RCrit 2 matching the canonical 2-tuple type of (u_1, diag(t^{1/2})), full closure of the (T-depth = ∞, E_2) mixed type, AND an exact match of the ENTIRE infinite vertical 2^N-root tower between RCritUltra 2 and R1Ultra 2!",
            "math_statement_latex": "\\forall p \\ge 2:\\ u_1^{p-1} - \\mathrm{diag}(t^{(p-1)/p}) \\in I_\\infty \\setminus \\{0\\};\\quad p=2:\\ \\mathrm{RCritUltra}_2\\text{ matches } \\mathrm{R1Ultra}_2\\text{ on } u_N(\\delta_N + t_N) = t_N \\delta_N\\ (\\forall N)\\text{ \\& }(\\text{depth}=\\infty, E_2).",
            "lean_decls": [
                ("W10R1MultiOpCRT", "asExtIter_pow_prime_tInvP_pow_pred"),
                ("W10R1MultiOpCRT", "rcritToUltraPow_tInvP_pow_pred_sub_mem_IInf"),
                ("W10RCritEFGame", "rcritToUltraPow2_u0_ring_formula"),
                ("W10RCritEFGame", "RCrit_finite_precision_IInf_pullback_seq"),
                ("W10RCritEFGame", "RCritUltra_matches_R1Ultra_IInf_2tuple_type"),
                ("DreamerW10EFDeep", "RCritUltra_R1Ultra_vertical_tower_match"),
                ("DreamerW10EFDeep", "RCritUltra_R1Ultra_Zchain_EnRel2_match"),
            ],
            "proof_sketch": "Use Lucas's theorem to collapse pascalPN p N (p^m) = 1 − t^{(1-1/p^{p^m})/p^N} for all primes p; construct the power-of-p existentially closed ultrapower embedding; build the explicit pullback sequence x_N = toRCrit 2 0 (t^{1/2} + t^{1 - 3/2^{N+2}}) avoiding both SplitIsInv2 and EnRel 2; lift to full vertical 2^N-root towers and apply diagonal T^d(a_0) sequences to match (T-depth = ∞, EnRel 2) in both ultrapowers.",
            "standalone_why": "Reveals deep nonstandard back-and-forth alignment between R1Ultra and RCritUltra across infinite vertical root towers and infinitesimal I_∞-pairs, providing the sharpest evidence yet toward settling RCrit p ≡? R1Quot p.",
            "honest_scope": "The power-of-p Pascal collapse and (p-1)-th power I_∞ membership are 100% Lean-verified for ALL primes p ≥ 2; the vertical 2^N-root tower EF match and (T-depth = ∞, E_2) closure are Lean-verified at p = 2; full arbitrary-tuple isomorphism RCritUltra ≅ R1Ultra remains open (Wave 11 Mini-North-Star 3).",
        },
        # --- Lens A #17 (A 82) | Lens B #12 (90) | Lens C #19 (82) | Bucket 2 ---
        {
            "scores": {"publishability": 19, "originality": 16, "surprise_sharpness": 16, "unconditionality": 20, "proof_depth": 11},
            "campaign_rank": 12,
            "campaign_score": 90,
            "campaign_rationale": "Separates unperfected RCritUnperf p unconditionally in L_ring while pinning down perfected RCrit p as the exact non-isomorphic yet existentially closed acid test for Th(R_1).",
            "form_rank": 19,
            "form_score": 82,
            "form_rationale": "Full colimit construction of RCrit p & RCritUnperf p over HahnSeries, all-prime pure-ring FO separation sentence, non-isomorphism via minLayer, and ultraproduct existential embedding.",
            "vetting_bucket": 2,
            "vetting_note": "Vet perfectoid non-APF tower framing and FirstOrder.Language.ring formalization scope with Jahnke / Kartas / Anscombe.",
            "literature_calibration": "",
            "title": "Unconditional All-Prime FO Separation of Unperfected RCritUnperf p vs. Perfected RCrit p Non-Isomorphism & Existential Closure",
            "short_title": "RCritUnperf FO Separation & Non-Isomorphism RCrit ≇ R1",
            "frontier": "A",
            "wave": 8,
            "epistemic_badge": "Unconditional Lean",
            "plain_english": "Two versions of the critical non-APF tower ring behave completely differently: the unperfected direct limit RCritUnperf p is unconditionally separated from R_1 by the simple first-order sentence ∀x ∃y, y^p = x (Frobenius fails at an exact minimal exponent 2p^{K-1} − 1), whereas its perfection RCrit p is NOT isomorphic to R_1 as a ring (realizing a bi-infinite critical chain omitted by R_1) yet embeds existentially closed into the ultrapower R_1^U!",
            "math_statement_latex": "\\mathrm{RCritUnperf}_p \\not\\equiv_{\\mathcal{L}_{\\mathrm{ring}}} R_1;\\qquad \\mathrm{RCrit}_p \\not\\cong_{\\mathrm{ring}} R_1\\ \\land\\ \\mathrm{RCrit}_p \\preceq_\\exists R_1^{\\mathcal{U}}\\quad (\\forall p \\ge 2).",
            "lean_decls": [
                ("W8R1NonAPF", "RCritUnperf_separated_from_R1_and_RCrit"),
                ("W8R1NonAPF", "RCritUnperf_not_frobenius_surjective"),
                ("W8R1NonAPF", "RCrit_not_ringEquiv_R1"),
                ("W8R1NonAPF", "rcritToUltra_existentially_closed"),
                ("W8R1NonAPF", "rcrit_pi2_criterion"),
            ],
            "proof_sketch": "For RCritUnperf p, track exact minimal non-p-divisible support exponent e_K = 2p^{K-1} − 1 with coefficient (−1)^{K−2} ≠ 0 to refute surjectivity of x ↦ x^p in FirstOrder.Language.ring. For perfected RCrit p, show every element of R1Quot p has bounded backward critical chain length (omitting the ω-type realized by RCrit p), while building an explicit stagewise ring embedding RCrit p ↪ R1Ultra p that is existentially closed.",
            "standalone_why": "Resolves the non-APF perfectoid truncation dichotomy across all primes p ≥ 2 and pins down RCrit p vs. R1Quot p as the sharp, non-isomorphic yet existentially closed acid test for completeness of Th(R_1).",
            "honest_scope": "100% unconditional in Lean for all primes p ≥ 2, using Mathlib's FirstOrder.Language.ring.Sentence for the formal FO separation of RCritUnperf p.",
        },
        # --- Lens A #18 (A 81) | Lens B #14 (89) | Lens C #17 (83) | Bucket 1 ---
        {
            "scores": {"publishability": 20, "originality": 14, "surprise_sharpness": 15, "unconditionality": 20, "proof_depth": 12},
            "campaign_rank": 14,
            "campaign_score": 89,
            "campaign_rationale": "Establishes the division-free O_v engine, Lean-internal d = 1 Local Uniformization, and the Compactness–Krasner barrier eliminating all compact Krasner-open Σ_3 separators.",
            "form_rank": 17,
            "form_score": 83,
            "form_rationale": "Division-free all-prime O_v definability, self-contained d = 1 Local Uniformization + bivariate Newton–Hensel specialization into K_0((T)), and topological tube-lemma Krasner barrier.",
            "vetting_bucket": 1,
            "vetting_note": "100% self-contained valuation-ring definability, 1D LU, and Krasner-tube barrier in Lean; ready to lead directly.",
            "literature_calibration": "",
            "title": "Uniform All-Prime Division-Free O_v-Definability, Unconditional d = 1 LU Transfer, & Compactness–Krasner Σ_3 Barrier",
            "short_title": "Uniform O_v-Def, d=1 LU & Compactness–Krasner Σ_3 Barrier",
            "frontier": "C-Pos",
            "wave": 6,
            "epistemic_badge": "Unconditional Lean",
            "plain_english": "Establishes three foundational positive-track theorems inside Lean: a uniform, division-free, zero-case-split ∃ and ∀ ring definition of the valuation ring O_v across ALL primes p ≥ 2; an unconditional d = 1 Local Uniformization & Pop-largeness existential transfer over imperfect char-p K₀; and the Compactness–Krasner Barrier proving that NO Krasner-open existential formula over a compact quantifier domain can ever separate F_p(t)^h from F_p((t)) at Σ_3.",
            "math_statement_latex": "\\mathcal{O}_v \\text{ uniformly }\\exists\\text{- and }\\forall\\text{-def. } (\\forall p \\ge 2);\\qquad H \\equiv_{\\exists\\forall_{d=1}}^{\\mathcal{L}_{\\mathrm{val}}(t)} K;\\qquad \\text{Krasner-open + compact } \\Sigma_3 \\text{ transfers unconditionally.}",
            "lean_decls": [
                ("PosLUBarrier", "mem_valRing_iff_exists_and_forall_all_primes"),
                ("PosLUBarrier", "exists_forall_dimOne_transfer_Lval"),
                ("PosLUBarrier", "compact_krasner_exists_forall_exists_transfer"),
                ("PosLUBarrier", "exists_forall_equiv_iff_sigma_ec"),
                ("PosLUBarrier", "finite_cartier_rank_collapses_to_coeffField"),
            ],
            "proof_sketch": "Use ℓ-th powers (ℓ = 3 for p = 2, ℓ = 2 for p > 2) to define O_v without division; formalize Frobenius-linear functionals + bivariate Newton–Hensel lifting to specialize 1-dimensional valuations into K₀((T)) and pull back via Pop largeness; combine the topological tube lemma with density of H in K for the Compactness–Krasner barrier.",
            "standalone_why": "Forms the core Lean formalization backbone for positive-characteristic existential transfer and shows why any future Σ_3 undecidability coding over F_p((t)) MUST escape either compactness or Krasner openness.",
            "honest_scope": "All Lean theorems are 100% unconditional across all primes p ≥ 2; the extension to d = 2, 3 (Abhyankar/Lipman, Cossart–Piltant) is documented in the companion paper synthesis.",
        },
        # --- Lens A #19 (A 79) | Lens B #2 (95) | Lens C #5 (92) | Bucket 3 ---
        {
            "scores": {"publishability": 19, "originality": 12, "surprise_sharpness": 15, "unconditionality": 20, "proof_depth": 13},
            "campaign_rank": 2,
            "campaign_score": 95,
            "campaign_rationale": "Decisively redirects Frontier C by proving non-birational existential transfer for d ≥ 4 defect extensions MUST escape non-defectless base valuation rings V_K and unwind absolutely over the regular field K_0.",
            "form_rank": 5,
            "form_score": 92,
            "form_rationale": "Constructive all-prime Liouville-gap transcendence and HahnSeries valuation-ring obstruction paired directly with smooth relative-dimension-1 lifting in Lean 4.",
            "vetting_bucket": 3,
            "vetting_note": "Vet framing carefully with Kuhlmann / Popescu / Temkin: Popescu's theorem asserts relative ind-smoothness in the defectless case (and ind-CI with defect), so this is a sharp, constructive Hahn-series boundary/obstruction over a defect base rather than a refutation of Popescu's published theorem.",
            "literature_calibration": "Reframed transparently per referee calibration: honors the Ostrowski–Kaplansky–Kuhlmann defect lineage and notes that Popescu (arXiv:2206.00472, 2305.00178, 2507.06743) proves ind-smoothness in the defectless case and ind-CI with defect; our constructive Hahn-series counterexample explicitly exhibits why relative ind-smoothness cannot extend unconditionally over non-defectless bases V_K and contrasts it directly with absolute K_0-unwinding.",
            "title": "Explicit Hahn-Series Boundary / Obstruction to Relative Ind-Smoothness Over Defect Bases (Ostrowski–Kaplansky–Kuhlmann / Popescu Context)",
            "short_title": "Explicit Hahn-Series Obstruction to Relative Ind-Smoothness",
            "frontier": "C-Pos",
            "wave": 9,
            "epistemic_badge": "Constructive Refutation",
            "plain_english": "In positive characteristic, Popescu's Néron-Desingularization program achieves ind-smoothness for defectless valuation extensions and ind-complete-intersection structure with defect. Can relative ind-smoothness over a base valuation ring V_K extend unconditionally to transcendence-degree-1 immediate extensions when the base itself is non-defectless? We construct an explicit Hahn-series boundary witness over K = K₀(ε^{1/p^∞}) proving the answer is NO: no finitely generated V_K-subalgebra containing the defect element lifts to any Henselian dense overfield, contrasting sharply with smooth algebras AND with Wave 10's absolute K₀-unwinding over the regular ground field.",
            "math_statement_latex": "\\forall p \\ge 2,\\; \\forall K_0\\ (\\operatorname{char} K_0 = p),\\; \\exists\\, V_K \\subset V' \\subset \\operatorname{Hahn}(\\mathbb{Z}[1/p], K_0)\\ \\text{immediate pure trans. trdeg } 1:\\ \\nexists\\, V_K\\text{-hom } A \\to \\mathcal{O}_{L,w_L}\\ \\text{into any Henselian dense overfield.}",
            "lean_decls": [
                ("W9NonBirationalUnwind", "popescu_relative_indSmooth_refutation"),
                ("W9NonBirationalUnwind", "popescu_trans_immediate"),
                ("W9NonBirationalUnwind", "uPopescu_transcendental_over_kuhlmannBase"),
                ("W9NonBirationalUnwind", "standard_smooth_relDimOne_lifts_to_henselian"),
                ("W10HStarAbsUnwind", "popescu_regular_base_escapes_relative_refutation"),
            ],
            "proof_sketch": "Inside HahnSeries (ZInvPSubring p) K₀, set K = K₀(ε^{1/p^∞}) and adjoin u = z − η where z satisfies the Kuhlmann Artin–Schreier defect equation z^p − z = ε^{-1} and η is a Liouville-gap series transcendental over K. The extension K(u)/K is pure transcendental and immediate, yet any V_K-hom from a subalgebra containing {y, X₁} into a Henselian dense overfield forces an Artin–Schreier root of ε^{-1}, contradicting Kuhlmann defect non-solvability; pair directly with mvPowerSeries_coupled_kuhlmann_lift over regular K₀.",
            "standalone_why": "Provides a clean, machine-verified Hahn-series obstruction clarifying the exact defect-base boundary in positive-characteristic valuation desingularization (Ostrowski–Kaplansky–Kuhlmann / Popescu) while proving that changing base to regular K₀ escapes the obstruction.",
            "honest_scope": "Unconditional in Lean for every prime p ≥ 2 and every characteristic-p field K₀; proves relative ind-smoothness fails over non-defectless V_K, while absolute ind-smoothness over the regular field K₀ remains open in general.",
        },
        # --- Lens A #20 (A 78) | Lens B #6 (93) | Lens C #20 (81) | Bucket 3 ---
        {
            "scores": {"publishability": 20, "originality": 14, "surprise_sharpness": 16, "unconditionality": 16, "proof_depth": 12},
            "campaign_rank": 6,
            "campaign_score": 93,
            "campaign_rationale": "Carves every composite-rank 4-fold and all residue-preserving Temkin p-alterations out of the 60-year d = 4 Local Uniformization wall while exposing a subtle inseparability trap in naive coarsening.",
            "form_rank": 20,
            "form_score": 81,
            "form_rationale": "Diamond-free K_0-algebra Cohen composition engine, explicit E_0/K_1 inseparability counterexample, rank-1 non-vacuity constructions, and parametric d ≤ 3 / Temkin transfer wrappers.",
            "vetting_bucket": 3,
            "vetting_note": "Vet parametric Cossart–Piltant (d ≤ 3) and Temkin p-alteration interface hypotheses with Temkin / Cossart–Piltant / Kuhlmann.",
            "literature_calibration": "Unconditionality (16/20) and Proof Depth (12/15) are honestly calibrated to reflect that d ≤ 3 Cossart–Piltant LU and Temkin smooth p-alterations are passed as explicit theorem hypotheses; the E_0/K_1 inseparability proof, diamond-free Cohen composition engine, and rank-1 non-vacuity constructions are 100% unconditional in Lean.",
            "title": "Exact Dimension-4 Composite-Rank Cohen Engine, E_0/K_1 Inseparability Trap, & Temkin p-Alteration Pushforward",
            "short_title": "d=4 Composite-Rank Reduction & E_0/K_1 Coarsening Inseparability Trap",
            "frontier": "C-Pos",
            "wave": 8,
            "epistemic_badge": "Parametric Lean + Paper",
            "plain_english": "In characteristic p, existential transfer between F_p(t)^h and F_p((t)) is open starting at transcendence degree 4 due to the 60-year Local Uniformization wall. We expose an algebraic inseparability trap in naive composite-rank lifting, bypass it with a diamond-free K₀-algebra Cohen engine that transfers ALL composite-rank 4-folds, prove non-vacuity of the remaining rank-1 wall, and establish an all-dimension Temkin p-alteration pushforward.",
            "math_statement_latex": "\\operatorname{trdeg}_{K_0} F = 4,\\ \\operatorname{rk}(w_F) \\ge 2 \\implies F \\hookrightarrow_{\\mathcal{L}_{\\mathrm{val}}(t)} H^*;\\quad \\text{residual } d=4 \\text{ wall} = \\{\\operatorname{rk}=1,\\ \\operatorname{rat.rk} \\in \\{1,2,3\\}\\text{ non-Abhyankar}\\}.",
            "lean_decls": [
                ("W8Dim4WallReduction", "composite_rank_dim4_cohen_Lval_transfer"),
                ("W8Dim4WallReduction", "dim4_exact_residual_wall_taxonomy"),
                ("W8Dim4WallReduction", "coarsening_residue_inseparable_over_K1"),
                ("W8Dim4WallReduction", "temkin_pAlteration_cohen_Lval_transfer"),
                ("W8Dim4WallReduction", "exists_rankOne_group_ratRk_two_and_three"),
            ],
            "proof_sketch": "Prove [k_{w_1} : k_{w_1}^p] = p with basis {1, t̄₀, …, t̄₀^{p-1}}, showing k_{w_1}/K_1 is provably inseparable; bypass separability via diamond-free iterated Laurent fields IterLaurent K_0 n and Pop largeness to chain two-step Cohen embeddings across composite ranks, and construct explicit Archimedean subgroups Z + √2 Z and Z + √2 Z + √3 Z proving non-vacuity of the rank-1 residual wall.",
            "standalone_why": "Carves out every composite-rank 4-fold and every residue-preserving Temkin p-alteration (in all dimensions d ≥ 1) from the classic positive-characteristic local uniformization bottleneck, while exposing a subtle inseparability pitfall in coarsening arguments.",
            "honest_scope": "The E_0/K_1 inseparability proof, Cohen composition engine, rank-1 group constructions, and assumption-parametric transfer wrappers are unconditionally Lean-verified; instantiating d ≤ 3 Cossart–Piltant / Temkin smooth p-alterations uses cited literature as explicit hypotheses.",
        },
        # --- Lens A #21 (A 78) | Lens B #18 (87) | Lens C #24 (79) | Bucket 2 ---
        {
            "scores": {"publishability": 18, "originality": 15, "surprise_sharpness": 15, "unconditionality": 20, "proof_depth": 10},
            "campaign_rank": 18,
            "campaign_score": 87,
            "campaign_rationale": "Proves RCritUltra p satisfies every postulate of R1SaturatedSpineAxioms and shows the bi-infinite Z-chain ω-type separating RCrit ≇ R_1 washes out completely in both ultrapowers.",
            "form_rank": 24,
            "form_score": 79,
            "form_rationale": "Filter.Germ nonprincipal ultrapower construction of R1Ultra & RCritUltra, mutual annihilator duality I_∞ = Ann(P_std), wild subcritical quotient, and explicit diagonal Z-chains.",
            "vetting_bucket": 2,
            "vetting_note": "Vet nonstandard saturated-spine axiomatization (P_std, I_∞, Double Annihilator Duality) with Jahnke / Kartas / Anscombe.",
            "literature_calibration": "",
            "title": "Complete Nonstandard Saturated Spine Collapse, Double Annihilator Duality, & Bi-Infinite Critical Chains",
            "short_title": "Ultrapower Spine Collapse & Double Annihilator",
            "frontier": "A",
            "wave": 9,
            "epistemic_badge": "Unconditional Lean",
            "plain_english": "Inside the nonprincipal ultrapowers R_1^U and RCrit^U, the prime standard ideal P_std and the square-zero infinitesimal radical I_∞ satisfy exact Double Annihilator Duality (I_∞ = Ann(P_std) and P_std = Ann(I_∞)), with wild non-tame residue domain R*/P_std. Remarkably, RCrit^U satisfies EVERY postulate of R1SaturatedSpineAxioms, AND both R_1^U/P_std and RCrit^U/P_std contain nonzero Z-indexed bi-infinite critical chains — proving that the ω-type separating RCrit ≇ R_1 completely washes out in ultrapowers!",
            "math_statement_latex": "\\mathrm{RCrit}^{\\mathcal{U}}_p \\models \\mathrm{R1SaturatedSpineAxioms}_p:\\ I_\\infty = \\operatorname{Ann}(P_{\\mathrm{std}}),\\ P_{\\mathrm{std}} = \\operatorname{Ann}(I_\\infty),\\ I_\\infty^2 = 0,\\ \\text{and BOTH } R_1^{\\mathcal{U}}/P_{\\mathrm{std}},\\ \\mathrm{RCrit}^{\\mathcal{U}}/P_{\\mathrm{std}} \\text{ have }\\mathbb{Z}\\text{-chains.}",
            "lean_decls": [
                ("W9RCritAcidTest", "RCritUltra_satisfies_spineAxioms"),
                ("W9RCritAcidTest", "RCritUltra_quot_PStd_has_biInf_critChain"),
                ("W9RCritAcidTest", "R1Ultra_quot_PStd_has_biInf_critChain"),
                ("W8R1NonAPF", "PStdUltra_eq_ann_IInfUltra"),
                ("W7R1Completeness", "R1Ultra_mod_PStd_wild_subcrit"),
            ],
            "proof_sketch": "Construct the nonprincipal ultrapowers via Filter.Germ omegaUltra, prove Principal Annihilator Duality and exact mutual annihilator characterizations by ultraproduct diagonalization, establish wild subcritical non-tameness of RCritUltra / P_std via a 5-line Frobenius-p^{n+1}-lift reduction to RCrit_alpha0_not_split, and build explicit diagonal Z-chains in both coarsened quotients.",
            "standalone_why": "Crystallizes the exact nonstandard model-theoretic anatomy of truncated perfectoid rings and explains rigorously why candidate recursive axiomatization T_{R_1}^{cand} cannot yet distinguish RCrit p from R_1.",
            "honest_scope": "100% unconditional in Lean for all primes p ≥ 2; shows why coarsened-spine axioms alone do not separate RCrit from R_1.",
        },
        # --- Lens A #22 (A 78) | Lens B #25 (83) | Lens C #23 (80) | Bucket 1 ---
        {
            "scores": {"publishability": 18, "originality": 15, "surprise_sharpness": 16, "unconditionality": 19, "proof_depth": 10},
            "campaign_rank": 25,
            "campaign_score": 83,
            "campaign_rationale": "Eliminates Wave 9's boundedness hypothesis on multi-layer defect CIs, proves the exact k=1 collision-ray odd-p vs. char-2 dichotomy on S1, and establishes cross-pod agreement that S1–S3 behave identically across H, K_0, H*.",
            "form_rank": 23,
            "form_score": 80,
            "form_rationale": "Cross-module formalization of unbounded multi-layer defect CI auto-bounding, exact k = 1 collision-ray cancellation identity across all primes, and finite-tree ferocious tower collapse.",
            "vetting_bucket": 1,
            "vetting_note": "100% self-contained cross-pod verified valuation & complete-intersection obstructions across all primes p ≥ 2; ready to lead directly.",
            "literature_calibration": "Unifies Wave 9's defect CI collapse & ∃_2 canonical witness chasm with Wave 10's unbounded multi-layer defect CIs S1–S3, k=1 collision-ray cancellation identity, and rigid 2-layer fixed-a_1 ferocious tower transfer.",
            "title": "Unbounded Multi-Layer Defect CIs (S1–S3), k = 1 Collision-Ray Dichotomy, Rigid 2-Layer Ferocious Towers, & ∃_2 Witness Chasm",
            "short_title": "Unbounded Defect CIs (S1–S3) & Collision-Ray Dichotomy",
            "frontier": "C-Neg",
            "wave": 10,
            "epistemic_badge": "Unconditional Lean",
            "plain_english": "Removes Wave 9's boundedness hypothesis on multi-layer coupled defect complete intersections across all primes p ≥ 2: proves exact unbounded obstructions for Kuhlmann–Cartier (p ≥ 3 vs. p = 2 dichotomy), 2-layer Kuhlmann–ferocious auto-bounding, and all-prime 2-layer coupled Kuhlmann (plus sharp +0 boundary); proves the complete 3-regime trichotomy and exact k = 1 collision-ray cancellation identity (U^p + t V^p)^{-1} − ℘(U^{-1}) = q^{p-2}/(1 + q^{p-1}) on mixed AS+Cartier S1 (solvable for odd p ≥ 3, obstructed at p = 2!), exact residue-jump obstructions on S2 & Layer-2-only ℘-perturbed S3, rigid polynomial-section collapse of 2-layer fixed-a_1 ferocious towers, and the ∃_2 canonical non-℘ witness chasm separating Z-group fields from Kuhlmann defect subfields.",
            "math_statement_latex": "\\text{S1 collision ray: }(U^p + tV^p)^{-1} - \\wp(U^{-1}) = \\frac{q^{p-2}}{1+q^{p-1}}\\ (p \\ge 3\\text{ solv. vs. }p=2\\text{ obs.});\\quad \\text{unbounded 2-layer Kuhlmann \\& ferocious towers transfer/collapse across } H, K_0, H^*.",
            "lean_decls": [
                ("W10Sigma3CurvesCI", "s1_collision_ray_odd_p_solvable_vs_char2_obs"),
                ("W10Sigma3CurvesCI", "unbounded_2layer_coupled_kuhlmann_all_prime_obs"),
                ("W10Sigma3CurvesCI", "two_layer_ferocious_fixed_a1_tower_transfer"),
                ("W10HStarAbsUnwind", "mixed_as_cartier_ci_sharp_threshold"),
                ("W10HStarAbsUnwind", "nonlinear_coupled_kuhlmann_crossTerm_obstruction"),
                ("W10HStarAbsUnwind", "layer2_only_kuhlmann_wp_perturbation_obstruction"),
                ("W9DefectCISeparator", "kuhlmann_defect_no_canonical_witness"),
            ],
            "proof_sketch": "Independently analyze S1–S3 from both the absolute-unwinding (W10HStarAbsUnwind) and ambient Z-group (W10Sigma3CurvesCI) sides; exploit auto-bounding and Cartier orthogonality to eliminate unbounded X_1 in 2-layer CIs; iterate finite-tree pruning on kernel roots of x_1^p + a_1 x_1 = 0 to collapse 2-layer fixed-a_1 ferocious towers to polynomial section pairs (S_1, S_2).",
            "standalone_why": "Charts the exact algebraic thresholds, discrete collision rays, and quantifier-complexity chasms of multi-layer positive-characteristic defect complete intersections.",
            "honest_scope": "100% unconditional in Lean across all primes p ≥ 2; extending the k = 1 collision-ray cancellation to the infinite ladder w(V) = w(U)^{2 - 1/p^k} (k ≥ 2) is an active Wave 11 target.",
        },
        # --- Lens A #23 (A 75) | Lens B #22 (85) | Lens C #21 (81) | Bucket 1 ---
        {
            "scores": {"publishability": 18, "originality": 13, "surprise_sharpness": 13, "unconditionality": 20, "proof_depth": 11},
            "campaign_rank": 22,
            "campaign_score": 85,
            "campaign_rationale": "Unlocks multi-equation selective p-basis unwinding of arbitrary-degree pure-inseparable complete intersections over char-p fields while preserving O_{w_1} and m_{w_1} identically.",
            "form_rank": 21,
            "form_score": 81,
            "form_rationale": "Clean AdjoinRoot(X^p − t_0) selective p-basis multi-equation unwinding architecture, MvPolynomial.pderiv commutation with Cartier expansion, and exact O_{w_1}/m_{w_1} valuation preservation.",
            "vetting_bucket": 1,
            "vetting_note": "100% self-contained algebraic unwinding and Cartier valuation-preservation theorem over AdjoinRoot(X^p − t_0); headlined around selective p-basis multi-equation unwinding & O_{w_1}/m_{w_1} preservation rather than the classical det(Res) = Norm(det) identity.",
            "literature_calibration": "Reframed honestly around selective p-basis multi-equation graph unwinding and exact O_{w_1}/m_{w_1} preservation (Originality 13/20), treating the underlying Weil-restriction Norm–Frobenius and determinant/rank identities as classical commutative-algebra building blocks.",
            "title": "Selective p-Basis Multi-Equation Pure-Inseparable Unwinding & Exact O_{w_1}/m_{w_1} Valuation Preservation (via Cartier–Weil Jacobian Laws)",
            "short_title": "Selective p-Basis Multi-Equation Unwinding & O_{w_1}/m_{w_1} Preservation",
            "frontier": "C-Pos",
            "wave": 10,
            "epistemic_badge": "Unconditional Lean",
            "plain_english": "Unwinds arbitrary-degree, multi-equation singular pure-inseparable complete intersections over any characteristic-p field E with t₀ ∉ E^p by expanding selectively in the p-basis {1, θ, …, θ^{p-1}} of A = E[θ]/(θ^p − t₀) while preserving BOTH the coarsened valuation ring O_{w_1} and maximal ideal m_{w_1} identically (w_1(U) ≤ 1 ↔ ∀i, w_1(u_i) ≤ 1). Backed by a clean Multivariate Cartier Chain Rule and Weil-restriction Jacobian master theorem (proving that any lifted r-equation n-variable A-system expands to a pr × pn E-system with Jacobian Weil(J_F), yielding smooth polynomial graphs without raising transcendence degree).",
            "math_statement_latex": "\\text{Selective }p\\text{-basis expansion on }E[\\theta]/(\\theta^p-t_0)\\text{ unwinds }r\\text{-eq pure-insep. systems to smooth graphs};\\quad w_1(U) \\le 1 \\iff \\forall i,\\, w_1(u_i) \\le 1;\\quad J_{\\mathrm{Weil}(F)} = \\mathrm{Weil}(J_F).",
            "lean_decls": [
                ("W10HStarAbsUnwind", "selective_pBasis_multiEq_graph_smooth"),
                ("W10HStarAbsUnwind", "selective_pBasis_cartier_valRing_preserv"),
                ("W10HStarAbsUnwind", "cartier_weil_multiEq_jacobian_master"),
                ("W10HStarAbsUnwind", "cartier_weil_det_eq_frob_det"),
                ("W10HStarAbsUnwind", "cartier_weil_rank_eq_p_mul"),
                ("W10HStarAbsUnwind", "cartier_norm_eq_frob"),
            ],
            "proof_sketch": "Observe that left multiplication L_α on A satisfies (L_α)^p = φ(α)·id in char p, yielding Norm_{A/E}(α)^p = φ(α)^p hence Norm_{A/E}(α) = φ(α); deduce Weil-restriction determinant and rank formulas via LinearMap.det_restrictScalars and tower finrank; prove MvPolynomial.pderiv commutes with coordinate extraction and Cartier expansion; and apply Wave 8's Cartier orthogonality for exact O_{w_1}/m_{w_1} preservation.",
            "standalone_why": "Provides a sharp, valuation-preserving selective p-basis unwinding toolkit that converts multi-equation pure-inseparable characteristic-p singularities into smooth polynomial graphs while preserving O_{w_1} and m_{w_1} identically.",
            "honest_scope": "100% unconditional in Lean for every prime p ≥ 2, every char-p field E with t₀ ∉ E^p, and arbitrary r, n ≥ 1.",
        },
        # --- Lens A #24 (A 75) | Lens B #32 (77) | Lens C #26 (78) | Bucket 2 ---
        {
            "scores": {"publishability": 18, "originality": 15, "surprise_sharpness": 15, "unconditionality": 17, "proof_depth": 10},
            "campaign_rank": 32,
            "campaign_score": 77,
            "campaign_rationale": "Maps the Nottingham automorphism group and k-fold additive intersection geometry of R_1 and separates R_1, R_{M4}, and R_Hahn at ∃∀.",
            "form_rank": 26,
            "form_score": 78,
            "form_rationale": "Explicit Nottingham automorphism subgroups G_N ≤ Aut(R_1) with exact Swan-conductor fixed rings, F_p-echelon k-fold intersection density, and parameter-free ∃∀ separation of R_1 / R_{M4} / R_Hahn.",
            "vetting_bucket": 2,
            "vetting_note": "Vet Nottingham-group fixed-ring and R_1/R_{M4}/R_Hahn terminology with Jahnke / Kartas / Anscombe.",
            "literature_calibration": "V2 forensic unconditionality = 17/20 (Nottingham fixed rings and k-fold intersection density are all-prime, while the intermediate Moore-4 ring RM4Quot is constructed at p = 2 with specific domain witness).",
            "title": "Nottingham Automorphism Group G_N ≤ Aut(R_1), Exact Fixed Rings, Sharp k-Fold Density, & 3-Way ∃∀ Separation",
            "short_title": "Nottingham Group G_N & 3-Way Exists-Forall R_1 Separation",
            "frontier": "A",
            "wave": 6,
            "epistemic_badge": "Unconditional Lean",
            "plain_english": "Maps the internal symmetry and additive geometry of R_1: computes the exact fixed subrings of the Nottingham automorphism subgroups G_N ≤ Aut(R_1) (R_1^{N(F_p)} = F_p ⊕ ⨁ F_p t^{1-1/p^n}), proves the sharp k-fold Artin–Schreier intersection density threshold r < 1 − V_max and iff spanning law (H_{x_1} ∩ … ∩ H_{x_k}) + H_z = R_1, and constructs a zero-axiom 3-way parameter-free ∃∀ separation of R_1, R_{M4}, and R_Hahn.",
            "math_statement_latex": "R_1^{N(\\mathbb{F}_p)} = \\mathbb{F}_p \\oplus \\bigoplus_{n \\ge 1} \\mathbb{F}_p t^{1-1/p^n};\\qquad \\bigl(\\bigcap_{i=1}^k H_{x_i}\\bigr) + H_z = R_1 \\iff z \\notin \\operatorname{span}_{\\mathbb{F}_p}(x_1,\\dots,x_k);\\qquad R_1 \\not\\equiv_{\\exists\\forall} R_{M_4} \\not\\equiv_{\\exists\\forall} R_{\\mathrm{Hahn}}.",
            "lean_decls": [
                ("R1AntiHahn", "R1_nottingham_fixed_ring_eq"),
                ("R1AntiHahn", "R1_GN_fixed_ring_eq"),
                ("R1AntiHahn", "R1_kfold_inter_add_Hz_iff"),
                ("R1AntiHahn", "R1_RM4_RHahn_three_way_separation"),
                ("R1AntiHahn", "R1_directed_union_ring_barrier"),
            ],
            "proof_sketch": "Determine the exact Swan conductor threshold for G_N fixing t^{1-m/p^n} (m ≤ p^N), apply F_p-valuation-echelonization for simultaneous k-fold surjectivity, and construct the complete Moore-4 tower subfield M4Subfield inside HahnSeries at p = 2 to separate R_1, RM4Quot, and RHahnQuot pairwise by pure-ring ∃∀ sentences.",
            "standalone_why": "Establishes the fundamental automorphism-group and additive-subgroup structure of truncated perfectoid rings R_1, connecting Nottingham group theory directly to first-order definability.",
            "honest_scope": "Nottingham fixed rings, k-fold intersection density, and Directed-Union ∀∃-barrier are Lean-verified for all primes p ≥ 2; the explicit Moore-4 intermediate ring RM4Quot is constructed at p = 2.",
        },
        # --- Lens A #25 (A 74) | Lens B #19 (86) | Lens C #28 (77) | Bucket 3 ---
        {
            "scores": {"publishability": 18, "originality": 14, "surprise_sharpness": 15, "unconditionality": 16, "proof_depth": 11},
            "campaign_rank": 19,
            "campaign_score": 86,
            "campaign_rationale": "Carves purely transcendental and defectless rank-1 4-folds out of the d = 4 wall while formally proving why Popescu's ind-CI theorem fails Pop largeness on X^p − t_0 Y^p = 0.",
            "form_rank": 28,
            "form_score": 77,
            "form_rationale": "Standard-étale valuation-witness Jacobian engine, power-series truncation smooth clearance, Popescu ind-smooth transfer wrapper, and direct X^p − t_0 Y^p = 0 singular-CI no-go.",
            "vetting_bucket": 3,
            "vetting_note": "Vet Popescu arXiv:2507.06743 / 2305.00178 instantiation hypotheses with Popescu / Pop / Kuhlmann.",
            "literature_calibration": "Parametric Lean transfer wrapper + unconditional singular-CI Zariski-density no-go.",
            "title": "Popescu Ind-Smooth Transfer vs. Singular Complete-Intersection Zariski-Density No-Go",
            "short_title": "Ind-Smooth Transfer vs. Singular CI Zariski-Density No-Go",
            "frontier": "C-Pos",
            "wave": 8,
            "epistemic_badge": "Parametric Lean + Paper",
            "plain_english": "How much weaker than full birational Local Uniformization can a desingularization hypothesis be and still yield existential transfer? We prove that Popescu ind-smoothness suffices completely (carving out all purely transcendental immediate and defectless separable rank-1 4-folds from the d = 4 wall!), while formally proving why Popescu's ind-Complete-Intersection theorem for char-p algebraic defect fails Pop largeness: X^p − t_0 Y^p = 0 has a singular point at (0,0) yet zero K₀-points in {Y ≠ 0}.",
            "math_statement_latex": "\\text{Ind-smooth } \\mathcal{O}_v \\implies \\mathcal{L}_{\\mathrm{val}}(t)\\text{-transfer};\\qquad X^p - t_0 Y^p = 0\\ (t_0 \\notin K_0^p) \\text{ has } (0,0) \\text{ yet zero } K_0\\text{-points with } Y \\neq 0.",
            "lean_decls": [
                ("W8PopescuSmoothInd", "indSmooth_Lval_transfer"),
                ("W8PopescuSmoothInd", "etale_valWitness_jacobian_unit"),
                ("W8PopescuSmoothInd", "powerSeries_truncation_smooth_clearance"),
                ("W8PopescuSmoothInd", "singular_ci_point_fails_zariski_density"),
            ],
            "proof_sketch": "Eliminate L_val(t) formulas to integral ring systems, verify tame ℓ-th root witnesses are standard étale (Jacobian unit), lift smooth K₀-points via Pop largeness + explicit power-series truncation clearance, and prove directly that t_0 ∉ K₀^p forces Y = 0 on X^p − t_0 Y^p = 0 over K₀.",
            "standalone_why": "Cleanly separates what works (ind-smooth / defectless) from what fails (singular complete intersections / algebraic defect) in the interface between Popescu's theorem and Pop largeness.",
            "honest_scope": "Both the ind-smooth transfer engine and the singular CI no-go are Lean-verified for all primes p ≥ 2 and all d ≥ 1; invoking Popescu arXiv:2507.06743 to instantiate HasIndSmoothCohenApprox on specific defectless extensions is parametric.",
        },
        # --- Lens A #26 (A 74) | Lens B #24 (84) | Lens C #29 (76) | Bucket 2 ---
        {
            "scores": {"publishability": 18, "originality": 14, "surprise_sharpness": 15, "unconditionality": 17, "proof_depth": 10},
            "campaign_rank": 24,
            "campaign_score": 84,
            "campaign_rationale": "Proves no bounded-degree Artin–Schreier language makes Th(R_1) model-complete and shows unbounded-degree Frobenius-Moore axioms are structurally mandatory.",
            "form_rank": 29,
            "form_score": 76,
            "form_rationale": "Explicit non-elementary self-embedding asExtEmbed (all p) plus 6-regime binary-AS reflection proof for moore4ExtEmbed : R1Quot 2 ↪ RM4Quot killing ThetaMoore4.",
            "vetting_bucket": 2,
            "vetting_note": "Vet R_1 non-model-completeness hierarchy and Moore-4 extension framing with Jahnke / Kartas / Anscombe.",
            "literature_calibration": "V2 forensic unconditionality = 17/20 (Step 1 and global linear QE are all-prime, while Step 2 moore4ExtEmbed is formalized at p = 2).",
            "title": "Two-Step Non-Model-Completeness Hierarchy & Incompleteness of {Φ_N} ∪ {Θ'_AS} for Th(R_1)",
            "short_title": "Non-Model-Completeness Hierarchy & Φ_N Incompleteness",
            "frontier": "A",
            "wave": 7,
            "epistemic_badge": "Unconditional Lean",
            "plain_english": "Can Th(R_1) be made model-complete by simply adding divisibility and a binary Artin–Schreier predicate? We prove NO in two explicit steps: Th(R_1) is not model-complete in L_ring ∪ {|} for any prime p ≥ 2 (via asExtEmbed), and at p = 2 STILL fails model completeness in L_ring ∪ {|, P_AS} (via moore4ExtEmbed killing Moore-4 while preserving/reflecting every binary AS equation!). Moreover, {Φ_N} ∪ {Θ'_AS} is provably incomplete for Th(R_1), while linear L_wild QE holds unconditionally.",
            "math_statement_latex": "\\mathrm{Th}(R_1) \\text{ not MC in } \\mathcal{L}_{\\mathrm{ring}}\\cup\\{\\mid\\}\\ (\\forall p) \\text{ nor } \\mathcal{L}_{\\mathrm{ring}}\\cup\\{\\mid,P_{\\mathrm{AS}}\\}\\ (p=2);\\quad \\{\\Phi_N\\} \\cup \\{\\Theta'_{\\mathrm{AS}}\\} \\not\\vdash \\Theta_{\\mathrm{Moore}_4}.",
            "lean_decls": [
                ("W7R1Completeness", "R1_not_model_complete_Lring"),
                ("W7R1Completeness", "R1_not_model_complete_Lring_div_PAS"),
                ("W7R1Completeness", "PhiN_schema_incomplete_for_R1"),
                ("W7R1Completeness", "R1_Lwild_linear_QE_global"),
            ],
            "proof_sketch": "Exhibit the non-elementary self-embedding asExtEmbed : R1Quot p ↪ R1Quot p preserving | while splitting critical AS, and at p = 2 construct moore4ExtEmbed : R1Quot 2 ↪ RM4Quot preserving and reflecting every binary Artin–Schreier equation across all 6 valuation regimes while killing ThetaMoore4 (and preserving all Phi_N). Pair with B. H. Neumann coset covering for global linear L_wild QE.",
            "standalone_why": "Maps the exact model-completeness obstructions of truncated perfectoid rings, explaining why any complete QE language for R_1 must include unbounded-degree Frobenius-Moore predicates.",
            "honest_scope": "R1_not_model_complete_Lring and R1_Lwild_linear_QE_global are Lean-verified for all primes p ≥ 2; R1_not_model_complete_Lring_div_PAS and PhiN_schema_incomplete_for_R1 are Lean-verified at p = 2.",
        },
        # --- Lens A #27 (A 74) | Lens B #34 (75) | Lens C #30 (76) | Bucket 1 ---
        {
            "scores": {"publishability": 17, "originality": 14, "surprise_sharpness": 15, "unconditionality": 19, "proof_depth": 9},
            "campaign_rank": 34,
            "campaign_score": 75,
            "campaign_rationale": "Seals every unipotent / nilpotent Artin–Schreier tower coding over imperfect F_p((t)) for all depths D ≥ 1.",
            "form_rank": 30,
            "form_score": 76,
            "form_rationale": "All-prime stabilizer rigidity/break transition at k = 3 and inductive arbitrary-depth-D unipotent tower UT_{D+1} two-scale decoupling over K^{p^{2D+3}}.",
            "vetting_bucket": 1,
            "vetting_note": "100% self-contained algebraic decoupling & stabilizer transition over F_p((t)); ready to lead directly.",
            "literature_calibration": "",
            "title": "Exact k = 3 S_4 Stabilizer Phase Transition & Arbitrary Depth-D UT_{D+1} Nilpotent Tower Decoupling",
            "short_title": "k=3 S_4 Stabilizer Transition & Depth-D UT_{D+1} Kill",
            "frontier": "C-Neg",
            "wave": 6,
            "epistemic_badge": "Unconditional Lean",
            "plain_english": "Seals the entire non-abelian nilpotent-group undecidability track over F_p((t)): proves an exact k = 3 phase transition where literal Heisenberg stabilizer equality holds for k ≤ 2 and breaks for ALL k ≥ 3 (yet Frobenius-sum laws remain indistinguishable), decouples 5-equation cross-coupled Heisenberg systems over K^{p^{11}}, and generalizes decoupling to ARBITRARY depth-D unipotent towers UT_{D+1} over K^{p^{2D+3}} for all primes p ≥ 2.",
            "math_statement_latex": "\\operatorname{Stab}(R_{\\mathrm{Heis}_1}, S_{4,k})\\text{ rigid for } k \\le 2,\\ \\text{breaks }\\forall k \\ge 3;\\qquad \\forall D \\ge 1,\\ \\mathrm{UT}_{D+1}\\text{ decouples on } K^{p^{2D+3}} \\setminus \\mathcal{O}.",
            "lean_decls": [
                ("KillHeisCollision", "Stab_RHeis1_spoof4_k2_all_odd_p"),
                ("KillHeisCollision", "Stab_RHeis1_spoof4_ne_ge3"),
                ("KillHeisCollision", "heis_twoscale_5eq_Kp11"),
                ("KillHeisCollision", "triNilpTower_twoscale_decoupling"),
                ("KillHeisCollision", "heis_ty_pair_trapped"),
            ],
            "proof_sketch": "Exhibit explicit Frobenius-sum reciprocals h_H(p, k) = (∑ t^{-p^j})^{-1} and ray-cancelled witnesses to break k ≥ 3 stabilizers; for arbitrary depth D, use finite (D − 1)-step triangular perturbations and forward m-root absorption (zero infinite series) to decouple UT_{D+1} towers completely.",
            "standalone_why": "Definitively closes arbitrary-depth unipotent/nilpotent Artin–Schreier coding over F_p((t)) and reveals a crisp k = 2 vs. k = 3 algebraic transition in Heisenberg stabilizers.",
            "honest_scope": "100% unconditional in Lean for all primes p ≥ 2 (including char-2 proper S_4^{(2)}) and all depths D ≥ 1.",
        },
        # --- Lens A #28 (A 72) | Lens B #26 (82) | Lens C #27 (77) | Bucket 3 ---
        {
            "scores": {"publishability": 18, "originality": 13, "surprise_sharpness": 14, "unconditionality": 16, "proof_depth": 11},
            "campaign_rank": 26,
            "campaign_score": 82,
            "campaign_rationale": "Transfers all Abhyankar valuations in every transcendence degree d ≥ 1 and catches Cartier-depth-2 Regime A2 inside d = p² ≥ 4.",
            "form_rank": 27,
            "form_score": 77,
            "form_rationale": "Exact algebraic invariance of Abhyankar valuations under ℓ-th root O_v-witness adjunction, Cartier-depth-2 Regime A2 formalization, and zero-custom-axiom Knaf–Kuhlmann transfer wrapper.",
            "vetting_bucket": 3,
            "vetting_note": "Vet Knaf–Kuhlmann (2005) parametric Local Uniformization interface and Cartier-depth-2 terminology with Kuhlmann.",
            "literature_calibration": "Parametric Lean wrapper for Knaf–Kuhlmann (2005); Abhyankar witness invariance, O_v-elimination, Cartier-depth-2 Regime A2, and coarse Newton–Hensel lifting are 100% unconditional in Lean.",
            "title": "All-Dimension Abhyankar Valuations, Exact ℓ-th Root Witness Preservation, & Cartier-Depth-2 Regime A2 Transfer",
            "short_title": "All-d Abhyankar & Cartier-Depth-2 Transfer",
            "frontier": "C-Pos",
            "wave": 7,
            "epistemic_badge": "Parametric Lean + Paper",
            "plain_english": "For existential transfer in arbitrary transcendence degree d ≥ 1, Abhyankar valuations (those maximizing rational rank + residue transcendence degree) admit local uniformization by Knaf–Kuhlmann (2005). We prove inside Lean that adjoining algebraic ℓ-th root O_v-witnesses preserves the Abhyankar property as an exact iff, eliminate L_val(t) to pure ring systems, and catch a subtle Cartier-depth-2 Regime A2 family in d = p² ≥ 4 that stays Abhyankar and transfers unconditionally!",
            "math_statement_latex": "\\mathrm{IsAbhyankar}(F(\\bar w)) \\iff \\mathrm{IsAbhyankar}(F);\\qquad \\text{Knaf–Kuhlmann} \\implies \\text{all-}d\\ \\mathcal{L}_{\\mathrm{val}}(t)\\text{-transfer};\\qquad \\text{Cartier-depth-2 Regime A2} \\implies \\text{Abhyankar}.",
            "lean_decls": [
                ("W7Sigma3Abhyankar", "isAbhyankar_adjoin_valWitnesses_iff"),
                ("W7Sigma3Abhyankar", "abhyankar_localUniformization_Lval_transfer"),
                ("W7Sigma3Abhyankar", "cartier_depth2_abhyankar_of_indep_diff"),
                ("W7Sigma3Abhyankar", "coarse_newton_hensel_lift_powerSeries"),
            ],
            "proof_sketch": "Prove Abhyankar's inequality and algebraic invariance of valRatRk; lift O_v-elimination witnesses without leaving the Abhyankar locus; package Knaf–Kuhlmann 2005 in a zero-custom-axiom parametric wrapper; and verify that equal coarse valuations with Q-independent difference valuations maximize rational rank in dimension p².",
            "standalone_why": "Extends positive existential transfer beyond dimension 3 to all Abhyankar valuations in every dimension d ≥ 1 and gives a clean Lean taxonomy of Cartier-depth-2 valuations.",
            "honest_scope": "The Abhyankar invariance, O_v-elimination, Cartier-depth-2 Regime A2, and bivariate w-Newton–Hensel lifting proofs are unconditional in Lean; Knaf–Kuhlmann 2005 local uniformization is passed as an explicit theorem hypothesis.",
        },
        # --- Lens A #29 (A 72) | Lens B #30 (79) | Lens C #32 (74) | Bucket 1 ---
        {
            "scores": {"publishability": 17, "originality": 14, "surprise_sharpness": 14, "unconditionality": 18, "proof_depth": 9},
            "campaign_rank": 30,
            "campaign_score": 79,
            "campaign_rationale": "Warns rigorously that iterated Laurent series K_0((ε)) diverges from Z-group saturated models H* on odd-prime normic conics at Σ_3(1,2), while H* itself still transfers cleanly.",
            "form_rank": 32,
            "form_score": 74,
            "form_rationale": "Explicit Z-group vs. complete-discrete normic-conic separation and tame Σ_3(1,2) Hensel transfer over arbitrary-rank coarse valuations.",
            "vetting_bucket": 1,
            "vetting_note": "100% self-contained valuation & normic-conic contrast theorem; ready to lead directly.",
            "literature_calibration": "",
            "title": "Normic Conic H* vs. K_0((ε)) Divergence & Non-Compact Tame Stratified Σ_3(1,2) Transfer Engine",
            "short_title": "Normic Conic H* vs. K_0((ε)) & Tame Σ_3(1,2)",
            "frontier": "C-Neg",
            "wave": 9,
            "epistemic_badge": "Unconditional Lean",
            "plain_english": "At Σ_3(m = 1, d = 2), algebraic surfaces and conics enter the arena. We uncover a sharp odd-prime normic conic contrast proving that an explicit normic conic disjunction holds in every Z-group saturated model H* yet FAILS in the naive iterated Laurent proxy K₀((ε)) — paired with a reusable 2-variable smooth-curve w-Hensel transfer engine for non-compact tame stratified Σ_3(1,2) formulas.",
            "math_statement_latex": "\\text{Odd } p \\ge 3:\\ \\text{normic conic }\\Sigma_3(1,2)\\text{ disjunction holds in } H^*\\ (\\mathbb{Z}\\text{-group})\\text{ yet FAILS in } K_0((\\varepsilon));\\quad \\text{tame stratified }\\Sigma_3(1,2)\\text{ transfers.}",
            "lean_decls": [
                ("W9DefectCISeparator", "normic_conic_disj_holds_on_zgroup"),
                ("W9DefectCISeparator", "normic_conic_disj_fails_in_iterated_laurent"),
                ("W9DefectCISeparator", "noncompact_tame_stratified_sigma3_d2_transfer"),
                ("W9DefectCISeparator", "as_superelliptic_curve_universal_solvable"),
            ],
            "proof_sketch": "Compare quadratic residue / parity classes in Z-group vs. Z × Z iterated Laurent value groups to split H* from K₀((ε)) on normic conics; lift smooth 2-variable residue fibers via w-Hensel lifting for the non-compact tame stratified Σ_3(1,2) engine.",
            "standalone_why": "Delivers a concrete warning that K₀((ε)) does NOT faithfully model every Σ_3(1,2) sentence of the saturated model H*, while supplying a general 2-variable tame smooth-curve transfer wrapper.",
            "honest_scope": "100% unconditional in Lean (normic conic contrast for odd primes p ≥ 3; tame stratified transfer and superelliptic solvability for all primes p ≥ 2).",
        },
        # --- Lens A #30 (B 71) | Lens B #4 (94) | Lens C #25 (79) | Bucket 3 ---
        {
            "scores": {"publishability": 17, "originality": 10, "surprise_sharpness": 12, "unconditionality": 20, "proof_depth": 12},
            "campaign_rank": 4,
            "campaign_score": 94,
            "campaign_rationale": "Equates L_val(t)-existential closedness of K_0 in H* literally with pure-ring existential closedness in O_{H*,w} and local iterated-Laurent factorization — the master blueprint for Frontier C Pos.",
            "form_rank": 25,
            "form_score": 79,
            "form_rationale": "Clean 3-way equivalence in Lean connecting L_val(t)-existential closedness, pure-ring existential closedness of O_{H*,w}, and local iterated-Laurent factorizability across all primes.",
            "vetting_bucket": 3,
            "vetting_note": "Vet Popescu / Pop largeness equivalence framing with Pop / Kuhlmann / Popescu.",
            "literature_calibration": "Calibrated honestly as a clean structural equivalence bridging Pop largeness and local iterated-Laurent factorization (Originality 10/20 in Lens A, while ranking Camp #4 in Lens B campaign leverage).",
            "title": "Exact 3-Way Popescu Néron-Desingularization & Existential Transfer Equivalence",
            "short_title": "3-Way Popescu Existential Equivalence",
            "frontier": "C-Pos",
            "wave": 9,
            "epistemic_badge": "Unconditional Lean",
            "plain_english": "When does F_p(t)^h (or any char-p valued field K₀) embed existentially into a coarsened saturated model H* in the full valuation language L_val(t)? We prove an exact 3-way equivalence: L_val(t)-existential closedness is literally equivalent to pure-ring existential closedness inside the valuation ring O_{H*,w}, and BOTH are equivalent to local factorization of every finitely generated K₀-subalgebra through iterated Laurent series rings IterLaurent K₀ s.",
            "math_statement_latex": "\\bigl(\\sigma(K_0) \\prec_\\exists^{\\mathcal{L}_{\\mathrm{val}}(t)} H^*\\bigr) \\;\\Longleftrightarrow\\; \\bigl(K_0 \\prec_\\exists^{\\mathcal{L}_{\\mathrm{ring}}} \\mathcal{O}_{H^*,w}\\bigr) \\;\\Longleftrightarrow\\; \\forall A \\le_{\\mathrm{fg}} \\mathcal{O}_{H^*,w},\\ A \\text{ locally factors through } K_0((T_1))\\cdots((T_s)).",
            "lean_decls": [
                ("W9NonBirationalUnwind", "sigma_ec_Lval_iff_ring_ec_iff_local_iterLaurent_factorizable"),
                ("W9NonBirationalUnwind", "nonbirational_cohen_Lval_transfer"),
                ("W9NonBirationalUnwind", "nonbirational_overfield_indSmooth_Lval_transfer"),
            ],
            "proof_sketch": "Combine uniform division-free O_v-definability (eliminating valuation atoms to integral ring equations), Pop largeness of K₀ (specializing IterLaurent K₀ s back to K₀), and the realization of every ring-existential witness in O_{H*,w} as a 0-dimensional specialization when K₀ ≺_∃ O_{H*,w}.",
            "standalone_why": "Provides a clean, exact dictionary between positive-characteristic existential decidability / transfer and Popescu-style local desingularization into iterated Laurent rings, making clear that non-birational smoothing over K₀ is both sufficient and necessary.",
            "honest_scope": "100% unconditional in Lean for all primes p ≥ 2 and all Henselian char-p ground fields K₀ with uniformizer t.",
        },
        # --- Lens A #31 (B 71) | Lens B #5 (93) | Lens C #1 (97) | Bucket 1 ---
        {
            "scores": {"publishability": 17, "originality": 5, "surprise_sharpness": 14, "unconditionality": 20, "proof_depth": 15},
            "campaign_rank": 5,
            "campaign_score": 93,
            "campaign_rationale": "Closes Wave 9's last external ramification assumption on IsProSolvableField inside Lean for H, K₀, and arbitrary-rank H*, directly powering Wave 11 Mini-North-Star 2's full Σ_3(1,1) wild-curve attack.",
            "form_rank": 1,
            "form_score": 97,
            "form_rationale": "Mathlib-grade arbitrary-rank Chevalley extension, pairwise-incomparable weak approximation, Galois invariance, and full Hilbert ramification tower 1 ◁ P ◁ I ◁ G in Lean 4 with zero discreteness, zero rank-1, and zero native_decide.",
            "vetting_bucket": 1,
            "vetting_note": "100% self-contained Chevalley extension, weak approximation, and Hilbert ramification tower P ◁ I ◁ G in Lean 4 with zero discreteness or rank-1 hypotheses; Mathlib-grade formalization ready to lead directly.",
            "literature_calibration": "Classical Hilbert ramification theory for Henselian valued fields with finite residue field — hence Originality is honestly capped at 5/20 in Lens A (Ext #31, Tier B), while its zero-discreteness, arbitrary-rank, zero-native_decide Lean 4 / Mathlib4 engineering weight earns Lens C Form #1 (97/100, Tier S) and Lens B Camp #5 (93/100, Tier S)!",
            "title": "Arbitrary-Rank Henselian Hilbert Ramification Tower & Pro-Solvability in Lean 4 (with Internalized A_5 Galois Transfer)",
            "short_title": "Arbitrary-Rank Henselian Hilbert Ramification Tower in Lean 4",
            "frontier": "C-Neg",
            "wave": 10,
            "epistemic_badge": "Unconditional Lean",
            "plain_english": "Every Henselian valued field of arbitrary value-group rank whose residue field is finite of prime characteristic p (simultaneously F_p(t)^h, F_p((t)), all nonstandard higher-rank H*, and Q_p / Q_p^h) is unconditionally pro-solvable: every finite Galois extension has solvable Galois group. Formalized 100% inside Lean via Chevalley extension, weak approximation on pairwise-incomparable valuation rings, Galois invariance, and the Hilbert ramification tower 1 ◁ P ◁ I ◁ G — yielding direct kernel-verified A_5 3-branch Galois transfer with zero external hypotheses.",
            "math_statement_latex": "\\forall\\text{ Henselian }(F, v_F)\\text{ of arbitrary rank with }|k_F| < \\infty:\\quad \\mathrm{IsProSolvableField}(F)\\;\\land\\; A_5\\text{ 3-branch Galois cover transfers unconditionally.}",
            "lean_decls": [
                ("W10Sigma3CurvesCI", "isProSolvableField_of_henselian_finite_residue"),
                ("W10Sigma3CurvesCI", "hilbert_ramification_tower_of_invariant_valSubring"),
                ("W10Sigma3CurvesCI", "henselian_galois_valSubring_invariant"),
                ("W10Sigma3CurvesCI", "exists_one_sub_mem_maxIdeal_of_pairwise_incomparable"),
                ("W10Sigma3CurvesCI", "A5_henselian_finite_residue_three_branch_disj_transfer"),
                ("W8Sigma3WildDefect", "A5_every_solvable_subgroup_in_three_maximals"),
            ],
            "proof_sketch": "Extend ValRing vF to a valuation subring A of any finite Galois L/F via Chevalley extension; prove G-invariance of A using pairwise-incomparable weak approximation and Hensel's lemma on minpoly F z; construct normal inertia I = ker(Gal(L/F) → Gal(k_L/k_F)) and wild ramification P = {σ | v(σx − x) < v(x)}, proving G/I is solvable (finite residue field), I/P embeds into Hom(Lˣ, k_Lˣ) (abelian), and P is a p-group via Cauchy's theorem; combine with zero-native_decide A_5 maximal-subgroup covering.",
            "standalone_why": "A foundational theorem of valuation and Galois theory formalized in full arbitrary-rank generality inside Mathlib4 (zero discreteness assumptions, zero external ramification hypotheses), closing Wave 9's explicit paper boundary 100% in Lean.",
            "honest_scope": "100% unconditional in Lean for every Henselian valued field of arbitrary value-group rank and finite residue field of characteristic p (equal or mixed characteristic); A_5 transfer holds on every specialization fiber L/F (syntactic translation of a concrete polynomial A_5-family into an L_val(t)-sentence is separate).",
        },
        # --- Lens A #32 (B 71) | Lens B #27 (82) | Lens C #31 (75) | Bucket 2 ---
        {
            "scores": {"publishability": 17, "originality": 14, "surprise_sharpness": 14, "unconditionality": 17, "proof_depth": 9},
            "campaign_rank": 27,
            "campaign_score": 82,
            "campaign_rationale": "Pinpoints acl_{RCrit}(∅) = F_p, the abstract colimit Π_2 escape-set criterion, the exact Σ_2/Π_2 transfer bridge, and imperfection-degree-1 subfield rigidity guiding Wave 11 Mini-North-Star 3.",
            "form_rank": 31,
            "form_score": 75,
            "form_rationale": "Abstract IterColimit Π_2-escape criterion, shift-invariant finset elimination giving acl(∅) = F_p, and field-theoretic imperfection-degree-1 pure-inseparable subfield rigidity.",
            "vetting_bucket": 2,
            "vetting_note": "Vet algebraic-closure contrast and colimit escape-set framing with Jahnke / Kartas / Anscombe.",
            "literature_calibration": "Unifies W9RCritAcidTest §6 with DreamerW9RCritDeep's abstract IterColimit escape-set criterion and imperfection-degree-1 subfield uniqueness theorem (V2 forensic unconditionality = 17/20 due to p = 2 CritStep2Rel sub-component).",
            "title": "Shift-Orbit acl(∅) = F_p Rigidity, Colimit Π_2 Escape-Set Criterion, Σ_2 Bridge, & Imperfection-Degree-1 Subfield Rigidity",
            "short_title": "RCrit acl(∅)=F_p, Escape-Set & Imperf-Deg-1 Rigidity",
            "frontier": "A",
            "wave": 10,
            "epistemic_badge": "Unconditional Lean",
            "plain_english": "Collects four sharp structural rigidity and model-theoretic bridge theorems around RCrit p: (1) every non-scalar in RCrit p has an infinite shift orbit so acl_{RCrit p}(∅) = F_p; (2) for any directed colimit of an injective endomorphism φ, a Π_2 sentence separates the colimit from the base iff there exists an escaping Π_1-definable set (colimit_Pi2_sep_iff_escaping_Pi1); (3) rcritToUltra is Π_1-elementary, transferring all Σ_2 upward and reflecting all Π_2 downward; and (4) in any char-p field of imperfection degree 1 ([L : L^p] = p), every purely inseparable subfield is uniquely a Frobenius power L^{p^n}!",
            "math_statement_latex": "\\operatorname{acl}_{\\mathrm{RCrit}_p}(\\emptyset) = \\mathbb{F}_p;\\quad \\mathrm{Colim}(\\varphi) \\not\\equiv_{\\Pi_2} R \\iff \\exists\\text{ escaping }\\Pi_1\\text{ set};\\quad [L:L^p]=p \\implies \\text{purely insep. subfields} = \\{L^{p^n}\\}.",
            "lean_decls": [
                ("W9RCritAcidTest", "RCrit_no_nonscalar_shift_invariant_finset"),
                ("W9RCritAcidTest", "rcritToUltra_Sigma2_elementary_iff"),
                ("W9RCritAcidTest", "isInv2Elem_critStep_bijection_R1_and_RCrit"),
                ("DreamerW9RCritDeep", "colimit_Pi2_sep_iff_escaping_Pi1"),
                ("DreamerW9RCritDeep", "subfield_eq_frobPow_of_imperf_deg_one"),
                ("DreamerW9RCritDeep", "unique_purelyInsep_subfield_of_imperf_deg_one"),
            ],
            "proof_sketch": "Prove strict minimal-layer growth minLayer(asExtEmbed a) = minLayer(a) + 1 to force infinite shift orbits; analyze φ-antitone Π_1 sets inside abstract IterColimit R C φ; and prove by induction on Frobenius powers that [L : L^p] = p leaves no intermediate purely inseparable subfields between L^{p^{n+1}} and L^{p^n}.",
            "standalone_why": "Provides both a clean field-theoretic uniqueness theorem for imperfection-degree-1 fields and the exact abstract Π_2 separation criterion governing directed-colimit acid tests.",
            "honest_scope": "acl(∅) = F_p, colimit_Pi2_sep_iff_escaping_Pi1, the Σ_2/Π_2 bridge, and imperfection-degree-1 subfield rigidity hold unconditionally for ALL primes p ≥ 2; CritStep2Rel bijection is at p = 2.",
        },
        # --- Lens A #33 (B 69) | Lens B #31 (78) | Lens C #33 (74) | Bucket 3 ---
        {
            "scores": {"publishability": 17, "originality": 8, "surprise_sharpness": 14, "unconditionality": 20, "proof_depth": 10},
            "campaign_rank": 31,
            "campaign_score": 78,
            "campaign_rationale": "Closes differential and Hasse–Schmidt defect-detector tracks by proving first-order Hasse–Schmidt non-vanishing forces defectlessness while vanishing identically on Kuhlmann defect and p^∞-towers.",
            "form_rank": 33,
            "form_score": 74,
            "form_rationale": "Lucas-theorem iterative Hasse–Schmidt derivation algebra ∂^{[p^k]}, p^∞-tower vanishing, and leading-valuation differential defectlessness dichotomy.",
            "vetting_bucket": 3,
            "vetting_note": "Explicitly stripped of heavy Kato rsw_log branding per referee calibration; vet Kuhlmann–Matignon / Rzepka differential-defect terminology with valuation/ramification specialists.",
            "literature_calibration": "Reframed honestly per referee calibration: the formalized condition is 1st-order Hasse–Schmidt differential non-vanishing w(D.d 1 a) = w a (Kuhlmann–Matignon formulation of defectlessness for Artin–Schreier extensions), NOT Kato's full logarithmic refined Swan conductor in Ω^1_{K,log} / Brylinski–Kato filtration; Originality (8/20) and Proof Depth (10/15) calibrated accordingly.",
            "title": "1st-Order Hasse–Schmidt Differential Criterion for Defectless Artin–Schreier Extensions (Kuhlmann–Matignon Formulation) & ∂^{[p^k]} Verdict",
            "short_title": "1st-Order Hasse–Schmidt Defectless Criterion (Kuhlmann–Matignon)",
            "frontier": "C-Neg",
            "wave": 8,
            "epistemic_badge": "Unconditional Lean",
            "plain_english": "Can iterative Hasse–Schmidt derivations or first-order differential non-vanishing detect wild valuation defect? We prove a sharp dichotomy in Lean: whenever the 1st-order Hasse–Schmidt differential of an Artin–Schreier pole preserves its leading valuation (w(D.d 1 a) = w a), the extension is minimal and completely defectless (either ramified e = p or ferocious f = p), whereas every Kuhlmann defect chain lies strictly in the differential-blind kernel — and higher Hasse–Schmidt derivations ∂^{[p^k]} vanish identically on ⋂ R^{p^k} while separating Wave 3's finite-level defect triple.",
            "math_statement_latex": "w(D^{(1)}(a)) = w(a) > 1 \\implies \\text{AS extension defectless } (e=p \\lor f=p\\text{ ferocious});\\quad \\text{Kuhlmann defect} \\implies \\text{differential-blind};\\quad \\partial^{[p^k]}(x^{p^{k+1}}) = 0.",
            "lean_decls": [
                ("W8Sigma3WildDefect", "kato_log_rsw_nonzero_implies_as_minimal_and_defectless_dichotomy"),
                ("W8Sigma3WildDefect", "kato_log_rsw_vanishes_of_as_reducible"),
                ("W8Sigma3WildDefect", "hs_deriv_pow_prime_iff"),
                ("W8Sigma3WildDefect", "hs_deriv_vanishes_on_pInf_tower"),
                ("W8Sigma3WildDefect", "wave3_defect_triple_laurentSeries_separation"),
            ],
            "proof_sketch": "Formalize iterative Hasse–Schmidt derivations via Lucas's theorem to prove ∂^{[p^k]}(x^p) = (∂^{[p^{k-1}]} x)^p and exact vanishing on p^∞-towers; prove that leading-valuation preservation w(D.d 1 a) = w a blocks any Artin–Schreier pole reduction and forces either prime-to-p ramification or an inseparable residue jump (zero defect).",
            "standalone_why": "Provides a clean machine-verified formulation of the Kuhlmann–Matignon differential defectlessness criterion and proves why iterative Hasse–Schmidt derivations cannot directly detect p^∞-tower defect.",
            "honest_scope": "100% unconditional in Lean for all primes p ≥ 2; formalizes the 1st-order Hasse–Schmidt differential criterion w(D.d 1 a) = w a (identifier retains historical name kato_log_rsw_*), also proving via purely_ramified_hs_exponential_blowup that exponential Hasse–Schmidt blowup neither implies nor requires defect.",
        },
        # --- Lens A #34 (B 69) | Lens B #40 (67) | Lens C #38 (69) | Bucket 3 ---
        {
            "scores": {"publishability": 17, "originality": 13, "surprise_sharpness": 13, "unconditionality": 19, "proof_depth": 7},
            "campaign_rank": 40,
            "campaign_score": 67,
            "campaign_rationale": "Computes the exact asymptotic Moore–Gram excess 1/(p(p² − 1)) on Kuhlmann defect while honestly calibrating that E_1 > 0 already occurs on defectless partial sums.",
            "form_rank": 38,
            "form_score": 69,
            "form_rationale": "Compact exact valuation-excess formula for Moore–Gram determinants in Kuhlmann Artin–Schreier defect steps across all primes.",
            "vetting_bucket": 3,
            "vetting_note": "Vet Moore–Gram determinant-method framing with Kuhlmann / Alpöge context.",
            "literature_calibration": "Honestly records via moore_excess_pos_on_defectless_partial_sums that mere positivity E_1 > 0 already arises on defectless DVR partial sums, so only the asymptotic limit rate μ_m → 1/(p(p² − 1)) is characteristic of the defect tower.",
            "title": "Exact All-Prime Closed Form for Derivative-Free Moore–Gram Valuation Excess on Kuhlmann Defect",
            "short_title": "Moore–Gram Valuation Excess Closed Form",
            "frontier": "C-Pos",
            "wave": 8,
            "epistemic_badge": "Unconditional Lean",
            "plain_english": "Inspired by Alpöge's determinant methods and dreamer-bee's experiments, we prove the exact all-prime closed form for the derivative-free Moore–Gram Valuation Excess along Kuhlmann's Artin–Schreier defect tower: E_k = (p^{2k} − 1)/(p^{k+1}(p + 1)) and normalized excess μ_m → 1/(p(p² − 1)) (1/6 at p = 2, 1/24 at p = 3) — paired with an honest sharpness theorem proving E_1 = 1 > 0 already occurs on defectless DVR partial sums.",
            "math_statement_latex": "E_k = \\frac{p^{2k}-1}{p^{k+1}(p+1)},\\qquad \\mu_m = \\frac{(p^m-1)(p^{m-1}-1)}{p^{2m}(p^2-1)} \\longrightarrow \\frac{1}{p(p^2-1)}\\quad (\\forall p \\ge 2).",
            "lean_decls": [
                ("W8PopescuSmoothInd", "kuhlmann_moore_step_excess_closed_form"),
                ("W8PopescuSmoothInd", "kuhlmann_moore_total_excess_and_limit"),
                ("W8PopescuSmoothInd", "moore_excess_pos_on_defectless_partial_sums"),
            ],
            "proof_sketch": "Evaluate exact non-Archimedean valuations of Moore-matrix combinations with strictly decreasing tail valuations, sum the resulting double geometric series in closed form over Q, and exhibit an explicit defectless DVR partial sum with E_1 = 1 > 0.",
            "standalone_why": "Provides an exact, derivative-free characteristic-p quantitative invariant for Artin–Schreier defect approximations together with an immediate calibration showing why asymptotic limit rate (not mere positivity) matters.",
            "honest_scope": "100% unconditional in Lean for all primes p ≥ 2; honestly records that E_1 > 0 does not alone separate defect from defectless partial sums.",
        },
        # --- Lens A #35 (B 69) | Lens B #36 (73) | Lens C #37 (70) | Bucket 2 ---
        {
            "scores": {"publishability": 17, "originality": 13, "surprise_sharpness": 14, "unconditionality": 18, "proof_depth": 7},
            "campaign_rank": 36,
            "campaign_score": 73,
            "campaign_rationale": "Refutes NIP/NTP_2 for R_1 across all primes and eliminates Pheidas-style unit/tail-filter undecidability codings inside R_1 via Nottingham automorphisms.",
            "form_rank": 37,
            "form_score": 70,
            "form_rationale": "Ray-pinned 3-parameter Heisenberg IP/TP_2 witnesses across all primes plus explicit Nottingham automorphism washout of invariant monomials and depth-3 filters.",
            "vetting_bucket": 2,
            "vetting_note": "Vet R_1 IP/TP_2 and Pheidas-filter terminology with Jahnke / Kartas / Anscombe.",
            "literature_calibration": "V2 forensic unconditionality = 18/20 (3-parameter Heisenberg IP/TP_2 and F_1 collapse are all-prime; tail-filter F_2 collapse is at p = 2).",
            "title": "Explicit All-Prime IP & TP_2 in R_1 via 3-Parameter Heisenberg Coupling & Pheidas Unit-Filter Washout",
            "short_title": "R_1 Heisenberg IP, TP_2 & Depth-3 Washout",
            "frontier": "A",
            "wave": 5,
            "epistemic_badge": "Constructive Refutation",
            "plain_english": "Establishes that the truncated perfectoid ring R_1 itself is model-theoretically wild: a 3-parameter Heisenberg Artin–Schreier formula already witnesses BOTH the Independence Property (IP) and TP_2 inside R_1 for every prime p ≥ 2, while Nottingham automorphisms destroy all automorphism-invariant monomials and depth-3 Heisenberg valuation filters wash out completely.",
            "math_statement_latex": "\\forall p \\ge 2:\\ R_1 \\text{ has explicit 3-param Heisenberg }\\mathrm{IP}\\text{ and }\\mathrm{TP}_2;\\quad \\text{no }\\mathrm{Aut}(R_1)\\text{-invariant monomials, depth-3 washout.}",
            "lean_decls": [
                ("HeisenbergPerfectR1", "R1_heisenberg_IP_shattering"),
                ("HeisenbergPerfectR1", "R1_heisenberg_TP2_array"),
                ("R1UnitFilterDepth3", "R1_no_aut_invariant_monomials"),
                ("R1UnitFilterDepth3", "R1_heisenberg_depth_d_val_washout"),
                ("R1UnitFilterDepth3", "R1_pheidas_unit_filter_F1_collapse"),
            ],
            "proof_sketch": "Construct explicit ray-pinned critical elements in R_1 whose Heisenberg commutator recovers arbitrary subset membership (IP) and 2-inconsistent arrays (TP_2); build genuine Nottingham automorphisms nottAut shifting every non-scalar monomial and collapsing Pheidas unit/tail filters.",
            "standalone_why": "Refutes any hope of NIP/NTP_2 classification for R_1 and rules out Pheidas-style unit-filter undecidability attacks inside R_1 across all primes.",
            "honest_scope": "100% unconditional in Lean for all primes p ≥ 2 (tail filter F_2 collapse formalized at p = 2).",
        },
        # --- Lens A #36 (B 68) | Lens B #39 (69) | Lens C #35 (72) | Bucket 1 ---
        {
            "scores": {"publishability": 17, "originality": 12, "surprise_sharpness": 13, "unconditionality": 18, "proof_depth": 8},
            "campaign_rank": 39,
            "campaign_score": 69,
            "campaign_rationale": "Eliminates rank-2 Drinfeld modules as a char-p undecidability escape hatch over F_p((t)) by factoring φ_T = ψ_2 ∘ ψ_1 in K{τ} and reducing identically to 2-step Heisenberg.",
            "form_rank": 35,
            "form_score": 72,
            "form_rationale": "Noncommutative twisted-polynomial Riccati contraction in K{τ} yielding all-prime Ore factorization φ_T = ψ_2 ∘ ψ_1 and exact reduction to 2-step Heisenberg.",
            "vetting_bucket": 1,
            "vetting_note": "100% self-contained Henselian Ore polynomial factorization over char-p Laurent fields; ready to lead directly.",
            "literature_calibration": "",
            "title": "All-Prime Henselian Rank-2 Drinfeld Module Ore Factorization & Reduction to 2-Step Heisenberg",
            "short_title": "Rank-2 Drinfeld Ore Factorization Kill",
            "frontier": "C-Neg",
            "wave": 4,
            "epistemic_badge": "Unconditional Lean",
            "plain_english": "Rank-2 Drinfeld modules were the last pure characteristic-p arithmetic-geometry escape hatch for encoding undecidability into F_p((t)) after Tate curves collapsed. We prove an all-prime Henselian Ore polynomial factorization φ_T = ψ_2 ∘ ψ_1 over K, reducing Drinfeld module image membership EXACTLY to 2-step Heisenberg Artin–Schreier predicates and establishing deep O_K Delta-erasure.",
            "math_statement_latex": "\\phi_T = \\psi_2 \\circ \\psi_1 \\text{ in } K\\{\\tau\\}\\ \\text{(all } p \\ge 2\\text{)} \\implies \\bigl(y \\in \\operatorname{im}(\\phi_T) \\iff \\text{2-step Heisenberg predicate}\\bigr).",
            "lean_decls": [
                ("DrinfeldRankTwo", "drinfeld_ore_factorization"),
                ("DrinfeldRankTwo", "drinfeld_mem_range_iff_heisenberg"),
                ("DrinfeldRankTwo", "drinfeld_OK_carlitz_erasure_charTwo"),
                ("DrinfeldRankTwo", "drinfeld_nonsplit_single_slope_rigidity"),
            ],
            "proof_sketch": "Solve the noncommutative twisted-polynomial Riccati equation via Henselian contraction to extract a unique Ore unit factoring φ_T = ψ_2 ∘ ψ_1, match the resulting 2-step linear-Frobenius tower to a Heisenberg predicate, and show Carlitz/O_K slices erase the discriminant Delta.",
            "standalone_why": "An attractive standalone characteristic-p arithmetic theorem showing rank-2 Drinfeld operators over Henselian Laurent fields factor completely in the Ore ring and yield no new definability beyond Heisenberg.",
            "honest_scope": "100% unconditional in Lean for all primes p ≥ 2 (explicit Carlitz O_K erasure formalized at p = 2).",
        },
        # --- Lens A #37 (B 67) | Lens B #28 (81) | Lens C #36 (71) | Bucket 3 ---
        {
            "scores": {"publishability": 17, "originality": 11, "surprise_sharpness": 13, "unconditionality": 18, "proof_depth": 8},
            "campaign_rank": 28,
            "campaign_score": 81,
            "campaign_rationale": "Supplies the foundational stdCoarsen residue isomorphism k_w ≅ F_p((t)) and Cartier orthogonality library imported across Waves 6–10 while killing naive REL-based AKE reductions.",
            "form_rank": 36,
            "form_score": 71,
            "form_rationale": "Foundational standard-coarsening residue-field isomorphism k_w ≅ F_p((t)), Cartier valuation orthogonality, and explicit REL counterexample.",
            "vetting_bucket": 3,
            "vetting_note": "Vet coarsening & REL (Residue Elimination / Lifting) terminology with Kuhlmann / Jahnke–Simon.",
            "literature_calibration": "",
            "title": "Standard Coarsening Parity (k_w ≅ F_p((t))), Cartier Orthogonality, REL Counterexample, & Hahn Truncation Invariance",
            "short_title": "Ferocious Coarsening & REL Counterexample",
            "frontier": "C-Pos",
            "wave": 3,
            "epistemic_badge": "Unconditional Lean",
            "plain_english": "Formalizes the standard coarsening of saturated models of F_p((t)) (proving residue field k_w ≅ F_p((t)) and Cartier orthogonality), proves derivative non-cancellation for degree-p ferocious polynomials, exhibits an explicit counterexample to naive REL (Residue Elimination / Lifting) via Frobenius-AS pairs, and proves that passing to a Hahn composite valuation leaves the truncation ring invariant.",
            "math_statement_latex": "k_{w_{\\mathrm{std}}} \\cong \\mathbb{F}_p((t));\\qquad \\text{ferocious }\\deg p\\text{ derivative non-cancellation};\\qquad \\text{REL fails on Frobenius-AS pair}.",
            "lean_decls": [
                ("FerociousAKE", "stdCoarsenResFieldEquivLaurentSeries"),
                ("FerociousAKE", "ferocious_poly_deriv_noncancellation"),
                ("FerociousAKE", "rel_obstruction_frob_as_pair"),
                ("FerociousAKE", "hahnExtension_truncation_ring_equiv"),
                ("FerociousAKE", "val_cartier_eq_exists_max"),
            ],
            "proof_sketch": "Construct the exact standard coarsening valuation stdCoarsen and ring isomorphism from its residue field to LaurentSeries F_p, prove non-Archimedean Cartier orthogonality, evaluate formal derivatives of ferocious polynomials mod the coarse maximal ideal, and exhibit the explicit REL obstruction.",
            "standalone_why": "Supplies the foundational Lean library for coarsening and Cartier coordinates in characteristic-p valued fields (imported by Waves 6–10) and kills naive REL-based AKE reductions.",
            "honest_scope": "100% unconditional in Lean for all primes p ≥ 2.",
        },
        # --- Lens A #38 (B 66) | Lens B #7 (92) | Lens C #34 (73) | Bucket 2 ---
        {
            "scores": {"publishability": 16, "originality": 8, "surprise_sharpness": 14, "unconditionality": 16, "proof_depth": 12},
            "campaign_rank": 7,
            "campaign_score": 92,
            "campaign_rationale": "Explained why 20 consecutive invariants collapsed on R_half and pivoted the entire Frontier A tilting program away from APF towers onto non-APF critical towers (RCrit p).",
            "form_rank": 34,
            "form_score": 73,
            "form_rationale": "Abstract APFTowerRing p-adic digit-matching ring isomorphism to R1Quot p paired with exact all-prime Herbrand conductor gap verifications for M_half, M_{AS,all}, and L^{elem-p}.",
            "vetting_bucket": 2,
            "vetting_note": "Vet norm-field APF instantiation & Fontaine–Wintenberger (1979) attribution with Jahnke / Kartas / Anscombe.",
            "literature_calibration": "Explicitly credits Fontaine–Wintenberger (1979) for the norm-field theory of APF extensions (Originality capped at 8/20 and Unconditionality at 16/20 due to paper-bridged APFTowerRing instantiation in Lens A, while preserving Camp #7 in Lens B); our Lean theorem formalizes apfTowerRingEquiv and verifies exact Herbrand conductor gaps for M_half, M_{AS,all}, and L^{elem-p} across all primes.",
            "title": "APF Truncation-Ring Collapse (R_half ≅ R_1 ≅ R(L^{elem-p})) via Fontaine–Wintenberger Norm-Field Uniformizers",
            "short_title": "APF Truncation-Ring Collapse (R_half ≅ R_1)",
            "frontier": "A",
            "wave": 7,
            "epistemic_badge": "Parametric Lean + Paper",
            "plain_english": "Why did twenty consecutive first-order invariants fail to distinguish the truncated perfectoid ring R_1 from the much larger wild Artin–Schreier tower ring R_half? Following Fontaine–Wintenberger's theory of arithmetically profinite (APF) extensions, any APF tower with a positive Herbrand conductor gap collapses via Teichmüller uniformizer limits to a literal ring isomorphism with R_1 — isolating non-APF towers like M_crit as the sole genuine testbed.",
            "math_statement_latex": "\\text{APF gap } (p-1)c_K + p \\ge (1+\\varepsilon)p^K \\implies R_{\\mathrm{tower}} \\xrightarrow{\\;\\sim\\;} R_1\\ \\text{as rings};\\quad \\text{in particular } R_{\\mathrm{half}} \\cong R_1 \\cong R(L^{\\mathrm{elem}\\text{-}p}).",
            "lean_decls": [
                ("W7R1Completeness", "apfTowerRingEquiv"),
                ("W7R1Completeness", "herbrand_Mhalf_apf_gap"),
                ("W7R1Completeness", "herbrand_MASall_apf_gap"),
                ("W7R1Completeness", "herbrand_all_prime_elem_p_gap"),
            ],
            "proof_sketch": "Formalize the abstract APFTowerRing axioms encoding Fontaine–Wintenberger norm-field uniformizer compatibility, construct the explicit bijection to R1Quot p via p-adic digit matching on truncated layers, and verify the exact Herbrand conductor formulas showing M_half and M_{AS,all} satisfy the APF gap for all primes p ≥ 2.",
            "standalone_why": "Crystallizes an equal-characteristic Fontaine–Wintenberger rigidity phenomenon for truncated perfectoid rings: adjoining infinitely many wild extensions with growing Herbrand breaks changes neither the completed perfectoid field's isometry class nor its t-truncation ring.",
            "honest_scope": "The abstract isomorphism apfTowerRingEquiv and all Herbrand conductor bounds are unconditionally Lean-verified for all primes p ≥ 2; the Kähler-different verification that M_half / L^{elem-p} instantiate APFTowerRing is a paper proof in Wave 7 REPORT.md §1.3.",
        },
        # --- Lens A #39 (B 66) | Lens B #38 (70) | Lens C #39 (68) | Bucket 1 ---
        {
            "scores": {"publishability": 16, "originality": 11, "surprise_sharpness": 12, "unconditionality": 19, "proof_depth": 8},
            "campaign_rank": 38,
            "campaign_score": 70,
            "campaign_rationale": "Closes Tate-curve p^k-descent, W_1/W_2/Heisenberg two-scale decoupling codings, and contributes a 1-line all-prime existential definition of O_K.",
            "form_rank": 39,
            "form_score": 68,
            "form_rationale": "All-prime formal-group Verschiebung surjectivity (including chars 2 & 3), W_1/W_2/Heisenberg two-scale decoupling bundle, and 1-line division-free ∃-valuation definition.",
            "vetting_bucket": 1,
            "vetting_note": "100% self-contained Henselian formal-group, decoupling, and valuation-definability theorems; ready to lead directly.",
            "literature_calibration": "Unifies Waves 1–4's Tate-curve p^k-descent kill, Two-Scale Reciprocal-Linear Decoupling hierarchy (W_1/W_2/Heis), and DreamerW7's 1-line all-prime ∃-valuation definition.",
            "title": "Split-Multiplicative Tate p^k-Descent Kill, Two-Scale Decoupling Hierarchy, & 1-Line All-Prime ∃-Valuation Definition",
            "short_title": "Tate Descent Kill, Two-Scale Decoupling & 1-Line ∃-Val",
            "frontier": "C-Neg",
            "wave": 4,
            "epistemic_badge": "Unconditional Lean",
            "plain_english": "Closes both classical early undecidability tracks over F_p((t)) across all primes p ≥ 2: (1) proves Henselian Verschiebung surjectivity (including char 2 and 3), Q_p characteristic-independence litmus walls, and all-N Kummer spoofs sealing Tate-curve p^k-descent; (2) proves uniform Two-Scale Reciprocal-Linear Decoupling collapsing Pheidas/Videla moving-multiplier W_1 (on K^{p^6}), 4-equation Heisenberg (on K^{p^{10}}), and W_2 (on K^{p^{12}}) codings; and (3) pairs them with dreamer-bee's 1-line division-free all-prime existential valuation definition v(x) ≤ 1 ↔ ∃z, z^p − z = t·x^p.",
            "math_statement_latex": "\\text{Tate }p^k\\text{-descent \\& } W_1/W_2/\\mathrm{Heis}_3\\text{ two-scale decouple }(\\forall p \\ge 2);\\qquad v(x) \\le 1 \\iff \\exists z,\\; z^p - z = t x^p.",
            "lean_decls": [
                ("TateDescentN2", "verschiebungCharTwo_surjective"),
                ("TateDescentN2", "divisible_vs_nondivisible_pk_descent_indistinguishable"),
                ("WittLengthTwoAS", "w2_twoscale_bundle_Kp12"),
                ("MovingMultiplierAS", "twoscale_reciprocal_linear_decoupling"),
                ("DreamerW7Theorems", "mem_valRing_iff_exists_wp_t_frob"),
            ],
            "proof_sketch": "Lift formal-group Verschiebung by Henselian iteration in chars 2 and 3; split valuation scales via auxiliary two-scale parameters to absorb cross-couplings by Henselian m-root extraction; and note v(t x^p) = 1 + p v(x) > 0 iff v(x) ≥ 0 for the 1-line existential valuation definition.",
            "standalone_why": "Definitively closes the classical elliptic-curve descent and Pheidas/Videla moving-multiplier undecidability routes over F_p((t)) while supplying an ultra-clean 1-line uniform valuation definition.",
            "honest_scope": "100% unconditional in Lean across all primes p ≥ 2.",
        },
        # --- Lens A #40 (B 65) | Lens B #37 (72) | Lens C #40 (67) | Bucket 2 ---
        {
            "scores": {"publishability": 16, "originality": 11, "surprise_sharpness": 13, "unconditionality": 17, "proof_depth": 8},
            "campaign_rank": 37,
            "campaign_score": 72,
            "campaign_rationale": "Establishes the Hasse–Arf different floor, 6-regime R_1 vs. R_Hahn map, degree-4 Moore F_4-ray wall, and complete (2^n − 1) ∤ m classification of generalized E_{n,m} (including the E_{3,5} T-flip paradox).",
            "form_rank": 40,
            "form_score": 67,
            "form_rationale": "Early all-prime Artin–Schreier different floor, F_4-valued telescoping ray functional for Moore-4, and explicit (2^n − 1) ∤ m / E_{3,5} T-flip classification.",
            "vetting_bucket": 2,
            "vetting_note": "Vet Hasse–Arf different floor and generalized E_{n,m} / Moore-4 framing with Jahnke / Kartas / Anscombe.",
            "literature_calibration": "Combines Wave 1–3's Hasse–Arf floor & Moore-4 F_4-ray wall with DreamerW10EFDeep's (2^n − 1) ∤ m classification of generalized E_{n,m}(a) := ∃ U, U^{2^n} = a(1 + U^m) (V2 forensic unconditionality = 17/20 since Moore-4 and E_{n,m} are at p = 2 while Hasse–Arf is all-prime).",
            "title": "Hasse–Arf Different Floor, Degree-4 Moore F_4-Ray Wall, & Complete (2^n − 1) ∤ m Classification of Generalized E_{n,m}",
            "short_title": "Hasse–Arf Floor, Moore-4 Wall & E_{n,m} Classification",
            "frontier": "A",
            "wave": 10,
            "epistemic_badge": "Unconditional Lean",
            "plain_english": "Pairs Frontier A's foundational ramification floor with Wave 10's sharp classification of generalized tame-wild equations: proves the exact Hasse–Arf different floor refuting naive Wild_1 bounds, discovers the degree-4 Moore polynomial F_4-ray obstruction separating R_1 from binary-AS-closed rings, AND classifies the generalized family E_{n,m}(a) := ∃ U, U^{2^n} = a(1 + U^m) — proving E_{2,3} equals the pure-ring square of CritStep2Rel while E_{3,5} has an explicit witness in R1Quot 2 that FLIPS under T with period 2 yet STILL reflects under asExtEmbed 2!",
            "math_statement_latex": "v(\\mathcal{D}_{\\mathrm{AS}}) \\ge \\text{Hasse–Arf floor};\\quad \\text{Moore-4 }\\mathbb{F}_4\\text{-ray wall};\\quad E_{n,m}(a)\\text{ top-degenerate iff }(2^n - 1) \\mid m\\ \\text{vs. } E_{3,5}\\text{ }T\\text{-flip.}",
            "lean_decls": [
                ("PerfectoidCoarsening", "artin_schreier_different_floor"),
                ("BoundedASOverR1", "moore4_double_critical_separation"),
                ("DreamerW10EFDeep", "critStep2_sq_E23_pureRing"),
                ("DreamerW10EFDeep", "two_pow_sub_one_dvd_iff_top"),
                ("DreamerW10EFDeep", "E35_explicit_witness_R1Quot"),
            ],
            "proof_sketch": "Compute exact different valuations from Artin–Schreier root separations; build an F_4-valued telescoping ray functional obstructing degree-4 Moore splitting; prove the top-degeneracy threshold (2^n − 1) | m for U^{2^n} = a(1 + U^m) and construct the explicit R1Quot 2 witness showing E_{3,5} flips under CritStep2Rel.",
            "standalone_why": "Connects the earliest Frontier A ramification wall directly to the newest Wave 10 generalized E_{n,m} landscape, showing exactly where tau2-descent stops working (since E_{3,5} solutions are unique only mod t^{1/4}).",
            "honest_scope": "Hasse–Arf different floor holds for all primes p ≥ 2; Moore-4 F_4-ray wall and E_{n,m} classification are Lean-verified at p = 2.",
        },
    ]


# ---------------------------------------------------------------------------
# 4. Problem State, 3 North Stars, 4 Frontiers, Timeline & Retired Graveyard
# ---------------------------------------------------------------------------

def build_problem_state(
    modules: list[dict[str, Any]],
    decl_index: dict[tuple[str, str], dict[str, Any]],
) -> dict[str, Any]:
    north_stars = [
        {
            "id": "th-fp-laurent",
            "title": "Decidability of Th(F_p((t)))",
            "latex": r"\mathrm{Th}\bigl(\mathbb{F}_p((t))\bigr)\ \stackrel{?}{\text{decidable}}",
            "status_label": "OPEN — Hilbert Tower Internalized; Narrowed to d ≥ 4 Rank-1 Defect vs. Wild 1D Curves",
            "status_summary": "Waves 1–10 sealed every classical undecidability track (Tate curves, Drinfeld modules, W_1/W_2/UT_{D+1} Heisenberg, 1st-order Hasse–Schmidt differentials, unbounded multi-layer defect CIs S1–S3, polynomial Katz–Gabber / W_2 / Kummer curves, 2-var moving-pole M_{0,4} (W-Disj)) AND 100% internalized Hilbert's ramification tower (isProSolvableField_of_henselian_finite_residue), while pushing positive transfer to d ≤ 3, all composite-rank 4-folds, all-d Abhyankar valuations, purely transcendental/defectless 4-folds, multi-step Kuhlmann/ferocious/Cartier–Weil unwinding, and rat.rk = 2 4-folds.",
            "proved_pillars": [
                "100% Lean-internalized Hilbert ramification tower & unconditional pro-solvability of every arbitrary-rank Henselian valued field with finite residue field + A_5 3-branch Galois transfer (W10Sigma3CurvesCI).",
                "Unconditional d = 1 LU in Lean (d ≤ 3 via Abhyankar/Lipman + Cossart–Piltant), ALL composite-rank 4-folds, all-d Abhyankar transfer, and Popescu ind-smooth transfer carving out purely transcendental & defectless 4-folds (PosLUBarrier, W7Sigma3Abhyankar, W8Dim4WallReduction, W8PopescuSmoothInd).",
                "Exact 3-way Popescu equivalence + explicit Hahn-series obstruction to relative ind-smoothness over defect bases + absolute K_0-unwinding of multi-step coupled Kuhlmann, unified Bézout ferocious, multi-equation Cartier–Weil, and cross-coupled rat.rk = 2 (d ≥ 4) towers (W9NonBirationalUnwind, W10HStarAbsUnwind).",
                "Complete kill of classical undecidability tracks (Tate, Drinfeld, W_1/W_2/Heis/UT_{D+1}, Compactness–Krasner Σ_3) plus Wave 10 closure of general Katz–Gabber / W_2 / Kummer curves, arbitrary-rank 2-var M_{0,4} moving-pole (W-Disj), and unbounded multi-layer defect CIs S1–S3 (Waves 1–10).",
            ],
            "exact_remaining_wall": "Positive side: bridging formal MvPowerSeries / rat.rk = 2 absolute K_0-unwinding to end-to-end L_val(t)-transfer and resolving the infinite S1 collision-ray ladder & p | m critical ferocious wall. Negative / Σ_3 side: arbitrary wild 1D algebraic curve disjunctions over H* (Mini-North-Star 2) or non-Krasner-open higher-degree polar curves.",
            "next_levers": [
                "Wave 11 Mini-North-Star 2 (w11-sigma3-11-curves → W11Sigma3DimOneCurves): full unconditional F_p(t)^h ≡_{∃∀_1∃_1} F_p((t)) via Γ_w-divisibility + internalized pro-solvable Galois theory over arbitrary 1D curve fibers.",
                "Wave 11 Pod 4 (w11-defect-s1s3-unwind → W11DefectS1S3Unwind): end-to-end L_val(t)-transfer for perturbed multi-step Kuhlmann & rat.rk = 2 4-folds + infinite S1 collision-ray ladder (k ≥ 1) & p | m critical ferocious equations.",
            ],
        },
        {
            "id": "henselization-equiv",
            "title": "Elementary Equivalence F_p(t)^h ≡? F_p((t))",
            "latex": r"\mathbb{F}_p(t)^h \;\stackrel{?}{\equiv}\; \mathbb{F}_p((t))",
            "status_label": "OPEN — Mini-North-Star 2 Active: Targeting Full Unconditional Σ_3(1,1) Over All 1D Curves",
            "status_summary": "Equivalent to existential closedness at Σ_2 and to σ(K_0) ≺_{∀_1∃_1} H* at Σ_3(1,1) via Disjoint-Ball Quantifier Compression. With Wave 10's 100% Lean-internalized pro-solvability of arbitrary-rank Henselian fields, universal Katz–Gabber / W_2 / Kummer curve solvability, arbitrary-rank M_{0,4} moving-pole transfer, and absolute K_0-unwinding of multi-step defect, the campaign is directly attacking full unconditional Σ_3(1,1) in Wave 11.",
            "proved_pillars": [
                "Two-sided fixed-(1,1) Σ_3 saturation equivalence via Valued-Field Disjoint-Ball Quantifier Compression across all characteristics including p = 2 (W7Sigma3Abhyankar).",
                "Unconditional pro-solvability of arbitrary-rank Henselian valued fields with finite residue field (H, K_0, H*) closing Wave 9's paper boundary 100% in Lean (W10Sigma3CurvesCI).",
                "Universal solvability of general polynomial-RHS Katz–Gabber, length-2 W_2 superelliptic, and Kummer/hyperelliptic curves + arbitrary-rank 2-var Laurent / moving-pole / M_{0,4} transfer (W10Sigma3CurvesCI).",
                "Absolute K_0-unwinding of infinite-depth pure & arbitrary-depth perturbed Kuhlmann towers, Bézout ferocious defect, and multi-equation Cartier–Weil systems (W10HStarAbsUnwind).",
            ],
            "exact_remaining_wall": "At Σ_3(1,1): general wild multi-branch 1D algebraic curve disjunctions F_1(y, x) = 0 ∨ … ∨ F_k(y, x) = 0 with valuation bounds over H* (Mini-North-Star 2). At Σ_2 (d ≥ 4): general rank-1 char-p algebraic defect unwinding over regular K_0.",
            "next_levers": [
                "Wave 11 Mini-North-Star 2 (W11Sigma3DimOneCurves): formalize Z-group divisibility of Γ_w (`stdCoarsen`) + close pure valuation inequalities, all tame/Kummer/solvable 1D curve disjunctions, and attack general wild 1D curve fibers.",
                "Wave 11 Pod 4 (W11DefectS1S3Unwind): unwind stubborn multi-layer defect walls & wild 1D curve covers in tandem with Pod 2.",
            ],
        },
        {
            "id": "perfectoid-tilt-r1",
            "title": "Decidability of Th(F_p((t))^{perf,^}) ≡_T Th(R_1)",
            "latex": r"\mathrm{Th}\!\bigl(\widehat{\mathbb{F}_p((t))^{\mathrm{perf}}}\bigr) \equiv_T \mathrm{Th}(R_1)\ \stackrel{?}{\text{decidable}}",
            "status_label": "OPEN — Mini-North-Stars 1 & 3 Active: General 2D Curve W_n & Settling RCrit p ≡? R1Quot p",
            "status_summary": "Wave 10 eliminated EVERY proposed linear multi-operator, E_n (n ≥ 2), W_2-carry, I_∞ 2-tuple, (T-depth = ∞, E_2), and infinite vertical 2^N-root tower separator between RCrit and R_1 — tilting empirical evidence strongly toward RCrit p ≡ R1Quot p — while closing ALL char-p ≥ 5 Weierstrass cubics, ALL finite affine planar line arrangements, arbitrary binomial curves, infinite-residue 2-var Laurent × split-polynomial engines, and the exact all-length W_n NIP/IP dichotomy over perfect L.",
            "proved_pillars": [
                "APF Collapse R_half ≅ R_1 (W7), FO separation of RCritUnperf p vs. RCrit p ⪯_∃ R1Ultra p (W8), and total collapse of Φ_N, Θ_AS, all-deg Θ_Frob, saturated-spine, same-var 2-op, and arbitrary-k multi-op CRT & linear L_wild QE across all primes (W9RCritAcidTest, W10R1MultiOpCRT).",
                "Galois involution tau2 & all-n ≥ 2 EnRel orthogonality, unconditional zero W_2 carry at t^{1/4}, exact 0 vs. ∞ disjoint Z-chain dichotomy, odd-p 2/p-ball asymmetry, power-of-p ultrapower u_0 law, and infinite vertical 2^N-root tower + (T-depth = ∞, E_2) EF matching (W10RCritEFGame, DreamerW10EFDeep).",
                "Complete 1-var general rational W_n (W9), ALL char-p ≥ 5 5-coeff Weierstrass cubics, ALL finite affine planar line arrangements (zero IsHenselianVal), arbitrary binomial & A_{2k-1} tacnode curves, and infinite-residue (hFinRes-only) 2-var master engine + 4 global corollaries (W10PerfectBivarGeneral).",
                "Exact all-length W_n NIP/IP dichotomy: pure combinatorial VC-bound proving NIP for all fixed-denominator curve families vs. strict top-layer & zero-equality W_n shattering for moving poles (W10PerfectBivarGeneral).",
            ],
            "exact_remaining_wall": "Frontier A: settling RCrit p ≡? R1Quot p (arbitrary-tuple EF isomorphism RCritUltra ≅ R1Ultra vs. a nonlinear multi-variable Σ_2/Π_2 or odd-p separator). Frontier B: arbitrary 2-variable polynomial denominators G(X, Y) ∈ L[X, Y] via embedded 2D plane-curve resolution + wild additive char-2/3 Weierstrass defect balls.",
            "next_levers": [
                "Wave 11 Mini-North-Star 1 (w11-bivar-curve-res → W11BivarCurveResolution): general embedded 2D plane-curve resolution to normal crossings + fiberwise-in-Y zero-Galois Witt descent attack on char-2/3 wild additive Weierstrass defect balls + broader hFinRes coverage.",
                "Wave 11 Mini-North-Star 3 (w11-rcrit-equiv-attack → W11RCritEquivAttack) + dreamer-bee-w9: direct attack on settling RCrit p ≡? R1Quot p via k-tuple EF back-and-forth or nonlinear coupled wild-inertia / odd-p separator.",
            ],
        },
    ]

    frontiers = [
        {
            "id": "A",
            "code": "Frontier A",
            "name": "Truncated Perfectoid Ring R_1 & Non-APF Towers",
            "tagline": "Recursive axiomatization of Th(R_1) ≡_T Th(L̂) via the acid test RCrit p ≡? R1Quot p",
            "north_star_id": "perfectoid-tilt-r1",
            "status_label": "All Tested Linear, E_n, W_2 & Vertical-Tower Separators Eliminated — Mini-North-Star 3 Active",
            "summary": "Tracks the first-order theory of R_1 = O_{L̂}/(t). After Waves 7–9 collapsed all APF towers and single-operator linear/Frobenius-Moore/spine invariants, Wave 10 eliminated arbitrary-k multi-operator CRT & linear QE (all primes), all-n ≥ 2 E_n (via Galois involution tau2), ring-level W_2 carry at t^{1/4}, (T-depth = ∞, E_2) mixed types, and matched the entire infinite vertical 2^N-root tower between RCritUltra 2 and R1Ultra 2.",
            "key_modules": [
                "PerfectoidCoarsening",
                "BoundedASOverR1",
                "HeisenbergPerfectR1",
                "R1UnitFilterDepth3",
                "R1AntiHahn",
                "W7R1Completeness",
                "W8R1NonAPF",
                "W9RCritAcidTest",
                "W10R1MultiOpCRT",
                "W10RCritEFGame",
                "DreamerW9RCritDeep",
                "DreamerW10EFDeep",
            ],
            "key_breakthroughs": [
                "Fontaine–Wintenberger APF collapse R_half ≅ R_1 ≅ R(L^{elem-p}) literally as rings (W7).",
                "All-prime FO separation of RCritUnperf p vs. non-isomorphic yet existentially closed RCrit p ⪯_∃ R1Ultra p (W8).",
                "All-prime 1-dim AS kernel, all-N Φ_N, all-deg Θ_Frob, saturated spine + Z-chains, same-var 2-op collapse, and arbitrary-k multi-op CRT & full linear L_wild QE (W9–W10).",
                "Order-2 Galois involution tau2 & all-n ≥ 2 EnRel orthogonality, unconditional zero W_2 carry at t^{1/4}, and 0 vs. ∞ disjoint CritStep2Rel Z-chains (W10).",
                "Power-of-p Pascal collapse, denominator-free u_0 = t/(1 + t/δ) law, explicit 2-tuple & infinite vertical 2^N-root tower EF match, (T-depth = ∞, E_2) closure, and odd-p 2/p-ball asymmetry (W10).",
            ],
            "open_walls": [
                "Settling RCrit p ≡? R1Quot p: full k-tuple EF back-and-forth isomorphism RCritUltra ≅ R1Ultra vs. a genuinely nonlinear multi-variable Σ_2/Π_2 separator (e.g., E_{3,5} + T + I_∞ or odd-p a ∉ I_∞, a² ∈ I_∞).",
                "Extending tau2 / all-n EnRel reflection and vertical-tower EF matching from p = 2 to odd primes p ≥ 3.",
                "Identifying the exact nonlinear wild-coupled axioms completing T_{R_1}^{cand}.",
            ],
            "wave10_active": "Wave 11 Mini-North-Star 3: w11-rcrit-equiv-attack → W11RCritEquivAttack.lean + dreamer-bee-w9",
        },
        {
            "id": "B",
            "code": "Frontier B",
            "name": "Perfect Valued Fields & Artin–Schreier–Witt W_n Classification",
            "tagline": "Exact affine-coset & finite-union tameness vs. all-length W_n NIP/IP dichotomy over perfect L",
            "north_star_id": "perfectoid-tilt-r1",
            "status_label": "All p ≥ 5 Weierstrass, All Line Arrangements, Infinite-Res Engine & W_n NIP/IP Closed — Mini-North-Star 1 Active",
            "summary": "Maps the exact algebraic and model-theoretic geometry of polynomial, Laurent, and rational Artin–Schreier–Witt equations of arbitrary length n ≥ 1 over perfect rank-1 valued fields (L, v). Wave 10 closed EVERY 5-coefficient Weierstrass cubic in char p ≥ 5, EVERY finite affine planar line arrangement (zero IsHenselianVal), arbitrary binomial & tacnode curves, infinite-residue (hFinRes-only) 2-var Laurent × split-polynomial curves, and the exact all-length W_n NIP/IP dichotomy.",
            "key_modules": [
                "CoupledArtinSchreier",
                "PerfectWittLengthTwo",
                "NonlinearHeisenbergL",
                "PerfectWittAllLength",
                "PosHeisLII",
                "W7PerfectGlobal",
                "W8PerfectRationalWn",
                "W9PerfectWnGlobalBivar",
                "W10PerfectBivarGeneral",
            ],
            "key_breakthroughs": [
                "Carry-free all-length coupled W_n exact affine coset theorem on polydisks, global L^k, and multivariable Laurent tori (W5–W8).",
                "Complete global 1-variable general rational all-length W_n across all p ≥ 2, n ≥ 1, split & non-split denominators (W9).",
                "UNCONDITIONAL global W_n for ALL char-p ≥ 5 5-coeff Weierstrass cubics (all Kodaira types), ALL p ≥ 2 good/multiplicative/cuspidal/tacnode/binomial curves, and ALL finite affine planar line arrangements (zero IsHenselianVal) (W10).",
                "Infinite-residue breakthrough (hFinRes ONLY, zero hFinResidue, zero IsHenselianVal): master 2-var Laurent × split-polynomial engine + 4 global curve corollaries (W10).",
                "Exact all-length W_n NIP/IP dichotomy: combinatorial VC-bound (K+1)^N < 2^K proving NIP for fixed-denominator curves vs. strict top-layer & zero-equality W_n shattering for moving poles (W10).",
            ],
            "open_walls": [
                "Complete unconditional 2-variable arbitrary fixed-denominator polynomial G(X, Y) ∈ L[X, Y] via 2D embedded resolution to normal crossings (Wave 11 Mini-North-Star 1).",
                "Wild additive bad-reduction Weierstrass cubics in char 2 and char 3 hitting immediate Artin–Schreier defect extensions (test fiberwise-in-Y zero-Galois Witt descent vs. genuine defect obstruction).",
                "Extending hFinRes-only infinite-residue coverage to non-central affine arrangements and non-split binomial / general curves.",
            ],
            "wave10_active": "Wave 11 Mini-North-Star 1: w11-bivar-curve-res → W11BivarCurveResolution.lean + dreamer-bee-w9",
        },
        {
            "id": "C-Pos",
            "code": "Frontier C (Pos)",
            "name": "Local Uniformization, Popescu Desingularization, & Absolute K_0-Unwinding",
            "tagline": "Overcoming the 60-year d ≥ 4 char-p Local Uniformization wall via absolute K_0-unwinding inside (H*, w)",
            "north_star_id": "henselization-equiv",
            "status_label": "Multi-Step Kuhlmann, Ferocious, Cartier–Weil & rat.rk = 2 Unwound Over K_0 — Bridging to L_val Transfer",
            "summary": "Attacks existential and Σ_3 transfer from F_p((t)) to F_p(t)^h via valuation theory, Local Uniformization, and absolute K_0-unwinding. Following Wave 9's explicit Hahn-series obstruction to relative ind-smoothness over non-defectless V_K, Wave 10 unwound arbitrary-depth pure & perturbed Kuhlmann towers, higher-order Bézout ferocious equations, multi-equation Cartier–Weil selective p-basis systems, and cross-coupled rat.rk = 2 (d ≥ 4) towers directly over regular K_0.",
            "key_modules": [
                "FerociousAKE",
                "PosLUBarrier",
                "W7Sigma3Abhyankar",
                "W8Dim4WallReduction",
                "W8PopescuSmoothInd",
                "W9NonBirationalUnwind",
                "W10HStarAbsUnwind",
            ],
            "key_breakthroughs": [
                "Uniform all-prime division-free O_v-definability, d = 1 LU in Lean, Compactness–Krasner Σ_3 Barrier, and two-sided Disjoint-Ball Σ_3(1,1) equivalence (W6–W7).",
                "E_0/K_1 inseparability trap + diamond-free K_0-algebra Cohen engine closing composite-rank d = 4 + Temkin p-alteration pushforward + Popescu ind-smooth vs. singular CI no-go (W8).",
                "Explicit Hahn-series obstruction to relative ind-smoothness over defect bases V_K + exact 3-way Popescu Néron-Desingularization equivalence (W9).",
                "Infinite-depth pure Kuhlmann L_val(t)-transfer, arbitrary-depth perturbed unit-Jacobian & constructive MvPowerSeries lifts, unified Bézout ferocious master & trichotomy, multi-equation Cartier–Weil Jacobian laws, and cross-coupled rat.rk = 2 (d ≥ 4) unwinding (W10).",
            ],
            "open_walls": [
                "Bridging constructive MvPowerSeries / standard-étale charts for perturbed multi-step Kuhlmann & rat.rk = 2 (d ≥ 4) towers to end-to-end L_val(t)-existential transfer.",
                "Unwinding the infinite discrete collision-ray ladder w(V) = w(U)^{2 - 1/p^k} (k ≥ 1) on S1 and resolving p | m critical ferocious equations.",
                "General rank-1 char-p algebraic defect unwinding over regular K_0 inside (H*, w).",
            ],
            "wave10_active": "Wave 11 Pod 4: w11-defect-s1s3-unwind → W11DefectS1S3Unwind.lean",
        },
        {
            "id": "C-Neg",
            "code": "Frontier C (Neg / Σ_3)",
            "name": "Wild Ramification Obstructions, Curves, Moving Poles, & Hilbert Ramification",
            "tagline": "Internalized pro-solvable Galois theory & pushing the Σ_3(1,1) / Σ_3(1,2) / Σ_3(2,1) dual frontier",
            "north_star_id": "th-fp-laurent",
            "status_label": "Hilbert Tower 100% Internalized; M_{0,4} / W_2 Curves / Unbounded CIs Sealed — Mini-North-Star 2 Active",
            "summary": "Systematically tests every plausible undecidability or elementary-inequivalence mechanism over imperfect F_p((t)). Wave 10 completely internalized Hilbert's ramification tower (proving arbitrary-rank Henselian finite-residue fields are unconditionally pro-solvable inside Lean), closed general Katz–Gabber / W_2 superelliptic / Kummer curves, proved arbitrary-rank 2-var moving-pole & M_{0,4} crossing (W-Disj) transfer, and sealed unbounded multi-layer defect CIs S1–S3.",
            "key_modules": [
                "MovingMultiplierAS",
                "TateCurveDivisibility",
                "TateDescentN2",
                "LockedScaleAS",
                "WittLengthTwoAS",
                "DrinfeldRankTwo",
                "HeisenbergImperfectAS",
                "KillHeisCollision",
                "W7ImperfectBilinear",
                "W8Sigma3WildDefect",
                "W9DefectCISeparator",
                "W10Sigma3CurvesCI",
            ],
            "key_breakthroughs": [
                "Complete closure of Tate curve descent, rank-2 Drinfeld modules, W_1/W_2/Heisenberg two-scale decoupling, and arbitrary depth-D UT_{D+1} towers (W1–W6).",
                "Global odd-p vs. char-2 bilinear hyperquadric dichotomy & 1st-order Hasse–Schmidt differential defectlessness criterion (W7–W8).",
                "100% Lean-internalized Hilbert ramification tower & unconditional pro-solvability of arbitrary-rank Henselian valued fields with finite residue field + A_5 transfer (W10).",
                "Universal solvability of general Katz–Gabber, length-2 W_2 superelliptic, and Kummer/hyperelliptic curves + arbitrary-rank 2-var Laurent / moving-pole / M_{0,4} crossing (W-Disj) transfer (W10).",
                "Unbounded multi-layer defect CIs (S1–S3), k = 1 collision-ray odd-p vs. char-2 dichotomy, and rigid 2-layer fixed-a_1 ferocious tower collapse (W10).",
            ],
            "open_walls": [
                "Full unconditional F_p(t)^h ≡_{∃∀_1∃_1} F_p((t)) (Σ_3(1,1)) for arbitrary wild 1D algebraic curve disjunctions with valuation constraints (Wave 11 Mini-North-Star 2).",
                "General independent two-polynomial W_2 curves (deg P_1 ≥ p deg P_0) and higher-degree singular polar curves Q(y_1, y_2) = 0 in Σ_3(2,1).",
            ],
            "wave10_active": "Wave 11 Mini-North-Star 2: w11-sigma3-11-curves → W11Sigma3DimOneCurves.lean + dreamer-bee-w9",
        },
    ]

    for f in frontiers:
        fid = f["id"]
        f_mods = [m for m in modules if m["frontier"] == fid]
        f["module_count"] = len(f_mods)
        f["lines"] = sum(m["lines"] for m in f_mods)
        f["decl_count"] = sum(m["decl_count"] for m in f_mods)
        f["theorem_count"] = sum(m["theorem_count"] for m in f_mods)
        f["breakthrough_count"] = len(f["key_breakthroughs"])

    wave_meta = {
        1: (
            "Foundations & First Kills",
            [
                "Six-way tilting collapse to R_1 & Hasse–Arf floor (PerfectoidCoarsening)",
                "Exact coupled W_1 affine image over perfect L vs. imperfect F_3((t)) quadratic hypersurface (CoupledArtinSchreier)",
                "W_1 two-scale decoupling on K^{p^6} & Q_p Tate litmus wall (MovingMultiplierAS, TateCurveDivisibility)",
            ],
        ),
        2: (
            "Sealing N1 & N2",
            [
                "Complete closure of Tate curve p^k-descent & char-2 node law (TateDescentN2)",
                "Scale-locked stratified-cone kill verdict (LockedScaleAS)",
                "Exact W_2(K)/℘_2 carry analysis & decoupling on K^{p^{12}} (WittLengthTwoAS)",
            ],
        ),
        3: (
            "Length-2 Witt, R_1 Regimes & Coarsening",
            [
                "Exact coupled W_2 Z/p²Z-coset image & B. H. Neumann coset lemma (PerfectWittLengthTwo)",
                "6-regime R_1 vs. R_Hahn map & degree-4 Moore F_4-ray wall (BoundedASOverR1)",
                "Standard coarsening parity k_w ≅ F_p((t)), Cartier orthogonality & REL counterexample (FerociousAKE)",
            ],
        ),
        4: (
            "Drinfeld Kill & Non-Abelian Heisenberg",
            [
                "Rank-2 Drinfeld Ore factorization reducing exactly to 2-step Heisenberg (DrinfeldRankTwo)",
                "Explicit all-prime IP and TP_2 in R_1 via 3-parameter Heisenberg (HeisenbergPerfectR1)",
                "H vs. S_3 Heisenberg break countered by S_4 collision & 4-eq decoupling on K^{p^{10}} (HeisenbergImperfectAS)",
            ],
        ),
        5: (
            "All-Length W_n & Nottingham Automorphisms",
            [
                "Carry-free all-length coupled W_n exact Z/p^nZ-coset theorem (PerfectWittAllLength)",
                "Nottingham subgroup G_N ≤ Aut(R_1) & depth-3 / Pheidas filter washout (R1UnitFilterDepth3)",
                "Nonlinear Heisenberg curves & Bézout + Chord–Newton surjectivity (NonlinearHeisenbergL)",
            ],
        ),
        6: (
            "Six-Wave Synthesis & Positive LU Backbone",
            [
                "Uniform all-prime O_v-definability, d = 1 LU in Lean & Compactness–Krasner Σ_3 Barrier (PosLUBarrier)",
                "Zero-gap Heisenberg dichotomy, odd-p quadratic resonance & multivariable W_n polydisks (PosHeisLII)",
                "Exact k = 3 S_4 transition & arbitrary depth-D UT_{D+1} tower decoupling (KillHeisCollision)",
                "Nottingham fixed rings, sharp k-fold density & 3-way ∃∀ separation R_1 / R_{M4} / R_Hahn (R1AntiHahn)",
            ],
        ),
        7: (
            "APF Collapse, Global Perfect L, Hyperquadrics & Abhyankar",
            [
                "Fontaine–Wintenberger APF collapse R_half ≅ R_1, two-step non-model-completeness & wild R_1^U/P_std spine (W7R1Completeness)",
                "4-layer hierarchy over perfect L, Laurent W_1 finite unions & minimal IP/IP_d/TP_2 (W7PerfectGlobal)",
                "Odd-p vs. char-2 global bilinear hyperquadric dichotomy & sharp moving-depth washout (W7ImperfectBilinear)",
                "Disjoint-Ball Quantifier Compression two-sided Σ_3(1,1) & all-d Abhyankar transfer (W7Sigma3Abhyankar)",
            ],
        ),
        8: (
            "XHigh Rebuild: d = 4 Wall, Hasse–Schmidt, Non-APF & Global Rational W_1",
            [
                "E_0/K_1 trap, composite-rank d = 4 Cohen engine, Popescu ind-smooth transfer & Moore–Gram excess (W8Dim4WallReduction, W8PopescuSmoothInd)",
                "1st-order Hasse–Schmidt defectlessness criterion, mixed-rank (W-Disj) & zero-native_decide A_5 boundary (W8Sigma3WildDefect)",
                "All-prime FO separation of RCritUnperf p, RCrit ≇ R_1, existential closure & Double Annihilator Spine (W8R1NonAPF)",
                "Global 1-var general rational W_1, all-length Laurent W_n & zero-equality pure-rational IP (W8PerfectRationalWn)",
            ],
        ),
        9: (
            "Non-Birational Obstruction, Defect CIs, Acid Test & Global Bivar W_n",
            [
                "Explicit Hahn-series obstruction to relative ind-smoothness over defect bases + absolute K_0-unwinding + 3-way Popescu iff (W9NonBirationalUnwind)",
                "Defect CI collapse, ∃_2 witness chasm, A_5 pro-solvable transfer, rational (W-Disj) & genus-≥ 1 superelliptic curves (W9DefectCISeparator)",
                "Exact 1-dim AS kernel, all-N Φ_N, all-deg Θ_Frob, linear QE & full saturated spine collapse in RCrit p (W9RCritAcidTest)",
                "Complete 1-var global all-length W_n, tropical/Hensel-smooth engines, elliptic/cubic curves & perfection boundary (W9PerfectWnGlobalBivar)",
            ],
        ),
        10: (
            "Round X: Hilbert Tower, All p ≥ 5 Weierstrass, Infinite-Res W_n, Multi-Op CRT & EF Tower",
            [
                "100% Lean-internalized Hilbert ramification tower & unconditional pro-solvability of arbitrary-rank Henselian fields + M_{0,4} moving-pole (W-Disj) & W_2/Katz–Gabber/Kummer curves (W10Sigma3CurvesCI)",
                "UNCONDITIONAL char-p ≥ 5 all-Weierstrass cubics, ALL finite affine planar line arrangements (zero IsHenselianVal), infinite-residue hFinRes-only 2-var master engine + 4 global corollaries, & exact all-length W_n NIP/IP dichotomy (W10PerfectBivarGeneral)",
                "All-prime same-var 2-op collapse, arbitrary-k multi-op CRT & full linear L_wild QE, Galois tau2 & all-n EnRel orthogonality, zero W_2 carry at t^{1/4}, & infinite vertical 2^N-root tower EF match (W10R1MultiOpCRT, W10RCritEFGame, DreamerW10EFDeep)",
                "Absolute K_0-unwinding of multi-step coupled Kuhlmann towers, unified Bézout ferocious defect, multi-equation Cartier–Weil Jacobian laws, cross-coupled rat.rk = 2 (d ≥ 4) unwinding, & stubborn CIs S1–S3 (W10HStarAbsUnwind)",
            ],
        ),
    }

    present_waves = sorted(set(m["wave"] for m in modules))
    timeline = []
    cum_lines = 0
    cum_decls = 0
    for w in present_waves:
        w_mods = [m for m in modules if m["wave"] == w]
        w_lines = sum(m["lines"] for m in w_mods)
        w_decls = sum(m["decl_count"] for m in w_mods)
        cum_lines += w_lines
        cum_decls += w_decls
        title, headlines = wave_meta.get(w, (f"Wave {w}", []))
        timeline.append(
            {
                "wave": w,
                "label": title,
                "title": title,
                "modules": [m["id"] for m in w_mods],
                "module_count": len(w_mods),
                "lines": w_lines,
                "cumulative_lines": cum_lines,
                "decl_count": w_decls,
                "cumulative_decls": cum_decls,
                "headlines": headlines,
            }
        )

    retired_spec = [
        {
            "id": "tate-curve-divisibility",
            "title": "Split-Multiplicative Tate Curve Divisibility & p^k-Descent",
            "frontier": "C-Neg",
            "wave_killed": 2,
            "mechanism": "Henselian Verschiebung surjectivity on formal groups, torsion-free principal units in char p, and Q_p characteristic-independence litmus wall.",
            "lean_module": "TateDescentN2",
            "lean_witness": "divisible_vs_nondivisible_pk_descent_indistinguishable",
            "why_retired": "All periodic and p^k-descent predicates on Tate curves collapse identically on divisible vs. non-divisible elements over F_p((t)).",
        },
        {
            "id": "moving-multiplier-w1-w2",
            "title": "Pheidas/Videla Moving-Multiplier W_1 & W_2 Codings",
            "frontier": "C-Neg",
            "wave_killed": 2,
            "mechanism": "Two-Scale Reciprocal-Linear Decoupling on K^{p^6} \\ O (W_1) and K^{p^{12}} \\ O (W_2) + stratified-cone collapse.",
            "lean_module": "WittLengthTwoAS",
            "lean_witness": "w2_twoscale_bundle_Kp12",
            "why_retired": "Two-scale perturbations unconditionally decouple coupled W_1 and W_2 equations on deep Frobenius powers across all primes.",
        },
        {
            "id": "rel-coarsening-ake",
            "title": "Naive Residue Elimination / Lifting (REL) for F_p((t))",
            "frontier": "C-Pos",
            "wave_killed": 3,
            "mechanism": "Explicit Frobenius-AS pair counterexample breaking REL in coarsened models.",
            "lean_module": "FerociousAKE",
            "lean_witness": "rel_obstruction_frob_as_pair",
            "why_retired": "Shows standard coarsening alone cannot lift arbitrary residue witnesses without resolving wild/ferocious defect.",
        },
        {
            "id": "rank2-drinfeld-modules",
            "title": "Rank-2 Drinfeld Module Undecidability Escape Hatch",
            "frontier": "C-Neg",
            "wave_killed": 4,
            "mechanism": "All-prime Henselian Ore polynomial factorization φ_T = ψ_2 ∘ ψ_1 and O_K Carlitz Delta-erasure.",
            "lean_module": "DrinfeldRankTwo",
            "lean_witness": "drinfeld_mem_range_iff_heisenberg",
            "why_retired": "Reduces rank-2 Drinfeld images identically to 2-step Heisenberg predicates, adding zero new definability.",
        },
        {
            "id": "r1-nip-and-pheidas-filters",
            "title": "NIP/NTP_2 Hope & Pheidas Unit-Filter Undecidability in R_1",
            "frontier": "A",
            "wave_killed": 5,
            "mechanism": "3-parameter Heisenberg IP/TP_2 shattering + Nottingham G_N automorphisms destroying bounded invariant monomials and collapsing F_1, F_2.",
            "lean_module": "R1UnitFilterDepth3",
            "lean_witness": "R1_pheidas_unit_filter_F1_collapse",
            "why_retired": "R_1 has explicit IP and TP_2 yet resists Pheidas-style filter codings via its rich Nottingham automorphism group.",
        },
        {
            "id": "nilpotent-heisenberg-utd",
            "title": "Non-Abelian Heisenberg S_4 & Arbitrary Depth-D UT_{D+1} Towers",
            "frontier": "C-Neg",
            "wave_killed": 6,
            "mechanism": "k = 3 S_4 stabilizer break, 5-eq cross-coupled decoupling on K^{p^{11}}, and finite-perturbation UT_{D+1} decoupling on K^{p^{2D+3}}.",
            "lean_module": "KillHeisCollision",
            "lean_witness": "triNilpTower_twoscale_decoupling",
            "why_retired": "Seals every unipotent / nilpotent Artin–Schreier tower coding over imperfect F_p((t)) for all depths D ≥ 1.",
        },
        {
            "id": "compact-krasner-sigma3",
            "title": "Compact Krasner-Open Σ_3 Separators for F_p(t)^h vs. F_p((t))",
            "frontier": "C-Pos",
            "wave_killed": 6,
            "mechanism": "Topological tube lemma + valuation density of H in K + H ≺_∃ K.",
            "lean_module": "PosLUBarrier",
            "lean_witness": "compact_krasner_exists_forall_exists_transfer",
            "why_retired": "Any existential formula defining a Krasner-open relation over a compact domain transfers unconditionally from F_p((t)) to F_p(t)^h.",
        },
        {
            "id": "apf-towers-r1-separator",
            "title": "APF Wild Towers (R_half, R(L^{elem-p})) as Non-Elementary Models of Th(R_1)",
            "frontier": "A",
            "wave_killed": 7,
            "mechanism": "Fontaine–Wintenberger APF gap forces literal ring isomorphism R_half ≅ R_1 ≅ R(L^{elem-p}).",
            "lean_module": "W7R1Completeness",
            "lean_witness": "apfTowerRingEquiv",
            "why_retired": "Explained the collapse of 20 invariants in Wave 6 Probe 1D and pivoted Frontier A exclusively to non-APF towers (M_crit).",
        },
        {
            "id": "bounded-lwild-model-completeness",
            "title": "Model Completeness of Th(R_1) in L_ring ∪ {|, P_AS} & Completeness of {Φ_N} ∪ {Θ'_AS}",
            "frontier": "A",
            "wave_killed": 7,
            "mechanism": "Non-elementary self-embeddings asExtEmbed and moore4ExtEmbed (reflecting all binary AS while killing ThetaMoore4).",
            "lean_module": "W7R1Completeness",
            "lean_witness": "R1_not_model_complete_Lring_div_PAS",
            "why_retired": "Proved no finite bounded-degree Artin–Schreier language makes Th(R_1) model-complete and {Φ_N, Θ'_AS} is strictly incomplete.",
        },
        {
            "id": "naive-tame-ake-r1-ultrapower",
            "title": "Naive Tame-AKE Coarsening of R_1^U / P_std",
            "frontier": "A",
            "wave_killed": 7,
            "mechanism": "Coarsened quotient domain R_1^U / P_std retains wild subcritical Artin–Schreier obstructions.",
            "lean_module": "W7R1Completeness",
            "lean_witness": "R1Ultra_mod_PStd_wild_subcrit",
            "why_retired": "Proved R_1^U / P_std is NOT tame, blocking naive Kuhlmann tame-AKE completeness proofs for Th(R_1).",
        },
        {
            "id": "moving-depth-bilinear-hyperquadrics",
            "title": "Moving-Depth Bilinear Hyperquadrics & Non-Open Compact Traps Over F_p((t))",
            "frontier": "C-Neg",
            "wave_killed": 7,
            "mechanism": "Exact washout cutoff d ≥ p + 1 (d ≥ 5 at p = 2) and same-depth blindness across H, S_4, S_3, S_2.",
            "lean_module": "W7ImperfectBilinear",
            "lean_witness": "moving_bilinear_washout_odd_p_ge_succ",
            "why_retired": "Although global odd-p bilinear hyperquadrics exist at fixed depth, every moving-depth perturbation washes out onto F_p^3.",
        },
        {
            "id": "unperfected-rcritunperf",
            "title": "Unperfected Non-APF Critical Tower RCritUnperf p as a Candidate Model of Th(R_1)",
            "frontier": "A",
            "wave_killed": 8,
            "mechanism": "Frobenius surjectivity ∀x ∃y, y^p = x fails at exact minimal exponent e_K = 2p^{K-1} − 1.",
            "lean_module": "W8R1NonAPF",
            "lean_witness": "RCritUnperf_separated_from_R1_and_RCrit",
            "why_retired": "Unconditionally separated in FirstOrder.Language.ring for all primes p ≥ 2; only perfected RCrit p survives as the acid test.",
        },
        {
            "id": "hs-first-order-defect-detector",
            "title": "1st-Order Hasse–Schmidt Differential & ∂^{[p^k]} as Kuhlmann Defect Detectors",
            "frontier": "C-Neg",
            "wave_killed": 8,
            "mechanism": "Preserving leading valuation w(D.d 1 a) = w a forces defectlessness (e = p or ferocious f = p), while vanishing on Kuhlmann defect; ∂^{[p^k]} vanishes on p^∞-towers.",
            "lean_module": "W8Sigma3WildDefect",
            "lean_witness": "kato_log_rsw_nonzero_implies_as_minimal_and_defectless_dichotomy",
            "why_retired": "Proved 1st-order Hasse–Schmidt differentials and iterative ∂^{[p^k]} derivations are structurally blind to Kuhlmann valuation defect.",
        },
        {
            "id": "singular-ci-pop-largeness",
            "title": "Direct Pop-Largeness Lifting of Popescu Ind-Complete-Intersections",
            "frontier": "C-Pos",
            "wave_killed": 8,
            "mechanism": "X^p − t_0 Y^p = 0 (t_0 ∉ K_0^p) has a singular K_0-point at (0,0) yet zero K_0-points in {Y ≠ 0}.",
            "lean_module": "W8PopescuSmoothInd",
            "lean_witness": "singular_ci_point_fails_zariski_density",
            "why_retired": "Blocked naive application of Popescu's ind-CI theorem (arXiv:2305.00178) for char-p defect extensions, forcing the pivot to non-birational unwinding.",
        },
        {
            "id": "relative-ind-smoothness-nondefectless",
            "title": "Unconditional Relative Ind-Smoothness Over Non-Defectless Bases V_K",
            "frontier": "C-Pos",
            "wave_killed": 9,
            "mechanism": "Explicit trdeg-1 immediate Hahn-series extension K = K_0(ε^{1/p^∞}) ⊂ K(u) admitting zero V_K-homs to any Henselian dense overfield.",
            "lean_module": "W9NonBirationalUnwind",
            "lean_witness": "popescu_relative_indSmooth_refutation",
            "why_retired": "Proved non-birational unwinding inside (H*, w) MUST break out of non-defectless V_K and smooth absolutely over regular K_0.",
        },
        {
            "id": "linear-frob-spine-rcrit-separators",
            "title": "Single-Operator Linear L_wild, Irreducible Frobenius-Moore & Saturated-Spine Separators of RCrit p vs. R_1",
            "frontier": "A",
            "wave_killed": 9,
            "mechanism": "Exact 1-dim AS kernel, AdjoinRoot(f) ray functional, 1-step scalar kill, and full R1SaturatedSpineAxioms + bi-infinite Z-chains in RCritUltra.",
            "lean_module": "W9RCritAcidTest",
            "lean_witness": "RCrit_Lwild_linear_QE_global",
            "why_retired": "Collapsed every single-operator linear, finite-layer Φ_N, irreducible degree-p^d Frobenius, and saturated-spine separator across all primes p ≥ 2.",
        },
        {
            "id": "ferocious-singular-ci-a5-separators",
            "title": "Single-Layer Ferocious/Singular Defect CIs, A_5 Covers & Genus-≥ 1 Superelliptic Σ_3(1,2) Separators",
            "frontier": "C-Neg",
            "wave_killed": 9,
            "mechanism": "Degenerating ferocious CI transfer, pro-solvable Galois factorization of A_5 covers, and unconditional superelliptic solvability.",
            "lean_module": "W9DefectCISeparator",
            "lean_witness": "A5_proSolvable_three_branch_disj_transfer",
            "why_retired": "Despite breaking Krasner openness or single-branch section rigidity, all three families transfer cleanly to H*.",
        },
        {
            "id": "one-var-fixed-denom-ip-perfect",
            "title": "Fixed-Denominator 1-Var Rational W_n Counterexamples Over Perfect L",
            "frontier": "B",
            "wave_killed": 9,
            "mechanism": "Berkovich open-annulus M = max(M_1, M_2) offset + inductive V-shift vertex-sphere rigidity + zero-Galois Witt descent.",
            "lean_module": "W9PerfectWnGlobalBivar",
            "lean_witness": "rat1_general_global_finite_union_cosets_Wn",
            "why_retired": "100% closed across all primes p ≥ 2 and all Witt lengths n ≥ 1; IP over perfect L strictly requires parameter-varying poles or nonlinear curve coupling.",
        },
        {
            "id": "multiop-crt-en-w2-rcrit-separators",
            "title": "Multi-Operator Linear CRT, All-n Tame E_n, W_2 Carry at t^{1/4}, & Vertical-Tower Separators of RCrit vs. R_1",
            "frontier": "A",
            "wave_killed": 10,
            "mechanism": "All-prime arbitrary-k ultrametric multi-op CRT & linear QE, order-2 Galois involution tau2 descent for E_n, δ_0 = 3/4 W_2 carry ray, and infinite vertical 2^N-root tower EF match.",
            "lean_module": "W10R1MultiOpCRT",
            "lean_witness": "RCrit_multiOp_Lwild_linear_QE",
            "why_retired": "Eliminated every proposed multi-operator linear, E_n, W_2(t^{1/4}), I_∞ 2-tuple, (T-depth=∞, E_2), and vertical-tower separator between RCrit and R_1.",
        },
        {
            "id": "unbounded-multilayer-ci-m04-separators",
            "title": "Unbounded Multi-Layer Defect CIs (S1–S3), General Katz–Gabber/W_2/Kummer Curves, & 2-Var M_{0,4} Moving-Pole (W-Disj) Separators",
            "frontier": "C-Neg",
            "wave_killed": 10,
            "mechanism": "Arbitrary-rank M_{0,4} normal-form transfer, Bézout two-stage Hensel curve solvability, cross-pod S1–S3 obstruction parity, and 2-layer fixed-a_1 ferocious tower pruning.",
            "lean_module": "W10Sigma3CurvesCI",
            "lean_witness": "additive_disj_m04_crossing_moving_pole_stdCoarsen_transfer",
            "why_retired": "Even removing boundedness and adding moving 3-pole crossings or length-2 Witt curves yields zero separation between H, K_0, and H*.",
        },
        {
            "id": "weierstrass-char5-arrangements-ip-perfect",
            "title": "Fixed-Denominator 2-Var W_n IP Counterexamples on Char-p ≥ 5 Weierstrass Cubics, Affine Line Arrangements, & Binomial/Tacnode Curves",
            "frontier": "B",
            "wave_killed": 10,
            "mechanism": "Global Tate/Newton-polygon resolution (p ≥ 5), 2-level Berkovich line-arrangement decomposition, SL_2(Z) torus linearization, and pure combinatorial VC-bound (K+1)^N < 2^K.",
            "lean_module": "W10PerfectBivarGeneral",
            "lean_witness": "rat2_weierstrass_char_ge5_all_global_finite_union_cosets_Wn",
            "why_retired": "All four sweeping 2-variable families are unconditionally IsFiniteUnionAffineCosetsWn and hence NIP (in fact stable under additive translates) across every Witt length n ≥ 1.",
        },
    ]

    retired_branches = []
    for item in retired_spec:
        key = (item["lean_module"], item["lean_witness"])
        assert key in decl_index, f"Missing retired witness in corpus: {key}"
        line = decl_index[key]["line"]
        retired_branches.append(
            {
                "id": item["id"],
                "title": item["title"],
                "frontier": item["frontier"],
                "wave_killed": item["wave_killed"],
                "mechanism": item["mechanism"],
                "lean_witness": f"{item['lean_module']}.{item['lean_witness']}",
                "lean_module": item["lean_module"],
                "lean_decl": item["lean_witness"],
                "lean_line": line,
                "why_retired": item["why_retired"],
            }
        )

    return {
        "generated_at": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "north_stars": north_stars,
        "frontiers": frontiers,
        "timeline": timeline,
        "retired_branches": retired_branches,
    }


# ---------------------------------------------------------------------------
# 5. Main Pipeline (Waves 1–10 Default Verified Corpus)
# ---------------------------------------------------------------------------

def main() -> None:
    parser = argparse.ArgumentParser(description="Build MVLean Explorer Waves 1–10 JSON datasets.")
    parser.add_argument(
        "--include-w10",
        action="store_true",
        help="Compatibility flag (Waves 1–10 are now included by default).",
    )
    args = parser.parse_args()
    _ = args.include_w10

    # 1. Discover verified Waves 1–10 production modules (strictly excluding unverified W11+ work)
    targets: list[tuple[str, str, dict[str, Any]]] = []
    for abs_path in sorted(glob.glob(os.path.join(LD_DIR, "*.lean"))):
        mod_id = os.path.basename(abs_path)[:-5]
        if mod_id not in MODULE_META:
            continue
        meta_cfg = MODULE_META[mod_id]
        if meta_cfg["wave"] > 10:
            continue
        targets.append((mod_id, abs_path, meta_cfg))

    for mod_id, abs_path in DREAMER_SCRATCH_FILES:
        if os.path.isfile(abs_path):
            targets.append((mod_id, abs_path, MODULE_META[mod_id]))

    # 2. Parse all indexed Lean files
    modules: list[dict[str, Any]] = []
    all_decls: list[dict[str, Any]] = []
    file_lines_map: dict[str, list[str]] = {}
    decl_index: dict[tuple[str, str], dict[str, Any]] = {}

    for mod_id, abs_path, meta_cfg in targets:
        mod_rec, decls, lines = parse_lean_file(mod_id, abs_path, meta_cfg)
        modules.append(mod_rec)
        all_decls.extend(decls)
        file_lines_map[mod_id] = lines
        for d in decls:
            decl_index.setdefault((mod_id, d["name"]), d)

    modules.sort(key=lambda m: (m["wave"], 0 if m["role"].startswith("Production") else 1, m["id"]))

    indexed_mod_ids = {m["id"] for m in modules}
    for m in modules:
        m["imports"] = [imp for imp in m["imports"] if imp in indexed_mod_ids]

    # 3. Build & strictly validate V2 3-Lens + 3-Bucket rankings.json (Top 40)
    raw_ranked = get_ranked_theorems_spec()
    assert len(raw_ranked) == 40, f"Expected 40 ranked theorems, got {len(raw_ranked)}"

    def score_to_tier(val: int, label: str) -> str:
        if val >= 85:
            return "S"
        if val >= 72:
            return "A"
        assert val >= 60, f"Score below Tier B floor (60): {label} = {val}"
        return "B"

    enriched_ranked: list[dict[str, Any]] = []
    for ext_rank, entry in enumerate(raw_ranked, 1):
        sc = entry["scores"]
        assert set(sc.keys()) == set(RUBRIC_SPEC.keys()), f"Rubric keys mismatch for {entry['short_title']}: {sc.keys()}"
        for axis, spec in RUBRIC_SPEC.items():
            val = sc[axis]
            assert 0 <= val <= spec["max"], f"Score out of range for {entry['short_title']} {axis}: {val}"
        total = sum(sc.values())
        tier = score_to_tier(total, f"Lens A {entry['short_title']}")

        c_rank = int(entry["campaign_rank"])
        c_score = int(entry["campaign_score"])
        assert 1 <= c_rank <= 40, f"Campaign rank out of range for {entry['short_title']}: {c_rank}"
        assert 60 <= c_score <= 100, f"Campaign score out of range for {entry['short_title']}: {c_score}"
        c_tier = score_to_tier(c_score, f"Lens B {entry['short_title']}")

        f_rank = int(entry["form_rank"])
        f_score = int(entry["form_score"])
        assert 1 <= f_rank <= 40, f"Form rank out of range for {entry['short_title']}: {f_rank}"
        assert 60 <= f_score <= 100, f"Form score out of range for {entry['short_title']}: {f_score}"
        f_tier = score_to_tier(f_score, f"Lens C {entry['short_title']}")
        assert isinstance(entry["form_rationale"], str) and entry["form_rationale"].strip()

        bucket = int(entry["vetting_bucket"])
        assert bucket in (1, 2, 3), f"Invalid vetting_bucket for {entry['short_title']}: {bucket}"
        assert isinstance(entry["vetting_note"], str) and entry["vetting_note"].strip()
        assert isinstance(entry["campaign_rationale"], str) and entry["campaign_rationale"].strip()
        assert isinstance(entry["literature_calibration"], str)

        resolved_decls: list[dict[str, Any]] = []
        for mod_id, decl_name in entry["lean_decls"]:
            key = (mod_id, decl_name)
            assert key in decl_index, f"Ranked declaration not found in Lean corpus: {key}"
            d = decl_index[key]
            resolved_decls.append({"module_id": mod_id, "name": decl_name, "line": d["line"]})
            d["is_headline"] = True
            if d["ranking_rank"] is None or ext_rank < d["ranking_rank"]:
                d["ranking_rank"] = ext_rank

        primary = resolved_decls[0]
        primary_decl = decl_index[(primary["module_id"], primary["name"])]
        excerpt = build_excerpt(file_lines_map[primary["module_id"]], primary_decl)

        enriched_ranked.append(
            {
                "rank": ext_rank,
                "tier": tier,
                "score": total,
                "scores": sc,
                "campaign_rank": c_rank,
                "campaign_score": c_score,
                "campaign_tier": c_tier,
                "campaign_rationale": entry["campaign_rationale"],
                "form_rank": f_rank,
                "form_score": f_score,
                "form_tier": f_tier,
                "form_rationale": entry["form_rationale"],
                "vetting_bucket": bucket,
                "vetting_note": entry["vetting_note"],
                "literature_calibration": entry["literature_calibration"],
                "title": entry["title"],
                "short_title": entry["short_title"],
                "frontier": entry["frontier"],
                "wave": entry["wave"],
                "epistemic_badge": entry["epistemic_badge"],
                "plain_english": entry["plain_english"],
                "math_statement_latex": entry["math_statement_latex"],
                "lean_decls": resolved_decls,
                "lean_excerpt": excerpt,
                "proof_sketch": entry["proof_sketch"],
                "standalone_why": entry["standalone_why"],
                "honest_scope": entry["honest_scope"],
            }
        )

    # Verify exact 1..40 bijections AND monotonic non-increasing scores along all 3 lenses!
    assert [r["rank"] for r in enriched_ranked] == list(range(1, 41))
    assert sorted(r["campaign_rank"] for r in enriched_ranked) == list(range(1, 41))
    assert sorted(r["form_rank"] for r in enriched_ranked) == list(range(1, 41))
    for i in range(39):
        assert enriched_ranked[i]["score"] >= enriched_ranked[i + 1]["score"], (
            f"Lens A not monotone at #{i+1}->{i+2}: {enriched_ranked[i]['score']} < {enriched_ranked[i+1]['score']}"
        )
    by_camp = sorted(enriched_ranked, key=lambda r: r["campaign_rank"])
    for i in range(39):
        assert by_camp[i]["campaign_score"] >= by_camp[i + 1]["campaign_score"], (
            f"Lens B not monotone at B#{i+1}->B#{i+2}"
        )
    by_form = sorted(enriched_ranked, key=lambda r: r["form_rank"])
    for i in range(39):
        assert by_form[i]["form_score"] >= by_form[i + 1]["form_score"], (
            f"Lens C not monotone at C#{i+1}->C#{i+2}"
        )

    # Populate top_decls on each module
    mod_decls_map: dict[str, list[dict[str, Any]]] = {m["id"]: [] for m in modules}
    for d in all_decls:
        mod_decls_map[d["module_id"]].append(d)

    for m in modules:
        m_decls = mod_decls_map[m["id"]]
        ranked_here = [d for d in m_decls if d["ranking_rank"] is not None]
        ranked_here.sort(key=lambda d: (d["ranking_rank"], d["line"]))
        top_names = [d["name"] for d in ranked_here]
        if len(top_names) < 5:
            thms = [d for d in m_decls if d["kind"] == "theorem" and d["name"] not in top_names]
            with_doc = [d for d in thms if d["doc"]]
            pool = list(reversed(with_doc)) + list(reversed([d for d in thms if not d["doc"]]))
            for d in pool:
                if len(top_names) >= 5:
                    break
                top_names.append(d["name"])
                d["is_headline"] = True
        m["top_decls"] = top_names[:6]

    # 4. Build problem_state.json
    problem_state = build_problem_state(modules, decl_index)

    # 5. Count ALL Python probes strictly across Waves 1–10
    probe_globs: list[str] = []
    for w in range(1, 11):
        w_dir = os.path.join(RESEARCH_ROOT, f"Wave{w}")
        if os.path.isdir(w_dir):
            probe_globs.extend(glob.glob(os.path.join(w_dir, "**", "*.py"), recursive=True))
    python_probes_count = len(sorted(set(probe_globs)))

    # 6. Strip internal helper fields & assert zero sorry / custom axioms
    clean_decls = [
        {
            "id": d["id"],
            "name": d["name"],
            "full_name": d["full_name"],
            "kind": d["kind"],
            "module_id": d["module_id"],
            "wave": d["wave"],
            "frontier": d["frontier"],
            "line": d["line"],
            "signature": d["signature"],
            "doc": d["doc"],
            "is_headline": d["is_headline"],
            "ranking_rank": d["ranking_rank"],
        }
        for d in all_decls
    ]

    total_sorry = sum(m["sorry_count"] for m in modules)
    total_custom_ax = sum(m["custom_axiom_count"] for m in modules)
    assert total_sorry == 0, f"Unexpected sorry/admit hits: {total_sorry}"
    assert total_custom_ax == 0, f"Unexpected custom axiom hits: {total_custom_ax}"

    clean_modules = []
    for m in modules:
        cm = dict(m)
        del cm["sorry_count"]
        del cm["custom_axiom_count"]
        clean_modules.append(cm)

    prod_files = sum(1 for m in clean_modules if m["role"].startswith("Production"))
    scratch_files = len(clean_modules) - prod_files
    waves_included = sorted(set(m["wave"] for m in clean_modules))
    generated_at = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")

    corpus_json = {
        "meta": {
            "generated_at": generated_at,
            "waves_included": waves_included,
            "total_files": len(clean_modules),
            "prod_files": prod_files,
            "scratch_files": scratch_files,
            "total_lines": sum(m["lines"] for m in clean_modules),
            "total_public_decls": len(clean_decls),
            "total_theorems_lemmas": sum(1 for d in clean_decls if d["kind"] in ("theorem", "lemma")),
            "sorry_count": total_sorry,
            "custom_axiom_count": total_custom_ax,
            "python_probes_count": python_probes_count,
        },
        "modules": clean_modules,
        "declarations": clean_decls,
    }

    rankings_json = {
        "generated_at": generated_at,
        "total_ranked": len(enriched_ranked),
        "lenses": LENSES_SPEC,
        "vetting_guide": VETTING_GUIDE_SPEC,
        "tier_counts": {
            "S": sum(1 for r in enriched_ranked if r["tier"] == "S"),
            "A": sum(1 for r in enriched_ranked if r["tier"] == "A"),
            "B": sum(1 for r in enriched_ranked if r["tier"] == "B"),
        },
        "campaign_tier_counts": {
            "S": sum(1 for r in enriched_ranked if r["campaign_tier"] == "S"),
            "A": sum(1 for r in enriched_ranked if r["campaign_tier"] == "A"),
            "B": sum(1 for r in enriched_ranked if r["campaign_tier"] == "B"),
        },
        "form_tier_counts": {
            "S": sum(1 for r in enriched_ranked if r["form_tier"] == "S"),
            "A": sum(1 for r in enriched_ranked if r["form_tier"] == "A"),
            "B": sum(1 for r in enriched_ranked if r["form_tier"] == "B"),
        },
        "bucket_counts": {
            "1": sum(1 for r in enriched_ranked if r["vetting_bucket"] == 1),
            "2": sum(1 for r in enriched_ranked if r["vetting_bucket"] == 2),
            "3": sum(1 for r in enriched_ranked if r["vetting_bucket"] == 3),
        },
        "rubric": RUBRIC_SPEC,
        "tiers": TIER_SPEC,
        "ranked_theorems": enriched_ranked,
    }

    os.makedirs(EXPLORER_DATA_DIR, exist_ok=True)
    with open(os.path.join(EXPLORER_DATA_DIR, "corpus.json"), "w", encoding="utf-8") as f:
        json.dump(corpus_json, f, indent=2, ensure_ascii=False)
    with open(os.path.join(EXPLORER_DATA_DIR, "rankings.json"), "w", encoding="utf-8") as f:
        json.dump(rankings_json, f, indent=2, ensure_ascii=False)
    with open(os.path.join(EXPLORER_DATA_DIR, "problem_state.json"), "w", encoding="utf-8") as f:
        json.dump(problem_state, f, indent=2, ensure_ascii=False)

    meta = corpus_json["meta"]
    print(
        f"[OK] Built Explorer JSON datasets (Waves {min(waves_included)}–{max(waves_included)}):\n"
        f"  files: {meta['total_files']} ({meta['prod_files']} prod + {meta['scratch_files']} scratch)\n"
        f"  lines: {meta['total_lines']:,}\n"
        f"  public decls: {meta['total_public_decls']:,} ({meta['total_theorems_lemmas']:,} theorems/lemmas)\n"
        f"  sorry_count: {meta['sorry_count']}, custom_axiom_count: {meta['custom_axiom_count']}\n"
        f"  python_probes_count: {meta['python_probes_count']}\n"
        f"  ranked_theorems: {rankings_json['total_ranked']} "
        f"(Lens A S={rankings_json['tier_counts']['S']}, A={rankings_json['tier_counts']['A']}, B={rankings_json['tier_counts']['B']} | "
        f"Lens B S={rankings_json['campaign_tier_counts']['S']}, A={rankings_json['campaign_tier_counts']['A']}, B={rankings_json['campaign_tier_counts']['B']} | "
        f"Lens C S={rankings_json['form_tier_counts']['S']}, A={rankings_json['form_tier_counts']['A']}, B={rankings_json['form_tier_counts']['B']} | "
        f"Buckets B1={rankings_json['bucket_counts']['1']}, B2={rankings_json['bucket_counts']['2']}, B3={rankings_json['bucket_counts']['3']})\n"
        f"  retired_branches: {len(problem_state['retired_branches'])}"
    )


if __name__ == "__main__":
    main()
