#!/usr/bin/env python3
"""
MVLean Laurent Decidability Research Explorer — Corpus, Rankings & Problem-State Builder.

Parses all verified production Lean 4 modules in MVLean/Research/LaurentDecidability/
(Waves 1–9 by default; pass --include-w10 to also index W10*.lean and Wave 10 scratch files)
plus the Wave 7–9 dreamer scratch modules, and emits:
  - MVLean/Research/Explorer/data/corpus.json
  - MVLean/Research/Explorer/data/rankings.json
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
from pathlib import Path
from typing import Any

REPO_ROOT = str(Path(__file__).resolve().parents[4])
RESEARCH_ROOT = os.path.join(REPO_ROOT, "MVLean", "Research")
LD_DIR = os.path.join(RESEARCH_ROOT, "LaurentDecidability")
EXPLORER_DATA_DIR = os.path.join(RESEARCH_ROOT, "Explorer", "data")

# ---------------------------------------------------------------------------
# 1. Authoritative Wave 1–9 Module Metadata & Probe Directory Mapping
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
        "summary": "APF truncation-ring collapse R_half ≅ R_1 & R(L^{elem-p}) ≅ R_1, incompleteness of {Phi_N} ∪ {Theta'_AS}, two-step non-model-completeness hierarchy, linear L_wild QE, and wild non-tameness of R_1^U / P_std.",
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
        "summary": "Mixed-rank Katz–Gabber (W-Disj) rigidity & sharp counterexamples, arbitrary-depth solvable W_n towers vs. zero-native_decide A_5 boundary, Hasse–Schmidt d^{[p^k]} verdict, and Kato logarithmic rsw defect-zero dichotomy.",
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
        "summary": "Constructive Hahn-series refutation of unconditional relative ind-smoothness over non-defectless V_K, absolute K_0-unwinding of Kuhlmann defect & étale AS towers, selective p-basis unwinding, and 3-way Popescu equivalence.",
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
    # Dreamer Scratch Modules (Waves 7–9)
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
}

DREAMER_SCRATCH_FILES: list[tuple[str, str]] = [
    ("DreamerW7Theorems", os.path.join(RESEARCH_ROOT, "Wave7", "dreamer", "DreamerTheorems.lean")),
    ("DreamerW8Theorems", os.path.join(RESEARCH_ROOT, "Wave8", "dreamer", "DreamerW8Theorems.lean")),
    ("DreamerW9Theorems", os.path.join(RESEARCH_ROOT, "Wave9", "dreamer", "DreamerW9Theorems.lean")),
]

# ---------------------------------------------------------------------------
# 2. Clean Lean 4 Parser
# ---------------------------------------------------------------------------

DECL_RE = re.compile(
    r"^(?:@\[[^\]]+\]\s*)*(?:noncomputable\s+)?(theorem|lemma|def|abbrev|structure|inductive|class)\s+([A-Za-z_][A-Za-z0-9_.']*)"
)
PRIV_RE = re.compile(r"^(private|protected|local|scoped)\s+")
NS_OPEN_RE = re.compile(r"^\s*namespace\s+([A-Za-z0-9_.']+)\s*$")
NS_END_RE = re.compile(r"^\s*end\s+([A-Za-z0-9_.']+)\s*$")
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
    """Extract preceding `/-- ... -/` docstring directly above `decl_idx0` (0-based).
    Returns `(cleaned_doc, doc_start_idx0)`."""
    j = decl_idx0 - 1
    # Skip blank lines and attribute lines @[...]
    while j >= 0 and (lines[j].strip() == "" or lines[j].lstrip().startswith("@[")):
        j -= 1
    if j < 0 or "-/" not in lines[j]:
        return "", decl_idx0
    if not lines[j].rstrip().endswith("-/"):
        return "", decl_idx0
    end_j = j
    while j >= 0 and "/--" not in lines[j]:
        # Guard against scanning into an unrelated /-! module comment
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
    """Scan `code_part` tracking (), [], {} depth.
    Returns `(index_of_top_level_assign_or_-1, new_depth)`."""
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
    """Extract declaration signature from `start_idx0` up to top-level `:= by` / `:=` / `where`.
    Tracks (), [], {} depth so `(L := L)` and record literals `{ toFun := ... }`, plus
    `let`/`letI`/`have`/`haveI`/`set` bindings inside theorem types, never truncate signatures.
    Returns `(signature_text, end_idx0_inclusive)`."""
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

    # Deduplicate declaration IDs if a name is reused in nested sub-namespaces
    id_counts: dict[str, int] = {}
    for d in decls:
        base_id = d["id"]
        if base_id in id_counts:
            id_counts[base_id] += 1
            d["id"] = f"{base_id}#{d['line']}"
        else:
            id_counts[base_id] = 1

    # Collect probes for this module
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
    # Include the preceding docstring when the combined block is concise;
    # otherwise show the full uncut Lean declaration signature verbatim.
    if end0 - doc_start0 + 1 <= 24:
        start0 = doc_start0
    else:
        start0 = decl_start0
        if end0 - start0 + 1 > max_lines:
            end0 = start0 + max_lines - 1
    return "\n".join(lines[start0 : end0 + 1]).rstrip()


# ---------------------------------------------------------------------------
# 3. Top 40 Standalone Mathematical Importance Leaderboard (100-Point Rubric)
# ---------------------------------------------------------------------------

RUBRIC_SPEC = {
    "publishability": {
        "max": 25,
        "label": "Publishability",
        "description": "Standalone interest to model theorists, valuation theorists, and algebraic geometers outside this project.",
    },
    "unconditionality": {
        "max": 20,
        "label": "Unconditionality",
        "description": "Unconditional Lean proof vs. assumption-parametric, all primes p ≥ 2, minimal hypotheses.",
    },
    "surprise_sharpness": {
        "max": 20,
        "label": "Surprise & Sharpness",
        "description": "Unexpected dichotomy, sharp phase transition, or counterexample refuting folklore/literature.",
    },
    "proof_depth": {
        "max": 20,
        "label": "Proof Depth",
        "description": "Conceptual ingenuity and formal proof engineering depth.",
    },
    "cross_frontier_impact": {
        "max": 15,
        "label": "Cross-Frontier Impact",
        "description": "Unlocks, redirects, or connects multiple frontiers toward the North Star open problems.",
    },
}

TIER_SPEC = {
    "S": {"min": 85, "max": 100, "label": "Tier S — Landmark Publishable"},
    "A": {"min": 72, "max": 84, "label": "Tier A — Major Standalone"},
    "B": {"min": 60, "max": 71, "label": "Tier B — Sharp Technical / Boundary"},
}


def get_ranked_theorems_spec() -> list[dict[str, Any]]:
    """Curated Top 40 standalone proved theorems / theorem-clusters across Waves 1–9."""
    return [
        # ======================== TIER S (85–100) ========================
        {
            "scores": {
                "publishability": 24,
                "unconditionality": 20,
                "surprise_sharpness": 20,
                "proof_depth": 17,
                "cross_frontier_impact": 14,
            },
            "title": "Constructive Hahn-Series Refutation of Unconditional Relative Ind-Smoothness Over Non-Defectless Bases",
            "short_title": "Refutation of Relative Ind-Smoothness",
            "frontier": "C-Pos",
            "wave": 9,
            "epistemic_badge": "Constructive Refutation",
            "plain_english": "In positive characteristic, can every immediate valuation extension of transcendence degree 1 be written as a filtered union of smooth subalgebras over its base valuation ring? We construct an explicit Hahn-series counterexample over K = K₀(ε^{1/p^∞}) showing the answer is NO when the base is non-defectless: no finitely generated V_K-subalgebra containing the defect element lifts to any Henselian dense overfield, contrasting sharply with smooth algebras.",
            "math_statement_latex": r"\forall p \ge 2,\; \forall K_0\ (\operatorname{char} K_0 = p),\; \exists\, V_K \subset V' \subset \operatorname{Hahn}(\mathbb{Z}[1/p], K_0)\ \text{immediate pure trans. trdeg } 1:\ \nexists\, V_K\text{-hom } A \to \mathcal{O}_{L,w_L}\ \text{into any Henselian dense overfield.}",
            "lean_decls": [
                ("W9NonBirationalUnwind", "popescu_relative_indSmooth_refutation"),
                ("W9NonBirationalUnwind", "popescu_trans_immediate"),
                ("W9NonBirationalUnwind", "uPopescu_transcendental_over_kuhlmannBase"),
                ("W9NonBirationalUnwind", "standard_smooth_relDimOne_lifts_to_henselian"),
            ],
            "proof_sketch": "Inside HahnSeries (ZInvPSubring p) K₀, set K = K₀(ε^{1/p^∞}) and adjoin u = z − η where z satisfies the Kuhlmann Artin–Schreier defect equation z^p − z = ε^{-1} and η is a Liouville-gap series transcendental over K. The extension K(u)/K is pure transcendental and immediate, yet any V_K-hom from a subalgebra containing {y, X₁} into a Henselian dense overfield forces an Artin–Schreier root of ε^{-1}, contradicting Kuhlmann defect non-solvability.",
            "standalone_why": "Directly sharpens Popescu's recent Néron–Desingularization program (arXiv:2206.00472, 2507.06743) in positive characteristic by exhibiting a concrete, machine-verified trdeg-1 immediate counterexample where relative ind-smoothness over a non-defectless valuation ring fails completely.",
            "honest_scope": "Unconditional in Lean for every prime p ≥ 2 and every characteristic-p field K₀; refutes relative ind-smoothness over non-defectless V_K, while leaving open absolute ind-smoothness over the regular ground field K₀.",
        },
        {
            "scores": {
                "publishability": 24,
                "unconditionality": 19,
                "surprise_sharpness": 18,
                "proof_depth": 20,
                "cross_frontier_impact": 13,
            },
            "title": "Complete Global 1-Variable General Rational All-Length Artin–Schreier–Witt W_n Classification",
            "short_title": "Global 1-Var Rational All-Length W_n",
            "frontier": "B",
            "wave": 9,
            "epistemic_badge": "Unconditional Lean",
            "plain_english": "Evaluate any tuple of length-n Witt vectors of rational functions f(X)/g(X) on any pole-free domain of a perfect Henselian valued field of characteristic p. Even when denominators fail to split over the field and Witt carries couple all n layers nonlinearly, the joint Artin–Schreier–Witt image is ALWAYS a finite union of affine Z/p^nZ-cosets — proving total global tameness in one variable.",
            "math_statement_latex": r"\forall p \ge 2,\; n \ge 1,\; G \in L[X],\; W \in W_n(L[X]_G)^m:\ \operatorname{im}_{\wp_n}(W|_D) = \bigcup_{k=1}^{N} (a_k + V_k^\perp) \subseteq (W_n(L)/\wp_n W_n(L))^m.",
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
        {
            "scores": {
                "publishability": 24,
                "unconditionality": 17,
                "surprise_sharpness": 20,
                "proof_depth": 18,
                "cross_frontier_impact": 14,
            },
            "title": "APF Truncation-Ring Collapse: R_half ≅ R_1 and R(L^{elem-p}) ≅ R_1 Literally as Rings",
            "short_title": "APF Truncation-Ring Collapse (R_half ≅ R_1)",
            "frontier": "A",
            "wave": 7,
            "epistemic_badge": "Parametric Lean + Paper",
            "plain_english": "Why did twenty consecutive first-order invariants fail to distinguish the truncated perfectoid ring R_1 from the much larger wild Artin–Schreier tower ring R_half? Because any arithmetically profinite (APF) tower with a positive Herbrand conductor gap collapses via Teichmüller uniformizer limits to a literal ring isomorphism with R_1 — isolating non-APF towers like M_crit as the sole genuine testbed.",
            "math_statement_latex": r"\text{APF gap } (p-1)c_K + p \ge (1+\varepsilon)p^K \implies R_{\mathrm{tower}} \xrightarrow{\;\sim\;} R_1\ \text{as rings};\quad \text{in particular } R_{\mathrm{half}} \cong R_1 \cong R(L^{\mathrm{elem}\text{-}p}).",
            "lean_decls": [
                ("W7R1Completeness", "apfTowerRingEquiv"),
                ("W7R1Completeness", "herbrand_Mhalf_apf_gap"),
                ("W7R1Completeness", "herbrand_MASall_apf_gap"),
                ("W7R1Completeness", "herbrand_all_prime_elem_p_gap"),
            ],
            "proof_sketch": "Formalize the abstract APFTowerRing axioms encoding the Fontaine–Wintenberger norm-field uniformizer compatibility, construct the explicit bijection to R1Quot p via p-adic digit matching on truncated layers, and verify the exact Herbrand conductor formulas showing M_half and M_{AS,all} satisfy the APF gap for all primes p ≥ 2.",
            "standalone_why": "Reveals an unexpected equal-characteristic Fontaine–Wintenberger rigidity theorem for truncated perfectoid rings: adjoining infinitely many wild extensions with growing Herbrand breaks changes neither the isometry class of the completed perfectoid field nor its t-truncation ring.",
            "honest_scope": "The abstract isomorphism apfTowerRingEquiv and all Herbrand conductor bounds are unconditionally Lean-verified for all primes p ≥ 2; the Kähler-different verification that M_half / L^{elem-p} instantiate APFTowerRing is a paper proof in Wave 7 REPORT.md §1.3.",
        },
        {
            "scores": {
                "publishability": 23,
                "unconditionality": 20,
                "surprise_sharpness": 17,
                "proof_depth": 19,
                "cross_frontier_impact": 13,
            },
            "title": "Exact Coupled All-Length Artin–Schreier–Witt W_n Coset Theorem & Multivariable Polydisk / Laurent Classification",
            "short_title": "All-Length Coupled & Multivariable Laurent W_n",
            "frontier": "B",
            "wave": 8,
            "epistemic_badge": "Unconditional Lean",
            "plain_english": "Over any perfect rank-1 Henselian valued field of characteristic p, the joint image of any tuple of length-n Witt vectors of multivariable polynomials on an open polydisk is a single exact affine Z/p^nZ-coset (zero carry tracking needed!), and for multivariable Laurent polynomials on any valuation-invariant torus domain it is always a finite union of affine cosets.",
            "math_statement_latex": r"\operatorname{im}_{\wp_n}\!\bigl(W|_{B^\circ(x_0,\rho)}\bigr) = a_0 + V_{\mathrm{coll}}^\perp \subseteq (W_n(L)/\wp_n W_n(L))^m,\quad \operatorname{im}_{\wp_n}(W_{\mathrm{Laur}}|_D) = \bigcup_{k=1}^N (a_k + V_k^\perp).",
            "lean_decls": [
                ("PerfectWittAllLength", "exact_coupled_Wn_image"),
                ("PosHeisLII", "exact_multivar_Wn_polydisk_image"),
                ("W8PerfectRationalWn", "mvLaurent_valuation_domain_finite_union_cosets_Wn"),
                ("W7PerfectGlobal", "exact_multivar_Wn_global_image"),
                ("PerfectWittAllLength", "exact_coupled_Wn_mixed_boolean_iff"),
            ],
            "proof_sketch": "Bypass explicit Witt carry polynomials entirely via subring functoriality of truncated Witt vectors, Smith Normal Form over Z/p^nZ, injective monomial-curve weight scaling to reduce k variables to 1 variable on polydisks, and derivative-free clearing-denominators shifts + finite-index stabilization on Laurent shells.",
            "standalone_why": "Provides a clean, carry-free structural theory of arbitrary-length Artin–Schreier–Witt equations over perfect valued fields, unifying 1-variable polynomials, multivariable polydisks, global L^k, and multivariable Laurent tori across all primes p ≥ 2 and all n ≥ 1.",
            "honest_scope": "100% unconditional in Lean for all primes p ≥ 2, all Witt lengths n ≥ 1, and all dimensions k ≥ 1; Laurent finite-union theorem assumes finite residue Artin–Schreier quotient hFinRes.",
        },
        {
            "scores": {
                "publishability": 24,
                "unconditionality": 20,
                "surprise_sharpness": 20,
                "proof_depth": 14,
                "cross_frontier_impact": 13,
            },
            "title": "Sharp Pure-Rational Zero-Equality IP, Plane-Curve 1-Step W_1 IP, & Exact TP_2 Dichotomy Over Perfect L",
            "short_title": "Minimal Pure-Rational & Plane-Curve IP / TP_2",
            "frontier": "B",
            "wave": 8,
            "epistemic_badge": "Constructive Refutation",
            "plain_english": "While every fixed-denominator rational W_n system is tame (a finite union of affine cosets), allowing a pole to move with a parameter immediately shatters arbitrary finite sets: even the single parameter-free rational atom (x − y)^{-1} ∈ ℘(L), or a single existential quantifier on a nodal curve with one W_1 atom, has the Independence Property (IP) whenever L ≠ ℘(L), and TP_2 holds iff [L : ℘(L)] = ∞.",
            "math_statement_latex": r"\bigl((x-y)^{-1} \in \wp(L)\bigr)\ \text{and}\ \bigl(\exists y,\, y^p - a^{p-1}y = a^{p+1} \land by \in \wp(L)\bigr)\ \text{have }\mathrm{IP} \iff L \neq \wp(L);\quad (xy - d \in \wp(L))\ \text{has }\mathrm{TP}_2 \iff [L:\wp(L)] = \infty.",
            "lean_decls": [
                ("W8PerfectRationalWn", "translation_inv_W1_IP_shattering"),
                ("W8PerfectRationalWn", "pure_rational_1var_W1_IP_no_equality"),
                ("W7PerfectGlobal", "plane_curve_single_W1_IP_shattering"),
                ("W7PerfectGlobal", "minimal_bilinear_W1_IP_shattering"),
                ("W7PerfectGlobal", "minimal_bilinear_W1_TP2_array"),
                ("W7PerfectGlobal", "finite_wp_blocks_bilinear_TP2"),
            ],
            "proof_sketch": "For any subset S ⊆ Fin n, choose exponentially separated valuation scales using a non-Artin–Schreier witness α₀ ∉ ℘(L) and construct explicit parameters whose pairwise differences isolate α₀ precisely on indices in S while pushing all other terms into 𝔪_L ⊆ ℘(L) (for TP_2, use infinitely many F_p-independent non-℘ witnesses, and conversely apply Pigeonhole when [L : ℘(L)] < ∞).",
            "standalone_why": "Pinpoints the exact model-theoretic NIP/IP and NTP_2/TP_2 phase transition in characteristic-p valued fields (complementing Kaplan–Scanlon–Wagner 2011), showing IP arises with zero field-equality atoms and separating F_p((t))^{perf} from Hahn fields via TP_2.",
            "honest_scope": "100% unconditional in Lean for all primes p ≥ 2 over any rank-1 char-p Henselian valued field (perfect or imperfect) with nontrivial valuation.",
        },
        {
            "scores": {
                "publishability": 22,
                "unconditionality": 17,
                "surprise_sharpness": 18,
                "proof_depth": 19,
                "cross_frontier_impact": 14,
            },
            "title": "Exact Dimension-4 Composite-Rank Cohen Engine, E_0/K_1 Inseparability Trap, & Temkin p-Alteration Pushforward",
            "short_title": "d = 4 Composite-Rank Reduction & E_0/K_1 Trap",
            "frontier": "C-Pos",
            "wave": 8,
            "epistemic_badge": "Parametric Lean + Paper",
            "plain_english": "In characteristic p, existential transfer between F_p(t)^h and F_p((t)) is open starting at transcendence degree 4 due to the 60-year Local Uniformization wall. We expose an algebraic inseparability trap in naive composite-rank lifting, bypass it with a diamond-free K_0-algebra Cohen engine that transfers ALL composite-rank 4-folds, prove non-vacuity of the remaining rank-1 wall, and establish an all-dimension Temkin p-alteration pushforward.",
            "math_statement_latex": r"\operatorname{trdeg}_{K_0} F = 4,\ \operatorname{rk}(w_F) \ge 2 \implies F \hookrightarrow_{\mathcal{L}_{\mathrm{val}}(t)} H^*;\quad \text{residual } d=4 \text{ wall} = \{\operatorname{rk}=1,\ \operatorname{rat.rk} \in \{1,2,3\}\text{ non-Abhyankar}\}.",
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
        {
            "scores": {
                "publishability": 22,
                "unconditionality": 20,
                "surprise_sharpness": 18,
                "proof_depth": 17,
                "cross_frontier_impact": 12,
            },
            "title": "Total Collapse of Linear, Frobenius-Moore, & Finite-Layer Separators in Non-APF RCrit p (All Primes p ≥ 2)",
            "short_title": "1-Dim AS Kernel, Theta_Frob & Linear QE in RCrit",
            "frontier": "A",
            "wave": 9,
            "epistemic_badge": "Unconditional Lean",
            "plain_english": "Passing to the perfected non-APF critical Artin–Schreier tower ring RCrit p splits the critical equation z^p − t^{1-1/p}z = 1, yet we prove it kills NOTHING ELSE in R_1/H: the kernel is strictly 1-dimensional (F_p·[1]). Consequently, every finite-layer Phi_N, binary Theta_AS, every degree-p^d irreducible Frobenius-Moore sentence Theta_Frob, AND global linear L_wild quantifier elimination all hold identically in RCrit p and R_1 for every prime p ≥ 2.",
            "math_statement_latex": r"\ker(R_1/H \to \mathrm{RCrit}_p/H) = \mathbb{F}_p \cdot [1] \implies \mathrm{RCrit}_p \models \Phi_N \land \Theta_{\mathrm{AS}} \land \Theta_{\mathrm{Frob}}(f)\ (\forall N \ge 1,\ \forall f\text{ irred.},\ \deg f \ge 2)\ \land\ \mathrm{QE}(\mathcal{L}_{\mathrm{wild}}^{\mathrm{lin}}).",
            "lean_decls": [
                ("W9RCritAcidTest", "rcrit_AS_kernel_iff"),
                ("W9RCritAcidTest", "RCrit_satisfies_PhiN"),
                ("W9RCritAcidTest", "RCrit_satisfies_ThetaAS"),
                ("W9RCritAcidTest", "RCrit_satisfies_ThetaFrob"),
                ("W9RCritAcidTest", "RCrit_Lwild_linear_QE_global"),
            ],
            "proof_sketch": "Establish the all-prime, all-N Pascal cancellation identity asExtIter p K (t^{1/p^N}) * pascalPN p N K = t^{1/p^N}, extract exact dominant Artin–Schreier telescoping rays proving the 1-dim kernel, evaluate an AdjoinRoot(f)-valued ray functional where (1 − ω^{-1})^K ≠ 0 to preserve every irreducible Frobenius-Moore sentence, and push one stage forward to kill the scalar kernel and recover verbatim global linear L_wild QE.",
            "standalone_why": "Demonstrates an extraordinary algebraic rigidity phenomenon in equal-characteristic wild ramification: splitting a critical non-APF Artin–Schreier tower leaves every linear, finite-layer, and irreducible Frobenius-Moore first-order invariant completely intact across all primes.",
            "honest_scope": "100% unconditional in Lean for every prime p ≥ 2, every N ≥ 1, and every irreducible f ∈ F_p[X] of degree ≥ 2; full first-order elementary equivalence RCrit p ≡? R1Quot p remains open (narrowed to nonlinear coupled wild-inertia Sigma_2/Pi_2 pullback).",
        },
        {
            "scores": {
                "publishability": 23,
                "unconditionality": 19,
                "surprise_sharpness": 18,
                "proof_depth": 16,
                "cross_frontier_impact": 12,
            },
            "title": "Kato Logarithmic Refined Swan Conductor Defect-Zero Dichotomy & Hasse–Schmidt ∂^{[p^k]} Verdict",
            "short_title": "Kato rsw Defect Dichotomy & Hasse–Schmidt Verdict",
            "frontier": "C-Neg",
            "wave": 8,
            "epistemic_badge": "Unconditional Lean",
            "plain_english": "Can higher Hasse–Schmidt derivations or Kato's logarithmic refined Swan conductor detect wild valuation defect? We prove both a sharp positive and negative verdict: nonzero logarithmic rsw forces the Artin–Schreier extension to be minimal and completely defectless (either ramified e = p or ferocious f = p), while vanishing identically on every Kuhlmann defect chain — and Hasse–Schmidt derivations vanish identically on ⋂ R^{p^k} while separating Wave 3's finite-level defect triple.",
            "math_statement_latex": r"\mathrm{rsw}_{\log}(a) \neq 0 \implies \text{defectless } (e=p \lor f=p\text{ ferocious});\quad \text{Kuhlmann defect} \implies \mathrm{rsw}_{\log} = 0;\quad \partial^{[p^k]}(x^{p^{k+1}}) = 0.",
            "lean_decls": [
                ("W8Sigma3WildDefect", "kato_log_rsw_nonzero_implies_as_minimal_and_defectless_dichotomy"),
                ("W8Sigma3WildDefect", "kato_log_rsw_vanishes_of_as_reducible"),
                ("W8Sigma3WildDefect", "hs_deriv_pow_prime_iff"),
                ("W8Sigma3WildDefect", "hs_deriv_vanishes_on_pInf_tower"),
                ("W8Sigma3WildDefect", "wave3_defect_triple_laurentSeries_separation"),
            ],
            "proof_sketch": "Formalize iterative Hasse–Schmidt derivations via Lucas's theorem to prove ∂^{[p^k]}(x^p) = (∂^{[p^{k-1}]} x)^p and exact vanishing on p^∞-towers; define Kato's logarithmic rsw via leading pole differential non-vanishing and prove that non-vanishing implies irreducibility with either prime-to-p ramification or inseparable residue jump (zero defect).",
            "standalone_why": "Settles a natural cross-disciplinary question linking Kato's wild ramification theory and Kuhlmann's valuation defect theory: logarithmic rsw is an exact detector of defectlessness, proving that defect extensions live strictly in the rsw-blind kernel.",
            "honest_scope": "100% unconditional in Lean for all primes p ≥ 2; also formally proves via purely_ramified_hs_exponential_blowup that exponential Hasse–Schmidt blowup is neither necessary for defect nor sufficient for residue-field enlargement.",
        },
        {
            "scores": {
                "publishability": 22,
                "unconditionality": 20,
                "surprise_sharpness": 17,
                "proof_depth": 16,
                "cross_frontier_impact": 13,
            },
            "title": "Two-Sided Fixed-(1,1) Σ_3 Saturation Equivalence via Valued-Field Disjoint-Ball Quantifier Compression",
            "short_title": "Disjoint-Ball Compression & Two-Sided Σ_3(1,1)",
            "frontier": "C-Pos",
            "wave": 7,
            "epistemic_badge": "Unconditional Lean",
            "plain_english": "Usually, testing existential-universal-existential (Σ_3) transfer between valued fields requires unboundedly many universal variables because conjunctions grow the quantifier arity. We introduce Valued-Field Disjoint-Ball Quantifier Compression: using disjoint valuation balls, any finite conjunction of ∀_1∃_d formulas packs into a SINGLE ∀_1∃_d formula with zero arity growth — recovering an exact two-sided saturation equivalence at m = 1, d = 1!",
            "math_statement_latex": r"H \equiv_{\exists\forall_1\exists_1}^{\mathcal{L}_{\mathrm{val}}(t)} K \;\Longleftrightarrow\; \exists\,\sigma : K \hookrightarrow H^*,\ \sigma(K) \prec_{\forall_1\exists_1}^{\mathcal{L}_{\mathrm{val}}(t)} H^*\quad (\text{all chars } p \ge 2).",
            "lean_decls": [
                ("W7Sigma3Abhyankar", "forall_exists_conj_compress"),
                ("W7Sigma3Abhyankar", "sigma3_dimOne_equiv_iff_sigma_ae_elem"),
                ("W7Sigma3Abhyankar", "sigma3_fixedM_anyD_equiv_iff_sigma_ae_upward"),
            ],
            "proof_sketch": "Partition the universal variable y across pairwise disjoint valuation neighborhoods of distinct field points (handling characteristic 2 cleanly without dividing by 2) to multiplex finitely many ∀_1∃_d formulas into one formula of identical arity, then run the standard compactness + ω₁-saturation diagram argument.",
            "standalone_why": "A crisp, purely model-theoretic theorem for valued fields of arbitrary characteristic that eliminates arity blowup in fixed-m ∀∃-types and gives an exact two-sided semantic characterization of Σ_3(1,1) elementary equivalence.",
            "honest_scope": "100% unconditional in Lean across all characteristics (including p = 2) for any nontrivial valued fields with an existential embedding.",
        },
        {
            "scores": {
                "publishability": 21,
                "unconditionality": 20,
                "surprise_sharpness": 19,
                "proof_depth": 15,
                "cross_frontier_impact": 12,
            },
            "title": "Unconditional All-Prime FO Separation of Unperfected RCritUnperf p vs. Perfected RCrit p Non-Isomorphism",
            "short_title": "RCritUnperf FO Separation & RCrit ≇ R1",
            "frontier": "A",
            "wave": 8,
            "epistemic_badge": "Unconditional Lean",
            "plain_english": "Two versions of the critical non-APF tower ring behave completely differently: the unperfected direct limit RCritUnperf p is unconditionally separated from R_1 by the simple first-order sentence ∀x ∃y, y^p = x (Frobenius fails at an exact minimal exponent 2p^{K-1} − 1), whereas its perfection RCrit p is NOT isomorphic to R_1 as a ring (realizing a bi-infinite critical chain omitted by R_1) yet embeds existentially closed into the ultrapower R_1^U!",
            "math_statement_latex": r"\mathrm{RCritUnperf}_p \not\equiv_{\mathcal{L}_{\mathrm{ring}}} R_1;\qquad \mathrm{RCrit}_p \not\cong_{\mathrm{ring}} R_1\ \land\ \mathrm{RCrit}_p \preceq_\exists R_1^{\mathcal{U}}\quad (\forall p \ge 2).",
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
        {
            "scores": {
                "publishability": 22,
                "unconditionality": 20,
                "surprise_sharpness": 16,
                "proof_depth": 15,
                "cross_frontier_impact": 13,
            },
            "title": "Exact 3-Way Popescu Néron-Desingularization & Existential Transfer Equivalence",
            "short_title": "3-Way Popescu Existential Equivalence",
            "frontier": "C-Pos",
            "wave": 9,
            "epistemic_badge": "Unconditional Lean",
            "plain_english": "When does F_p(t)^h (or any char-p valued field K_0) embed existentially into a coarsened saturated model H* in the full valuation language L_val(t)? We prove an exact 3-way equivalence: L_val(t)-existential closedness is literally equivalent to pure-ring existential closedness inside the valuation ring O_{H*,w}, and BOTH are equivalent to local factorization of every finitely generated K_0-subalgebra through iterated Laurent series rings IterLaurent K_0 s.",
            "math_statement_latex": r"\bigl(\sigma(K_0) \prec_\exists^{\mathcal{L}_{\mathrm{val}}(t)} H^*\bigr) \;\Longleftrightarrow\; \bigl(K_0 \prec_\exists^{\mathcal{L}_{\mathrm{ring}}} \mathcal{O}_{H^*,w}\bigr) \;\Longleftrightarrow\; \forall A \le_{\mathrm{fg}} \mathcal{O}_{H^*,w},\ A \text{ locally factors through } K_0((T_1))\cdots((T_s)).",
            "lean_decls": [
                ("W9NonBirationalUnwind", "sigma_ec_Lval_iff_ring_ec_iff_local_iterLaurent_factorizable"),
                ("W9NonBirationalUnwind", "nonbirational_cohen_Lval_transfer"),
                ("W9NonBirationalUnwind", "nonbirational_overfield_indSmooth_Lval_transfer"),
            ],
            "proof_sketch": "Combine uniform division-free O_v-definability (eliminating valuation atoms to integral ring equations), Pop largeness of K_0 (specializing IterLaurent K_0 s back to K_0), and the realization of every ring-existential witness in O_{H*,w} as a 0-dimensional specialization when K_0 ≺_∃ O_{H*,w}.",
            "standalone_why": "Provides a clean, exact dictionary between positive-characteristic existential decidability / transfer and Popescu-style local desingularization into iterated Laurent rings, making clear that non-birational smoothing over K_0 is both sufficient and necessary.",
            "honest_scope": "100% unconditional in Lean for all primes p ≥ 2 and all Henselian char-p ground fields K_0 with uniformizer t.",
        },
        {
            "scores": {
                "publishability": 21,
                "unconditionality": 20,
                "surprise_sharpness": 20,
                "proof_depth": 13,
                "cross_frontier_impact": 11,
            },
            "title": "Global Imperfect Odd-p vs. Char-2 Bilinear Hyperquadric Dichotomy & Sharp Moving-Depth Washout",
            "short_title": "Odd-p vs. Char-2 Global Hyperquadric Dichotomy",
            "frontier": "C-Neg",
            "wave": 7,
            "epistemic_badge": "Unconditional Lean",
            "plain_english": "On imperfect F_p((t)), the simple Artin–Schreier triple (X, Y, t X Y) cuts out the non-affine bilinear hyperquadric c = a·b on the open polydisk m_K^2 for every prime p — yet globally on all of K × K, characteristic 2 and odd primes split dramatically! For every odd prime p ≥ 3, c = a·b survives GLOBALLY on K × K, whereas at p = 2 it collapses completely via the explicit witness U = t^{-6}, V = t^{-3} + t^4; and under moving-depth scaling, hyperquadrics survive up to depth p (4 at p = 2) and wash out completely at p + 1 (5 at p = 2).",
            "math_statement_latex": r"\text{Odd } p \ge 3:\ \operatorname{im}_{\wp}(X, Y, tXY)\big|_{K^2} \text{ cuts out } c = ab;\qquad p = 2:\ \text{collapses globally via } (t^{-6},\, t^{-3}+t^4).",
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
        # ======================== TIER A (72–84) ========================
        {
            "scores": {
                "publishability": 21,
                "unconditionality": 19,
                "surprise_sharpness": 15,
                "proof_depth": 18,
                "cross_frontier_impact": 11,
            },
            "title": "Universal k-Variable Tropical Complement & Arbitrary-Degree Residually Smooth Curve Box W_n Engines",
            "short_title": "Tropical Complement & Smooth Curve Box W_n",
            "frontier": "B",
            "wave": 9,
            "epistemic_badge": "Unconditional Lean",
            "plain_english": "Extending 1-variable rational W_n classification to higher dimensions requires two completely general engines: (1) on the open tropical complement of ANY polynomial G in k variables (arbitrary degree, smooth or singular), the joint W_n-image is ALWAYS a finite union of affine Z/p^nZ-cosets (not even needing Henselianity beyond hHensel); and (2) via simplified Newton contraction, the same holds on the ENTIRE integral box O_L^2 \\ {G = 0} for EVERY residually smooth 2-variable curve of arbitrary degree and genus!",
            "math_statement_latex": r"\forall k, n \ge 1,\ G \in L[X_1,\dots,X_k]:\ \operatorname{im}_{\wp_n}(W|_{D_{\mathrm{trop}}(G)})\text{ finite union of cosets};\quad \forall\text{ smooth } G \in \mathcal{O}_L[X,Y]:\ \operatorname{im}_{\wp_n}(W|_{\mathcal{O}_L^2 \setminus V(G)})\text{ finite union of cosets.}",
            "lean_decls": [
                ("W9PerfectWnGlobalBivar", "mvRat_tropical_complement_finite_union_cosets_Wn"),
                ("W9PerfectWnGlobalBivar", "rat2_smooth_integral_box_finite_union_cosets_Wn"),
                ("W9PerfectWnGlobalBivar", "mvLaurent_approx_family_finite_union_cosets_Wn"),
                ("W9PerfectWnGlobalBivar", "hensel_smooth_newton_contraction"),
            ],
            "proof_sketch": "For tropical complements, write G = c·X^q·(1 + Δ) with Δ strictly positive valuation on each monomial-dominance chamber and expand geometric series into Laurent approximants. For smooth curves on O_L^2, cover by finitely many residue polydisks via hFinResidue, straighten smooth points via simplified Newton polynomials Y_M(X, Z) with contraction val(Y_M(x, G(x,y)) − y) ≥ (M+1)ε, and apply the abstract Laurent-approximable family W_n engine.",
            "standalone_why": "Provides reusable multivariate non-Archimedean tropical and Hensel-smooth straightening machinery for arbitrary-length Witt cohomology over perfect valued fields.",
            "honest_scope": "100% unconditional in Lean for all primes p ≥ 2, all n ≥ 1, and arbitrary degree/genus; Theorem 3B uses only hFinRes (no IsHenselianVal), while smooth integral box Theorem 3E uses IsHenselianVal v + hFinResidue.",
        },
        {
            "scores": {
                "publishability": 21,
                "unconditionality": 20,
                "surprise_sharpness": 15,
                "proof_depth": 16,
                "cross_frontier_impact": 12,
            },
            "title": "Uniform All-Prime Division-Free O_v-Definability, Unconditional d = 1 LU Transfer, & Compactness–Krasner Σ_3 Barrier",
            "short_title": "Uniform O_v-Def, d = 1 LU & Krasner Σ_3 Barrier",
            "frontier": "C-Pos",
            "wave": 6,
            "epistemic_badge": "Unconditional Lean",
            "plain_english": "Establishes three foundational positive-track theorems inside Lean: a uniform, division-free, zero-case-split ∃ and ∀ ring definition of the valuation ring O_v across ALL primes p ≥ 2; an unconditional d = 1 Local Uniformization & Pop-largeness existential transfer over imperfect char-p K_0; and the Compactness–Krasner Barrier proving that NO Krasner-open existential formula over a compact quantifier domain can ever separate F_p(t)^h from F_p((t)) at Σ_3.",
            "math_statement_latex": r"\mathcal{O}_v \text{ uniformly }\exists\text{- and }\forall\text{-def. } (\forall p \ge 2);\qquad H \equiv_{\exists\forall_{d=1}}^{\mathcal{L}_{\mathrm{val}}(t)} K;\qquad \text{Krasner-open + compact } \Sigma_3 \text{ transfers unconditionally.}",
            "lean_decls": [
                ("PosLUBarrier", "mem_valRing_iff_exists_and_forall_all_primes"),
                ("PosLUBarrier", "exists_forall_dimOne_transfer_Lval"),
                ("PosLUBarrier", "compact_krasner_exists_forall_exists_transfer"),
                ("PosLUBarrier", "exists_forall_equiv_iff_sigma_ec"),
                ("PosLUBarrier", "finite_cartier_rank_collapses_to_coeffField"),
            ],
            "proof_sketch": "Use ℓ-th powers (ℓ = 3 for p = 2, ℓ = 2 for p > 2) to define O_v without division; formalize Frobenius-linear functionals + bivariate Newton–Hensel lifting to specialize 1-dimensional valuations into K_0((T)) and pull back via Pop largeness; combine the topological tube lemma with density of H in K for the Compactness–Krasner barrier.",
            "standalone_why": "Forms the core Lean formalization backbone for positive-characteristic existential transfer and shows why any future Σ_3 undecidability coding over F_p((t)) MUST escape either compactness or Krasner openness.",
            "honest_scope": "All Lean theorems are 100% unconditional across all primes p ≥ 2; the extension to d = 2, 3 (Abhyankar/Lipman, Cossart–Piltant) is documented in the companion paper synthesis.",
        },
        {
            "scores": {
                "publishability": 20,
                "unconditionality": 20,
                "surprise_sharpness": 17,
                "proof_depth": 15,
                "cross_frontier_impact": 11,
            },
            "title": "Complete Nonstandard Saturated Spine Collapse, Double Annihilator Duality, & Bi-Infinite Critical Chains",
            "short_title": "Ultrapower Spine Collapse & Double Annihilator",
            "frontier": "A",
            "wave": 9,
            "epistemic_badge": "Unconditional Lean",
            "plain_english": "Inside the nonprincipal ultrapowers R_1^U and RCrit^U, the prime standard ideal P_std and the square-zero infinitesimal radical I_∞ satisfy exact Double Annihilator Duality (I_∞ = Ann(P_std) and P_std = Ann(I_∞)), with wild non-tame residue domain R*/P_std. Remarkably, RCrit^U satisfies EVERY postulate of R1SaturatedSpineAxioms, AND both R_1^U/P_std and RCrit^U/P_std contain nonzero Z-indexed bi-infinite critical chains — proving that the ω-type separating RCrit ≇ R_1 completely washes out in ultrapowers!",
            "math_statement_latex": r"\mathrm{RCrit}^{\mathcal{U}}_p \models \mathrm{R1SaturatedSpineAxioms}_p:\ I_\infty = \operatorname{Ann}(P_{\mathrm{std}}),\ P_{\mathrm{std}} = \operatorname{Ann}(I_\infty),\ I_\infty^2 = 0,\ \text{and BOTH } R_1^{\mathcal{U}}/P_{\mathrm{std}},\ \mathrm{RCrit}^{\mathcal{U}}/P_{\mathrm{std}} \text{ have }\mathbb{Z}\text{-chains.}",
            "lean_decls": [
                ("W9RCritAcidTest", "RCritUltra_satisfies_spineAxioms"),
                ("W9RCritAcidTest", "RCritUltra_quot_PStd_has_biInf_critChain"),
                ("W9RCritAcidTest", "R1Ultra_quot_PStd_has_biInf_critChain"),
                ("W8R1NonAPF", "PStdUltra_eq_ann_IInfUltra"),
                ("W7R1Completeness", "R1Ultra_mod_PStd_wild_subcrit"),
            ],
            "proof_sketch": "Construct the nonprincipal ultrapowers via Filter.Germ omegaUltra, prove Principal Annihilator Duality and exact mutual annihilator characterizations by ultraproduct diagonalization, establish wild subcritical non-tameness of RCritUltra / P_std via a 5-line Frobenius-p^{n+1}-lift reduction to RCrit_alpha0_not_split, and build explicit diagonal Z-chains in both coarsened quotients.",
            "standalone_why": "Crystallizes the exact nonstandard model-theoretic anatomy of truncated perfectoid rings and explains rigorously why candidate recursive axiomatization T_{R_1}^{cand} cannot yet distinguish RCrit p from R_1.",
            "honest_scope": "100% unconditional in Lean for all primes p ≥ 2; shows why coarsened-spine axioms alone do not separate RCrit from R_1, isolating coupled nonlinear wild-inertia types in R*/P_std as the exact completeness frontier.",
        },
        {
            "scores": {
                "publishability": 20,
                "unconditionality": 19,
                "surprise_sharpness": 18,
                "proof_depth": 15,
                "cross_frontier_impact": 10,
            },
            "title": "Generalized Mixed-Rank Katz–Gabber (W-Disj) Rigidity, Solvable W_n Towers, vs. Degree-1 Berkovich Cover Counterexample",
            "short_title": "Mixed-Rank (W-Disj) Rigidity vs. Berkovich Break",
            "frontier": "C-Neg",
            "wave": 9,
            "epistemic_badge": "Unconditional Lean",
            "plain_english": "Can a finite disjunction of wildly ramified Artin–Schreier or solvable Witt-tower branches cover a punctured ball without a single branch splitting? For arbitrary mixed-rank additive/Artin–Schreier polynomials and arbitrary-depth solvable W_n towers we prove strict polar rigidity and transfer to H* — YET for rational functions P_i/Q_i, global single-branch section rigidity breaks already at DEGREE 1 across all primes via a Berkovich open cover, while transfer to H* STILL succeeds!",
            "math_statement_latex": r"\text{Poly / Solvable } W_n\text{ tower (W-Disj)} \implies \text{polar rigidity \& } H^*\text{-transfer};\qquad \text{Rational (W-Disj)} \implies H^*\text{-transfer YES, global single-branch rigidity FAILS at deg } 1.",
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
        {
            "scores": {
                "publishability": 21,
                "unconditionality": 17,
                "surprise_sharpness": 17,
                "proof_depth": 15,
                "cross_frontier_impact": 12,
            },
            "title": "Popescu Ind-Smooth Transfer vs. Singular Complete-Intersection Zariski-Density No-Go",
            "short_title": "Ind-Smooth Transfer vs. Singular CI No-Go",
            "frontier": "C-Pos",
            "wave": 8,
            "epistemic_badge": "Parametric Lean + Paper",
            "plain_english": "How much weaker than full birational Local Uniformization can a desingularization hypothesis be and still yield existential transfer? We prove that Popescu ind-smoothness suffices completely (carving out all purely transcendental immediate and defectless separable rank-1 4-folds from the d = 4 wall!), while formally proving why Popescu's ind-Complete-Intersection theorem for char-p algebraic defect fails Pop largeness: X^p − t_0 Y^p = 0 has a singular point at (0,0) yet zero K_0-points in {Y ≠ 0}.",
            "math_statement_latex": r"\text{Ind-smooth } \mathcal{O}_v \implies \mathcal{L}_{\mathrm{val}}(t)\text{-transfer};\qquad X^p - t_0 Y^p = 0\ (t_0 \notin K_0^p) \text{ has } (0,0) \text{ yet zero } K_0\text{-points with } Y \neq 0.",
            "lean_decls": [
                ("W8PopescuSmoothInd", "indSmooth_Lval_transfer"),
                ("W8PopescuSmoothInd", "etale_valWitness_jacobian_unit"),
                ("W8PopescuSmoothInd", "powerSeries_truncation_smooth_clearance"),
                ("W8PopescuSmoothInd", "singular_ci_point_fails_zariski_density"),
            ],
            "proof_sketch": "Eliminate L_val(t) formulas to integral ring systems, verify tame ℓ-th root witnesses are standard étale (Jacobian unit), lift smooth K_0-points via Pop largeness + explicit power-series truncation clearance, and prove directly that t_0 ∉ K_0^p forces Y = 0 on X^p − t_0 Y^p = 0 over K_0.",
            "standalone_why": "Cleanly separates what works (ind-smooth / defectless) from what fails (singular complete intersections / algebraic defect) in the interface between Popescu's theorem and Pop largeness.",
            "honest_scope": "Both the ind-smooth transfer engine and the singular CI no-go are Lean-verified for all primes p ≥ 2 and all d ≥ 1; invoking Popescu arXiv:2507.06743 to instantiate HasIndSmoothCohenApprox on specific defectless extensions is parametric.",
        },
        {
            "scores": {
                "publishability": 21,
                "unconditionality": 19,
                "surprise_sharpness": 14,
                "proof_depth": 18,
                "cross_frontier_impact": 9,
            },
            "title": "Global 2-Variable Elliptic & Singular Cubic Curve All-Length W_n Classifications",
            "short_title": "Global Elliptic & Cubic Curve W_n Theorems",
            "frontier": "B",
            "wave": 9,
            "epistemic_badge": "Unconditional Lean",
            "plain_english": "Moves the Artin–Schreier–Witt classification from affine lines to genuine algebraic curves of genus 0 and 1! For EVERY residually smooth integral 5-coefficient Weierstrass cubic — including char-2 supersingular good-reduction curves Y² + Y = X³ + aX + b, residually smooth char-2 ordinary curves, and odd-p good-reduction elliptic curves — as well as the singular cuspidal cubic Y² = X³ and nodal cubic Y² = X³ + X² in ALL characteristics p ≥ 2, the FULL GLOBAL W_n-image on L² \\ {G = 0} is a finite union of affine Z/p^nZ-cosets.",
            "math_statement_latex": r"\forall p \ge 2,\; n \ge 1,\; G \in \{E_{\mathrm{Weier,smooth}},\ Y^2-X^3,\ Y^2-X^3-X^2\}:\ \operatorname{im}_{\wp_n}(W|_{L^2 \setminus V(G)}) = \bigcup_{k=1}^N (a_k + V_k^\perp).",
            "lean_decls": [
                ("W9PerfectWnGlobalBivar", "rat2_weierstrass_smooth_global_finite_union_cosets_Wn"),
                ("W9PerfectWnGlobalBivar", "rat2_weierstrass_exterior_finite_union_cosets_Wn"),
                ("W9PerfectWnGlobalBivar", "rat2_elliptic_char2_global_finite_union_cosets_Wn"),
                ("W9PerfectWnGlobalBivar", "rat2_elliptic_odd_good_red_global_finite_union_cosets_Wn"),
                ("W9PerfectWnGlobalBivar", "rat2_nodal_cubic_global_finite_union_cosets_Wn"),
                ("W9PerfectWnGlobalBivar", "rat2_cuspidal_cubic_global_finite_union_cosets_Wn"),
            ],
            "proof_sketch": "Cover the exterior of every integral 5-coefficient Weierstrass cubic uniformly via the formal-group infinity chart X = S^{-2}U, Y = S^{-3}U + tropical dominance + Hensel straightening at U = 1; glue with Theorem 3E on O_L^2 (using the resultant identity for odd-p good reduction, ∂_Y ≡ 1 for char-2 supersingular, and explicit blowup Y = XT linearizing the node at (0,0) for the nodal cubic).",
            "standalone_why": "First machine-verified global all-length Artin–Schreier–Witt classification on genus-1 elliptic curves and singular plane cubics over perfect valued fields across every characteristic p ≥ 2.",
            "honest_scope": "100% unconditional in Lean for all p ≥ 2 and all n ≥ 1 under PerfectRing L p, IsHenselianVal v (not even needed for cuspidal cubic), and hFinResidue.",
        },
        {
            "scores": {
                "publishability": 20,
                "unconditionality": 20,
                "surprise_sharpness": 19,
                "proof_depth": 11,
                "cross_frontier_impact": 10,
            },
            "title": "Sharp All-Prime Perfection vs. Imperfect Boundary on a Fixed-Denominator Bad-Reduction Elliptic Family",
            "short_title": "Perfection Boundary on Bad-Reduction Elliptic",
            "frontier": "B",
            "wave": 9,
            "epistemic_badge": "Constructive Refutation",
            "plain_english": "Is perfection genuinely needed for global 2-variable rational W_1 collapse on a fixed curve, or is it just a proof artifact? On the explicit bad-reduction elliptic family G_π(S, U) = S^p(U^p − U) + π^{-2}S^{p+1} − 2π^{-1}S^p + 1, we prove an exact all-prime dichotomy: over ANY perfect valued field (no Henselianity beyond hHensel, no finite residue field!), F(s, u) = (s/π², s^p/G_π) is GLOBALLY W_1-surjective onto (L/℘(L))², whereas over ANY Z-valued imperfect field (like F_p((t))), every target with pole order ≥ 2 forces the second coordinate into O_L + ℘(L)!",
            "math_statement_latex": r"\text{Perfect }(L,v) \implies F(s,u) = \Bigl(\frac{s}{\pi^2},\frac{s^p}{G_\pi(s,u)}\Bigr)\text{ globally }W_1\text{-surjective};\qquad \mathbb{Z}\text{-valued imperfect} \implies \frac{s}{\pi^2} \equiv_\wp a \Rightarrow \frac{s^p}{G_\pi} \in \mathcal{O}_L + \wp(L).",
            "lean_decls": [
                ("W9PerfectWnGlobalBivar", "rat2_bad_red_elliptic_perfection_surjective_W1"),
                ("W9PerfectWnGlobalBivar", "rat2_bad_red_elliptic_imperfect_obstruction"),
            ],
            "proof_sketch": "Use the all-prime identity G_π(s, u)/s^p = (u + s^{-1})^p − (u + s^{-1}) + (s − π)²/(π² s). Over perfect L, iterated p^{-k}-th roots shrink any target ξ₁ − π⁻¹ into valuation > −v(π)/2 so the error lies in m_L ⊆ ℘(L), yielding global surjectivity. Over Z-valued imperfect fields, discreteness of v(s) forces either v(s/π²) ≥ −v(π) or v(2π⁻¹ − s⁻¹) ≥ −v(π), blocking deep poles.",
            "standalone_why": "Delivers a crystal-clear, self-contained 2-variable demonstration that perfection is strictly essential for Artin–Schreier tameness even on a fixed-denominator rational map.",
            "honest_scope": "100% unconditional in Lean for every prime p ≥ 2; minimal hypotheses (no IsHenselianVal v, no hFinRes needed on either side).",
        },
        {
            "scores": {
                "publishability": 20,
                "unconditionality": 19,
                "surprise_sharpness": 16,
                "proof_depth": 15,
                "cross_frontier_impact": 10,
            },
            "title": "Two-Step Non-Model-Completeness Hierarchy & Incompleteness of {Φ_N} ∪ {Θ'_AS} for Th(R_1)",
            "short_title": "Non-Model-Completeness & Phi_N Incompleteness",
            "frontier": "A",
            "wave": 7,
            "epistemic_badge": "Unconditional Lean",
            "plain_english": "Can Th(R_1) be made model-complete by simply adding divisibility and a binary Artin–Schreier predicate? We prove NO in two explicit steps: Th(R_1) is not model-complete in L_ring ∪ {|} for any prime p ≥ 2 (via asExtEmbed), and at p = 2 STILL fails model completeness in L_ring ∪ {|, P_AS} (via moore4ExtEmbed killing Moore-4 while preserving/reflecting every binary AS equation!). Moreover, {Φ_N} ∪ {Θ'_AS} is provably incomplete for Th(R_1), while linear L_wild QE holds unconditionally.",
            "math_statement_latex": r"\mathrm{Th}(R_1) \text{ not MC in } \mathcal{L}_{\mathrm{ring}}\cup\{\mid\}\ (\forall p) \text{ nor } \mathcal{L}_{\mathrm{ring}}\cup\{\mid,P_{\mathrm{AS}}\}\ (p=2);\quad \{\Phi_N\} \cup \{\Theta'_{\mathrm{AS}}\} \not\vdash \Theta_{\mathrm{Moore}_4}.",
            "lean_decls": [
                ("W7R1Completeness", "R1_not_model_complete_Lring"),
                ("W7R1Completeness", "R1_not_model_complete_Lring_div_PAS"),
                ("W7R1Completeness", "PhiN_schema_incomplete_for_R1"),
                ("W7R1Completeness", "R1_Lwild_linear_QE_global"),
            ],
            "proof_sketch": "Exhibit the non-elementary self-embedding asExtEmbed : R1Quot p ↪ R1Quot p preserving | while splitting critical AS, and at p = 2 construct moore4ExtEmbed : R1Quot 2 ↪ RM4Quot preserving and reflecting every binary Artin–Schreier equation across all 6 valuation regimes while killing ThetaMoore4 (and preserving all Phi_N). Pair with B. H. Neumann coset covering for global linear L_wild QE.",
            "standalone_why": "Maps the exact model-completeness obstructions of truncated perfectoid rings, explaining why any complete QE language for R_1 must include unbounded-degree Frobenius-Moore predicates.",
            "honest_scope": "R1_not_model_complete_Lring and R1_Lwild_linear_QE_global are Lean-verified for all primes p ≥ 2; the second step R1_not_model_complete_Lring_div_PAS and PhiN_schema_incomplete_for_R1 are Lean-verified at p = 2 (with all-prime paper generalization via prime-degree Frobenius groups).",
        },
        {
            "scores": {
                "publishability": 19,
                "unconditionality": 19,
                "surprise_sharpness": 15,
                "proof_depth": 15,
                "cross_frontier_impact": 11,
            },
            "title": "Absolute K_0-Unwinding of Kuhlmann Defect, Arbitrary-Depth Étalé AS Towers, & Selective p-Basis Unwinding",
            "short_title": "Absolute K_0-Unwinding & Étalé AS Towers",
            "frontier": "C-Pos",
            "wave": 9,
            "epistemic_badge": "Unconditional Lean",
            "plain_english": "Although relative ind-smoothness over non-defectless V_K fails, breaking out to the regular ground field K_0 works! We prove that finite stages of Kuhlmann's Artin–Schreier defect element z AND its transcendental perturbation u unwind absolutely over K_0 into 1D smooth and 2D standard-étale charts, prove arbitrary-depth étale AS tower unwinding, selective p-basis unwinding of bilinear complete intersections, and simultaneous unwinding of coupled AS chains via single ℘^{k+1}-preimages.",
            "math_statement_latex": r"K_0(\pi_N, z)\text{ 1D smooth},\ K_0(\pi_N, u)\text{ 2D std-étale }(\partial_{\pi_N} H \equiv 1 \bmod \mathfrak{m}_w);\quad \text{étale AS towers \& selective }p\text{-basis CIs unwind over }K_0.",
            "lean_decls": [
                ("W9NonBirationalUnwind", "kuhlmann_finiteStage_z_smooth_param"),
                ("W9NonBirationalUnwind", "kuhlmann_finiteStage_u_etale_jacobian_unit"),
                ("W9NonBirationalUnwind", "nonbirational_as_tower_unwind_Lval_transfer"),
                ("W9NonBirationalUnwind", "selective_pBasis_unwind_bilinear_ci"),
                ("W9NonBirationalUnwind", "as_coupled_chain_cascade_and_preimage_unwind"),
            ],
            "proof_sketch": "Write the finite-stage Kuhlmann defect equations with respect to the uniformizer π_N so ∂_{π_N} H ≡ 1 (mod m_w) becomes a valuation unit; construct constructive multivariate power-series Artin–Schreier roots to iterate étale tower embeddings into IterLaurent K_0 s; and expand selective p-basis coordinates to linearize bilinear complete intersections.",
            "standalone_why": "Provides the first concrete positive families proving that non-birational absolute K_0-unwinding inside (H*, w) genuinely overcomes char-p defect obstructions that stop birational local uniformization.",
            "honest_scope": "100% unconditional in Lean for all primes p ≥ 2, all stages N ≥ 1, and all chain depths k ≥ 0; multi-step coupled Kuhlmann/ferocious towers remain an active Wave 10 target.",
        },
        {
            "scores": {
                "publishability": 19,
                "unconditionality": 20,
                "surprise_sharpness": 16,
                "proof_depth": 16,
                "cross_frontier_impact": 8,
            },
            "title": "Complete Zero-Gap Heisenberg (f_1, f_2, f_3) Dichotomy, Odd-p Quadratic Resonance, & Simultaneous 2-Curve Surjectivity",
            "short_title": "Zero-Gap Heisenberg Dichotomy & 2-Curve Surj.",
            "frontier": "B",
            "wave": 6,
            "epistemic_badge": "Unconditional Lean",
            "plain_english": "For any 2-step non-abelian Heisenberg Artin–Schreier system ℘(z_1) = f_1(x) − α, ℘(z_2) = z_1 f_2(x) + f_3(x) − β on an open ball over a perfect valued field, we close EVERY remaining gap: the β-image is EITHER a single point or ALL of L/℘(L) (with a newly discovered odd-prime quadratic resonance collapse f_2 = 2c(f_1 − α), f_3 = c(f_1 − α)² collapsing via ℘(cz_1²)!), and two simultaneous uncollapsed nonlinear curves surject onto (L/℘(L))² via Bézout + Chord–Newton freezing.",
            "math_statement_latex": r"\forall p \ge 2,\ \forall\text{ uncollapsed } f_1,\ \forall (f_2, f_3, \alpha):\ \operatorname{im}_{\wp}(z_1 f_2 + f_3) \in \bigl\{\{[\beta_0]\},\; L/\wp(L)\bigr\}.",
            "lean_decls": [
                ("PosHeisLII", "heisenberg_general_complete_dichotomy"),
                ("PosHeisLII", "heisenberg_odd_prime_quadratic_resonance_collapse"),
                ("PosHeisLII", "two_simultaneous_nonlinear_curves_general_h_surjective"),
            ],
            "proof_sketch": "Develop the exact m-row Leibniz normal form and quadratic z_1-shift equivalence, peel off collapsed f_2 terms to expose the odd-p quadratic resonance obstruction, and handle all non-resonant cases via exact-shell Chord–Newton Freeze-and-Solve coupled with iterated Bézout perturbations.",
            "standalone_why": "Completely classifies 2-step non-abelian nilpotent Artin–Schreier equations over perfect rank-1 valued fields with zero missing edge cases and uncovers a genuine char-p > 2 quadratic resonance phenomenon.",
            "honest_scope": "100% unconditional in Lean across all primes p ≥ 2, all uncollapsed f_1, arbitrary (f_2, f_3, α), and general nonconstant multipliers h_1, h_2.",
        },
        {
            "scores": {
                "publishability": 20,
                "unconditionality": 20,
                "surprise_sharpness": 15,
                "proof_depth": 15,
                "cross_frontier_impact": 8,
            },
            "title": "Nottingham Automorphism Group G_N ≤ Aut(R_1), Exact Fixed Rings, Sharp k-Fold Density, & 3-Way ∃∀ Separation",
            "short_title": "Nottingham Group G_N & 3-Way R_1 Separation",
            "frontier": "A",
            "wave": 6,
            "epistemic_badge": "Unconditional Lean",
            "plain_english": "Maps the internal symmetry and additive geometry of R_1: computes the exact fixed subrings of the Nottingham automorphism subgroups G_N ≤ Aut(R_1) (R_1^{N(F_p)} = F_p ⊕ ⨁ F_p t^{1-1/p^n}), proves the sharp k-fold Artin–Schreier intersection density threshold r < 1 − V_max and iff spanning law (H_{x_1} ∩ … ∩ H_{x_k}) + H_z = R_1, and constructs a zero-axiom 3-way parameter-free ∃∀ separation of R_1, R_{M4}, and R_Hahn.",
            "math_statement_latex": r"R_1^{N(\mathbb{F}_p)} = \mathbb{F}_p \oplus \bigoplus_{n \ge 1} \mathbb{F}_p t^{1-1/p^n};\qquad \bigl(\bigcap_{i=1}^k H_{x_i}\bigr) + H_z = R_1 \iff z \notin \operatorname{span}_{\mathbb{F}_p}(x_1,\dots,x_k);\qquad R_1 \not\equiv_{\exists\forall} R_{M_4} \not\equiv_{\exists\forall} R_{\mathrm{Hahn}}.",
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
        {
            "scores": {
                "publishability": 19,
                "unconditionality": 17,
                "surprise_sharpness": 16,
                "proof_depth": 15,
                "cross_frontier_impact": 10,
            },
            "title": "Zero-native_decide A_5 Pro-Solvable Galois Transfer & Solvability Boundary of (W-Disj)",
            "short_title": "A_5 Pro-Solvable Transfer & Solvability Boundary",
            "frontier": "C-Neg",
            "wave": 9,
            "epistemic_badge": "Parametric Lean + Paper",
            "plain_english": "Every proper subgroup of the simple group A_5 lies inside one of three maximal subgroups (A_4, D_5, S_3), breaking single-branch section rigidity for non-solvable Galois covers. Yet inside Lean (with zero native_decide!), we prove BOTH the purely structural group theory of A_5 AND the surprising flip side: because the absolute Galois group of F_p((t)) is pro-solvable (via Hilbert's ramification filtration), the 3-branch A_5 cover STILL transfers unconditionally to H*!",
            "math_statement_latex": r"\forall H < A_5,\; H \subseteq M_1 \cup M_2 \cup M_3\ \text{(breaks rigidity)},\ \text{yet}\ \mathrm{ProSolvable}(\mathrm{Gal}(K)) \implies \text{3-branch } A_5\text{ }\forall_1\exists_1\text{-cover transfers to } H^*.",
            "lean_decls": [
                ("W8Sigma3WildDefect", "A5_not_isSolvable"),
                ("W8Sigma3WildDefect", "A5_every_solvable_subgroup_in_three_maximals"),
                ("W9DefectCISeparator", "proSolvable_galois_disj_transfer"),
                ("W9DefectCISeparator", "A5_proSolvable_three_branch_disj_transfer"),
            ],
            "proof_sketch": "Give a purely structural (no brute-force native_decide) Lean proof via Sylow and conjugacy-class analysis that every proper/solvable subgroup of A_5 falls into the 3 maximal subgroups A_4, D_5, S_3; then prove that any finite Galois cover of a pro-solvable field factors into a solvable subgroup, forcing the 3-branch A_5 disjunction to hold automatically.",
            "standalone_why": "Pinpoints solvability as the exact group-theoretic boundary of (W-Disj) section rigidity while showing how pro-solvability of local fields neutralizes non-solvable finite-group obstructions to Σ_3 transfer.",
            "honest_scope": "The A_5 subgroup covering and pro-solvable transfer theorems are 100% Lean-verified with zero native_decide; instantiating IsProSolvableField for F_p((t)) takes Hilbert's ramification tower as an explicit hypothesis (isProSolvableField_of_ramification_tower).",
        },
        {
            "scores": {
                "publishability": 19,
                "unconditionality": 17,
                "surprise_sharpness": 15,
                "proof_depth": 15,
                "cross_frontier_impact": 10,
            },
            "title": "All-Dimension Abhyankar Valuations, Exact ℓ-th Root Witness Preservation, & Cartier-Depth-2 Regime A2 Transfer",
            "short_title": "All-d Abhyankar & Cartier-Depth-2 Transfer",
            "frontier": "C-Pos",
            "wave": 7,
            "epistemic_badge": "Parametric Lean + Paper",
            "plain_english": "For existential transfer in arbitrary transcendence degree d ≥ 1, Abhyankar valuations (those maximizing rational rank + residue transcendence degree) admit local uniformization by Knaf–Kuhlmann (2005). We prove inside Lean that adjoining algebraic ℓ-th root O_v-witnesses preserves the Abhyankar property as an exact iff, eliminate L_val(t) to pure ring systems, and catch a subtle Cartier-depth-2 Regime A2 family in d = p² ≥ 4 that stays Abhyankar and transfers unconditionally!",
            "math_statement_latex": r"\mathrm{IsAbhyankar}(F(\bar w)) \iff \mathrm{IsAbhyankar}(F);\qquad \text{Knaf–Kuhlmann} \implies \text{all-}d\ \mathcal{L}_{\mathrm{val}}(t)\text{-transfer};\qquad \text{Cartier-depth-2 Regime A2} \implies \text{Abhyankar}.",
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
        {
            "scores": {
                "publishability": 18,
                "unconditionality": 20,
                "surprise_sharpness": 16,
                "proof_depth": 12,
                "cross_frontier_impact": 9,
            },
            "title": "Non-Krasner-Open Defect Complete-Intersection Collapse & Exact ∃_2 Canonical Non-℘ Witness Chasm",
            "short_title": "Defect CI Collapse & ∃_2 Canonical Witness Chasm",
            "frontier": "C-Neg",
            "wave": 9,
            "epistemic_badge": "Unconditional Lean",
            "plain_english": "Since singular and ferocious complete intersections violate Krasner openness, they looked like prime candidates to slip past the Compactness–Krasner Σ_3 barrier and separate F_p(t)^h from F_p((t)). We prove they STILL collapse uniformly across H, K_0, and H* (even degenerating ferocious families Z^p + (y−a)^m Z = P(y) for all p ≥ 2, m ≥ 1!), while discovering a sharp ∃_2 chasm: discrete Z-group fields admit a canonical existential witness for c ∉ ℘(K), whereas Kuhlmann p-divisible defect subfields admit NONE.",
            "math_statement_latex": r"\text{Singular \& Ferocious CIs violate Krasner openness yet transfer to }H^*;\quad \mathbb{Z}\text{-group } K \text{ has }\exists_2\text{-witness for } c \notin \wp(K)\ \text{vs. NONE on Kuhlmann defect subfields.}",
            "lean_decls": [
                ("W9DefectCISeparator", "ferocious_ci_non_krasner_open"),
                ("W9DefectCISeparator", "singular_ci_non_krasner_open"),
                ("W9DefectCISeparator", "degenerating_ferocious_ci_stdCoarsen_transfer"),
                ("W9DefectCISeparator", "as_not_mem_wp_iff_canonical_witness"),
                ("W9DefectCISeparator", "kuhlmann_defect_no_canonical_witness"),
            ],
            "proof_sketch": "Construct explicit valuation-dense failure sequences proving non-Krasner-openness of singular/ferocious CIs, yet show their standard-coarsening reductions collapse onto transferable Artin–Schreier / pure-inseparable fibers; for the ∃_2 chasm, prove every c ∉ ℘(K) in a Z-group F_p-residue field reduces to an odd/prime-to-p pole with an exact witness, whereas Kuhlmann p-divisible valuations erase minimal pole orders.",
            "standalone_why": "Demonstrates that breaking Krasner openness alone does not break Σ_3 transfer, and exposes a subtle quantifier-complexity separation (∃_2 canonical witnesses) between Z-valued ambient fields and p-divisible defect subfields.",
            "honest_scope": "100% unconditional in Lean for all primes p ≥ 2 and all degeneration orders m ≥ 1.",
        },
        {
            "scores": {
                "publishability": 18,
                "unconditionality": 19,
                "surprise_sharpness": 15,
                "proof_depth": 14,
                "cross_frontier_impact": 8,
            },
            "title": "Unconditional All-Prime Genus-≥ 1 Artin–Schreier Superelliptic Σ_3(1,2) Solvability & Normic Conic H* vs. K_0((ε)) Contrast",
            "short_title": "Genus-≥ 1 Superelliptic Σ_3(1,2) & Normic Conic",
            "frontier": "C-Neg",
            "wave": 9,
            "epistemic_badge": "Unconditional Lean",
            "plain_english": "At Σ_3(m = 1, d = 2), algebraic curve fibers of higher genus enter the arena. We prove that EVERY genus-≥ 1 Artin–Schreier superelliptic curve x_1^p − x_1 = A x_2^m + B (p ∤ m, m ≥ 2) is unconditionally solvable over every nontrivial char-p Henselian valued field (with exact char-2 binomial correction!), establish a 2-variable smooth curve w-Hensel transfer engine, and uncover a sharp odd-prime normic conic contrast that holds in H* (Z-group) yet FAILS in iterated Laurent series K_0((ε))!",
            "math_statement_latex": r"\forall p \ge 2,\ m \ge 2\ (p \nmid m),\ A,B \in K:\ \exists x_1,x_2,\ x_1^p - x_1 = A x_2^m + B;\qquad \text{normic conic disj. holds in }H^*\text{ yet fails in }K_0((\varepsilon)).",
            "lean_decls": [
                ("W9DefectCISeparator", "as_superelliptic_curve_universal_solvable"),
                ("W9DefectCISeparator", "normic_conic_disj_holds_on_zgroup"),
                ("W9DefectCISeparator", "normic_conic_disj_fails_in_iterated_laurent"),
                ("W9DefectCISeparator", "noncompact_tame_stratified_sigma3_d2_transfer"),
            ],
            "proof_sketch": "For superelliptic curves, rescale x_2 by a high uniformizer power to force A x_2^m + B into m_K or match a shifted p-th power (handling p = 2's binomial coefficient c_{j2} explicitly); for normic conics, compare quadratic residue classes in Z-group vs. Z × Z iterated Laurent value groups.",
            "standalone_why": "Closes a broad genus-≥ 1 family at Σ_3(1,2) and gives a concrete warning that K_0((ε)) does NOT faithfully model every Σ_3(1,2) normic sentence of the saturated model H*.",
            "honest_scope": "100% unconditional in Lean for all primes p ≥ 2 (normic conic contrast for odd primes p ≥ 3), paired with sharp p | m and bounded-x_2 boundary theorems.",
        },
        {
            "scores": {
                "publishability": 17,
                "unconditionality": 20,
                "surprise_sharpness": 16,
                "proof_depth": 13,
                "cross_frontier_impact": 7,
            },
            "title": "Exact k = 3 S_4 Stabilizer Phase Transition & Arbitrary Depth-D UT_{D+1} Nilpotent Tower Decoupling",
            "short_title": "k = 3 S_4 Transition & Depth-D UT_{D+1} Kill",
            "frontier": "C-Neg",
            "wave": 6,
            "epistemic_badge": "Unconditional Lean",
            "plain_english": "Seals the entire non-abelian nilpotent-group undecidability track over F_p((t)): proves an exact k = 3 phase transition where literal Heisenberg stabilizer equality holds for k ≤ 2 and breaks for ALL k ≥ 3 (yet Frobenius-sum laws remain indistinguishable), decouples 5-equation cross-coupled Heisenberg systems over K^{p^{11}}, and generalizes decoupling to ARBITRARY depth-D unipotent towers UT_{D+1} over K^{p^{2D+3}} for all primes p ≥ 2.",
            "math_statement_latex": r"\operatorname{Stab}(R_{\mathrm{Heis}_1}, S_{4,k})\text{ rigid for } k \le 2,\ \text{breaks }\forall k \ge 3;\qquad \forall D \ge 1,\ \mathrm{UT}_{D+1}\text{ decouples on } K^{p^{2D+3}} \setminus \mathcal{O}.",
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
        # ======================== TIER B (60–71) ========================
        {
            "scores": {
                "publishability": 17,
                "unconditionality": 20,
                "surprise_sharpness": 14,
                "proof_depth": 11,
                "cross_frontier_impact": 9,
            },
            "title": "Shift-Orbit acl(∅) = F_p Rigidity, Definable CritStep2Rel Bijection, Σ_1 Split, & Exact Σ_2 Transfer Bridge",
            "short_title": "RCrit acl(∅)=F_p, CritStep2 & Σ_2 Bridge",
            "frontier": "A",
            "wave": 9,
            "epistemic_badge": "Unconditional Lean",
            "plain_english": "Maps the fine structural contrasts and quantifier-transfer funnel between RCrit p and R_1: every non-scalar in RCrit p has an infinite shift orbit so acl_{RCrit p}(∅) = F_p; at p = 2 the pure-ring formula CritStep2Rel defines an exact bijection IsInvPElem 2 ≃ SplitIsInv2 in BOTH rings; t^{1/2} and α_0 already split at Σ_1 inside R_1; and rcritToUltra is Π_1-elementary, transferring ALL Σ_2 upward and reflecting ALL Π_2 downward.",
            "math_statement_latex": r"\operatorname{acl}_{\mathrm{RCrit}_p}(\emptyset) = \mathbb{F}_p;\quad \mathrm{CritStep2Rel} : \mathrm{IsInv2} \xrightarrow{\sim} \mathrm{SplitIsInv2};\quad \mathrm{RCrit}_p \preceq_{\Pi_1} R_1^{\mathcal{U}}\ \text{and}\ \Sigma_2\uparrow / \Pi_2\downarrow.",
            "lean_decls": [
                ("W9RCritAcidTest", "RCrit_no_nonscalar_shift_invariant_finset"),
                ("W9RCritAcidTest", "asExtEmbed_minLayer_strict_growth"),
                ("W9RCritAcidTest", "isInv2Elem_critStep_bijection_R1_and_RCrit"),
                ("W9RCritAcidTest", "R1_t12_vs_alpha0_sigma1_split"),
                ("W9RCritAcidTest", "rcritToUltra_Sigma2_elementary_iff"),
            ],
            "proof_sketch": "Prove exact strict layer growth minLayer(asExtEmbed a) = minLayer(a) + 1 (leading new term at (pr_0 + p − 1)/p^{M+1}) to force infinite shift orbits; prove CritStep2Rel bijectivity via char-2 Frobenius surjectivity; force infinite support e_n = (1/6)(1 − 4^{-(n+1)}) for U^4 = t^{1/2}(1+U); and derive the Σ_2/Π_2 transfer bridge directly from existential closedness.",
            "standalone_why": "Pinpoints the exact algebraic-closure contrast between Aut(R_1) and Aut(RCrit) and narrows Σ_2-elementarity of RCrit p ↪ R1Ultra p to an exact witness-pullback criterion.",
            "honest_scope": "acl(∅) = F_p and the Π_1/Σ_2/Π_2 bridge hold for all primes p ≥ 2; CritStep2Rel bijection and R1_t12_vs_alpha0_sigma1_split are formalized at p = 2.",
        },
        {
            "scores": {
                "publishability": 17,
                "unconditionality": 20,
                "surprise_sharpness": 13,
                "proof_depth": 14,
                "cross_frontier_impact": 7,
            },
            "title": "Exact Coupled Length-2 Artin–Schreier–Witt Image Over Perfect L & B. H. Neumann Abelian Coset Theorem",
            "short_title": "Coupled W_2 Cosets & B. H. Neumann Lemma",
            "frontier": "B",
            "wave": 3,
            "epistemic_badge": "Unconditional Lean",
            "plain_english": "The Wave 3 breakthrough that first broke open length-2 Witt cohomology over perfect rank-1 valued fields: proves the exact Z/p²Z-coset image of coupled W_2 polynomials via Affine-Slope Automatic Demotion, formalizes B. H. Neumann's abelian group coset-covering lemma for mixed positive/negative Boolean combinations, and contrasts with the exact failure over imperfect F_2((t)).",
            "math_statement_latex": r"\operatorname{im}_{\wp_2}(W|_{B^\circ}) = a_0 + V^\perp \subseteq (W_2(L)/\wp_2 W_2(L))^m\ \text{(exact } \mathbb{Z}/p^2\mathbb{Z}\text{-coset)},\quad \text{failing over }\mathbb{F}_2((t)).",
            "lean_decls": [
                ("PerfectWittLengthTwo", "exact_coupled_W2_image"),
                ("PerfectWittLengthTwo", "bh_neumann_abelian_cosets"),
                ("PerfectWittLengthTwo", "exact_coupled_W2_mixed_boolean_iff"),
                ("PerfectWittLengthTwo", "imperfect_F2_W2_not_hit_V_one"),
            ],
            "proof_sketch": "Track the length-2 Witt carry polynomial and prove that whenever the top coordinate collapses on a ball, automatic slope demotion reduces the carry to a linear Z/pZ constraint; pair with B. H. Neumann's covering lemma for finite unions of cosets.",
            "standalone_why": "Launched the entire all-length Witt vector classification program and contributed a clean, standalone Lean formalization of B. H. Neumann's abelian coset-covering theorem reused across Frontiers A and B.",
            "honest_scope": "100% unconditional in Lean for all primes p ≥ 2; subsequently generalized to all lengths n ≥ 1 in Wave 5–9.",
        },
        {
            "scores": {
                "publishability": 17,
                "unconditionality": 20,
                "surprise_sharpness": 12,
                "proof_depth": 14,
                "cross_frontier_impact": 7,
            },
            "title": "Global 2-Variable Polynomial Graphs, Wild Inseparable Lines, & Central / 3-Line Triangle Arrangements (All W_n)",
            "short_title": "Global 2-Var Graphs, Insep. Lines & Arrangements",
            "frontier": "B",
            "wave": 9,
            "epistemic_badge": "Unconditional Lean",
            "plain_english": "Proves complete global L² \\ {G = 0} all-length W_n finite-union-of-cosets classifications for four sweeping 2-variable families WITHOUT needing IsHenselianVal v: arbitrary polynomial graphs Y − P(X), wild purely inseparable curves a Y^{p^k} + b X^{p^k} + c, arbitrary finite central hyperplane arrangements ∏(a_j X + b_j Y), and the non-concurrent 3-line triangle arrangement X·Y·(X + Y − 1).",
            "math_statement_latex": r"\forall p \ge 2,\ n \ge 1,\ G \in \{Y-P(X),\ aY^{p^k}+bX^{p^k}+c,\ \prod(a_j X+b_j Y),\ XY(X+Y-1)\}:\ \operatorname{im}_{\wp_n}(W|_{L^2 \setminus V(G)})\text{ finite union of cosets.}",
            "lean_decls": [
                ("W9PerfectWnGlobalBivar", "rat2_poly_graph_global_finite_union_cosets_Wn"),
                ("W9PerfectWnGlobalBivar", "rat2_wild_inseparable_line_global_finite_union_cosets_Wn"),
                ("W9PerfectWnGlobalBivar", "rat2_central_hyperplane_arr_global_finite_union_cosets_Wn"),
                ("W9PerfectWnGlobalBivar", "rat2_triangle_hyperplane_arr_global_finite_union_cosets_Wn"),
            ],
            "proof_sketch": "Straighten polynomial graphs via Laurent shearing, factor inseparable lines via Frobenius inverse [PerfectRing L p], project central arrangements to 1D projective ratios plus residue balls, and decompose the non-concurrent triangle into 9 normal-crossing valuation strata grouped into 7 charts.",
            "standalone_why": "Demonstrates that non-concurrent intersections and arbitrary wild purely inseparable multiplicities do not break global all-length Artin–Schreier–Witt finiteness over perfect valued fields.",
            "honest_scope": "100% unconditional in Lean for all primes p ≥ 2 and all n ≥ 1; Graphs and Wild Inseparable Lines need only hFinRes, while Central and Triangle Arrangements use hFinResidue (all without IsHenselianVal v).",
        },
        {
            "scores": {
                "publishability": 18,
                "unconditionality": 20,
                "surprise_sharpness": 14,
                "proof_depth": 10,
                "cross_frontier_impact": 7,
            },
            "title": "Exact All-Prime Closed Form for Derivative-Free Moore-Gram Valuation Excess on Kuhlmann Defect",
            "short_title": "Moore-Gram Valuation Excess Closed Form",
            "frontier": "C-Pos",
            "wave": 8,
            "epistemic_badge": "Unconditional Lean",
            "plain_english": "Inspired by Alpöge's determinant methods and dreamer-bee's experiments, we prove the exact all-prime closed form for the derivative-free Moore-Gram Valuation Excess along Kuhlmann's Artin–Schreier defect tower: E_k = (p^{2k} − 1)/(p^{k+1}(p + 1)) and normalized excess μ_m → 1/(p(p² − 1)) (1/6 at p = 2, 1/24 at p = 3) — paired with an honest sharpness theorem proving E_1 = 1 > 0 already occurs on defectless DVR partial sums.",
            "math_statement_latex": r"E_k = \frac{p^{2k}-1}{p^{k+1}(p+1)},\qquad \mu_m = \frac{(p^m-1)(p^{m-1}-1)}{p^{2m}(p^2-1)} \longrightarrow \frac{1}{p(p^2-1)}\quad (\forall p \ge 2).",
            "lean_decls": [
                ("W8PopescuSmoothInd", "kuhlmann_moore_step_excess_closed_form"),
                ("W8PopescuSmoothInd", "kuhlmann_moore_total_excess_and_limit"),
                ("W8PopescuSmoothInd", "moore_excess_pos_on_defectless_partial_sums"),
            ],
            "proof_sketch": "Evaluate exact non-Archimedean valuations of Moore-matrix combinations with strictly decreasing tail valuations, sum the resulting double geometric series in closed form over Q, and exhibit an explicit defectless DVR partial sum with E_1 = 1 > 0.",
            "standalone_why": "Provides an exact, derivative-free characteristic-p quantitative invariant for Artin–Schreier defect approximations together with an immediate calibration showing why asymptotic limit rate (not mere positivity) matters.",
            "honest_scope": "100% unconditional in Lean for all primes p ≥ 2; honestly records that E_1 > 0 does not alone separate defect from defectless partial sums.",
        },
        {
            "scores": {
                "publishability": 18,
                "unconditionality": 20,
                "surprise_sharpness": 15,
                "proof_depth": 10,
                "cross_frontier_impact": 6,
            },
            "title": "Explicit All-Prime IP & TP_2 in R_1 via 3-Parameter Heisenberg Coupling & Depth-3 Washout",
            "short_title": "R_1 Heisenberg IP, TP_2 & Depth-3 Washout",
            "frontier": "A",
            "wave": 4,
            "epistemic_badge": "Constructive Refutation",
            "plain_english": "Establishes that the truncated perfectoid ring R_1 itself is model-theoretically wild: a 3-parameter Heisenberg Artin–Schreier formula already witnesses BOTH the Independence Property (IP) and TP_2 inside R_1 for every prime p ≥ 2, while Nottingham automorphisms destroy all automorphism-invariant monomials and depth-3 Heisenberg valuation filters wash out completely.",
            "math_statement_latex": r"\forall p \ge 2:\ R_1 \text{ has explicit 3-param Heisenberg }\mathrm{IP}\text{ and }\mathrm{TP}_2;\quad \text{no }\mathrm{Aut}(R_1)\text{-invariant monomials, depth-3 washout.}",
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
        {
            "scores": {
                "publishability": 17,
                "unconditionality": 20,
                "surprise_sharpness": 14,
                "proof_depth": 11,
                "cross_frontier_impact": 6,
            },
            "title": "Exact Coupled Polynomial W_1 Affine Image Over Perfect L vs. Imperfect F_3((t)) Quadratic Hypersurface",
            "short_title": "Coupled W_1 Affine Image vs. Imperfect F_3",
            "frontier": "B",
            "wave": 1,
            "epistemic_badge": "Unconditional Lean",
            "plain_english": "The Wave 1 cornerstone of Frontier B: for any tuple of univariate polynomials over a perfect rank-1 Henselian valued field (L, v), the joint Artin–Schreier image on any open ball is a SINGLE exact F_p-affine coset, contrasting sharply with the imperfect field F_3((t)) where (t^{-1}x, t^{-2}x²) already cuts out a curved non-affine quadratic hypersurface!",
            "math_statement_latex": r"\text{Perfect }L:\ \operatorname{im}_{\wp}\bigl((f_1,\dots,f_m)|_{B^\circ}\bigr) = a_0 + V^\perp;\qquad \mathbb{F}_3((t)):\ (t^{-1}x,\, t^{-2}x^2)\text{ is strictly non-affine.}",
            "lean_decls": [
                ("CoupledArtinSchreier", "exact_coupled_AS_image"),
                ("CoupledArtinSchreier", "imperfect_F3_quadratic_coupling"),
                ("CoupledArtinSchreier", "imperfect_F3_non_affine"),
            ],
            "proof_sketch": "Reduce each polynomial via asReduce into prime-to-p degrees, use perfection (p-th root extraction) to decouple independent prime-to-p monomials on open balls by valuation dominance, and contrast directly with the rigid quadratic residue identity over imperfect F_3((t)).",
            "standalone_why": "Cleanly establishes the fundamental perfection-driven affine rigidity principle that scaled across Waves 1–9 all the way to multivariable all-length W_n rational curves.",
            "honest_scope": "100% unconditional in Lean for all primes p ≥ 2 and all tuple sizes m ≥ 1.",
        },
        {
            "scores": {
                "publishability": 18,
                "unconditionality": 19,
                "surprise_sharpness": 14,
                "proof_depth": 11,
                "cross_frontier_impact": 6,
            },
            "title": "Ferocious Coarsening Parity, Derivative Non-Cancellation, REL Counterexample, & Hahn Truncation Invariance",
            "short_title": "Ferocious Coarsening & REL Counterexample",
            "frontier": "C-Pos",
            "wave": 3,
            "epistemic_badge": "Unconditional Lean",
            "plain_english": "Formalizes the standard coarsening of saturated models of F_p((t)) (proving residue field k_w ≅ F_p((t)) and Cartier orthogonality), proves derivative non-cancellation for degree-p ferocious polynomials, exhibits an explicit counterexample to naive REL (Residue Elimination / Lifting) via Frobenius-AS pairs, and proves that passing to a Hahn composite valuation leaves the truncation ring invariant.",
            "math_statement_latex": r"k_{w_{\mathrm{std}}} \cong \mathbb{F}_p((t));\qquad \text{ferocious }\deg p\text{ derivative non-cancellation};\qquad \text{REL fails on Frobenius-AS pair}.",
            "lean_decls": [
                ("FerociousAKE", "stdCoarsenResFieldEquivLaurentSeries"),
                ("FerociousAKE", "ferocious_poly_deriv_noncancellation"),
                ("FerociousAKE", "rel_obstruction_frob_as_pair"),
                ("FerociousAKE", "hahnExtension_truncation_ring_equiv"),
                ("FerociousAKE", "val_cartier_eq_exists_max"),
            ],
            "proof_sketch": "Construct the exact standard coarsening valuation stdCoarsen and ring isomorphism from its residue field to LaurentSeries F_p, prove non-Archimedean Cartier orthogonality, evaluate formal derivatives of ferocious polynomials mod the coarse maximal ideal, and exhibit the explicit REL obstruction.",
            "standalone_why": "Supplies the foundational Lean library for coarsening and Cartier coordinates in characteristic-p valued fields (imported by Waves 6–9) and kills naive REL-based AKE reductions.",
            "honest_scope": "100% unconditional in Lean for all primes p ≥ 2.",
        },
        {
            "scores": {
                "publishability": 17,
                "unconditionality": 20,
                "surprise_sharpness": 14,
                "proof_depth": 10,
                "cross_frontier_impact": 6,
            },
            "title": "Pole-Heisenberg Quotient-Descent Threshold, All-Length 2-Var Surjectivity, & Anisotropic Quadratic Multi-Coset Break",
            "short_title": "Pole-Heisenberg Threshold & Multi-Coset Break",
            "frontier": "B",
            "wave": 8,
            "epistemic_badge": "Unconditional Lean",
            "plain_english": "Charts the sharp intermediate layers of Frontier B's 4-layer hierarchy: a 2-step pole-Heisenberg system on m_L \\ {0} exhibits a sharp threshold at v(α) = 0 breaking descent to (L/℘(L))²; the 3-pole 2-variable map (x^{-1}, y^{-1}, (x − y)^{-1}) is ALREADY all-length W_n-surjective on m_L² \\ {x = y}; and anisotropic quadratic denominators X² + aXY + bY² produce genuine multi-coset finite unions (strictly non-affine yet tame).",
            "math_statement_latex": r"\wp(z_1)=x^{-1}-\alpha,\ z_1 x \equiv_\wp \beta \text{ jumps at } v(\alpha)=0;\quad (x^{-1},y^{-1},(x-y)^{-1})\text{ }W_n\text{-surj. on }\mathfrak{m}_L^2\setminus\Delta.",
            "lean_decls": [
                ("W7PerfectGlobal", "pole_heisenberg_punctured_mL_sharp_threshold"),
                ("W8PerfectRationalWn", "rat2_invX_invY_invXsubY_mL_surjective_Wn"),
                ("W8PerfectRationalWn", "rat2_anisotropic_denom_finite_union_cosets"),
                ("W8PerfectRationalWn", "rat2_X_Y_XdivWpYsubX_surjective"),
            ],
            "proof_sketch": "For pole-Heisenberg, contrast α_1 = 0 vs. α_2 = ℘(π^{-1}) to witness quotient-descent failure without any Hensel-root hypothesis; for (x^{-1}, y^{-1}, (x − y)^{-1}), perform explicit W_n ball perturbations along x − y; for anisotropic quadratics, partition by residual valuation cones.",
            "standalone_why": "Pinpoints the exact boundary between single-coset affineness (Layer 0), multi-coset finite unions (Layer 1), and quotient-descent failure (Layer 2) in characteristic-p Artin–Schreier–Witt theory.",
            "honest_scope": "100% unconditional in Lean for all primes p ≥ 2 (and all Witt lengths n ≥ 1 for rat2_invX_invY_invXsubY_mL_surjective_Wn).",
        },
        {
            "scores": {
                "publishability": 18,
                "unconditionality": 19,
                "surprise_sharpness": 13,
                "proof_depth": 11,
                "cross_frontier_impact": 5,
            },
            "title": "All-Prime Henselian Rank-2 Drinfeld Module Ore Factorization & Reduction to 2-Step Heisenberg",
            "short_title": "Rank-2 Drinfeld Ore Factorization Kill",
            "frontier": "C-Neg",
            "wave": 4,
            "epistemic_badge": "Unconditional Lean",
            "plain_english": "Rank-2 Drinfeld modules were the last pure characteristic-p arithmetic-geometry escape hatch for encoding undecidability into F_p((t)) after Tate curves collapsed. We prove an all-prime Henselian Ore polynomial factorization φ_T = ψ_2 ∘ ψ_1 over K, reducing Drinfeld module image membership EXACTLY to 2-step Heisenberg Artin–Schreier predicates and establishing deep O_K Delta-erasure.",
            "math_statement_latex": r"\phi_T = \psi_2 \circ \psi_1 \text{ in } K\{\tau\}\ \text{(all } p \ge 2\text{)} \implies \bigl(y \in \operatorname{im}(\phi_T) \iff \text{2-step Heisenberg predicate}\bigr).",
            "lean_decls": [
                ("DrinfeldRankTwo", "drinfeld_ore_factorization"),
                ("DrinfeldRankTwo", "drinfeld_mem_range_iff_heisenberg"),
                ("DrinfeldRankTwo", "drinfeld_OK_carlitz_erasure_charTwo"),
                ("DrinfeldRankTwo", "drinfeld_nonsplit_single_slope_rigidity"),
            ],
            "proof_sketch": "Solve the noncommutative twisted-polynomial Riccati equation via Henselian contraction to extract a unique Ore unit factoring φ_T = ψ_2 ∘ ψ_1, match the resulting 2-step linear-Frobenius tower to a Heisenberg predicate, and show Carlitz/O_K slices erase the discriminant Delta.",
            "standalone_why": "An attractive standalone characteristic-p arithmetic theorem showing rank-2 Drinfeld operators over Henselian Laurent fields factor completely in the Ore ring and yield no new definability beyond Heisenberg.",
            "honest_scope": "100% unconditional in Lean for all primes p ≥ 2.",
        },
        {
            "scores": {
                "publishability": 17,
                "unconditionality": 19,
                "surprise_sharpness": 13,
                "proof_depth": 10,
                "cross_frontier_impact": 6,
            },
            "title": "Perfectoid Coarsening Hasse–Arf Floor, 6-Regime R_1 vs. R_Hahn Classification, & Degree-4 Moore F_4-Ray Wall",
            "short_title": "Hasse–Arf Floor & Degree-4 Moore Wall",
            "frontier": "A",
            "wave": 3,
            "epistemic_badge": "Unconditional Lean",
            "plain_english": "Establishes the early Frontier A bedrock: proves the exact Hasse–Arf different floor refuting naive Wild_1 perfectoid bounds, classifies all 6 valuation regimes of coupled Artin–Schreier equations in R_1 vs. R_Hahn, and discovers the degree-4 Moore polynomial F_4-ray obstruction separating R_1 from binary-AS-closed rings.",
            "math_statement_latex": r"v(\mathcal{D}_{\mathrm{AS}}) \ge \text{Hasse–Arf floor};\qquad \text{degree-4 Moore }\mathbb{F}_4\text{-ray obstruction separates } R_1\text{ at } v(c_2) = 1/2.",
            "lean_decls": [
                ("PerfectoidCoarsening", "artin_schreier_different_floor"),
                ("BoundedASOverR1", "moore4_double_critical_separation"),
                ("BoundedASOverR1", "R1_critical_kernel_eq"),
                ("BoundedASOverR1", "nested_heisenberg_deep_separation_F2"),
            ],
            "proof_sketch": "Compute exact different valuations from Artin–Schreier root separations, characterize the critical kernel in R_1, and construct an F_4-valued telescoping ray functional obstructing degree-4 Moore splitting at the critical threshold.",
            "standalone_why": "Seeded the entire Frontier A non-model-completeness and irreducible Frobenius-Moore program (ThetaMoore4 → ThetaFrob).",
            "honest_scope": "100% unconditional in Lean (Hasse–Arf floor and critical kernel for all primes p ≥ 2; explicit degree-4 Moore separation at p = 2, later generalized to all primes and degrees in Wave 9).",
        },
        {
            "scores": {
                "publishability": 16,
                "unconditionality": 20,
                "surprise_sharpness": 12,
                "proof_depth": 11,
                "cross_frontier_impact": 5,
            },
            "title": "Two-Scale Reciprocal-Linear Decoupling Hierarchy (W_1 on K^{p^6}, W_2 on K^{p^{12}}, Heisenberg on K^{p^{10}})",
            "short_title": "Two-Scale Decoupling Hierarchy (W_1, W_2, Heis)",
            "frontier": "C-Neg",
            "wave": 4,
            "epistemic_badge": "Unconditional Lean",
            "plain_english": "Kills the Pheidas/Videla-style moving-multiplier undecidability strategy across length-1 Artin–Schreier, length-2 Witt vectors, scale-locked cones, and 4-equation non-abelian Heisenberg systems over F_p((t)): in every case, two-scale reciprocal-linear perturbations decouple the coupled equations completely on deep Frobenius powers K^{p^6}, K^{p^{10}}, K^{p^{12}} \\ O.",
            "math_statement_latex": r"W_1\text{ on } K^{p^6} \setminus \mathcal{O},\quad \mathrm{Heis}_3\text{ (4-eq) on } K^{p^{10}} \setminus \mathcal{O},\quad W_2\text{ on } K^{p^{12}} \setminus \mathcal{O}:\ \text{full two-scale decoupling \& spoof indistinguishability.}",
            "lean_decls": [
                ("MovingMultiplierAS", "twoscale_reciprocal_linear_decoupling"),
                ("WittLengthTwoAS", "w2_twoscale_bundle_Kp12"),
                ("HeisenbergImperfectAS", "heis_twoscale_4eq_Kp10"),
                ("LockedScaleAS", "spoof4_Ry_exact_collapse"),
            ],
            "proof_sketch": "Introduce an auxiliary two-scale parameter splitting valuation bands cleanly so Henselian m-root absorption absorbs cross-couplings while keeping the spoof exponent intact, yielding unconditional decoupling across all primes p ≥ 2.",
            "standalone_why": "Provides a systematic, uniform no-go engine showing why classical p-power multiplier codings collapse over F_p((t)) across W_1, W_2, and Heisenberg.",
            "honest_scope": "100% unconditional in Lean across all primes p ≥ 2.",
        },
        {
            "scores": {
                "publishability": 16,
                "unconditionality": 20,
                "surprise_sharpness": 12,
                "proof_depth": 10,
                "cross_frontier_impact": 5,
            },
            "title": "Split-Multiplicative Tate Curve p^k-Descent Closure, Char-2 Node Law, & 1-Line All-Prime ∃-Valuation Definition",
            "short_title": "Tate Curve Descent Kill & 1-Line ∃-Val Def",
            "frontier": "C-Neg",
            "wave": 2,
            "epistemic_badge": "Unconditional Lean",
            "plain_english": "Closes the Tate-curve divisibility and p^k-descent undecidability track (Frontiers Neg-B & N2) across all primes — proving Verschiebung surjectivity on formal groups, Q_p characteristic-independence litmus walls, and exact node-chart indistinguishability — paired with dreamer-bee's elegant 1-line all-prime existential definition of the valuation ring: v(x) ≤ 1 ↔ ∃z, z^p − z = t·x^p.",
            "math_statement_latex": r"\text{Tate }p^k\text{-descent indistinguishable on } E_a(\mathbb{F}_p((t)));\qquad v(x) \le 1 \iff \exists z,\ z^p - z = t x^p\ (\forall p \ge 2,\ \text{zero division}).",
            "lean_decls": [
                ("TateDescentN2", "verschiebungCharTwo_surjective"),
                ("TateDescentN2", "divisible_vs_nondivisible_pk_descent_indistinguishable"),
                ("TateCurveDivisibility", "charP_kummer_spoof"),
                ("DreamerW7Theorems", "mem_valRing_iff_exists_wp_t_frob"),
            ],
            "proof_sketch": "Lift formal-group Verschiebung by Henselian iteration in chars 2 and 3, construct all-N Kummer spoofs exploiting torsion-freeness of principal units in char p, and note that v(t x^p) = 1 + p v(x) > 0 iff v(x) ≥ 0 for the 1-line Artin–Schreier valuation definition.",
            "standalone_why": "Closes the elliptic-curve divisibility/descent route to undecidability of F_p((t)) and contributes an exceptionally slick uniform all-prime existential definition of O_K.",
            "honest_scope": "100% unconditional in Lean across all primes p ≥ 2 (with explicit char-2 and char-3 Verschiebung proofs).",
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
            "status_label": "OPEN — Narrowed to d ≥ 4 Rank-1 Defect vs. Unbounded-Pole / Wild-Curve Σ_3",
            "status_summary": "The classic 60-year open problem of Ax–Kochen–Ershov in positive characteristic remains open, but Waves 1–9 sealed every classical undecidability track (Tate curves, Drinfeld modules, W_1/W_2/UT_{D+1} Heisenberg, Kato rsw, non-Krasner-open ferocious/singular CIs, A_5 pro-solvable covers) while pushing positive transfer to all d ≤ 3, all composite-rank 4-folds, all Abhyankar valuations in all d, and all purely transcendental / defectless rank-1 4-folds.",
            "proved_pillars": [
                "Unconditional existential-universal transfer for d = 1 in Lean (and d ≤ 3 via Abhyankar/Lipman + Cossart–Piltant), plus ALL composite-rank 4-folds via diamond-free K_0-algebra Cohen engine (W8Dim4WallReduction).",
                "All-dimension Abhyankar valuation transfer + Popescu ind-smooth transfer carving out purely transcendental & defectless rank-1 4-folds (W7Sigma3Abhyankar, W8PopescuSmoothInd).",
                "Complete kill of all classical undecidability coding tracks: Tate curves, rank-2 Drinfeld modules, W_1/W_2/Heisenberg/UT_{D+1} nilpotent towers, and Compactness–Krasner Σ_3 formulas (Waves 1–6).",
                "Exact 3-way Popescu Néron-Desingularization equivalence + constructive Hahn-series refutation of relative ind-smoothness over non-defectless V_K + absolute K_0-unwinding of Kuhlmann defect & étale AS towers (W9NonBirationalUnwind).",
                "Mixed-rank Katz–Gabber (W-Disj), solvable W_n towers, zero-native_decide A_5 pro-solvable transfer, genus-≥ 1 superelliptic Σ_3(1,2) curves, and defect CI collapse (W8Sigma3WildDefect, W9DefectCISeparator).",
            ],
            "exact_remaining_wall": "Positive side: absolute K_0-unwinding of multi-step coupled algebraic char-p defect (rank-1, rat.rk ∈ {1,2,3}, trdeg ≥ 4) inside (H*, w). Negative side: non-Krasner-open / unbounded-pole Σ_3(1,2) wild-curve or multi-layer nested defect CI coding.",
            "next_levers": [
                "Wave 10 Pod 2 (W10HStarAbsUnwind): absolute K_0-unwinding of multi-step Kuhlmann & ferocious defect towers + Popescu over regular base K_0.",
                "Wave 10 Pod 3 (W10Sigma3CurvesCI): wild ASW/hyperelliptic Σ_3(1,2) curves, moving-pole 2-var (W-Disj), and multi-layer nested defect CIs.",
            ],
        },
        {
            "id": "henselization-equiv",
            "title": "Elementary Equivalence F_p(t)^h ≡? F_p((t))",
            "latex": r"\mathbb{F}_p(t)^h \;\stackrel{?}{\equiv}\; \mathbb{F}_p((t))",
            "status_label": "OPEN — Proved at ∀∃_{d≤3}, All Composite-Rank d=4, All-d Abhyankar & Sealed Σ_3(1,1)",
            "status_summary": "Equivalent to existential closedness of F_p(t)^h in F_p((t)) for Σ_2 and to ∀_1∃_1-elementarity of σ(K) in H* at Σ_3(1,1). Waves 6–9 proved two-sided fixed-(1,1) Σ_3 equivalence via Disjoint-Ball Quantifier Compression, closed d ≤ 3 and composite-rank d = 4, and narrowed Σ_3 obstructions strictly past Krasner-open, solvable, and genus-≥ 1 superelliptic curves.",
            "proved_pillars": [
                "Two-sided fixed-(1,1) Σ_3 saturation equivalence via Valued-Field Disjoint-Ball Quantifier Compression across all characteristics including p = 2 (W7Sigma3Abhyankar).",
                "Uniform all-prime division-free O_v-definability & Compactness–Krasner Σ_3 Barrier (PosLUBarrier).",
                "Exact ∃_2 canonical non-℘ witness dichotomy separating Z-group ambient fields from Kuhlmann p-divisible defect subfields (W9DefectCISeparator).",
                "Sharp normic conic contrast showing K_0((ε)) diverges from H* at Σ_3(1,2) while H* still transfers (W9DefectCISeparator).",
            ],
            "exact_remaining_wall": "Either unwind arbitrary rank-1 char-p algebraic defect over regular K_0 inside (H*, w) (proving ∃∀ transfer for all d ≥ 4), OR exhibit a wild non-superelliptic / nested-CI Σ_3 separator.",
            "next_levers": [
                "Wave 10 Pod 2: generalized selective p-basis unwinding for mixed Cartier/inseparable systems.",
                "Wave 10 Pod 3: internalize Hilbert ramification tower for IsProSolvableField & probe wild ASW / hyperelliptic Σ_3(1,2) fibers.",
            ],
        },
        {
            "id": "perfectoid-tilt-r1",
            "title": "Decidability of Th(F_p((t))^{perf,^}) ≡_T Th(R_1)",
            "latex": r"\mathrm{Th}\!\bigl(\widehat{\mathbb{F}_p((t))^{\mathrm{perf}}}\bigr) \equiv_T \mathrm{Th}(R_1)\ \stackrel{?}{\text{decidable}}",
            "status_label": "OPEN — Narrowed to the Exact Acid Test RCrit p ≡? R1Quot p & Nonlinear Σ_2 Pullback",
            "status_summary": "Via Jahnke–Kartas tilting, deciding the perfectoid field F_p((t))^{perf,^} (and mixed-char Q_p(p^{1/p^∞}), Q_p(ζ_{p^∞})) is Turing-equivalent to deciding the truncated ring R_1 = O/t. Waves 7–9 collapsed all APF towers (R_half ≅ R_1), separated unperfected RCritUnperf p, proved EVERY linear, finite-layer, irreducible Frobenius-Moore, and saturated-spine invariant agrees identically between RCrit p and R_1, and closed global 1-var rational W_n + sweeping 2-var curves over perfect L.",
            "proved_pillars": [
                "APF Truncation-Ring Collapse R_half ≅ R_1 ≅ R(L^{elem-p}) as literal rings (W7R1Completeness).",
                "All-prime FO separation of RCritUnperf p vs. non-isomorphic yet existentially closed perfected RCrit p ⪯_∃ R1Ultra p (W8R1NonAPF).",
                "Exact 1-dim AS kernel, all-N Phi_N, all-prime Theta_AS, all-degree irreducible Theta_Frob, global linear L_wild QE, full R1SaturatedSpineAxioms + Z-chains in RCritUltra, and exact Π_1/Σ_2 transfer bridge (W9RCritAcidTest).",
                "Complete global 1-var general rational all-length W_n classification + universal tropical & Hensel-smooth curve W_n engines + sharp perfection boundary over perfect L (W9PerfectWnGlobalBivar).",
            ],
            "exact_remaining_wall": "The exact acid test RCrit p ≡? R1Quot p (equivalently, nonlinear coupled wild-inertia Σ_2/Π_2 witness pullback across rcritToUltra p : RCrit p ↪ R1Ultra p), plus general arbitrary-singularity 2-var rational W_n over perfect L.",
            "next_levers": [
                "Wave 10 Pod 1 (W10RCritEFGame) + dreamer-bee-w9: finite-tuple EF back-and-forth game between RCritUltra and R1Ultra, p = 2 vs. p ≥ 3 (2/p < 1) gap, and simultaneous two-operator (H_{α_1}, H_{α_2}) / (H_α, H_{F(α)}) coupling.",
                "Wave 10 Pod 4 (W10PerfectBivarGeneral): general singular/bad-reduction 2-var curves, general affine line arrangements, and dropping hFinResidue → hFinRes.",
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
            "status_label": "Acid Test Narrowed to Nonlinear Coupled Wild-Inertia Σ_2/Π_2 Pullback",
            "summary": "Tracks the first-order theory of R_1 = O_{L̂}/(t). After resolving APF tower collapse (R_half ≅ R_1), separating unperfected RCritUnperf p, and proving non-isomorphism RCrit p ≇ R_1, Wave 9 proved that EVERY linear, Frobenius-Moore, finite-layer, and saturated-spine invariant agrees identically between RCrit p and R_1 for all primes p ≥ 2.",
            "key_modules": [
                "PerfectoidCoarsening",
                "BoundedASOverR1",
                "HeisenbergPerfectR1",
                "R1UnitFilterDepth3",
                "R1AntiHahn",
                "W7R1Completeness",
                "W8R1NonAPF",
                "W9RCritAcidTest",
            ],
            "key_breakthroughs": [
                "APF collapse R_half ≅ R_1 ≅ R(L^{elem-p}) literally as rings (W7).",
                "All-prime FO separation of RCritUnperf p via ∀x ∃y, y^p = x vs. non-isomorphic RCrit p ⪯_∃ R1Ultra p (W8).",
                "Exact 1-dim AS kernel, all-N Phi_N, all-prime Theta_AS, all-degree irreducible Theta_Frob, and global linear L_wild QE in RCrit p (W9).",
                "Full R1SaturatedSpineAxioms + Double Annihilator Duality + bi-infinite Z-chains in BOTH RCritUltra/P_std and R1Ultra/P_std (W9).",
                "acl_{RCrit p}(∅) = F_p rigidity, definable CritStep2Rel bijection, and exact Π_1/Σ_2 transfer bridge (W9).",
            ],
            "open_walls": [
                "Does RCrit p ≡ R1Quot p hold in full first-order logic, or does a nonlinear coupled wild-inertia Π_2/Σ_3 sentence separate them?",
                "Can simultaneous two-operator coupling (H_{α_1}, H_{α_2}) or (H_α, H_{F(α)}) or the p ≥ 3 valuation gap 2/p < 1 obstruct 2-tuple EF back-and-forth between RCritUltra and R1Ultra?",
                "What exact nonlinear wild-coupled axioms complete T_{R_1}^{cand}?",
            ],
            "wave10_active": "w9-rcrit-acid-test → W10RCritEFGame.lean + dreamer-bee-w9 → DreamerW9RCritDeep.lean",
        },
        {
            "id": "B",
            "code": "Frontier B",
            "name": "Perfect Valued Fields & Artin–Schreier–Witt W_n Classification",
            "tagline": "Exact affine-coset & finite-union tameness vs. minimal IP / TP_2 boundaries over perfect L",
            "north_star_id": "perfectoid-tilt-r1",
            "status_label": "1-Var Global W_n 100% Closed; Sweeping 2-Var Curves Closed; Arbitrary Singularities Next",
            "summary": "Maps the exact algebraic and model-theoretic geometry of polynomial, Laurent, and rational Artin–Schreier–Witt equations of arbitrary length n ≥ 1 over perfect rank-1 Henselian valued fields (L, v), contrasting fixed-denominator finite-union tameness with sharp moving-pole IP and imperfect obstructions.",
            "key_modules": [
                "CoupledArtinSchreier",
                "PerfectWittLengthTwo",
                "NonlinearHeisenbergL",
                "PerfectWittAllLength",
                "PosHeisLII",
                "W7PerfectGlobal",
                "W8PerfectRationalWn",
                "W9PerfectWnGlobalBivar",
            ],
            "key_breakthroughs": [
                "Carry-free all-length coupled W_n exact affine coset theorem on open polydisks & global L^k (W5–W7).",
                "Zero-gap general Heisenberg (f_1, f_2, f_3) dichotomy + odd-p quadratic resonance (W6).",
                "Exact minimal zero-equality pure-rational IP, plane-curve 1-step W_1 IP, and TP_2 iff [L : ℘(L)] = ∞ (W7–W8).",
                "100% closure of global 1-variable general rational all-length W_n across all p ≥ 2, n ≥ 1, split & non-split denominators (W9).",
                "Universal k-var tropical & 2-var smooth-curve box W_n engines, global elliptic/cubic/arrangement W_n theorems, and sharp perfection boundary on G_π(S, U) (W9).",
            ],
            "open_walls": [
                "Arbitrary fixed-denominator 2-variable polynomials G(X, Y) with general bad-reduction / high-multiplicity singularities (positive-char resolution / toric compactification).",
                "Dropping hFinResidue (finite residue field) to hFinRes (finite k/℘(k)) on non-trivial plane curves.",
                "Exact quantifier-free vs. parameter-varying NIP/IP dichotomy for all lengths W_n.",
            ],
            "wave10_active": "w10-perf-bivar-general → W10PerfectBivarGeneral.lean",
        },
        {
            "id": "C-Pos",
            "code": "Frontier C (Pos)",
            "name": "Local Uniformization, Popescu Desingularization, & Positive Transfer",
            "tagline": "Chipping away at the 60-year d ≥ 4 char-p Local Uniformization wall for F_p(t)^h ≺_∃ F_p((t))",
            "north_star_id": "henselization-equiv",
            "status_label": "Relative Ind-Smoothness Refuted; Absolute K_0-Unwinding Inside (H*, w) Launched",
            "summary": "Attacks existential and Σ_3 transfer from F_p((t)) to F_p(t)^h via valuation theory, Local Uniformization, and Popescu Néron-Desingularization. After sealing d ≤ 3, composite-rank d = 4, all-d Abhyankar, and purely transcendental / defectless rank-1 4-folds, Wave 9 constructively refuted relative ind-smoothness over non-defectless V_K while launching positive absolute K_0-unwinding.",
            "key_modules": [
                "FerociousAKE",
                "PosLUBarrier",
                "W7Sigma3Abhyankar",
                "W8Dim4WallReduction",
                "W8PopescuSmoothInd",
                "W9NonBirationalUnwind",
            ],
            "key_breakthroughs": [
                "Uniform all-prime division-free O_v-definability, d = 1 LU in Lean, and Compactness–Krasner Σ_3 Barrier (W6).",
                "Valued-Field Disjoint-Ball Quantifier Compression recovering two-sided fixed-(1,1) Σ_3 equivalence + all-d Abhyankar transfer (W7).",
                "E_0/K_1 inseparability trap + diamond-free K_0-algebra Cohen engine closing composite-rank d = 4 + Temkin p-alteration pushforward (W8).",
                "Popescu ind-smooth transfer vs. singular CI Zariski-density no-go + exact Moore-Gram excess closed form (W8).",
                "Constructive Hahn-series refutation of relative ind-smoothness + absolute K_0-unwinding of Kuhlmann defect & étale AS towers + 3-way Popescu equivalence (W9).",
            ],
            "open_walls": [
                "Absolute K_0-unwinding of multi-step coupled Kuhlmann and ferocious algebraic defect towers inside (H*, w).",
                "Generalized selective p-basis unwinding for multi-equation Cartier/inseparable systems.",
                "Popescu arXiv:2507.06743 over a regular base K_0 on rank-1 rat.rk ∈ {1,2,3} defect 4-folds.",
            ],
            "wave10_active": "w10-hstar-abs-unwind → W10HStarAbsUnwind.lean",
        },
        {
            "id": "C-Neg",
            "code": "Frontier C (Neg / Σ_3)",
            "name": "Wild Ramification Obstructions, Defect CIs, & Negative Kill Suite",
            "tagline": "Sealing classical undecidability tracks & probing the razor-thin Σ_3(1,2) / wild-defect dual",
            "north_star_id": "th-fp-laurent",
            "status_label": "All Classical Kill Tracks Sealed; Hunting Wild Σ_3(1,2) Curves & Nested Defect CIs",
            "summary": "Systematically tests every plausible undecidability or elementary-inequivalence mechanism over imperfect F_p((t)) — from Tate curves, Drinfeld modules, and arbitrary-depth nilpotent towers to Kato's rsw, Hasse–Schmidt derivations, non-solvable A_5 covers, non-Krasner-open defect CIs, and genus-≥ 1 Σ_3(1,2) curves.",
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
            ],
            "key_breakthroughs": [
                "Complete closure of Tate curve descent, rank-2 Drinfeld modules, W_1/W_2/Heisenberg two-scale decoupling, and depth-D UT_{D+1} towers (W1–W6).",
                "Global odd-p vs. char-2 bilinear hyperquadric dichotomy & sharp moving-depth washout cutoffs (W7).",
                "Kato logarithmic rsw defect-zero dichotomy & Hasse–Schmidt ∂^{[p^k]} verdict (W8).",
                "Mixed-rank Katz–Gabber (W-Disj) rigidity, solvable W_n towers, zero-native_decide A_5 pro-solvable transfer, and degree-1 Berkovich cover counterexample (W8–W9).",
                "Non-Krasner-open defect CI uniform collapse, ∃_2 canonical witness chasm, and genus-≥ 1 superelliptic Σ_3(1,2) universal solvability (W9).",
            ],
            "open_walls": [
                "Wild non-superelliptic ASW and hyperelliptic Σ_3(1,2) curves over K_0((ε)) vs. H*.",
                "Moving-pole 2-variable (W-Disj) and multi-layer nested defect complete intersections.",
                "Internalizing Hilbert's ramification tower in Lean to remove the parametric hypothesis from IsProSolvableField.",
            ],
            "wave10_active": "w10-sig3-curves-and-ci → W10Sigma3CurvesCI.lean",
        },
    ]

    # Attach live module counts & line totals per frontier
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
                "APF collapse R_half ≅ R_1, two-step non-model-completeness & wild R_1^U/P_std spine (W7R1Completeness)",
                "4-layer hierarchy over perfect L, Laurent W_1 finite unions & minimal IP/IP_d/TP_2 (W7PerfectGlobal)",
                "Odd-p vs. char-2 global bilinear hyperquadric dichotomy & sharp moving-depth washout (W7ImperfectBilinear)",
                "Disjoint-Ball Quantifier Compression two-sided Σ_3(1,1) & all-d Abhyankar transfer (W7Sigma3Abhyankar)",
            ],
        ),
        8: (
            "XHigh Rebuild: d = 4 Wall, Kato rsw, Non-APF & Global Rational W_1",
            [
                "E_0/K_1 trap, composite-rank d = 4 Cohen engine, Popescu ind-smooth transfer & Moore-Gram excess (W8Dim4WallReduction, W8PopescuSmoothInd)",
                "Kato log rsw defect dichotomy, Hasse–Schmidt verdict, mixed-rank (W-Disj) & A_5 boundary (W8Sigma3WildDefect)",
                "All-prime FO separation of RCritUnperf p, RCrit ≇ R_1, existential closure & Double Annihilator Spine (W8R1NonAPF)",
                "Global 1-var general rational W_1, all-length Laurent W_n & zero-equality pure-rational IP (W8PerfectRationalWn)",
            ],
        ),
        9: (
            "Non-Birational Refutation, Defect CIs, Acid Test & Global Bivar W_n",
            [
                "Constructive Hahn-series refutation of relative ind-smoothness + absolute K_0-unwinding + 3-way Popescu iff (W9NonBirationalUnwind)",
                "Defect CI collapse, ∃_2 witness chasm, A_5 pro-solvable transfer, rational (W-Disj) & genus-≥ 1 superelliptic curves (W9DefectCISeparator)",
                "Exact 1-dim AS kernel, all-N Phi_N, all-deg Theta_Frob, linear QE & full saturated spine collapse in RCrit p (W9RCritAcidTest)",
                "Complete 1-var global all-length W_n, tropical/Hensel-smooth engines, elliptic/cubic curves & perfection boundary (W9PerfectWnGlobalBivar)",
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
            "id": "kato-rsw-hs-defect-detector",
            "title": "Kato Logarithmic rsw & Hasse–Schmidt ∂^{[p^k]} as Kuhlmann Defect Detectors",
            "frontier": "C-Neg",
            "wave_killed": 8,
            "mechanism": "Nonzero rsw_log forces defectlessness (e = p or ferocious f = p), while vanishing identically on Kuhlmann defect chains; ∂^{[p^k]} vanishes on p^∞-towers.",
            "lean_module": "W8Sigma3WildDefect",
            "lean_witness": "kato_log_rsw_nonzero_implies_as_minimal_and_defectless_dichotomy",
            "why_retired": "Proved logarithmic rsw and standard Hasse–Schmidt derivations are structurally blind to Kuhlmann valuation defect.",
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
            "mechanism": "Constructive trdeg-1 immediate Hahn-series extension K = K_0(ε^{1/p^∞}) ⊂ K(u) admitting zero V_K-homs to any Henselian dense overfield.",
            "lean_module": "W9NonBirationalUnwind",
            "lean_witness": "popescu_relative_indSmooth_refutation",
            "why_retired": "Proved non-birational unwinding inside (H*, w) MUST break out of non-defectless V_K and smooth absolutely over regular K_0.",
        },
        {
            "id": "linear-frob-spine-rcrit-separators",
            "title": "Linear L_wild, Irreducible Frobenius-Moore & Saturated-Spine Separators of RCrit p vs. R_1",
            "frontier": "A",
            "wave_killed": 9,
            "mechanism": "Exact 1-dim AS kernel, AdjoinRoot(f) ray functional, 1-step scalar kill, and full R1SaturatedSpineAxioms + bi-infinite Z-chains in RCritUltra.",
            "lean_module": "W9RCritAcidTest",
            "lean_witness": "RCrit_Lwild_linear_QE_global",
            "why_retired": "Collapsed every linear, finite-layer Phi_N, irreducible degree-p^d Frobenius, and saturated-spine separator across all primes p ≥ 2.",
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
# 5. Main Pipeline
# ---------------------------------------------------------------------------

def infer_w10_meta(mod_id: str) -> dict[str, Any]:
    low = mod_id.lower()
    if "rcrit" in low or "r1" in low:
        frontier = "A"
    elif "perf" in low or "bivar" in low:
        frontier = "B"
    elif "unwind" in low or "hstar" in low:
        frontier = "C-Pos"
    else:
        frontier = "C-Neg"
    return {
        "wave": 10,
        "frontier": frontier,
        "role": "Production",
        "status": "VERIFIED",
        "summary": f"Wave 10 production Lean module ({mod_id}).",
        "probe_dirs": [],
    }


def main() -> None:
    parser = argparse.ArgumentParser(description="Build MVLean Explorer JSON datasets.")
    parser.add_argument(
        "--include-w10",
        action="store_true",
        help="Also index W10*.lean production modules and Wave 10 dreamer scratch modules.",
    )
    args = parser.parse_args()

    # 1. Discover files
    targets: list[tuple[str, str, dict[str, Any]]] = []
    for abs_path in sorted(glob.glob(os.path.join(LD_DIR, "*.lean"))):
        mod_id = os.path.basename(abs_path)[:-5]
        if mod_id.startswith("W10") and not args.include_w10:
            continue
        meta_cfg = MODULE_META.get(mod_id) or infer_w10_meta(mod_id)
        targets.append((mod_id, abs_path, meta_cfg))

    for mod_id, abs_path in DREAMER_SCRATCH_FILES:
        if os.path.isfile(abs_path):
            targets.append((mod_id, abs_path, MODULE_META[mod_id]))

    if args.include_w10:
        extra_scratch = [
            (
                "DreamerW9RCritDeep",
                os.path.join(RESEARCH_ROOT, "Wave9", "dreamer", "DreamerW9RCritDeep.lean"),
                {
                    "wave": 10,
                    "frontier": "A",
                    "role": "Dreamer Scratch",
                    "status": "VERIFIED (scratch)",
                    "summary": "Sideways Lab deep Frontier A algebraic theorems: Pi_2 Escape-Set Criterion, D_4/Q_8/F_8 period-3 identities, and Aut_v(L) rigidity.",
                    "probe_dirs": [],
                },
            )
        ]
        for p in sorted(glob.glob(os.path.join(RESEARCH_ROOT, "Wave10", "dreamer", "*.lean"))):
            mid = os.path.basename(p)[:-5]
            extra_scratch.append(
                (
                    mid,
                    p,
                    {
                        "wave": 10,
                        "frontier": "Cross",
                        "role": "Dreamer Scratch",
                        "status": "VERIFIED (scratch)",
                        "summary": f"Wave 10 dreamer scratch Lean module ({mid}).",
                        "probe_dirs": ["Wave10/dreamer"],
                    },
                )
            )
        for mod_id, abs_path, cfg in extra_scratch:
            if os.path.isfile(abs_path):
                targets.append((mod_id, abs_path, cfg))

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

    # Sort modules cleanly by (wave, role != Production, id)
    modules.sort(key=lambda m: (m["wave"], 0 if m["role"].startswith("Production") else 1, m["id"]))

    # Restrict module imports strictly to indexed module IDs
    indexed_mod_ids = {m["id"] for m in modules}
    for m in modules:
        m["imports"] = [imp for imp in m["imports"] if imp in indexed_mod_ids]

    # 3. Build & strictly validate rankings.json (Top 40)
    raw_ranked = get_ranked_theorems_spec()
    assert len(raw_ranked) == 40, f"Expected 40 ranked theorems, got {len(raw_ranked)}"

    enriched_ranked: list[dict[str, Any]] = []
    for entry in raw_ranked:
        sc = entry["scores"]
        for axis, spec in RUBRIC_SPEC.items():
            val = sc[axis]
            assert 0 <= val <= spec["max"], f"Score out of range for {entry['short_title']} {axis}: {val}"
        total = sum(sc.values())
        if total >= 85:
            tier = "S"
        elif total >= 72:
            tier = "A"
        else:
            assert total >= 60, f"Score below Tier B floor (60): {entry['short_title']} = {total}"
            tier = "B"

        resolved_decls: list[dict[str, Any]] = []
        for mod_id, decl_name in entry["lean_decls"]:
            key = (mod_id, decl_name)
            assert key in decl_index, f"Ranked declaration not found in Lean corpus: {key}"
            d = decl_index[key]
            resolved_decls.append({"module_id": mod_id, "name": decl_name, "line": d["line"]})

        primary = resolved_decls[0]
        primary_decl = decl_index[(primary["module_id"], primary["name"])]
        excerpt = build_excerpt(file_lines_map[primary["module_id"]], primary_decl)

        enriched_ranked.append(
            {
                "rank": 0,  # filled after stable sort
                "tier": tier,
                "score": total,
                "scores": sc,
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

    # Sort descending by (score, publishability, unconditionality, surprise_sharpness)
    enriched_ranked.sort(
        key=lambda r: (
            -r["score"],
            -r["scores"]["publishability"],
            -r["scores"]["unconditionality"],
            -r["scores"]["surprise_sharpness"],
            r["short_title"],
        )
    )
    for idx, r in enumerate(enriched_ranked, 1):
        r["rank"] = idx
        for ref in r["lean_decls"]:
            d = decl_index[(ref["module_id"], ref["name"])]
            d["is_headline"] = True
            if d["ranking_rank"] is None or idx < d["ranking_rank"]:
                d["ranking_rank"] = idx

    # Populate top_decls on each module (ranked decls first, then top headline theorems)
    mod_decls_map: dict[str, list[dict[str, Any]]] = {m["id"]: [] for m in modules}
    for d in all_decls:
        mod_decls_map[d["module_id"]].append(d)

    for m in modules:
        m_decls = mod_decls_map[m["id"]]
        ranked_here = [d for d in m_decls if d["ranking_rank"] is not None]
        ranked_here.sort(key=lambda d: (d["ranking_rank"], d["line"]))
        top_names = [d["name"] for d in ranked_here]
        if len(top_names) < 5:
            # Prefer theorems with docstrings or near end of file (main results)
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

    # 5. Count ALL Python probes across indexed waves
    probe_globs: list[str] = []
    max_wave = max(m["wave"] for m in modules)
    for w in range(1, max_wave + 1):
        w_dir = os.path.join(RESEARCH_ROOT, f"Wave{w}")
        if os.path.isdir(w_dir):
            probe_globs.extend(glob.glob(os.path.join(w_dir, "**", "*.py"), recursive=True))
    python_probes_count = len(sorted(set(probe_globs)))

    # 6. Strip internal helper fields from declarations & modules
    clean_decls = []
    for d in all_decls:
        clean_decls.append(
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
        )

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
        "tier_counts": {
            "S": sum(1 for r in enriched_ranked if r["tier"] == "S"),
            "A": sum(1 for r in enriched_ranked if r["tier"] == "A"),
            "B": sum(1 for r in enriched_ranked if r["tier"] == "B"),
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
        f"(Tier S={rankings_json['tier_counts']['S']}, A={rankings_json['tier_counts']['A']}, B={rankings_json['tier_counts']['B']})\n"
        f"  retired_branches: {len(problem_state['retired_branches'])}"
    )


if __name__ == "__main__":
    main()
