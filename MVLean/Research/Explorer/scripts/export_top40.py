#!/usr/bin/env python3
"""
MVLean Laurent Decidability Research Explorer — V2 3-Lens Top 40 Compendium Exporter.

Reads:
  - MVLean/Research/Explorer/data/rankings.json
  - MVLean/Research/Explorer/data/corpus.json

Generates:
  - MVLean/Research/Explorer/downloads/top40_standalone_theorems.tex  (Overleaf / TeXLive-ready LaTeX)
  - MVLean/Research/Explorer/downloads/top40_standalone_theorems.typ  (Academic Typst source)
  - MVLean/Research/Explorer/downloads/top40_standalone_theorems.pdf  (Compiled via typst)

Run with:
  python3 -W error MVLean/Research/Explorer/scripts/export_top40.py
"""

from __future__ import annotations

import json
import os
import re
import shutil
import subprocess
import sys
from typing import Any

REPO_ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "..", "..", ".."))
EXPLORER_DIR = os.path.join(REPO_ROOT, "MVLean", "Research", "Explorer")
DATA_DIR = os.path.join(EXPLORER_DIR, "data")
DOWNLOADS_DIR = os.path.join(EXPLORER_DIR, "downloads")
TYPST_BIN = shutil.which("typst") or "/opt/homebrew/bin/typst"

FRONTIER_NAMES = {
    "A": "Frontier A (Tilting / R_1)",
    "B": "Frontier B (Perfect L / W_n)",
    "C-Pos": "Frontier C Pos (d >= 4 LU / Unwinding)",
    "C-Neg": "Frontier C Neg (Sigma_3 / Wild Defect)",
}

FRONTIER_NAMES_PRETTY = {
    "A": "Frontier A · Tilting / R₁",
    "B": "Frontier B · Perfect L / Wₙ",
    "C-Pos": "Frontier C Pos · d ≥ 4 LU / Unwinding",
    "C-Neg": "Frontier C Neg · Σ₃ / Wild Defect",
}

BUCKET_TEX_COLORS = {
    1: "BucketOneColor",
    2: "BucketTwoColor",
    3: "BucketThreeColor",
}


# ---------------------------------------------------------------------------
# 1. LaTeX Escaping Helpers (for Overleaf / pdflatex safety)
# ---------------------------------------------------------------------------

UNICODE_TO_TEX_PROSE: dict[str, str] = {
    "≥": r"$\ge$",
    "≤": r"$\le$",
    "≠": r"$\ne$",
    "∈": r"$\in$",
    "∉": r"$\notin$",
    "∅": r"$\emptyset$",
    "∞": r"$\infty$",
    "℘": r"$\wp$",
    "≅": r"$\cong$",
    "≇": r"$\not\cong$",
    "≡": r"$\equiv$",
    "≢": r"$\not\equiv$",
    "⪯": r"$\preceq$",
    "≺": r"$\prec$",
    "◁": r"$\triangleleft$",
    "↪": r"$\hookrightarrow$",
    "→": r"$\to$",
    "↔": r"$\leftrightarrow$",
    "↦": r"$\mapsto$",
    "×": r"$\times$",
    "·": r"$\cdot$",
    "•": r"$\bullet$",
    "∘": r"$\circ$",
    "∂": r"$\partial$",
    "∑": r"$\sum$",
    "∏": r"$\prod$",
    "⋂": r"$\bigcap$",
    "⋃": r"$\bigcup$",
    "⊕": r"$\oplus$",
    "⨁": r"$\bigoplus$",
    "∀": r"$\forall$",
    "∃": r"$\exists$",
    "∧": r"$\land$",
    "∨": r"$\lor$",
    "¬": r"$\neg$",
    "∣": r"$\mid$",
    "∤": r"$\nmid$",
    "≃": r"$\simeq$",
    "α": r"$\alpha$",
    "β": r"$\beta$",
    "γ": r"$\gamma$",
    "δ": r"$\delta$",
    "ε": r"$\varepsilon$",
    "η": r"$\eta$",
    "θ": r"$\theta$",
    "ι": r"$\iota$",
    "π": r"$\pi$",
    "ξ": r"$\xi$",
    "σ": r"$\sigma$",
    "φ": r"$\varphi$",
    "ψ": r"$\psi$",
    "ω": r"$\omega$",
    "μ": r"$\mu$",
    "ρ": r"$\rho$",
    "τ": r"$\tau$",
    "Γ": r"$\Gamma$",
    "Δ": r"$\Delta$",
    "Θ": r"$\Theta$",
    "Φ": r"$\Phi$",
    "Π": r"$\Pi$",
    "Σ": r"$\Sigma$",
    "Ω": r"$\Omega$",
    "ℓ": r"$\ell$",
    "√": r"$\sqrt{}$",
    "∩": r"$\cap$",
    "∪": r"$\cup$",
    "⊆": r"$\subseteq$",
    "§": r"\S{}",
    "𝔪": r"$\mathfrak{m}$",
    "𝒪": r"$\mathcal{O}$",
    "𝔽": r"$\mathbb{F}$",
    "ℤ": r"$\mathbb{Z}$",
    "ℚ": r"$\mathbb{Q}$",
    "ℝ": r"$\mathbb{R}$",
    "ℕ": r"$\mathbb{N}$",
    "⁰": r"$^0$",
    "¹": r"$^1$",
    "²": r"$^2$",
    "³": r"$^3$",
    "⁴": r"$^4$",
    "⁵": r"$^5$",
    "⁶": r"$^6$",
    "ˣ": r"$^\times$",
    "₀": r"$_0$",
    "₁": r"$_1$",
    "₂": r"$_2$",
    "₃": r"$_3$",
    "₄": r"$_4$",
    "₅": r"$_5$",
    "₆": r"$_6$",
    "₇": r"$_7$",
    "₈": r"$_8$",
    "₉": r"$_9$",
    "⁻": r"$^-$",
    "−": r"$-$",
    "–": "--",
    "—": "---",
    "…": r"\ldots{}",
    "é": r"\'e",
    "É": r"\'E",
    "ä": r'\"a',
    "ö": r'\"o',
    "ü": r'\"u',
    "í": r"\'{\i}",
    "ā": r"\={a}",
    "t̄": r"$\bar{t}$",
    "̄": "",
    "̂": "",
}


def tex_escape_prose(text: str) -> str:
    """Escape plain prose with light math/Unicode into safe pdflatex LaTeX."""
    s = (
        text.replace("t\u0304", "TEX_TBAR_TOKEN")
        .replace("G\u0304", "TEX_GBAR_TOKEN")
        .replace("√2", "TEX_SQRT2_TOKEN")
        .replace("√3", "TEX_SQRT3_TOKEN")
    )
    s = s.replace("\\", r"\textbackslash{}")
    for ch, rep in [
        ("{", r"\{"),
        ("}", r"\}"),
        ("#", r"\#"),
        ("%", r"\%"),
        ("&", r"\&"),
        ("_", r"\_"),
        ("^", r"\textasciicircum{}"),
        ("~", r"\textasciitilde{}"),
        ("$", r"\$"),
    ]:
        s = s.replace(ch, rep)
    for uni, rep in UNICODE_TO_TEX_PROSE.items():
        if uni in s:
            s = s.replace(uni, rep)
    s = (
        s.replace("TEX_TBAR_TOKEN", r"$\bar{t}$")
        .replace("TEX_GBAR_TOKEN", r"$\bar{G}$")
        .replace("TEX_SQRT2_TOKEN", r"$\sqrt{2}$")
        .replace("TEX_SQRT3_TOKEN", r"$\sqrt{3}$")
    )
    s = s.replace("$$", "")
    return s


def tex_escape_code_identifier(ident: str) -> str:
    return (
        ident.replace("\\", r"\textbackslash{}")
        .replace("_", r"\_")
        .replace("#", r"\#")
        .replace("$", r"\$")
        .replace("%", r"\%")
        .replace("&", r"\&")
    )


def build_latex_literate_block() -> str:
    """Build lstlistings literate table so every Lean 4 Unicode glyph compiles under pdflatex."""
    mapping = [
        ("∀", r"{$\forall$}1"),
        ("∃", r"{$\exists$}1"),
        ("→", r"{$\to$}1"),
        ("↔", r"{$\leftrightarrow$}1"),
        ("←", r"{$\leftarrow$}1"),
        ("↦", r"{$\mapsto$}1"),
        ("≤", r"{$\le$}1"),
        ("≥", r"{$\ge$}1"),
        ("≠", r"{$\ne$}1"),
        ("¬", r"{$\neg$}1"),
        ("∧", r"{$\land$}1"),
        ("∨", r"{$\lor$}1"),
        ("∈", r"{$\in$}1"),
        ("∉", r"{$\notin$}1"),
        ("⊆", r"{$\subseteq$}1"),
        ("⊂", r"{$\subset$}1"),
        ("◁", r"{$\triangleleft$}1"),
        ("×", r"{$\times$}1"),
        ("∑", r"{$\sum$}1"),
        ("∏", r"{$\prod$}1"),
        ("∣", r"{$\mid$}1"),
        ("∤", r"{$\nmid$}1"),
        ("℘", r"{$\wp$}1"),
        ("≃", r"{$\simeq$}1"),
        ("↪", r"{$\hookrightarrow$}1"),
        ("⧸", r"{$/$}1"),
        ("⟨", r"{$\langle$}1"),
        ("⟩", r"{$\rangle$}1"),
        ("·", r"{$\cdot$}1"),
        ("•", r"{$\bullet$}1"),
        ("∘", r"{$\circ$}1"),
        ("⁻¹", r"{$^{-1}$}2"),
        ("⁻", r"{$^-$}1"),
        ("−", r"{$-$}1"),
        ("–", r"{--}1"),
        ("—", r"{---}1"),
        ("…", r"{$\ldots$}1"),
        ("ℕ", r"{$\mathbb{N}$}1"),
        ("ℤ", r"{$\mathbb{Z}$}1"),
        ("ℚ", r"{$\mathbb{Q}$}1"),
        ("ℝ", r"{$\mathbb{R}$}1"),
        ("𝔽", r"{$\mathbb{F}$}1"),
        ("𝒪", r"{$\mathcal{O}$}1"),
        ("𝔪", r"{$\mathfrak{m}$}1"),
        ("₀", r"{$_0$}1"),
        ("₁", r"{$_1$}1"),
        ("₂", r"{$_2$}1"),
        ("₃", r"{$_3$}1"),
        ("₄", r"{$_4$}1"),
        ("₅", r"{$_5$}1"),
        ("₆", r"{$_6$}1"),
        ("₇", r"{$_7$}1"),
        ("₈", r"{$_8$}1"),
        ("₉", r"{$_9$}1"),
        ("⁰", r"{$^0$}1"),
        ("¹", r"{$^1$}1"),
        ("²", r"{$^2$}1"),
        ("³", r"{$^3$}1"),
        ("⁴", r"{$^4$}1"),
        ("⁵", r"{$^5$}1"),
        ("⁶", r"{$^6$}1"),
        ("α", r"{$\alpha$}1"),
        ("β", r"{$\beta$}1"),
        ("γ", r"{$\gamma$}1"),
        ("δ", r"{$\delta$}1"),
        ("ε", r"{$\varepsilon$}1"),
        ("η", r"{$\eta$}1"),
        ("θ", r"{$\theta$}1"),
        ("ι", r"{$\iota$}1"),
        ("λ", r"{$\lambda$}1"),
        ("μ", r"{$\mu$}1"),
        ("ξ", r"{$\xi$}1"),
        ("π", r"{$\pi$}1"),
        ("ρ", r"{$\rho$}1"),
        ("σ", r"{$\sigma$}1"),
        ("τ", r"{$\tau$}1"),
        ("φ", r"{$\varphi$}1"),
        ("ψ", r"{$\psi$}1"),
        ("ω", r"{$\omega$}1"),
        ("Γ", r"{$\Gamma$}1"),
        ("Δ", r"{$\Delta$}1"),
        ("Θ", r"{$\Theta$}1"),
        ("Φ", r"{$\Phi$}1"),
        ("Π", r"{$\Pi$}1"),
        ("Σ", r"{$\Sigma$}1"),
        ("Ω", r"{$\Omega$}1"),
        ("ℓ", r"{$\ell$}1"),
        ("∂", r"{$\partial$}1"),
        ("∞", r"{$\infty$}1"),
        ("∅", r"{$\emptyset$}1"),
        ("°", r"{$^\circ$}1"),
        ("é", r"{\'e}1"),
        ("É", r"{\'E}1"),
        ("ö", r"{\"o}1"),
        ("í", r"{\'{\i}}1"),
        ("ˣ", r"{$^\times$}1"),
        ("ₐ", r"{$_a$}1"),
        ("∪", r"{$\cup$}1"),
        ("≡", r"{$\equiv$}1"),
        ("≢", r"{$\not\equiv$}1"),
        ("⊨", r"{$\models$}1"),
        ("̄", r"{}0"),
        ("̂", r"{}0"),
    ]
    rows = [f"    {{{k}}}{v}" for k, v in mapping]
    return "  literate=\n" + "\n".join(rows) + ",\n"


def generate_tex(corpus: dict[str, Any], rankings: dict[str, Any]) -> str:
    meta = corpus["meta"]
    ranked = rankings["ranked_theorems"]
    tier_counts = rankings["tier_counts"]
    camp_tier_counts = rankings["campaign_tier_counts"]
    form_tier_counts = rankings["form_tier_counts"]
    bucket_counts = rankings["bucket_counts"]
    vetting_guide = rankings["vetting_guide"]
    lenses = rankings["lenses"]
    waves = meta["waves_included"]
    waves_str = f"Waves {waves[0]}--{waves[-1]}" if waves else "Waves 1--10"

    lines: list[str] = []
    lines.append(r"""\documentclass[10.2pt,letterpaper]{article}
\usepackage[margin=0.72in]{geometry}
\usepackage[utf8]{inputenc}
\usepackage[T1]{fontenc}
\usepackage{lmodern}
\usepackage{amsmath,amssymb,amsthm}
\usepackage{booktabs,longtable,array}
\usepackage{xcolor}
\usepackage{enumitem}
\usepackage{listings}
\usepackage[colorlinks=true,linkcolor=NavyBlue,urlcolor=NavyBlue,citecolor=NavyBlue]{hyperref}

\definecolor{NavyBlue}{HTML}{1E3A5F}
\definecolor{FormViolet}{HTML}{5B21B6}
\definecolor{GoldAccent}{HTML}{9A6B16}
\definecolor{EmeraldAccent}{HTML}{1E6B4B}
\definecolor{SlateAccent}{HTML}{475569}
\definecolor{AmberBorder}{HTML}{B45309}
\definecolor{AmberBg}{HTML}{FFFBEB}
\definecolor{BucketOneColor}{HTML}{166534}
\definecolor{BucketTwoColor}{HTML}{1D4ED8}
\definecolor{BucketThreeColor}{HTML}{9A3412}
\definecolor{SoftBg}{HTML}{F8FAFC}
\definecolor{CodeBg}{HTML}{F1F5F9}
\definecolor{RuleGray}{HTML}{CBD5E1}

\lstset{
  basicstyle=\ttfamily\scriptsize,
  backgroundcolor=\color{CodeBg},
  frame=single,
  rulecolor=\color{RuleGray},
  breaklines=true,
  columns=fullflexible,
  keepspaces=true,
  xleftmargin=4pt,
  xrightmargin=4pt,
  aboveskip=4pt,
  belowskip=4pt,
""" + build_latex_literate_block() + r"""}

\newcommand{\thmcard}[9]{%
  \vspace{0.55em}\noindent
  \fcolorbox{RuleGray}{SoftBg}{%
    \begin{minipage}{\dimexpr\textwidth-2\fboxsep-2\fboxrule\relax}
      \textbf{\large \#{#1} \textbar\ Tier {#2} ({#3}/100) --- {#4}}\\[2pt]
      {\footnotesize\color{SlateAccent}\textbf{#5} \;\textbullet\; Wave {#6} \;\textbullet\; \emph{#7} \;\textbullet\; {#8} \;\textbullet\; \textbf{#9}}
    \end{minipage}%
  }\par\nopagebreak\vspace{0.28em}
}

\title{\textbf{Top 40 3-Lens Ranked Theorems in Positive-Characteristic Laurent Decidability}\\[4pt]
\large Machine-Verified Compendium Across """ + waves_str + r""" (\texttt{MVLean}, V2 Calibration)}
\author{Laurent Decidability Research Program \textbullet\ Independent Verifier Export}
\date{""" + meta["generated_at"][:10] + r"""}

\begin{document}
\maketitle

\begin{abstract}
\noindent This standalone compendium curates and ranks the \textbf{Top 40 de-splintered, literature-calibrated theorem-clusters}
from the \texttt{MVLean} formalization campaign on the first-order theory of $\mathbb{F}_p((t))$,
$\mathbb{F}_p(t)^h \stackrel{?}{\equiv} \mathbb{F}_p((t))$, and the truncated perfectoid ring
$\mathrm{Th}(R_1) \equiv_T \mathrm{Th}(\widehat{\mathbb{F}_p((t))^{\mathrm{perf}}})$.
Across \textbf{""" + f"{meta['total_files']}" + r""" Lean~4.36.0 modules} (""" + f"{meta['prod_files']}" + r""" production + """ + f"{meta['scratch_files']}" + r""" scratch; \textbf{""" + f"{meta['total_lines']:,}" + r""" lines}, \textbf{""" + f"{meta['total_public_decls']:,}" + r""" public declarations}, \textbf{""" + f"{meta['total_theorems_lemmas']:,}" + r""" theorems/lemmas}),
every declaration has been independently audited with \textbf{""" + f"{meta['sorry_count']}" + r""" \texttt{sorry}},
\textbf{""" + f"{meta['custom_axiom_count']}" + r""" custom axioms} (100\% standard Lean axioms \texttt{[propext, Classical.choice, Quot.sound]}),
and \textbf{""" + f"{meta['python_probes_count']}" + r""" computational Python probes} passing under \texttt{python3 -W error}.
Every theorem is scored under \textbf{three orthogonal lenses}---strictly external mathematical publishability (Lens~A),
internal North-Star campaign leverage (Lens~B), and Lean~4 / Mathlib4 formalization engineering weight (Lens~C)---and
classified into a transparent \textbf{3-Bucket Publication \& Domain-Vetting Guide}.
\end{abstract}

\noindent\fcolorbox{AmberBorder}{AmberBg}{%
  \begin{minipage}{\dimexpr\textwidth-2\fboxsep-2\fboxrule\relax}
    \textbf{\color{AmberBorder}Epistemic Calibration \& 3-Bucket Publication / Domain-Vetting Guide}\\[3pt]
    {\small\noindent\emph{""" + tex_escape_prose(vetting_guide["epistemic_note"]) + r"""}}\\[4pt]
    \begin{itemize}[leftmargin=1.2em,itemsep=2pt,topsep=1pt,parsep=0pt]
""")

    for bkey in ("1", "2", "3"):
        b = vetting_guide["buckets"][bkey]
        bcol = BUCKET_TEX_COLORS[int(bkey)]
        bcnt = bucket_counts[bkey]
        lines.append(
            f"      \\item {{\\small\\textbf{{\\color{{{bcol}}}{tex_escape_prose(b['code'])} ({bcnt} theorems) --- "
            f"{tex_escape_prose(b['label'])}:}} {tex_escape_prose(b['guidance'])}}}"
        )

    lines.append(r"""    \end{itemize}
  \end{minipage}%
}\par\vspace{0.6em}

\section*{V2 3-Lens Architecture \& Reformed Lens A Rubric}
\begin{itemize}[leftmargin=1.2em,itemsep=2pt,topsep=2pt]
  \item \textbf{""" + tex_escape_prose(lenses["external"]["label"]) + r""" (Primary Ordering \#1--40):} """ + tex_escape_prose(lenses["external"]["description"]) + r"""
  \item \textbf{""" + tex_escape_prose(lenses["campaign"]["label"]) + r""" (Camp \#1--40):} """ + tex_escape_prose(lenses["campaign"]["description"]) + r"""
  \item \textbf{""" + tex_escape_prose(lenses["formalization"]["label"]) + r""" (Form \#1--40):} """ + tex_escape_prose(lenses["formalization"]["description"]) + r"""
\end{itemize}
\begin{center}
\small
\begin{tabular}{@{}lrl@{}}
\toprule
\textbf{Reformed Lens A Axis} & \textbf{Max} & \textbf{Evaluation Criterion (Zero Internal Campaign Boost)} \\
\midrule
Publishability & 25 & Standalone external interest \& journal fit outside this campaign \\
Originality & 20 & Mathematical originality \& non-folklore novelty (classical theorems cap at 4--8; parametric AG at 10--14) \\
Surprise \& Sharpness & 20 & Unexpected phase transitions, sharp dichotomies, or breaking strong hypotheses (\texttt{hFinResidue}, \texttt{IsHenselianVal}) \\
Unconditionality & 20 & Uniform forensic scale: 20 all-prime minimal; 19 \texttt{hFinRes}/stdCoarsen/$p\ge 3$; 18 \texttt{hFinRes}+Hensel/\texttt{hFinResidue}/$p=2$; 17 \texttt{hFinResidue}+Hensel; 16 parametric \\
Proof Depth & 15 & Mathematical \& formal proof architecture depth (re-weighted to /15; full Lean engineering weight tracked in Lens~C) \\
\bottomrule
\end{tabular}
\end{center}
\noindent\textbf{Lens A Tiers (External):} \textbf{S} (85--100): """ + str(tier_counts["S"]) + r"""; \textbf{A} (72--84): """ + str(tier_counts["A"]) + r"""; \textbf{B} (60--71): """ + str(tier_counts["B"]) + r""".\quad
\textbf{Lens B Tiers (Campaign):} \textbf{S}: """ + str(camp_tier_counts["S"]) + r"""; \textbf{A}: """ + str(camp_tier_counts["A"]) + r"""; \textbf{B}: """ + str(camp_tier_counts["B"]) + r""".\\
\noindent\textbf{Lens C Tiers (Formalization):} \textbf{S}: """ + str(form_tier_counts["S"]) + r"""; \textbf{A}: """ + str(form_tier_counts["A"]) + r"""; \textbf{B}: """ + str(form_tier_counts["B"]) + r""".\quad
\textbf{Vetting Buckets:} B1=""" + str(bucket_counts["1"]) + r""", B2=""" + str(bucket_counts["2"]) + r""", B3=""" + str(bucket_counts["3"]) + r""".

\section*{Top 10 North-Star Campaign Leverage (Lens B Spotlight)}
{\footnotesize
\begin{longtable}{@{}r r r r c c p{3.9cm} p{5.8cm}@{}}
\toprule
\textbf{Camp} & \textbf{Sc} & \textbf{Ext} & \textbf{Form} & \textbf{Bkt} & \textbf{W} & \textbf{Theorem / Cluster} & \textbf{Strategic Campaign Rationale} \\
\midrule
\endhead
\bottomrule
\endfoot
""")

    top10_camp = sorted(ranked, key=lambda r: r["campaign_rank"])[:10]
    for item in top10_camp:
        lines.append(
            f"\\textbf{{\\#{item['campaign_rank']}}} & {item['campaign_score']} & "
            f"\\hyperref[thm:{item['rank']}]{{A\\#{item['rank']}}} & C\\#{item['form_rank']} & B{item['vetting_bucket']} & W{item['wave']} & "
            f"\\hyperref[thm:{item['rank']}]{{{tex_escape_prose(item['short_title'])}}} & "
            f"{tex_escape_prose(item['campaign_rationale'])} \\\\"
        )

    lines.append(r"""\end{longtable}
}

\section*{Top 10 Formalization / Mathlib Milestones (Lens C Spotlight)}
{\footnotesize
\begin{longtable}{@{}r r r r c c p{3.9cm} p{5.8cm}@{}}
\toprule
\textbf{Form} & \textbf{Sc} & \textbf{Ext} & \textbf{Camp} & \textbf{Bkt} & \textbf{W} & \textbf{Theorem / Cluster} & \textbf{Lean 4 / Mathlib4 Engineering Rationale} \\
\midrule
\endhead
\bottomrule
\endfoot
""")

    top10_form = sorted(ranked, key=lambda r: r["form_rank"])[:10]
    for item in top10_form:
        lines.append(
            f"\\textbf{{\\#{item['form_rank']}}} & {item['form_score']} & "
            f"\\hyperref[thm:{item['rank']}]{{A\\#{item['rank']}}} & B\\#{item['campaign_rank']} & B{item['vetting_bucket']} & W{item['wave']} & "
            f"\\hyperref[thm:{item['rank']}]{{{tex_escape_prose(item['short_title'])}}} & "
            f"{tex_escape_prose(item['form_rationale'])} \\\\"
        )

    lines.append(r"""\end{longtable}
}

\section*{3-Lens Master Leaderboard Index (All 40, Ordered by Lens A V2)}
{\scriptsize
\begin{longtable}{@{}r c r r r c l c p{4.2cm} l@{}}
\toprule
\textbf{Ext} & \textbf{T} & \textbf{Sc} & \textbf{Camp (Sc)} & \textbf{Form (Sc)} & \textbf{Bkt} & \textbf{Front.} & \textbf{W} & \textbf{Theorem / Cluster} & \textbf{Primary Lean Module} \\
\midrule
\endhead
\bottomrule
\endfoot
""")

    for item in ranked:
        prim_mod = item["lean_decls"][0]["module_id"]
        lines.append(
            f"{item['rank']} & \\textbf{{{item['tier']}}} & {item['score']} & "
            f"\\#{item['campaign_rank']} ({item['campaign_score']}) & "
            f"\\#{item['form_rank']} ({item['form_score']}) & B{item['vetting_bucket']} & "
            f"{tex_escape_prose(item['frontier'])} & W{item['wave']} & "
            f"\\hyperref[thm:{item['rank']}]{{{tex_escape_prose(item['short_title'])}}} & "
            f"\\texttt{{{tex_escape_code_identifier(prim_mod)}}} \\\\"
        )

    lines.append(r"""\end{longtable}
}
\newpage
""")

    tier_sections = [
        ("S", "Tier S: Landmark Publishable Theorems (Lens A V2: 85--100)"),
        ("A", "Tier A: Major Standalone Theorems (Lens A V2: 72--84)"),
        ("B", "Tier B: Sharp Technical, Boundary, & Classical Formalization Milestones (Lens A V2: 60--71)"),
    ]

    for tier_code, sec_title in tier_sections:
        lines.append(f"\\section{{{sec_title}}}")
        tier_items = [r for r in ranked if r["tier"] == tier_code]
        for item in tier_items:
            sc = item["scores"]
            f_label = FRONTIER_NAMES.get(item["frontier"], item["frontier"])
            b_id = item["vetting_bucket"]
            b_meta = vetting_guide["buckets"][str(b_id)]
            b_col = BUCKET_TEX_COLORS[b_id]
            b_badge = f"\\color{{{b_col}}}{tex_escape_prose(b_meta['code'])}: {tex_escape_prose(b_meta['short_label'])}"
            lens_bc = (
                f"\\textbf{{\\color{{NavyBlue}}Camp \\#{item['campaign_rank']} ({item['campaign_score']})}} "
                f"\\textbar\\ \\textbf{{\\color{{FormViolet}}Form \\#{item['form_rank']} ({item['form_score']})}}"
            )
            lines.append(f"\\phantomsection\\label{{thm:{item['rank']}}}")
            lines.append(
                f"\\thmcard{{{item['rank']}}}{{{item['tier']}}}{{{item['score']}}}"
                f"{{{tex_escape_prose(item['title'])}}}"
                f"{{{tex_escape_prose(f_label)}}}{{{item['wave']}}}{{{tex_escape_prose(item['epistemic_badge'])}}}"
                f"{{{lens_bc}}}{{{b_badge}}}"
            )
            lines.append(
                f"{{\\footnotesize\\noindent\\textbf{{Lens A V2 Rubric ({item['score']}/100):}} "
                f"Publishability {sc['publishability']}/25 \\textbar\\ "
                f"Originality {sc['originality']}/20 \\textbar\\ "
                f"Surprise {sc['surprise_sharpness']}/20 \\textbar\\ "
                f"Unconditionality {sc['unconditionality']}/20 \\textbar\\ "
                f"Proof Depth {sc['proof_depth']}/15.}}\\par\\vspace{{2pt}}"
            )
            lines.append("\\[")
            tex_math = (
                item["math_statement_latex"]
                .replace("–", "--")
                .replace("—", "---")
                .replace("é", r"\'e")
                .replace("·", r"\cdot ")
            )
            lines.append(tex_math)
            lines.append("\\]")
            lines.append(
                f"\\noindent\\textbf{{Plain-English Statement.}} {tex_escape_prose(item['plain_english'])}\\par\\vspace{{2.5pt}}"
            )
            lines.append(
                f"\\noindent\\textbf{{Why It Matters Independently.}} {tex_escape_prose(item['standalone_why'])}\\par\\vspace{{2.5pt}}"
            )
            lines.append(
                f"\\noindent\\textbf{{North-Star Campaign Leverage (Lens B \\#{item['campaign_rank']}, {item['campaign_score']}/100).}} "
                f"{tex_escape_prose(item['campaign_rationale'])}\\par\\vspace{{2.5pt}}"
            )
            lines.append(
                f"\\noindent\\textbf{{\\color{{FormViolet}}Formalization / Mathlib Milestone (Lens C \\#{item['form_rank']}, {item['form_score']}/100).}} "
                f"{tex_escape_prose(item['form_rationale'])}\\par\\vspace{{2.5pt}}"
            )
            lines.append(
                f"\\noindent\\textbf{{Proof Sketch.}} {tex_escape_prose(item['proof_sketch'])}\\par\\vspace{{2.5pt}}"
            )
            lines.append(
                f"\\noindent\\textbf{{Honest Scope \\& Boundaries.}} {tex_escape_prose(item['honest_scope'])}\\par\\vspace{{2.5pt}}"
            )
            lines.append(
                f"\\noindent\\textbf{{\\color{{{b_col}}}Publication \\& Domain-Vetting Note ({tex_escape_prose(b_meta['code'])}).}} "
                f"{tex_escape_prose(item['vetting_note'])}\\par\\vspace{{2.5pt}}"
            )
            if item["literature_calibration"].strip():
                lines.append(
                    f"\\noindent\\textbf{{Literature Calibration.}} "
                    f"{tex_escape_prose(item['literature_calibration'])}\\par\\vspace{{2.5pt}}"
                )
            decl_refs = ", ".join(
                f"\\texttt{{{tex_escape_code_identifier(d['module_id'])}.{tex_escape_code_identifier(d['name'])}}} (L{d['line']})"
                for d in item["lean_decls"]
            )
            lines.append(f"\\noindent\\textbf{{Verified Lean~4 Declarations:}} {decl_refs}.\\par")
            excerpt_lines = item["lean_excerpt"].splitlines()[:18]
            excerpt_str = "\n".join(excerpt_lines)
            if len(item["lean_excerpt"].splitlines()) > 18:
                excerpt_str += "\n    -- ..."
            lines.append("\\begin{lstlisting}")
            lines.append(excerpt_str)
            lines.append("\\end{lstlisting}")
            lines.append("")

    lines.append(r"\end{document}")
    return "\n".join(lines) + "\n"


# ---------------------------------------------------------------------------
# 2. Lossless LaTeX-to-Typst Math Converter (for zero-warning Typst PDF)
# ---------------------------------------------------------------------------

def _read_brace_group(s: str, pos: int) -> tuple[str, int]:
    """Read `{...}` starting at `pos` (where `s[pos] == '{'`), returning `(inner, next_pos)`."""
    assert pos < len(s) and s[pos] == "{", f"Expected '{{' at pos {pos} in {s!r}"
    depth = 0
    start = pos + 1
    i = pos
    while i < len(s):
        if s[i] == "{" and (i == 0 or s[i - 1] != "\\"):
            depth += 1
        elif s[i] == "}" and (i == 0 or s[i - 1] != "\\"):
            depth -= 1
            if depth == 0:
                return s[start:i], i + 1
        i += 1
    raise ValueError(f"Unbalanced brace in LaTeX: {s!r}")


def _typst_escape_str(txt: str) -> str:
    return txt.replace("\\", "\\\\").replace('"', '\\"')


def _convert_text_arg(inner: str) -> str:
    cleaned = inner.replace(r"\&", "&").replace(r"\%", "%").replace(r"\_", "_")
    return f'"{_typst_escape_str(cleaned)}"'


def latex_to_typst_math(latex: str) -> str:
    """Convert KaTeX/LaTeX math expressions used in rankings.json into crisp native Typst math."""
    s = latex.strip()
    out: list[str] = []
    i = 0
    n = len(s)

    special_prefixes = [
        (r"\not\equiv", "equiv.not"),
        (r"\not\cong", "tilde.equiv.not"),
        (r"\not\vdash", "tack.r.not"),
        (r"\bigl(", "("),
        (r"\bigr)", ")"),
        (r"\Bigl(", "("),
        (r"\Bigr)", ")"),
        (r"\bigl\{", "{"),
        (r"\bigr\}", "}"),
        (r"\big|", "|"),
        (r"\Big|", "|"),
        (r"\{", "{"),
        (r"\}", "}"),
        (r"\&", '"&"'),
        (r"\;", " "),
        (r"\,", " "),
        (r"\!", ""),
        (r"\ ", " "),
    ]

    cmd_map = {
        "forall": "forall",
        "exists": "exists",
        "nexists": "exists.not",
        "ge": ">=",
        "le": "<=",
        "neq": "!=",
        "ne": "!=",
        "in": "in",
        "notin": "in.not",
        "subset": "subset",
        "subseteq": "subset.eq",
        "setminus": "without",
        "bigcup": "union.big",
        "bigcap": "inter.big",
        "bigvee": "or.big",
        "bigwedge": "and.big",
        "cup": "union",
        "cap": "inter",
        "bigoplus": "plus.o.big",
        "oplus": "plus.o",
        "prod": "product",
        "sum": "sum",
        "times": "times",
        "cdot": "dot.c",
        "cdots": "dots.c",
        "dots": "dots",
        "implies": "==>",
        "iff": "<==>",
        "Longleftrightarrow": "<==>",
        "longrightarrow": "-->",
        "Rightarrow": "=>",
        "to": "->",
        "hookrightarrow": "arrow.r.hook",
        "cong": "tilde.equiv",
        "equiv": "equiv",
        "sim": "tilde.op",
        "prec": "prec",
        "preceq": "prec.eq",
        "triangleleft": "triangle.l",
        "models": "models",
        "land": "and",
        "lor": "or",
        "mid": "bar.v",
        "nmid": "divides.not",
        "perp": "perp",
        "emptyset": "emptyset",
        "infty": "oo",
        "partial": "partial",
        "wp": "℘",
        "circ": "circle.small",
        "uparrow": "arrow.t",
        "downarrow": "arrow.b",
        "quad": "quad",
        "qquad": "wide",
        "varepsilon": "epsilon.alt",
        "varphi": "phi.alt",
        "alpha": "alpha",
        "beta": "beta",
        "gamma": "gamma",
        "delta": "delta",
        "theta": "theta",
        "pi": "pi",
        "rho": "rho",
        "sigma": "sigma",
        "tau": "tau",
        "phi": "phi",
        "psi": "psi",
        "omega": "omega",
        "mu": "mu",
        "ell": "ell",
        "Gamma": "Gamma",
        "Delta": "Delta",
        "Phi": "Phi",
        "Theta": "Theta",
        "Sigma": "Sigma",
        "Pi": "Pi",
        "Omega": "Omega",
        "ker": "ker",
        "deg": "deg",
        "det": "det",
        "gcd": "gcd",
        "log": "log",
        "bmod": 'op("mod")',
    }

    while i < n:
        matched_spec = False
        for pref, rep in special_prefixes:
            if s.startswith(pref, i):
                out.append(rep)
                i += len(pref)
                matched_spec = True
                break
        if matched_spec:
            continue

        ch = s[i]
        if ch == "\\":
            m = re.match(r"\\([A-Za-z]+)", s[i:])
            if not m:
                raise ValueError(f"Unexpected backslash escape at {i} in {s!r}")
            cmd = m.group(1)
            i += len(m.group(0))
            if cmd == "frac":
                while i < n and s[i] == " ":
                    i += 1
                num, i = _read_brace_group(s, i)
                while i < n and s[i] == " ":
                    i += 1
                den, i = _read_brace_group(s, i)
                out.append(f"frac({latex_to_typst_math(num)}, {latex_to_typst_math(den)})")
            elif cmd == "text":
                while i < n and s[i] == " ":
                    i += 1
                inner, i = _read_brace_group(s, i)
                out.append(f" {_convert_text_arg(inner)} ")
            elif cmd == "mathrm":
                while i < n and s[i] == " ":
                    i += 1
                inner, i = _read_brace_group(s, i)
                out.append(f'upright("{_typst_escape_str(inner)}")')
            elif cmd == "operatorname":
                while i < n and s[i] == " ":
                    i += 1
                inner, i = _read_brace_group(s, i)
                out.append(f'op("{_typst_escape_str(inner)}")')
            elif cmd == "mathbb":
                while i < n and s[i] == " ":
                    i += 1
                inner, i = _read_brace_group(s, i)
                out.append(f"bb({inner})")
            elif cmd == "mathcal":
                while i < n and s[i] == " ":
                    i += 1
                inner, i = _read_brace_group(s, i)
                out.append(f"cal({inner})")
            elif cmd == "mathfrak":
                while i < n and s[i] == " ":
                    i += 1
                inner, i = _read_brace_group(s, i)
                out.append(f"frak({inner})")
            elif cmd == "xrightarrow":
                while i < n and s[i] == " ":
                    i += 1
                inner, i = _read_brace_group(s, i)
                out.append(f"arrow.r^({latex_to_typst_math(inner)})")
            elif cmd in ("bar", "tilde", "hat"):
                while i < n and s[i] == " ":
                    i += 1
                if i < n and s[i] == "{":
                    inner, i = _read_brace_group(s, i)
                else:
                    inner = s[i]
                    i += 1
                typ_fn = {"bar": "overline", "tilde": "tilde", "hat": "hat"}[cmd]
                out.append(f"{typ_fn}({latex_to_typst_math(inner)})")
            elif cmd in cmd_map:
                out.append(f" {cmd_map[cmd]} ")
            else:
                raise ValueError(f"Unmapped LaTeX command \\{cmd} in {s!r}")
        elif ch in ("_", "^"):
            op_ch = ch
            i += 1
            if i < n and s[i] == "{":
                inner, i = _read_brace_group(s, i)
                out.append(f"{op_ch}({latex_to_typst_math(inner)})")
            elif i < n and s[i] == "\\":
                m2 = re.match(r"\\([A-Za-z]+)", s[i:])
                assert m2 is not None
                tok = m2.group(0)
                i += len(tok)
                out.append(f"{op_ch}({latex_to_typst_math(tok)})")
            elif i < n:
                out.append(f"{op_ch}{s[i]}")
                i += 1
        elif ch == "{":
            inner, i = _read_brace_group(s, i)
            out.append(f"({latex_to_typst_math(inner)})")
        elif ch == "|":
            out.append(" bar.v ")
            i += 1
        elif ch == "'":
            out.append("'")
            i += 1
        else:
            out.append(ch)
            i += 1

    res = "".join(out)
    res = re.sub(r" {2,}", " ", res).strip()
    res = res.replace("bar.v _", "bar.v_")
    parts = re.split(r'("[^"]*")', res)
    for idx in range(0, len(parts), 2):
        seg = parts[idx]
        seg = re.sub(r"(?<!\\)/", r"\\/", seg)
        seg = re.sub(r"([_^][A-Za-z0-9])\(", r"\1 (", seg)
        for prod, spaced in [
            (r"\bby\b", "b y"),
            (r"\bab\b", "a b"),
            (r"\bxy\b", "x y"),
            (r"\btXY\b", "t X Y"),
            (r"\baY\b", "a Y"),
            (r"\bbX\b", "b X"),
            (r"\bXY\b", "X Y"),
            (r"\btV\b", "t V"),
            (r"\btX\b", "t X"),
            (r"\btx\b", "t x"),
        ]:
            seg = re.sub(prod, spaced, seg)
        parts[idx] = seg
    res = "".join(parts)

    if len(res) > 92:
        res = re.sub(r";\s*(wide|quad)\s*", "; \\\n  ", res)
    if max((len(ln) for ln in res.splitlines()), default=0) > 102:
        new_lines = []
        for ln in res.splitlines():
            if len(ln) > 102:
                m_brk = None
                for pat in [r"\s+(<==>)\s+", r"\s+(==>)\s+", r"(:\s+)"]:
                    matches = list(re.finditer(pat, ln))
                    mid = len(ln) // 2
                    good = [m for m in matches if 28 <= m.start() <= len(ln) - 24]
                    if good:
                        m_brk = min(good, key=lambda m: abs(m.start() - mid))
                        break
                if m_brk:
                    pos = m_brk.start() if m_brk.group(0).strip() != ":" else m_brk.end()
                    new_lines.append(ln[:pos].rstrip() + " \\")
                    new_lines.append("  " + ln[pos:].lstrip())
                else:
                    new_lines.append(ln)
            else:
                new_lines.append(ln)
        res = "\n".join(new_lines)

    check_no_typst_bs = re.sub(r"\\(/|\s*\n|\s*$)", "", res)
    assert "\\" not in check_no_typst_bs, f"Leftover LaTeX backslash in Typst math: {res!r}"
    return res


def typst_escape_prose(text: str) -> str:
    """Escape plain prose for Typst markup mode (safe against #, $, *, _, `, <, >, @, [)."""
    s = text.replace("\\", "\\\\")
    for ch in ["#", "$", "*", "_", "`", "<", ">", "@", "[", "]"]:
        s = s.replace(ch, "\\" + ch)
    return s


def generate_typst(corpus: dict[str, Any], rankings: dict[str, Any]) -> str:
    meta = corpus["meta"]
    ranked = rankings["ranked_theorems"]
    tier_counts = rankings["tier_counts"]
    camp_tier_counts = rankings["campaign_tier_counts"]
    form_tier_counts = rankings["form_tier_counts"]
    bucket_counts = rankings["bucket_counts"]
    vetting_guide = rankings["vetting_guide"]
    lenses = rankings["lenses"]
    waves = meta["waves_included"]
    waves_str = f"Waves {waves[0]}–{waves[-1]}" if waves else "Waves 1–10"

    lines: list[str] = []
    lines.append(f"""#set document(
  title: "Top 40 3-Lens Ranked Theorems in Positive-Characteristic Laurent Decidability",
  author: "Laurent Decidability Research Program (MVLean)",
)

#set page(
  paper: "us-letter",
  margin: (top: 0.62in, bottom: 0.62in, left: 0.66in, right: 0.66in),
  numbering: "1",
  number-align: center,
  header: context {{
    if counter(page).get().first() > 1 [
      #set text(size: 7.9pt, fill: luma(105))
      #smallcaps[Top 40 3-Lens Ranked Theorems --- MVLean ({waves_str}, V2)]
      #h(1fr)
      #smallcaps[{meta["generated_at"][:10]}]
      #v(-4pt)
      #line(length: 100%, stroke: 0.4pt + luma(185))
    ]
  }},
)

#set text(
  font: "New Computer Modern",
  size: 9.15pt,
  lang: "en",
)
#show math.equation: set text(font: "New Computer Modern Math", size: 8.6pt)
#show raw: set text(font: ("DejaVu Sans Mono", "Menlo"))
#set par(justify: true, leading: 0.53em, spacing: 0.48em)

#let tier-color(t) = if t == "S" {{ rgb("#9a6b16") }} else if t == "A" {{ rgb("#1e3a5f") }} else {{ rgb("#1e6b4b") }}
#let tier-bg(t) = if t == "S" {{ rgb("#fffdf5") }} else if t == "A" {{ rgb("#f6f9fc") }} else {{ rgb("#f5faf7") }}

#let bucket-color(b) = if b == 1 {{ rgb("#166534") }} else if b == 2 {{ rgb("#1d4ed8") }} else {{ rgb("#9a3412") }}
#let bucket-bg(b) = if b == 1 {{ rgb("#ecfdf5") }} else if b == 2 {{ rgb("#eff6ff") }} else {{ rgb("#fff7ed") }}

#let pill(bg, fg, body) = box(
  fill: bg,
  stroke: 0.4pt + fg.lighten(55%),
  inset: (x: 4.2pt, y: 1.7pt),
  radius: 2pt,
  baseline: 12%,
)[#text(size: 7.2pt, weight: "bold", fill: fg)[#body]]

#let thm-card(rank, tier, score, title, frontier, wave, epistemic, rubric-line, camp-rank, camp-score, form-rank, form-score, bucket-id, bucket-short, math-eq, plain, why, camp-why, form-why, sketch, scope, vet-note, lit-cal, decls, code-str) = {{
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
      #pill(rgb("#e8eef6"), rgb("#1e3a5f"))[Camp \\##camp-rank · #camp-score/100]
      #h(0.24em)
      #pill(rgb("#f3e8ff"), rgb("#5b21b6"))[Form \\##form-rank · #form-score/100]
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
    *North-Star Campaign Leverage (Lens B \\##camp-rank · #camp-score/100).* #camp-why
    #v(0.16em)
    #text(fill: rgb("#5b21b6"))[*Formalization / Mathlib Milestone (Lens C \\##form-rank · #form-score/100).*] #form-why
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
}}

#align(center)[
  #text(size: 13.0pt, weight: "bold")[
    Top 40 3-Lens Ranked Theorems in \\
    Positive-Characteristic Laurent Decidability
  ]
  #v(0.14em)
  #text(size: 9.0pt, style: "italic", fill: luma(65))[
    Machine-Verified Compendium Across {waves_str} · Lean 4.36.0 + Mathlib4 (MVLean, V2 Calibration)
  ]
  #v(0.16em)
  #text(size: 8.2pt)[
    Generated {meta["generated_at"][:10]} #h(0.5em) · #h(0.5em) {meta["total_files"]} Modules ({meta["prod_files"]} prod + {meta["scratch_files"]} scratch) #h(0.5em) · #h(0.5em) {meta["total_lines"]:,} Lines #h(0.5em) · #h(0.5em) {meta["total_public_decls"]:,} Public Decls ({meta["total_theorems_lemmas"]:,} Thms/Lemmas)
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
  *Verification & Formal Integrity ({waves_str}).* Every declaration indexed in this compendium was independently audited under Lean 4.36.0 (`autoImplicit = false`, `relaxedAutoImplicit = false`) with *{meta["sorry_count"]} `sorry`*, *{meta["custom_axiom_count"]} custom axioms* (100% strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`), and *{meta["python_probes_count"]} computational Python probes* passing under `python3 -W error`.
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
  #emph[{typst_escape_prose(vetting_guide["epistemic_note"])}]
  #v(0.18em)
""")

    for bkey in ("1", "2", "3"):
        b = vetting_guide["buckets"][bkey]
        bcnt = bucket_counts[bkey]
        lines.append(
            f"  - #pill(bucket-bg({bkey}), bucket-color({bkey}))[{typst_escape_prose(b['code'])} · {bcnt} thms] "
            f"*{typst_escape_prose(b['label'])}:* {typst_escape_prose(b['guidance'])}"
        )

    lines.append(f"""]

#v(0.24em)
== V2 3-Lens Architecture & Reformed Lens A Rubric

- *{typst_escape_prose(lenses["external"]["label"])} (Primary Ordering \\#1–40):* {typst_escape_prose(lenses["external"]["description"])}
- *{typst_escape_prose(lenses["campaign"]["label"])} (Camp \\#1–40):* {typst_escape_prose(lenses["campaign"]["description"])}
- *{typst_escape_prose(lenses["formalization"]["label"])} (Form \\#1–40):* {typst_escape_prose(lenses["formalization"]["description"])}

#v(0.16em)
#table(
  columns: (auto, auto, 1fr),
  inset: (x: 5.5pt, y: 2.8pt),
  stroke: 0.35pt + luma(185),
  fill: (x, y) => if y == 0 {{ luma(238) }} else if calc.odd(y) {{ none }} else {{ luma(249) }},
  [*Reformed Lens A Axis*], [*Max*], [*Criterion (Zero Internal Campaign Boost)*],
  [Publishability], [25], [Standalone external interest & journal fit for model theorists, valuation theorists, and algebraic geometers outside this campaign],
  [Originality], [20], [Mathematical originality & non-folklore novelty (classical theorems cap at 4–8/20; parametric AG wrappers cap at 10–14/20)],
  [Surprise & Sharpness], [20], [Unexpected phase transitions, sharp zero-gap dichotomies, or breaking strong hypotheses (`hFinResidue`, `IsHenselianVal`, $p != 2$)],
  [Unconditionality], [20], [Uniform forensic scale: 20 all-prime minimal; 19 `hFinRes`/stdCoarsen/$p >= 3$; 18 `hFinRes`+Hensel/`hFinResidue`/$p=2$; 17 `hFinResidue`+Hensel; 16 parametric],
  [Proof Depth], [15], [Mathematical & formal proof architecture depth (re-weighted to /15; full Lean engineering weight tracked separately in Lens C)],
)

#v(0.16em)
#text(size: 8.2pt)[
  *Lens A (External):* *S*={tier_counts["S"]} · *A*={tier_counts["A"]} · *B*={tier_counts["B"]}
  #h(0.6em) | #h(0.6em)
  *Lens B (Campaign):* *S*={camp_tier_counts["S"]} · *A*={camp_tier_counts["A"]} · *B*={camp_tier_counts["B"]}
  #h(0.6em) | #h(0.6em)
  *Lens C (Formalization):* *S*={form_tier_counts["S"]} · *A*={form_tier_counts["A"]} · *B*={form_tier_counts["B"]}
  #h(0.6em) | #h(0.6em)
  *Buckets:* *B1*={bucket_counts["1"]} · *B2*={bucket_counts["2"]} · *B3*={bucket_counts["3"]}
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
    fill: (x, y) => if y == 0 {{ rgb("#e8eef6") }} else if calc.odd(y) {{ none }} else {{ luma(249) }},
    align: (center, right, center, center, center, center, left, left),
    table.header([*Camp*], [*Sc*], [*Ext*], [*Form*], [*Bkt*], [*W*], [*Theorem / Cluster*], [*Strategic Campaign Rationale*]),
""")

    top10_camp = sorted(ranked, key=lambda r: r["campaign_rank"])[:10]
    for item in top10_camp:
        lines.append(
            f"    [*\\#{item['campaign_rank']}*], [*{item['campaign_score']}*], [A\\#{item['rank']}], "
            f"[C\\#{item['form_rank']}], [B{item['vetting_bucket']}], [W{item['wave']}], "
            f"[*{typst_escape_prose(item['short_title'])}*], "
            f"[{typst_escape_prose(item['campaign_rationale'])}],"
        )

    lines.append("""  )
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
""")

    top10_form = sorted(ranked, key=lambda r: r["form_rank"])[:10]
    for item in top10_form:
        lines.append(
            f"    [*\\#{item['form_rank']}*], [*{item['form_score']}*], [A\\#{item['rank']}], "
            f"[B\\#{item['campaign_rank']}], [B{item['vetting_bucket']}], [W{item['wave']}], "
            f"[*{typst_escape_prose(item['short_title'])}*], "
            f"[{typst_escape_prose(item['form_rationale'])}],"
        )

    lines.append("""  )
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
""")

    for item in ranked:
        prim_mod = item["lean_decls"][0]["module_id"]
        lines.append(
            f"    [{item['rank']}], [*{item['tier']}*], [{item['score']}], "
            f"[\\#{item['campaign_rank']} ({item['campaign_score']})], "
            f"[\\#{item['form_rank']} ({item['form_score']})], [B{item['vetting_bucket']}], "
            f"[{typst_escape_prose(item['frontier'])}], [W{item['wave']}], "
            f"[{typst_escape_prose(item['short_title'])}], "
            f"[#raw({json.dumps(prim_mod)})],"
        )

    lines.append("  )\n]\n\n#pagebreak()\n")

    tier_sections = [
        ("S", "Tier S — Landmark Publishable Theorems (Lens A V2: 85–100)"),
        ("A", "Tier A — Major Standalone Theorems (Lens A V2: 72–84)"),
        ("B", "Tier B — Sharp Technical, Boundary & Classical Formalization Milestones (Lens A V2: 60–71)"),
    ]

    for tier_code, sec_title in tier_sections:
        lines.append(f"= {typst_escape_prose(sec_title)}\n")
        tier_items = [r for r in ranked if r["tier"] == tier_code]
        for item in tier_items:
            sc = item["scores"]
            f_label = FRONTIER_NAMES_PRETTY.get(item["frontier"], item["frontier"])
            b_id = item["vetting_bucket"]
            b_short = vetting_guide["buckets"][str(b_id)]["short_label"]
            rubric_line = (
                f"Pub {sc['publishability']}/25 · Orig {sc['originality']}/20 · "
                f"Surp {sc['surprise_sharpness']}/20 · Unc {sc['unconditionality']}/20 · "
                f"Depth {sc['proof_depth']}/15"
            )
            typ_math = latex_to_typst_math(item["math_statement_latex"])
            decl_chips = ", ".join(
                f"#raw({json.dumps(d['module_id'] + '.' + d['name'], ensure_ascii=False)}) (L{d['line']})"
                for d in item["lean_decls"]
            )
            excerpt_lines = item["lean_excerpt"].splitlines()[:18]
            excerpt_str = "\n".join(excerpt_lines)
            if len(item["lean_excerpt"].splitlines()) > 18:
                excerpt_str += "\n    -- ..."
            lit_cal_arg = (
                f"[{typst_escape_prose(item['literature_calibration'])}]"
                if item["literature_calibration"].strip()
                else "none"
            )

            lines.append(
                "#thm-card(\n"
                f"  \"#{item['rank']}\",\n"
                f"  {json.dumps(item['tier'], ensure_ascii=False)},\n"
                f"  {item['score']},\n"
                f"  [{typst_escape_prose(item['title'])}],\n"
                f"  [{typst_escape_prose(f_label)}],\n"
                f"  {item['wave']},\n"
                f"  [{typst_escape_prose(item['epistemic_badge'])}],\n"
                f"  [{typst_escape_prose(rubric_line)}],\n"
                f"  {item['campaign_rank']},\n"
                f"  {item['campaign_score']},\n"
                f"  {item['form_rank']},\n"
                f"  {item['form_score']},\n"
                f"  {b_id},\n"
                f"  [{typst_escape_prose(b_short)}],\n"
                f"  $ {typ_math} $,\n"
                f"  [{typst_escape_prose(item['plain_english'])}],\n"
                f"  [{typst_escape_prose(item['standalone_why'])}],\n"
                f"  [{typst_escape_prose(item['campaign_rationale'])}],\n"
                f"  [{typst_escape_prose(item['form_rationale'])}],\n"
                f"  [{typst_escape_prose(item['proof_sketch'])}],\n"
                f"  [{typst_escape_prose(item['honest_scope'])}],\n"
                f"  [{typst_escape_prose(item['vetting_note'])}],\n"
                f"  {lit_cal_arg},\n"
                f"  [{decl_chips}],\n"
                f"  {json.dumps(excerpt_str, ensure_ascii=False)},\n"
                ")\n"
            )

    return "\n".join(lines) + "\n"


def main() -> None:
    with open(os.path.join(DATA_DIR, "corpus.json"), encoding="utf-8") as f:
        corpus = json.load(f)
    with open(os.path.join(DATA_DIR, "rankings.json"), encoding="utf-8") as f:
        rankings = json.load(f)

    os.makedirs(DOWNLOADS_DIR, exist_ok=True)
    tex_path = os.path.join(DOWNLOADS_DIR, "top40_standalone_theorems.tex")
    typ_path = os.path.join(DOWNLOADS_DIR, "top40_standalone_theorems.typ")
    pdf_path = os.path.join(DOWNLOADS_DIR, "top40_standalone_theorems.pdf")

    tex_src = generate_tex(corpus, rankings)
    with open(tex_path, "w", encoding="utf-8") as f:
        f.write(tex_src)

    typ_src = generate_typst(corpus, rankings)
    with open(typ_path, "w", encoding="utf-8") as f:
        f.write(typ_src)

    res = subprocess.run(
        [TYPST_BIN, "compile", typ_path, pdf_path],
        capture_output=True,
        text=True,
        check=False,
    )
    if res.returncode != 0 or res.stderr.strip() or res.stdout.strip():
        print("TYPST STDOUT:", res.stdout, file=sys.stderr)
        print("TYPST STDERR:", res.stderr, file=sys.stderr)
        sys.exit(res.returncode if res.returncode != 0 else 1)

    tex_size = os.path.getsize(tex_path)
    typ_size = os.path.getsize(typ_path)
    pdf_size = os.path.getsize(pdf_path)
    assert pdf_size > 10_000, f"PDF unexpectedly small: {pdf_size} bytes"

    print(
        f"[OK] Generated V2 3-Lens Top 40 Compendium Exports:\n"
        f"  .tex : {tex_path} ({tex_size:,} bytes)\n"
        f"  .typ : {typ_path} ({typ_size:,} bytes)\n"
        f"  .pdf : {pdf_path} ({pdf_size:,} bytes, typst exit 0, 0 warnings)"
    )


if __name__ == "__main__":
    main()
