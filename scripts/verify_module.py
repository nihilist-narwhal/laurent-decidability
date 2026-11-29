#!/usr/bin/env python3
"""
Standalone Lean 4.36.0 verification harness for the Laurent Decidability corpus.

Usage:
  python3 scripts/verify_module.py MVLean/Research/LaurentDecidability/<Module>.lean
  python3 scripts/verify_module.py --static-only MVLean/Research/LaurentDecidability/*.lean

Checks performed on each target Lean file:
  1. Static forbidden-token scan (comment- and string-aware):
     Forbids `sorry`, `admit`, `axiom`, `opaque`, `unsafe`,
     `implemented_by`, `native_decide`, and `partial` in executable code.
  2. Strict Lean 4 typecheck:
     Runs `lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false <file>`.
  3. 100% axiom audit:
     Verifies that EVERY theorem, lemma, and definition declared in the module
     depends strictly on standard Lean axioms ⊆ [propext, Classical.choice, Quot.sound]
     (equivalent to checking `#print axioms` on every declaration in the module).
"""

from __future__ import annotations

import argparse
import os
import re
import subprocess
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]

FORBIDDEN_TOKENS: tuple[str, ...] = (
    "sorry",
    "admit",
    "axiom",
    "opaque",
    "unsafe",
    "implemented_by",
    "native_decide",
    "partial",
)

FORBIDDEN_RE = re.compile(
    r"(?<![A-Za-z0-9_'.])(" + "|".join(re.escape(tok) for tok in FORBIDDEN_TOKENS) + r")(?![A-Za-z0-9_'.])"
)

ALLOWED_AXIOMS = ("[propext, Classical.choice, Quot.sound]",)


def strip_lean_comments_and_strings(text: str) -> str:
    """Blank nested `/- ... -/` block comments, `-- ...` line comments, and string literals
    while preserving exact line numbers."""
    out: list[str] = []
    i = 0
    n = len(text)
    block_depth = 0

    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""

        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                out.append("  ")
                i += 2
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
            continue

        # Start of nested block comment
        if ch == "/" and nxt == "-":
            block_depth = 1
            out.append("  ")
            i += 2
            continue

        # Line comment
        if ch == "-" and nxt == "-":
            while i < n and text[i] != "\n":
                out.append(" ")
                i += 1
            continue

        # Double-quoted string literal
        if ch == '"':
            out.append(" ")
            i += 1
            while i < n:
                c = text[i]
                if c == "\\" and i + 1 < n:
                    out.append("\n" if text[i + 1] == "\n" else "  ")
                    i += 2
                elif c == '"':
                    out.append(" ")
                    i += 1
                    break
                else:
                    out.append("\n" if c == "\n" else " ")
                    i += 1
            continue

        # Character literal like 'a' or '\'' (avoid false trigger on prime-suffixed identifiers like x')
        if ch == "'" and (i == 0 or not (text[i - 1].isalnum() or text[i - 1] in "_'")):
            if i + 2 < n and text[i + 1] == "\\" and i + 3 < n and text[i + 3] == "'":
                out.append("    ")
                i += 4
                continue
            if i + 2 < n and text[i + 2] == "'" and text[i + 1] != "\n":
                out.append("   ")
                i += 3
                continue

        out.append(ch)
        i += 1

    return "".join(out)


def scan_forbidden_tokens(path: Path) -> list[tuple[int, str, str]]:
    """Return list of (line_no, token, raw_line) for any forbidden token in code."""
    raw_text = path.read_text(encoding="utf-8")
    stripped = strip_lean_comments_and_strings(raw_text)
    raw_lines = raw_text.splitlines()
    stripped_lines = stripped.splitlines()

    hits: list[tuple[int, str, str]] = []
    for idx, sline in enumerate(stripped_lines, start=1):
        for m in FORBIDDEN_RE.finditer(sline):
            tok = m.group(1)
            # Allow `partial` only if it is part of a field projection `.partial` or identifier
            # (already guarded by negative lookbehind/lookahead, but skip `PartialOrder` etc.)
            raw_line = raw_lines[idx - 1].strip() if idx - 1 < len(raw_lines) else ""
            hits.append((idx, tok, raw_line))
    return hits


def resolve_module_name(path: Path) -> str | None:
    """If `path` lives inside `REPO_ROOT/MVLean/...`, return its dotted Lean module name."""
    try:
        rel = path.resolve().relative_to(REPO_ROOT.resolve())
    except ValueError:
        return None
    if rel.suffix != ".lean" or not rel.parts:
        return None
    if rel.parts[0] != "MVLean":
        return None
    return ".".join(rel.with_suffix("").parts)


def olean_is_fresh(path: Path, mod_name: str | None) -> bool:
    if not mod_name:
        return False
    olean = REPO_ROOT / ".lake" / "build" / "lib" / "lean" / Path(*mod_name.split(".")).with_suffix(".olean")
    if not olean.is_file():
        return False
    return olean.stat().st_mtime >= path.stat().st_mtime


def build_olean_axiom_snippet(mod_name: str) -> str:
    return f"""import {mod_name}
import Lean

open _root_.Lean in
#eval show _root_.Lean.Elab.Command.CommandElabM Unit from do
  let env ← getEnv
  let allowed : List _root_.Lean.Name := [``_root_.propext, ``_root_.Classical.choice, ``_root_.Quot.sound]
  match env.getModuleIdx? `{mod_name} with
  | none => throwError "Module `{mod_name}` not found in environment"
  | some idx =>
    let modData := env.header.moduleData[idx.toNat]!
    let mut checked : Nat := 0
    let mut bad : List (_root_.Lean.Name × List _root_.Lean.Name) := []
    for declName in modData.constNames do
      if declName.isInternal || declName.isInternalDetail then
        continue
      if let some info := env.find? declName then
        match info with
        | .thmInfo _ | .defnInfo _ =>
          let axioms ← _root_.Lean.collectAxioms declName
          let extra := axioms.toList.filter (fun a => !allowed.contains a)
          checked := checked + 1
          if !extra.isEmpty then
            bad := (declName, extra) :: bad
        | _ => pure ()
    IO.println s!"[AXIOM_AUDIT] checked={{checked}} bad={{bad.length}}"
    for (n, ex) in bad do
      IO.println s!"[BAD_AXIOM] {{n}}: {{ex}}"
    if !bad.isEmpty then
      throwError "Non-standard axioms detected!"
"""


def build_inline_axiom_source(raw_text: str) -> str:
    """Inject `import Lean` after the module's import block and append a module-local
    `Lean.collectAxioms` check over `env.constants.map₂`."""
    lines = raw_text.splitlines(keepends=True)
    last_import_idx = -1
    has_import_lean = False
    for idx, line in enumerate(lines):
        stripped = line.lstrip()
        if stripped.startswith("import "):
            last_import_idx = idx
            if re.match(r"^import\s+Lean\b", stripped):
                has_import_lean = True

    if not has_import_lean:
        insert_pos = last_import_idx + 1 if last_import_idx >= 0 else 0
        lines.insert(insert_pos, "import Lean\n")

    epilogue = """

section _VerifyModuleAxioms
open _root_.Lean in
#eval show _root_.Lean.Elab.Command.CommandElabM Unit from do
  let env ← getEnv
  let allowed : List _root_.Lean.Name := [``_root_.propext, ``_root_.Classical.choice, ``_root_.Quot.sound]
  let mut checked : Nat := 0
  let mut bad : List (_root_.Lean.Name × List _root_.Lean.Name) := []
  for (declName, info) in env.constants.map₂ do
    if declName.isInternal || declName.isInternalDetail then
      continue
    if declName.toString.startsWith "_eval" then
      continue
    match info with
    | .thmInfo _ | .defnInfo _ =>
      let axioms ← _root_.Lean.collectAxioms declName
      let extra := axioms.toList.filter (fun a => !allowed.contains a)
      checked := checked + 1
      if !extra.isEmpty then
        bad := (declName, extra) :: bad
    | _ => pure ()
  IO.println s!"[AXIOM_AUDIT] checked={checked} bad={bad.length}"
  for (n, ex) in bad do
    IO.println s!"[BAD_AXIOM] {n}: {ex}"
  if !bad.isEmpty then
    throwError "Non-standard axioms detected!"
end _VerifyModuleAxioms
"""
    return "".join(lines) + epilogue


def run_typecheck(path: Path) -> tuple[bool, str]:
    cmd = [
        "lake",
        "env",
        "lean",
        "-DautoImplicit=false",
        "-DrelaxedAutoImplicit=false",
        str(path),
    ]
    res = subprocess.run(
        cmd,
        cwd=str(REPO_ROOT),
        capture_output=True,
        text=True,
        check=False,
    )
    output = (res.stdout + "\n" + res.stderr).strip()
    return res.returncode == 0, output


def run_axiom_audit(path: Path) -> tuple[bool, str]:
    mod_name = resolve_module_name(path)
    if olean_is_fresh(path, mod_name):
        stdin_src = build_olean_axiom_snippet(mod_name)  # type: ignore[arg-type]
        mode = f"compiled .olean ({mod_name})"
    else:
        stdin_src = build_inline_axiom_source(path.read_text(encoding="utf-8"))
        mode = "inline source audit"

    cmd = [
        "lake",
        "env",
        "lean",
        "-DautoImplicit=false",
        "-DrelaxedAutoImplicit=false",
        "--stdin",
    ]
    res = subprocess.run(
        cmd,
        cwd=str(REPO_ROOT),
        input=stdin_src,
        capture_output=True,
        text=True,
        check=False,
    )
    combined = (res.stdout + "\n" + res.stderr).strip()
    audit_lines = [l for l in combined.splitlines() if l.startswith("[AXIOM_AUDIT]") or l.startswith("[BAD_AXIOM]")]
    if res.returncode == 0 and any(l.startswith("[AXIOM_AUDIT]") and "bad=0" in l for l in audit_lines):
        summary = f"{mode}: {audit_lines[-1]}"
        return True, summary
    return False, f"{mode} FAILED (exit {res.returncode}):\n{combined}"


def verify_file(path: Path, *, static_only: bool, single_pass: bool) -> bool:
    rel = os.path.relpath(path.resolve(), REPO_ROOT) if path.resolve().is_relative_to(REPO_ROOT) else str(path)
    print(f"=== Verifying {rel} ===")

    if not path.is_file():
        print(f"  [FAIL] File not found: {path}", file=sys.stderr)
        return False

    # Check 1: Forbidden tokens
    hits = scan_forbidden_tokens(path)
    if hits:
        print(f"  [FAIL] Forbidden tokens found ({len(hits)}):", file=sys.stderr)
        for line_no, tok, snippet in hits[:20]:
            print(f"    L{line_no}: `{tok}` in: {snippet[:120]}", file=sys.stderr)
        return False
    print(f"  [PASS] Static scan: 0 forbidden tokens ({', '.join(FORBIDDEN_TOKENS)})")

    if static_only:
        return True

    # Check 2 & 3: Lean typecheck + 100% axiom audit
    if not single_pass:
        ok_tc, tc_out = run_typecheck(path)
        if not ok_tc:
            print("  [FAIL] Lean typecheck failed:", file=sys.stderr)
            print(tc_out, file=sys.stderr)
            return False
        warn_note = " (0 output)" if not tc_out else f" (with warnings:\n{tc_out}\n)"
        print(f"  [PASS] Typecheck: lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false{warn_note}")

    ok_ax, ax_msg = run_axiom_audit(path)
    if not ok_ax:
        print(f"  [FAIL] Axiom audit failed:\n{ax_msg}", file=sys.stderr)
        return False
    print(f"  [PASS] Axioms ⊆ [propext, Classical.choice, Quot.sound] ({ax_msg})")
    return True


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Verify Lean 4 modules against zero-sorry, strict-typecheck, and standard-axiom gates."
    )
    parser.add_argument("files", nargs="+", help="Path(s) to .lean file(s) to verify.")
    parser.add_argument(
        "--static-only",
        action="store_true",
        help="Run only the comment/string-aware forbidden-token static scan (skip Lean invocation).",
    )
    parser.add_argument(
        "--single-pass",
        action="store_true",
        help="Combine strict typecheck and inline axiom audit into a single `lake env lean --stdin` pass (faster when .olean is absent).",
    )
    args = parser.parse_args()

    all_ok = True
    for raw in args.files:
        p = Path(raw)
        if not p.is_absolute():
            p = (Path.cwd() / p).resolve()
            if not p.is_file():
                p = (REPO_ROOT / raw).resolve()
        if not verify_file(p, static_only=args.static_only, single_pass=args.single_pass):
            all_ok = False

    if all_ok:
        print(f"\n[ALL PASS] Verified {len(args.files)} file(s).")
        return 0
    print("\n[FAILED] One or more verification checks failed.", file=sys.stderr)
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
