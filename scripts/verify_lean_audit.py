#!/usr/bin/env python3
"""Automated repository audit for local-field-lq-furstenberg-slicing.

Checks:
  1. Static banned-token scan across all Lean 4 source files (ignoring comments/strings).
  2. LaTeX balanced braces/environments, pure-ASCII pdfLaTeX safety, and 100%
     label/ref/cite/bibitem closure.
  3. Markdown rendering hygiene (zero accidental bare half-width tilde `~` outside code).
  4. Zero local-path or personal-username privacy leaks across all tracked text files.
  5. (Unless --static-only) Live `lake build` + `#print axioms` audit confirming every
     exported theorem uses exclusively standard foundational axioms
     {propext, Classical.choice, Quot.sound} with 0 errors and 0 warnings.
"""
from __future__ import annotations

import argparse
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LEAN_DIR = ROOT / "lean"
PAPER_TEX = ROOT / "paper" / "main.tex"
PAPER_MD = ROOT / "paper" / "local_field_lq_furstenberg_slicing.md"
README_MD = ROOT / "README.md"

BANNED_LEAN_PATTERNS = [
    r"\bsorry\b",
    r"\badmit\b",
    r"^\s*axiom\b",
    r"\bunsafe\b",
    r"\bimplemented_by\b",
    r"@\[extern",
    r"\bnative_decide\b",
    r"\bofReduceBool\b",
    r"\bofReduceNat\b",
    r"\btrustCompiler\b",
    r"^\s*partial\b",
    r"^\s*opaque\b",
]

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def strip_lean_comments_and_strings(src: str) -> str:
    """Remove Lean block comments `/- ... -/`, line comments `-- ...`, and string literals."""
    out: list[str] = []
    i = 0
    n = len(src)
    depth = 0
    in_str = False
    while i < n:
        if in_str:
            if src[i] == "\\" and i + 1 < n:
                i += 2
                continue
            if src[i] == '"':
                in_str = False
            elif src[i] == "\n":
                out.append("\n")
            i += 1
            continue
        if depth > 0:
            if src[i : i + 2] == "/-":
                depth += 1
                i += 2
            elif src[i : i + 2] == "-/":
                depth -= 1
                i += 2
            else:
                if src[i] == "\n":
                    out.append("\n")
                i += 1
            continue
        if src[i : i + 2] == "/-":
            depth += 1
            i += 2
        elif src[i : i + 2] == "--":
            while i < n and src[i] != "\n":
                i += 1
        elif src[i] == '"':
            in_str = True
            i += 1
        else:
            out.append(src[i])
            i += 1
    return "".join(out)


def audit_lean_static() -> list[str]:
    errors: list[str] = []
    lean_files = sorted(LEAN_DIR.glob("*.lean")) + sorted((LEAN_DIR / "LocalFieldLqSlicing").glob("*.lean"))
    if not lean_files:
        return ["No Lean source files found under lean/"]
    for path in lean_files:
        raw = path.read_text(encoding="utf-8")
        cleaned = strip_lean_comments_and_strings(raw)
        for lineno, line in enumerate(cleaned.splitlines(), start=1):
            for pat in BANNED_LEAN_PATTERNS:
                if re.search(pat, line):
                    errors.append(f"Banned token `{pat}` in {path.relative_to(ROOT)}:{lineno}: {line.strip()}")
    return errors


def audit_single_latex(tex_path: Path) -> list[str]:
    errors: list[str] = []
    rel = tex_path.relative_to(ROOT)
    tex = tex_path.read_text(encoding="utf-8")

    # Pure-ASCII check for pdfLaTeX / TeX Live safety
    for lineno, raw_line in enumerate(tex.splitlines(), start=1):
        non_ascii = [(col, ch, ord(ch)) for col, ch in enumerate(raw_line, start=1) if ord(ch) > 127]
        if non_ascii:
            sample = non_ascii[:3]
            errors.append(f"Non-ASCII char in {rel}:{lineno}: {sample}")

    lines = []
    for raw_line in tex.splitlines():
        m = re.search(r"(?<!\\)%", raw_line)
        lines.append(raw_line[: m.start()] if m else raw_line)
    body = "\n".join(lines)

    depth = 0
    i = 0
    while i < len(body):
        ch = body[i]
        if ch == "\\" and i + 1 < len(body):
            i += 2
            continue
        if ch == "{":
            depth += 1
        elif ch == "}":
            depth -= 1
            if depth < 0:
                errors.append(f"Unmatched closing brace `}}` in {rel}")
                break
        i += 1
    if depth != 0:
        errors.append(f"Unbalanced braces in {rel} (final depth = {depth})")

    stack: list[str] = []
    for m in re.finditer(r"\\(begin|end)\{([^}]+)\}", body):
        kind, env = m.group(1), m.group(2)
        if kind == "begin":
            stack.append(env)
        else:
            if not stack or stack[-1] != env:
                errors.append(f"Mismatched environment \\end{{{env}}} in {rel} (stack={stack[-3:]})")
                break
            stack.pop()
    if stack:
        errors.append(f"Unclosed LaTeX environments in {rel}: {stack}")

    labels = set(re.findall(r"\\label\{([^}]+)\}", body))
    refs = set(re.findall(r"\\(?:eq|auto|c|C)?ref\{([^}]+)\}", body))
    missing_refs = sorted(refs - labels)
    if missing_refs:
        errors.append(f"Undefined LaTeX refs in {rel}: {missing_refs}")

    bibitems = set(re.findall(r"\\bibitem(?:\[[^\]]*\])?\{([^}]+)\}", body))
    cites: set[str] = set()
    for raw_c in re.findall(r"\\cite(?:\[[^\]]*\])*\{([^}]+)\}", body):
        for key in raw_c.split(","):
            k = key.strip()
            if k:
                cites.add(k)
    missing_cites = sorted(cites - bibitems)
    uncited_bibs = sorted(bibitems - cites)
    if missing_cites:
        errors.append(f"Undefined LaTeX citations in {rel}: {missing_cites}")
    if uncited_bibs:
        errors.append(f"Uncited bibliography entries in {rel}: {uncited_bibs}")

    for idx, para in enumerate(re.split(r"\n\s*\n", body), start=1):
        s_no_disp = re.sub(r"\\\[[\s\S]*?\\\]", "", para)
        s_no_disp = re.sub(r"\\begin\{(equation|align|gather)\*?\}[\s\S]*?\\end\{\1\*?\}", "", s_no_disp)
        if len(re.findall(r"(?<!\\)\$", s_no_disp)) % 2 == 1:
            errors.append(f"Unbalanced inline `$` in {rel} paragraph {idx}: {para[:100]!r}")

    # Check for unbraced inner `[` or `]` inside optional theorem/section/proof `[...]` arguments
    opt_pat = re.compile(
        r"\\(?:begin\{(?:theorem|proposition|lemma|corollary|definition|remark|example|conjecture|question|proof)\}|title|section|subsection|caption)\["
    )
    for m in opt_pat.finditer(body):
        pos = m.end()
        lineno = body[: m.start()].count("\n") + 1
        brace_depth = 0
        for k in range(pos, min(len(body), pos + 400)):
            ch = body[k]
            if ch == "{":
                brace_depth += 1
            elif ch == "}":
                brace_depth -= 1
            elif ch == "[" and brace_depth == 0:
                errors.append(f"Unbraced `[` inside optional title at {rel}:{lineno}")
                break
            elif ch == "]" and brace_depth == 0:
                break

    # Check duplicate \label declarations
    seen_labels: set[str] = set()
    for lbl in re.findall(r"\\label\{([^}]+)\}", body):
        if lbl in seen_labels:
            errors.append(f"Duplicate LaTeX label in {rel}: {lbl}")
        seen_labels.add(lbl)

    return errors


def audit_latex() -> list[str]:
    tex_files = sorted((ROOT / "paper").glob("*.tex"))
    if not tex_files:
        return ["No .tex files found under paper/"]
    errors: list[str] = []
    for tex_path in tex_files:
        errors.extend(audit_single_latex(tex_path))
    return errors


def strip_markdown_code(md: str) -> str:
    md = re.sub(r"```[\s\S]*?```", "", md)
    md = re.sub(r"`[^`\n]+`", "", md)
    return md


def audit_markdown() -> list[str]:
    errors: list[str] = []
    for path in [README_MD, PAPER_MD]:
        if not path.exists():
            errors.append(f"Missing Markdown file: {path.relative_to(ROOT)}")
            continue
        cleaned = strip_markdown_code(path.read_text(encoding="utf-8"))
        for lineno, line in enumerate(cleaned.splitlines(), start=1):
            if re.search(r"(?<!\\)~", line):
                errors.append(f"Bare `~` in {path.relative_to(ROOT)}:{lineno}: {line.strip()[:120]}")
    return errors


def audit_privacy() -> list[str]:
    errors: list[str] = []
    leak_patterns = [
        r"[A-Za-z]:\\Users\\",
        r"[A-Za-z]:/Users/",
        r"/home/[a-zA-Z0-9_-]+/",
        r"AntiGravity",
        r"fwb45",
    ]
    candidates = (
        list(ROOT.glob("*.md"))
        + list((ROOT / "paper").glob("*.tex"))
        + list((ROOT / "paper").glob("*.md"))
        + list((ROOT / "scripts").glob("*.py"))
        + list(LEAN_DIR.glob("*.lean"))
        + list(LEAN_DIR.glob("*.toml"))
        + list(LEAN_DIR.glob("*.json"))
        + list((LEAN_DIR / "LocalFieldLqSlicing").glob("*.lean"))
    )
    for path in candidates:
        if path.name == "verify_lean_audit.py":
            continue
        text = path.read_text(encoding="utf-8", errors="ignore")
        for pat in leak_patterns:
            if re.search(pat, text):
                errors.append(f"Local path / privacy token `{pat}` in {path.relative_to(ROOT)}")
    return errors


def audit_lean_live() -> list[str]:
    errors: list[str] = []
    proc = subprocess.run(
        ["lake", "build"],
        cwd=str(LEAN_DIR),
        stdin=subprocess.DEVNULL,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    if proc.returncode != 0:
        errors.append(f"`lake build` failed (rc={proc.returncode}):\n{proc.stdout}\n{proc.stderr}")
        return errors
    combined_build = proc.stdout + "\n" + proc.stderr
    for line in combined_build.splitlines():
        if re.search(r"\bwarning:", line, re.IGNORECASE):
            errors.append(f"Lean build warning: {line}")

    ax_proc = subprocess.run(
        ["lake", "env", "lean", "LocalFieldLqSlicing.lean"],
        cwd=str(LEAN_DIR),
        stdin=subprocess.DEVNULL,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    if ax_proc.returncode != 0:
        errors.append(f"`lake env lean LocalFieldLqSlicing.lean` failed (rc={ax_proc.returncode}):\n{ax_proc.stdout}\n{ax_proc.stderr}")
        return errors

    out = ax_proc.stdout + "\n" + ax_proc.stderr
    for line in out.splitlines():
        if re.search(r"\bwarning:", line, re.IGNORECASE):
            errors.append(f"Root axiom check warning: {line}")

    checked = 0
    for m in re.finditer(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", out, re.S):
        thm = m.group(1)
        axs = {a.strip() for a in m.group(2).split(",") if a.strip()}
        checked += 1
        extra = axs - ALLOWED_AXIOMS
        if extra:
            errors.append(f"Disallowed axioms for {thm}: {sorted(extra)}")
    for _ in re.finditer(r"'([^']+)'\s+does not depend on any axioms", out):
        checked += 1
    if checked == 0:
        errors.append("No `#print axioms` entries found in LocalFieldLqSlicing.lean output!")
    else:
        print(f"  [Lean Live] `lake build` clean (0 errors, 0 warnings); {checked} `#print axioms` declarations verified strictly in {sorted(ALLOWED_AXIOMS)}.", flush=True)
    return errors


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--static-only", action="store_true", help="Skip live lake build and #print axioms")
    args = parser.parse_args()

    all_errors: list[str] = []
    for name, fn in [
        ("Lean static scan", audit_lean_static),
        ("LaTeX audit", audit_latex),
        ("Markdown audit", audit_markdown),
        ("Privacy & path audit", audit_privacy),
    ]:
        errs = fn()
        if errs:
            print(f"[FAIL] {name}: {len(errs)} issue(s)")
            for e in errs:
                print(f"  - {e}")
            all_errors.extend(errs)
        else:
            print(f"[PASS] {name}")

    if not args.static_only:
        errs = audit_lean_live()
        if errs:
            print(f"[FAIL] Lean live build & axiom audit: {len(errs)} issue(s)")
            for e in errs:
                print(f"  - {e}")
            all_errors.extend(errs)
        else:
            print("[PASS] Lean live build & axiom audit")

    if all_errors:
        sys.exit(1)
    print("ALL_REPOSITORY_AUDITS_PASSED")


if __name__ == "__main__":
    main()
