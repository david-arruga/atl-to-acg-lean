#!/usr/bin/env python3
"""Build the Lean modules and check the axiom reports for each selected declaration."""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
from check_package import check_package
import re
import shutil
import subprocess
import sys

ALLOWED = frozenset({"propext", "Classical.choice", "Quot.sound"})
COMPILATION = (
    "ATLCompilation.normalize_correct",
    "ATLCompilation.finite_correct",
    "ATLCompilation.compile_correct",
    "ATLCompilation.compile_accepts_iff",
    "ATLCompilation.formula_compile_run_correct",
    "ATLCompilation.formula_compile_accepts_iff",
    "ATLExecutable.compiled_run_correct",
    "ATLExecutable.boolean_input_run_correct",
    "ATLExecutable.atl_encoded_run_correct",
    "ATLExecutable.compileInput_table_size",
    "ATLExecutable.compileTimed_value",
    "ATLExecutable.compileTimed_linear",
)
FINITE = (
    "ACGFiniteInputDecision.input_decision_certificate",
    "ACGFiniteExplicitDecisionBound.input_polynomial_certificate",
    "ACGFiniteExplicitDecisionBound.atl_polynomial_certificate",
    "ACGFiniteDecisionPolynomialGrowth.inputPolynomial_coefficients",
    "ACGFiniteDecisionPolynomialGrowth.fixed_cgs_cubic_certificate",
)
AXIOM_OUTPUT = re.compile(
    r"'([^'\r\n]+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|"
    r"does not depend on any axioms)", re.DOTALL,
)


def inspect_axioms(text: str, expected: tuple[str, ...]) -> dict[str, list[str]]:
    """Require one report per declaration and reject unexpected dependencies."""
    found: dict[str, list[str]] = {}
    for match in AXIOM_OUTPUT.finditer(text):
        name, raw = match.groups()
        if name in found:
            raise ValueError(f"Duplicate axiom report: {name}")
        deps = [] if raw is None else [x.strip() for x in raw.split(",") if x.strip()]
        unexpected = set(deps) - ALLOWED
        if unexpected:
            raise ValueError(f"Unapproved dependencies of {name}: {sorted(unexpected)}")
        found[name] = deps
    missing, extra = set(expected) - found.keys(), found.keys() - set(expected)
    if missing or extra:
        raise ValueError(f"Axiom coverage mismatch: missing={sorted(missing)}, extra={sorted(extra)}")
    return found


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run_logged(command: list[str], root: Path, logfile: Path) -> str:
    print("\n$ " + " ".join(command), flush=True)
    with logfile.open("w", encoding="utf-8") as log:
        proc = subprocess.Popen(command, cwd=root, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, text=True, encoding="utf-8", errors="replace")
        assert proc.stdout is not None
        for line in proc.stdout:
            log.write(line)
            log.flush()
            print(line, end="", flush=True)
        status = proc.wait()
    if status != 0:
        raise RuntimeError(f"Command exited with {status}; inspect {logfile}")
    return logfile.read_text(encoding="utf-8")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--scope", choices=("compiler", "all"), default="compiler",
                        help="compiler: compilation theorems; all: full build and library inspection")
    parser.add_argument("--output-dir", type=Path,
                        help="new directory for logs/report; defaults to .lake/verification/<timestamp>")
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[1]
    for name in ("git", "lake"):
        if shutil.which(name) is None:
            parser.error(f"{name} is not on PATH; follow docs/VERIFY.md")
    for name in ("lean-toolchain", "lake-manifest.json", "lakefile.toml"):
        if not (root / name).is_file():
            parser.error(f"Missing {name}; use the complete source distribution")
    stamp = datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%S%fZ")
    out = args.output_dir or root / ".lake" / "verification" / stamp
    if not out.is_absolute():
        out = root / out
    out.mkdir(parents=True, exist_ok=False)
    checked = [("Lean/Verification/Compilation.lean", COMPILATION)]
    if args.scope == "all":
        checked.append(("Lean/Verification/FiniteDecision.lean", FINITE))
        library = json.loads((root / "docs/LIBRARY_AXIOMS.json").read_text())
        if (len(library) != 854 or len(set(library)) != len(library)
                or set(library).intersection(COMPILATION + FINITE)):
            raise ValueError("Invalid or overlapping library inspection inventory")
        checked.append(("Lean/Verification/Library.lean", tuple(library)))
    check_package(root)
    inputs = sorted({str(p.relative_to(root)) for p in (root / "Lean").rglob("*.lean")} |
                    {"lean-toolchain", "lake-manifest.json", "lakefile.toml", "scripts/verify_claims.py"})
    hashes = {name: digest(root / name) for name in inputs}
    report = {
        "scope": args.scope, "started_utc": stamp,
        "source_manifest_sha256": digest(root / "provenance/source-manifest.json"),
        "toolchain": (root / "lean-toolchain").read_text().strip(),
        "python": sys.version, "source_sha256": hashes, "allowed_axioms": sorted(ALLOWED),
        "status": "failed", "axioms": {},
        "scope_note": "Selected declarations only; cached imports may be reused; not a clean rebuild or external kernel audit.",
    }
    try:
        for name, expected in checked:
            source = (root / name).read_text(encoding="utf-8")
            queries = re.findall(r"^#print axioms ([\w.]+)\s*$", source, re.MULTILINE)
            if queries != list(expected):
                raise ValueError(f"Unexpected query inventory in {name}")
        run_logged(["lake", "env", "lean", "--version"], root, out / "lean-version.log")
        command = ["lake", "build"] + (["ATLExecutable"] if args.scope == "compiler" else [])
        run_logged(command, root, out / "build.log")
        for name, expected in checked:
            text = run_logged(["lake", "env", "lean", name], root, out / (Path(name).stem + ".log"))
            report["axioms"].update(inspect_axioms(text, expected))
        if any(digest(root / name) != h for name, h in hashes.items()):
            raise RuntimeError("Tracked verification inputs changed during the check; inspect before retrying")
        check_package(root, check_used_dependencies=True)
        report["status"] = "passed"
    except (OSError, subprocess.SubprocessError, RuntimeError, ValueError) as exc:
        report["error"] = str(exc)
        print(f"\nFAILED: {exc}", file=sys.stderr)
    finally:
        (out / "report.json").write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
        print(f"\nEvidence directory: {out}", flush=True)
    if report["status"] != "passed":
        return 1
    print(f"CHECKED {len(report['axioms'])} selected declarations: no dependencies outside the allowlist.")
    print("For the hypotheses and scope of the results, see docs/RESULTS.md.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
