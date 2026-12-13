#!/usr/bin/env python3
"""Build the library, audit every root axiom query, and check the saved report."""
from argparse import ArgumentParser
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
MODULE = ROOT / "TwoPrimeWindows.lean"
REPORT = ROOT / "checks" / "lean.txt"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
RECORD = re.compile(
    r"'([^'\n]+)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)"
)


def validate(source, text):
    queries = re.findall(r"^#print axioms (\S+)\s*$", source, flags=re.MULTILINE)
    matches = RECORD.findall(text)
    if not queries or len(matches) != len(queries):
        raise ValueError(f"Expected {len(queries)} axiom reports, got {len(matches)}")
    if RECORD.sub("", text).strip():
        raise ValueError("Unexpected diagnostic in axiom report")
    seen = set()
    for query, (name, deps) in zip(queries, matches):
        if name != query and name != "LocalTransfer.Dyadic.Profile." + query:
            raise ValueError(f"Expected {query}, got {name}")
        if name in seen:
            raise ValueError("Duplicate query for " + name)
        seen.add(name)
        extra = {a.strip() for a in deps.split(",") if a.strip()} - ALLOWED
        if extra:
            raise ValueError(f"Unexpected axioms for {name}: {sorted(extra)}")
    return len(seen)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true",
                        help="save a freshly validated report after a change")
    args = parser.parse_args()
    subprocess.run(["lake", "build"], cwd=ROOT, check=True)
    result = subprocess.run(["lake", "env", "lean", MODULE.name], cwd=ROOT,
                            stdout=subprocess.PIPE, text=True, encoding="utf-8")
    if result.returncode:
        sys.stderr.write(result.stdout)
        raise SystemExit(result.returncode)
    count = validate(MODULE.read_text(encoding="utf-8"), result.stdout)
    if args.write:
        REPORT.write_text(result.stdout, encoding="utf-8")
    elif REPORT.read_text(encoding="utf-8") != result.stdout:
        raise SystemExit("Report differs from checks/lean.txt")
    print(f"PASS {count} distinct Lean axiom checks")


if __name__ == "__main__":
    main()
