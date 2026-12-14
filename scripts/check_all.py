#!/usr/bin/env python3
"""Run the exact arithmetic checks and compare their complete reports."""
from pathlib import Path
import difflib
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
NAMES = (
    "middle_sampling",
    "window_law",
    "rectangular_windows",
    "window_shadows",
    "recurrent_windows",
    "optimal_sampling",
    "cuts",
    "tree",
    "paired",
    "recovery",
    "partial",
    "phases",
    "words",
    "registers",
    "returns",
    "marked",
    "completion",
    "factors",
    "scalar",
    "spectrum",
    "row_information",
    "finite_rectangles",
    "general_windows",
    "gap_structure",
    "cubic_windows",
)


def main():
    for name in NAMES:
        path = ROOT / "scripts" / ("check_" + name + ".py")
        reference = ROOT / "checks" / (name + ".txt")
        current = subprocess.run([sys.executable, "-B", str(path)], cwd=ROOT,
                                 check=True, stdout=subprocess.PIPE,
                                 text=True, encoding="utf-8").stdout
        expected = reference.read_text(encoding="utf-8")
        if expected != current:
            print("".join(difflib.unified_diff(expected.splitlines(True),
                                               current.splitlines(True),
                                               fromfile=str(reference),
                                               tofile="fresh run")))
            raise SystemExit("Report mismatch for " + name)
        print("PASS", name, flush=True)


if __name__ == "__main__":
    main()
