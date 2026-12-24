#!/usr/bin/env python3
"""For each library, fail unless Challenge.lean and Solution.lean of its audit folder have the same theorem headers in
the same order, comparator.json names these modules and exactly these theorems, and the challenge depends on nothing but
Mathlib. One line for each pair; a missing pair is a failure."""
import json, pathlib, re, sys
LIBRARIES = ["IntegerRigidity", "RapidDecay", "RigidityZeroSets"]
ROOT = pathlib.Path(__file__).resolve().parent.parent

def check(lib):
    A = lib + "Audit"
    D = ROOT / A
    head = lambda f: re.findall(r"^theorem (.*?) := by$", (D / f).read_text(), re.M | re.S)
    try:
        c, s = head("Challenge.lean"), head("Solution.lean")
        cfg = json.loads((D / "comparator.json").read_text())
        imports = [re.findall(r"^import (\S+)", (D / f).read_text(), re.M)
                   for f in ("Challenge.lean", "Vocabulary/Statements.lean", "Vocabulary/Percolation.lean")]
    except FileNotFoundError as e:
        print(f"pair {lib}: MISSING ({e.filename})"); return False
    names = [A + "." + re.split(r"[ .(:\n]", h)[0] for h in c]
    good = (bool(c) and c == s and cfg["theorem_names"] == names and cfg["enable_nanoda"] is True
            and cfg["challenge_module"] == A + ".Challenge" and cfg["solution_module"] == A + ".Solution"
            and imports == [[A + ".Vocabulary.Statements"], [A + ".Vocabulary.Percolation"], ["Mathlib"]])
    print(f"pair {lib}: {'OK' if good else 'DIFFERENT'} ({len(c)} theorems)"); return good

sys.exit(not all([check(lib) for lib in LIBRARIES]))
