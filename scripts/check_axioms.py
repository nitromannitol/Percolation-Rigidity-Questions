#!/usr/bin/env python3
"""Library by library, print the axioms of every theorem and lemma and fail unless each depends only on propext,
Classical.choice and Quot.sound. Theorems inside a namespace, private ones excepted, are found by reading the sources.
Without argument all libraries are checked, each in a Lean file of its own. `LIBRARY` checks one;
`--write FILE LIBRARY` writes the Lean file and stops; `--read FILE LIBRARY` checks a saved output of Lean."""
import pathlib, re, subprocess, sys
LIBRARIES = ["IntegerRigidity", "RapidDecay", "RigidityZeroSets"]
# theorems of a required library that a proof uses; they get their own lines
EXTRA = {"RigidityZeroSets": ["StationaryHarmonic.Planarity.planar_bipartite_bound"]}
D = pathlib.Path(__file__).resolve().parent.parent

def source(lib):
    names, mods = [], []
    for f in sorted((D / lib).rglob("*.lean")):
        stack = []
        mods.append(".".join(f.relative_to(D).with_suffix("").parts))
        for line in re.sub(r"/-.*?-/", "", f.read_text(), flags=re.S).splitlines():  # comments left out
            if m := re.match(r"(?:noncomputable )?(namespace|section)(?: (\S+))?\s*$", line):
                stack.append((m.group(1), m.group(2) or "")); continue
            if re.match(r"end(?: \S+)?\s*$", line):
                if stack: stack.pop()
                continue
            if m := re.match(r"(?:@\[[^\]]*\]\s*)?(?:protected\s+)?(?:theorem|lemma) ([^\s:({\[]+)", line):
                names.append(".".join([n for k, n in stack if k == "namespace"] + [m.group(1)]))
    if not names: sys.exit(f"axioms: {lib}: nothing checked")
    names += EXTRA.get(lib, [])
    return names, "".join(f"import {m}\n" for m in mods) + "".join(f"#print axioms {n}\n" for n in names)

def check(lib, names, out):
    ok, seen, bad = {"propext", "Classical.choice", "Quot.sound"}, 0, []
    for m in re.finditer(r"'(\S+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", out):
        seen += 1
        extra = {a.strip() for a in (m.group(2) or "").split(",") if a.strip()} - ok
        if extra: bad.append(f"{m.group(1)}: {sorted(extra)}")
    if seen != len(names): print(f"axioms: {lib}: expected {len(names)} reports, got {seen}\n{out[-1500:]}"); return False
    if bad: print(f"axioms: {lib}: BAD " + "; ".join(bad)); return False
    print(f"axioms: {lib}: OK ({seen} theorems)", flush=True); return True

args = sys.argv[1:]
if args[:1] in (["--write"], ["--read"]):
    mode, path, lib = args
    assert lib in LIBRARIES, lib
    names, src = source(lib)
    if mode == "--write": pathlib.Path(path).write_text(src); sys.exit(0)
    sys.exit(not check(lib, names, pathlib.Path(path).read_text()))
good = True
for lib in args or LIBRARIES:
    assert lib in LIBRARIES, lib
    names, src = source(lib)
    tmp = D / ".lake" / f"AxiomsCheck{lib}.lean"; tmp.write_text(src)
    r = subprocess.run(["lake", "env", "lean", str(tmp)], cwd=D, capture_output=True, text=True)
    good &= check(lib, names, r.stdout + r.stderr)
sys.exit(not good)
