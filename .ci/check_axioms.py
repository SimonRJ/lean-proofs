#!/usr/bin/env python3
"""Check the axiom report of one Lean project in this repository.

Usage: python3 .ci/check_axioms.py OUTPUT CHECKFILE [REFERENCE]

OUTPUT     the text printed by running CHECKFILE (for example
           `lake env lean AxiomCheck.lean > OUTPUT`)
CHECKFILE  the Lean file whose `#print axioms` lines made OUTPUT
REFERENCE  optional: an axiom report saved earlier in the project

It fails if any result depends on an axiom other than Lean's three standard
ones (propext, Classical.choice, Quot.sound), if `sorryAx` appears, if a
`#print axioms` line gave no report, or if a REFERENCE is given and any
result's axioms differ from it.
"""
import re
import sys

STANDARD = {"propext", "Classical.choice", "Quot.sound"}
# Names can contain apostrophes (banff_eq_banff'), so match up to the quote
# that is followed by " depends" or " does not".
PATTERN = re.compile(r"^'(.+?)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", re.M)


def reports(text):
    return {n: frozenset(a.strip() for a in (ax or "").replace("\n", " ").split(",") if a.strip())
            for n, ax in PATTERN.findall(text)}


def main(out_path, check_path, ref_path=None):
    out = open(out_path, encoding="utf-8").read()
    check = open(check_path, encoding="utf-8").read()
    expected = len(re.findall(r"^#print\s+axioms\s", check, re.M))
    found = reports(out)
    problems = []
    if "sorryAx" in out:
        problems.append("a result depends on sorryAx")
    for name, axioms in sorted(found.items()):
        extra = axioms - STANDARD
        if extra:
            problems.append(f"{name} uses non-standard axioms {sorted(extra)}")
    if len(found) < expected:
        problems.append(f"only {len(found)} axiom reports for {expected} #print axioms lines")
    if ref_path:
        ref = reports(open(ref_path, encoding="utf-8").read())
        for name, axioms in sorted(ref.items()):
            if name not in found:
                problems.append(f"{name} is in {ref_path} but was not reported now")
            elif found[name] != axioms:
                problems.append(f"{name}: now {sorted(found[name])}, before {sorted(axioms)}")
        print(f"Compared {len(ref)} results with {ref_path}")
    for name, axioms in sorted(found.items()):
        print(f"  {name}: {', '.join(sorted(axioms)) or 'no axioms'}")
    print(f"{len(found)} axiom reports, {expected} expected")
    if problems:
        print("FAILED:\n  " + "\n  ".join(problems), file=sys.stderr)
        sys.exit(1)
    print("OK: only standard axioms" + (", same as before" if ref_path else ""))


if __name__ == "__main__":
    main(*sys.argv[1:])
