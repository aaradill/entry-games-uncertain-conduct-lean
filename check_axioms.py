"""Reads the output of AxiomCheck.lean and checks that only Lean's standard axioms appear."""
import re
import sys

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
text = open(sys.argv[1], encoding="utf-8").read()
expected = len(re.findall(r"^#print axioms", open("AxiomCheck.lean", encoding="utf-8").read(), re.M))
none = len(re.findall(r"does not depend on any axioms", text))
lists = re.findall(r"depends on axioms: \[([^\]]*)\]", text)
bad = {a.strip() for l in lists for a in l.split(",")} - ALLOWED
found = none + len(lists)
print(f"{found} of {expected} results checked; other axioms: {sorted(bad) or 'none'}")
sys.exit(1 if bad or found != expected else 0)
