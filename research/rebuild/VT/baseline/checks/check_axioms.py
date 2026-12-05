"""Policy check over Lean output logs: every `#print axioms` result must use only propext,
Classical.choice, Quot.sound; no `sorry` warnings; expected number of axiom reports per log.
Usage: python3 -I check_axioms.py <log>:<expected count> ..."""
import re, sys
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
ok = True
for arg in sys.argv[1:]:
    path, want = arg.rsplit(":", 1)
    text = open(path, encoding="utf-8", errors="replace").read()
    reps = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text, re.S)
    none = re.findall(r"'([^']+)' does not depend on any axioms", text)
    for name, axs in reps:
        axl = [a.strip() for a in axs.replace("\n", " ").split(",") if a.strip()]
        bad = [a for a in axl if a not in ALLOWED]
        short = name if len(name) < 90 else name[:40] + "…" + name[-40:]
        print(f"  axioms {short}: [{', '.join(axl)}] {'OK' if not bad else 'REJECT ' + str(bad)}")
        ok &= not bad
    for name in none:
        print(f"  axioms {name}: none OK")
    n = len(reps) + len(none)
    if n != int(want):
        print(f"  {path}: {n} axiom reports, expected {want}: REJECT"); ok = False
    if re.search(r"declaration uses 'sorry'|sorryAx", text):
        print(f"  {path}: sorry found: REJECT"); ok = False
print("axiom policy:", "PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)
