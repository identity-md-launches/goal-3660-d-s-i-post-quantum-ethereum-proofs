"""Independent reconstruction of the VA v2 bundle (does not reuse lean/VA/checks/prepare_bundle.py).

usage: reconstruct_bundle.py <archived lean/VA dir> <expected sha256> <out Packaged.lean>
Checks: exact v2 field set, version 2, no dependencies, selected theorem VA.result, Mathlib-only
imports, imports+source reproduce the standalone file byte for byte, bundle sha256 as pinned,
forbidden tokens absent. Writes the namespaced replay file the v6 runner shape uses."""
import hashlib, json, re, sys
from pathlib import Path

src_dir, expected, out = Path(sys.argv[1]), sys.argv[2], Path(sys.argv[3])
raw = (src_dir / "VA.bundle.json").read_bytes()
standalone = (src_dir / "SphincsVerifierConformance.lean").read_text(encoding="utf-8")
errors = []
digest = hashlib.sha256(raw).hexdigest()
if digest != expected: errors.append(f"bundle sha256 {digest} != pinned {expected}")
b = json.loads(raw)
if sorted(b) != ["dependencies", "imports", "source", "theorem", "version"]: errors.append(f"fields {sorted(b)}")
if b.get("version") != 2: errors.append("version is not 2")
if b.get("dependencies") != []: errors.append("dependencies not empty")
if b.get("theorem") != "VA.result": errors.append("selected theorem is not VA.result")
bad_imports = [i for i in b["imports"] if not i.startswith("Mathlib.")]
if bad_imports: errors.append(f"non-Mathlib imports {bad_imports}")
head = "".join(f"import {i}\n" for i in b["imports"])
if head + "\n" + b["source"] + "\n#print axioms VA.result\n" != standalone:
    errors.append("imports+source do not reproduce SphincsVerifierConformance.lean byte for byte")
code = re.sub(r"--[^\n]*|/-.*?-/", "", b["source"], flags=re.S)
for tok in ["sorry", "admit", "native_decide", "bv_decide", "implemented_by", "extern", "unsafe"]:
    if re.search(r"\b" + tok + r"\b", code): errors.append(f"forbidden token {tok}")
if re.search(r"^\s*(axiom|opaque)\b", code, flags=re.M): errors.append("axiom/opaque declaration")
print(f"bundle sha256: {digest}")
print(f"imports: {b['imports']}")
print(f"selected theorem: {b['theorem']}; dependencies: {b['dependencies']}")
print(f"bytes: bundle JSON {len(raw)}, Lean body {len(b['source'].encode())}, standalone {len(standalone.encode())}")
if errors:
    for e in errors: print("ERROR:", e)
    sys.exit(1)
ns = "B_" + digest
out.write_text(f"{head}\nnamespace {ns}\n\n{b['source']}\nend {ns}\n\n#print axioms {ns}.VA.result\n", encoding="utf-8")
print(f"packaged theorem: {ns}.VA.result -> {out.name}")
