"""Assemble the credited V#7, V#9, V#44 v2 bundles (lean/VT/Deps/*.json, from git archive) into
one Lean file, each bundle wrapped in `namespace B_<sha256 of its JSON>` as the bundles' own
cross-references (`_root_.B_<hash>...`) expect. Verifies every hash first; exits 1 on mismatch.
Usage: python3 -I assemble_deps.py <Deps dir> <out.lean>"""
import hashlib, json, os, sys

EXPECTED = [  # order matters: each bundle may only reference earlier ones
    ("V#7", "V7.json", "bde7b6f485dd2aa98d66e3e408f833145ec25c74a1b5bcd20c644e2ea0794a0e"),
    ("V#9", "V9.json", "9a7deca7d89fec364c3c0c394cfe7217f9c2bb60521ae6760d99d7c4915d5197"),
    ("V#44", "V44.json", "2c99ddcdd542e3179faee12f6853386690aafa38ed94c95895b843fd934889f9"),
]
FORBIDDEN = ["sorry", "admit", "native_decide", "bv_decide", "implemented_by", "@[extern"]

deps_dir, out = sys.argv[1], sys.argv[2]
imports, parts, tail, ok, seen = [], [], [], True, set()
for ident, fname, want in EXPECTED:
    raw = open(os.path.join(deps_dir, fname), "rb").read()
    got = hashlib.sha256(raw).hexdigest()
    print(f"{ident} {fname} sha256 {got} {'OK' if got == want else 'MISMATCH want ' + want}")
    ok &= got == want
    d = json.loads(raw)
    for dep in d.get("dependencies", []):
        h = dep["bundle_hash"]
        print(f"  {ident} declares dependency {dep['id']} bundle_hash {h} "
              f"{'present' if h in seen else 'MISSING'}")
        ok &= h in seen
    src = d["source"]
    for tok in FORBIDDEN:
        if tok in src:
            print(f"  {ident} FORBIDDEN token {tok!r} in source"); ok = False
    for line in src.splitlines():
        if line.lstrip().startswith("axiom "):
            print(f"  {ident} FORBIDDEN axiom declaration: {line.strip()}"); ok = False
    for i in d["imports"]:
        if i not in imports: imports.append(i)
    ns = "B_" + got
    parts.append(f"namespace {ns}\n\n{src}\n\nend {ns}\n")
    thm = f"{ns}.{d['theorem']}"
    tail.append(f"#check @{thm}\n#print axioms {thm}\n#vt_used_deps {thm}\n")
    seen.add(got)

meta = r'''
open Lean Elab Command in
/-- List the theorems (propositions) of *other* bundles that a bundle theorem uses, transitively through its own
bundle (traversal stays inside `B_*` namespaces, so Mathlib is not walked). -/
elab "#vt_used_deps " id:ident : command => do
  let env ← getEnv
  let root := id.getId
  let bundleOf (n : Name) : Option String :=
    let s := ((privateToUserName? n).getD n).getRoot.toString
    if s.startsWith "B_" then some s else none
  let own := bundleOf root
  let mut seen : NameSet := {}
  let mut todo : Array Name := #[root]
  let mut out : Array Name := #[]
  while 0 < todo.size do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    match bundleOf n with
    | none => pure ()
    | some b =>
      if let some ci := env.find? n then
        if some b != own && ci matches .thmInfo _ then out := out.push n
        for c in ci.getUsedConstantsAsSet do todo := todo.push c
  let sorted := out.qsort (fun a b => a.toString < b.toString)
  logInfo m!"{root} uses these theorems of other bundles ({sorted.size}): {sorted.toList}"
'''
with open(out, "w") as f:
    f.write("".join(f"import {i}\n" for i in imports))
    # Silence style/deprecation linters only (no effect on what is proved), so the log shows results.
    f.write("set_option linter.deprecated false\nset_option linter.unusedVariables false\n"
            "set_option linter.unusedSimpArgs false\n" + meta + "\n")
    f.write("\n".join(parts) + "\n" + "\n".join(tail))
print("assembled", out, "imports", imports)
sys.exit(0 if ok else 1)
