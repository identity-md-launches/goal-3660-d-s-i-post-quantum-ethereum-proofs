#!/usr/bin/env python3
"""Offline policy checks for the K32 baseline replay (run with `python3 -I`).

Subcommands (each prints PASS/FAIL lines and exits 1 on any FAIL):
  scan FILE...             reject sorry / admit / native_decide / bv_decide / `axiom` decls
                           (comments and string literals are stripped first)
  spec SPEC_JSON LEAN      PolyRMFE body and imports of LEAN equal the spec bundle's
  coredefs LEAN CORE       clmul / decode / check in CORE equal those in LEAN (ℕ ↔ Nat)
  axioms LOG...            every `depends on axioms: [...]` line uses only the allowed three;
                           no `sorryAx`; prints a per-declaration table
"""
import json
import re
import sys

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = ["sorry", "admit", "native_decide", "bv_decide", "Lean.ofReduceBool", "implemented_by", "extern"]


def strip_comments(src: str) -> str:
    out, i, n, depth = [], 0, len(src), 0
    while i < n:
        if depth == 0 and src.startswith("--", i):
            j = src.find("\n", i)
            i = n if j < 0 else j
            continue
        if src.startswith("/-", i):
            depth += 1
            i += 2
            continue
        if depth > 0 and src.startswith("-/", i):
            depth -= 1
            i += 2
            continue
        if depth == 0 and src[i] == '"':
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == "\\" else 1
            out.append('""')
            i = j + 1
            continue
        if depth == 0:
            out.append(src[i])
        i += 1
    return "".join(out)


def cmd_scan(files):
    bad = 0
    for f in files:
        code = strip_comments(open(f, encoding="utf-8").read())
        hits = []
        for tok in FORBIDDEN:
            for m in re.finditer(r"(?<![\w.])" + re.escape(tok) + r"(?![\w])", code):
                line = code.count("\n", 0, m.start()) + 1
                hits.append(f"{tok}@{line}")
        for m in re.finditer(r"^\s*(private\s+|protected\s+)?axiom\s", code, re.M):
            hits.append("axiom-decl@%d" % (code.count("\n", 0, m.start()) + 1))
        if hits:
            bad += 1
            print(f"FAIL scan {f}: {', '.join(hits)}")
        else:
            print(f"PASS scan {f}: no sorry/admit/native_decide/bv_decide/axiom/extern")
    return bad


def norm(s: str) -> str:
    return re.sub(r"\s+", " ", s).strip()


def cmd_spec(spec, lean):
    d = json.load(open(spec, encoding="utf-8"))
    src = d["source"]
    m = re.search(r"def PolyRMFE \(k d : ℕ\) : Prop :=.*?u \* v", src, re.S)
    body = m.group(0)
    lsrc = open(lean, encoding="utf-8").read()
    bad = 0
    if norm(body) in norm(lsrc):
        print("PASS spec: K32Exact.PolyRMFE body is verbatim Keccak.PolyRMFE (spec bundle section 4)")
    else:
        bad += 1
        print("FAIL spec: PolyRMFE body differs from the spec bundle")
    imps = re.findall(r"^import (\S+)", lsrc, re.M)
    if sorted(imps) == sorted(d["imports"]):
        print("PASS spec: imports equal the spec bundle imports: " + ", ".join(d["imports"]))
    else:
        bad += 1
        print(f"FAIL spec: imports {imps} != bundle {d['imports']}")
    print("INFO spec: bundle version=%s theorem=%r" % (d.get("version"), str(d.get("theorem"))[:120]))
    return bad


def defs(src, names):
    res = {}
    for nm in names:
        m = re.search(r"^def " + nm + r" .*?(?=^\S|\Z)", src, re.S | re.M)
        res[nm] = norm(m.group(0).replace("ℕ", "Nat")) if m else None
    return res


def cmd_coredefs(lean, core):
    names = ["clmul", "decode", "check"]
    a = defs(open(lean, encoding="utf-8").read(), names)
    b = defs(open(core, encoding="utf-8").read(), names)
    bad = 0
    for nm in names:
        if a[nm] and a[nm] == b[nm]:
            print(f"PASS coredefs: {nm} in CoreCheck.lean is the K32Exact definition (ℕ written Nat)")
        else:
            bad += 1
            print(f"FAIL coredefs: {nm} differs\n  K32Exact: {a[nm]}\n  CoreCheck: {b[nm]}")
    return bad


def cmd_axioms(logs):
    bad, seen = 0, 0
    for f in logs:
        for line in open(f, encoding="utf-8", errors="replace"):
            m = re.match(r"'(.+)' depends on axioms: \[(.*)\]", line.strip())
            m0 = re.match(r"'(.+)' does not depend on any axioms", line.strip())
            if m0:
                seen += 1
                print(f"PASS axioms {m0.group(1)}: none")
            if not m:
                continue
            seen += 1
            ax = [x.strip() for x in m.group(2).split(",") if x.strip()]
            extra = [x for x in ax if x not in ALLOWED]
            if extra:
                bad += 1
                print(f"FAIL axioms {m.group(1)}: {ax} (outside allowed: {extra})")
            else:
                print(f"PASS axioms {m.group(1)}: {ax}")
    if seen == 0:
        bad += 1
        print("FAIL axioms: no #print axioms output found")
    return bad


def main(argv):
    cmd, args = argv[1], argv[2:]
    fn = {"scan": lambda: cmd_scan(args), "spec": lambda: cmd_spec(*args),
          "coredefs": lambda: cmd_coredefs(*args), "axioms": lambda: cmd_axioms(args)}[cmd]
    return 1 if fn() else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
