"""Check the VA bundle against its standalone source and emit a replay file."""
import argparse
import hashlib
import json
from pathlib import Path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="new Lean file in the scratch project")
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[1]
    bundle_bytes = (root / "VA.bundle.json").read_bytes()
    source_bytes = (root / "SphincsVerifierConformance.lean").read_bytes()
    bundle = json.loads(bundle_bytes)
    if set(bundle) != {"version", "imports", "source", "theorem", "dependencies"}:
        parser.error("unexpected v2 bundle fields")
    if bundle["version"] != 2 or bundle["dependencies"] != []:
        parser.error("expected a v2 bundle with no artifact dependencies")
    if bundle["theorem"] != "VA.result":
        parser.error("unexpected selected theorem")
    imports = bundle["imports"]
    if not imports or any(not name.startswith("Mathlib.") for name in imports):
        parser.error("expected Mathlib imports only")
    headers = "".join(f"import {name}\n" for name in imports)
    body = bundle["source"]
    if source_bytes.decode("utf-8") != headers + "\n" + body + "\n#print axioms VA.result\n":
        parser.error("bundle differs from the standalone source")

    digest = hashlib.sha256(bundle_bytes).hexdigest()
    namespace = "B_" + digest
    theorem = namespace + "." + bundle["theorem"]
    with args.output.open("x", encoding="utf-8", newline="\n") as output:
        output.write(f"{headers}\nnamespace {namespace}\n\n{body}\n"
                     f"end {namespace}\n\n#print axioms {theorem}\n")
    print(f"Standalone Lean source: {len(source_bytes)} bytes")
    print(f"Bundle Lean body: {len(body.encode('utf-8'))} bytes")
    print(f"Bundle JSON: {len(bundle_bytes)} bytes")
    print(f"Bundle SHA-256: {digest}")
    print(f"Packaged theorem: {theorem}")


if __name__ == "__main__":
    main()
