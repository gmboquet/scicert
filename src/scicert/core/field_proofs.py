"""Select and audit topic-specific proofs from a computational science catalog.

Inputs must be a trusted local GeoLean checkout and a reviewed catalog.
The result concerns theorem dependencies only. Numerical and empirical
acceptance need their own evidence.
"""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from .lean_audit import ALLOWED, axiom_reports
from .lean_imports import source_imports


_IDENTIFIER = re.compile(r"GeoLean(?:\.[A-Za-z_][A-Za-z0-9_]*)+")
_COMMIT = re.compile(r"[0-9a-f]{40}")


def select(catalog, *, topic=None, study=None):
    """Resolve a complete set of declarations, including shared results once."""
    if catalog["schema"] != "scicert-field-proofs/1":
        raise ValueError("Unknown field catalog schema")
    if not _COMMIT.fullmatch(catalog["geolean_revision"]):
        raise ValueError("Missing GeoLean revision")
    subjects = {}
    for item in catalog["studies"]:
        key = item["id"]
        if not key or key in subjects or item["topic"] not in catalog["topics"]:
            raise ValueError(f"Invalid or duplicate study {key!r}")
        if not item["scope"].strip() or not item["report"].strip():
            raise ValueError(f"Missing scope or report for {key}")
        subjects[key] = item
    selected = {
        k for k, item in subjects.items()
        if (topic is None or topic == item["topic"]) and (study is None or study == k)
    }
    if not selected:
        raise ValueError("No studies match the selection")
    if len(catalog["proofs"]) != catalog["proof_count"]:
        raise ValueError("Incomplete proof roster")
    all_proofs, result = {}, []
    for proof in catalog["proofs"]:
        name, targets = proof["theorem"], proof["studies"]
        if not all(_IDENTIFIER.fullmatch(n) for n in (name, proof["module"])):
            raise ValueError(f"Invalid GeoLean name in {proof!r}")
        if (name in all_proofs or not isinstance(targets, list) or not targets
                or len(targets) != len(set(targets)) or set(targets) - subjects.keys()):
            raise ValueError(f"Duplicate declaration or invalid study links for {name}")
        axioms = proof["axioms"]
        if not isinstance(axioms, list) or sorted(set(axioms)) != axioms or set(axioms) - ALLOWED:
            raise ValueError(f"Invalid axiom set for {name}")
        all_proofs[name] = proof
        if selected.intersection(targets):
            result.append(proof)
    for key, item in subjects.items():
        primary = all_proofs.get(item["primary"])
        if primary is None or key not in primary["studies"]:
            raise ValueError(f"Missing primary proof for {key}")
    return result


def lean_source(proofs):
    """Build one import and one axiom query per distinct module and theorem."""
    if not proofs or any(not _IDENTIFIER.fullmatch(row[k]) for row in proofs for k in ("module", "theorem")):
        raise ValueError("Expected a nonempty sequence of GeoLean declarations")
    modules = sorted({row["module"] for row in proofs})
    return "".join(f"import {module}\n" for module in modules) + "".join(
        f"#print axioms {row['theorem']}\n" for row in proofs
    )


def check_observations(proofs, text):
    """Require one exact dependency report per declaration, including empty sets."""
    for row in proofs:
        name = row["theorem"]
        expected = frozenset(row["axioms"])
        if expected - ALLOWED or axiom_reports(text, name) != [expected]:
            raise ValueError(f"Missing, repeated or changed axiom report for {name}")


def audit(repo, revision, proofs):
    """Compile selected public declarations against their pinned source closure."""
    query_text = lean_source(proofs)

    def run(*args):
        return subprocess.check_output(args, cwd=repo)

    if not _COMMIT.fullmatch(revision) or run("git", "rev-parse", "HEAD").decode().strip() != revision:
        raise ValueError(f"Expected GeoLean revision {revision}")

    def pinned(path):
        raw = (repo / path).read_bytes()
        if run("git", "show", f"{revision}:{path}") != raw:
            raise ValueError(f"Uncommitted proof input {path}")
        return raw

    for filename in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
        pinned(filename)
    modules = {p["module"] for p in proofs}
    pending, visited = list(modules), set()
    while pending:
        module = pending.pop()
        if module in visited:
            continue
        visited.add(module)
        raw = pinned("lean/" + module.replace(".", "/") + ".lean")
        pending.extend(m for m in source_imports(raw) if m == "GeoLean" or m.startswith("GeoLean."))
    run("lake", "build", *sorted(modules))
    with TemporaryDirectory() as directory:
        query = Path(directory) / "FieldProofs.lean"
        query.write_text(query_text, encoding="utf-8")
        output = run("lake", "env", "lean", f"--root={directory}", str(query))
    check_observations(proofs, output.decode())
    return {
        "geolean_revision": revision,
        "mathlib_revision": run("git", "-C", ".lake/packages/mathlib", "rev-parse", "HEAD").decode().strip(),
        "lean": run("lake", "env", "lean", "--version").decode().strip(),
        "checked_declarations": len(proofs),
        "imported_sources": len(visited),
        "output_sha256": sha256(output).hexdigest(),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("catalog", type=Path)
    parser.add_argument("--topic")
    parser.add_argument("--study")
    action = parser.add_mutually_exclusive_group()
    action.add_argument("--emit-lean", action="store_true")
    action.add_argument("--geolean", type=Path, help="Build and audit in a trusted local checkout")
    args = parser.parse_args()
    raw = args.catalog.read_bytes()
    catalog = json.loads(raw)
    rows = select(catalog, topic=args.topic, study=args.study)
    if args.emit_lean:
        print(lean_source(rows), end="")
    elif args.geolean:
        result = audit(args.geolean.resolve(), catalog["geolean_revision"], rows)
        result.update(catalog_sha256=sha256(raw).hexdigest(), topic=args.topic, study=args.study)
        print(json.dumps(result, sort_keys=True, indent=2))
    else:
        for proof in rows:
            print(proof["module"], proof["theorem"], ",".join(proof["studies"]), sep="\t")


if __name__ == "__main__":
    main()
