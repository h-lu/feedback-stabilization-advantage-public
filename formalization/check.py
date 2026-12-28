#!/usr/bin/env python3
"""Rebuild one proof group and audit all frozen targets (not Challenge stubs)."""
import csv
import json
import pathlib
import re
import subprocess
import sys
import tempfile

root = pathlib.Path(__file__).resolve().parent
configurations = {
    row["topic"]: row for row in csv.DictReader(
        (root / "verification/groups.tsv").open(), delimiter="\t")
}
if len(sys.argv) not in (2, 3) or sys.argv[1] not in configurations:
    raise SystemExit("Usage: python3 check.py GROUP [--imports]")
group = sys.argv[1]
cfg = json.loads((root / configurations[group]["config"]).read_text())
module = cfg["solution_module"]
names = cfg["theorem_names"]
permitted = set(cfg["permitted_axioms"])
assert len(names) == int(configurations[group]["targets"])
assert set(names) == {
    row["name"] for row in csv.DictReader(
        (root / "verification/targets.tsv").open(), delimiter="\t")
    if row["topic"] == group
}
assert permitted == {"propext", "Quot.sound", "Classical.choice"}

if len(sys.argv) == 3:
    assert sys.argv[2] == "--imports"
    seen, external = set(), set()
    def visit(m):
        if m in seen:
            return
        seen.add(m)
        source = root / (m.replace(".", "/") + ".lean")
        if not source.is_file():
            if m == "Mathlib" or m.startswith("Mathlib."):
                external.add(m)
            return
        for dep in re.findall(r"(?m)^(?:(?:public|meta|private) )*import (?:all )?([\w.]+)", source.read_text()):
            visit(dep)
    visit(module)
    print("\n".join(sorted(external)))
    sys.exit(0)

subprocess.run(["lake", "build", "+" + module + ":olean"], cwd=root, check=True)
with tempfile.TemporaryDirectory() as tmp:
    probe = pathlib.Path(tmp) / "Audit.lean"
    probe.write_text("import " + module + "\n" + "".join(
        "#print axioms " + name + "\n" for name in names))
    result = subprocess.run(["lake", "env", "lean", str(probe)], cwd=root,
                            text=True, capture_output=True)
    print(result.stdout, end="")
    print(result.stderr, end="", file=sys.stderr)
    result.check_returncode()
    checked = {}
    for line in result.stdout.splitlines():
        match = re.fullmatch(r"'([^']+)' depends on axioms: \[(.*)\]", line)
        if match:
            checked[match[1]] = set(filter(None, (x.strip() for x in match[2].split(","))))
        else:
            empty = re.fullmatch(r"'([^']+)' does not depend on any axioms", line)
            if empty:
                checked[empty[1]] = set()
    if set(checked) != set(names):
        raise SystemExit("Missing or unexpected theorem reports")
    for n, axioms in checked.items():
        if not axioms <= permitted:
            raise SystemExit(f"Unpermitted axioms for {n}: {axioms - permitted}")
print(f"{group}: passed {len(names)} frozen targets")
