"""Run inside 'lake env' after a successful build. Uses only the Python standard library."""
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent.parent
ALLOW = {"propext", "Classical.choice", "Quot.sound"}
DECL = re.compile(r"^theorem\s+(\w+)", re.M)
FORBIDDEN = re.compile(r"\b(?:sorry|admit|sorryAx|axiom|native_decide)\b")
names = []
for path in [ROOT / "Concentric4D.lean", *sorted((ROOT / "Concentric4D").glob("*.lean"))]:
    source = path.read_text(encoding="utf-8")
    hit = FORBIDDEN.search(source)
    if hit:
        sys.exit(f"Disallowed token {hit.group()} in {path.name}")
    names.extend(DECL.findall(source))
if not names or len(set(names)) != len(names):
    sys.exit("Empty or ambiguous declaration list")
commands = ["import Concentric4D"]
commands += [f"#print axioms Concentric4D.{name}" for name in names]
with tempfile.TemporaryDirectory() as temp:
    audit = Path(temp) / "Audit.lean"
    audit.write_text("\n".join(commands) + "\n", encoding="utf-8")
    result = subprocess.run(["lean", str(audit)], cwd=ROOT, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
if result.returncode:
    sys.exit(result.stdout)
found = {}
for name, deps in re.findall(
    r"'Concentric4D\.(\w+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",
    result.stdout,
):
    found[name] = {x.strip() for x in deps.split(",") if x.strip()}
if set(found) != set(names):
    sys.exit(f"Unmatched declarations {set(found) ^ set(names)}\n{result.stdout}")
for name in names:
    if found[name] - ALLOW:
        sys.exit(f"Unexpected dependency in {name} {found[name] - ALLOW}")
print(result.stdout.strip())
print(f"PASS | {len(found)} public theorems checked | {', '.join(sorted(set.union(*found.values())))}")
