#!/usr/bin/env python3
"""Build the pinned library and check the transitive axioms of its public theorems."""
from pathlib import Path
import re
import subprocess


def format_axiom_traces(output):
    # Match only complete, comma-delimited lists of Lean identifiers.
    pattern = r"(?m)^('[^'\n]+' depends on axioms: \[)([\w.]+(?:,[ \n]+[\w.]+)*)(\])$"
    return re.sub(pattern, lambda match: match[1] + ", ".join(
        item.strip() for item in match[2].split(",")) + match[3], output)

root = Path(__file__).resolve().parent
allowed = {"propext", "Classical.choice", "Quot.sound"}
public = {}
for module in sorted((root / "GTAll").glob("*.lean")):
    source = module.read_text()
    namespace = re.search(r"^namespace (\S+)", source, re.MULTILINE).group(1)
    for name in re.findall(r"^theorem (\w+)", source, re.MULTILINE):
        public[f"{namespace}.{name}"] = "GTAll." + module.stem
expected = re.findall(r"^#print axioms (\S+)$", (root / "Audit.lean").read_text(), re.MULTILINE)
if set(expected) != public.keys() or len(expected) != len(public):
    raise SystemExit(f"Audit index mismatch. Missing {sorted(public.keys()-set(expected))}, extra {sorted(set(expected)-public.keys())}")
for command in [["lean", "--version"], ["lake", "build"]]:
    subprocess.run(command, cwd=root, check=True)

# Each invocation imports the modules that own this batch. The library build
# above still checks the entire umbrella. Releasing the environment after each
# batch bounds memory use on large collections of transitive axiom queries.
reported = set()
for offset in range(0, len(expected), 80):
    names = expected[offset:offset+80]
    owner_modules = sorted({public[name] for name in names})
    source = "\n".join([*(f"import {module}" for module in owner_modules),
                        *(f"#print axioms {name}" for name in names)]) + "\n"
    result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                            cwd=root, input=source, capture_output=True, text=True)
    result.stdout = format_axiom_traces(result.stdout)
    print(result.stdout, end="", flush=True)
    print(result.stderr, end="", flush=True)
    result.check_returncode()
    batch = set()
    for line in result.stdout.splitlines():
        match = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]", line)
        if match:
            name, axioms = match.groups()
            unexpected = {item.strip() for item in axioms.split(",") if item.strip()} - allowed
            if unexpected:
                raise SystemExit(f"{name} depends on unexpected axioms {sorted(unexpected)}")
        else:
            match = re.fullmatch(r"'([^']+)' does not depend on any axioms", line)
            if not match:
                continue
            name = match.group(1)
        if name in batch:
            raise SystemExit(f"Duplicate trace for {name}")
        batch.add(name)
    if batch != set(names):
        raise SystemExit(f"Trace mismatch. Missing {sorted(set(names)-batch)}, extra {sorted(batch-set(names))}")
    reported.update(batch)
if reported != public.keys():
    raise SystemExit(f"Missing axiom trace for {sorted(public.keys()-reported)}")
print(f"Verified the transitive axiom dependencies of {len(public)} public theorems.")
