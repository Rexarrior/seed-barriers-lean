#!/usr/bin/env bash
# Run after "lake build". The argument is the unmodified official Lean source.
set -euo pipefail

problem=S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube
if [[ $# != 1 || ! -f "$1" || ${1##*/} != "$problem.lean" ]]; then
  echo "Usage: bash audit_upstream.sh /path/to/OMAStatements/$problem.lean" >&2
  exit 2
fi
official_dir=$(cd "$(dirname "$1")" && pwd)
if [[ ${official_dir##*/} != OMAStatements ]]; then
  echo "Expected the source in its OMAStatements directory." >&2
  exit 2
fi
cd "$(dirname "$0")"
lean_bin=$(lake env sh -c 'command -v lean')
project_path=$(lake env printenv LEAN_PATH)
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
mkdir -p "$scratch/OMAStatements"
export LEAN_PATH="$scratch:$project_path"

# Elaborate the original upstream file in its own namespace and module.
"$lean_bin" -R "$(dirname "$official_dir")" -o "$scratch/OMAStatements/$problem.olean" "$official_dir/$problem.lean"
cat > "$scratch/OfficialType.lean" <<LEAN
import OMAStatements.$problem
def AuditedOfficialType : Prop := type_of% @OMA.$problem.main
LEAN
"$lean_bin" -R "$scratch" -o "$scratch/OfficialType.olean" "$scratch/OfficialType.lean"

cat > "$scratch/Compare.lean" <<'LEAN'
import Hypercube
import Lean

open Lean Elab Term

-- The two modules define the same names. Load upstream in an independent
-- environment and transfer only its type expression to the proof environment.
elab "official_platform_type" : term => do
  let official ← importModules #[{module := `OfficialType}] {}
  let proofEnv ← getEnv
  let ns := `OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube
  let mainName := ns.str "main"
  if proofEnv.contains mainName then
    throwError "The official conjecture is present in the proof environment"
  for shortName in ["DiffOne", "hypercube", "infectStep", "infectIter", "Percolates", "m"] do
    let n := ns.str shortName
    let some a := official.find? n | throwError "Missing upstream definition {n}"
    let some b := proofEnv.find? n | throwError "Missing project definition {n}"
    unless a.levelParams == b.levelParams && a.type == b.type &&
        a.value?.isSome && a.value? == b.value? do
      throwError "The kernel declarations of {n} differ"
  let some target := official.find? `AuditedOfficialType | throwError "Missing upstream type"
  let some mainDecl := official.find? mainName | throwError "Missing upstream theorem"
  let some body := target.value? | throwError "Missing upstream type expression"
  unless body == mainDecl.type do throwError "The extracted type differs from main's type"
  return body

theorem audit_platform_as_published : official_platform_type := Hypercube.platform_statement

#print axioms audit_platform_as_published
run_cmd do
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for n in #[`audit_platform_as_published, `Hypercube.platform_statement,
      `Hypercube.exact_five, `Hypercube.exact_minimum] do
    let deps ← collectAxioms n
    for ax in deps do
      unless allowed.contains ax do throwError "{n} depends on unexpected axiom {ax}"
LEAN
"$lean_bin" -R "$scratch" "$scratch/Compare.lean"
