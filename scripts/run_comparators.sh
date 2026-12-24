#!/bin/bash
# Run leanprover/comparator (Lean kernel replay and nanoda) on the pairs of the three audit folders, one after the other.
# Build them first: `lake build IntegerRigidity IntegerRigidityAudit RapidDecay RapidDecayAudit RigidityZeroSets
# RigidityZeroSetsAudit`.
# The tools are found through COMPARATOR_BIN, COMPARATOR_LANDRUN, COMPARATOR_LEAN4EXPORT and COMPARATOR_NANODA.
# Exit 0 only if for every pair the comparator prints `Your solution is okay!` and nanoda accepts the solution.
# One line of result for each pair; a missing pair is a failure.
LIBRARIES="IntegerRigidity RapidDecay RigidityZeroSets"
set -u
cd "$(dirname "$0")/.."
: "${COMPARATOR_BIN:=$HOME/tools/comparator/.lake/build/bin/comparator}"
: "${COMPARATOR_LANDRUN:=$HOME/tools/bin/landrun}"
: "${COMPARATOR_LEAN4EXPORT:=$HOME/tools/lean4export/.lake/build/bin/lean4export}"
: "${COMPARATOR_NANODA:=$HOME/tools/nanoda_lib/target/release/nanoda_bin}"
: "${COMPARATOR_LOGS:=.lake/comparator-logs}"
export COMPARATOR_LANDRUN COMPARATOR_LEAN4EXPORT COMPARATOR_NANODA
for t in "$COMPARATOR_BIN" "$COMPARATOR_LANDRUN" "$COMPARATOR_LEAN4EXPORT" "$COMPARATOR_NANODA"; do
  [ -x "$t" ] || { echo "missing executable: $t"; exit 2; }
done
mkdir -p "$COMPARATOR_LOGS"
failed=0
for lib in $LIBRARIES; do
  a="${lib}Audit"; log="$COMPARATOR_LOGS/$a.log"; t0=$(date +%s)
  if [ ! -f "$a/comparator.json" ]; then echo "$a: MISSING"; failed=1; continue; fi
  lake env "$COMPARATOR_BIN" "$a/comparator.json" < /dev/null > "$log" 2>&1; rc=$?
  dt=$(( $(date +%s) - t0 ))
  if [ $rc = 0 ] && grep -Fxq 'Your solution is okay!' "$log" && grep -q 'nanoda kernel accepts the solution' "$log"; then
    echo "$a: OK (${dt} s)"
  else
    echo "$a: FAILED rc=$rc (${dt} s), log $log"; tail -5 "$log"; failed=1
  fi
done
exit $failed
