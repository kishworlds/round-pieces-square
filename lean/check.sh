#!/bin/sh
# Builds the project, compares the axioms of the main results with results/axioms.txt, and searches the sources for `sorry`, `axiom` and
# `native_decide`.  Usage: ./check.sh   (after `lake exe cache get`)
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
echo "lake build ..."
lake build > "$tmp/build.txt" 2>&1 || { tail -40 "$tmp/build.txt"; echo "BUILD FAILED (log: $tmp/build.txt)"; exit 1; }
grep 'depends on axioms' "$tmp/build.txt" | sed "s/^[^']*//" | LC_ALL=C sort > "$tmp/axioms.txt"
cmp "$tmp/axioms.txt" results/axioms.txt
echo "axioms: $(wc -l < "$tmp/axioms.txt" | tr -d ' ') theorems, as in results/axioms.txt"
# comments may contain these words; a use in the code would be at the beginning of a line or a term
if grep -rnE '(^|[^`A-Za-z_])(sorry|native_decide|admit)([^`A-Za-z_]|$)|^ *(axiom|opaque|unsafe) |implemented_by|debug\.skipKernelTC' RoundLean RoundLean.lean; then
  echo "FOUND a forbidden word"; exit 1
fi
echo "no sorry, no axiom, no native_decide in RoundLean/"
echo "ALL LEAN CHECKS PASSED"
