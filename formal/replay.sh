#!/bin/sh
# Use an existing Mathlib build. Work entirely in a fresh directory.
set -eu
cd "$(dirname "$0")"
test "$#" -eq 1 || { echo "usage: sh replay.sh /path/to/mathlib" >&2; exit 2; }
lib=$(cd "$1" && pwd -P)
rev=fc4f59e577feb1a4956671bc04ac18aaaf8cd842
if test -e "$lib/.git"; then
    test "$(git -C "$lib" rev-parse HEAD)" = "$rev" || { echo "Expected Mathlib $rev" >&2; exit 2; }
    echo "Mathlib $rev"
fi
test -d "$lib/.lake/build/lib/lean/Mathlib"
lean --version
lean --version | grep -q 'version 4\.36\.0,'
tmp=$(mktemp -d "${TMPDIR:-/tmp}/chain-lean.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if grep -nE '(^|[^[:alnum:]_])(axiom|sorry|admit|native_decide|unsafe|implemented_by)([^[:alnum:]_]|$)' ./*.lean; then exit 1; fi
cp ./*.lean "$tmp/"
cd "$tmp"
export LEAN_NUM_THREADS=1
export LEAN_PATH="$PWD:$lib/.lake/build/lib/lean"
for dir in "$lib"/.lake/packages/*/.lake/build/lib/lean; do
    if test -d "$dir"; then LEAN_PATH=$LEAN_PATH:$dir; fi
done
for mod in Coefficient Axis Average Simplex Space Blocks Grid Reduce Main Chain Linear Exact Arity Applications; do
    echo "$mod"
    lean -DwarningAsError=true -o "$mod.olean" "$mod.lean" > "$mod.log" 2>&1 || { cat "$mod.log"; exit 1; }
    cat "$mod.log"
    if [ "${RECHECK:-0}" = 1 ]; then leanchecker -v "$mod"; fi
    if grep -Eq 'sorryAx|^.*warning:' "$mod.log"; then exit 1; fi
done
grep -Fqx "'Equality.exact_weight' depends on axioms: [propext, Classical.choice, Quot.sound]" Exact.log
grep -Fqx "'Equality.sqrt_tradeoff' depends on axioms: [propext, Classical.choice, Quot.sound]" Arity.log
grep -Fqx "'Equality.example_large' depends on axioms: [propext, Classical.choice, Quot.sound]" Applications.log
test "$(grep -h 'depends on axioms:' ./*.log | sort -u | wc -l | tr -d ' ')" = 20
echo "Checked Equality.exact_weight and Equality.sqrt_tradeoff in a fresh directory."
