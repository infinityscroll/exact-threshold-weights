#!/bin/sh
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d "${TMPDIR:-/tmp}/equality.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
for name in restricted direct; do
    python3 -EB "checks/$name.py" >"$tmp/$name.log"
    cmp "$tmp/$name.log" "checks/$name.log"
    cat "$tmp/$name.log"
done
echo 'Both independent test logs match.'
