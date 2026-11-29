#!/bin/bash
# Text scan of Lean files.  Usage: ./scan.sh [files...]
# Default: all files in Erdos1194/.  `sorry` is permitted only in Erdos1194/Skeleton.lean, and
# there only in lines of the form `theorem <name> : <Statement> := by sorry`.
set -uo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
cd "$HERE"
FILES=("$@"); [ ${#FILES[@]} -eq 0 ] && FILES=(Erdos1194/*.lean Erdos1194/*/*.lean)
bad=0
strip() {  # remove block comments and line comments
  perl -0pe 's{/-.*?-/}{ my $c=$&; $c =~ s/[^\n]//g; $c }gse; s/--[^\n]*//g' "$1"
}
for f in "${FILES[@]}"; do
  code="$(strip "$f")"
  for w in admit axiom native_decide unsafe implemented_by opaque macro notation "local instance" "#eval" "#exit"; do
    if echo "$code" | grep -nw -- "$w" >/dev/null; then echo "SCAN FAIL $f: forbidden word '$w'"; bad=1; fi
  done
  if echo "$code" | grep -n "set_option" | grep -v "maxHeartbeats" >/dev/null; then
    echo "SCAN FAIL $f: set_option other than maxHeartbeats"; bad=1; fi
  if [ "$(basename "$f")" != "Audit.lean" ] && echo "$code" | grep -n "#print" >/dev/null; then
    echo "SCAN FAIL $f: #print outside Audit.lean"; bad=1; fi
  if [ "$(basename "$f")" = "Skeleton.lean" ]; then
    if echo "$code" | grep -w "sorry" | grep -vE '^theorem [A-Za-z0-9_]+ : .* := by sorry$' >/dev/null; then
      echo "SCAN FAIL $f: sorry outside a leaf theorem"; bad=1; fi
  else
    if echo "$code" | grep -nw "sorry" >/dev/null; then echo "SCAN FAIL $f: sorry"; bad=1; fi
  fi
  if grep -nE "/[U]sers/|@[a-z0-9]+\.(com|org)" "$f" >/dev/null; then echo "SCAN FAIL $f: local path or e-mail"; bad=1; fi
  n=$(wc -l < "$f" | tr -d ' ')
  [ "$n" -gt 1500 ] && { echo "SCAN FAIL $f: $n lines (> 1500)"; bad=1; }
done
[ $bad = 0 ] && echo "SCAN OK (${#FILES[@]} files)"
exit $bad
