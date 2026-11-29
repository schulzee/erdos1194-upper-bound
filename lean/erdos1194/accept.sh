#!/bin/bash
# Acceptance check of one work package.
#   ./accept.sh <Module> <theorem> <Statement>
# Example: ./accept.sh Erdos1194.FarBlock farBlock FarBlock
# <Statement> can be a compound proposition in quotes, for example
#   ./accept.sh Erdos1194.H0Triples h0Triples_of "H0Relation → PatternCount → H0Pairs → H0Triples"
# (names are resolved in the namespace Erdos1194Log).
# Checks: (1) text scan of the module file; (2) the module builds without `sorry` warning;
# (3) `<theorem>` has the type `<Statement>` (the frozen statement);
# (4) `#print axioms` shows only propext, Classical.choice, Quot.sound.
set -uo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
cd "$HERE"
MOD="$1"; THM="$2"; STMT="$3"
SRC="$(grep -E "^$MOD " modules.txt | awk '{print $2}')"
[ -z "$SRC" ] && { echo "ACCEPT FAIL: $MOD is not in modules.txt"; exit 1; }
./scan.sh "$SRC" || { echo "ACCEPT FAIL: scan"; exit 1; }
out="$(./build.sh "$MOD")" || { echo "$out"; echo "ACCEPT FAIL: build"; exit 1; }
if grep -q "declaration uses .sorry." "build/logs/$MOD.log" 2>/dev/null; then
  echo "ACCEPT FAIL: $MOD uses sorry"; exit 1; fi
FC="${FC_DIR:?set FC_DIR to a built checkout of formal-conjectures (see README.md)}"
FC="$(cd "$FC" && pwd)"
BASEPATH="$FC/.lake/build/lib/lean"
for p in "$FC"/.lake/packages/*/.lake/build/lib/lean; do BASEPATH="$BASEPATH:$p"; done
LEAN="${LEAN:-lean}"
mkdir -p build/accept
chk="build/accept/Check_${THM}.lean"
printf 'import %s\nimport Erdos1194.Statements\nopen Erdos1194Log\nexample : %s := %s\n#print axioms %s\n' \
  "$MOD" "$STMT" "$THM" "$THM" > "$chk"
res="$(cd "$FC" && LEAN_PATH="$BASEPATH:$HERE/build" nice -n 10 "$LEAN" "$HERE/$chk" 2>&1)"
rc=$?
echo "$res" > "build/accept/Check_${THM}.log"
if [ $rc -ne 0 ] || echo "$res" | grep -q "error"; then echo "$res"; echo "ACCEPT FAIL: statement check"; exit 1; fi
ax="$(echo "$res" | grep "depends on axioms" | sed 's/.*\[\(.*\)\]/\1/' | tr ',' '\n' | tr -d ' ' | grep -vE '^(propext|Classical.choice|Quot.sound)$' || true)"
if [ -n "$ax" ]; then echo "$res"; echo "ACCEPT FAIL: axioms: $ax"; exit 1; fi
echo "$res" | grep -E "depends on axioms|does not depend"
echo "ACCEPT OK  $MOD  $THM : $STMT"
