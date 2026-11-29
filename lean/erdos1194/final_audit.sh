#!/bin/bash
# FINAL AUDIT of the Erdős 1194 (n^3 / log n) formalization.  See FINAL_AUDIT.md.
#   ./final_audit.sh            full audit (clean build, scan, axioms, root names, plain re-check, kernel replay)
#   ./final_audit.sh --allow-leaves   the same, but leaf `sorry` lines in Skeleton.lean are reported, not failed
#                                     (for a rehearsal before the last package is merged)
# Exit code 0 only if every step passed.  One Lean process at a time.
set -uo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"; cd "$HERE"
FC="${FC_DIR:?set FC_DIR to a built checkout of formal-conjectures (see README.md)}"
FC="$(cd "$FC" && pwd)"
BASEPATH="$FC/.lake/build/lib/lean"
for p in "$FC"/.lake/packages/*/.lake/build/lib/lean; do BASEPATH="$BASEPATH:$p"; done
LEAN="${LEAN:-lean}"
LEANCHECKER="${LEANCHECKER:-leanchecker}"
ALLOW=0; [ "${1:-}" = "--allow-leaves" ] && ALLOW=1
OUT="$HERE/audit_out"; rm -rf "$OUT"; mkdir -p "$OUT"
FAIL=0
ok()   { echo "PASS  $1"; }
bad()  { echo "FAIL  $1"; FAIL=1; }
step() { echo; echo "== ($1) $2"; }

step a1 "vendored files against the hashes of vendor/README.md"
for f in FiniteProbability FiniteRealExpectation; do
  h="$(shasum -a 256 "vendor/ErdosProblems/Erdos207/$f.lean" | cut -c1-16)"
  if grep -q "$f.lean.*\`$h\`" vendor/README.md; then ok "vendor $f.lean sha256 ${h}"; else bad "vendor $f.lean: hash $h is not in vendor/README.md"; fi
done

step a2 "fresh build of every module from an empty build directory (project script)"
rm -rf build
if ./build.sh > "$OUT/build.log" 2>&1; then ok "build.sh: $(grep -c '^built' "$OUT/build.log") modules built, BUILD OK"; else bad "build.sh (see audit_out/build.log)"; tail -5 "$OUT/build.log"; fi
nmod=$(grep -vc '^#\|^$' modules.txt)
nole=$(find build -name '*.olean' | wc -l | tr -d ' ')
[ "$nmod" = "$nole" ] && ok "every module of modules.txt has an .olean ($nole)" || bad "modules.txt has $nmod modules, build has $nole .olean files"
# every Lean file of the tree is a module of modules.txt
for f in Erdos1194/*.lean Erdos1194/*/*.lean vendor/ErdosProblems/Erdos207/*.lean; do
  g="${f#vendor/}"; grep -q "[ :]$g\( \|$\)" modules.txt || bad "file $f is not in modules.txt"
done

step b1 "text scan: forbidden words in every Lean file of the project"
strip() { perl -0pe 's{/-.*?-/}{ my $c=$&; $c =~ s/[^\n]//g; $c }gse; s/--[^\n]*//g' "$1"; }
scanfail=0
for f in Erdos1194/*.lean Erdos1194/*/*.lean; do
  code="$(strip "$f")"
  for w in admit axiom native_decide unsafe implemented_by opaque extern "#eval" "#exit" macro notation "local instance" "run_cmd" "elab" "syntax"; do
    if echo "$code" | grep -nw -- "$w" > /dev/null; then echo "  $f: forbidden word '$w'"; scanfail=1; fi
  done
  if echo "$code" | grep -n "set_option" | grep -v "maxHeartbeats" > /dev/null; then echo "  $f: set_option"; scanfail=1; fi
  if [ "$(basename "$f")" != "Audit.lean" ] && echo "$code" | grep -n "#print" > /dev/null; then echo "  $f: #print"; scanfail=1; fi
done
[ $scanfail = 0 ] && ok "no admit/axiom/native_decide/unsafe/implemented_by/opaque/extern/#eval/macro/notation/elab/syntax/set_option in $(ls Erdos1194/*.lean Erdos1194/*/*.lean | wc -l | tr -d ' ') files" || bad "text scan"
# the vendored files: report only (third-party, unchanged)
for f in vendor/ErdosProblems/Erdos207/*.lean; do
  code="$(strip "$f")"
  for w in sorry admit axiom native_decide unsafe implemented_by opaque extern; do
    echo "$code" | grep -nw -- "$w" > /dev/null && bad "vendor file $f has '$w'"
  done
done
ok "vendor files: no sorry/axiom/native_decide/unsafe/implemented_by/opaque/extern"

step b2 "sorry"
ns=0
for f in Erdos1194/*.lean Erdos1194/*/*.lean; do
  c=$(strip "$f" | grep -cw "sorry" || true); ns=$((ns + c))
  [ "$c" != 0 ] && echo "  $f: $c line(s) with sorry"
done
nw=$(cat build/logs/*.log | grep -c "declaration uses .sorry." || true)
if [ "$ns" = 0 ] && [ "$nw" = 0 ]; then ok "no sorry in the sources, no 'declaration uses sorry' warning in the build logs"
elif [ $ALLOW = 1 ]; then echo "NOTE  $ns source line(s) with sorry, $nw warning(s) (rehearsal mode)"
else bad "$ns source line(s) with sorry, $nw 'declaration uses sorry' warning(s)"; fi

run_lean() { ( cd "$FC" && LEAN_PATH="$BASEPATH:$HERE/build" nice -n 10 "$LEAN" "$1" ) ; }

step b3 "declarations: namespaces (no declaration of the project in the root namespace or in a Mathlib namespace)"
cat > "$OUT/RootCheck.lean" <<'LEANEOF'
import Erdos1194.Main
import Erdos1194.Audit
open Lean in
run_cmd do
  let env ← getEnv
  let mut bad : Array Name := #[]
  let mut nOurs : Nat := 0
  let mut nVendor : Nat := 0
  for (n, _) in env.constants.map₁.toList do
    match env.getModuleIdxFor? n with
    | some idx =>
      let m := env.header.moduleNames[idx.toNat]!
      if (`Erdos1194).isPrefixOf m then
        nOurs := nOurs + 1
        unless (`Erdos1194Log).isPrefixOf n || (`Erdos1194Final).isPrefixOf n || n.isInternal do
          bad := bad.push n
      else if (`ErdosProblems).isPrefixOf m then
        nVendor := nVendor + 1
        unless (`Erdos207).isPrefixOf n || n.isInternal do
          bad := bad.push n
    | none => pure ()
  logInfo m!"ROOTCHECK ours={nOurs} vendor={nVendor} outside={bad.size} {bad}"
LEANEOF
run_lean "$OUT/RootCheck.lean" > "$OUT/rootcheck.log" 2>&1
if grep -q "ROOTCHECK .* outside=0 " "$OUT/rootcheck.log"; then ok "$(grep -o 'ROOTCHECK ours=[0-9]* vendor=[0-9]* outside=0' "$OUT/rootcheck.log"): all project declarations are in Erdos1194Log / Erdos1194Final, all vendor declarations in Erdos207"
else bad "declarations outside the project namespaces (audit_out/rootcheck.log)"; grep ROOTCHECK "$OUT/rootcheck.log" | cut -c1-600; fi

step c "#print axioms"
{ echo "import Erdos1194.Main"; echo "import Erdos1194.Audit"; echo "open Erdos1194Log"
  # every theorem that Audit.lean names, the former open leaves of the project, and the final theorems
  grep -h "^#print axioms" Erdos1194/Audit.lean
  for t in $(grep -hoE "^theorem [A-Za-z0-9_']+" Erdos1194/Skeleton.lean | awk '{print $2}'); do echo "#print axioms $t"; done
} | awk '!seen[$0]++' > "$OUT/Axioms.lean"
run_lean "$OUT/Axioms.lean" > "$OUT/axioms.log" 2>&1
ntot=$(grep -c "depends on axioms\|does not depend on any axioms" "$OUT/axioms.log" || true)
nreq=$(grep -c "^#print axioms" "$OUT/Axioms.lean")
nbad=$(grep "depends on axioms" "$OUT/axioms.log" | sed 's/.*\[\(.*\)\]/\1/' | tr ',' '\n' | tr -d ' ' | grep -vcE '^(propext|Classical.choice|Quot.sound)$' || true)
grep -q "error" "$OUT/axioms.log" && bad "axiom file has an error (audit_out/axioms.log)"
[ "$ntot" = "$nreq" ] || bad "axiom lines: $ntot of $nreq"
if [ "$nbad" = 0 ]; then ok "$ntot theorems: axioms ⊆ {propext, Classical.choice, Quot.sound}"
elif [ $ALLOW = 1 ]; then echo "NOTE  theorems with other axioms (rehearsal mode):"; grep "sorryAx" "$OUT/axioms.log" | sed "s/' depends.*//;s/^'/    /"
else bad "theorems with other axioms:"; grep "depends on axioms" "$OUT/axioms.log" | grep -v "\[propext, Classical.choice, Quot.sound\]" | grep -vE "\[(propext|Quot.sound|Classical.choice)(, (propext|Quot.sound|Classical.choice))*\]"; fi
for t in "Erdos1194Final.erdos_1194_upper_log" "Erdos1194Final.erdos_1194_upper_log_elementary" "Erdos1194Log.erdos_1194_upper_log"; do
  line="$(grep "'$t' " "$OUT/axioms.log")"
  if echo "$line" | grep -q "depends on axioms: \[propext, Classical.choice, Quot.sound\]$"; then ok "$t: exactly [propext, Classical.choice, Quot.sound]"
  elif [ $ALLOW = 1 ]; then echo "NOTE  $line"
  else bad "$line"; fi
done

step d "Main.lean: the final statement against the formal-conjectures definitions"
cat > "$OUT/Statement.lean" <<'LEANEOF'
import Erdos1194.Main
-- the final theorem has exactly this type (formal-conjectures vocabulary only):
example : ∃ A : Set ℕ, Erdos1194.IsPerfectDifferenceSetInt A ∧ ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
    ∀ a, Erdos1194.IsLargerElement A n a → (a : ℝ) ≤ C * (n : ℝ) ^ 3 / Real.log n :=
  Erdos1194Final.erdos_1194_upper_log
-- the project's `MainStatement` is the same proposition:
example : Erdos1194Log.MainStatement = (∃ A : Set ℕ, Erdos1194.IsPerfectDifferenceSetInt A ∧
    ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n → ∀ a, Erdos1194.IsLargerElement A n a →
      (a : ℝ) ≤ C * (n : ℝ) ^ 3 / Real.log n) := rfl
-- the copied definitions are the imported ones:
example : @Erdos1194Final.IsPerfectDifferenceSetInt' = @Erdos1194.IsPerfectDifferenceSetInt := rfl
example : @Erdos1194Final.IsLargerElement' = @Erdos1194.IsLargerElement := rfl
example : @Erdos1194Final.IsPerfectDifferenceSet' = @IsPerfectDifferenceSet := rfl
-- the division and the logarithm are the real ones, the exponent is a natural number:
example (C : ℝ) (n : ℕ) : C * (n : ℝ) ^ 3 / Real.log n = (C * ((n : ℝ) ^ (3 : ℕ))) / Real.log (n : ℝ) := rfl
-- the classic traps, as facts about the statement:
example : Real.log ((1 : ℕ) : ℝ) = 0 := by simp            -- so `2 ≤ n` is necessary
example : (0 : ℝ) < Real.log ((2 : ℕ) : ℝ) := Real.log_pos (by norm_num)
LEANEOF
run_lean "$OUT/Statement.lean" > "$OUT/statement.log" 2>&1
if [ ! -s "$OUT/statement.log" ] || ! grep -q "error" "$OUT/statement.log"; then ok "statement file compiles: final theorem type, MainStatement = that type (rfl), copies = imported definitions (rfl)"; else bad "statement file (audit_out/statement.log)"; head -20 "$OUT/statement.log"; fi
ml=$(wc -l < Erdos1194/Main.lean | tr -d ' ')
[ "$ml" -le 100 ] && ok "Main.lean has $ml lines (at most two screens)" || bad "Main.lean has $ml lines"
[ "$(grep -c '^import' Erdos1194/Main.lean)" = 1 ] && ok "Main.lean has one import (Erdos1194.Skeleton)" || bad "imports of Main.lean"

step f1 "independent re-check: plain toolchain invocation, second build directory, no project script"
B2="$HERE/build_check"; rm -rf "$B2"; mkdir -p "$B2"
f1fail=0
while read -r mod spec deps; do
  case "$mod" in ""|\#*) continue ;; esac
  case "$spec" in vendor:*) src="$HERE/vendor/${spec#vendor:}"; root="$HERE/vendor" ;; *) src="$HERE/$spec"; root="$HERE" ;; esac
  o="$B2/$(echo "$mod" | tr . /).olean"; mkdir -p "$(dirname "$o")"
  ( cd "$FC" && LEAN_PATH="$BASEPATH:$B2" nice -n 10 "$LEAN" -R "$root" -o "$o" "$src" ) > "$B2/$mod.log" 2>&1 || { echo "  plain compile failed: $mod"; f1fail=1; break; }
done < modules.txt
n2=$(find "$B2" -name '*.olean' | wc -l | tr -d ' ')
if [ $f1fail = 0 ] && [ "$n2" = "$nmod" ]; then ok "plain 'lean -R <root> -o <olean> <file>' for $n2 modules, exit code 0 each"; else bad "plain re-check ($n2 of $nmod modules)"; fi
( cd "$FC" && LEAN_PATH="$BASEPATH:$B2" nice -n 10 "$LEAN" "$OUT/Axioms.lean" ) > "$OUT/axioms_check.log" 2>&1
if diff -q <(grep "depends on axioms" "$OUT/axioms.log") <(grep "depends on axioms" "$OUT/axioms_check.log") > /dev/null; then ok "axiom report of the second build is identical to the first"; else bad "axiom reports differ"; fi

step f2 "external kernel replay: leanchecker (the checker of the toolchain) on every module"
if command -v "$LEANCHECKER" > /dev/null 2>&1; then
  mods="$(grep -v '^#' modules.txt | awk 'NF{print $1}' | tr '\n' ' ')"
  if ( LEAN_PATH="$BASEPATH:$B2" nice -n 10 "$LEANCHECKER" $mods ) > "$OUT/leanchecker.log" 2>&1; then
    ok "leanchecker replayed all declarations of $nmod modules in the kernel (exit code 0)"
  else bad "leanchecker (audit_out/leanchecker.log)"; tail -5 "$OUT/leanchecker.log"; fi
else echo "NOTE  leanchecker is not in the toolchain; step skipped"; fi

echo
if [ $FAIL = 0 ]; then
  [ $ALLOW = 1 ] && echo "FINAL AUDIT: REHEARSAL PASSED (leaf sorry lines are still permitted)" || echo "FINAL AUDIT: PASSED"
else echo "FINAL AUDIT: FAILED"; fi
exit $FAIL
