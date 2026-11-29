#!/bin/bash
# Build script for the Erdos 1194 (n^3/log n) formalization.  See README.md.
#
#   ./build.sh                 build every module of modules.txt that is out of date
#   ./build.sh Erdos1194.Defs  build this module and the modules it needs
#   FORCE=1 ./build.sh         rebuild everything
#
# One Lean process at a time.  The script stops at the first error (exit code 1).
set -uo pipefail

HERE="$(cd "$(dirname "$0")" && pwd)"
FC="${FC_DIR:?set FC_DIR to a built checkout of formal-conjectures (see README.md)}"
FC="$(cd "$FC" && pwd)"
BASEPATH="$FC/.lake/build/lib/lean"
for p in "$FC"/.lake/packages/*/.lake/build/lib/lean; do BASEPATH="$BASEPATH:$p"; done
LEAN="${LEAN:-lean}"
BUILD="$HERE/build"
NICE="${NICE:-10}"
mkdir -p "$BUILD/logs"
export LEAN_PATH="$BASEPATH:$BUILD"

olean_of() { echo "$BUILD/$(echo "$1" | tr . /).olean"; }

# Source file of a module.  "vendor:<path>" is a third-party file in the directory vendor/ of the
# project (unchanged copies with their licence headers; see vendor/README.md).
src_of() {
  local spec="$2"
  case "$spec" in
    vendor:*) echo "$HERE/vendor/${spec#vendor:}" ;;
    *) echo "$HERE/$spec" ;;
  esac
}

root_of() { case "$2" in vendor:*) echo "$HERE/vendor" ;; *) echo "$HERE" ;; esac; }

WANT=("$@")
needed=""
mark() {  # mark a module and its dependencies as needed
  local m="$1"
  case " $needed " in *" $m "*) return ;; esac
  needed="$needed $m"
  local line; line="$(grep -E "^$m " "$HERE/modules.txt" || true)"
  [ -z "$line" ] && { echo "FAILED: unknown module $m" >&2; exit 1; }
  set -- $line; shift 2
  for d in "$@"; do mark "$d"; done
}
if [ ${#WANT[@]} -gt 0 ]; then for m in "${WANT[@]}"; do mark "$m"; done; fi

status=0
MODULES="$(cat "$HERE/modules.txt")"   # snapshot: an edit of modules.txt during a build has no effect
while read -r mod spec deps; do
  case "$mod" in ""|\#*) continue ;; esac
  if [ ${#WANT[@]} -gt 0 ]; then case " $needed " in *" $mod "*) ;; *) continue ;; esac; fi
  src="$(src_of "$mod" "$spec")"
  [ -f "$src" ] || { echo "FAILED      $mod  (source file $src is missing)"; exit 1; }
  out="$(olean_of "$mod")"
  log="$BUILD/logs/$mod.log"
  stale=0
  [ "${FORCE:-0}" = 1 ] && stale=1
  [ -f "$out" ] || stale=1
  [ "$stale" = 0 ] && [ "$src" -nt "$out" ] && stale=1
  for d in $deps; do [ "$stale" = 0 ] && [ "$(olean_of "$d")" -nt "$out" ] && stale=1; done
  if [ "$stale" = 0 ]; then echo "up to date  $mod"; continue; fi
  mkdir -p "$(dirname "$out")"
  rm -f "$out"
  start=$(date +%s)
  ( cd "$FC" && nice -n "$NICE" "$LEAN" -R "$(root_of "$mod" "$spec")" -o "$out" "$src" ) > "$log" 2>&1
  rc=$?
  secs=$(( $(date +%s) - start ))
  nsorry=$(grep -c "declaration uses .sorry." "$log" || true)
  nerr=$(grep -c ": error" "$log" || true)
  if [ $rc -ne 0 ] || [ "$nerr" != 0 ] || [ ! -f "$out" ]; then
    echo "FAILED      $mod  (exit $rc, $nerr errors, ${secs}s)  log: $log"
    grep -n ": error" -A6 "$log" | head -60
    rm -f "$out"
    exit 1
  fi
  echo "built       $mod  (${secs}s, sorry warnings: $nsorry, lines: $(wc -l < "$src" | tr -d ' '))"
done <<< "$MODULES"
echo "BUILD OK"
exit $status
