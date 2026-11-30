#!/usr/bin/env sh
# Run from an extracted copy of the project. All paths are relative to this script.
set -eu
cd "$(dirname "$0")"
case "${1-}" in ''|--full) ;; *) echo 'usage: ./verify.sh [--full]' >&2; exit 2;; esac
lake build
log=$(mktemp)
target=$(mktemp -d)
trap 'rm -f "$log"; rm -rf "$target"' EXIT
check_axioms() {
  awk '
    /depends on axioms:/ {
      seen = 1; sub(/^.*depends on axioms: *\[/, ""); sub(/\]$/, "")
      gsub(/,/, " ")
      for (i = 1; i <= NF; i++)
        if ($i != "propext" && $i != "Classical.choice" && $i != "Quot.sound")
          { print "Unapproved axiom: " $i > "/dev/stderr"; bad = 1 }
    }
    /does not depend on any axioms/ {seen = 1}
    END {if (!seen || bad) exit 1}
  ' "$1"
}
lake env lean -DwarningAsError=true AFEquality.lean > "$log" || { cat "$log"; exit 1; }
cat "$log"
check_axioms "$log"
if [ "${1-}" = --full ]; then
  cat > "$target/Full.lean" <<'LEAN'
import AFEquality
example : AFEquality.PaperTheorem := AFEquality.paper_unconditional
#print axioms AFEquality.paper_unconditional
LEAN
  lake env lean -DwarningAsError=true "$target/Full.lean" > "$log" || { cat "$log"; exit 1; }
  cat "$log"
  check_axioms "$log"
fi
