#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

if [[ ${1:-} == --wfail ]]; then shift; fi
if (( $# )); then
  echo "Usage: $0 [--wfail]" >&2
  exit 2
fi

# Ignore Lean comments when locating imports and proof boundaries. Scan raw text for
# forbidden words, except at the two exact warning comments and proof holes.
scan='
  BEGIN {
    warning = "/-- warning: declaration uses `sorry` -/"
    name[1] = "exists_broadcast_network"
    name[2] = "exists_two_pair_network"
  }
  function fail(msg) {
    print FILENAME ":" FNR ": " msg > "/dev/stderr"
    failed = 1
    exit 1
  }
  function code(s,    out, mark) {
    while (match(s, depth ? "/-|-/" : "/-|--")) {
      if (!depth) out = out substr(s, 1, RSTART - 1) " "
      mark = substr(s, RSTART, 2)
      if (mark == "--") return out
      depth += (mark == "/-" ? 1 : -1)
      s = substr(s, RSTART + 2)
    }
    return out (depth ? "" : s)
  }
  FNR == 1 { depth = 0 }
  {
    outside = !depth
    line = code($0)
    if (task && line ~ /(^|[^[:alnum:]_])import([^[:alnum:]_]|$)/ &&
        line !~ /^[[:space:]]*(public[[:space:]]+)?import[[:space:]]+Mathlib(\.[[:alnum:]_]+)*[[:space:]]*$/)
      fail("expected a Mathlib import")
    if (!task && line ~ /Challenge/) fail("reference to Challenge")
  }
  task {
    if (state == "guard") {
      if ($0 != "#guard_msgs in") fail("expected local guard")
      state = "header"
    } else if (state == "header") {
      if ($0 != "theorem " name[count+1] " :") fail("expected " name[count+1])
      state = "statement"
    } else if (state == "hole") {
      if (!outside || $0 != "  sorry") fail("expected guarded proof hole")
      count++
      state = ""
      next
    } else if (outside && $0 == warning && !state && count < 2) {
      state = "guard"
      next
    } else if (/#guard_msgs|sorry/) fail("unexpected guard or hole")
    else if (state == "statement") {
      if (line ~ /^[^[:space:]]/ || line ~ /^[[:space:]]*(theorem|lemma|def|example)[[:space:]]/)
        fail("incomplete guarded statement")
      if (line ~ / := by[[:space:]]*$/) state = "hole"
    }
  }
  /(^|[^[:alnum:]_])(axiom|sorry|admit|native_decide|unsafe|extern|implemented_by)([^[:alnum:]_]|$)/ {
    fail("forbidden word: " $0)
  }
  END { if (task && !failed && count != 2) fail("missing guarded statement") }
'
awk -v task=1 "$scan" Challenge.lean
find . \( -name .git -o -name .lake \) -prune -o \
  -name '*.lean' ! -path ./Challenge.lean -exec awk "$scan" {} +

lake build --wfail
lake build --wfail Challenge
