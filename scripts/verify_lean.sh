#!/usr/bin/env bash
set -euo pipefail

export PATH="${HOME}/.elan/bin:${PATH}"

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT_DIR"

echo "=== Lean source & Palomar compatibility check ==="
python3 scripts/check-lean-sources.py

echo "=== Checking for sorry / admit / custom axiom / native_decide / local paths ==="
if grep -rnE '\bsorry\b|\badmit\b|^axiom |\bnative_decide\b|implemented_by|@\[opaque\]' TensorRank/ Solution.lean TensorRankProof.lean 2>/dev/null; then
  echo "FAIL: Forbidden declaration or tactic found."
  exit 1
fi

echo "=== Building TensorRank modules and Solution ==="
lake build TensorRankProof Solution

echo "=== Running Axiom Audit ==="
AUDIT_OUT="$(lake env lean TensorRank/AxiomAudit.lean)"
printf '%s\n' "$AUDIT_OUT"

echo "=== Checking standard axioms ==="
if printf '%s\n' "$AUDIT_OUT" | grep -qE 'sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler'; then
  echo "FAIL: Disallowed axiom detected!"
  exit 1
fi

if ! printf '%s\n' "$AUDIT_OUT" | grep -q "does not depend on any axioms\|depends on axioms: \[propext, Classical.choice, Quot.sound\]"; then
  echo "FAIL: Unexpected axiom set!"
  exit 1
fi

echo "=== ALL LEAN GATES PASSED ==="
