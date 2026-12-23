#!/usr/bin/env bash
set -euo pipefail

REPLAY_ROOT="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)"
PROJECT_ARG="${1:-$REPLAY_ROOT/../../../..}"
PROJECT_ROOT="$(cd -- "$PROJECT_ARG" && pwd)"
MINIMUM_PROJECT_COMMIT="be545d8676b57aab25d2681f2116756c03e584d2"
FORMAL_COMMIT="73c76b4ba5589d4214cc55baeacc7d3984d29c86"
TAUCETI_COMMIT="d91980bdc255e6e50506be147ad9bcb88eb9fcc0"
MATHLIB_COMMIT="fc4f59e577feb1a4956671bc04ac18aaaf8cd842"

if [[ "$(cat "$PROJECT_ROOT/lean-toolchain")" != "leanprover/lean4:v4.36.0" ]]; then
  echo "Project must use leanprover/lean4:v4.36.0: $PROJECT_ROOT" >&2
  exit 1
fi
ACTUAL_PROJECT="$(git -C "$PROJECT_ROOT" rev-parse HEAD)"
if ! git -C "$PROJECT_ROOT" merge-base --is-ancestor "$MINIMUM_PROJECT_COMMIT" "$ACTUAL_PROJECT"; then
  echo "Project must descend from $MINIMUM_PROJECT_COMMIT, found $ACTUAL_PROJECT" >&2
  exit 1
fi
project_status() {
  git -C "$PROJECT_ROOT" status --porcelain --untracked-files=all
}
if [[ -n "$(project_status)" ]]; then
  echo "Project checkout has uncommitted or untracked files: $PROJECT_ROOT" >&2
  exit 1
fi

PROJECT_MATHLIB="$PROJECT_ROOT/.lake/packages/mathlib"
if [[ ! -d "$PROJECT_MATHLIB/.git" ]]; then
  echo "Pinned Mathlib checkout is missing: $PROJECT_MATHLIB" >&2
  exit 1
fi
ACTUAL_MATHLIB="$(git -C "$PROJECT_MATHLIB" rev-parse HEAD)"
if [[ "$ACTUAL_MATHLIB" != "$MATHLIB_COMMIT" ]]; then
  echo "Expected Mathlib $MATHLIB_COMMIT, found $ACTUAL_MATHLIB" >&2
  exit 1
fi

link_to() {
  local target="$1"
  local link="$2"
  if [[ -e "$link" || -L "$link" ]]; then
    if [[ ! -L "$link" || "$(readlink -f "$link")" != "$target" ]]; then
      echo "Refusing to replace existing path: $link" >&2
      exit 1
    fi
  else
    ln -s "$target" "$link"
  fi
}

mkdir -p "$REPLAY_ROOT/.deps"
clone_sparse() {
  local url="$1"
  local tag="$2"
  local expected="$3"
  local destination="$4"
  local subtree="$5"
  if [[ ! -d "$destination/.git" ]]; then
    git clone --filter=blob:none --depth 1 --branch "$tag" --sparse "$url" "$destination"
  elif [[ -n "$(git -C "$destination" status --porcelain --untracked-files=all)" ]]; then
    echo "Refusing to change dirty sparse checkout: $destination" >&2
    exit 1
  fi
  local actual
  actual="$(git -C "$destination" rev-parse HEAD)"
  if [[ "$actual" != "$expected" ]]; then
    echo "Expected $destination at $expected, found $actual" >&2
    exit 1
  fi
  git -C "$destination" sparse-checkout set "$subtree"
}

link_to "$PROJECT_ROOT" "$REPLAY_ROOT/project"
clone_sparse \
  "https://github.com/google-deepmind/formal-papers.git" \
  "v4.36.0" "$FORMAL_COMMIT" "$REPLAY_ROOT/.deps/FormalPapers" \
  "PaperLib/Probability/Distributions/PoissonBinomialExtremal"
clone_sparse \
  "https://github.com/TauCetiProject/TauCeti.git" \
  "v4.36.0" "$TAUCETI_COMMIT" "$REPLAY_ROOT/.deps/TauCeti" "TauCeti"
link_to "$REPLAY_ROOT/.deps/FormalPapers/PaperLib" "$REPLAY_ROOT/PaperLib"

cd "$REPLAY_ROOT"
"$HOME/.elan/bin/lake" update
"$HOME/.elan/bin/lake" build Check
if [[ -n "$(project_status)" ]]; then
  echo "Replay changed the project checkout: $PROJECT_ROOT" >&2
  exit 1
fi

echo "Replay verified with project $(git -C "$PROJECT_ROOT" rev-parse HEAD)"
echo "Mathlib $ACTUAL_MATHLIB, FormalPapers $FORMAL_COMMIT, TauCeti $TAUCETI_COMMIT"
