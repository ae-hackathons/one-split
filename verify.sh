#!/bin/sh
set -eu
cd "$(dirname "$0")"
if [ "${OFFLINE:-0}" != 1 ]; then
  lake update
  lake exe cache get
  exec lake env env OFFLINE=1 sh verify.sh
fi
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build:${LEAN_PATH:-}"
lean --version
for mod in Marriage Fractional Layers Symmetry Paths Cube Down Chains Stumps Indexed Literal; do
  echo "Checking $mod"
  lean -o "$build/$mod.olean" "$mod.lean"
done
echo "Proof checks completed"
