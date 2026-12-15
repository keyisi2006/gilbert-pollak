#!/bin/sh
# Run from the directory containing lakefile.toml after lake exe cache get.
set -eu
case "${1-}" in
  ""|--replay) ;;
  *) echo "Usage: sh verify.sh [--replay]" >&2; exit 2 ;;
esac
lake --wfail build
mkdir -p tmp/replay
python3 -B standalone.py tmp/replay/Assembled.lean
cmp Standalone.lean tmp/replay/Assembled.lean
lake env sh -eu -c '
  lean -DautoImplicit=false -DwarningAsError=true Audit.lean
  lean -DautoImplicit=false -DwarningAsError=true -o tmp/replay/Standalone.olean Standalone.lean
  if [ "$1" != --replay ]; then exit 0; fi
  export LEAN_PATH="$PWD/tmp/replay:$LEAN_PATH"
  proof=tmp/replay/proof.export
  leanexport Standalone -- $(cat records/roots.txt) > "$proof"
  leanchecker --from-export "$proof"
  leanchecker-paranoid --from-export "$proof"
  lean4lean --import "$proof"
  nanoda_bin records/nanoda.json
  con-leche "$proof"
  con-ron "$proof"
' verify "${1-}"
