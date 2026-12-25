#!/bin/sh
# Runs every file, or only the ones it receives, four at a time.
# Each file checks its own examples and exits with 1 when one is wrong.
# A sorry is only a warning for Lean, so look for it.

if [ "$1" = --one ]; then
  file=$2
  cd "$(dirname "$file")" || exit 1
  name=$(basename "$file")
  case $name in
    *.ml) output=$(ocaml -w +a-4-9-40-41-42-44-45-70 -warn-error +a "$name" 2>&1) ;;
    *.lean) output=$(lean "$name" 2>&1) ;;
    *.hs) output=$(runghc --ghc-arg=-Wall --ghc-arg=-Werror "$name" 2>&1) ;;
    *) echo "FAIL  $file is not .ml, .lean or .hs"; exit 1 ;;
  esac
  status=$?
  case $name:$output in *.lean:*sorry*) status=1 ;; esac
  if [ $status -eq 0 ]; then
    echo "ok    $file"
  else
    printf 'FAIL  %s\n%s\n' "$file" "$output"
    exit 1
  fi
  exit 0
fi

cd "$(dirname "$0")" || exit 1
if [ $# -eq 0 ]; then
  for file in */*.ml */*.lean */*.hs; do
    [ -f "$file" ] && set -- "$@" "$file"
  done
fi
printf '%s\n' "$@" | xargs -P 4 -I '{}' sh ./check.sh --one '{}'
