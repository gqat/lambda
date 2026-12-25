#!/bin/sh
# Runs every file, or only the ones it receives, four at a time.
# OCaml files exit with 1 when an example is wrong, Lean files when a proof is.
# A sorry is only a warning for Lean, so look for it.

if [ "$1" = --one ]; then
  file=$2
  case $file in
    *.ml) output=$(ocaml -w +a-4-9-40-41-42-44-45-70 -warn-error +a "$file" 2>&1) ;;
    *.lean) output=$(lean "$file" 2>&1) ;;
    *) echo "FAIL  $file is not .ml or .lean"; exit 1 ;;
  esac
  status=$?
  case $file:$output in *.lean:*sorry*) status=1 ;; esac
  if [ $status -eq 0 ]; then
    echo "ok    $file"
  else
    printf 'FAIL  %s\n%s\n' "$file" "$output"
    exit 1
  fi
  exit 0
fi

cd "$(dirname "$0")" || exit 1
[ $# -eq 0 ] && set -- *.ml *.lean
printf '%s\n' "$@" | xargs -P 4 -I '{}' sh ./check.sh --one '{}'
