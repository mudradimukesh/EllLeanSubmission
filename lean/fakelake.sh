#!/bin/bash
# stand-in for `lake env <cmd>` using the locally built Mathlib v4.33.1 + Statements oleans
export PATH=$HOME/.elan/bin:$PATH
LP=$(cd /home/claude/mathlib4331 && lake env printenv LEAN_PATH):/home/claude/bioref/build
[ "$1" = "env" ] && shift
exec env LEAN_PATH=$LP "$@"
