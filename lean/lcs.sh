#!/bin/bash
# compile a file of the reference repo with v4.33.1: lcs.sh relpath (e.g. Statements/x.lean) [out.olean]
export PATH=$HOME/.elan/bin:$PATH
cd /home/claude/mathlib4331
LP=$(lake env printenv LEAN_PATH):/home/claude/bioref/build
F=/home/claude/bioref/EllBioReference/$1
if [ -n "$2" ]; then O="-o $2"; else O=""; fi
LEAN_PATH=$LP timeout ${T:-1500} lean --root=/home/claude/bioref/EllBioReference -DautoImplicit=false -DrelaxedAutoImplicit=false $O $F 2>&1
