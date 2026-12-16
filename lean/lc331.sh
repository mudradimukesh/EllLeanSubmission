#!/bin/bash
# usage: lc.sh Module  (EllFormal/Module.lean) -> compiles to build/EllFormal/Module.olean
export PATH=$HOME/.elan/bin:$PATH
cd /home/claude/mathlib4331
LP=$(lake env printenv LEAN_PATH):/home/claude/ell/lean/build331:/home/claude/bioref/build
LEAN_PATH=$LP timeout ${T:-900} lean -DautoImplicit=false -DrelaxedAutoImplicit=false --root=/home/claude/ell/lean -o /home/claude/ell/lean/build331/EllFormal/$1.olean /home/claude/ell/lean/EllFormal/$1.lean 2>&1 | grep -v "deprecated\|push Not\|If you'd rather\|^\`\`\`\|open Lean.Parser\|macro \"push_neg\"\|(tactic| push" 
