# Compare certify.py's exact P/(N Q) with flint's independent dense solve at rational points.
from certify import certify, lumped_system
from validate import solve_reduced
from flint import fmpq
import sys
for n in (2,3,4,5,6):
    ok,P,Q = certify(n)
    N=2*n+2
    for r in (fmpq(2), fmpq(3,2), fmpq(11,7)):
        ev = lambda c: sum(fmpq(x)*r**k for k,x in enumerate(c))
        print("   r=",r," match:", ev(P)/(N*ev(Q)) == solve_reduced(n,r))
