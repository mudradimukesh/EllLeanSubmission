import pickle, glob
from fractions import Fraction as F
from sympy import factorint, nsimplify, symbols, interpolate, factor, Rational
D={}
for f in glob.glob('Rd_*.pkl'):
    d=pickle.load(open(f,'rb')); D[d['n']]=d['R']
ns=sorted(D)
for k in range(1,4):
    lo=[F(D[n][k],D[n][0]) for n in ns]
    hi=[F(D[n][-1-k],D[n][-1]) for n in ns]
    print('k',k)
    print('  low ratio', [str(x) for x in lo])
    print('  high ratio',[str(x) for x in hi])
