"""Re-rationalise a uniform family certificate with small denominators, keeping equality constraints exact,
and re-verify every inequality exactly.  Usage: reround.py kind file [module-for-window]"""
import sys, pickle, importlib, os
from fractions import Fraction as F
import flint
sys.path.insert(0,'/home/claude/ell'); sys.path.insert(0,'/home/claude/ell/n12')

def rref_pivots(E):
    M=flint.fmpq_mat(len(E),len(E[0]),[flint.fmpq(x.numerator,x.denominator) for row in E for x in row])
    R,rank=M.rref()
    piv=[]; r=0
    for c in range(M.ncols()):
        if r<rank and R[r,c]!=0: piv.append(c); r+=1
    return piv,rank

def reround(V,c,E,D,z,bits_list=(14,16,18,20,22,24,28,32,40)):
    nz=len(z)
    piv,rank=rref_pivots(E) if E else ([],0)
    free=[i for i in range(nz) if i not in piv]
    for b in bits_list:
        sc=2**b
        z2=list(z)
        for i in free: z2[i]=F(round(z[i]*sc),sc)
        if piv:
            # solve E_P zP = -D - E_F zF
            rhs=[-D[j]-sum(E[j][i]*z2[i] for i in free) for j in range(len(E))]
            A=flint.fmpq_mat(len(E),len(piv),[flint.fmpq(E[j][i].numerator,E[j][i].denominator) for j in range(len(E)) for i in piv])
            bvec=flint.fmpq_mat(len(E),1,[flint.fmpq(x.numerator,x.denominator) for x in rhs])
            # least squares not needed: consistent system; use rref on augmented
            aug=flint.fmpq_mat(len(E),len(piv)+1,[ (A[j,k] if k<len(piv) else bvec[j,0]) for j in range(len(E)) for k in range(len(piv)+1)])
            R,rk=aug.rref()
            sol=[None]*len(piv)
            for r in range(rk):
                cpiv=next(k for k in range(len(piv)+1) if R[r,k]!=0)
                if cpiv==len(piv): sol=None; break
                v=R[r,len(piv)]; sol[cpiv]=F(int(v.p),int(v.q))
            if sol is None or any(s is None for s in sol): print('  inconsistent at',b); continue
            for k,i in enumerate(piv): z2[i]=sol[k]
        # verify
        okE=all(sum(e*x for e,x in zip(row,z2))+d==0 for row,d in zip(E,D))
        bad=0
        for row,cc in zip(V,c):
            if sum(a*x for a,x in zip(row,z2) if a)+cc<0: bad+=1
        print(f'  bits {b}: eq {okE}, violated {bad}/{len(V)}',flush=True)
        if okE and bad==0: return z2
    return None

if __name__=="__main__":
    kind,fn=sys.argv[1],sys.argv[2]
    C=pickle.load(open(fn,'rb'))
    if kind=='bulk':
        import unif2; V,c,E,D=unif2.build(C['ra'],C['h'],C['K'],C['n0']); assert C['unk']==unif2.UNK
    elif kind=='win':
        mod=importlib.import_module(sys.argv[3]); V,c,LAB,E,D=mod.build(C['SIG'],C['K'],C['n0'],SIGA=C['SIGA']); assert [tuple(u) for u in C['unk']]==[tuple(u) for u in mod.UNK]
    elif kind=='mid':
        import unif_mid; V,c,E,D=unif_mid.build(C['T0'],C['RHO0'],C['K']); assert C['unk']==unif_mid.UNK
    elif kind=='inf':
        import unif_inf; V,c,E,D=unif_inf.build(C['R0'],C['K'],C['n0']); assert C['unk']==unif_inf.UNK
    V=[[F(x) for x in row] for row in V]; c=[F(x) for x in c]; E=[[F(x) for x in row] for row in E]; D=[F(x) for x in D]
    z=[F(x) for x in C['z']]
    z2=reround(V,c,E,D,z)
    if z2 is None: print(fn,'FAILED'); sys.exit(1)
    C2=dict(C); C2['z']=z2
    out=os.path.join(os.path.dirname(fn) or '.','rr_'+os.path.basename(fn))
    pickle.dump(C2,open(out,'wb')); print(fn,'->',out,'max den digits',max(len(str(x.denominator)) for x in z2))
