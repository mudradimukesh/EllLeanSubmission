from cert2 import *
_pc={}
def pointwise(nv,rv,exclude_abs=True,box=None):
    key=0
    if key not in _pc:
        _pc[key]={h:([sp.lambdify((n,r,x,y),RES[h].coeff(s)) for s in names], sp.lambdify((n,r,x,y),RES[h].subs({s:0 for s in names}))) for h in CONF}
    F=_pc[key]
    A=[];b=[];keys=[]
    for h in CONF:
        cf,cst=F[h]
        for i in range(nv+1):
            for j in range(nv+1):
                if (h,i,j) in (((0,0),0,0),((1,1),nv,nv)): continue
                X,Y=i/nv,j/nv
                A.append([-float(f(nv,rv,X,Y)) for f in cf]); b.append(float(cst(nv,rv,X,Y))); keys.append((h,i,j))
    lin,obj,fixc=numeric(3)
    A.append([-float(f(nv,rv)) for f in fixc]); b.append(0.0); keys.append('fix')
    c=[float(f(nv,rv)) for f in obj]
    res=linprog(c,A_ub=np.array(A),b_ub=np.array(b),bounds=[(None,None)]*len(c),method='highs')
    tight=[keys[k] for k in range(len(keys)) if res.status==0 and abs(res.slack[k])<1e-9*max(1,abs(b[k]))]
    return res,tight
if __name__=="__main__":
    for nv in [20,40]:
        for rv in [5,10,100]:
            res,t=pointwise(nv,rv); print(nv,rv,res.status,res.fun,t[:12])
