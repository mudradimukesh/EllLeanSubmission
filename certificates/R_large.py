from certify import certify, pmul, psub, trim
import sys
def strip(c):
    # remove factors (r-1) and r from integer poly c (low->high)
    from flint import fmpz_poly
    z=fmpz_poly(c); e1=e0=0
    while z(1)==0: z,_=divmod(z,fmpz_poly([-1,1])); e1+=1
    while z[0]==0: z,_=divmod(z,fmpz_poly([0,1])); e0+=1
    # remove (r+1) factors too
    e2=0
    while z(-1)==0: z,_=divmod(z,fmpz_poly([1,1])); e2+=1
    return [int(z[k]) for k in range(z.degree()+1)], e1, e0, e2
if __name__=="__main__":
  for n in range(int(sys.argv[1]), int(sys.argv[2])+1):
      ok,P,Q = certify(n, log=lambda m: None); N=2*n+2
      S=[1]*N
      num = psub(pmul([0]*(N-1)+[N], Q), pmul(P, S))
      c,e1,e0,e2 = strip(trim(num))
      if c[-1]<0: c=[-x for x in c]
      neg=sum(x<0 for x in c)
      print(f"N={N}: num = (r-1)^{e1} r^{e0} (r+1)^{e2} R, deg R {len(c)-1}: negative coeffs in r: {neg}", flush=True)
