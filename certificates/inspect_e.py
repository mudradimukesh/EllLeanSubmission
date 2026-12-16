from shape_r import exact_x
from flint import fmpq
n=8; N=2*n+2
for r in (fmpq(3,2), fmpq(4)):
    X=exact_x(n,r); C=1-r**(-N)
    print(f"r={r}: scaled e~(S) = (x - h_M) * r^m * C / ((n-1)(r-1)),  rows i=0..n, cols j=0..n")
    for (a,b) in ((0,0),(1,0),(1,1)):
        print(f" (a,b)=({a},{b})")
        for i in range(0,n+1,2):
            row=[]
            for j in range(0,n+1,2):
                s=(i,j,a,b); m=sum(s)
                hM=(1-r**(-m))/C
                e=(X[s]-hM)*r**m*C/((n-1)*(r-1))
                row.append(f"{float(e):8.3f}")
            print("   i=%d "%i+" ".join(row))
