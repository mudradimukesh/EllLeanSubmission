from dual_cert2s import run
import sys
d=int(sys.argv[1])
row=[]
for n,r in ((3,1.5),(6,2.0),(10,1.2),(10,1.5),(20,1.2),(20,1.5),(30,2.0),(30,1.3)):
    m=run(n,r,d); row.append(f"({n},{r}): {'%+.1e'%m if m is not None else 'fail'}")
print(f"deg {d}: "+"  ".join(row), flush=True)
