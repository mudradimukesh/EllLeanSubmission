import pickle, re, sys
from fractions import Fraction as F
for n in range(2,12):
    s=pickle.load(open(f'ph_{n}.pkl','rb')).replace(', ',',').strip()
    pcs=re.split(r'\},\s*\{',s[1:-1])
    out=[]
    for pc in pcs:
        pc=pc.strip().lstrip('{').rstrip('}')
        d=int(re.search(r'd := (\d+)',pc).group(1))
        L=int(re.search(r'L := (\d+)',pc).group(1))
        inf='inf := true' in pc
        t0=pc.index('tab := [')+len('tab := [')
        # find matching bracket
        depth=1;k=t0
        while depth:
            if pc[k]=='[': depth+=1
            elif pc[k]==']': depth-=1
            k+=1
        tabtxt=pc[t0:k-1]
        rows=[[int(x) for x in r.split(',') if x!=''] for r in re.findall(r'\[([^\[\]]*)\]',tabtxt)]
        assert len(rows)==n+1
        extra=''
        if d==3 and not inf:
            assert L%(n*(n+3))==0; an=L//(n*(n+3))
            nr=[]
            for i,r in enumerate(rows):
                q=[]; pos=0
                for j in range(i,n+1):
                    for a in (0,1):
                        for b in (0,1):
                            c=r[pos:pos+3]; pos+=3
                            if j>i or a<=b:
                                assert c[0]==((n*a-i)+(n*b-j))*an-(c[1]+c[2]), (n,i,j,a,b)
                            q+=c[1:]
                assert pos==len(r)
                nr.append(q)
            rows=nr; d=2; extra=',md := 1,an := %d,m := %d'%(an,n)
        elif inf:
            assert d==4
            nr=[]
            for i,r in enumerate(rows):
                q=[]
                for p in range(0,len(r),4):
                    assert r[p]==0; q+=r[p+1:p+4]
                nr.append(q)
            rows=nr; d=3; extra=',md := 2'
        else:
            assert d==2
        newtab='['+','.join('['+','.join(map(str,r))+']' for r in rows)+']'
        pc2=pc[:t0-len('tab := [')]+'tab := '+newtab+pc[k:]
        pc2=re.sub(r'd := \d+','d := %d'%d,pc2,count=1)
        out.append('{'+pc2+extra+'}')
    res='['+',\n  '.join(out)+']'
    pickle.dump(res,open(f'pc_{n}.pkl','wb'))
    print(n,len(s),len(res))
