import sys, pickle
sys.path.insert(0,'/home/claude/ell')
import lean_export_nk as NK
KS=tuple(int(x) for x in sys.argv[2].split(',')) if len(sys.argv)>2 else (16,20,24,28,32,40,56,72)
src=open('/home/claude/ell/lean_export_nk.py').read()
# patch grid list
NK_round_src=src[src.index('def round_piece'):src.index('def lit(')].replace('for k in (40,56,72,96,128):','for k in KS:')
exec(NK_round_src, NK.__dict__ | {'KS':KS}, ns:={})
NK.round_piece=ns['round_piece']; ns['round_piece'].__globals__['KS']=KS
fsrc=src[src.index('def export_F'):src.index('def main_F')]
fsrc=fsrc.replace("tabI={s:[int(c*L) for c in p] for s,p in pc.tab.items()}",
 "dd=max(len(p) for p in pc.tab.values()); tabI={s:[int(c*L) for c in p]+[0]*(dd-len(p)) for s,p in pc.tab.items()}")
fsrc=fsrc.replace("""        rows=[]
        for i in range(n+1):
            rj=[]
            for j in range(n+1):
                rj.append('['+', '.join(lit(tabI[(i,j,aa,bb)]) for aa in (0,1) for bb in (0,1))+']')
            rows.append('['+', '.join(rj)+']')""","""        rows=[]
        for i in range(n+1):
            fl=[]
            for j in range(i,n+1):
                for aa in (0,1):
                    for bb in (0,1):
                        fl+= tabI[(i,j,aa,bb)] if (j>i or aa<=bb) else [0]*dd
            rows.append('['+','.join(str(int(x)) for x in fl)+']')""")
fsrc=fsrc.replace("w := %d, tab := [%s]","w := %d, d := %d, tab := [%s]").replace("a,b,q,L,w,', '.join(rows)","a,b,q,L,w,dd,','.join(rows)")
fsrc=fsrc.replace("def lit(l): return '['+', '.join(str(int(x)) for x in l)+']'","")
g=dict(NK.__dict__); g['round_piece']=ns['round_piece']
exec(fsrc,g)
n=int(sys.argv[1])
s=g['export_F'](n)
pickle.dump(s,open(f'/home/claude/ell/ph_{n}.pkl','wb'))
print('SIZE',n,len(s))
