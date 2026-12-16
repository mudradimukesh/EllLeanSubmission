"""Assemble the single-file Left to Solve submission proofs/ell-graph-suppressors-moran-bd.lean.
usage: python3 assemble.py OUT.lean [famk.pkl] [ph_prefix]
Modules are concatenated (each in its own `section`), comments stripped, unreachable declarations dropped."""
import re, sys, pickle

MODS = "Core Ell Resid Poly ResPoly Eng CertN CertK UnifMainK CertNK CertNF Bridge".split()
D = '/home/claude/ell/lean/EllFormal/'
out = sys.argv[1]
famk = sys.argv[2] if len(sys.argv) > 2 else '/home/claude/ell/famk12r2.pkl'
phpre = sys.argv[3] if len(sys.argv) > 3 else '/home/claude/ell/pc_'
NS = list(range(2, 12))

def strip(s):
    # nested block comments
    o, i, depth = [], 0, 0
    while i < len(s):
        if s.startswith('/-', i):
            depth += 1; i += 2; continue
        if depth and s.startswith('-/', i):
            depth -= 1; i += 2; continue
        if depth:
            i += 1; continue
        if s.startswith('--', i):
            j = s.find('\n', i); i = j if j >= 0 else len(s); continue
        o.append(s[i]); i += 1
    s = ''.join(o)
    s = re.sub(r'[ \t]+\n', '\n', s)
    s = re.sub(r'\n\s*\n+', '\n', s)
    return s

DECL = re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:noncomputable\s+|private\s+|protected\s+)*'
                  r'(theorem|lemma|def|abbrev|instance|structure|inductive|class)\b\s*([^\s:({\[]*)')
CMD = re.compile(r'^(theorem|lemma|def|abbrev|instance|structure|inductive|class|noncomputable|private|protected|@\[|'
                 r'set_option|namespace|end|section|open|variable|attribute|universe)\b')


def parse_binders(b):
    """split a binder string like '{V : Type*} [Fintype V] (G : FGraph V)' into [(text, names, isinst)]"""
    out, depth, cur = [], 0, ''
    for ch in b:
        if ch in '([{⦃':
            if depth == 0: cur = ''
            depth += 1
        cur += ch
        if ch in ')]}⦄':
            depth -= 1
            if depth == 0:
                inner = cur[1:-1]
                if cur[0] == '[':
                    nm = [inner.split(':')[0].strip()] if ':' in inner else []
                    out.append((cur, nm, True, set(re.findall(r"[\w'!?]+", inner))))
                elif ':' in inner:
                    nm = inner.split(':')[0].split()
                    out.append((cur, nm, False, set(re.findall(r"[\w'!?]+", inner.split(':', 1)[1]))))
                cur = ''
    return out

def inline_vars(blocks):
    scopes = [[]]
    res = []
    for t in blocks:
        st = t.strip()
        if re.match(r'^variable\b', st):
            scopes[-1].extend(parse_binders(st[len('variable'):]))
            continue
        if re.match(r'^(namespace|section|noncomputable section)\b', st):
            scopes.append([]); res.append(t); continue
        if re.match(r'^end\b', st):
            if len(scopes) > 1: scopes.pop()
            res.append(t); continue
        lines = t.split('\n')
        hi = next((k for k, l in enumerate(lines) if not (l.startswith('set_option') and l.rstrip().endswith(' in')) and not re.match(r'^@\[[^\]]*\]\s*$', l)), 0)
        head = '\n'.join(lines[hi:])
        dm = re.match(r'^((?:@\[[^\]]*\]\s*)?(?:noncomputable\s+|private\s+|protected\s+)*(theorem|lemma|def|abbrev|instance|structure|inductive|class)\b\s*)([^\s:({\[]*)', head)
        allv0 = [v for sc in scopes for v in sc]
        allv = []
        for k, v in enumerate(allv0):
            key = tuple(v[1]) if not v[2] else v[0]
            later = [w for w in allv0[k+1:] if (tuple(w[1]) if not w[2] else w[0]) == key]
            if not later: allv.append(v)
        if not dm or not allv:
            res.append(t); continue
        kind = dm.group(2)
        rest = head[dm.end():]
        if kind in ('theorem', 'lemma'):
            sig = rest.split(':=', 1)[0]
        else:
            sig = rest
        sigw = set(re.findall(r"[\w'!?]+", sig))
        own = set()
        # names bound by the declaration's own binders (before the first top-level colon)
        k2, depth = 0, 0
        while k2 < len(rest):
            ch = rest[k2]
            if ch in '([{⦃': depth += 1
            elif ch in ')]}⦄': depth -= 1
            elif ch == ':' and depth == 0: break
            elif ch == '|' and depth == 0: break
            k2 += 1
        for b in parse_binders(rest[:k2]):
            if not b[2]: own |= set(b[1])
        inc = [False] * len(allv)
        for i, (txt, nms, inst, deps) in enumerate(allv):
            if not inst and any(nm in sigw and nm not in own for nm in nms):
                inc[i] = True
        changed = True
        while changed:
            changed = False
            for i, (txt, nms, inst, deps) in enumerate(allv):
                if inc[i] and not inst:
                    for j, (t2, n2, i2, d2) in enumerate(allv):
                        if not inc[j] and not i2 and set(n2) & deps:
                            inc[j] = True; changed = True
        incnames = set(nm for i, v in enumerate(allv) if inc[i] and not v[2] for nm in v[1])
        for i, (txt, nms, inst, deps) in enumerate(allv):
            if inst and not inc[i]:
                tv = deps & set(nm for v in allv if not v[2] for nm in v[1])
                if tv and tv <= incnames:
                    inc[i] = True
        bind = ' '.join(v[0] for i, v in enumerate(allv) if inc[i])
        if bind:
            newhead = head[:dm.end()] + ' ' + bind + rest
            t = '\n'.join(lines[:hi] + [newhead]) if hi else newhead
        res.append(t)
    return res

imports, chunks = set(), []   # chunk: (kind, name, text, module)
for m in MODS:
    s = open(D + m + '.lean').read()
    for line in s.splitlines():
        if line.startswith('import ') and 'Mathlib' in line or line.startswith('import Statements'):
            imports.add(line.strip())
    s = '\n'.join(l for l in s.splitlines() if not l.startswith('import '))
    s = strip(s)
    s = s.replace('deriving Repr, Inhabited', 'deriving Inhabited')
    lines = s.split('\n')
    cur, pending = [], []
    blocks = []
    for line in lines:
        if line and not line[0].isspace() and CMD.match(line):
            if cur:
                blocks.append(cur)
            cur = [line]
            continue
        if cur: cur.append(line)
        elif line.strip(): cur = [line]
    if cur: blocks.append(cur)
    # merge `set_option ... in` / bare attribute lines with the following block
    merged, carry = [], []
    for b in blocks:
        t = '\n'.join(b)
        if (re.match(r'^set_option\s+\S+\s+\S+\s+in\s*$', t)) or re.match(r'^@\[[^\]]*\]\s*$', t):
            carry.append(t); continue
        merged.append('\n'.join(carry + [t])); carry = []
    merged = inline_vars(merged)
    chunks.append(('open', None, 'section', m))
    nsec = 0
    for t in merged:
        first = [l for l in t.split('\n') if not l.startswith('set_option') or ' in' not in l]
        head = first[0] if first else t
        dm = DECL.match(head)
        if dm and dm.group(2):
            chunks.append(('decl', dm.group(2), t, m))
        elif dm and dm.group(1) == 'instance':
            chunks.append(('keep', None, t, m))
        else:
            if re.match(r'^noncomputable section\s*$', t.strip()):
                nsec += 1
            if re.match(r'^(namespace|section)\b', t) or t.strip() == 'noncomputable section':
                pass
            chunks.append(('cmd', None, t, m))
    stack = []
    for k, nm, t, mm in chunks:
        if mm != m or k == 'open': continue
        if k not in ('cmd',): continue
        for l in t.split('\n'):
            mt = re.match(r'^namespace\s+(\S+)', l)
            if mt: stack.append(mt.group(1)); continue
            mt = re.match(r'^(?:noncomputable\s+)?section\b\s*(\S*)', l)
            if mt: stack.append(mt.group(1)); continue
            if re.match(r'^end\b', l): stack.pop()
    for nm in reversed(stack):
        chunks.append(('cmd', None, ('end ' + nm).strip(), m))
    chunks.append(('close', None, 'end', m))

GLUE = open('/home/claude/ell/glue.lean').read()

# data
def gen_data(fam_idx=None, ns=NS):
    fam = pickle.load(open(famk, 'rb'))
    data = ['noncomputable section', 'namespace EllData', 'open PC', 'set_option maxHeartbeats 0', 'set_option linter.defProp false']
    for k, (nm, term) in enumerate(fam):
        if fam_idx is not None and k not in fam_idx: continue
        data.append('def F%d : FamK := %s' % (k, term.replace(', ', ',')))
        for suf, what in (('a', 'chkPre'), ('b', 'chkReg 0 0'), ('c', 'chkReg 1 0'), ('d', 'chkReg 1 1')):
            data.append('def t%d%s : F%d.%s = true := by decide +kernel' % (k, suf, k, what))
        data.append('theorem t%d : F%d.chk = true := F%d.chk_of_parts t%da t%db t%dc t%dd' % ((k,) * 7))
    for n in ns:
        s0 = pickle.load(open('%s%d.pkl' % (phpre, n), 'rb')).replace(', ', ',')
        s0 = s0.strip()
        assert s0[0] == '[' and s0[-1] == ']'
        pcs = re.split(r'\},\s*\{', s0[1:-1])
        names = []
        for k, pc in enumerate(pcs):
            pc = pc.strip()
            if not pc.startswith('{'): pc = '{' + pc
            if not pc.endswith('}'): pc = pc + '}'
            data.append('def P%d_%d : PieceF := %s' % (n, k, pc))
            data.append('def c%d_%d : P%d_%d.chk %d = true := by decide +kernel' % (n, k, n, k, n))
            names.append(k)
        data.append('def P%d : List PieceF := [%s]' % (n, ','.join('P%d_%d' % (n, k) for k in names)))
        data.append('def c%d : chkNF %d P%d = true := chkNF_of (by decide +kernel)\n  (by simp only [P%d, List.all_cons, List.all_nil, %s, Bool.and_true])' % (
            n, n, n, n, ', '.join('c%d_%d' % (n, k) for k in names)))
    if fam_idx is None:
        nb = len(fam) - 3
        bl = ','.join('F%d' % k for k in range(2, 2 + nb))
        ts = ', '.join('t%d' % k for k in range(len(fam)))
        data.append('def uall : chkAllU 12 F0 F1 [%s] F%d = true := by\n  simp only [chkAllU, chainU, %s, Bool.and_true]\n  decide +kernel' % (bl, len(fam) - 1, ts))
    data.append('end EllData')
    data.append('end')
    return data
if len(sys.argv) > 4:
    # test mode: python3 assemble.py OUT famk phpre TEST famidx ns
    fi = [int(x) for x in sys.argv[5].split(',') if x]
    nsx = [int(x) for x in sys.argv[6].split(',') if x]
    hdr = 'import EllFormal.UnifMainK\nimport EllFormal.CertNF\nset_option maxRecDepth 100000\n'
    open(out, 'w').write(hdr + '\n'.join(gen_data(fi, nsx)) + '\n')
    sys.exit(0)
data = gen_data()
DATA = '\n'.join(data)

# reachability over declaration names (short-name matching, conservative)
def words(t):
    return set(re.findall(r"[\w'!?]+", t))
names = {}
for i, (k, nm, t, m) in enumerate(chunks):
    if k == 'decl':
        names.setdefault(nm.split('.')[-1], []).append(i)
keep = set(i for i, c in enumerate(chunks) if c[0] != 'decl' or re.search(r'^(?:@\[[^\]]*\]\s*)?(?:noncomputable\s+)?instance\b', c[2], re.M))
for i, (k, nm, t, m) in enumerate(chunks):
    if k == 'decl' and t.lstrip().startswith('@[simp') or (k == 'decl' and re.search(r'^@\[[^\]]*simp', t, re.M)):
        keep.add(i)
work = list(keep)
seen_words = set()
def visit(t):
    for w in words(t):
        for part in [w] + w.split('.'):
            if part in names:
                for j in names[part]:
                    if j not in keep:
                        keep.add(j); work.append(j)
visit(GLUE + DATA)
while work:
    i = work.pop()
    visit(chunks[i][2])
body = []
for i, c in enumerate(chunks):
    if i in keep:
        body.append(c[2])
mathlib_imports = sorted(x for x in imports if 'Mathlib' in x) + ['import Mathlib.Tactic.IntervalCases', 'import Mathlib.LinearAlgebra.FiniteDimensional.Basic']
mathlib_imports = sorted(set(mathlib_imports))
header = '\n'.join(mathlib_imports + ['import Statements.«ell-graph-suppressors-moran-bd»']) + '\n'
txt = header + '\n'.join(body) + '\n' + DATA + '\n' + GLUE
open(out, 'w').write(txt)
dropped = [chunks[i][1] for i in range(len(chunks)) if i not in keep]
print('size', len(txt), 'code', len(txt) - len(DATA), 'data', len(DATA), 'dropped', len(dropped))
print(' '.join(dropped))
