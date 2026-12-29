# lib.py: the complexes of Goldrup and Phillipson (Table 1), mandatory words, automorphisms, restriction (operation 3 of PROOF.md), exact code computation.
# In Δ(C4) the labels are those of arXiv:2612.03391; it is used only in the preliminary test.
import sys, itertools, os
from itertools import combinations, permutations
from fractions import Fraction as F_
# --- exact computation of a code by slicing at critical values (fractions); same routine as in the repository closed-convex-codes-delta-c4 ---
def solve_e1(rows):
    """lambda with sum lambda_i rows_i = e1 if the rows are independent and it exists, else None."""
    k=len(rows);d=len(rows[0])
    M=[[F_(rows[i][j]) for i in range(k)]+[F_(1 if j==0 else 0)] for j in range(d)]
    r=0;piv=[]
    for c in range(k):
        p=next((i for i in range(r,d) if M[i][c]!=0),None)
        if p is None:return None
        M[r],M[p]=M[p],M[r];M[r]=[x/M[r][c] for x in M[r]]
        for i in range(d):
            if i!=r and M[i][c]!=0:f=M[i][c];M[i]=[a-f*b for a,b in zip(M[i],M[r])]
        piv.append(c);r+=1
    if any(M[i][k]!=0 for i in range(r,d)):return None
    return [M[i][k] for i in range(k)]
def words(V,d):
    """Exact set of words of V (list of lists of half-spaces (a,b)) in Q^d."""
    if d==0:
        return {frozenset(i+1 for i,H in enumerate(V) if all(0<=b for a,b in H))}
    hyp=set()
    for H in V:
        for a,b in H:
            if any(a):
                p=next(x for x in a if x);hyp.add((tuple(F_(x)/p for x in a),F_(b)/p))
    hyp=list(hyp);crit=set()
    for k in range(1,d+1):
        for sub in itertools.combinations(hyp,k):
            lam=solve_e1([h[0] for h in sub])
            if lam is not None:crit.add(sum(l*h[1] for l,h in zip(lam,sub)))
    crit=sorted(crit)
    xs=[F_(0)] if not crit else [crit[0]-1]+[z for i,c in enumerate(crit) for z in ([c,(c+crit[i+1])/2] if i+1<len(crit) else [c,c+1])]
    out=set()
    for x in xs:
        out|=words([[(a[1:],b-a[0]*x) for a,b in H] for H in V],d-1)
    return out
# --- end of that routine ---
F={ 'C1':'123 124 145','C2':'134 135 234 12','C3':'134 235 345 12','C4':'2345 123 134 145','C5':'123 124 145 234','C6':'123 125 145 234',
'C7':'145 234 245 12 13','C8':'135 145 235 12 34','C9':'134 135 145 234 12','C10':'134 135 234 245 12',
'C11':'134 135 245 345 12','C12':'123 124 125 134 345','C13':'123 124 135 145 234','C14':'123 124 125 145 234',
'C15':'123 125 145 234 345','C16':'145 235 345 12 13 24','C17':'145 234 235 245 12 13','C18':'134 135 145 234 235 12',
'C19':'134 135 234 245 345 12','C20':'123 124 125 135 145 234','C21':'123 124 125 145 234 345','C22':'123 124 125 135 145 234 235'}
fs=lambda s:frozenset(int(c) for c in s)
st=lambda w:''.join(map(str,sorted(w))) or '0'
def faces(fac):
    S=set()
    for f in fac:
        for k in range(1,len(f)+1):
            for c in combinations(sorted(f),k): S.add(frozenset(c))
    return S
def collapsible(K):
    seen=set()
    def rec(K):
        if len(K)==1: return True
        if K in seen: return False
        seen.add(K)
        for s in K:
            sup=[t for t in K if s<t]
            if len(sup)==1 and len(sup[0])==len(s)+1 and rec(K-{s,sup[0]}): return True
        return False
    return len(K)>0 and rec(frozenset(K))
class Cx:
    def __init__(self,name):
        self.name=name; self.fac=[fs(x) for x in F[name].split()]; D=faces(self.fac); self.faces=D
        mand=set()
        for s in D:
            if s in self.fac: continue
            link={t-s for t in D if s<t}
            if not collapsible(link): mand.add(s)
        self.mand=mand
        self.base=set(self.fac)|mand|{frozenset()}
        self.opt=sorted(D-self.base,key=lambda w:(len(w),st(w)))
        self.idx={w:k for k,w in enumerate(self.opt)}
        inter=set()
        for k in range(2,len(self.fac)+1):
            for c in combinations(self.fac,k):
                i=frozenset.intersection(*c)
                if i: inter.add(i)
        self.cruzmask=sum(1<<self.idx[w] for w in inter if w in self.idx)   # S contains this mask <=> every intersection of facets is in the code
        self.auts=[p for p in permutations(range(1,6)) if {frozenset(p[i-1] for i in f) for f in self.fac}==set(self.fac)]
        self.n=len(self.opt); self.omegas=[frozenset(c) for r in range(1,5) for c in combinations(range(1,6),r)]
    def code(self,S): return self.base|{self.opt[k] for k in range(self.n) if S>>k&1}
    def mask(self,C): return sum(1<<self.idx[w] for w in C if w in self.idx)
    def name_S(self,S): return ' '.join(st(self.opt[k]) for k in range(self.n) if S>>k&1) or '-'
    def sym(self,S,p): return self.mask({frozenset(p[i-1] for i in w) for w in self.code(S)})
    def lemmeA(self,S,w): return S|self.mask({c&w for c in self.code(S)})
    def _tables(self):
        if hasattr(self,'_tA'): return
        self._tA=[(self.mask({c&w for c in self.base}),[self.mask({self.opt[k]&w}) for k in range(self.n)]) for w in self.omegas]
        self._tS=[[self.idx[frozenset(p[i-1] for i in self.opt[k])] for k in range(self.n)] for p in self.auts]
    def voisins(self,s):
        self._tables(); bits=[k for k in range(self.n) if s>>k&1]; out=[]
        for b,t in self._tA:
            x=s|b
            for k in bits: x|=t[k]
            out.append(x)
        for t in self._tS: out.append(sum(1<<t[k] for k in bits))
        return out
    def cloture(self,K):
        K=set(K); stk=list(K)
        while stk:
            s=stk.pop()
            for t in self.voisins(s):
                if t not in K: K.add(t); stk.append(t)
        return K
    def cruz(self,S): return S&self.cruzmask==self.cruzmask
    def targets(self): return [S for S in range(1<<self.n) if not self.cruz(S)]
def parse(line):
    t=line.split(); s,d=int(t[0]),int(t[1]); p=2; V=[]
    for i in range(5):
        k=int(t[p]); p+=1; H=[]
        for _ in range(k): H.append((tuple(int(x) for x in t[p:p+d]),int(t[p+d]))); p+=d+1
        V.append(H)
    assert p==len(t); return s,d,V
