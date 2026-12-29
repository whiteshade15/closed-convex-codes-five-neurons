#!/usr/bin/env python3
"""complexes5.py: is the list of 22 complexes complete?
Enumerates all simplicial complexes on at most five vertices up to isomorphism, computes the mandatory words
(F2-homology of the links, indep.acyclique) and keeps those with a non-empty intersection of facets that is neither
a facet nor a mandatory word. The result is compared with the 22 complexes of Table 1.
Also counts the codes without local obstructions that miss an intersection of facets."""
from itertools import combinations, permutations
import indep
SUB=[frozenset(c) for k in range(1,6) for c in combinations(range(1,6),k)]
PERMS=list(permutations(range(1,6)))
def canon(fac):
    return min(tuple(sorted(tuple(sorted(p[i-1] for i in f)) for f in fac)) for p in PERMS)
def tous():
    # a complex = a subset of SUB closed under taking subsets; faces are decided by increasing size
    out=[]
    def rec(k,K):
        if k==len(SUB): out.append(frozenset(K)); return
        s=SUB[k]
        rec(k+1,K)
        if all((s-{v}) in K for v in s if len(s)>1): K.add(s); rec(k+1,K); K.discard(s)
    rec(0,set()); return out
ALL=tous(); print('labelled complexes on a subset of {1..5} (empty one included):',len(ALL))
classes={}
for K in ALL:
    if not K: continue
    fac=[s for s in K if not any(s<t for t in K)]
    classes.setdefault(canon(fac),(K,fac))
nv=lambda K: sum(1 for s in K if len(s)==1)
print('isomorphism classes of non-empty complexes:',len(classes),'; by number of vertices:',{n:sum(1 for K,_ in classes.values() if nv(K)==n) for n in range(1,6)})
GPc={canon([indep.W(x) for x in indep.GP[n][0].split()]):n for n in indep.GP}
assert len(GPc)==22
found={}
for c,(K,fac) in classes.items():
    mand={s for s in K if s not in fac and not indep.acyclique({t-s for t in K if s<t})}
    inter=set()
    for k in range(2,len(fac)+1):
        for cc in combinations(fac,k):
            i=frozenset.intersection(*cc)
            if i: inter.add(i)
    assert mand<=inter
    if inter-mand-set(fac): found[c]=(len(K)-len(fac)-len(mand), len(inter-mand-set(fac)))
print('complexes whose minimal code misses a non-empty intersection of facets:',len(found))
print('  same as the 22 of Table 1, up to isomorphism:',set(found)==set(GPc))
for n in indep.GP:
    cx=indep.Complexe(n)
    if cx.mand!=cx.mand_GP: print('  mandatory words of',n,'recomputed but not in Table 1:',sorted(map(indep.S_,cx.mand-cx.mand_GP)),'; in Table 1 but not recomputed:',sorted(map(indep.S_,cx.mand_GP-cx.mand)))
tot=sum(2**n for n,k in found.values()); tg=sum(2**n-2**(n-k) for n,k in found.values())
n4,k4=found[canon([indep.W(x) for x in indep.GP['C4'][0].split()])]
print(f"codes without local obstructions on these 22 complexes: {tot} (of which on the complex of C4: {2**n4}); without C4: {tot-2**n4}; targets without C4: {tg-(2**n4-2**(n4-k4))}")
