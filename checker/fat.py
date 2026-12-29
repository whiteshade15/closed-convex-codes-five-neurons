# fat.py: tools for Proposition 4 of NOTE.md (adding words below an atom with non-empty interior), in dimension 2.
# For a facet α, looks for a rational point x strictly inside every V_i (i in α) and outside every V_j (j not in α):
# an exact witness that the atom of α has non-empty interior.
from fractions import Fraction as Fr
from itertools import combinations
from lib import *
def vertices(V):
    L=[(a,b) for H in V for a,b in H]; P=set()
    for (a,b),(c,e) in combinations(L,2):
        D=a[0]*c[1]-a[1]*c[0]
        if D: P.add((Fr(b*c[1]-a[1]*e,D),Fr(a[0]*e-b*c[0],D)))
    return P
def inside(H,x,strict=False): return all((a[0]*x[0]+a[1]*x[1]<b) if strict else (a[0]*x[0]+a[1]*x[1]<=b) for a,b in H)
def fat_witness(V,alpha,P=None):
    """rational point strictly inside V_i (i in α), outside V_j (j not in α); None if none is found"""
    P=P if P is not None else vertices(V)
    Q=[p for p in P if all(inside(V[i-1],p) for i in alpha)]
    for t in combinations(Q,3):
        x=((t[0][0]+t[1][0]+t[2][0])/3,(t[0][1]+t[1][1]+t[2][1])/3)
        if is_witness(V,alpha,x): return x
    return None
def is_witness(V,alpha,x): return all(inside(V[i-1],x,True) for i in alpha) and not any(inside(V[j-1],x) for j in range(1,6) if j not in alpha)
def fat_closure(cx,S0,fat):
    """all S obtained by adding to S0 optional words strictly contained in a fat facet"""
    add=[k for k,w in enumerate(cx.opt) if any(w<a for a in fat)]
    out=[S0]
    for k in add: out+=[s|1<<k for s in out]
    return set(out)
