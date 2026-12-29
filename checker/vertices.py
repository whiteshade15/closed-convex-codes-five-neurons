# vertices.py: exact code of a family of closed polyhedra V_i = {x : a.x <= b}, integer coefficients, d = 2 or 3.
#  1. all vertices of the arrangement of boundary hyperplanes (d independent hyperplanes), in exact arithmetic;
#  2. at each vertex v, the faces of the arrangement incident to v are those of the central arrangement of the
#     hyperplanes through v; their sign vectors are enumerated by slicing at critical values (fractions).
# Completeness: the normals are required to span R^d; then every face has a vertex in its closure, and near that
# vertex it coincides with a face of the local central arrangement. The word is constant on a face.
import itertools
from fractions import Fraction as Fr
from math import gcd
def det3(a,b,c): return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
def sgn(x): return (x>0)-(x<0)
def _solve_e1(rows):
    k=len(rows); d=len(rows[0])
    M=[[Fr(rows[i][j]) for i in range(k)]+[Fr(1 if j==0 else 0)] for j in range(d)]
    r=0
    for c in range(k):
        p=next((i for i in range(r,d) if M[i][c]!=0),None)
        if p is None: return None
        M[r],M[p]=M[p],M[r]; M[r]=[x/M[r][c] for x in M[r]]
        for i in range(d):
            if i!=r and M[i][c]!=0: f=M[i][c]; M[i]=[a-f*b for a,b in zip(M[i],M[r])]
        r+=1
    if any(M[i][k]!=0 for i in range(r,d)): return None
    return [M[i][k] for i in range(k)]
def signvecs(P,d):
    """Sign vectors (sign(a.x-b)) realized by the affine arrangement P = [(a,b)] in Q^d (small arrangements)."""
    if d==0: return {tuple(sgn(-b) for a,b in P)}
    crit=set(); nz=[(a,b) for a,b in P if any(a)]
    for k in range(1,d+1):
        for sub in itertools.combinations(nz,k):
            lam=_solve_e1([h[0] for h in sub])
            if lam is not None: crit.add(sum(l*h[1] for l,h in zip(lam,sub)))
    crit=sorted(crit)
    xs=[Fr(0)] if not crit else [crit[0]-1]+[z for i,c in enumerate(crit) for z in ([c,(c+crit[i+1])/2] if i+1<len(crit) else [c,c+1])]
    out=set()
    for x in xs: out|=signvecs([(a[1:],b-a[0]*x) for a,b in P],d-1)
    return out
_cache={}
def local(N,d):
    key=(tuple(N),d)
    if key not in _cache: _cache[key]=signvecs([(a,Fr(0)) for a in N],d)
    return _cache[key]
def code_exact(V,d):
    planes={}; mem=[]
    for H in V:
        L=[]
        for a,b in H:
            g=0
            for x in a: g=gcd(g,x)
            if g==0:
                if b<0: L.append(None)      # constraint 0 <= b is false: empty set
                continue
            g=gcd(g,b); a=tuple(x//g for x in a); b//=g
            s=1 if next(x for x in a if x)>0 else -1
            key=(tuple(s*x for x in a),s*b); j=planes.setdefault(key,len(planes)); L.append((j,s))
        mem.append(L)
    PL=sorted(planes,key=planes.get); n=len(PL)
    # rank
    if d==2: assert any(PL[i][0][0]*PL[j][0][1]-PL[i][0][1]*PL[j][0][0] for i in range(n) for j in range(i)), 'normals of rank < 2'
    verts=set()
    if d==2:
        for i in range(n):
            (a,b),p=PL[i]
            for j in range(i):
                (c,e),q=PL[j]; D=a*e-b*c
                if D:
                    x=p*e-b*q; y=a*q-p*c
                    if D<0: D,x,y=-D,-x,-y
                    g=gcd(gcd(D,x),y); verts.add((x//g,y//g,D//g))
    else:
        for i in range(n):
            A,p=PL[i]
            for j in range(i):
                B,q=PL[j]
                cr=(A[1]*B[2]-A[2]*B[1],A[2]*B[0]-A[0]*B[2],A[0]*B[1]-A[1]*B[0])
                if not any(cr): continue
                for k in range(j):
                    C,r=PL[k]; D=cr[0]*C[0]+cr[1]*C[1]+cr[2]*C[2]
                    if D:
                        x=det3((p,A[1],A[2]),(q,B[1],B[2]),(r,C[1],C[2])); y=det3((A[0],p,A[2]),(B[0],q,B[2]),(C[0],r,C[2])); z=det3((A[0],A[1],p),(B[0],B[1],q),(C[0],C[1],r))
                        if D<0: D,x,y,z=-D,-x,-y,-z
                        g=gcd(gcd(D,x),gcd(y,z)); verts.add((x//g,y//g,z//g,D//g))
        assert verts,'normals of rank < 3'
    words=set(); seen=set()
    for v in verts:
        den=v[-1]; sg=[sgn(sum(a[t]*v[t] for t in range(d))-b*den) for a,b in PL]
        Z=[j for j in range(n) if sg[j]==0]
        for tau in local([PL[j][0] for j in Z],d):
            full=list(sg)
            for j,t in zip(Z,tau): full[j]=t
            full=tuple(full)
            if full in seen: continue
            seen.add(full)
            words.add(frozenset(i+1 for i,L in enumerate(mem) if all(x is not None and full[x[0]]*x[1]<=0 for x in L)))
    return words
