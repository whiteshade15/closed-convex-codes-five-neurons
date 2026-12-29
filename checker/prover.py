# prover.py: "minimum distance" prover of non-closed-convexity (see ../PROOF.md, Theorem D).
# Words = 5-bit masks. prove(C) returns a certificate (P, M, log) or None. No random search.
#
# Setting: compact realization (V_i) of C; P, M faces with P∪M not a face, so V_P ∩ V_M = ∅; (a,b) in V_P × V_M at
# minimum distance. Region 1: R1 = conv(a ∪ V_M) \ {a}, convex, without points of V_P. Region 2: R2 = conv(b ∪ V_P) \ {b},
# convex, without points of V_M. A "fact" (X,t) states: some point whose word contains X lies in R1 (t=1),
# in R2 (t=2) or in R1 ∩ R2 (t=3).
from itertools import combinations
def faces_of(C):
    F=set()
    for c in C:
        s=c
        while True:
            F.add(s)
            if s==0: break
            s=(s-1)&c
    F.discard(0); return sorted(F)
def reach(G,starts,deadmask0=0):
    """states (word, neurons switched off) reachable along a segment: consecutive words are comparable, each neuron is an interval."""
    seen=set(); st=[(c,0) for c in starts]
    for s in st: seen.add(s)
    while st:
        c,dead=st.pop()
        for v in G:
            if v==c or (v&c!=v and v&c!=c) or v&dead: continue
            s=(v,dead|(c&~v))
            if s not in seen: seen.add(s); st.append(s)
    return seen
def forced(G,S0,S1,Z=None):
    """true if every admissible path in G from S0 to S1 goes through a word containing Z (Z None: there is no path)."""
    H=[c for c in G if Z is None or c&Z!=Z]; Hs=set(H)
    A=[c for c in S0 if c in Hs]; B={c for c in S1 if c in Hs}
    if not A or not B: return True
    return not any(c in B for c,_ in reach(H,A))
def prove_PM(C,FA,P,M,maxit=8):
    ok={1:[c for c in C if c&P!=P], 2:[c for c in C if c&M!=M]}
    ok[3]=[c for c in ok[1] if c&M!=M]
    TP=[q for q in C if q&P==P]; TM=[q for q in C if q&M==M]
    L=[]; log=[]
    def add(X,t,r):
        if any(Y&X==X and u&t==t for Y,u in L): return False
        L[:]=[(Y,u) for Y,u in L if not (X&Y==Y and t&u==u)]; L.append((X,t)); log.append((X,t,r)); return True
    def side(apexwords,X,t,name):
        """segment from the apex (a in region 1, b in region 2) to a point whose word contains X; returns True on contradiction."""
        # the word just after the apex is an allowed word contained in the word of the apex; the segment stays in the region
        A=(P if name=='a' else M)&X; G=[c for c in ok[t] if c&A==A]
        st=[c for c in G if any(c&q==c for q in apexwords)]; end=[c for c in G if c&X==X]
        if forced(G,st,end): log.append(('contradiction: no path from',name,'to',X,t)); return True
        for Z in FA:
            if Z&A==A and not any(Y&Z==Z and u&t==t for Y,u in L) and forced(G,st,end,Z): add(Z,t,('side',name,X))
        return False
    for B in FA:
        if B&M==M: add(B,1,'point of V_M')
        if B&P==P: add(B,2,'point of V_P')
    # open segment ]a,b[: in R1 ∩ R2
    A=P&M; G=[c for c in ok[3] if c&A==A]; st=[c for c in G if any(c&q==c for q in TP)]; en=[c for c in G if any(c&q==c for q in TM)]
    if forced(G,st,en): log.append(('contradiction: no path from a to b',)); return log
    for Z in FA:
        if Z&A==A and forced(G,st,en,Z): add(Z,3,'segment ]a,b[')
    done=set()
    for it in range(maxit):
        new=False
        for X,t in list(L):
            if not any(c&X==X for c in ok[t]): log.append(('contradiction: no allowed word contains',X,t)); return log
            if t&1 and ('a',X,t) not in done:
                done.add(('a',X,t))
                if side(TP,X,1,'a'): return log
                new=True
            if t&2 and ('b',X,t) not in done:
                done.add(('b',X,t))
                if side(TM,X,2,'b'): return log
                new=True
        for (X,t),(Y,u) in combinations(list(L),2):
            r=t&u
            if not r or (X,t,Y,u) in done: continue
            done.add((X,t,Y,u))
            A=X&Y; G=[c for c in ok[r] if c&A==A]; S0=[c for c in G if c&X==X]; S1=[c for c in G if c&Y==Y]
            if forced(G,S0,S1): log.append(('contradiction: no path between',X,t,Y,u)); return log
            for Z in FA:
                if Z&A==A and not any(W&Z==Z and v&r==r for W,v in L) and forced(G,S0,S1,Z):
                    if add(Z,r,('segment',X,t,Y,u)): new=True
        if not new: break
    return None
def prove(C):
    C=sorted(set(C)); FA=faces_of(C); FS=set(FA)
    for P in FA:
        for M in FA:
            if P<M and (P|M) not in FS:
                r=prove_PM(C,FA,P,M)
                if r: return (P,M,r)
    return None
w2m=lambda w:sum(1<<(i-1) for i in w)
m2s=lambda m:''.join(str(i+1) for i in range(5) if m>>i&1) or '0'
