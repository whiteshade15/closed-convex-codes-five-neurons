#!/usr/bin/env python3
"""count_chan.py: how many of the 992 codes satisfy the criterion of Chan, Johnston, Lent, Ruys de Perez and Shiu
(arXiv:2011.04565v4, Theorem 5.1)? As read by us: there are neurons i, j, k, l, m such that, writing "s is a face" for
"s is contained in a codeword", ijk is a face, j implies i or k, ijkl is not a face, k implies j or l,
ijm and klm are faces, and ijkm is not a face. Used only for the count in Section 3 of NOTE.md.
Run after verif.py (reads classification.csv)."""
import csv, os
import indep
def criterion(C):
    face=lambda *s: any(set(s)<=c for c in C)
    R=range(1,6)
    for i in R:
        for j in R:
            for k in R:
                if not face(i,j,k) or not all(i in c or k in c for c in C if j in c): continue
                for l in R:
                    if face(i,j,k,l) or not all(j in c or l in c for c in C if k in c): continue
                    for m in R:
                        if face(i,j,m) and face(k,l,m) and not face(i,j,k,m): return True
    return False
rows=list(csv.DictReader(open(os.path.join(indep.HERE,'..','classification.csv'))))
hit={}; cx={}; clash=0
for r in rows:
    n=r['complex']; cx.setdefault(n,indep.Complexe(n))
    if criterion(cx[n].code(int(r['mask']))):
        if r['status'].startswith('not'): hit[n]=hit.get(n,0)+1
        else: clash+=1
print('non closed convex codes covered by the criterion:',sum(hit.values()),hit,'; closed convex codes covered:',clash)
