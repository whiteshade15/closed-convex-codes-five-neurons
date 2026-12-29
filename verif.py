#!/usr/bin/env python3
"""verif.py: standalone exact checker for the classification of five-neuron codes (21 complexes, Δ(C4) excluded).
Usage: python3 verif.py [--fast]     See PROOF.md. Python 3 standard library, no random seed.
Reads realizations/<C>.txt (integer polyhedra) and realizations/<C>.fat (facets declared fat), writes classification.csv.
The result goes to standard output, the elapsed times to standard error."""
import sys, os, time
HERE=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,os.path.join(HERE,'checker'))
from lib import *
import lib, fat as fatmod
from vertices import code_exact
from prover import prove, w2m, m2s
T0=time.time(); fast='--fast' in sys.argv
# ---- preliminary test ----
box=[((-1,0),5),((1,0),5),((0,-1),0),((0,1),3)]
Liu=[[((-1,0),5),((1,0),5),((0,-1),-1),((0,1),2)],box+[((1,2),0)],box+[((1,-1),0)],box+[((-1,-1),0)],box+[((-1,2),0)]]
c4=Cx('C4').code(0)
assert lib.words(Liu,2)==c4 and code_exact(Liu,2)==c4, 'C4 test'
for nm in ('C6','C10','C15'):
    assert prove([w2m(w) for w in Cx(nm).code(0)]) is not None, 'test '+nm
assert prove([w2m(w) for w in c4]) is None
print("preliminary test: Liu's realization of C4 recovered by both computations; minimal codes C6, C10, C15 excluded by the prover")
tot=dict(codes=0,cibles=0,conv=0,non=0,ouv=0,real=0,gras=0,cruz=0,cruz_conv=0); dims={}
rows=[]; ok=True
for nm in [n for n in F if n!='C4']:
    cx=Cx(nm); fn=os.path.join(HERE,'realizations',nm+'.txt'); ff=os.path.join(HERE,'realizations',nm+'.fat')
    L=[l for l in open(fn) if l.strip()] if os.path.exists(fn) else []; FL=[l for l in open(ff) if l.strip()] if os.path.exists(ff) else []
    assert len(L)==len(FL),nm
    direct=set(); ngras=0
    for l,fl in zip(L,FL):
        s,d,V=parse(l); want=cx.code(s); t=fl.split(); assert int(t[0])==s
        if d<=2: assert lib.words(V,d)==want,(nm,s,'words')
        if d>=2: assert code_exact(V,d)==want,(nm,s,'code_exact')
        fat=[]
        for a in t[1:]:
            a=fs(a); assert d==2 and a in cx.fac
            x=fatmod.fat_witness(V,a); assert x is not None and fatmod.is_witness(V,a,x),(nm,s,a)
            fat.append(a)
        ngras+=len(fat); dims[d]=dims.get(d,0)+1
        direct|=fatmod.fat_closure(cx,s,fat) if fat else {s}
    K=cx.cloture(direct); N=1<<cx.n
    bad={}
    for s in range(N):
        if fast and s in K: continue
        r=prove([w2m(w) for w in cx.code(s)])
        if r: bad[s]=r
    conflit=[s for s in bad if s in K]
    if conflit: ok=False; print('CONFLICT',nm,conflit[:5])
    tg=cx.targets(); a=sum(1 for s in tg if s in K); b=sum(1 for s in tg if s in bad); o=len(tg)-a-b
    cz=[s for s in range(N) if cx.cruz(s)]; czk=sum(1 for s in cz if s in K)
    if any(s in bad for s in cz): ok=False; print('CONFLICT with Cruz et al.',nm)
    print(f"{nm}: facets {' '.join(st(f) for f in cx.fac)}; codes {N}; targets {len(tg)}: closed convex {a}, not {b}, undecided {o}; realizations {len(L)} (fat facets {ngras}); codes of Cruz et al. recovered as convex {czk}/{len(cz)}",flush=True)
    print(f"{nm}: {round(time.time()-T0)} s",file=sys.stderr,flush=True)
    tot['codes']+=N; tot['cibles']+=len(tg); tot['conv']+=a; tot['non']+=b; tot['ouv']+=o; tot['real']+=len(L); tot['gras']+=ngras; tot['cruz']+=len(cz); tot['cruz_conv']+=czk
    for s in range(N):
        stt='closed convex' if s in K else ('not closed convex (P=%s M=%s)'%(m2s(bad[s][0]),m2s(bad[s][1])) if s in bad else 'undecided')
        rows.append(f"{nm},{s},{cx.name_S(s)},{'target' if not cx.cruz(s) else 'Cruz et al.'},{stt}\n")
open(os.path.join(HERE,'classification.csv'),'w').writelines(['complex,mask,optional_words,family,status\n']+rows)
print(f"TOTAL: {tot['codes']} codes on 21 complexes; {tot['cibles']} targets: {tot['conv']} closed convex, {tot['non']} not, {tot['ouv']} undecided")
print(f"realizations checked: {tot['real']} (by dimension {dict(sorted(dims.items()))}), fat facets checked: {tot['gras']}")
print(f"codes containing every intersection of facets: {tot['cruz_conv']} recovered as closed convex out of {tot['cruz']}")
print('consistency (no code both realized and excluded):','yes' if ok else 'NO', '(full check)' if not fast else '(fast mode: prover not run on realized codes)')
sys.exit(0 if ok and tot['ouv']==0 else 1)
