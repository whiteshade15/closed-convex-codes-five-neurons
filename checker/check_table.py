# check_table.py: reads classification.csv and checks (1) monotonicity, (2) the characterizations of Theorem 1 of NOTE.md.
import csv, os, sys, collections
HERE=os.path.dirname(os.path.abspath(__file__))
R=list(csv.DictReader(open(os.path.join(HERE,'..','classification.csv'))))
st=collections.defaultdict(dict)
for r in R: st[r['complex']][int(r['mask'])]=(r['status'],set(r['optional_words'].split())-{'-'})
print(len(R),'codes;',sum(1 for r in R if r['status']=='closed convex'),'closed convex;',sum(1 for r in R if r['status']!='closed convex'),'others; statuses:',sorted({r['status'] for r in R}))
bad=0
for c,D in st.items():
    for s,(a,_) in D.items():
        if a=='closed convex':
            k=0
            while (1<<k)<=max(D):
                if not s>>k&1 and D[s|1<<k][0]!='closed convex': bad+=1
                k+=1
print('monotonicity violations:',bad)
def rule(c,W):
    if c=='C6': return '1' in W or '2' in W
    if c=='C10': return '3' in W or '4' in W
    if c=='C15': return all(str(k) in W or str(k%5+1) in W for k in range(1,6))
    return True
print('disagreements with Theorem 1:',sum(1 for c,D in st.items() for s,(a,W) in D.items() if (a=='closed convex')!=rule(c,W)))
