#!/usr/bin/env python3
"""indep.py: second, independent check of realizations/<C>.txt and of the fat facets of realizations/<C>.fat.

Imports nothing from checker/. Method (exact, rationals): for EACH of the 32 words sigma of {1..5}, DECIDE whether the atom
    A(sigma) = {x : x in V_i for i in sigma, x outside V_j for j not in sigma}
is empty. A point is outside V_j = {a.x <= b} iff it violates some constraint: a.x > b. So A(sigma) is the union, over the
choices of one violated constraint for each j not in sigma, of mixed linear systems (weak and strict inequalities).
Each system is decided exactly: Fourier-Motzkin elimination (d <= 2) or an exact linear program "max t" solved by a
rational simplex (d = 3). Depth-first search over j; a node is pruned only if its partial system is already infeasible.
Every answer "non-empty" is certified by a rational point whose word is recomputed directly.

The expected code is rebuilt from Table 1 of Goldrup and Phillipson (arXiv:1909.09004v1): facets + mandatory words
(recomputed by F2-homology of the links) + optional words sorted by (size, spelling); bit k of the mask S adds the k-th one.
Written by a reviewing AI agent; the comments in the body are in French.

Usage: python3 indep.py            (all 372 realizations, about 15 s; the time goes to standard error)
"""
import sys, os, random, time
from fractions import Fraction as Fr
from math import gcd
from itertools import combinations, permutations

HERE = os.path.dirname(os.path.abspath(__file__))
REAL = os.path.join(HERE, '..', 'realizations')

# ---------------------------------------------------------------- tableau 1 de Goldrup-Phillipson (recopié de main.tex)
GP = {
 'C1': ('123 124 145', '12 14', '1'),
 'C2': ('134 135 234 12', '13 34 1 2', '3'),
 'C3': ('134 235 345 12', '34 35 1 2', '3'),
 'C4': ('2345 123 124 145', '12 14 23 24 45 2 4', '1'),
 'C5': ('123 124 145 234', '12 14 23 24 2', '1 4'),
 'C6': ('123 125 145 234', '12 15 23 4', '1 2'),
 'C7': ('145 234 245 12 13', '24 45 1 2 3', '4'),
 'C8': ('135 145 235 12 34', '15 35 1 2 3 4', '5'),
 'C9': ('134 135 145 234 12', '13 14 15 34 1 2', '3 4'),
 'C10': ('134 135 234 245 12', '13 24 34 1 2 5', '3 4'),
 'C11': ('134 135 245 345 12', '13 34 35 45 1 2 3', '4 5'),
 'C12': ('123 124 125 134 345', '12 13 14 34 1 5', '3 4'),
 'C13': ('123 124 135 145 234', '12 13 14 15 23 24 1 2', '3 4'),
 'C14': ('123 124 125 145 234', '12 14 15 23 24 1 2', '4'),
 'C15': ('123 125 145 234 345', '12 15 23 34 45', '1 2 3 4 5'),
 'C16': ('145 235 345 12 13 24', '35 45 1 2 3 4', '5'),
 'C17': ('145 234 235 245 12 13', '23 24 25 45 1 2 3', '4 5'),
 'C18': ('134 135 145 234 235 12', '13 14 15 23 34 35 1 2 3', '4 5'),
 'C19': ('134 135 234 245 345 12', '13 24 34 35 45 1 2 3 4', '5'),
 'C20': ('123 124 125 135 145 234', '12 13 14 15 23 24 1 2', '3 4'),
 'C21': ('123 124 125 145 234 345', '12 14 15 23 24 45 45 1 2 4', '3 5'),
 'C22': ('123 124 125 135 145 234 235', '12 13 14 15 23 24 25 35 1 2 3 5', '4'),
}
W = lambda s: frozenset(int(c) for c in s)
S_ = lambda w: ''.join(str(i) for i in sorted(w)) or '0'

def _rang_F2(lignes):
    """rang sur F2 d'une matrice donnée par ses lignes (entiers = masques de colonnes)"""
    piv = {}; r = 0
    for v in lignes:
        while v:
            h = v.bit_length() - 1
            if h in piv:
                v ^= piv[h]
            else:
                piv[h] = v; r += 1; break
    return r

def acyclique(K):
    """K : ensemble des faces non vides d'un complexe simplicial. Vrai ssi toute l'homologie réduite sur F2 est nulle."""
    if not K:
        return False
    par_dim = {}
    for f in K:
        par_dim.setdefault(len(f) - 1, []).append(f)
    dmax = max(par_dim)
    rang = {}
    for k in range(0, dmax + 1):            # bord d_k : C_k -> C_{k-1} (C_{-1} = F2 : augmentation)
        if k == 0:
            rang[0] = 1
            continue
        col = {f: i for i, f in enumerate(par_dim.get(k - 1, []))}
        rang[k] = _rang_F2([sum(1 << col[f - {v}] for v in f) for f in par_dim.get(k, [])])
    rang[dmax + 1] = 0
    return all(len(par_dim.get(k, [])) - rang[k] - rang[k + 1] == 0 for k in range(0, dmax + 1))

class Complexe:
    def __init__(self, nom):
        fac, mand, nonmand = GP[nom]
        self.nom = nom
        self.fac = [W(x) for x in fac.split()]
        self.mand_GP = {W(x) for x in mand.split()}          # colonne 3 du tableau (C21 : « 45 » y figure deux fois)
        self.nonmand_GP = {W(x) for x in nonmand.split()}    # colonne 4 du tableau
        self.faces = set()
        for f in self.fac:
            for k in range(1, len(f) + 1):
                for c in combinations(sorted(f), k):
                    self.faces.add(frozenset(c))
        # mots obligatoires RECALCULÉS : faces non maximales dont le lien n'est pas F2-acyclique (homologie réduite).
        # Sur au plus 4 sommets, F2-acyclique <=> contractile : un tel complexe est le 3-simplexe plein, ou le bord du
        # tétraèdre (une 2-sphère, non acyclique), ou un sous-complexe propre de cette sphère, donc plongé dans le plan,
        # où chaque composante a le type d'homotopie d'un bouquet de cercles.
        self.mand = {s for s in self.faces if s not in self.fac
                     and not acyclique({t - s for t in self.faces if s < t})}
        self.base = set(self.fac) | self.mand | {frozenset()}
        self.opt = sorted(self.faces - self.base, key=lambda w: (len(w), S_(w)))
        self.n = len(self.opt)
        self.idx = {w: k for k, w in enumerate(self.opt)}
    def code(self, S):
        return self.base | {self.opt[k] for k in range(self.n) if S >> k & 1}
    def masque(self, mots):
        return sum(1 << self.idx[w] for w in mots if w in self.idx)
    def nomS(self, S):
        return ' '.join(S_(self.opt[k]) for k in range(self.n) if S >> k & 1) or '-'

# ---------------------------------------------------------------- lecture d'une ligne
def lire(ligne):
    t = [int(x) for x in ligne.split()]
    S, d = t[0], t[1]
    p = 2
    V = []
    for _ in range(5):
        k = t[p]; p += 1
        H = []
        for _ in range(k):
            H.append((tuple(t[p:p + d]), t[p + d])); p += d + 1
        V.append(H)
    if p != len(t):
        raise ValueError('malformed line')
    return S, d, V

def dot(a, x):
    return sum(u * v for u, v in zip(a, x))

def mot_de(V, x):
    return frozenset(i + 1 for i in range(5) if all(dot(a, x) <= b for a, b in V[i]))

# ---------------------------------------------------------------- Fourier-Motzkin avec inégalités strictes et témoin
def _nettoie(rows):
    """rows : (a, b, strict) pour a.x <= b (ou <). Renvoie None si une ligne nulle est fausse ; sinon lignes dédoublonnées
    (pour une même direction primitive on garde la plus contraignante)."""
    best = {}
    for a, b, s in rows:
        g = 0
        for x in a:
            g = gcd(g, abs(x))
        if g == 0:
            if b < 0 or (b == 0 and s):
                return None
            continue
        key = tuple(x // g for x in a)
        val = Fr(b, g)
        cur = best.get(key)
        if cur is None or val < cur[0] or (val == cur[0] and s and not cur[1]):
            best[key] = (val, s)
    out = []
    for key, (val, s) in best.items():
        q = val.denominator
        out.append((tuple(x * q for x in key), val.numerator, s))
    return out

def fm(rows, d):
    """Décide {x dans Q^d : a.x <= b / a.x < b}. Renvoie un témoin (tuple de Fraction) ou None."""
    niveaux = []
    cur = _nettoie(rows)
    if cur is None:
        return None
    for k in range(d):
        niveaux.append(cur)
        pos = [r for r in cur if r[0][k] > 0]
        neg = [r for r in cur if r[0][k] < 0]
        new = [r for r in cur if r[0][k] == 0]
        for a, b, s in pos:
            for c, e, t in neg:
                u, v = -c[k], a[k]          # u > 0, v > 0
                new.append((tuple(u * x + v * y for x, y in zip(a, c)), u * b + v * e, s or t))
        cur = _nettoie(new)
        if cur is None:
            return None
    # remontée
    x = [Fr(0)] * d
    for k in range(d - 1, -1, -1):
        lo = hi = None; los = his = False
        for a, b, s in niveaux[k]:
            if a[k] == 0:
                continue
            rest = Fr(b) - sum(a[j] * x[j] for j in range(k + 1, d))
            v = rest / a[k]
            if a[k] > 0:
                if hi is None or v < hi or (v == hi and s and not his):
                    hi, his = v, s
            else:
                if lo is None or v > lo or (v == lo and s and not los):
                    lo, los = v, s
        if lo is None and hi is None:
            x[k] = Fr(0)
        elif lo is None:
            x[k] = hi - 1
        elif hi is None:
            x[k] = lo + 1
        elif lo < hi:
            x[k] = (lo + hi) / 2
        else:
            assert lo == hi and not los and not his, 'FM : remontée impossible'
            x[k] = lo
    x = tuple(x)
    for a, b, s in rows:
        v = dot(a, x)
        assert v < b or (v == b and not s), 'FM : témoin faux'
    return x

# ---------------------------------------------------------------- simplexe rationnel (forme dictionnaire, règle de Bland)
def _pivot(A, b, c, v, Bv, Nv, r, s):
    piv = A[r][s]
    row = [x / piv for x in A[r]]
    row[s] = 1 / piv
    A[r] = row
    b[r] = b[r] / piv
    br = b[r]
    for i in range(len(A)):
        if i == r:
            continue
        f = A[i][s]
        if f != 0:
            Ai = [x - f * y for x, y in zip(A[i], row)]
            Ai[s] = -f * row[s]
            A[i] = Ai
            b[i] -= f * br
    f = c[s]
    if f != 0:
        v += f * br
        c2 = [x - f * y for x, y in zip(c, row)]
        c2[s] = -f * row[s]
        c = c2
    Bv[r], Nv[s] = Nv[s], Bv[r]
    return c, v

def _optimise(A, b, c, v, Bv, Nv):
    m = len(A)
    while True:
        s = None
        for j in range(len(Nv)):
            if c[j] > 0 and (s is None or Nv[j] < Nv[s]):
                s = j
        if s is None:
            return 'opt', c, v
        r = None; best = None
        for i in range(m):
            if A[i][s] > 0:
                q = b[i] / A[i][s]
                if r is None or q < best or (q == best and Bv[i] < Bv[r]):
                    r, best = i, q
        if r is None:
            return 'unb', c, v
        c, v = _pivot(A, b, c, v, Bv, Nv, r, s)

def simplexe(A0, b0, c0):
    """max c.y sous A y <= b, y >= 0 (rationnels). Renvoie ('inf',None,None), ('unb',None,None) ou ('opt', valeur, y)."""
    m, n = len(A0), len(c0)
    A = [[Fr(x) for x in row] for row in A0]
    b = [Fr(x) for x in b0]
    Nv = list(range(n)); Bv = list(range(n, n + m))
    if m and min(b) < 0:
        x0 = n + m
        for row in A:
            row.append(Fr(-1))
        Nv.append(x0)
        c = [Fr(0)] * n + [Fr(-1)]
        v = Fr(0)
        r = min(range(m), key=lambda i: b[i])
        c, v = _pivot(A, b, c, v, Bv, Nv, r, n)
        st, c, v = _optimise(A, b, c, v, Bv, Nv)
        assert st == 'opt'
        if v < 0:
            return 'inf', None, None
        if x0 in Bv:
            r = Bv.index(x0)
            assert b[r] == 0
            s = next(j for j in range(len(Nv)) if A[r][j] != 0)
            c, v = _pivot(A, b, c, v, Bv, Nv, r, s)
        s = Nv.index(x0)
        for row in A:
            del row[s]
        del Nv[s]
    # objectif d'origine exprimé dans la base courante
    c = [Fr(0)] * len(Nv); v = Fr(0)
    for k in range(n):
        ck = Fr(c0[k])
        if ck == 0:
            continue
        if k in Nv:
            c[Nv.index(k)] += ck
        else:
            i = Bv.index(k)
            v += ck * b[i]
            c = [x - ck * y for x, y in zip(c, A[i])]
    st, c, v = _optimise(A, b, c, v, Bv, Nv)
    if st == 'unb':
        return 'unb', None, None
    y = [Fr(0)] * n
    for i, k in enumerate(Bv):
        if k < n:
            y[k] = b[i]
    return 'opt', v, y

def lp(rows, d):
    """Même contrat que fm : témoin exact ou None. max t sous a.x <= b (larges), a.x + t <= b (strictes), t <= 1."""
    A = []; b = []
    for a, bb, s in rows:
        A.append([x for x in a] + [-x for x in a] + [1 if s else 0, -1 if s else 0]); b.append(bb)
    A.append([0] * (2 * d) + [1, -1]); b.append(1)
    st, val, y = simplexe(A, b, [0] * (2 * d) + [1, -1])
    assert st != 'unb'
    if st == 'inf' or val <= 0:
        return None
    x = tuple(y[i] - y[d + i] for i in range(d))
    for a, bb, s in rows:
        v = dot(a, x)
        assert v < bb or (v == bb and not s), 'LP : témoin faux'
    return x

NAPPELS = [0]
def faisable(rows, d):
    NAPPELS[0] += 1
    return fm(rows, d) if d <= 2 else lp(rows, d)

# ---------------------------------------------------------------- décision de l'atome
def atome(V, sigma, d, strict_dedans=False):
    """Témoin de l'atome de sigma (ensemble d'indices 1..5), ou None s'il est vide.
    strict_dedans=True : on exige a.x < b pour les contraintes des V_i, i dans sigma (témoin « gras »)."""
    base = [(a, b, strict_dedans) for i in sorted(sigma) for a, b in V[i - 1]]
    autres = [j for j in range(1, 6) if j not in sigma]
    def rec(strict, indecis):
        x = faisable(base + strict, d)
        if x is None:
            return None
        dedans = [j for j in indecis if all(dot(a, x) <= b for a, b in V[j - 1])]
        if not dedans:
            return x
        j = dedans[0]
        reste = [k for k in indecis if k != j]
        for a, b in V[j - 1]:
            r = rec(strict + [(tuple(-u for u in a), -b, True)], reste)
            if r is not None:
                return r
        return None
    return rec([], autres)

def code_exact_indep(V, d):
    code = set(); temoins = {}
    for m in range(32):
        sigma = frozenset(i + 1 for i in range(5) if m >> i & 1)
        x = atome(V, sigma, d)
        if x is not None:
            assert mot_de(V, x) == sigma, 'témoin dont le mot recalculé diffère'
            code.add(sigma); temoins[sigma] = x
    return code, temoins

def temoin_gras_indep(V, alpha, d):
    x = atome(V, alpha, d, strict_dedans=True)
    if x is None:
        return None
    assert all(dot(a, x) < b for i in alpha for a, b in V[i - 1])
    assert all(any(dot(a, x) > b for a, b in V[j - 1]) for j in range(1, 6) if j not in alpha)
    return x

# ---------------------------------------------------------------- programme principal
def lignes(nom):
    ft = os.path.join(REAL, nom + '.txt'); ff = os.path.join(REAL, nom + '.fat')
    L = [l for l in open(ft) if l.strip()]
    Fl = [l for l in open(ff) if l.strip()] if os.path.exists(ff) else [None] * len(L)
    assert len(L) == len(Fl), nom
    return list(zip(L, Fl))

def main():
    T0 = time.time(); ok = True; ngras = nl = 0; dims = {}
    for nom in [c for c in GP if c != 'C4']:
        cx = Complexe(nom); n0 = g0 = 0
        for l, fl in lignes(nom):
            S, d, V = lire(l)
            code, _ = code_exact_indep(V, d)
            if code != cx.code(S):
                ok = False; print('   FAILED', nom, S)
            t = fl.split(); assert int(t[0]) == S, '.fat file misaligned'
            for a in t[1:]:
                a = W(a)
                if not (d == 2 and a in cx.fac and temoin_gras_indep(V, a, d) is not None):
                    ok = False; print('   FAT FACET NOT CONFIRMED', nom, S, S_(a))
                g0 += 1
            n0 += 1; dims[d] = dims.get(d, 0) + 1
        nl += n0; ngras += g0
        print(f"{nom}: {n0} realizations, {g0} fat facets", flush=True)
    print(f"TOTAL: {nl} realizations (by dimension {dict(sorted(dims.items()))}), {ngras} fat facets: {'ALL AGREE' if ok else 'DISAGREEMENT'}")
    print(f"{time.time() - T0:.0f} s", file=sys.stderr)
    sys.exit(0 if ok else 1)

if __name__ == '__main__':
    main()
