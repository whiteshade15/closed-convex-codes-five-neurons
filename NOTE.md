# Closed convexity of neural codes on five neurons: the 21 complexes of Goldrup and Phillipson other than Δ(C4)

**Cyrus White (whiteshade15)**. Version of 29 December 2026. Licence: Apache License 2.0.

*AI disclosure.* The proofs, search programs, verifier and Lean code were produced by an AI assistant (Claude, by Anthropic) at the author's request, and re-checked by separate instances of the same assistant acting as reviewers. No human has checked the proofs or refereed this note.

## 1. The question

A code C on the neurons 1, …, 5 is *closed convex* if there are closed convex sets V_1, …, V_5 in some R^d such that C is exactly the set of words {i : x ∈ V_i}, x ∈ R^d. We assume ∅ ∈ C. Words are written without separators (123 for {1, 2, 3}), and "k ∈ C" means that the one-neuron word k belongs to C. The *atom* of a word is the set of points having that word; an atom is *fat* if it contains an open ball. For a simplicial complex Δ, the *mandatory* words are the non-empty non-maximal faces whose link is not contractible. A code with complex Δ has no local obstructions if and only if it contains them [CGJ+]; the other non-maximal faces are *optional*.

Goldrup and Phillipson [GP, Table 1] list the 22 simplicial complexes on five vertices, up to relabelling, that carry a code without local obstructions that is not closed under intersections of maximal words. We write C1, …, C22 for their minimal codes. They show that C6, C10 and C15 are open convex but not closed convex [GP, Theorem 4.1; the proof is written for C6 and left to the reader for the other two], and state "through inspection" that their realizations of the other minimal codes can be taken closed. The code C4 is not open convex [LSW] but is closed convex, as shown by Cruz et al. [CGIK, example (3) and Figure 2.2a, up to relabelling] and, with explicit coordinates, by Liu [L]. In their conclusion they ask:

- Is closed convexity monotone, in particular for the closed convex codes of Table 1?
- Which words must be added to C6, C10 or C15 to make each code closed convex?

Gambacini, Jeffs, Macdonald and Shiu [GJMS] showed that closed convexity is not monotone in general (eight neurons), and Liu, in a recent preprint [L], that it already fails on five neurons, on the complex Δ(C4), with a word of size four. Liu asks (Open Problem 6.2) whether it can fail when all words have size at most three. This note classifies the codes on the 21 complexes other than Δ(C4); the complex Δ(C4) is the subject of Open Problem 6.1 of [L] and is treated in a companion repository [W]. In answer to the two questions above: closed convexity is monotone above each of the 18 closed convex minimal codes of Table 1 other than C4 (above C4 it is not, by [L]), and Theorem 1 says exactly which words make C6, C10 and C15 closed convex.

## 2. Result

Each code without local obstructions on Δ(Ci) is Ci ∪ S, where S is a set of optional words. Over the 21 complexes, labelled as in [GP, Table 1] and without identifying codes that differ by an automorphism, there are 5,544 such codes. Of these, 1,652 contain every intersection of facets and are closed convex by [CGIK, Theorem 1.2]. The other 3,892 are the subject of this note.

**Theorem 1** (part 1 and the "if" parts are computer-assisted)**.** Let i ≠ 4 and let C be a code without local obstructions whose simplicial complex is Δ(Ci).

1. If i is not 6, 10 or 15, then C is closed convex.
2. If i = 6 (facets 123, 125, 145, 234), then C is closed convex if and only if 1 ∈ C or 2 ∈ C.
3. If i = 10 (facets 134, 135, 234, 245, 12), then C is closed convex if and only if 3 ∈ C or 4 ∈ C.
4. If i = 15 (facets 123, 125, 145, 234, 345), then C is closed convex if and only if, for every k, with indices read modulo 5, k ∈ C or k+1 ∈ C.

| | codes | closed convex | not closed convex |
|---|---|---|---|
| Δ(C6) | 1,024 | 768 | 256 |
| Δ(C10) | 256 | 192 | 64 |
| Δ(C15) | 1,024 | 352 | 672 |
| the 18 others | 3,240 | 3,240 | 0 |
| total | 5,544 | 4,552 | 992 |

**Corollary 2.** If C is a closed convex code whose complex is one of these 21 complexes and w is a non-maximal face, then C ∪ {w} is closed convex. Consequently, on five neurons closed convexity can fail to be monotone only on complexes isomorphic to Δ(C4), which have a facet of size four: Liu's Open Problem 6.2 has no example with n = 5.

*Proof.* A closed convex code has no local obstructions [CGIK, Proposition 2.6], so Theorem 1 applies to C, and its conditions are preserved when a word is added. For the second statement, let C be a closed convex code on at most five neurons whose complex is isomorphic neither to Δ(C4) nor to one of the 21 complexes. An enumeration of the 208 non-empty simplicial complexes on at most five vertices, up to isomorphism, shows that the 22 complexes of [GP, Table 1] are the only ones whose minimal code misses a non-empty intersection of facets. Hence C contains every intersection of its maximal words, and so does C ∪ {w}, which is closed convex by [CGIK, Theorem 1.2]. ∎

The problem remains open for n ≥ 6.

*Remark.* The 992 codes are open convex, because C6, C10 and C15 are [GP] and open convexity is monotone [CGIK, Theorem 1.3].

## 3. The 992 codes that are not closed convex

One lemma covers the three complexes.

**Lemma 3.** There are no closed subsets U, W, M, N, R of a real normed space, with U, W, M, N convex, such that

- U∩W, R∩U∩M and W∩N∩M are non-empty;
- U∩W∩M, U∩W∩R, U∩N∩M, W∩N∩R and R∩N∩M are empty;
- U ⊆ W∪M∪N∪R and N ⊆ U∪W∪M∪R.

*Proof.* Choose p ∈ U∩W, x ∈ R∩U∩M, x′ ∈ W∩N∩M, and let K be the convex hull of p, x, x′. The set S = U∩W∩K is compact, convex, non-empty and disjoint from the closed convex set M. By Hahn–Banach there are a continuous linear form f and a constant c with f < c on S and f > c on M. Let a ∈ S maximize f on S. Then f(x) > f(a) and f(x′) > f(a), and

(∗) a point z ∈ K with f(z) > f(a) is not in U∩W.

*First segment.* The segment [a, x] lies in U∩K and f > f(a) on it except at a, so by (∗) it meets W only at a. Since a ∈ U∩W, a is not in R∪M. As R∪M is closed, the points of ]a, x] close to a are not in R∪M, hence they are in N. Let y be the last point of [a, x] in N. Then y ≠ a, and y ≠ x because x ∈ U∩M and U∩N∩M is empty. For the same reason y ∉ M. If y were not in R, the points just after y would avoid R∪M and W, so they would be in N, contradicting the choice of y. So y ∈ R∩N.

*Second segment.* The segment [y, x′] lies in N∩K, and f > f(a) on it. It is covered by the closed sets R∪U, which contains y, and W∪M, which contains x′. By connectedness some point z lies in both, so z is in N and in one of R∩W, R∩M, U∩W, U∩M. The first, second and fourth cases are excluded by hypothesis and the third by (∗). ∎

*Application.* Take for (U, W, M, N, R) the sets V_i with the following indices.

| complex | missing singletons | U | W | M | N | R |
|---|---|---|---|---|---|---|
| Δ(C6) | 1, 2 | 1 | 3 | 4 | 2 | 5 |
| Δ(C10) | 3, 4 | 3 | 2 | 5 | 4 | 1 |
| Δ(C15) | k, k+1 (mod 5) | k | k+2 | k+3 | k+1 | k+4 |

The first two groups of hypotheses are read off the facets. The third says that the one-neuron words of U and N are not in C, since the five roles exhaust the five neurons. This proves the "only if" parts of Theorem 1.

Lemma 3 is an extremal argument in the spirit of the minimum-distance arguments of [CGIK, Lemma 2.9], [GP, Theorem 4.1] and [CJLRS, Theorem 5.1]; the nearest point is replaced by the maximum of a separating linear form. By our count (`independent/count_chan.py`), [CJLRS, Theorem 5.1] applies to 81 of the 992 codes (16 on Δ(C6), 4 on Δ(C10), 61 on Δ(C15)); for C6 these are the 16 codes obtained by adding any of the words 3, 5, 34, 45, listed in [CJLRS, Remark 5.4].

## 4. The 2,900 closed convex codes

Each of them is obtained from one of 372 explicit realizations by polyhedra with integer coefficients (2 in dimension 1, 353 in dimension 2, 17 in dimension 3) by three operations: relabelling by an automorphism of the complex, and the next two. Proposition 4 is applied only to maximal words α, in the realizations of dimension 2.

**Restriction.** If (V_i) realizes C and ω is a set of neurons, then C ∪ {c∩ω : c ∈ C} is closed convex: replace V_i by V_i × [0,1] for i ∈ ω and by V_i × {0} otherwise.

**Proposition 4.** Let (V_i) be a closed convex realization of C in R^d, let α ∈ C be a word whose atom is fat, and let σ ⊆ α. Then C ∪ {σ} has a closed convex realization in R^{d+1}, in which every atom that was fat still is.

*Proof.* Let the atom of α contain the open ball of centre p and radius ε. For i ∉ α∖σ let V′_i = {(x,t) : x ∈ V_i, ‖x−p‖ ≤ t}; for i ∈ α∖σ add the condition t ≥ ε. These sets are closed and convex. A point (x,t) with t < ‖x−p‖ has word ∅. If t ≥ ‖x−p‖ and t ≥ ε it has the word of x. If ‖x−p‖ ≤ t < ε then x is in the ball, so its word is α∖(α∖σ) = σ. Every word of C occurs, taking t large, and σ occurs at (p, 0). If the word of x is constant near x₀, the word of (x,t) is constant near (x₀, t₀) for t₀ large. ∎

This is a local form of a statement made in [GJMS, Section 3.1], as a consequence of [CGIK], for realizations in which every atom is top-dimensional. A single realization with fat maximal atoms thus gives many codes at once.

## 5. Verification

- *Realizations.* `verif.py` (Python standard library, exact rational arithmetic, no random seed, 12 to 16 minutes on one core) recomputes the code of each of the 372 realizations, checks a rational interior witness for each of the 995 atoms used in Proposition 4, and applies the three operations. It also recovers, from the same realizations and operations, the 1,652 codes covered by [CGIK]. `independent/indep.py`, written by a reviewing AI agent, recomputes the 372 codes by a different method (Fourier–Motzkin elimination in dimensions 1 and 2, a rational simplex in dimension 3) and finds its own witnesses for the 995 atoms (Fourier–Motzkin).
- *Exclusions.* `verif.py` also excludes the 992 codes with an automated minimum-distance prover, independent of Lemma 3; its rules are proved in `PROOF.md`. No code is both realized and excluded.
- *Lean* (folder `lean/`). Lemma 3 and the "only if" parts of Theorem 1 are formalized in Lean 4.33.1 with Mathlib v4.33.1, in an arbitrary real normed space. Proposition 4 is formalized in a weaker form: the new realization lives in an unspecified finite-dimensional real normed space rather than in R^{d+1}, and codes are compared on their non-empty words only. There is no `sorry`, and `#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound`. Not formalized: the realizations, hence part 1 and the "if" parts of Theorem 1; the restriction operation; the symmetries; the list of complexes; the counts 64, 256 and 672, which come from scripts (`Control.lean` only checks the arithmetic of 672). The precompiled Mathlib cache was not re-checked.

## 6. Weakest points

1. Part 1 and the "if" parts of Theorem 1 rest on a computation, not on a proof readable by hand: 372 realizations, checked by two programs, and their closure under the three operations of Section 4, which in this repository is computed by `verif.py` only.
2. The list of 22 complexes comes from [GP], who take it from [LSW]; `independent/complexes5.py` recovers it by enumerating the non-empty simplicial complexes on at most five vertices (208 up to isomorphism, 180 of them on exactly five; the number 157 quoted in [GP] is that of the connected ones). In the entry C21 of Table 1 the mandatory word 34 seems to be misprinted as a second 45.
3. No claim is made about embedding dimensions.
4. Prior work: on 29 December 2026 we searched arXiv, Zenodo and OpenAlex and found no classification of these codes. That does not prove that none exists. A manuscript of E. Magaña and K. Phillipson, *Classifying neural codes as closed or open convex*, is cited as in preparation (2021) in [RMS]; we could not find it and do not know what it contains. We did not determine how many of the 992 codes follow from the rigid-structure criterion of [CJLRS, Theorem 4.12] or from the order-forcing method of [JLY].
5. [L] is an unrefereed preprint. It is used here only for statements about Δ(C4), not in any proof.

## References

- [CGIK] J. Cruz, C. Giusti, V. Itskov, B. Kronholm, *On open and closed convex codes*, arXiv:1609.03502v3.
- [CGJ+] C. Curto, E. Gross, J. Jeffries, K. Morrison, M. Omar, Z. Rosen, A. Shiu, N. Youngs, *What makes a neural code convex?*, arXiv:1508.00150v4.
- [CJLRS] P. Chan, K. Johnston, J. Lent, A. Ruys de Perez, A. Shiu, *Nondegenerate neural codes and obstructions to closed-convexity*, arXiv:2011.04565v4.
- [GJMS] B. Gambacini, R. A. Jeffs, S. Macdonald, A. Shiu, *Non-monotonicity of closed convexity in neural codes*, arXiv:1912.00963v3.
- [GP] S. A. Goldrup, K. Phillipson, *Classification of open and closed convex codes on five neurons*, arXiv:1909.09004v1.
- [JLY] R. A. Jeffs, C. Lienkaemper, N. Youngs, *Order-forcing in neural codes*, arXiv:2011.03572.
- [L] W. Liu, *Sharp threshold for non-monotonicity of closed convexity and locally good non-convex neural codes*, arXiv:2612.03391v1.
- [LSW] C. Lienkaemper, A. Shiu, Z. Woodstock, *Obstructions to convexity in neural codes*, arXiv:1509.03328v2.
- [RMS] A. Ruys de Perez, L. F. Matusevich, A. Shiu, *Wheels: a new criterion for non-convexity of neural codes*, arXiv:2108.04995v2.
- [W] C. White, *Closed convexity of the 4,096 neural codes with simplicial complex Δ(C4)*, https://github.com/whiteshade15/closed-convex-codes-delta-c4, 2026. AI-assisted, not refereed.

[CGIK], [CJLRS], [GJMS], [GP] and [L] were read in their arXiv versions, not in their journal versions. [JLY] was only skimmed. [CGJ+] and [LSW] are cited through [GP] and [CGIK] and were not read.
