# Closed convexity of neural codes on five neurons

Which neural codes on five neurons are closed convex? This repository settles the question for the 5,544 codes without local obstructions on the 21 simplicial complexes of S. A. Goldrup and K. Phillipson, *Classification of open and closed convex codes on five neurons* (arXiv:1909.09004v1, Table 1), other than Δ(C4). The complex Δ(C4) is treated in [closed-convex-codes-delta-c4](https://github.com/whiteshade15/closed-convex-codes-delta-c4).

**Author:** Cyrus White (whiteshade15). **Read first:** [NOTE.md](NOTE.md).

> **AI disclosure.** The proofs, search programs, verifier and Lean code were produced by an AI assistant (Claude, by Anthropic) at the author's request, and re-checked by separate instances of the same assistant acting as reviewers. No human has checked the proofs or refereed this work.

## Result

A code without local obstructions on one of these 21 complexes is closed convex, except in three cases:

| complex | facets | not closed convex if and only if | number |
|---|---|---|---|
| Δ(C6) | 123, 125, 145, 234 | the words 1 and 2 are both missing | 256 |
| Δ(C10) | 134, 135, 234, 245, 12 | the words 3 and 4 are both missing | 64 |
| Δ(C15) | 123, 125, 145, 234, 345 | two words k and k+1 (modulo 5) are both missing | 672 |

So 4,552 codes are closed convex and 992 are not. Of the 5,544 codes, 1,652 were already covered by Theorem 1.2 of Cruz, Giusti, Itskov and Kronholm (arXiv:1609.03502v3); the other 3,892 (2,900 closed convex, 992 not) are the subject of the note. That the minimal codes C6, C10 and C15 are not closed convex is due to Goldrup and Phillipson; by our count, Theorem 5.1 of Chan, Johnston, Lent, Ruys de Perez and Shiu (arXiv:2011.04565v4) already covers 81 of the 992 codes.

Consequence: on these 21 complexes, adding a non-maximal face to a closed convex code keeps it closed convex. Open Problem 6.2 of W. Liu (arXiv:2612.03391v1) therefore has no example with five neurons. It remains open for six neurons or more.

## What is checked by what

The 992 exclusions have a short written proof (Lemma 3 of the note), which is also a Lean theorem, and a second proof by an automated prover in Python. The 2,900 closed convex codes rest on 372 explicit realizations by integer polyhedra, checked exactly by two different Python programs, and on three operations proved in the note and applied by `verif.py`. The classification as a whole is therefore not a Lean theorem. Sections 5 and 6 of the note give the details and the weakest points.

## Reproduce

Python 3 only, no package needed, no randomness. Run from the root of the repository, in this order:

```
python3 verif.py                     > out.txt       && diff out.txt       expected_output.txt
python3 checker/check_table.py       > out_table.txt && diff out_table.txt checker/expected_output_table.txt
python3 independent/indep.py         > out_indep.txt && diff out_indep.txt independent/expected_output_indep.txt
python3 independent/complexes5.py    > out_cx.txt    && diff out_cx.txt    independent/expected_output_complexes5.txt
python3 independent/count_chan.py    > out_chan.txt  && diff out_chan.txt  independent/expected_output_chan.txt
```

The first command takes 12 to 16 minutes on one core and rewrites `classification.csv` with identical content; each of the others takes less than a minute. Elapsed times go to standard error. `python3 verif.py --fast` (about 6 minutes) skips the consistency check of the prover on the realized codes, and its last line differs.

Lean 4.33.1 with Mathlib v4.33.1:

```
cd lean
lake exe cache get
lake build
```

The build prints the axioms used by each theorem: only `propext`, `Classical.choice` and `Quot.sound`. The expected output is in `lean/expected_build.txt` (build times vary).

## Files

- `NOTE.md`: statement, proofs, verification, weakest points, references.
- `PROOF.md`: what `verif.py` computes and why it is correct, including the rules of the prover.
- `classification.csv`: the status of each of the 5,544 codes.
- `realizations/`: for each complex, `<C>.txt` (one realization per line: mask of the optional words, dimension, then for each neuron the number of half-spaces a·x ≤ b and their integer coefficients) and `<C>.fat` (one line per realization, in the same order: the mask, then the facets whose atom is declared fat).
- `checker/`: modules used by `verif.py`, and a comparison of the table with Theorem 1.
- `independent/`: second check of the realizations, enumeration of the complexes, count for one earlier criterion.
- `lean/`: Lean project. `Core.lean` is Lemma 3, `Main.lean` the exclusions for C6, C10 and C15, `Ajout.lean` Proposition 4 in a weaker form (see Section 5 of the note), `Control.lean` non-vacuity checks.
- `search/gsearch.cpp`: the heuristic search (simulated annealing) that found most realizations. It proves nothing and is not needed for the check.

The comments in the Lean files, in `search/` and in the body of `independent/indep.py` are in French.

## Licence and attribution

Apache License 2.0, see [LICENSE](LICENSE) and [NOTICE](NOTICE). No third-party code is included.

Corrections and pointers to earlier work are welcome: please open an issue.
