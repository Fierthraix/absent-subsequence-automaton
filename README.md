# Which counts of absent subsequences are possible?

[Illustrated paper](Window.pdf) · [Proof in Markdown](Proof.md) · [Lean source](Window.lean) · [Build and axioms](Lean-check.txt) · [Solver](solve.py)

Consider an alphabet with three letters. Suppose a string contains all three but misses at least one ordered pair as a subsequence. How many of the 27 possible triples can it miss?

| Missing triples | Number of qualifying strings across all lengths |
|---|---|
| 23 | Infinitely many |
| 24 | 18 |
| 25 | None |
| 26 | 6 |

Section 6 proves these examples directly. The general results cover every finite nonempty alphabet and every query length above the universality index.

## The inverse problem

[Adamson et al., p. 29](https://arxiv.org/pdf/2407.18599v2#page=29) ask for the attainable counts of absent subsequences, the structure and number of corresponding source words, and algorithms. We give an algorithmic characterization, including the following results.

- **Decision.** For alphabet size $s$, exact universality index $i$, test length $k>i$ and deficit $d$, a right-to-left automaton recognizes exactly the qualifying words. It has at most $(i+2)(d+2)^{s(k-i+1)}$ states.
- **Length.** Put $B=ks(d+1)$. Every attainable count has a witness of length at most $B$. Above $B$ either every length works or none does. The number of sources at length $B+1$ decides whether the total is finite.
- **Counting.** A recurrence counts all distinct source words of any prescribed length. If the unrestricted total is finite it is the sum through $B$.
- **Parameter dependence.** An alternative test separates the index from the table. The written complexity analysis gives fixed-parameter tractability for existence in $d$ alone, using Boolean powering. No general polynomial-time claim for binary-encoded inputs.

The source paper normally assumes at least two letters with all letters present. For $i\ge1$ every letter is necessarily present. We also treat unary alphabets and index zero, allowing letters of the given alphabet to be absent in the latter case.

## Try the solver

With Python 3.10 or later, run

```sh
python3 -B solve.py 3 1 3 24 --through 8
python3 -B solve.py 3 1 3 25 --decide
python3 -B solve.py 2 1000000000000 1000000000001 6 --decide
```

The arguments are $s,i,k,d$. Letters are numbered from zero. The default mode searches for a shortest source and reports counts by length and the unrestricted cardinality. The decision mode uses the smaller of 4,096 tables and `--max-states` as its first limit. For a small enough index it can fall back to the explicit graph. This happened on 24 of 34 four-letter decision tests. The graph limit defaults to 100,000 states. A capacity error leaves the question undecided. Large alphabets, gaps or counts can be expensive even below the state cap.

## Formal coverage

All names below are in `Window`. Lean uses $g=k-i-1$, so the first missing length corresponds to $g=0$. Words are lists over any type with decidable equality and a complete duplicate-free alphabet enumeration. The specification counts distinct missing outputs using `List.Sublist`.

| Declarations | Verified scope |
|---|---|
| `correct`, `guard_example` | Recognition and a counterexample to discarding the extra column |
| `capacity_eq`, `contained`, `faithful` | An injective state encoding with the given bound |
| `count_eq`, `mem_solutions`, `solutions_distinct` | Counting by prescribed length |
| `inverse`, `small`, `stable_tail` | Existence, the witness bound and length stabilization |
| `finite_total`, `infinite_total` | Total count when finite and a witness outside every finite list otherwise |
| `relative`, `parameter_reduction` | The relation independent of the index and the large-alphabet reduction |

The Lean recurrences specify the calculation. Tabulation, matrix powering, graph traversal, the solver, example tables and running-time estimates are separate. The general decision theorem has no state cap. The finite tests include 18,066 membership checks and 196 frequency vectors against literal deletion. The written proof discusses prior work on subsequence equivalence and counting.

## Reproduction

Stock Lean **4.24.0**, commit `797c613eb9b6d4ec95db23e3e00af9ac6657f24b`. Only the implicit Init library is used. No mathlib dependency.

```sh
lean -j1 -M 1500 -o Window.olean Window.lean
python3 -B check.py > recount.txt
diff -u counts.txt recount.txt
shasum -a 256 -c SHA256SUMS
```

The source ends with 110 axiom reports checked for subsets of `propext`, `Classical.choice` and `Quot.sound`. Run `pdflatex -no-shell-escape Window.tex` twice to typeset the paper.

@Fierthraix · [MIT](LICENSE). OpenAI Codex developed the mathematics, Lean formalization, software and exposition. No independent human peer review or verified priority.
