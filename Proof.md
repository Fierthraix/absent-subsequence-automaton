# Which counts of absent subsequences are possible?

## A finite calculation for all alphabets and lengths

Fix a nonempty finite alphabet of size $s$. A word has **universality index** $i$ if it contains every word of length $i$ as a subsequence, while some word of length $i+1$ is absent. For $k>i$ and $d\ge0$, which source words of index $i$ miss exactly $d$ of the $s^k$ words of length $k$? All parameters are integers. Deletions preserve the order of letters. Multiple embeddings of one output count only once.

[Adamson et al., p. 29](https://arxiv.org/pdf/2407.18599v2#page=29) ask about the attainable counts, the structure and number of corresponding words, and efficient algorithms. We give a decision and counting algorithm. It works at every gap $h=k-i\ge1$. The paper normally uses $s\ge2$ with all letters present. All letters must occur when $i\ge1$. We also admit unary alphabets and index zero.

**Theorem 1.** A deterministic automaton reading right to left recognizes exactly the requested source words. It uses at most
$$
 N=(i+2)(d+2)^{s(h+1)}
$$
states. Reachability tests a proposed $d$ and supplies a witness when one exists. The same transitions give exact counts by source length. Section 4 removes the index from the state for an existence test.

**Theorem 2.** Let $B=ks(d+1)$. Every attainable count has a witness of length at most $B$. Above $B$ the set of feasible lengths is either empty or contains every integer greater than $B$. A single count at $B+1$ distinguishes finitely many solutions from infinitely many.

**Scale.** For fixed alphabet and fixed gap, the algorithm is polynomial in the numerical values of $i$ and $d$. The dependence on $d$ is pseudopolynomial. The exponent depends on $s$ and $h$. Section 4 makes existence fixed-parameter tractable in $d$ alone. We do not obtain polynomial time in the bit lengths of arbitrary inputs.

## 1. The unbounded count table

For a source word $w$ let $M_w(r)$ count its missing length-$r$ words. Let $P_w(x,r)$ count its missing length-$(r+1)$ words beginning with letter $x$. We have
$$
 M_w(0)=0,\qquad M_w(r+1)=\sum_x P_w(x,r),\qquad P_w(x,r)\ge M_w(r).
$$
The last inequality holds because putting $x$ before any absent word gives another absent word. In particular $M_w(r+1)\ge s M_w(r)$. At index $i$ this gives the early rejection test $d\ge s^{h-1}$.

**One-letter update.** Prepending $y$ changes just one row,
$$
 P_{yw}(x,r)=
 \begin{cases}
    M_w(r)& x=y,\\
    P_w(x,r)&x\ne y.
 \end{cases}
$$
Indeed the earliest occurrence of the first letter leaves the longest available suffix. For an initial $y$ we can take the new letter, and for any other initial letter we have to skip it. This is the missing-word version, with direction reversed, of the familiar forward recurrence for present words in [Rahmann, slide 6](https://cpm.cs.helsinki.fi/cpm06/12-rahmann.pdf#page=16).

**Index changes.** Let the current index be $j$. Every length-$j$ word remains present. For every $x$,
$$
 P_{yw}(x,j+1)\ge M_w(j+1)>0.
$$
For $x=y$ this follows by the update. For $x\ne y$ it follows from the previous row bound. Thus the index increases by exactly one if all entries at offset $j$ vanish after the update, and stays unchanged otherwise.

**Clipping.** Put $[z]=\min(z,d+1)$. For nonnegative integers $a,b$ we have $[[a]+[b]]=[a+b]$. Hence all sums can be formed with clipped inputs and their outputs clipped again. This preserves both tests $z=0$ and $z=d$, even for $d=0$.

## 2. A moving table with one extra column

During the computation write $j$ for the exact index of the suffix processed so far. Store $\min(j,i+1)$. Once it exceeds $i$ there is no path to acceptance. In the remaining computation the stored index is exact.

**Invariant.** For each letter $x$, store $h+1$ integers in the range $0,\ldots,d+1$. The first $h$ entries are always correct,
$$
 R(x,r)=[P_w(x,j+r)]\qquad(0\le r<h).
$$
Require this formula also at $r=h$ whenever $R(x,0)=0$. This extra cell is the guard. For the empty source $j=0$ and all entries can be initialized to $[s^r]$.

**Update for a new letter $y$.** From the old table compute the replacement row
$$
 R'(y,0)=0,\qquad R'(y,r+1)=\left[\sum_x R(x,r)\right]\qquad(0\le r<h).
$$
Leave all other rows unchanged. If column zero has any positive entry, keep this table and the current index. Otherwise increase the index, shift every row one column to the left, and fill the last column with zeros.

**Why this is safe.** Before the shift, the changed row is correct through its guard by the one-letter update and $M_w(j)=0$. Each unchanged row still satisfies the invariant. A shift occurs only when all first entries are zero. Thus every guard is correct precisely when it is needed. By Section 1 the newly exposed first entries are all positive, so no guard is required immediately after the shift. This proves the invariant by induction.

**Failure without the guard.** At $h=1$ the sources $a$ and $aa$ have index zero and the same first column $(0,1)$. Prepending $b$ gives two sources of index one. The word $ba$ has three missing pairs while $baa$ has two. The first column alone loses this distinction.

**Acceptance.** Require the stored index to equal $i$ and the clipped sum of column $h-1$ to equal $d$. This column counts words of length $i+h=k$. There are at most $i+2$ index values and $s(h+1)$ cells with $d+2$ choices each, giving Theorem 1.

## 3. Two bounds on witness length

**Finite states.** If a shortest accepted path revisits a state, deleting the intervening letters gives a shorter accepted path. Hence any nonempty language here has a witness of length less than $N$.

**A descending quantity.** A second argument bounds length directly. For the proof alone retain all clipped rows at absolute offsets $0$ to $k-1$. Let their sum be
$$
 H(w)=\sum_{r=0}^{k-1}\sum_x [P_w(x,r)].
$$
This lies between zero and $B=ks(d+1)$. Every entry is nonincreasing as we prepend letters. Moreover two words with the same clipped table through length $k$ still have the same table after any common prefix. This follows by the one-letter update and clipping. Such words agree on the three target tests at lengths $i$, $i+1$ and $k$.

**The decisive step.** In a source longer than $B$ at least one step preserves $H$. Since all entries are nonincreasing, the entire clipped table stays unchanged at that step. Write the source as $uyv$ for a prefix $u$, a letter $y$ and a suffix $v$, with equal tables for $yv$ and $v$. The tables for
$$
 uv,\qquad uyv,\qquad uyyv
$$
are then identical. This deletes or adds exactly one position while preserving the target. Repeated deletion proves the length bound. For $L>B$, feasibility at $L$ implies feasibility at $L+1$ by duplication, and the converse follows by deletion. This proves Theorem 2.

**A structural description.** In the absolute table automaton, every transition other than a self-loop strictly decreases $H$. Any accepting run therefore has at most $B$ changes of state. Between successive changes, one may insert an arbitrary string of letters acting as self-loops at the current state. Reading directions are reversed when translating the path back to the source word.

## 4. Decision with the deficit as sole parameter

**Theorem 3.** Existence is fixed-parameter tractable in $d$ alone, even if the integers $s,i,k$ are given in binary. This statement concerns the yes-or-no question. Writing out a long witness can of course require more time.

**Remove the counter.** The update of a relative table uses the current table and the new letter only. Label it by zero or one according to whether it shifts. Let $R$ be the reflexive transitive closure of the zero edges and $J$ the relation of single one edges. Let $q_0$ be the initial table. The tables achievable at index $i$ are exactly the entries reachable from $q_0$ under
$$
 R(JR)^i.
$$
Indeed every path with exactly $i$ shifts splits into an initial sequence of zero edges, then $i$ single shifts each followed by a sequence of zero edges. Conversely any such product gives a word by choosing one realizing input letter per transition and reading those letters in reverse order. Test the last required column exactly as in Section 2. This uses Boolean matrix multiplication and repeated squaring.

**Large alphabets.** Reject $d=0$. For $s=1$ the answer is yes precisely at $d=1$. Suppose $h=1$ and $1\le d\le s$. Start with a word using exactly $s-d$ letters. It has index zero and $d$ absent single letters. Choose a letter $x$ and let $P$ list all other letters once. Prepend $PPx$. If the previous index was $j$, this gives universality at $j+1$. For a test of length $j+2$ beginning with a letter other than $x$, the first $P$ allows a match leaving an entire $Px$ and the old word. Thus every such test occurs. Tests starting with $x$ have precisely the old $d$ missing tails. Repeat $i$ times.

**Remaining cases.** For $s\ge2$ and $h>1$, reject if $s^{h-1}>d$, using capped powering. All remaining cases satisfy $s\le d$ and $s^{h-1}\le d$. Since $h+1\le3s^{h-2}$ for $h\ge2$, as follows by induction on $h$, there are at most $3d$ cells. This bound also holds for $h=1$ with $s\le d$. Thus there are at most $F=(d+2)^{3d}$ relative tables. Closure and powering use $O(F^3\log(i+2))$ Boolean operations with ordinary matrix multiplication, in addition to graph construction and elementary preprocessing. This gives the claimed parameter dependence. The bound can greatly exceed the reachable graph size.

## 5. Counting and complexity

For state $q$ let $V_L(q)$ count sequences of exactly $L$ additional transitions leading to acceptance. Write $\delta(q,x)$ for the next state under letter $x$. Then
$$
 V_0(q)=\mathbf{1}_{q\text{ accepts}},\qquad
 V_{L+1}(q)=\sum_x V_L(\delta(q,x)).
$$
The first input letter partitions all continuations. Different letters reaching the same state contribute separately. Reversal is a bijection on candidate source words. Consequently $V_L(q_0)$ at the initial state is the desired number of distinct source words of length $L$.

**Unrestricted count.** If $V_{B+1}(q_0)>0$, infinitely many sources work. Otherwise their exact total is $\sum_{L=0}^B V_L(q_0)$. Testing the finitely many candidates $0\le d\le s^k$ determines the set of all possible counts. One may skip $d<s^{h-1}$.

**Implementation.** Explore reachable states from $q_0$ in breadth-first order, retaining one incoming edge for each newly reached state to reconstruct a shortest witness. An equivalent way to count all sources is to discard states with no path to acceptance. A remaining directed cycle gives infinitely many accepting words by repeated traversal. In the absence of such a cycle, sum path counts in topological order and add the counts at all accepting states.

**Resources.** Let $Q\le N$ be the number of reachable states including any overflow state. There are at most $sQ$ labelled edges. Each can be computed with $O(s(h+1))$ elementary integer operations using bounded entries. State lookup can use a trie on the index and entries, or a dictionary. The fixed-length recurrence takes $O(LsQ)$ additions after graph construction, and two layers of $Q$ counts suffice. Each count at length $L$ is at most $s^L$. For $s\ge2$ the early rejection bound gives $h\le1+\log_s d$ on feasible instances. This gives a quasipolynomial dependence on $d$ for fixed $s$ even when the gap varies. The index factor remains explicit. For $s=1$ exactly one word has each index, and $d=1$ for every longer query.

## 6. A three-letter example

Take $s=3$, $i=1$, $k=3$. There are 27 candidate output words. We require the source to contain all three letters and to miss some two-letter word.

**26 omissions.** Each permutation of the alphabet has exactly one length-three outcome. There are six such sources.

**25 omissions.** This would require exactly two outcomes. A source of length four that uses the full alphabet has one repeated letter. Deleting one position produces as many distinct outcomes as there are runs of equal letters. Indeed, deletions at two positions agree exactly when the whole interval between them is constant. There are at least three runs. Any longer source contains such a length-four subsequence. Thus two outcomes are impossible.

**24 omissions.** Exactly three outcomes occur when the duplicate in the length-four source is adjacent. This gives $3\cdot 3!=18$ sources. No longer source can qualify. Take five positions using all three letters. With multiplicities $(3,1,1)$ there are at least four possible letter-count patterns of size three, and with $(2,2,1)$ there are at least five. Each pattern can be selected regardless of order. This argument also excludes longer sources in the first case.

**23 omissions.** Each word $a^tbc$ for $t\ge3$ admits precisely $aaa,aab,aac,abc$. There are infinitely many sources. All the examples here omit at least one double letter of length two, as required.

**Full finite computation for these parameters.** The supplied solver finds no sources at deficits 0 through 6, 25 and 27. It finds 18 sources at each of 22 and 24, and six at 26. Every remaining count occurs for infinitely many sources. The four cases above have direct arguments. The full table is a reproducible computation outside Lean.

## 7. Scope and verification

**Existing results.** Finiteness of the inverse decision problem already follows from classical subsequence equivalence. [Karandikar and Schnoebelen, Lemma 3.6 and Theorem 3.7](https://arxiv.org/pdf/1511.01807) give local equivalence and short representatives. [Rahmann](https://cpm.cs.helsinki.fi/cpm06/12-rahmann.pdf#page=16) presents a forward counting recurrence. [Adamson et al.](https://arxiv.org/pdf/2311.10658#page=16) study counting universal words accepted by automata. [Fleischmann et al.](https://arxiv.org/pdf/2202.07981#page=17) give a recurrence for shortest absent counts of a specified word.

The focus here is an explicit automaton whose number of columns depends on the gap, with exact clipping for a target count and a linear bound for length stabilization. It provides an algorithmic response to [the inverse question](https://arxiv.org/pdf/2407.18599v2#page=29). It does not provide a simple arithmetic formula for every alphabet and length, or prove optimal running time.

**Formal proof.** Lean uses any type with decidable equality and a duplicate-free list of all letters, with one distinguished letter ensuring nonemptiness. It proves recognition, an injective finite encoding with the stated capacity, the counting recurrence at prescribed length, the descent and length theorems, the unrestricted decision test and the finite versus infinite classification. It also proves the relative-table reachability criterion and the construction for large alphabets. It checks that candidate words are enumerated without repetitions.

**Computational checks.** A separate executable uses reachable states and graph algorithms. Tests with alphabets of sizes one through four compare literal deletions, 18,066 recognition cases and 196 frequency vectors. The code also compares graph cycles and finite path counts against the length cutoff in four parameter families. The tests, graph and matrix implementations, and complexity bounds are outside Lean. The relative search uses a 4,096-table limit. A fallback explores the graph with an explicit index when possible. The fallback completed 24 of the 34 four-letter decision tests. If both limits are reached, the program gives no conclusion.

**Provenance.** [Research release](https://github.com/Fierthraix/absent-subsequence-automaton/releases/tag/v1.0.0) by @Fierthraix, MIT. OpenAI Codex developed the mathematics, formalization, software and exposition. Literature searches did not establish priority. No independent human peer review is claimed.
