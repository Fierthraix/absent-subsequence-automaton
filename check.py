"""Independent combinatorial tests of the inverse solver. Run with assertions."""
from collections import Counter, defaultdict
from itertools import combinations, product
from solve import decide_with_fallback, decision, digits, step, accepts, graph, witness, cardinality, frequencies


def by_deletion(w, k):
    return {tuple(w[i] for i in ix) for ix in combinations(range(len(w)), k)}


def direct(w, s, k):
    j = 0
    while len(by_deletion(w, j+1)) == s**(j+1):
        j += 1
    return j, s**k - len(by_deletion(w, k))


def fixed_tests(s, stop, k):
    rows = defaultdict(Counter)
    nwords = 0
    checks = 0
    for length in range(stop+1):
        for w in product(range(s), repeat=length):
            j, d = direct(w, s, k)
            if j < k:
                rows[j, d][length] += 1
            nwords += 1
            for i in range(k):
                for m in {d, max(0, d-1), d+1}:
                    state = digits(s, k-i, m)
                    for x in reversed(w):
                        state = step(state, x, m)
                    assert state[0] == j
                    assert accepts(state, i, m) == (j == i and d == m)
                    checks += 1
    profiles = 0
    for i in range(k):
        for d in range(s**k + 1):
            edges, final, parent = graph(s, i, k, d, 60000)
            if s <= 2:
                assert decision(s, i, k, d) == bool(final)
            actual = list(frequencies(edges, final, stop))
            assert actual == [rows[i, d][length] for length in range(stop+1)]
            sample = witness(final, parent)
            if sample is not None:
                assert direct(sample, s, k) == (i, d)
            profiles += 1
    print(f's={s}, k={k}, lengths 0..{stop}: {nwords} sources, {checks} recognition tests, '
          f'{profiles} complete frequency vectors')
    return nwords, checks, profiles


def tail_tests(s, i, k):
    finite = {}
    infinite = []
    impossible = []
    for d in range(s**k + 1):
        edges, final, _ = graph(s, i, k, d, 60000)
        size = cardinality(edges, final)
        budget = k*s*(d+1)
        # Empty languages require no dynamic programming beyond the graph search.
        if not final:
            assert size == 0
            impossible.append(d)
            continue
        values = list(frequencies(edges, final, budget+3))
        assert all((v > 0) == (values[budget+1] > 0) for v in values[budget+1:])
        assert (values[budget+1] > 0) == (size == 'infinite')
        if size == 'infinite':
            infinite.append(d)
        else:
            assert size == sum(values)
            finite[d] = size
    print(f's={s}, i={i}, k={k}: impossible={impossible}, finite={finite}, infinite={infinite}')
    return finite, infinite, impossible


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with Python assertions enabled')
    tests = [fixed_tests(*t) for t in [(1, 8, 5), (2, 8, 4), (3, 6, 3), (4, 4, 2)]]
    print('Total sources, recognition tests, vectors:', tuple(map(sum, zip(*tests))))
    tail_tests(1, 2, 5)
    tail_tests(2, 2, 4)
    tail_tests(2, 1, 4)
    f, inf, imp = tail_tests(3, 1, 3)
    assert f == {22: 18, 24: 18, 26: 6} and 25 in imp and 23 in inf
    assert decision(2, 10**60, 10**60+1, 6)
    assert not decision(2, 10**60, 10**60+2, 6)
    assert decision(10**60, 10**60, 10**60+1, 42)
    assert not decision(2, 1, 10**60, 42)
    print('Boolean powering checked against 78 graph tests and four large inputs.')
    fallback = 0
    for i in [0, 1]:
        for d in range(17):
            answer, method = decide_with_fallback(4, i, 2, d)
            fallback += (method == 'indexed fallback')
            assert answer == bool(graph(4, i, 2, d)[1])
    print('Four-letter decision calls: 34, completed via indexed fallback:', fallback)
    print('All checks passed.')
