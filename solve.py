"""Exact inverse solver for distinct absent subsequences, standard library only.

The graph below is an executable implementation of the recurrence in the note.
The Lean development proves the recurrence and its specification independently.
"""
from collections import Counter, deque
from argparse import ArgumentParser


def digits(s, h, d):
    # A row for each letter, stored by offset. Initialize the guard as well.
    powers = [1]
    for _ in range(h):
        powers.append(min(d+1, s*powers[-1]))
    return (0, (tuple(powers),)*s)


def step(state, letter, d):
    j, table = state
    h = len(table[0])-1
    totals = tuple(min(d+1, sum(row[t] for row in table)) for t in range(h))
    updated = list(table)
    updated[letter] = (0,) + totals
    if all(row[0] == 0 for row in updated):
        return (j+1, tuple(row[1:] + (0,) for row in updated))
    return (j, tuple(updated))


def accepts(state, i, d):
    j, rows = state
    return j == i and sum(row[-2] for row in rows) == d


def too_small(s, h, d):
    if d == 0:
        return True
    if s == 1:
        return False
    v = 1
    for _ in range(h-1):
        v *= s
        if v > d:
            return True
    return False


def times(mask, relation):
    """Boolean row times a Boolean matrix, using integer bit sets."""
    out = 0
    while mask:
        bit = mask & -mask
        out |= relation[bit.bit_length()-1]
        mask -= bit
    return out


def decision(s, i, k, d, limit=4096):
    """Index-independent table graph and exact Boolean powering."""
    if s < 1 or i < 0 or i >= k or d < 0:
        raise ValueError('Require s >= 1, 0 <= i < k, d >= 0')
    if s == 1:
        return d == 1
    if too_small(s, k-i, d):
        return False
    if k == i+1 and d <= s:
        return True
    origin = digits(s, k-i, d)[1]
    tables = [origin]
    ids = {origin: 0}
    idle, shift = [], []
    final = 0
    for q, table in enumerate(tables):
        if sum(r[-2] for r in table) == d:
            final |= 1 << q
        z, a = 1 << q, 0
        for letter in range(s):
            inc, node = step((0, table), letter, d)
            if node not in ids:
                if len(ids) >= limit:
                    raise RuntimeError('Relative table limit reached. No conclusion.')
                ids[node] = len(ids)
                tables.append(node)
            if inc == 0:
                z |= 1 << ids[node]
            else:
                a |= 1 << ids[node]
        idle.append(z)
        shift.append(a)
    if not final:
        return False
    # Warshall transitive closure of zero-shift edges.
    for q in range(len(tables)):
        bit = 1 << q
        for p in range(len(tables)):
            if idle[p] & bit:
                idle[p] |= idle[q]
    power = [times(row, idle) for row in shift]
    start = idle[0]
    while i:
        if i & 1:
            start = times(start, power)
        i >>= 1
        if i:
            power = [times(row, power) for row in power]
    return bool(start & final)


def graph(s, i, k, d, limit=100000):
    if s < 1 or i < 0 or i >= k or d < 0:
        raise ValueError('Require s >= 1, 0 <= i < k, d >= 0')
    if too_small(s, k-i, d):
        return [[]], set(), [None]
    origin = digits(s, k-i, d)
    ids = {origin: 0}
    states = [origin]
    parent = [None]
    edges = []
    final = set()
    for q, state in enumerate(states):
        if accepts(state, i, d):
            final.add(q)
        out = []
        for letter in range(s):
            t = step(state, letter, d)
            if t[0] > i:  # no route back
                continue
            if t not in ids:
                if len(ids) >= limit:
                    raise RuntimeError('State limit reached. No conclusion.')
                ids[t] = len(ids)
                states.append(t)
                parent.append((q, letter))
            # Parallel edges for different letters count separately.
            out.append(ids[t])
        edges.append(out)
    return edges, final, parent


def witness(final, parent):
    if not final:
        return None
    q = min(final)
    word = []
    while parent[q] is not None:
        q, letter = parent[q]
        word.append(letter)
    return tuple(word)


def frequencies(edges, final, stop):
    weight = Counter({0: 1})
    for n in range(stop+1):
        yield sum(weight[q] for q in final)
        if n == stop:
            return
        nxt = Counter()
        for q, c in weight.items():
            for r in edges[q]:
                nxt[r] += c
        weight = nxt


def cardinality(edges, final):
    # All states are reachable. Keep exactly those with a route to acceptance.
    prev = [[] for _ in edges]
    for q, out in enumerate(edges):
        for r in out:
            prev[r].append(q)
    live = set(final)
    todo = list(final)
    while todo:
        for p in prev[todo.pop()]:
            if p not in live:
                live.add(p)
                todo.append(p)
    if not live:
        return 0
    indegree = {q: len(prev[q]) for q in live}
    queue = deque(q for q in live if not indegree[q])
    seen = 0
    ways = Counter({0: 1})
    while queue:
        p = queue.popleft()
        seen += 1
        for q in edges[p]:
            if q in live:
                ways[q] += ways[p]
                indegree[q] -= 1
                if not indegree[q]:
                    queue.append(q)
    if seen < len(live):
        return 'infinite'
    return sum(ways[q] for q in final)


def decide_with_fallback(s, i, k, d, limit=100000):
    """Fall back to the explicit graph when a small index saves states."""
    try:
        return decision(s, i, k, d, min(4096, limit)), 'relative'
    except RuntimeError:
        if i >= limit:
            raise
        _, final, _ = graph(s, i, k, d, limit)
        return bool(final), 'indexed fallback'


def main():
    parser = ArgumentParser(description=__doc__)
    for name, help_text in [('s','alphabet size'), ('i','exact universality index'),
                            ('k','query length above i'), ('d','requested missing count')]:
        parser.add_argument(name, type=int, help=help_text)
    parser.add_argument('--through', type=int, default=12)
    parser.add_argument('--max-states', type=int, default=100000)
    parser.add_argument('--decide', action='store_true',
                        help='existence only, with an indexed graph fallback')
    args = parser.parse_args()
    if args.decide:
        answer, method = decide_with_fallback(args.s, args.i, args.k, args.d, args.max_states)
        print('Exists:', answer, '(' + method + ')')
        return
    edges, final, parent = graph(args.s, args.i, args.k, args.d, args.max_states)
    print('Shortest witness (letters numbered from zero):', witness(final, parent))
    print('Total number of source words:', cardinality(edges, final))
    print('Counts from length 0 onward:', list(frequencies(edges, final, args.through)))


if __name__ == '__main__':
    main()
