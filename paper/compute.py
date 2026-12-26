"""Reproduce the planar fan and the finite rotation certificates."""

# Standard Library
import json
from collections import Counter
from itertools import combinations, permutations, product
from math import factorial
from pathlib import Path

# First Party
from ouropen_emit import Emitter


def check(ok, detail):
    if not ok:
        raise AssertionError(detail)


def rows(text):
    return tuple(tuple(map(int, row)) for row in text.split())


CERT = json.loads(Path('certificates.json').read_text())
BAD = tuple(map(rows, CERT['BAD']))


def edge(a, b):
    return (a, b) if a < b else (b, a)


def pair(e, f):
    return tuple(sorted((e, f)))


def rotate(row):
    i = row.index(min(row))
    return row[i:] + row[:i]


def restrict(rot, order):
    rank = {v: i for i, v in enumerate(order)}
    return tuple(rotate(tuple(rank[x] for x in rot[v] if x in rank))
                 for v in order)


def forbidden():
    out = {4: set(), 5: set()}
    for bad in BAD:
        n = len(bad)
        for perm in permutations(range(n)):
            for sign in (-1, 1):
                r = tuple(row[::sign] for row in bad)
                out[n].add(restrict(r, perm))
    return out


def rims():
    out = {}
    for a, b, c, d in permutations(range(4)):
        rim = (a, b, c, d)
        key = tuple(rotate(tuple(i for i in rim if i != v)) for v in range(4))
        out[key] = pair(edge(a, c), edge(b, d))
    check(len(out) == 6, 'quadrilateral orders')
    return out


EXCLUDED = forbidden()
RIMS = rims()


def crossings(rot):
    vertices = range(len(rot))
    for v, row in enumerate(rot):
        check(sorted(row) == [i for i in vertices if i != v], (v, row))
    out = set()
    for k in (4, 5):
        for q in combinations(vertices, k):
            s = restrict(rot, q)
            if s in EXCLUDED[k]:
                return None
            if k == 4 and s in RIMS:
                e, f = RIMS[s]
                out.add(pair(*(edge(q[i], q[j]) for i, j in (e, f))))
    return out


def canonical(pairs):
    def relabel(p):
        return tuple(
            sorted(pair(edge(p[a], p[b]), edge(p[c], p[d]))
                   for (a, b), (c, d) in pairs)
        )

    return min(relabel(p) for p in permutations(range(5)))


def strict(w, pairs):
    for (a, b), (c, d) in pairs:
        total = w[a, b] + w[c, d]
        other = (w[edge(a, c)] + w[edge(b, d)], w[edge(a, d)] + w[edge(b, c)])
        check(total > max(other), (a, b, c, d, total, other))


def cycle(order):
    return {edge(i, j) for i, j in zip(order, order[1:] + order[:1])}


def decode(text):
    return tuple(tuple(map(int, s)) for s in text.split('/'))


def fan(n):
    rim = cycle(tuple(range(n)))
    chords = {(0, i) for i in range(2, n - 1)}
    cost = sum((j-i)*(n-j+i) for i, j in rim)
    return rim | chords, cost


def polygon(e, n):
    h, cost = fan(n)
    pairs = [(edge(a, c), edge(b, d))
             for a, b, c, d in combinations(range(n), 4)]
    weights = {(i, j): (j - i) * (n - j + i)
               for i, j in combinations(range(n), 2)}
    strict(weights, pairs)
    e.check('perimeter_bound', cost == n * min(weights.values()))
    e.check('plane_fan', all(a not in h or b not in h for a, b in pairs))
    e.check('fan_size', len(h) == 2 * n - 3)
    e.check('induced_sparsity',
            all(len(h.intersection(combinations(s, 2))) <= 2 * k - 3
                for k in range(2, n + 1)
                for s in combinations(range(n), k)))
    e.emit('fan_size', len(h), note='Rim and fan edges on the heptagon')
    e.emit('perimeter', cost, note='Optimal heptagon tour cost')


def order_five(e):
    choices = [tuple(permutations(i for i in range(1, 5) if i != v))
               for v in range(1, 5)]
    found = set()
    count = 0
    for tail in product(*choices):
        count += 1
        rot = ((1, 2, 3, 4),) + tuple((0,) + row for row in tail)
        pairs = crossings(rot)
        if pairs is not None:
            found.add(canonical(pairs))
    data = []
    expected = set()
    for k, (label, costs, tour) in enumerate(CERT['small']):
        pairs = tuple(map(decode, label.split()))
        expected.add(pairs)
        w = dict(zip(combinations(range(5), 2), map(int, costs),
                     strict=True))
        order = tuple(map(int, tour))
        strict(w, pairs)
        e.check(f'exact_{k}', sorted(order) == list(range(5))
                and all(w[x] == 0 for x in cycle(order)))
        data.append(f'{label} & {costs} & {tour}')
    e.check('exhaustion', count == factorial(3)**4 and found == expected
            and len(data) == len(found))
    e.emit('assignments', count, note='Normalized five-vertex rotations')
    e.emit('classes', len(found), note='Distinct crossing lists')
    e.emit_table('small', r' \\ '.join(data))


def orientation_code(rows, labels):
    """For each four-set record the cyclic signs at its four vertices."""
    codes = []
    for four in combinations(labels, 4):
        bits = 0
        for i, v in enumerate(four):
            row = rows[v]
            a, b, c = (row.index(u) for u in four if u != v)
            if (b - a) % len(row) < (c - a) % len(row):
                bits |= 1 << i
        codes.append(bits)
    return tuple(codes)


def sign_images(pattern):
    codes = set()
    for order in permutations(range(len(pattern))):
        code = orientation_code(pattern, order)
        codes.add(code)
        codes.add(tuple(15 - x for x in code))
    return codes


def diagonal_table(four):
    table = {}
    for b, c, d in permutations(four[1:]):
        a = four[0]
        rim = (a, b, c, d)
        bits, = orientation_code(dict.fromkeys(four, rim), four)
        table[bits] = pair(edge(a, c), edge(b, d))
    check(len(table) == 6, 'distinct rim codes')
    return table


def labeled_rotations(e):
    vertices = tuple(range(5))
    choices = []
    for v in vertices:
        first, *rest = (u for u in vertices if u != v)
        choices.append([(first,) + p for p in permutations(rest)])
    bad4, bad5a, bad5b = map(sign_images, BAD)
    tables = list(map(diagonal_table, combinations(vertices, 4)))
    counts = Counter()
    codes = set()
    for rot in product(*choices):
        signs = orientation_code(rot, vertices)
        codes.add(signs)
        blocked = (any((s,) in bad4 for s in signs)
                   or signs in bad5a or signs in bad5b)
        direct = crossings(rot)
        check(blocked == (direct is None), ('exclusion', rot))
        if blocked:
            continue
        diagonals = {table[s] for table, s in zip(tables, signs)
                     if s in table}
        check(diagonals == direct, ('diagonals', rot))
        counts[rot[0], canonical(diagonals)] += 1
    labels = [tuple(map(decode, name.split()))
              for name, _, _ in CERT['small']]
    e.check('labeled_coverage', len(codes) == factorial(3)**5)
    vectors = {tuple(counts[row, key] for key in labels)
               for row in choices[0]}
    e.check('row_symmetry', len(vectors) == 1)
    multiplicities, = vectors
    e.check('all_classes', min(multiplicities) > 0 and
            sum(multiplicities) * len(choices[0]) == sum(counts.values()))
    e.emit('labeled', len(codes), note='All labeled systems')
    e.emit('admissible', sum(counts.values()), note='Labeled survivors')
    e.emit('per_row', sum(multiplicities), note='Fixed row at zero')
    e.emit_table('multiplicities', r',\,'.join(map(str, multiplicities)))


def obstruction(e):
    pairs = crossings(rows(CERT['D6']))
    e.check('valid_six', pairs is not None)
    left, right = Counter(), Counter()
    table = []
    for k, line in enumerate(CERT['cancel']):
        x, y = map(decode, line.split())
        e.check(f'comparison_{k}', x in pairs and set(x).isdisjoint(y)
                and sorted(sum(x, ())) == sorted(sum(y, ())))
        left.update(x)
        right.update(y)
        table.append(line.replace('/', '+').replace(' ', '>'))
    e.check('cancellation', left == right and bool(left))
    e.emit('six_crossings', len(pairs), note='Crossings of the obstruction')
    e.emit_table('cancellation', r' \\ '.join(
        ' & '.join(table[k:k + 2]) for k in range(0, len(table), 2)))


def block(e):
    pairs = crossings(rows(CERT['A8']))
    e.check('valid_eight', pairs is not None)
    w = dict(zip(combinations(range(8), 2), CERT['COST'], strict=True))
    e.check('all_crossed', set(w) == {x for pair in pairs for x in pair})
    strict(w, pairs)
    cut = {0, 2, 7}
    e.check('cut_bound', all(w[i, j] >= int((i in cut) != (j in cut))
                             for i, j in w))
    tour = CERT['TOUR']
    cost = sum(w[x] for x in cycle(tour))
    e.check('attainment', sorted(tour) == list(range(8)) and cost == 2)
    e.emit('block_crossings', len(pairs), note='Eight-vertex crossing count')
    e.emit('block_edges', len(w), note='Edges participating in crossings')
    e.emit_table('costs', r' \\ '.join(
        f'{i} & ' + ' '.join(str(w[i, j]) for j in range(i + 1, 8))
        for i in range(7)))
    e.emit_table('blocktour', ','.join(map(str, tour + tour[:1])))


def join_patterns(e):
    # Left pair 0,1. Right triple 2,3,4. Its deleted vertex is 3 in
    # the local numbering 0,1,2,3. Fix the two deleted rows in order.
    left = ((1, 2, 3, 4), (0, 2, 3, 4))
    choices = [tuple(permutations(i for i in range(3) if i != v))
               for v in range(3)]
    good = 0
    for tail in product(*choices):
        old = tuple((3,) + row for row in tail) + ((0, 1, 2),)
        if crossings(old) is None:
            continue
        good += 1
        right = tuple((0, 1, a + 2, b + 2) for a, b in tail)
        rot = left + right
        pairs = crossings(rot)
        check(pairs is not None, rot)
        for j, k in combinations(range(2, 5), 2):
            expected = {((0, j), (1, k))}
            local = {p for p in pairs
                     if set(sum(p, ())) == {0, 1, j, k}}
            check(local == expected, local)
    e.check('join_restrictions', good > 0)


def twisted(e):
    for n in (4, 5):
        rot = tuple(tuple(range(n - 1, i, -1)) + tuple(range(i))
                    for i in range(n))
        nested = {((a, d), (b, c))
                  for a, b, c, d in combinations(range(n), 4)}
        e.check(f'twisted_{n}', crossings(rot) == nested)


def main():
    e = Emitter()
    polygon(e, 7)
    order_five(e)
    labeled_rotations(e)
    obstruction(e)
    block(e)
    join_patterns(e)
    twisted(e)
    e.emit_table('forbidden', r' \\ '.join(CERT['BAD']))
    six = CERT['D6'].split() + ['--', '--']
    eight = CERT['A8'].split()
    e.emit_table('rotations', r' \\ '.join(
        f'{i} & {a} & {b}' for i, (a, b) in enumerate(
            zip(six, eight, strict=True))))
    e.save()


if __name__ == '__main__':
    main()
