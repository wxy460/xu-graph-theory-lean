from itertools import combinations, permutations
from pathlib import Path
import sys
import textwrap


def graph(n, extra=()):
    return tuple(frozenset(j for j in range(n) if i != j and
                           ((i-j) % n in (1, n-1) or (min(i, j), max(i, j)) in extra))
                 for i in range(n))


def edit(g, plus, minus=()):
    h = list(map(set, g)) + [set() for _ in range(1 + max(max(t) for t in plus) - len(g))]
    for x, y in plus:
        h[x].add(y)
        h[y].add(x)
    for x, y in minus:
        h[x].remove(y)
        h[y].remove(x)
    return tuple(map(frozenset, h))


def key(g):
    return sum((1 + len(s) + len(g[y]) + 2*len(s & g[y])) ** 2
               for s in g for y in s)


def encode(g):
    return sum(1 << (6*i+j) for i, s in enumerate(g) for j in s)


def extend(g, m):
    return (frozenset(i+1 for i in range(len(g)) if m >> i & 1),) + tuple(
        frozenset(x+1 for x in s) | ({0} if m >> i & 1 else set()) for i, s in enumerate(g))


def relabel(g, h):
    for p in permutations(range(len(g))):
        if all(len(s) == len(h[p[i]]) for i, s in enumerate(g)) and all(
                p[j] in h[p[i]] for i, s in enumerate(g) for j in s):
            return sum(t << (3*i) for i, t in enumerate(p))
    raise ValueError((g, h))


def rooted(g):
    p = [0]
    for x in p:
        p.extend(y for y in sorted(g[x]) if y not in p)
    assert len(p) == len(g)
    return tuple(frozenset(p.index(y) for y in g[x]) for x in p)


def paint(g, k):
    used = [set() for _ in g]
    table = {}
    colors = set(range(1, k+1))

    def visit(todo):
        if not todo:
            return True
        x, y = max(todo, key=lambda t: len(used[t[0]] | used[t[1]]))
        for c in sorted(colors - used[x] - used[y]):
            table[x, y] = table[y, x] = c
            used[x].add(c)
            used[y].add(c)
            if visit([e for e in todo if e != (x, y)]):
                return True
            used[x].remove(c)
            used[y].remove(c)
        return False

    assert visit([(x, y) for x, y in combinations(range(len(g)), 2) if y in g[x]])
    return sum(c << (3*(len(g)*i+j)) for (i, j), c in table.items())


c5 = graph(5)
c7edges = graph(5, [(1, 3), (2, 4)])
c9edges = graph(5, [(1, 3), (2, 4), (0, 2), (0, 3)])
k5 = edit(c9edges, [(1, 4)])
figure = [graph(3), c5, c7edges, c9edges, k5, edit(c7edges, [(0, 5)]),
          edit(k5, [(0, 5)], [(0, 3)]), edit(c9edges, [(1, 5), (4, 5)])]
catalog = {1: [(frozenset(),)]}
rows = {}
for n in range(1, 6):
    found = {key(g): g for g in figure if len(g) == n+1}
    rows[n] = []
    for g in catalog[n]:
        row = []
        for m in range(1, 2**n):
            h = extend(g, m)
            t = key(h)
            if t not in found:
                found[t] = rooted(h)
            row.append((encode(found[t]), relabel(h, found[t])))
        rows[n].append(row)
    catalog[n+1] = sorted(found.values(), key=lambda g: (sum(map(len, g)), key(g)))


def literal(xs):
    return '[' + ','.join(str(x) for x in xs) + ']'


def wrap(s, pad='  '):
    return textwrap.fill(s.replace(',', ', '), width=110, initial_indent=pad,
                         subsequent_indent=pad, break_long_words=False)


def generate():
    lines = ['import XuGraph.Chapter06.AtlasExtend', '', 'namespace Xu.UGraph.Atlas', '']
    for n, graphs in catalog.items():
        lines.extend([f'def masks{n} : List ℕ :=', wrap(literal(map(encode, graphs))), ''])
    for n, table in rows.items():
        lines.extend([f'def rows{n} : List (List (ℕ × ℕ)) := [',
                      ',\n'.join(wrap(literal(f'({b},{p})' for b, p in row)) for row in table) + ']', '',
                      'set_option maxHeartbeats 4000000 in',
                      f'theorem step{n} : Step {n} masks{n} masks{n+1} :=',
                      f'  stage_ok (R := rows{n}) (by decide +kernel)', ''])
    lines.extend(['theorem cover1 : Covers 1 masks1 := one', ''])
    for n in range(1, 6):
        lines.extend([f'theorem cover{n+1} : Covers {n+1} masks{n+1} :=',
                      f'  extend (by decide) cover{n} step{n}', ''])
    lines.extend(['end Xu.UGraph.Atlas', ''])
    yield 'AtlasSteps', '\n'.join(lines)
    lines = ['import XuGraph.Chapter06.AtlasProof', 'import XuGraph.Chapter06.AtlasSteps',
             '', 'namespace Xu.UGraph.Atlas', '']
    for n, graphs in catalog.items():
        cards = []
        for g in graphs:
            d = max(map(len, g))
            k = d + int(g in figure)
            cards.append(f'  ⟨{n}, {encode(g)}, {d}, {k}, {paint(g, k)}⟩')
        lines.extend([f'def cards{n} : List Card := [', ',\n'.join(cards) + ']', ''])
    lines.extend(['end Xu.UGraph.Atlas', ''])
    yield 'AtlasCards', '\n'.join(lines)


if __name__ == '__main__':
    directory = Path(__file__).resolve().parents[1] / 'XuGraph' / 'Chapter06'
    for name, content in generate():
        path = directory / (name + '.lean')
        if '--check' in sys.argv:
            if path.read_text() != content:
                raise SystemExit(name)
        else:
            path.write_text(content)
