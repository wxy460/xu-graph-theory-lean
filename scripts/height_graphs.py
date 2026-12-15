import re
from collections import defaultdict
from functools import cache
from math import gcd
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CHAPTER = ROOT / "XuGraph" / "Chapter04"
TOTAL = {14: 8277, 15: 57925, 16: 158937}


def seg(d, c):
    return ((d, c),) if c else ()


@cache
def divide(n, i, k, groups):
    if not groups:
        return (((), ()),) if not k else ()
    ((d, c), *rest) = groups
    if d > n:
        return ()
    out = []
    for u in range(min(c, k) + 1):
        if d == 0 and u != 0 or d == n and u != c:
            continue
        for ns, gs in divide(n, i + c, k - u, tuple(rest)):
            out.append(
                (tuple(range(i, i + u)) + ns, seg(d - 1, u) + seg(d, c - u) + gs)
            )
    return tuple(out)


def fill(n, i, groups):
    if not n:
        yield ()
        return
    (d, s), *gs = groups
    for ns, t in divide(n - 1, i + 1, d, seg(d, s - 1) + tuple(gs)):
        a = tuple((i, j) for j in ns)
        for e in fill(n - 1, i + 1, t):
            yield a + e


def extend(n, a, b, groups):
    for ns, t in divide(n + 1, 2, a, groups):
        u = tuple((0, j) for j in ns)
        for e in fill(n + 1, 1, ((b, 1),) + t):
            yield u + e


@cache
def specs(r, u, k):
    if k < 3 * u or k > (r + 2) * u:
        return ()
    if not r:
        return ((),) if not u and not k else ()
    d = r + 2
    return tuple(
        seg(d, c) + t
        for c in range(min(u, k // d) + 1)
        for t in specs(r - 1, u - c, k - c * d)
    )


def cases(m, n):
    for a in range(2, n + 1):
        for b in range(2, n + 1):
            if a + b > 2 * m:
                continue
            for gs in specs(n - 2, n - 1, 2 * m - a - b):
                yield (a, b, gs)


def solve(n, edges):
    mat = [[0] * (n + 1) for _ in range(n + 1)]
    for x, y in edges:
        mat[x][x] += 1
        mat[y][y] += 1
        mat[x][y] -= 1
        mat[y][x] -= 1
    div = 1
    for i in range(2, n):
        top = mat[i]
        pivot = top[i]
        if not pivot:
            return solve_free(edges, n)
        for j in range(i + 1, n + 1):
            row = mat[j]
            c = row[i]
            row[1] = (row[1] * pivot - c * top[1]) // div
            for k in range(i + 1, n + 1):
                row[k] = (row[k] * pivot - c * top[k]) // div
        div = pivot
    if not mat[n][n]:
        return solve_free(edges, n)
    pos = [0, mat[n][n]] + [0] * (n - 1)
    for i in range(n, 1, -1):
        pos[i] = (
            -(mat[i][1] * pos[1] + sum(mat[i][j] * pos[j] for j in range(i + 1, n + 1)))
            // mat[i][i]
        )
    div = gcd(*pos)
    return tuple(v // div for v in pos)


def solve_free(edges, n):
    comp = {0, 1}
    while True:
        c = comp | {z for x, y in edges if x in comp or y in comp for z in (x, y)}
        if len(c) == len(comp):
            break
        comp = c
    assert len(comp) < n + 1
    ind = sorted(comp)
    ns = solve(
        len(ind) - 1, [(ind.index(i), ind.index(j)) for i, j in edges if i in comp]
    )
    return tuple(ns[ind.index(i)] if i in comp else 0 for i in range(n + 1))


def standard(z, t):
    w = sum(z[y] for x, y in t if x == 0)
    pieces = tuple((min(z[x], z[y]), abs(z[x] - z[y])) for x, y in t)
    return (w, z[1], tuple(sorted(pieces)))


def tag(z, t):
    heights = {}
    for i, v in enumerate(z):
        if v in heights:
            return (heights[v], i)
        heights[v] = i
    sides = {}
    for i, (x, y) in enumerate(t):
        d = abs(z[y] - z[x])
        if d in sides:
            return (sides[d] + 16, i + 16)
        sides[d] = i
    return (0, 0)


def code(z, h):
    a, b = h
    assert all(0 <= n <= 65535 for n in z)
    return sum(v << (22 * j) for j, v in enumerate(z)) + (a << 16) + (b << 38)


def initial(n, c):
    a, b, groups = c
    for ns, t in divide(n, 2, a, groups):
        yield tuple((0, j) for j in ns), ((b, 1),) + t


def expand(n, i, j):
    p, ((d, s), *gs) = j
    for ns, t in divide(n - i, i + 1, d, seg(d, s - 1) + tuple(gs)):
        yield p + tuple((i, a) for a in ns), t


def expand_jobs(n, js, k):
    for i in range(1, k + 1):
        js = [u for j in js for u in expand(n, i, j)]
    return js


def read_batches(paths=None, name="u", check="unequal", oriented=False):
    batches = defaultdict(list)
    kind = r"Quick\.batch" if oriented else r"Wide\.batch"
    part = r"Quick\.part \2 \3 (\d+) (\d+)" if oriented else r"part \2 \3"
    pattern = (
        rf"private def ({name}(\d+)_(\d+)_(\d+)) : ℕ := (0x[0-9a-f]+)\s+"
        rf"theorem good_\1 : {kind} {check} \3 \({part} (\d+) (\d+) (\d+)\) \1 (\d+) :="
    )
    decl = re.compile(pattern)
    for path in sorted(CHAPTER.glob("CheckHeight*.lean") if paths is None else paths):
        src = path.read_text()
        records = decl.findall(src)
        assert (
            len(records)
            == src.count("private def " + name)
            == src.count("theorem good_")
        ), path
        for _, m, n, q, z, *ranges in records:
            batches[int(m), int(n)].append((int(q), *map(int, ranges), int(z, 16)))
    return batches


def check_rows(m, n, parts, seen=None, oriented=False):
    roots = [
        j for c in cases(m, n) if not oriented or c[0] <= c[1] for j in initial(n, c)
    ]
    cursor = total = end = 0
    section = None
    work = []
    assert parts
    for index, (part, *ranges, k, j, w, d, bits) in enumerate(sorted(parts)):
        r, s = ranges if oriented else (0, len(roots))
        if section != (r, s):
            assert cursor == len(work) and r == end and r + s <= len(roots)
            section = (r, s)
            end = r + s
            depth = k
            work = expand_jobs(n, roots[r:end], k)
            cursor = 0
        assert part == index and k == depth and cursor == j and j + w <= len(work)
        pos = 0
        for first, groups in work[j : j + w]:
            for rest in fill(n - depth, depth + 1, groups):
                t = first + rest
                assert len(t) == len(set(t)) == m and all(0 <= i < r <= n for i, r in t)
                z = solve(n, t)
                hint = tag(z, t)
                expected = code(z, hint)
                assert expected == bits & ((1 << (22 * (n + 1))) - 1), (m, n, part, pos)
                if hint == (0, 0):
                    assert sum(z[y] for x, y in t if x == 0) != z[1]
                    if seen is not None:
                        seen.add(standard(z, t))
                bits >>= 22 * (n + 1)
                pos += 1
        assert pos == d and bits == 0
        cursor += w
        total += d
    assert cursor == len(work) and end == len(roots)
    return total


def main():
    batches = read_batches()
    for m, total in TOTAL.items():
        stats = [
            check_rows(m, n, batches.pop((m, n))) for n in range(1, (m + 1) // 2 + 1)
        ]
        print(m, stats, sum(stats))
        assert sum(stats) == total
    assert not batches


if __name__ == "__main__":
    main()
