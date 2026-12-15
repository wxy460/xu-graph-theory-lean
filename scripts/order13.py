import argparse
import itertools
import json
import math
import re
from functools import cache
from pathlib import Path

from square_tables import decode_source

ROOT = Path(__file__).resolve().parents[1]
CHAPTER = ROOT / "XuGraph" / "Chapter04"


@cache
def fan(n, i, lower, upper):
    return [
        tuple((i, i + 1 + b) for b in range(n - i) if mask >> b & 1)
        for mask in range(1 << (n - i))
        if lower <= mask.bit_count() <= upper
    ]


def next_rows(n, edges, i, head=False):
    incoming = sum(y == i for x, y in edges)
    if i and not incoming:
        return
    lower = max(1, 3 - incoming) if i else 2
    rest = n - i - 1
    upper = 26 - (len(edges) + sum(y <= i for x, y in edges) + 3 * rest + 2)
    if not head:
        upper = min(upper, 13 - len(edges) - rest)
    for row in fan(n, i, lower, upper):
        yield edges + row


def candidates(n, edges, i):
    if i == n:
        if len(edges) == 13 and sum(y == n for x, y in edges) >= 2:
            yield edges
        return
    for extension in next_rows(n, edges, i):
        yield from candidates(n, extension, i + 1)


def solve(n, edges):
    mat = [[0] * (n + 1) for _ in range(n)]
    for i, j in edges:
        if i:
            mat[i][i] += 1
            mat[i][j] -= 1
        if j < n:
            mat[j][j] += 1
            mat[j][i] -= 1
    divisor = 1
    for i in range(1, n - 1):
        pivot = mat[i][i]
        assert pivot > 0
        for j in range(i + 1, n):
            row, top = mat[j], mat[i]
            for k in range(i + 1, n + 1):
                row[k] = (row[k] * pivot - row[i] * top[k]) // divisor
        divisor = pivot
    pos = [0] * n + [mat[n - 1][n - 1]]
    for i in range(n - 1, 0, -1):
        pos[i] = -sum(mat[i][j] * pos[j] for j in range(i + 1, n + 1)) // mat[i][i]
    divisor = math.gcd(*pos)
    return [z // divisor for z in pos]


def encode(v):
    n = len(v) - 1
    mark = next((i for i in range(n) if v[i] >= v[i + 1]), n)
    assert v[0] == 0 and all(0 <= x <= 2047 for x in v)
    return (mark << 12) + sum(x << (16 * i) for i, x in enumerate(v))


def read_runs():
    files = {}
    pattern = re.compile(
        r"def data(\d+)_(\d+) : ℕ :=\s*(0x[0-9a-f]+)\s+theorem checked\1_\2 :\s*"
        r"confirmed kept \1 \(collect 13 \1 2 (\d+) \2 (\d+)\) data\1_\2 (\d+) := by"
    )
    for path in sorted((CHAPTER / "Thirteen").glob("Runs*.lean")):
        data = path.read_text()
        records = pattern.findall(data)
        assert len(records) == data.count("def data") > 0
        for n, start, val, cutoff, span, size in records:
            key = int(n), int(start)
            assert key not in files
            files[key] = int(cutoff), int(span), int(size), int(val, 16)
    return files


def profiles():
    files = read_runs()
    matrices = []
    for n in range(1, 9):
        cutoff = 2 if n >= 5 else 0
        heads = [()]
        for i in range(cutoff):
            heads = [b for e in heads for b in next_rows(n, e, i, True)]
        start = count = 0
        while start < len(heads):
            depth, span, size, bits = files.pop((n, start))
            assert depth == cutoff and 0 < span <= len(heads) - start
            nums = []
            for head in heads[start : start + span]:
                for edges in candidates(n, head, cutoff):
                    v = solve(n, edges)
                    nums.append(encode(v))
                    if any(a >= b for a, b in itertools.pairwise(v)):
                        continue
                    lines = [(v[i], v[j] - v[i]) for i, j in edges]
                    if len({s for y, s in lines}) < 13:
                        continue
                    matrices.append((sum(s for y, s in lines if y == 0), v[-1], lines))
            assert size == len(nums)
            assert bits == sum(u << (16 * (n + 1) * i) for i, u in enumerate(nums)), (
                n,
                start,
            )
            count += size
            start += span
        assert count == (0, 0, 0, 0, 76, 22396, 129243, 24667)[n - 1]
    assert not files and len(matrices) == 2350
    source = (CHAPTER / "ThirteenSets.lean").read_text()
    result = []
    for i in range(128):
        values = [
            (w, h, l)
            for w, h, l in matrices
            if (w * 131071 // h + h * 131071 // w) % 128 == i
        ]
        body = ",\n  ".join(
            f"⟨{w},{h},{str(l).replace(' ', '')}⟩" for w, h, l in values
        )
        assert f"def set{i} : List Bands := [\n  {body}]\n" in source, i
        result.extend(values)
    return result


def normal(w, h, tiles):
    forms = []
    for width, height, row in ((w, h, tiles), (h, w, [(y, x, s) for x, y, s in tiles])):
        for a, b in itertools.product((True, False), repeat=2):
            t = tuple(
                sorted(
                    (width - x - s if a else x, height - y - s if b else y, s)
                    for x, y, s in row
                )
            )
            forms.append((width, height, t))
    return min(forms, key=lambda a: (-a[0], -a[1], a[2]))


def compound(w, h, t):
    for (a, b, s), (x, y, d) in itertools.permutations(t, 2):
        r, f = x + d, y + d
        if x < a or y < b or r < a + s or f < b + s or (a, b, r, f) == (0, 0, w, h):
            continue
        area = sum(
            k * k for i, j, k in t if a <= i and i + k <= r and b <= j and j + k <= f
        )
        if area == (r - a) * (f - b):
            return True
    return False


def match(rows):
    forms = set()
    pairs = {}
    for i, (w, h, p) in enumerate(rows):
        for j, (a, b, q) in enumerate(rows):
            if w * a != h * b or {s * b for _, s in p} != {s * w for _, s in q}:
                continue
            assert w == b and h == a
            xs = {s: x for x, s in q}
            tiles = [(xs[s], y, s) for y, s in p]
            assert sum(s * s for x, y, s in tiles) == w * h
            for (x, y, s), (u, v, d) in itertools.combinations(tiles, 2):
                assert x + s <= u or u + d <= x or y + s <= v or v + d <= y
            key = normal(w, h, tiles)
            forms.add(key)
            pairs[i, j] = key
    assert len(pairs) == 1736 and len({i for i, j in pairs}) == 858
    assert len(forms) == 217
    simple = {r for r in forms if not compound(*r)}
    assert len(simple) == 213
    external = {
        normal(w, h, t)
        for n, w, h, t in itertools.takewhile(
            lambda item: item[0] == 13, decode_source(CHAPTER, True)
        )
    }
    assert simple == external
    reps = sorted(simple) + sorted(forms - simple)
    lean = (CHAPTER / "ThirteenModels.lean").read_text()
    for i, (w, h, ts) in enumerate(reps):
        line = ",".join(f"⟨{x},{y},{s}⟩" for x, y, s in ts)
        assert (
            f"def rep{i} : Template 13 := ⟨{w},{h},fun i => #v[{line}][i]⟩" in lean
        ), i
    return reps, pairs


def audit(path, rows, reps, pairs):
    data = json.loads(path.read_text())
    row = next(r for r in data["bands"] if r["n"] == 13)
    assert row["profiles"] == [
        {"w": w, "h": h, "lines": list(map(list, t))} for w, h, t in rows
    ]
    assert row["forms"] == [
        {"w": w, "h": h, "tiles": list(map(list, t))} for w, h, t in reps
    ]
    assert len(row["pairs"]) == len(pairs)
    assert {(p["rows"], p["cols"]): reps[p["form"]] for p in row["pairs"]} == pairs


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--catalog", type=Path, default=ROOT / "_site" / "catalog.json")
    parser.add_argument("--source-only", action="store_true")
    args = parser.parse_args()
    rows = profiles()
    reps, pairs = match(rows)
    if not args.source_only:
        audit(args.catalog, rows, reps, pairs)
