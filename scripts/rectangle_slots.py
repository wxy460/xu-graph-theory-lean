import argparse
import json
import re
from collections import defaultdict
from itertools import product
from math import gcd
from pathlib import Path

import height_graphs as graphs
import order13
import square_tables

ORDERS = {14: ("Fourteen", 16463, 792, 744), 15: ("Fifteen", 69700, 2873, 2609)}


def scan(n, name, total):
    chapter = graphs.CHAPTER
    paths = [chapter / f"{name}Small.lean", *chapter.glob(f"{name}Axis*p*.lean")]
    batches = graphs.read_batches(paths, "s", "passes")
    profiles = set()
    sizes = [
        graphs.check_rows(n, j, batches.pop((n, j)), profiles)
        for j in range(1, (2 * n - 4) // 3 + 2)
    ]
    assert sum(sizes) == total and not batches
    print(n, sizes, total, len(profiles))
    return profiles


def stamp(w, h, tiles):
    bits = 0
    for _, side in tiles:
        value = (side << 31) // (w + h)
        bits |= (1 << ((value * 4651) % 509)) | (1 << (509 + (value // 509) % 503))
    return (min(w, h) << 31) // (w + h) + (bits << 32)


def make_forms(profiles):
    buckets = defaultdict(lambda: [set(), set()])
    for w, h, t in profiles:
        assert 0 < min(w, h) and w != h
        rev = tuple(sorted((h - y - s, s) for y, s in t))
        buckets[stamp(w, h, t)][w < h].add((w, h, min(t, rev)))
    entries = []
    tags = {}
    for key, (left, right) in buckets.items():
        if not left or not right:
            tags[key] = 1 if left else 64
            continue
        assert max(len(left), len(right)) < 64
        forms = []
        for (w, h, a), (v, u, b) in product(sorted(left), sorted(right)):
            assert (w, h) == (u, v)
            cols = {s: x for x, s in b}
            tiles = tuple(sorted(((cols[s], y, s) for y, s in a), key=lambda r: r[2]))
            assert all(
                0 < s and 0 <= x <= w - s and 0 <= y <= h - s for x, y, s in tiles
            )
            assert sum(s * s for x, y, s in tiles) == w * h
            assert len(cols) == len({s for _, _, s in tiles}) == len(tiles)
            assert all(
                x + s <= u or u + t <= x or y + s <= v or v + t <= y
                for i, (x, y, s) in enumerate(tiles)
                for u, v, t in tiles[:i]
            )
            forms.append((w, h, tiles))
        types = {order13.compound(*item) for item in forms}
        assert len(types) == 1
        entries.append((types.pop(), key, len(left), len(right), forms))
    slots = []
    for compound, key, r, c, forms in sorted(entries):
        tags[key] = (len(slots) << 12) + (c << 6) + r
        slots.extend(forms)
    return tags, slots


def unpack(src, name, bits, span, size):
    groups = re.findall(rf"private def {name}Page(\d+) : ℕ := (0x[0-9a-f]+)", src)
    mask = (1 << bits) - 1
    words = []
    for k, (index, batch) in enumerate(groups):
        assert int(index) == k and len(words) < size
        word = int(batch, 16)
        for _ in range(min(span, size - len(words))):
            words.append(word & mask)
            word >>= bits
        assert word == 0
    assert len(words) == size
    return words


def check_code(code, w, h, tiles):
    assert code & 65535 == w and (code >> 16) & 65535 == h
    salt = (code >> 32) & 65535
    for i, (x, y, s) in enumerate(tiles):
        pos = (s * salt % 65521) % 64
        assert (code >> (48 + pos * 5)) & 31 == i
        value = (code >> (368 + 48 * i)) & ((1 << 48) - 1)
        assert value == (s << 32) + (y << 16) + x


def canonical(w, h, tiles):
    d = gcd(w, h, *(s for x, y, s in tiles))
    return order13.normal(
        w // d, h // d, [(x // d, y // d, s // d) for x, y, s in tiles]
    )


def verify(n, name, total, size, simple, lower, page):
    profiles = scan(n, name, total)
    tags, slots = make_forms(profiles)
    assert len(slots) == size
    src = (graphs.CHAPTER / f"{name}Table.lean").read_text()
    a, b = map(
        int,
        re.search(r"tags \(\(x/(\d+)\+offsets \(x%\1\)\)%(\d+)\),data", src).groups(),
    )
    offsets = unpack(src, "offsets", 32, 512, a)
    keys = unpack(src, "tags", 32, 512, b)
    assert all(keys[(k // a + offsets[k % a]) % b] == v for k, v in tags.items())
    codes = unpack(src, "data", 16 * (23 + 3 * n), 48, size)
    for i, item in enumerate(slots):
        check_code(codes[i], *item)
        assert order13.compound(*item) == (i >= simple)
    assert len({canonical(*t) for t in slots}) == size
    assert {canonical(*t) for t in slots[:simple]} == lower
    assert len(lower) == simple
    if page is not None:
        pairs = sorted(
            [
                [u >> 12, u & 63, (u >> 6) & 63]
                for u in tags.values()
                if (u & 63) * ((u >> 6) & 63) > 1
            ]
        )
        data = ""
        for w, h, tiles in slots:
            parts = sorted(tiles, key=lambda p: (p[1], p[0]))
            assert square_tables.layout(w, h, [s for x, y, s in parts]) == parts
            data += square_tables.encoded(w, h, parts)
        assert page.pop(n) == {
            "simple": simple,
            "groups": pairs,
            "forms": {"n": n, "data": data},
        }
    print(n, len(tags), len(slots), size - simple, simple)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--catalog", type=Path)
    args = parser.parse_args()
    page = None
    if args.catalog:
        cases = json.loads(args.catalog.read_text())["axisCases"]
        assert [d["forms"]["n"] for d in cases] == list(ORDERS)
        page = {d["forms"]["n"]: d for d in cases}
    lower = defaultdict(set)
    for n, w, h, t in square_tables.decode_source(graphs.CHAPTER, True):
        if n > max(ORDERS):
            break
        if n in ORDERS:
            lower[n].add(canonical(w, h, t))
    for n, parameters in ORDERS.items():
        verify(n, *parameters, lower[n], page)
    assert not page


if __name__ == "__main__":
    main()
