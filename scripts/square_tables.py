from pathlib import Path
import re
import hashlib

COUNTS = {
    21: 1,
    22: 8,
    23: 12,
    24: 26,
    25: 160,
    26: 441,
    27: 1152,
    28: 3001,
    29: 7901,
    30: 20566,
    31: 54541,
}
PER_BATCH = 768
BATCHES_PER_FILE = 4
SCALE = 10**24
CODES = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_"


DIGESTS = {
    21: "ec2264dd90fc150926b14f2c0d21c2e072bcdab0b0a12c7ae42652345f5063f8",
    22: "ed1a8ae246dc0459184557f8b93747f0f5104c6ce82298c660ea76c2c5220acf",
    23: "3947e41cbc1d70e43d4fe088296dbd88450bec8d5cc8dc1c3c4cd57ead1dac02",
    24: "3cae45c60b9e118a0f8f1253b593eb1477fea63114ead8956aeb11f30c677355",
    25: "91af4f97f067f07dc7d6e467b675c9eef2924068b9b9ebf0f0cd80ac4b0fb157",
    26: "53a0b459f09188434d0059a99c6dd7a5ad8ccab2228be058c44bc387b9b9d32e",
    27: "49f9a95fe2db13da3198fe25dec615ee152901b646d4926e04ae42ed548199ad",
    28: "fec27d67210221acaf20bde7369a1ae09fd9deb5c9f6485a71d7c7ce8f065289",
    29: "ea2fd325066f91121c134a7632b32d3100eda278385352fa5427172ab66623fa",
    30: "0d70d41bbafe0b74459490aca87903fb83c99c5254ab729e3d0994fb639d5267",
    31: "5a65d5f942c939f4561f6031cacd23eae47950fd6787a09eb15b732f01dedb9c",
}


def layout(width, sides):
    skyline = [(0, 0), (width, width)]
    tiles = []
    for size in sides:
        k, (x, y) = min(enumerate(skyline), key=lambda t: t[1][1])
        assert (
            k + 1 < len(skyline) and x + size <= skyline[k + 1][0] and y + size <= width
        )
        tiles.append((x, y, size))
        skyline[k] = (x, y + size)
        if skyline[k + 1][0] > x + size:
            skyline.insert(k + 1, (x + size, y))
        elif skyline[k + 1][1] == y + size:
            skyline.pop(k + 1)
        if k and skyline[k - 1][1] == y + size:
            skyline.pop(k)
    assert skyline == [(0, width)]
    return tiles


def rank(width, tiles):
    return (
        SCALE
        * sum(
            s * ((2 * x + s - width) ** 2 + (2 * y + s - width) ** 2)
            for x, y, s in tiles
        )
        // width**3
    )


def read_table(src, n):
    groups = []
    for line in src.read_bytes().decode("latin1").splitlines():
        if not line.strip():
            continue
        order, w, h, *s = map(int, re.findall(r"\d+", line.split("*")[0])[: 3 + n])
        assert (
            (order, h, len(s), len(set(s))) == (n, w, n, n) and min(s) > 0 and w < 4096
        )
        t = layout(w, s)
        groups.append((rank(w, t), w, t))
    assert len(groups) == len({r for r, _, _ in groups}) == COUNTS[n]
    return sorted(groups)


def pack(lane):
    return hex(sum(v << (16 * i) for i, v in enumerate(lane)))


def row_for(label, segment, lo, hi):
    n = len(segment[0][2])
    sizes = pack(w for _, w, _ in segment)
    coords = [
        "  ⟨" + ", ".join(pack(t[i][a] for _, _, t in segment) for a in range(3)) + "⟩"
        for i in range(n)
    ]
    return (
        f"def width{label} : ℕ := {sizes}\n\ndef tiles{label} : List Piece := [\n"
        + ",\n".join(coords)
        + "]\n\n"
        + (
            f"theorem block{label} : check {n} {len(segment)} {lo} {hi}\n"
            f"    width{label} tiles{label} := by decide +kernel\n"
        )
    )


def partition(n):
    size = COUNTS[n]
    total = (size + PER_BATCH - 1) // PER_BATCH
    return [(size * i // total, size * (i + 1) // total) for i in range(total)]


def modules():
    segments = [(n, i, b, e) for n in COUNTS for i, (b, e) in enumerate(partition(n))]
    for j in range(0, len(segments), BATCHES_PER_FILE):
        yield segments[j : j + BATCHES_PER_FILE]


def generate(src, dst):
    dst.mkdir(exist_ok=True, parents=True)
    previous, group, nfirst = ["PackedTest", "PackedTest"], [], 0
    summary = []
    for j, batch in enumerate(modules()):
        module = f"SquareChecks{j + 1:02}"
        lines = [
            f"import XuGraph.Chapter04.{previous[j % 2]}",
            "namespace Xu.Tiling.Packed",
            "set_option Elab.async false\nset_option maxRecDepth 16000\nset_option maxHeartbeats 800000000",
        ]
        previous[j % 2] = "SquaredTables." + module
        for n, i, b, e in batch:
            if n != nfirst:
                group = read_table(src / f"{n}.txt", n)
                nfirst = n
            lo = group[b][0] if b else 0
            hi = group[e][0] if e < len(group) else 10**28
            name = f"{n}_{i}"
            lines.append(row_for(name, group[b:e], lo, hi).rstrip())
            summary.append((n, name, b, e, lo, hi))
        (dst / f"{module}.lean").write_text(
            "\n\n".join(lines) + "\n\nend Xu.Tiling.Packed\n"
        )
    return previous, summary


def joined(names, depth=1):
    if len(names) == 1:
        return f"(gallery_of_check block{names[0]} (by decide))"
    k = len(names) // 2
    indent = "\n" + "  " * (depth + 1)
    return (
        "(Gallery.join"
        + indent
        + joined(names[:k], depth + 1)
        + indent
        + joined(names[k:], depth + 1)
        + " (by decide) (by decide))"
    )


def bounds(previous, summary):
    out = [
        "import XuGraph.Chapter04.PackedGallery\n"
        + "\n".join(
            f"import XuGraph.Chapter04.{module}" for module in sorted(previous)
        ),
        "namespace Xu.Tiling.Packed",
        "set_option maxHeartbeats 8000000",
    ]
    for n, c in COUNTS.items():
        ns = [label for k, label, _, _, _, _ in summary if k == n]
        out.append(
            f"theorem atLeast{n} : AtLeast {n} {c} :=\n  "
            + "Gallery.atLeast "
            + joined(ns)
            + " (by decide)"
        )
    out.append(
        "theorem lower : ∀ q ∈ table43, AtLeast q.1 q.2 := by\n"
        "  intro q h\n  simp only [table43,List.mem_cons,List.not_mem_nil,or_false] at h\n"
        "  rcases h with "
        + "|".join("rfl" for _ in COUNTS)
        + "\n"
        + "\n".join(f"  · exact atLeast{n}" for n in COUNTS)
    )
    for n in COUNTS:
        ns = [(label, e - b) for k, label, b, e, _, _ in summary if k == n]
        out.append(
            f"def sheets{n} : List (ℕ × ℕ × List Piece) := [\n"
            + ",\n".join(f"  ({m},width{label},tiles{label})" for label, m in ns)
            + "]"
        )
    out.append(
        "def orders : List (ℕ × List (ℕ × ℕ × List Piece)) := [\n"
        + ",\n".join(f"  ({n},sheets{n})" for n in COUNTS)
        + "]"
    )
    return "\n\n".join(out) + "\n\nend Xu.Tiling.Packed\n"


def restore(packed, m):
    assert packed.bit_length() <= 16 * m
    return [(packed >> (16 * i)) & 65535 for i in range(m)]


def decode_source(directory):
    sheets = {}
    for path in sorted((directory / "SquaredTables").glob("SquareChecks*.lean")):
        text = path.read_text()
        for label, body in re.findall(
            r"def width(\d+_\d+) : ℕ := (.*?)\ntheorem block\1 :", text, flags=re.S
        ):
            assert label not in sheets
            sheets[label] = [int(x, 16) for x in re.findall(r"0x[0-9a-f]+", body)]
    for n, count in COUNTS.items():
        last = -1
        length = 0
        for j, (start, stop) in enumerate(partition(n)):
            m = stop - start
            sheet = sheets.pop(f"{n}_{j}")
            assert len(sheet) == 3 * n + 1
            for w, *row in zip(*(restore(x, m) for x in sheet), strict=True):
                t = list(zip(*[iter(row)] * 3, strict=True))
                assert 0 < w < 4096 and all(0 < s <= w for x, y, s in t)
                assert layout(w, (s for x, y, s in t)) == t
                value = rank(w, t)
                assert value > last
                last = value
                length += 1
                yield n, w, t
        assert length == count
    assert not sheets


def encoded(width, tiles):
    return "".join(
        CODES[v // 64] + CODES[v % 64] for v in [width] + [s for _, _, s in tiles]
    )


def web_check(directory, page):
    import json

    expected = json.loads(page.read_text())["squareCases"]
    assert [x["n"] for x in expected] == list(COUNTS)
    chars = {n: [] for n in COUNTS}
    for n, w, t in decode_source(directory):
        chars[n].append(encoded(w, t))
    for row in expected:
        assert row["data"] == "".join(chars[row["n"]]), row["n"]


def main():
    import argparse
    import tempfile
    import filecmp

    args = argparse.ArgumentParser()
    task = args.add_mutually_exclusive_group(required=True)
    task.add_argument("--source", type=Path)
    task.add_argument("--catalog", type=Path)
    options = args.parse_args()
    chapter = Path(__file__).resolve().parents[1] / "XuGraph/Chapter04"
    if options.catalog:
        web_check(chapter, options.catalog)
        return
    with tempfile.TemporaryDirectory() as tmp:
        p = Path(tmp)
        for n, sha in DIGESTS.items():
            source = options.source / f"spsso{n}.txt"
            raw = source.read_bytes()
            assert hashlib.sha256(raw).hexdigest() == sha, source
            (p / f"{n}.txt").write_bytes(raw)
        dst = p / "SquaredTables"
        previous, summary = generate(p, dst)
        assert (chapter / "PackedCounts.lean").read_text() == bounds(previous, summary)
        actual = chapter / "SquaredTables"
        assert {f.name for f in actual.glob("*.lean")} == {
            f.name for f in dst.glob("*.lean")
        }
        for f in dst.glob("*.lean"):
            assert filecmp.cmp(f, actual / f.name, shallow=False), f.name


if __name__ == "__main__":
    main()
