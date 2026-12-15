import hashlib
import re
from pathlib import Path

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


FRAME_COUNTS = {13: 213, 14: 744, 15: 2609, 16: 9016, 17: 31426, 18: 110381}
FRAME_DIGESTS = {
    13: "5e1b06fcacd219f2f1d83badb4e0d2bf2703c78046521c5f08588b85eb57c3a7",
    14: "135ea1125eee842260ce357c8ba04c3e04e23c8725dcd6dd6921b8b041a22a26",
    15: "754e78e630ac5ffa82dc9feee9e246f2073f52470ed79349cc755c8f2d06bb6c",
    16: "2dc4768dc485809b3656be9916b43fe2d51ea820fe12c97c418cdaae5ec0e0af",
    17: "3cd4285c4be2efe2178b0d4596f24314eb0b9feb19912b2e1232bfd964202bad",
    18: "a7726c614fb81dd9eecb9a20926c43208b187d72d356c00baada65024b87967a",
}


def layout(width, height, sides):
    skyline = [(0, 0), (width, height)]
    tiles = []
    for size in sides:
        k, (x, y) = min(enumerate(skyline), key=lambda t: t[1][1])
        assert (
            k + 1 < len(skyline)
            and x + size <= skyline[k + 1][0]
            and y + size <= height
        )
        tiles.append((x, y, size))
        skyline[k] = (x, y + size)
        if skyline[k + 1][0] > x + size:
            skyline.insert(k + 1, (x + size, y))
        elif skyline[k + 1][1] == y + size:
            skyline.pop(k + 1)
        if k and skyline[k - 1][1] == y + size:
            skyline.pop(k)
    assert skyline == [(0, height)]
    return tiles


def rank(width, height, tiles):
    return (
        SCALE
        * sum(
            s * ((2 * x + s - width) ** 2 + (2 * y + s - height) ** 2)
            for x, y, s in tiles
        )
        // (width if width == height else width + height) ** 3
    )


def read_table(src, n):
    groups = []
    for line in src.read_bytes().decode("latin1").splitlines():
        if not line.strip():
            continue
        order, w, h, *s = map(int, re.findall(r"\d+", line.split("*")[0])[: 3 + n])
        assert (
            (order, len(s), len(set(s))) == (n, n, n)
            and min(s) > 0
            and (0 < h < w < 16384 if n in FRAME_COUNTS else 0 < h == w < 4096)
        )
        t = layout(w, h, s)
        groups.append((rank(w, h, t), w, h, t))
    assert (
        len(groups) == len({r for r, _, _, _ in groups}) == (FRAME_COUNTS | COUNTS)[n]
    )
    return sorted(groups)


def pack(lane):
    return hex(sum(v << (16 * i) for i, v in enumerate(lane)))


def row_for(label, segment, lo, hi):
    n = len(segment[0][3])
    frame = n in FRAME_COUNTS
    height = (
        f"def height{label} : ℕ := {pack(t[2] for t in segment)}\n\n" if frame else ""
    )
    check = "checkFrame" if frame else "check"
    extra = f"height{label} " if frame else ""
    sizes = pack(t[1] for t in segment)
    coords = [
        "  ⟨"
        + ", ".join(pack(t[i][a] for _, _, _, t in segment) for a in range(3))
        + "⟩"
        for i in range(n)
    ]
    return (
        f"def width{label} : ℕ := {sizes}\n\n{height}def tiles{label} : List Piece := [\n"
        + ",\n".join(coords)
        + "]\n\n"
        + (
            f"theorem block{label} : {check} {n} {len(segment)} {lo} {hi}\n"
            f"    width{label} {extra}tiles{label} := by decide +kernel\n"
        )
    )


def partition(n):
    size = (FRAME_COUNTS | COUNTS)[n]
    total = (size + PER_BATCH - 1) // PER_BATCH
    return [(size * i // total, size * (i + 1) // total) for i in range(total)]


def modules(counts):
    segments = [(n, i, b, e) for n in counts for i, (b, e) in enumerate(partition(n))]
    for j in range(0, len(segments), BATCHES_PER_FILE):
        yield segments[j : j + BATCHES_PER_FILE]


def generate(src, dst, frame=False):
    test, tag, namespace, folder = (
        ("FrameTest", "FrameChecks", "Frame", "RectangleTables")
        if frame
        else ("PackedTest", "SquareChecks", "Packed", "SquaredTables")
    )
    dst.mkdir(exist_ok=True, parents=True)
    previous, group, nfirst = [test, test], [], 0
    summary = []
    for j, batch in enumerate(modules(FRAME_COUNTS if frame else COUNTS)):
        module = f"{tag}{j + 1:02}"
        lines = [
            f"import XuGraph.Chapter04.{previous[j % 2]}",
            f"namespace Xu.Tiling.{namespace}",
            "set_option Elab.async false\nset_option maxRecDepth 16000\nset_option maxHeartbeats 800000000",
        ]
        previous[j % 2] = folder + "." + module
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
            "\n\n".join(lines) + f"\n\nend Xu.Tiling.{namespace}\n"
        )
    return previous, summary


def joined(names, depth=1, frame=False):
    term, lemma = (
        ("batch_of_check", "Batch.join")
        if frame
        else ("gallery_of_check", "Gallery.join")
    )
    if len(names) == 1:
        return f"({term} block{names[0]} (by decide))"
    k = len(names) // 2
    indent = "\n" + "  " * (depth + 1)
    return (
        f"({lemma}"
        + indent
        + joined(names[:k], depth + 1, frame)
        + indent
        + joined(names[k:], depth + 1, frame)
        + " (by decide) (by decide))"
    )


def bounds(previous, summary, frame=False):
    counts = FRAME_COUNTS if frame else COUNTS
    namespace, header, family = (
        ("Frame", "FrameBatch", "Batch")
        if frame
        else ("Packed", "PackedGallery", "Gallery")
    )
    shape = "ℕ × ℕ × ℕ × List Piece" if frame else "ℕ × ℕ × List Piece"

    def reference(label, m):
        heights = f"height{label}," if frame else ""
        return f"  ({m},width{label},{heights}tiles{label})"

    out = [
        f"import XuGraph.Chapter04.{header}\n"
        + "\n".join(
            f"import XuGraph.Chapter04.{module}" for module in sorted(previous)
        ),
        f"namespace Xu.Tiling.{namespace}",
        "set_option maxHeartbeats 8000000",
    ]
    for n, c in counts.items():
        ns = [label for k, label, _, _, _, _ in summary if k == n]
        out.append(
            f"theorem atLeast{n} : AtLeast {n} {c} :=\n  "
            + f"{family}.atLeast "
            + joined(ns, frame=frame)
            + " (by decide)"
        )
    if frame:
        out.append(
            "def frameBounds : List (ℕ × ℕ) :=\n  ["
            + ",".join(f"({n},{m})" for n, m in counts.items())
            + "]"
        )
    source = "frameBounds" if frame else "table43"
    out.append(
        f"theorem lower : ∀ q ∈ {source}, AtLeast q.1 q.2 := by\n"
        f"  intro q h\n  simp only [{source},List.mem_cons,List.not_mem_nil,or_false] at h\n"
        "  rcases h with "
        + "|".join("rfl" for _ in counts)
        + "\n"
        + "\n".join(f"  · exact atLeast{n}" for n in counts)
    )
    for n in counts:
        ns = [(label, e - b) for k, label, b, e, _, _ in summary if k == n]
        out.append(
            f"def sheets{n} : List ({shape}) := [\n"
            + ",\n".join(reference(label, m) for label, m in ns)
            + "]"
        )
    out.append(
        f"def orders : List (ℕ × List ({shape})) := [\n"
        + ",\n".join(f"  ({n},sheets{n})" for n in counts)
        + "]"
    )
    return "\n\n".join(out) + f"\n\nend Xu.Tiling.{namespace}\n"


def restore(packed, m):
    assert packed.bit_length() <= 16 * m
    return [(packed >> (16 * i)) & 65535 for i in range(m)]


def decode_source(directory, frame=False):
    counts = FRAME_COUNTS if frame else COUNTS
    folder, pattern = (
        ("RectangleTables", "FrameChecks*.lean")
        if frame
        else ("SquaredTables", "SquareChecks*.lean")
    )
    sheets = {}
    for path in sorted((directory / folder).glob(pattern)):
        text = path.read_text()
        for label, body in re.findall(
            r"def width(\d+_\d+) : ℕ := (.*?)\ntheorem block\1 :", text, flags=re.S
        ):
            assert label not in sheets
            sheets[label] = [int(x, 16) for x in re.findall(r"0x[0-9a-f]+", body)]
    for n, count in counts.items():
        last = -1
        length = 0
        for j, (start, stop) in enumerate(partition(n)):
            m = stop - start
            sheet = sheets.pop(f"{n}_{j}")
            assert len(sheet) == 3 * n + 1 + frame
            for w, *row in zip(*(restore(x, m) for x in sheet), strict=True):
                h = row.pop(0) if frame else w
                t = list(zip(*[iter(row)] * 3, strict=True))
                assert 0 < h < w < 16384 if frame else 0 < h == w < 4096
                assert (
                    all(0 < s <= h for x, y, s in t) and len({s for _, _, s in t}) == n
                )
                assert layout(w, h, (s for x, y, s in t)) == t
                value = rank(w, h, t)
                assert value > last
                last = value
                length += 1
                yield n, w, h, t
        assert length == count
    assert not sheets


def encoded(width, height, tiles):
    n = len(tiles)
    values = [width] + ([] if width == height else [height]) + [s for _, _, s in tiles]
    bits = 0
    if n in FRAME_COUNTS:
        bits = (width >> 12) + 4 * (height >> 12)
        for i, (_, _, side) in enumerate(tiles):
            assert side < 8192
            bits += (side >> 12) << (4 + i)
    extra = {17: 1, 18: 4}.get(n, 0)
    assert bits < (1 << (6 * extra))
    return "".join(CODES[(v // 64) % 64] + CODES[v % 64] for v in values) + "".join(
        CODES[(bits >> (6 * i)) % 64] for i in range(extra)
    )


def web_check(directory, page, frame=False):
    import json

    counts = FRAME_COUNTS if frame else COUNTS
    expected = json.loads(page.read_text())["frameCases" if frame else "squareCases"]
    assert [x["n"] for x in expected] == list(counts)
    chars = {n: [] for n in counts}
    for n, w, h, t in decode_source(directory, frame):
        chars[n].append(encoded(w, h, t))
    for row in expected:
        assert row["data"] == "".join(chars[row["n"]]), row["n"]


def main():
    import argparse
    import filecmp
    import tempfile

    args = argparse.ArgumentParser()
    task = args.add_mutually_exclusive_group(required=True)
    task.add_argument("--source", type=Path)
    task.add_argument("--catalog", type=Path)
    args.add_argument("--rectangles", action="store_true")
    options = args.parse_args()
    frame = options.rectangles
    digests = FRAME_DIGESTS if frame else DIGESTS
    folder, name = (
        ("RectangleTables", "FrameCounts.lean")
        if frame
        else ("SquaredTables", "PackedCounts.lean")
    )
    chapter = Path(__file__).resolve().parents[1] / "XuGraph/Chapter04"
    if options.catalog:
        web_check(chapter, options.catalog, frame)
        return
    with tempfile.TemporaryDirectory() as tmp:
        p = Path(tmp)
        for n, sha in digests.items():
            source = options.source / (f"o{n}spsr.txt" if frame else f"spsso{n}.txt")
            raw = source.read_bytes()
            assert hashlib.sha256(raw).hexdigest() == sha, source
            (p / f"{n}.txt").write_bytes(raw)
        dst = p / folder
        previous, summary = generate(p, dst, frame)
        assert (chapter / name).read_text() == bounds(previous, summary, frame)
        actual = chapter / folder
        assert {f.name for f in actual.glob("*.lean")} == {
            f.name for f in dst.glob("*.lean")
        }
        for f in dst.glob("*.lean"):
            assert filecmp.cmp(f, actual / f.name, shallow=False), f.name


if __name__ == "__main__":
    main()
