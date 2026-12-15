import argparse
import json
import os
import re
import shutil
import subprocess
from collections import defaultdict
from pathlib import Path

ROOT = Path(".")
CHAPTER = ROOT / "XuGraph/Chapter04"
BUILD = Path(".lake/build")
TASK = re.compile(
    r"(CheckHeight|Fourteen|Fifteen|Sixteen|Seventeen|Eighteen)(?:\d+x\d+p\d+|Axis\d+p\d+|Inside\d+)"
)
IMPORT = re.compile(r"^import (XuGraph[.\w]+)", re.MULTILINE)


def groups():
    files = defaultdict(list)
    for path in sorted(CHAPTER.glob("*.lean")):
        match = TASK.fullmatch(path.stem)
        if match:
            files[match[1]].append(path.with_suffix(""))
    return files


def imports(paths):
    todo = list(paths)
    seen = set(paths)
    while todo:
        path = todo.pop()
        for header in IMPORT.findall(path.with_suffix(".lean").read_text()):
            src = ROOT / Path(*header.split("."))
            if src not in seen:
                seen.add(src)
                todo.append(src)
    return seen.difference(paths)


def lake(paths, probe=False):
    targets = [".".join(path.parts) for path in sorted(paths)]
    flags = ["--no-build"] if probe else []
    result = subprocess.run(["lake", *flags, "build", *targets], check=not probe)
    return result.returncode == 0


def stage(paths, out):
    for path in sorted(paths):
        for root, suffixes in [
            ("lib/lean", [".olean", ".olean.hash", ".ilean", ".ilean.hash", ".trace"]),
            ("ir", [".c", ".c.hash"]),
        ]:
            for ext in suffixes:
                rel = (Path(root) / path).with_suffix(ext)
                (out / rel).parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(BUILD / rel, out / rel)


def partition(paths, count):
    if not 1 <= count <= len(paths):
        raise ValueError(count)
    pieces = [[] for _ in range(count)]
    sizes = [0] * count
    for path in sorted(
        paths, key=lambda p: (-p.with_suffix(".lean").stat().st_size, p)
    ):
        i = sizes.index(min(sizes))
        pieces[i].append(path)
        sizes[i] += path.with_suffix(".lean").stat().st_size + 12000
    return pieces


def prepare(out):
    table = groups()
    pending = []
    for name, files in table.items():
        if not all(
            (BUILD / "lib/lean" / path).with_suffix(".trace").is_file()
            for path in files
        ) or not lake(files, probe=True):
            pending.append(name)
    paths = [path for name in pending for path in table[name]]
    count = min(16, (len(paths) + 39) // 40)
    if paths:
        prereqs = imports(paths)
        lake(prereqs)
        stage(prereqs, out)
    with Path(os.environ["GITHUB_OUTPUT"]).open("a") as stream:
        print(f"count={count}", file=stream)
        print("keys=" + ",".join(pending), file=stream)
        print("ranks=" + json.dumps(list(range(count))), file=stream)


def batch(out, selected, count, index):
    table = groups()
    paths = [path for key in selected.split(",") for path in table[key]]
    jobs = partition(paths, count)[index]
    lake(jobs)
    stage(jobs, out)


def main():
    args = argparse.ArgumentParser()
    args.add_argument("out", type=Path)
    args.add_argument("--keys")
    args.add_argument("--count", type=int)
    args.add_argument("--index", type=int)
    opts = args.parse_args()
    if opts.keys:
        batch(opts.out, opts.keys, opts.count, opts.index)
    else:
        prepare(opts.out)


if __name__ == "__main__":
    main()
