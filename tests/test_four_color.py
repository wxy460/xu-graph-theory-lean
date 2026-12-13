import csv
import hashlib
import os
from pathlib import Path
import re
import unittest

ROOT = Path(__file__).resolve().parents[1] / "vendor"
SOURCE = "20fa34599f5189dd569d96dd22f306c94ab1c446"
HEADER = b"-- Modified for Lean 4.29.0 and the matching Mathlib version by the XuGraph project."
CONFIGS = {f"FourColor/Reducibility/Cf{i:03d}.lean" for i in range(1, 634)}


def sha(data):
    return hashlib.sha256(data).hexdigest()


class VendoredProofTests(unittest.TestCase):
    def test_source_manifest(self):
        with (ROOT / "source.tsv").open(encoding="utf-8", newline="") as stream:
            rows = list(csv.DictReader(stream, delimiter="\t"))
        self.assertEqual(len(rows), 814)
        paths = {p.relative_to(ROOT).as_posix() for p in ROOT.rglob("*.lean")}
        self.assertEqual(paths, {row["local_path"] for row in rows})
        self.assertEqual(len(paths), len(rows))
        self.assertTrue(CONFIGS <= paths)
        self.assertEqual({p for p in paths if re.fullmatch(r"FourColor/Reducibility/Cf\d+\.lean", p)}, CONFIGS)
        self.assertIn(SOURCE, (ROOT / "README.md").read_text(encoding="utf-8"))
        for row in rows:
            name = row["local_path"]
            original = "Solution.lean" if name == "FourColor/MapTheorem.lean" else name
            self.assertEqual(original, row["upstream_path"])
            data = (ROOT / name).read_bytes()
            upstream = row["upstream_sha256"]
            self.assertRegex(upstream, r"^[0-9a-f]{64}$")
            self.assertEqual(sha(data), row["local_sha256"], name)
            if name in CONFIGS:
                self.assertEqual(sha(data), upstream, name)
            if sha(data) != upstream:
                self.assertTrue(data.startswith(HEADER), name)
            if "XUGRAPH_FOURCOLOR_SOURCE" in os.environ:
                src = Path(os.environ["XUGRAPH_FOURCOLOR_SOURCE"])
                self.assertEqual(sha((src / original).read_bytes()), upstream, original)

    def test_notices(self):
        files = {
            "LICENSE": "c71d239df91726fc519c6eb72d318ec65820627232b2f796219e87dcf35d0ab4",
            "LICENSES/CeCILL-B.txt": "e126bedf82d404a67d6ae237bb89f53ef273c356e58ba73cb5dfce7dc5c60eb7",
            "NOTICE": "bdd86deb14ea2bcbf84d7ca5b8a76c16eafafe17fe6ac18b0061fe0d9102a34a",
        }
        for path, expected in files.items():
            self.assertEqual(sha((ROOT / path).read_bytes()), expected, path)
        self.assertIn("Gonthier", (ROOT / "NOTICE").read_text(encoding="utf-8"))


if __name__ == "__main__":
    unittest.main()
