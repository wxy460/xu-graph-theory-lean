import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from scripts import lean_batches


class BatchTests(unittest.TestCase):
    def test_coverage(self):
        table = lean_batches.groups()
        for name in ("CheckHeight", "Fourteen", "Fifteen", "Sixteen"):
            self.assertTrue(table[name])
        paths = [path for files in table.values() for path in files]
        self.assertEqual(len(paths), len(set(paths)))
        for count in (1, 7, 16):
            pieces = lean_batches.partition(paths, count)
            self.assertEqual(len(pieces), count)
            self.assertTrue(all(pieces))
            self.assertEqual(
                pieces, lean_batches.partition(list(reversed(paths)), count)
            )
            self.assertCountEqual(paths, [path for part in pieces for path in part])

    def test_common_imports(self):
        with tempfile.TemporaryDirectory() as directory:
            chapter = Path(directory) / "XuGraph/Chapter04"
            chapter.mkdir(parents=True)
            for name, source in {
                "EighteenAxis9p0003": "import XuGraph.Chapter04.EighteenTable",
                "EighteenInside0060": "import XuGraph.Chapter04.EighteenTable",
                "EighteenTable": "import XuGraph.Chapter04.AxisDiagonal",
                "AxisDiagonal": "",
                "EighteenAxis9Result": "import XuGraph.Chapter04.EighteenAxis9p0003",
            }.items():
                (chapter / (name + ".lean")).write_text(source + "\n")
            with patch.object(lean_batches, "CHAPTER", chapter):
                table = lean_batches.groups()
            self.assertEqual(list(table), ["Eighteen"])
            self.assertEqual(
                [x.name for x in table["Eighteen"]],
                ["EighteenAxis9p0003", "EighteenInside0060"],
            )
            with patch.object(lean_batches, "ROOT", Path(directory)):
                self.assertEqual(
                    lean_batches.imports(table["Eighteen"]),
                    {chapter / "EighteenTable", chapter / "AxisDiagonal"},
                )
