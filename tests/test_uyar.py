import hashlib
import os
from pathlib import Path
import unittest
import zipfile


ROOT = Path(__file__).resolve().parents[1] / "XuGraph" / "Chapter06" / "Uyar"
ARCHIVE = "ebef266d5a9a837b2e897370c339c4564f8b63b2988b8acca8f1ad3cb33ddc01"
LICENSE = "c71d239df91726fc519c6eb72d318ec65820627232b2f796219e87dcf35d0ab4"


def digest(data):
    return hashlib.sha256(data).hexdigest()


class UyarTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.files = [line.split("\t") for line in (ROOT / "source.tsv").read_text().splitlines()]

    def test_imported_proof(self):
        self.assertEqual(len(self.files), 6)
        self.assertEqual([f[0] for f in self.files], sorted(p.name for p in ROOT.glob("*.lean")))
        self.assertEqual(digest((ROOT / "LICENSE").read_bytes()), LICENSE)
        for name, original, adapted in self.files:
            with self.subTest(name=name):
                self.assertRegex(original, r"^[a-f0-9]{64}$")
                body = (ROOT / name).read_bytes()
                self.assertTrue(body.startswith(
                    b"-- Adapted from Ali Uyar, doi:10.5281/zenodo.25112355, under Apache-2.0.\n"
                    b"-- Modified by the XuGraph project for Lean 4.29.0, with new imports and namespaces.\n"))
                self.assertEqual(digest(body), adapted)

    @unittest.skipUnless(os.environ.get("XUGRAPH_UYAR_ARCHIVE"), "XUGRAPH_UYAR_ARCHIVE")
    def test_source(self):
        archive = Path(os.environ["XUGRAPH_UYAR_ARCHIVE"])
        self.assertEqual(digest(archive.read_bytes()), ARCHIVE)
        with zipfile.ZipFile(archive) as source:
            self.assertEqual(digest(source.read("lean/LICENSE")), LICENSE)
            for name, original, _ in self.files:
                with self.subTest(name=name):
                    self.assertEqual(digest(source.read("lean/TotalColoring/" + name)), original)


if __name__ == "__main__":
    unittest.main()
