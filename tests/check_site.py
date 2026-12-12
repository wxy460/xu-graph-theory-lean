import itertools
import json
from pathlib import Path
import re
import unittest


SITE = Path(__file__).resolve().parents[1] / "_site"


class SiteTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.db = json.loads((SITE / "catalog.json").read_text())

    def test_pages_embed_export(self):
        html = (SITE / "targets.html").read_text()
        self.assertEqual((SITE / "index.html").read_text(), html)
        raw = re.search(r'<script type="application/json" id="data">(.*?)</script>', html, re.S)
        self.assertEqual(json.loads(raw.group(1)), self.db)
        self.assertIn("connect-src 'none'", html)

    def test_pdf_navigation(self):
        by_id = {r["id"]: r for r in self.db["targets"]}
        self.assertEqual(int(by_id["ex-1.1.3"]["page"]) + self.db["pdfOffset"], 19)

    def test_petersen_bijections(self):
        reference = {frozenset((i, j)) for i in range(5)
                     for i, j in [(i, (i+1)%5), (i+5, 5+(i+2)%5), (i, i+5)]}
        self.assertEqual(len(self.db["views"]), 8)
        for view in self.db["views"]:
            nodes = view["nodes"]
            self.assertCountEqual(nodes, range(10))
            self.assertCountEqual([frozenset((nodes[x], nodes[y])) for x,y in view["edges"]],
                                  reference)
        self.assertEqual(self.db["views"][2]["nodes"], list(range(10)))

    def test_five_graphs(self):
        words = {"".join(t) for t in itertools.product("01", repeat=3)}
        kwords = {a+b+c for a,b,c in itertools.product("012", repeat=3) if a != b and b != c}
        digits = set("01234567")
        shift = lambda x, y: x[1:] == y[:2]
        specs = {
            "B": (words, True, shift),
            "K": (kwords, True, shift),
            "Q": (words, False, lambda x, y: sum(i != j for i, j in zip(x, y)) == 1),
            "D": (digits, True, lambda i, j: (int(j) - int(i)) % 8 in (1, 2)),
            "G": (digits, False, lambda i, j: abs(int(j) - int(i)) % 8 in (1, 4)),
        }
        self.assertEqual([g["name"] for g in self.db["drawings"]], list(specs))
        for graph in self.db["drawings"]:
            vertices, directed, adjacent = specs[graph["name"]]
            self.assertEqual(graph["directed"], directed)
            self.assertCountEqual(vertices, graph["vertices"])
            self.assertCountEqual([[x, y] for x in vertices for y in vertices if adjacent(x, y)],
                                  graph["edges"])


if __name__ == "__main__":
    unittest.main()
