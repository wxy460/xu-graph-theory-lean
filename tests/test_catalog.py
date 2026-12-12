import copy
import unittest

from scripts.build import check_catalog, read_table, validate_evidence


class CatalogTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.sections = read_table("sections")
        cls.targets = read_table("targets")

    def test_structure(self):
        check_catalog(self.sections, self.targets)
        self.assertEqual(sum(s["section"].count(".") == 1 for s in self.sections), 41)

    def test_same_printed_number(self):
        self.assertEqual({r["kind"] for r in self.targets if r["number"] == "1.3.2"},
                         {"定理", "推论", "例", "习题"})
        for n in ("6.3.6", "6.3.7"):
            self.assertEqual({r["section"] for r in self.targets if r["number"] == n},
                             {"6.3", "6.4"})

    def test_duplicate_id(self):
        with self.assertRaisesRegex(ValueError, "duplicate"):
            check_catalog(self.sections, self.targets + [self.targets[0]])

    def test_wrong_page(self):
        rows = copy.deepcopy(self.targets)
        rows[0]["page"] = "330"
        with self.assertRaisesRegex(ValueError, "outside"):
            check_catalog(self.sections, rows)

    def test_proposition_is_not_proof(self):
        row = dict(id="test", state="proved", declarations="Xu.Foo")
        with self.assertRaisesRegex(ValueError, "no theorem"):
            validate_evidence([row], {"Xu.Foo": dict(kind="def", signature="Prop")})

    def test_unlinked_proof(self):
        rows = copy.deepcopy(self.targets)
        next(r for r in rows if r["state"] == "proved")["declarations"] = ""
        with self.assertRaisesRegex(ValueError, "inconsistent"):
            check_catalog(self.sections, rows)
