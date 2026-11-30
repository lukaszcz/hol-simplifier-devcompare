"""Tests for devcompare's allowed theory additions: python3 -m unittest"""

import unittest
from pathlib import Path

from devcompare import classify_dump

KEY = "src/marker/marker"
DATA = Path(__file__).resolve().parent / "testdata"
# marker's dump lines on develop (A) and on #2236 (B), from a real run
A = (DATA / "marker-A.dump").read_text().splitlines()
B = (DATA / "marker-B.dump").read_text().splitlines()
SPLIT_CONST = "CONST marker Split min$fun(min$bool,min$bool)"


def differs(la, lb, key=KEY):
    return classify_dump(key, la, lb) == "differing"


class AllowedAdditions(unittest.TestCase):
    def test_real_split_and_excludex_additions_are_allowed(self):
        self.assertEqual(len(B) - len(A), 6)
        self.assertEqual(classify_dump(KEY, A, B), "allowed")

    def test_identical_dumps_are_same(self):
        self.assertEqual(classify_dump(KEY, A, list(A)), "same")

    def test_duplicated_allowed_line_differs(self):
        self.assertTrue(differs(A, B + [SPLIT_CONST]))

    def test_another_addition_differs(self):
        self.assertTrue(differs(A, B + ["CONST marker Other min$bool"]))

    def test_allowed_lines_in_another_theory_differ(self):
        self.assertTrue(differs(A, B, key="src/bool/bool"))

    def test_changed_allowed_line_differs(self):
        lb = [l.replace("Split min$fun(min$bool,min$bool)",
                        "Split min$fun('a,min$bool)") for l in B]
        self.assertTrue(differs(A, lb))

    def test_changed_existing_entry_differs(self):
        lb = [l.replace("C(bool$T:min$bool)", "C(bool$F:min$bool)")
              if l.startswith("THM marker definition Exclude_def") else l
              for l in B]
        self.assertTrue(differs(A, lb))

    def test_removed_existing_entry_differs(self):
        lb = [l for l in B if not l.startswith("CONST marker hide ")]
        self.assertTrue(differs(A, lb))

    def test_reordered_set_records_differ(self):
        sets = [i for i, l in enumerate(B) if l.startswith("SET ")]
        lb = list(B)
        lb[sets[0]], lb[sets[1]] = lb[sets[1]], lb[sets[0]]
        self.assertTrue(differs(A, lb))

    def test_removing_an_allowed_line_a_has_differs(self):
        self.assertTrue(differs(B, [l for l in B if l != SPLIT_CONST]))


if __name__ == "__main__":
    unittest.main()
