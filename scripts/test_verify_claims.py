"""Regression tests for the evidence-log checker, not mathematical proofs."""
import unittest
from verify_claims import compare_dependencies, inspect_axioms


class AxiomParserTests(unittest.TestCase):
    def test_graph_detects_omitted_dependency(self):
        omitted = compare_dependencies({"T": []}, {"T": ["Classical.choice"]})
        self.assertEqual(omitted, ["T"])

    def test_graph_rejects_unreported_axiom(self):
        with self.assertRaisesRegex(ValueError, "Unapproved graph"):
            compare_dependencies({"T": []}, {"T": ["Project.assumeCorrect"]})

    def test_missing_graph_result(self):
        with self.assertRaisesRegex(ValueError, "coverage"):
            compare_dependencies({"T": []}, {})

    def test_incomplete_graph(self):
        with self.assertRaisesRegex(ValueError, "omits reported"):
            compare_dependencies({"T": ["propext"]}, {"T": []})

    def test_multiline_and_no_axioms(self):
        log = "info: x: 'A' depends on axioms: [propext,\n Classical.choice, Quot.sound]\n'B' does not depend on any axioms\n"
        self.assertEqual(set(inspect_axioms(log, ('A', 'B'))), {'A', 'B'})

    def test_missing(self):
        with self.assertRaises(ValueError):
            inspect_axioms('', ('A',))

    def test_sorry(self):
        with self.assertRaises(ValueError):
            inspect_axioms("'A' depends on axioms: [propext, sorryAx]", ('A',))

    def test_custom_axiom(self):
        with self.assertRaises(ValueError):
            inspect_axioms("'A' depends on axioms: [Project.assumeCorrect]", ('A',))

    def test_duplicate(self):
        with self.assertRaises(ValueError):
            inspect_axioms("'A' depends on axioms: []\n'A' depends on axioms: []", ('A',))

    def test_unexpected_declaration(self):
        with self.assertRaises(ValueError):
            inspect_axioms("'A' depends on axioms: []\n'B' depends on axioms: []", ('A',))

    def test_truncated(self):
        with self.assertRaises(ValueError):
            inspect_axioms("'A' depends on axioms: [propext,", ('A',))

    def test_native_axiom(self):
        with self.assertRaises(ValueError):
            inspect_axioms("'A' depends on axioms: [Lean.ofReduceBool]", ('A',))


if __name__ == '__main__':
    unittest.main()
