"""Regression tests for the evidence-log checker, not mathematical proofs."""
import unittest
from verify_claims import inspect_axioms


class AxiomParserTests(unittest.TestCase):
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
