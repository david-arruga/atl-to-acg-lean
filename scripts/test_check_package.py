"""Packaging regressions. These tests are not Lean proof checks."""
import copy
import json
from pathlib import Path
import tempfile
import unittest
from check_package import check_package, check_sources, check_dependencies

ROOT = Path(__file__).resolve().parents[1]
RECORD = json.loads((ROOT / 'provenance/source-manifest.json').read_text())


class PackageTests(unittest.TestCase):
    def test_complete_source_package(self):
        self.assertEqual(check_package(ROOT)['status'], 'PACKAGE_CHECKED_NOT_LEAN_CHECKED')

    def test_wrong_digest_rejected(self):
        record = copy.deepcopy(RECORD)
        record['files'][next(iter(record['files']))] = '0' * 64
        with self.assertRaisesRegex(ValueError, 'changed verification input'):
            check_sources(ROOT, record)

    def test_extra_lean_file_rejected(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / 'Lean').mkdir()
            (root / 'Lean/Extra.lean').write_text('')
            with self.assertRaisesRegex(ValueError, 'inventory mismatch'):
                check_sources(root, {'files': {}, 'source_roots': ['Lean']})

    def test_escape_rejected(self):
        with self.assertRaisesRegex(ValueError, 'escapes'):
            check_sources(ROOT, {'files': {'../outside.lean': ''}, 'source_roots': []})

    def test_dependency_change_rejected(self):
        record = copy.deepcopy(RECORD)
        record['public_dependencies']['mathlib']['rev'] = '0' * 40
        with self.assertRaisesRegex(ValueError, 'exact revisions changed'):
            check_dependencies(ROOT, record)


if __name__ == '__main__':
    unittest.main()
