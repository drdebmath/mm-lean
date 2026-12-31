import tempfile
import unittest
from pathlib import Path

from build_reuse import audit


class ReuseTests(unittest.TestCase):
    def test_distinct_external_files(self):
        with tempfile.TemporaryDirectory() as d:
            source = Path(d) / 'dump'
            source.write_text('6 declarations\na\tA\ttheorem\ta\nb\tA\ttheorem\ta a\n'
                              'c\tB\ttheorem\ta d\nd\tB\ttheorem\ta\n'
                              'e\tC\tdef\ta\nf\tA\ttheorem\tb e external\n')
            files, data = audit(source)
            self.assertEqual(files, ['A', 'B'])
            self.assertEqual(data[0], ['a', 0, [], [1, 2, 3], 1])
            self.assertEqual(data[1], ['b', 0, [0], [4], 0])
            self.assertEqual(data[4], ['f', 0, [1], [], 0])
            source.write_text('1 declarations\n')
            with self.assertRaises(ValueError):
                audit(source)
