import unittest

import check_reachable


class ReachabilityTest(unittest.TestCase):
    def test_every_module_reachable_or_allowlisted(self):
        self.assertEqual(check_reachable.problems(), [])


if __name__ == "__main__":
    unittest.main()
