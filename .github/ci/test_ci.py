import unittest

from plan import selected
from verify import audit, TARGETS


class Scope(unittest.TestCase):
    def test_docs(self):
        self.assertEqual(selected(["README.md", "results/cyclic-pd-tiling/README.md"]), [])

    def test_proof_and_paper(self):
        self.assertEqual(selected(["lean/cyclic-pd-tiling/lean-toolchain",
                                   "results/weak-tiling-4-2/paper/weak-tiling.pdf"]),
                         ["cyclic-pd-tiling", "weak-tiling-4-2"])

    def test_full(self):
        for paths in (None, [".github/workflows/verify.yml"], ["lean/removed/Proof.lean"]):
            self.assertEqual(selected(paths), sorted(TARGETS))


class Axioms(unittest.TestCase):
    def test_valid(self):
        audit("'A' depends on axioms: [propext,\n Classical.choice, Quot.sound]", ["A"])
        audit("'B' does not depend on any axioms", ["B"])

    def test_missing(self):
        with self.assertRaises(ValueError):
            audit("Build completed successfully", ["A"])

    def test_unexpected(self):
        for ax in ["sorryAx", "unproved", "Lean.trustCompiler"]:
            with self.assertRaises(ValueError):
                audit(f"'A' depends on axioms: [propext, {ax}]", ["A"])


if __name__ == "__main__":
    unittest.main()
