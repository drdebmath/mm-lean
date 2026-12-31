#!/usr/bin/env python3
"""Tests of the bound parser of `scripts/formalize.py` (the audit of the dropped bounds,
6 Nov 2026, `proof/generator-dropped-bounds-2026-11-06.md`).  Nothing is written."""
import os
import sys
import tempfile
import subprocess
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import formalize as F  # noqa: E402


class BoundParserTests(unittest.TestCase):
    def test_rendezvous_label_parameters_are_opt_in(self):
        # the logarithm of a label is its length, `⌊log₂ λ⌋ + 1` (10 Nov 2026)
        self.assertEqual(F.rendezvous_label_expr(r"\log \lambda"), "(Nat.log2 (M.minLabel w) + 1)")
        self.assertEqual(F.rendezvous_label_expr(r"\log L"), "(Nat.log2 (M.labelSpace w) + 1)")
        self.assertIsNone(F.size_expr(r"\log \lambda"))
        self.assertIsNone(F.size_expr(r"\log L"))

    def test_exclusive_ring_upper_guards(self):
        root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
        with tempfile.TemporaryDirectory() as tmp:
            subprocess.run([sys.executable, os.path.join(root, "scripts/formalize.py"),
                            "--out", tmp], check=True, capture_output=True)
            # the claims are one file per family (12 Nov 2026)
            fam = os.path.join(tmp, "Claims")
            text = "\n".join(open(os.path.join(r, g), encoding="utf-8").read()
                              for r, _d, fs in sorted(os.walk(fam)) for g in sorted(fs)
                              if g.endswith(".lean"))
        for ref, index in (("Blin2010Exclusive", 0), ("Berard2016Formal", 1)):
            name = f"def obligation_{ref}_ring_exclusive_perpetual_{index} "
            body = text.split(name, 1)[1].split("\n\n", 1)[0]
            self.assertIn("ClaimTOn M (fun w => 10 ≤ M.size w ∧ ¬ 3 ∣ M.size w)", body)

    def read(self, text, kind="result"):
        return F.bound_of(text, kind)

    def test_product_before_a_bracket(self):
        self.assertEqual(self.read(r"O(n\log^2 n)"),
                         ("bigO", "(M.size w * (Nat.log2 (M.size w) ^ 2))"))
        self.assertEqual(self.read(r"O((m-n+1)\,n + n\log^2 n)")[0], "bigO")
        self.assertEqual(self.read(r"2(m-n+1)"),
                         ("atMost", "(2 * ((M.edges w - M.size w) + 1))"))

    def test_escaped_braces(self):
        self.assertEqual(self.read(r"O(\max\{n\log^2 n,m\})"),
                         ("bigO", "(max ((M.size w * (Nat.log2 (M.size w) ^ 2))) (M.edges w))"))
        self.assertEqual(self.read(r"O(\log n\cdot\min\{\Delta,\log n\})")[0], "bigO")

    def test_log_of_min(self):
        self.assertEqual(self.read(r"O(k\log\min(k,\Delta))"),
                         ("bigO", "(M.team w * Nat.log2 ((min (M.team w) (M.degree w))))"))

    def test_half_integer_power_and_decimal_coefficient(self):
        self.assertEqual(self.read(r"O(n^{1.5})"), ("bigO", "Nat.sqrt ((M.size w ^ 3))"))
        self.assertEqual(self.read(r"3.75n-2"),
                         ("atMost", "(((375 * M.size w) / 100) - 2)"))

    def test_soft_o_is_not_an_o_bound(self):
        self.assertEqual(self.read(r"\tilde O(n^9)")[0], "none")
        self.assertEqual(F.poly_of(r"\tilde O(n^9)"),
                         "(M.size w ^ 9) * (Nat.log2 (M.size w) + 1) ^ p")

    def test_polynomial_of_unstated_degree(self):
        self.assertEqual(F.poly_of(r"\text{poly}(n)"), "(M.size w + 1) ^ p")
        self.assertEqual(F.poly_of(r"\mathrm{poly}(n)"), "(M.size w + 1) ^ p")
        self.assertEqual(F.poly_of(r"n^{O(1)}"), "(M.size w + 1) ^ p")
        self.assertEqual(F.poly_of(r"\text{poly}(n, m)"), "(M.size w + M.edges w + 1) ^ p")
        # a parameter the model does not have is still not read
        self.assertIsNone(F.poly_of(r"\text{poly}(n,\log\lambda)"))

    def test_unsupported_quantities_stay_unread(self):
        for text in (r"O(D^2)", r"O(kD)", r"O(\phi k^2)", r"O(\log L)", r"O(f\cdot\min(m, k\Delta))"):
            with self.subTest(text=text):
                self.assertEqual(self.read(text)[0], "none")

    def test_constant_folding(self):
        self.assertEqual(F.size_expr("3(1)+2"), "5")
        self.assertEqual(F.size_expr("2n+1"), "((2 * M.size w) + 1)")

    def test_fault_budget(self):
        prob = {"id": "exploration-luminous"}
        v = {"id": "ring-fsync-perpetual-crash", "assumptions": {"faults": "crash"}}
        r, note = F.at_fault_budget(prob, v, {"agents": "f+2", "colours": "3f+2"})
        self.assertEqual((r["agents"], r["colours"]), ("(1)+2", "3(1)+2"))
        self.assertIsNotNone(note)
        self.assertEqual(F.bound_of(r["colours"], "result"), ("atMost", "5"))
        with self.assertRaises(SystemExit):
            F.at_fault_budget(prob, dict(v, assumptions={"faults": "byzantine"}), {"agents": "f+2"})
        # a variant without a reviewed budget is unchanged
        same, none = F.at_fault_budget({"id": "dispersion"}, v, {"time": "O(f)"})
        self.assertEqual((same, none), ({"time": "O(f)"}, None))

    def test_closed_form_with_its_approximation(self):
        self.assertEqual(F.real_bound_of(r"1+4\pi/3+\sqrt3 \approx 6.921", "result"),
                         ("atMost", "((1 + ((4 * Real.pi) / 3)) + Real.sqrt (3))", False))
        # an approximation alone is still rounded in the safe direction
        self.assertEqual(F.real_bound_of(r"\approx 6.921", "lower"),
                         ("atLeast", "((6920 : ℝ) / 1000)", True))


class RendezvousLabelTests(unittest.TestCase):
    """`λ`, `L` and `d` are read only in the reviewed synchronous rendezvous variants
    (`RENDEZVOUS_LABEL_VARIANTS`, 10 Nov 2026)."""

    def tearDown(self):
        F._RENDEZVOUS_LABEL_ON[0] = False
        F._RENDEZVOUS_LABEL_REASON[0] = None

    def scope(self, variant, assumptions):
        F.rendezvous_label_scope({"id": "rendezvous"}, {"id": variant, "assumptions": assumptions})

    def test_read_in_a_reviewed_variant(self):
        self.scope("labelled-rings-simultaneous", {"ids": "unique", "timing": "sync"})
        self.assertEqual(F.bound_of(r"O(d\log \lambda)", "result"),
                         ("bigO", "(M.startDistance w * (Nat.log2 (M.minLabel w) + 1))"))
        self.assertEqual(F.bound_of(r"O(\log^3 \lambda+n^{15}\log^{12}n)", "result"),
                         ("bigO", "(((Nat.log2 (M.minLabel w) + 1) ^ 3) + "
                                  "((M.size w ^ 15) * (Nat.log2 (M.size w) ^ 12)))"))
        # a fractional power of a logarithm is not read
        self.assertEqual(F.bound_of(r"O(n\log^{5/2} n)", "result")[0], "none")

    def test_lower_bounds_take_the_growth_clause(self):
        self.scope("labelled", {"ids": "unique", "timing": "sync"})
        notes = []
        self.assertEqual(F.label_growth("NeedsOmegaTime M (fun w => (Nat.log2 (M.minLabel w) + 1))",
                                        notes),
                         "NeedsOmegaTimeT M (fun w => (Nat.log2 (M.minLabel w) + 1))")
        self.assertTrue(notes)
        # a bound in the size only keeps its shape
        self.assertEqual(F.label_growth("NeedsOmegaTime M (fun w => (M.size w ^ 2))", []),
                         "NeedsOmegaTime M (fun w => (M.size w ^ 2))")

    def test_reviewed_lower_bounds_not_stated(self):
        # hub task 64: the reviewed reason is added, and a changed record stops the generator
        prob, v = {"id": "pattern-sequences"}, {"id": "dancing-sequential"}
        raw = F.LOWER_NOT_STATED[("pattern-sequences", "dancing-sequential", 0)]["survey"]
        notes = []
        F.lower_not_stated_note(prob, v, 0, raw, notes)
        self.assertTrue(notes and notes[0].startswith("-- Not stated (reviewed lower bound"))
        with self.assertRaises(SystemExit):
            F.lower_not_stated_note(prob, v, 0, raw + " ", [])
        other = []
        F.lower_not_stated_note(prob, {"id": "ssync-chirality"}, 0, raw, other)
        self.assertEqual(other, [])

    def test_not_stated_variants_and_other_families(self):
        self.scope("async", {"ids": "unique"})
        self.assertFalse(F._RENDEZVOUS_LABEL_ON[0])
        self.assertEqual(F.bound_of(r"O(d\log \lambda)", "result")[0], "none")
        notes = []
        F.label_not_stated_note(r"time \text{poly}(n,\log \lambda)", notes)
        self.assertTrue(any("RENDEZVOUS_LABEL_NOT_STATED" in n for n in notes))
        F.rendezvous_label_scope({"id": "gathering-graphs"},
                                 {"id": "labelled", "assumptions": {"ids": "unique"}})
        self.assertFalse(F._RENDEZVOUS_LABEL_ON[0])
        # outside the scope a power of a logarithm other than 2 is not read
        self.assertEqual(F.bound_of(r"O(n\log^3 n)", "result")[0], "none")

    def test_an_unreviewed_variant_stops_the_generator(self):
        with self.assertRaises(SystemExit):
            self.scope("labelled-new", {"ids": "unique", "timing": "sync"})



class ResultNotStatedTests(unittest.TestCase):
    """Rows withdrawn by review (`RESULT_NOT_STATED`, hub task 131, 17 Nov 2026): the row is a
    comment block with the reviewed reason, never a declaration; a changed survey record and an
    entry that matches no record stop the generator."""

    KEY = ("alignment-amoebots", "stochastic", "result", 0)
    PROB = {"id": "alignment-amoebots"}
    VARIANT = {"id": "stochastic", "title": "Markov chain, sequential",
               "assumptions": {"algorithm": "randomized", "memory": "constant",
                               "scheduler": "sequential"}}

    def record(self):
        import json
        return json.loads(F.RESULT_NOT_STATED[self.KEY]["survey"])

    def test_withdrawn_result_is_a_comment(self):
        out = []
        self.assertIsNone(F.emit_result(self.PROB, self.VARIANT, self.record(), 0, out))
        self.assertIn(self.KEY, F.RESULT_NOT_STATED_USED)
        self.assertTrue(out and all(l.startswith("--") or l == "" for l in out))
        self.assertTrue(any(l.startswith("-- Not stated (reviewed result, hub task 131)")
                            for l in out))
        self.assertFalse(any("def obligation_" in l for l in out))

    def test_changed_record_stops_the_generator(self):
        r = dict(self.record(), note="changed")
        with self.assertRaises(SystemExit) as cm:
            F.emit_result(self.PROB, self.VARIANT, r, 0, [])
        self.assertIn("RESULT_NOT_STATED", str(cm.exception))

    def test_other_rows_are_untouched(self):
        # another index of the same variant is not in the table: a declaration is emitted
        out = []
        self.assertIsNotNone(F.emit_result(self.PROB, self.VARIANT, self.record(), 1, out))
        self.assertTrue(any(l.startswith("def obligation_") for l in out))

    def test_lower_and_optimality_kinds(self):
        lb = {"ref": "X", "measure": "agents", "bound": "2", "bottleneck": "b", "note": "n"}
        opt = {"status": "tight", "note": "Exactly two."}
        keys = [("t131-test", "v", "lower", 0), ("t131-test", "v", "optimality", "agents")]
        F.RESULT_NOT_STATED[keys[0]] = {"survey": F.survey_record_text(lb), "reason": ["Not stated: test."]}
        F.RESULT_NOT_STATED[keys[1]] = {"survey": F.survey_record_text(opt), "reason": ["Not stated: test."]}
        try:
            prob, v = {"id": "t131-test"}, {"id": "v", "title": "v"}
            out = []
            self.assertIsNone(F.emit_lower_bound(prob, v, lb, 0, out))
            self.assertIsNone(F.emit_optimality(prob, v, "agents", opt, out))
            self.assertFalse(any(l.startswith("def ") for l in out))
            self.assertEqual(sum(l == "-- Not stated: test." for l in out), 2)
            with self.assertRaises(SystemExit):
                F.emit_lower_bound(prob, v, dict(lb, bound="3"), 0, [])
            with self.assertRaises(SystemExit):
                F.emit_optimality(prob, v, "agents", dict(opt, note="Exactly three."), [])
        finally:
            for k in keys:
                F.RESULT_NOT_STATED.pop(k, None)
                F.RESULT_NOT_STATED_USED.discard(k)

    def test_unknown_kind_stops_the_generator(self):
        with self.assertRaises(SystemExit):
            F.result_not_stated(self.PROB, self.VARIANT, "upper", 0, {}, [], "text")

    def test_unused_entry_stops_the_generator(self):
        root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
        code = ("import sys; sys.path.insert(0, %r); import formalize as F; "
                "F.RESULT_NOT_STATED[('no-such-family', 'v', 'result', 0)] = "
                "{'survey': '{}', 'reason': ['x']}; "
                "sys.argv = ['formalize.py', '--out', sys.argv[1]]; F.main()"
                % os.path.join(root, "scripts"))
        with tempfile.TemporaryDirectory() as tmp:
            res = subprocess.run([sys.executable, "-c", code, tmp], cwd=os.path.join(root, "scripts"),
                                 capture_output=True, text=True)
        self.assertNotEqual(res.returncode, 0)
        self.assertIn("RESULT_NOT_STATED: entries that match no record", res.stderr)


class KnownBoundTests(unittest.TestCase):
    """`N` is `Model.knownBound`, read only while a result of `KNOWN_BOUND_RESULTS` is emitted
    (10 Nov 2026, the dynamic ring of [DiLuna2020Dynamic])."""

    PROB = {"id": "dynamic-exploration"}
    VARIANT = {"id": "ring", "assumptions": {"dynamics": "1-interval", "direction": "undirected",
                                             "timing": "sync", "topology": "ring"}}
    RESULT = {"ref": "DiLuna2020Dynamic", "agents": "2", "time": "3N-6",
              "assumes": ["a known bound $N \\ge n$"]}

    def tearDown(self):
        F._KNOWN_BOUND_ON[0] = False
        F._KNOWN_BOUND_REASON[0] = None
        F.KNOWN_BOUND_USED.clear()

    def test_not_read_outside_the_scope(self):
        self.assertEqual(F.bound_of("3N-6", "result")[0], "none")
        self.assertNotIn("N", F.params())

    def test_read_in_the_reviewed_result(self):
        F.known_bound_scope(self.PROB, self.VARIANT, self.RESULT, 0, "time")
        self.assertTrue(F._KNOWN_BOUND_ON[0])
        self.assertEqual(F.bound_of("3N-6", "result"),
                         ("atMost", "((3 * M.knownBound w) - 6)"))

    def test_other_results_of_the_variant_are_not_in_scope(self):
        for j, ref in ((1, "Mandal2023Live"), (2, "Das2022Landmark"), (1, "DiLuna2020Dynamic")):
            with self.subTest(ref=ref):
                F.known_bound_scope(self.PROB, self.VARIANT, dict(self.RESULT, ref=ref), j, "time")
                self.assertFalse(F._KNOWN_BOUND_ON[0])
                self.assertEqual(F.bound_of("3N-6", "result")[0], "none")

    def test_emit_result_restores_the_scope(self):
        out = []
        F.emit_result(self.PROB, self.VARIANT, self.RESULT, 0, out)
        text = "\n".join(out)
        self.assertIn("(Bound.atMost (fun w => ((3 * M.knownBound w) - 6)))", text)
        self.assertIn("KNOWN_BOUND_RESULTS", text)
        self.assertFalse(F._KNOWN_BOUND_ON[0])
        self.assertEqual(F.bound_of("3N-6", "result")[0], "none")

    def test_reviewed_conditions_stop_the_generator(self):
        with self.assertRaises(SystemExit):
            F.known_bound_scope(self.PROB, self.VARIANT, dict(self.RESULT, assumes=[]), 0, "time")
        ssync = dict(self.VARIANT, assumptions=dict(self.VARIANT["assumptions"], timing="ssync"))
        with self.assertRaises(SystemExit):
            F.known_bound_scope(self.PROB, ssync, self.RESULT, 0, "time")
        with self.assertRaises(SystemExit):
            F.known_bound_scope(self.PROB, self.VARIANT, self.RESULT, 0, "moves")
        saved = F.KNOWN_BOUND_MODELS
        try:
            F.KNOWN_BOUND_MODELS = ()
            with self.assertRaises(SystemExit):
                F.known_bound_scope(self.PROB, self.VARIANT, self.RESULT, 0, "time")
        finally:
            F.KNOWN_BOUND_MODELS = saved


class DiameterTests(unittest.TestCase):
    """`D` is `Model.diameter`, read only in the reviewed static, undirected graph variants
    (`DIAMETER_VARIANTS`, 6 Nov 2026)."""

    def tearDown(self):
        F._DIAMETER_ON[0] = False

    def scope(self, family, variant, assumptions):
        F.diameter_scope({"id": family}, {"id": variant, "assumptions": assumptions})

    def test_not_read_outside_the_reviewed_variants(self):
        self.scope("dispersion", "directed", {"dynamics": "static", "direction": "directed"})
        self.assertEqual(F.bound_of(r"O(kD)", "result")[0], "none")

    def test_bidirected_variant_reads_D_in_results_only(self):
        """12 Nov 2026: `directed-hop` is assembled bidirected (`DIAMETER_BIDIRECTED`); its results
        read `D`, its lower bounds do not (their hard digraphs are not assembled)."""
        self.scope("dispersion", "directed-hop", {"dynamics": "static", "direction": "directed"})
        self.assertEqual(F.bound_of(r"O(kD)", "result"), ("bigO", "(M.team w * M.diameter w)"))
        self.assertIn(("dispersion", "directed-hop"), F.DIAMETER_BIDIRECTED)

    def test_read_in_a_reviewed_variant(self):
        self.scope("broadcast-agents", "static", {"dynamics": "static", "direction": "undirected"})
        self.assertEqual(F.bound_of(r"O(D)", "result"), ("bigO", "M.diameter w"))
        self.assertEqual(F.bound_of(r"O(D\log\Delta)", "result"),
                         ("bigO", "(M.diameter w * Nat.log2 (M.degree w))"))
        self.assertEqual(F.bound_of(r"\Omega(D^2)", "lower"), ("omega", "(M.diameter w ^ 2)"))
        self.assertEqual(F.bound_of(r"O(\Delta^D)", "result"),
                         ("bigO", "(M.degree w ^ M.diameter w)"))
        # `\Delta` is not split into `D` and the rest
        self.assertEqual(F.bound_of(r"O(n\Delta)", "result"),
                         ("bigO", "(M.size w * M.degree w)"))

    def test_a_dynamic_variant_is_refused(self):
        with self.assertRaises(SystemExit):
            self.scope("broadcast-agents", "static",
                       {"dynamics": "1-interval", "direction": "undirected"})



class RealParamTests(unittest.TestCase):
    """The bounds in the real parameters (G7, 11 Nov 2026, `proof/g7-real-parameters.md`)."""

    MT = F.REAL_PARAM_VARIANTS[("moving-target-search", "line-one-away-full")]
    EV = F.REAL_PARAM_VARIANTS[("evacuation", "disk-search-crash")]
    U = "(M.realParam .targetSpeed w)"

    def test_fraction_in_u(self):
        rp = F.real_param_bound(r"\frac{3-u}{1-u}", self.MT, ("result", 0), "result")
        self.assertEqual(rp["f"], "(((3 : ℝ) - %s) / ((1 : ℝ) - %s))" % (self.U, self.U))
        self.assertEqual(rp["D"], "True")
        self.assertFalse(rp["C"])

    def test_piecewise(self):
        rp = F.real_param_bound(r"\frac{3+u}{1+u}\ (u \le 1),\ 1+\frac{1}{u}\ (u \ge 1)",
                                self.MT, ("result", 0), "result")
        self.assertTrue(rp["f"].startswith("if %s ≤ (1 : ℝ) then" % self.U))
        self.assertIn("∨", rp["D"])

    def test_decimal_constant_is_exact(self):
        rp = F.real_param_bound(r"56.18\,(1-u)^{-4}", self.MT, ("result", 0), "result")
        self.assertIn("((5618 : ℝ) / 100)", rp["f"])

    def test_o_term_and_inline_definition(self):
        rp = F.real_param_bound(r"1+O(M^{10/3}\log M),\ M = \tfrac{1}{1-u}", self.MT,
                                ("result", 0), "result")
        self.assertTrue(rp["C"])
        self.assertIn("C * max 1", rp["f"])

    def test_log_without_base_outside_o_stops(self):
        with self.assertRaises(F.RealParamError):
            F.real_param_bound(r"1+\log\frac{1}{1-u}", self.MT, ("result", 0), "result")

    def test_unknown_name_stops(self):
        with self.assertRaises(F.RealParamError):
            F.real_param_bound(r"1+\frac{2}{\sigma}", self.MT, ("result", 0), "result")

    def test_team_and_fixed_budget(self):
        rp = F.real_param_bound(r"1+2\pi(f+1)/k", self.EV, ("result", 0), "result")
        self.assertEqual(rp["team_range"], "2 ≤ k")
        self.assertIn("(k : ℝ)", rp["f"])
        self.assertIn("((1 : ℝ) + (1 : ℝ))", rp["f"])
        claim = F.real_param_claim(["Bound.finite"] * 4, rp)
        self.assertTrue(claim.startswith("∀ k : ℕ, 2 ≤ k → RClaimAt M (Bound.exact k)"))
        lower = F.real_param_bound(r"1+2\pi(f+1)/k", self.EV, ("lower", 0), "lower")
        self.assertEqual(lower["p"], ["((M.team w : ℕ) : ℝ)"])


class RealParamSearchTests(unittest.TestCase):
    """Linear-search and patrolling (12 Nov 2026)."""

    def test_min_over_gamma_is_an_infimum(self):
        e = F.REAL_PARAM_VARIANTS[("linear-search", "rays-randomized")]
        raw = (r"\min_{\gamma>1}\Bigl(1+\frac{2}{m}\cdot\frac{1+\gamma+\dots+\gamma^{m-1}}"
               r"{\ln\gamma}\Bigr)")
        rp = F.real_param_bound(raw, e, ("result", 0), "result")
        self.assertTrue(rp["f"].startswith("(⨅ g : Set.Ioi (1 : ℝ),"))
        self.assertIn("Real.log ((g : ℝ))", rp["f"])
        self.assertEqual(rp["names"], ["m"])

    def test_rewrite_must_match(self):
        e = F.REAL_PARAM_VARIANTS[("linear-search", "rays-randomized")]
        with self.assertRaises(F.RealParamError):
            F.real_param_bound(r"1+\frac{2}{m}", e, ("result", 0), "result")

    def test_patrolling_override(self):
        e = F.REAL_PARAM_VARIANTS[("patrolling", "circle")]
        rp = F.real_param_bound(r"L \le \sum_i v_i", e, ("lower", 0), "lower")
        self.assertIn("M.realParam .fenceLength w", rp["f"])
        self.assertEqual(rp["p"], [F._PT_TUPLE])


class NoNatSqrtOfNumeralTests(unittest.TestCase):
    def test_no_nat_sqrt_of_numeral(self):
        # hub task 114: `Nat.sqrt` of a numeral truncates a real constant ((1 + Nat.sqrt 3) / 2 = 1 in ℕ)
        import re
        pat = re.compile(r"Nat\.sqrt\s*\(?\s*\d")
        root = os.path.join(F.FORMALIZATION, "Claims")
        bad = []
        for d, _, fs in os.walk(root):
            for f in sorted(fs):
                if not f.endswith(".lean"):
                    continue
                p = os.path.join(d, f)
                with open(p, encoding="utf-8") as h:
                    text = re.sub(r"/-.*?-/", "", h.read(), flags=re.S)   # doc and block comments
                for line in text.splitlines():
                    if pat.search(line.split("--", 1)[0]):              # line comments
                        bad.append("%s: %s" % (os.path.relpath(p, root), line.strip()))
        self.assertEqual(bad, [])


if __name__ == "__main__":
    unittest.main()
