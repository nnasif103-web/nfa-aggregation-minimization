"""Test cases for nfa_minimization.py   (run:  python -m unittest -v)"""
import unittest
from nfa_minimization import (NFA, minimize, paper_example, same_language, random_nfa,
                              remove_useless_states, aggregation_classes,
                              reference_bisimulation_classes)


class TestMinimization(unittest.TestCase):

    def test_paper_example_collapses_to_one_state(self):
        """Fig. 1: 3 states -> 1 state, language a* preserved."""
        m = paper_example(); r = minimize(m)
        self.assertEqual(len(r.states), 1)
        self.assertTrue(same_language(m, r, 8))
        self.assertTrue(r.accepts("") and r.accepts("aaaa"))

    def test_dfa_even_number_of_a(self):
        """DFA with duplicated states (e1~e2, o1~o2): 4 -> 2 states (= classical DFA minimization)."""
        d = {("e1", "a"): {"o1"}, ("o1", "a"): {"e2"}, ("e2", "a"): {"o2"}, ("o2", "a"): {"e1"},
             ("e1", "b"): {"e1"}, ("o1", "b"): {"o1"}, ("e2", "b"): {"e2"}, ("o2", "b"): {"o2"}}
        m = NFA({"e1", "o1", "e2", "o2"}, "ab", d, {"e1"}, {"e1", "e2"})
        r = minimize(m)
        self.assertEqual(len(r.states), 2)
        self.assertTrue(same_language(m, r))

    def test_already_minimal_dfa_unchanged(self):
        """DFA for 'ends with ab' is already minimal: stays at 3 states."""
        d = {("s0", "a"): {"s1"}, ("s0", "b"): {"s0"}, ("s1", "a"): {"s1"}, ("s1", "b"): {"s2"},
             ("s2", "a"): {"s1"}, ("s2", "b"): {"s0"}}
        m = NFA({"s0", "s1", "s2"}, "ab", d, {"s0"}, {"s2"})
        r = minimize(m)
        self.assertEqual(len(r.states), 3)
        self.assertTrue(same_language(m, r))

    def test_nondeterministic_redundant_branches(self):
        """L = (a|b)a*, built with 4 duplicate branches: 5 -> 2 states."""
        d = {("q0", "a"): {"q1", "q2"}, ("q0", "b"): {"q3", "q4"}}
        for q in ("q1", "q2", "q3", "q4"):
            d[(q, "a")] = {q}
        m = NFA({"q0", "q1", "q2", "q3", "q4"}, "ab", d, {"q0"}, {"q1", "q2", "q3", "q4"})
        r = minimize(m)
        self.assertEqual(len(r.states), 2)
        self.assertTrue(same_language(m, r))

    def test_useless_states_removed(self):
        """Unreachable state and dead-end state are dropped (paper assumes none exist)."""
        d = {("s", "a"): {"f", "dead"}, ("u", "a"): {"f"}}
        m = NFA({"s", "f", "dead", "u"}, "a", d, {"s"}, {"f"})
        self.assertEqual(remove_useless_states(m).states, {"s", "f"})

    def test_random_nfas_match_reference_and_keep_language(self):
        """200 random NFAs: (1) same blocks as naive partition refinement (Theorem 3),
        (2) language preserved, (3) never more states than the input."""
        for seed in range(200):
            m = remove_useless_states(random_nfa(6, "ab", 0.25, seed))
            if not m.states:
                continue
            self.assertEqual(aggregation_classes(m), reference_bisimulation_classes(m), f"seed {seed}")
            r = minimize(m)
            self.assertLessEqual(len(r.states), len(m.states))
            self.assertTrue(same_language(m, r, 6), f"seed {seed}")


if __name__ == "__main__":
    unittest.main(verbosity=2)
