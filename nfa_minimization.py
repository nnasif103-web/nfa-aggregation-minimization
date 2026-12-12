"""
Aggregation-based minimization of NFAs  (Python implementation)
=================================================================
Paper : J. Björklund and L. Cleophas, "Aggregation-based minimization of
        finite state automata", Acta Informatica 58, 177-194 (2021).
DOI   : 10.1007/s00236-019-00363-5

Idea of the paper
-----------------
Two states p, q of an NFA are *bisimilar* if they agree on finality and every
move of one can be matched by the other.  Merging bisimilar states gives a
smaller NFA with the SAME language.  Classical algorithms (Hopcroft,
Paige-Tarjan) start with 2 blocks and SPLIT them (refinement).  This paper
starts with every state alone and MERGES equivalent states (aggregation):

  1. Make one boolean variable <p,q> per pair of states ("p ~ q").
  2. For every pair build the formula w_x (Definition 2) that says what must
     hold for p and q to be equivalent.  It is negation-free, so a unique
     maximal model exists and it is the coarsest bisimulation (Theorem 1).
  3. Algorithm 1 (minimize) and Algorithm 2 (equiv) compute that model by
     recursively resolving variables with a substitution sigma.
  4. Merge states whose pair variable is True.

Formulas are encoded as:  'T' | 'F' | ('v', pair) | ('and', frozenset) | ('or', frozenset)
"""
import random
import sys
from itertools import product

sys.setrecursionlimit(100000)      # equiv() recurses up to O(n^2) deep

T, F = "T", "F"                    # the constants  top / bottom


# ----------------------------------------------------------------------
# 1. NFA data structure
# ----------------------------------------------------------------------
class NFA:
    """M = (Q, Sigma, delta, Q_I, Q_F);  delta maps (state, symbol) -> set of states."""

    def __init__(self, states, alphabet, delta, initial, final):
        self.states = set(states)
        self.alphabet = set(alphabet)
        self.delta = {k: frozenset(v) for k, v in delta.items()}
        self.initial = set(initial)
        self.final = set(final)

    def step(self, q, a):
        """delta_a(q): the set of a-successors of q."""
        return self.delta.get((q, a), frozenset())

    def accepts(self, word):
        """Simulate the NFA on `word` (subset simulation)."""
        current = set(self.initial)
        for a in word:
            current = {p for q in current for p in self.step(q, a)}
            if not current:
                return False
        return bool(current & self.final)

    def __repr__(self):
        lines = [f"NFA with {len(self.states)} states, initial={sorted(self.initial, key=repr)}, "
                 f"final={sorted(self.final, key=repr)}"]
        for (q, a), ps in sorted(self.delta.items(), key=repr):
            lines.append(f"   {q} --{a}--> {sorted(ps, key=repr)}")
        return "\n".join(lines)


def remove_useless_states(nfa):
    """The paper assumes the input has no useless states (Section 3):
    keep only states reachable from an initial state AND able to reach a final state."""
    reach, todo = set(nfa.initial), list(nfa.initial)
    while todo:                                        # forward reachability
        q = todo.pop()
        for a in nfa.alphabet:
            for p in nfa.step(q, a):
                if p not in reach:
                    reach.add(p); todo.append(p)
    back = {}                                          # reverse edges
    for (q, a), ps in nfa.delta.items():
        for p in ps:
            back.setdefault(p, set()).add(q)
    coreach, todo = set(nfa.final), list(nfa.final)
    while todo:                                        # backward reachability
        p = todo.pop()
        for q in back.get(p, ()):
            if q not in coreach:
                coreach.add(q); todo.append(q)
    keep = reach & coreach
    delta = {(q, a): {p for p in ps if p in keep}
             for (q, a), ps in nfa.delta.items() if q in keep}
    delta = {k: v for k, v in delta.items() if v}
    return NFA(keep, nfa.alphabet, delta, nfa.initial & keep, nfa.final & keep)


# ----------------------------------------------------------------------
# 2. Propositional formulas (negation-free, with automatic simplification)
# ----------------------------------------------------------------------
def pair(p, q):
    """Variable <p,q>.  The solution is symmetric (Lemma 3) so <p,q> and <q,p>
    are stored as one unordered pair."""
    return (p, q) if repr(p) <= repr(q) else (q, p)


def var(x):
    return ("v", x)


def mk_and(items):
    """Conjunction; empty conjunction = T, a False member makes it F."""
    flat = set()
    for f in items:
        if f == F:
            return F
        if f == T:
            continue
        flat |= f[1] if f[0] == "and" else {f}
    if not flat:
        return T
    return next(iter(flat)) if len(flat) == 1 else ("and", frozenset(flat))


def mk_or(items):
    """Disjunction; empty disjunction = F, a True member makes it T."""
    flat = set()
    for f in items:
        if f == T:
            return T
        if f == F:
            continue
        flat |= f[1] if f[0] == "or" else {f}
    if not flat:
        return F
    return next(iter(flat)) if len(flat) == 1 else ("or", frozenset(flat))


def substitute(f, mapping):
    """Apply a substitution {pair: formula} to f and simplify."""
    if f == T or f == F:
        return f
    if f[0] == "v":
        return mapping.get(f[1], f)
    parts = [substitute(g, mapping) for g in f[1]]
    return mk_and(parts) if f[0] == "and" else mk_or(parts)


def variables(f):
    """var(f): the set of state pairs occurring in formula f."""
    if f == T or f == F:
        return set()
    if f[0] == "v":
        return {f[1]}
    return set().union(*(variables(g) for g in f[1]))


def fmt(f):
    """Readable text for a formula (used in traces)."""
    if f in (T, F):
        return "⊤" if f == T else "⊥"
    if f[0] == "v":
        return f"<{f[1][0]},{f[1][1]}>"
    op = " ∧ " if f[0] == "and" else " ∨ "
    return "(" + op.join(sorted(fmt(g) for g in f[1])) + ")"


def characteristic_formula(nfa, x):
    """w_x of Definition 2:  AND over symbols f of
         [ AND_{p' in d_f(p)} OR_{q' in d_f(q)} <p',q'> ]  AND
         [ AND_{q' in d_f(q)} OR_{p' in d_f(p)} <p',q'> ]"""
    p, q = x
    per_symbol = []
    for a in sorted(nfa.alphabet, key=repr):
        P, Q = nfa.step(p, a), nfa.step(q, a)
        forward = mk_and([mk_or([var(pair(pp, qq)) for qq in Q]) for pp in P])
        backward = mk_and([mk_or([var(pair(pp, qq)) for pp in P]) for qq in Q])
        per_symbol.append(mk_and([forward, backward]))
    return mk_and(per_symbol)


# ----------------------------------------------------------------------
# 3. Algorithm 1 (minimize) and Algorithm 2 (equiv)
# ----------------------------------------------------------------------
def equivalent_pairs(nfa, trace=None):
    """Compute the coarsest bisimulation of `nfa` by partition aggregation.
    Returns the set of pairs x = (p,q) whose variable resolved to True.
    `trace` (optional list) collects a step-by-step log."""
    log = trace.append if trace is not None else (lambda s: None)
    states = sorted(nfa.states, key=repr)
    w_cache = {}

    def w(x):                                   # w_x, built lazily
        if x not in w_cache:
            w_cache[x] = characteristic_formula(nfa, x)
        return w_cache[x]

    # --- Algorithm 1, line 2: initial substitution sigma_0 ---------------
    sigma = {}
    for i, p in enumerate(states):
        sigma[pair(p, p)] = T                                    # <q,q> <- T
        for q in states[i + 1:]:
            if (p in nfa.final) != (q in nfa.final):
                sigma[pair(p, q)] = F                            # finality differs

    def current(x):                             # w_x sigma_i
        return substitute(w(x), sigma)

    # --- Algorithm 2: equiv(x, S) ----------------------------------------
    def equiv(x, S):
        # lines 2-4: first resolve the unresolved pairs x depends on,
        # skipping pairs that are already "higher up" on the call stack S
        while True:
            f = current(x)
            if f == T or f == F:
                break
            pending = sorted(variables(f) - S, key=repr)
            if not pending:
                break
            log(f"equiv{x}: depends on {pending[0]} -> recursive call")
            equiv(pending[0], S | {pending[0]})
        # line 5: sigma_{i+1} = sigma_i{ x <- w_x sigma_i{x <- T} }
        g = substitute(current(x), {x: T})      # remove self-reference (breaks cycles)
        for y in sigma:
            sigma[y] = substitute(sigma[y], {x: g})
        sigma[x] = g
        log(f"sigma{x} <- {fmt(g)}")

    # --- Algorithm 1, lines 3-5: loop over all unresolved pairs ----------
    for i, p in enumerate(states):
        for q in states[i + 1:]:
            x = pair(p, q)
            if x not in sigma:
                equiv(x, {x})

    assert all(v in (T, F) for v in sigma.values()), "Theorem 5 violated"
    return {x for x, v in sigma.items() if v == T}


def merge_states(nfa, eq_pairs):
    """Line 6 of Algorithm 1:  M / ~sigma  (the aggregated NFA)."""
    parent = {q: q for q in nfa.states}         # union-find
    def find(q):
        while parent[q] != q:
            parent[q] = parent[parent[q]]
            q = parent[q]
        return q
    for p, q in eq_pairs:
        parent[find(p)] = find(q)
    blocks = {}
    for q in nfa.states:
        blocks.setdefault(find(q), set()).add(q)
    name = {}
    for members in blocks.values():
        label = "{" + ",".join(sorted(map(str, members))) + "}"
        for q in members:
            name[q] = label
    delta = {}
    for (q, a), ps in nfa.delta.items():        # delta'_f([q]) = { [p] | p in delta_f(q) }
        delta.setdefault((name[q], a), set()).update(name[p] for p in ps)
    return NFA(set(name.values()), nfa.alphabet, delta,
               {name[q] for q in nfa.initial}, {name[q] for q in nfa.final})


def minimize(nfa, trace=None):
    """Full pipeline: trim useless states -> aggregation bisimulation -> merge."""
    trimmed = remove_useless_states(nfa)
    return merge_states(trimmed, equivalent_pairs(trimmed, trace))


# ----------------------------------------------------------------------
# 4. Helpers for testing / validation (NOT part of the paper)
# ----------------------------------------------------------------------
def words_up_to(alphabet, max_len):
    syms = sorted(alphabet, key=repr)
    for n in range(max_len + 1):
        for w in product(syms, repeat=n):
            yield w


def same_language(m1, m2, max_len=7):
    """Brute-force language comparison on all words of length <= max_len."""
    alphabet = m1.alphabet | m2.alphabet
    return all(m1.accepts(w) == m2.accepts(w) for w in words_up_to(alphabet, max_len))


def reference_bisimulation_classes(nfa):
    """Independent check: naive partition REFINEMENT computing the coarsest
    bisimulation.  Should give exactly the same blocks as the aggregation algorithm."""
    block = {q: int(q in nfa.final) for q in nfa.states}
    while True:
        sig = {q: (block[q], frozenset((a, frozenset(block[p] for p in nfa.step(q, a)))
                                       for a in nfa.alphabet)) for q in nfa.states}
        ids = {s: i for i, s in enumerate(set(sig.values()))}
        new = {q: ids[sig[q]] for q in nfa.states}
        if len(set(new.values())) == len(set(block.values())):
            groups = {}
            for q, b in new.items():
                groups.setdefault(b, set()).add(q)
            return {frozenset(g) for g in groups.values()}
        block = new


def aggregation_classes(nfa):
    """The blocks produced by the paper's algorithm, as a set of frozensets."""
    parent = {q: q for q in nfa.states}
    def find(q):
        while parent[q] != q:
            q = parent[q]
        return q
    for p, q in equivalent_pairs(nfa):
        parent[find(p)] = find(q)
    groups = {}
    for q in nfa.states:
        groups.setdefault(find(q), set()).add(q)
    return {frozenset(g) for g in groups.values()}


def random_nfa(n, alphabet="ab", density=0.25, seed=None):
    """Random NFA with n states (state 0 is initial)."""
    rng = random.Random(seed)
    delta = {}
    for q in range(n):
        for a in alphabet:
            ps = {p for p in range(n) if rng.random() < density}
            if ps:
                delta[(q, a)] = ps
    final = {q for q in range(n) if rng.random() < 0.4} or {n - 1}
    return NFA(range(n), alphabet, delta, {0}, final)


# ----------------------------------------------------------------------
# 5. Demo  (python nfa_minimization.py)
# ----------------------------------------------------------------------
def paper_example():
    """Fig. 1(a): non-minimal NFA for L = a*  (transitions recovered from Example 2)."""
    return NFA({"q0", "q1", "q2"}, {"a"},
               {("q0", "a"): {"q0", "q1"}, ("q1", "a"): {"q0", "q2"}, ("q2", "a"): {"q1"}},
               {"q0"}, {"q0", "q1", "q2"})


if __name__ == "__main__":
    print("=== Example from the paper (Fig. 1a, L = a*) ===")
    m = paper_example()
    print(m)
    log = []
    small = minimize(m, trace=log)
    print("\n--- trace of Algorithms 1/2 ---")
    print("\n".join(log))
    print("\n--- minimized NFA ---")
    print(small)
    print("same language (all words up to length 8):", same_language(m, small, 8))
