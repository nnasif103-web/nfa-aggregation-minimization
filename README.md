# Aggregation-based Minimization of NFAs (Python)
#my name:nour nabil nasif 
#id:24030164
CS311 Final Project, Phase 2. Implementation of the algorithm from:

> J. Björklund, L. Cleophas. **Aggregation-based minimization of finite state automata.**
> *Acta Informatica* 58, 177–194 (2021). DOI: https://doi.org/10.1007/s00236-019-00363-5

## What it does
Takes an NFA and returns a smaller NFA that accepts the **same language**, by merging
bisimulation-equivalent states. Unlike Hopcroft-style *refinement* (split blocks), this paper uses
*aggregation* (start with singleton blocks and merge them).

## How to run
```bash
python nfa_minimization.py        # demo: the paper's example (Fig. 1, L = a*)
python -m unittest -v             # run all test cases
```
No external libraries (Python 3.8+).

## Code structure (`nfa_minimization.py`)
| Function | Role in the paper |
|---|---|
| `NFA`, `accepts` | NFA tuple M = (Q, Σ, δ, Q_I, Q_F) (Section 2.2) |
| `remove_useless_states` | The paper assumes no useless states (Section 3) |
| `mk_and / mk_or / substitute` | Negation-free propositional formulas and substitutions |
| `characteristic_formula` | Definition 2: the formula w_x for a state pair x |
| `equivalent_pairs` (inner `equiv`) | **Algorithm 1 (minimize) and Algorithm 2 (equiv)** |
| `merge_states` | Line 6: the aggregated automaton M / ~σ |
| `minimize` | Full pipeline |
| `reference_bisimulation_classes` | *Not in the paper*: independent refinement algorithm, used only for testing |

## Sample input / output
Input: NFA from Fig. 1(a) (3 states, L = a*), transitions recovered from Example 2 of the paper.
```
NFA with 3 states, initial=['q0'], final=['q0', 'q1', 'q2']
   q0 --a--> ['q0', 'q1']
   q1 --a--> ['q0', 'q2']
   q2 --a--> ['q1']
```
Trace and output (matches the paper's Example 2: ⟨q0,q2⟩ and ⟨q1,q2⟩ are resolved through ⟨q0,q1⟩, then all become ⊤):
```
equiv('q0', 'q1'): depends on ('q0', 'q2') -> recursive call
sigma('q0', 'q2') <- <q0,q1>
equiv('q0', 'q1'): depends on ('q1', 'q2') -> recursive call
sigma('q1', 'q2') <- <q0,q1>
sigma('q0', 'q1') <- ⊤
NFA with 1 states, initial=['{q0,q1,q2}'], final=['{q0,q1,q2}']
   {q0,q1,q2} --a--> ['{q0,q1,q2}']
same language (all words up to length 8): True
```

## Test cases (`test_nfa_minimization.py`) – all 6 pass
1. Paper example: 3 → 1 state, language a* preserved.
2. DFA "even number of a" with duplicated states: 4 → 2 (equals classical DFA minimization).
3. Already minimal DFA ("ends with ab"): stays 3 states.
4. NFA for (a|b)a* with duplicated branches: 5 → 2 states.
5. Useless (unreachable / dead) states are removed.
6. 200 random NFAs: the blocks equal those of an independent partition-refinement algorithm
   (checks Theorem 3), the language is preserved (all words up to length 6), and the size never grows.

## Simplifications / differences from the paper
- **No DAG with shared nodes and hash tables** (Section 4.2). Formulas are immutable Python
  structures and substitutions are re-applied on demand. The output is identical, but the running
  time is *not* the paper's O(n²r²|Σ|); this implementation is meant for clarity, not speed.
- **Unordered pairs:** ⟨p,q⟩ and ⟨q,p⟩ are stored as one variable, justified by the symmetry shown
  in Lemma 3.
- Useless states are removed before minimization (the paper assumes this).
- The paper has no experiments, so the test cases above are my own validation.
- The optional heuristic at the end of Section 4.3 (initially setting pairs with different outgoing
  symbols to ⊥) is not implemented.

## Reference
Björklund, J., Cleophas, L.: Aggregation-based minimization of finite state automata. Acta Informatica 58, 177–194 (2021).
