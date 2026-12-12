# SatyPy: a Boolean satisfiability solver through independent domination — Lean 4 formalization

Lean 4 formalization for *SatyPy: A Boolean Satisfiability Solver through Independent Domination* (`doc/article.tex`), the paper of the Python package [`satypy`](https://github.com/frankvegadelgado/satypy) 0.0.7. `formalization.yaml` is the machine-readable inventory; `doc/formalization.md` explains it.

## Main result

A formula has variables `Fin N` and clauses `cl : Fin q → Finset (Fin N × Bool)`. `formulaGraph cl t` is the graph `G_{φ,t}`: one vertex per literal, `t` copies of every clause vertex, an edge between the two literals of every variable and an edge between every copy of a clause and each of its literals. `G_{φ,1}` is the graph `G_φ` on which SatyPy runs its search, and `G_{φ,W}` (`W` the largest clause size) the graph on which it runs Siriaisa.

`forbidden_iff_sat`: for every `t ≥ 1`, `G_{φ,t}` has an independent dominating set without clause vertices (`IsForbiddenIDS … (clauseSet N q t)`) exactly when `φ` is satisfiable. Such a set is the set of the literals made true by a satisfying assignment (`forbidden_of_sat`, `sat_of_forbidden`), it has `N` vertices (`forbidden_card`), and the assignment determines it (`assignSet_injective`). The vertices left undominated by the set of an assignment are exactly the copies of the clauses it falsifies (`assign_undominated_iff`), so the number `u` reported by the search is the number of falsified clauses. Branching on a clause is exact (`branch_split`).

## Main theorem (branch `p-versus-np`): P = NP from a polynomial-time complete search

`Iris.PVersusNP.p_eq_np_of_complete_search` (Theorem `thm:main`(a) of `doc/article.tex`):

```lean
theorem p_eq_np_of_complete_search (comp : Iris.Complexity.TM2Composition)
    (cook : Iris.Complexity.CookLevin) (search : Iris.PVersusNP.CompleteSearch) :
    Iris.Complexity.PEqNP
```

`P`, `NP` and polynomial time are defined with Mathlib's multi-stack Turing machines (`Turing.TM2ComputableInPolyTime`) on bit strings, and `formulaBits` encodes CNF formulas over natural-number variables. `CompleteSearch` says that a function computable in polynomial time answers, on the encoding of every CNF formula `φ`, whether the graph `G_φ` has an independent dominating set without clause vertices, the question that SatyPy's search answers when it is complete. The proof uses `forbidden_iff_sat` (through `hasForbiddenIDS_iff`), a repair machine that turns the output of the Cook–Levin reduction into encodings of CNF formulas, and a pairing projection for `P ⊆ NP`; both machines are built in Lean with their running times. `CookLevin` (Cook–Levin theorem) and `TM2Composition` (composition of polynomial-time machines) are cited results taken as hypotheses. `complete_search_iff_p_eq_np` also proves the converse.

On Prove2.me the goal is `Iris.PVersusNP.thm_main (search : Iris.PVersusNP.CompleteSearch) : PNPMission.PEqNP`, with `CompleteSearch` as its only hypothesis: the generated tree uses the published definitions of the mission [P vs NP from MAX-XOROR gap hardness](https://prove2.me/missions/P_vs_NP_from_MAX-XOROR_gap_hardness) (`PNPMission_Complexity`, `PNPMission_Instances`, `PNP_ThmMain_Defs`) in place of `Iris.Complexity`, whose definitions have the same bodies, and the solution applies `p_eq_np_of_complete_search` to the theorems `PNPMission.sat_np_complete` and `Turing.TM2ComputableInPolyTime.comp_of_polytime` proved there (`prove2me/platform_main/wrap.json`).

The workflow `.github/workflows/thm-main.yml` builds the project, extracts the declaration graph (`scripts/extract_decl_graph.lean`, `scripts/extract_sketch_info.lean`), generates `prove2me/platform_main` with `prove2me/generate.py`, builds it with Lean `v4.33.1` (against local copies of the published definitions and of the signatures of the two theorems), and uploads it with `prove2me/upload.py` (texts in `prove2me/platform_main/meta.json`) when run with `execute`.

## What supports SatyPy over applying Siriaisa directly

SatyPy carries its own copy of Siriaisa 0.1.0 in `satypy/siriaisa`. It differs from the package Siriaisa by one addition: `find_independent_dominating_set(graph, forbidden=…, info=…, effort=…)`, which, when `forbidden` is given, runs the weighted local search of `satypy/siriaisa/forbidden_search.py` with the forbidden vertices blocked instead of the ensemble `c0 … c18`. SatyPy calls it on `G_ψ` with the clause vertices forbidden. Siriaisa itself approximates a *minimum* independent dominating set, and the formalization shows what that buys on these graphs:

* `direct_sat`, `direct_unsat`, `direct_within`: for every `N` and `t`, the satisfiable formula `satFormula N` (`x_0`, `x_0 ∨ x_j`) and the unsatisfiable formula `unsatFormula N` (the same with `¬x_0`) have independent dominating sets `satWitness N t` and `unsatWitness N t` with the same number `N + 1 + t` of vertices, and `satWitness N t`, which contains clause copies, is within `t` of every independent dominating set of its graph. So for `t ≤ 2(N + 1)` it meets Siriaisa's additive bound `i(G) + |X|`, and for `ρ ≥ 1 + t/(N + 1)` the ratio `ρ`. On `G_φ` (`t = 1`) every ratio above `1 + 1/(N + 1)` already allows it. The size of a set returned under these guarantees does not separate the two formulas.
* In contrast, the problem that SatyPy gives to its subpackage (no clause vertex, `t = 1`, `2N + m` vertices) has the satisfying assignments as its solutions (`forbidden_iff_sat`), with no guarantee on the size needed.
* When the search fails, SatyPy still runs Siriaisa on `G_{ψ,W}`, but it reads only `|T| ≤ N`: `copies_card_ge` (an independent dominating set with a clause copy has at least `t + N` vertices), `copies_decode` (one with at most `N` vertices is a satisfying assignment), `unsat_card_ge` (an unsatisfiable formula forces `t + N`), `siriaisa_copies` (with `c0` enumerating every independent subset of the literal vertices, the output has at most `N` vertices exactly when the formula is satisfiable: the certificate used when `2N ≤ 8`) and `guided_siriaisa_copies` (the linear-time configuration). `card_vertices` and `literals_forest` give the size `2N + qt` and the feedback vertex set of the `2N` literal vertices.

## Why SatyPy is successful in the experiments

The runs of `car/run_all.py` in the satypy repository (`car/results/run_all/*.log`) and the DIMACS `aim` benchmark were decided by these stages (Table `tab:stages` of the paper):

| Runs | Number | Simplification | XOR | 2-SAT | First search, `u = 0` | Siriaisa on `G_{ψ,W}` | Leaf (assumed UNSAT) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `small_formulas.py` | 188 | 70 | 3 | 0 | 115 | 0 | 0 |
| `medium_formulas.py` | 60 | 0 | 0 | 0 | 43 | 0 | 17 |
| `large_formulas.py` | 36 | 0 | 0 | 0 | 22 | 0 | 14 |
| `counterexample_search.py` | 495 | 0 | 42 | 18 | 435 | 0 | 0 |
| `aim` benchmark | 72 | 0 | 0 | 0 | 48 | 0 | 24 |
| total | 851 | 70 | 45 | 18 | 663 | 0 | 55 |

* Every SATISFIABLE answer (793) is an assignment checked against the input, and 663 of them come from the forbidden-vertex search, whose output with `u = 0` is a satisfying assignment by `sat_of_forbidden`. On every satisfiable formula that reached it, the first search ended with `u = 0`.
* The Siriaisa stage decided none of the 851 runs. For 3-CNF residual formulas `W ≤ 3 ≤ 2N` once `N ≥ 2`, which is the range `t ≤ 2(N + 1)` of `direct_within`, where Siriaisa's additive guarantee alone does not separate satisfiable from unsatisfiable formulas.
* The search optimises the number of falsified clauses (`assign_undominated_iff`), a weighted local search over total assignments, on a graph of `2N + m` vertices.
* The 3 UNSAT answers of the XOR stage are exact. The 55 leaves rest on the assumption that the search is complete (Definition `def:complete`). The 51 of them with a reference answer (MiniSat or the `aim` names) are all unsatisfiable, and 4 (`N = 400`, `r ∈ {4.27, 4.5}`) have no reference answer because MiniSat did not finish them.

Not formalized: the Cook–Levin theorem and the composition of polynomial-time machines (hypotheses of the main theorem), the search itself, the simplification, the XOR and 2-SAT stages, the running time, Siriaisa's strategies other than the properties recorded in `IsSiriaisaOutput`, and the probabilistic results of the paper.

## References

* F. Vega, *SatyPy: SAT Solver*, Python package `satypy` 0.0.7, <https://github.com/frankvegadelgado/satypy>.
* F. Vega, *Siriaisa: Approximate Independent Dominating Set Solver*, Hexagon preprint `hexagon:2611.00043v2`; Python package `siriaisa` 0.1.0, <https://github.com/frankvegadelgado/mids>.
* F. Vega, *Siriaisa on almost-tree graphs*, manuscript and Lean 4 formalization, <https://github.com/frankvegadelgado/asia>.
* M. M. Halldórsson, *Approximating the minimum maximal independence number*, Information Processing Letters 46 (1993), 169–172.
* S. A. Cook, *The complexity of theorem-proving procedures*, STOC 1971, 151–158.
* S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press, 2009.

## Repository layout

| Path | Content |
| --- | --- |
| `doc/article.tex` | The manuscript (Elsevier `elsarticle`). |
| `doc/biblio.bib` | References. |
| `doc/formalization.md` | What Lean proves, what is cited, what is not formalized. |
| `formalization.yaml` | Module inventory. |
| `Iris/` | Lean 4 modules `Basic`, `Modulator`, `C0`, `Formula`, `Forbidden`, `Copies`, `Direct`, and `Complexity`, `PairProjection`, `FormulaRepair`, `PVersusNP` (main theorem). |
| `Challenge.lean`, `Solution.lean`, `comparator.json` | The 17 statements compared by `lake comparator`: `Challenge.lean` holds the definitions and proofs they need, and `Solution.lean` proves them from the modules. |
| `scripts/` | `check-lean-sources.py`, `verify-comparator.sh`, `AxiomCheck.lean`, `extract_decl_graph.lean`, `extract_sketch_info.lean`. |
| `prove2me/` | `generate.py`, `upload.py` and the Prove2.me tree `platform_main` of the main theorem. |
| `.github/workflows/thm-main.yml` | Build, generation and upload of the main theorem to Prove2.me. |

## Build

`lake build` (Lean `v4.35.0-rc2`, Mathlib `v4.35.0-rc2`).
