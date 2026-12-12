# Formalization notes

This document states what the Lean development proves, what it takes from the literature, and what it does not touch. The paper is `doc/article.tex`; the 17 statements compared by `lake comparator` are listed in `comparator.json` and, with the results of the paper, in its Table `tab:lean`.

## Setting

`G` is a simple graph on a vertex type with decidable equality, `X` a finset of vertices, and sets are finsets. `IsIndependent G S` says that no two vertices of `S` are adjacent, `IsDominating G S` that every vertex lies in `S` or has a neighbour in `S`, and `IsIDS G S` that `S` is an independent dominating set. `ForestOutside G X` says that the subgraph of `G` induced on the vertices outside `X` is acyclic.

A formula has `q` clauses `cl i : Finset (Fin N × Bool)` (`(j, true)` is `x_j`, `(j, false)` is `¬x_j`). `formulaGraph cl t` (the graph `G_{φ,t}` of the paper) has the vertices `Sum.inl ℓ` (literals) and `Sum.inr (i, r)` (copy `r : Fin t` of clause `i`); `FormulaRel` joins the two literals of a variable and every copy of a clause to its literals. `t = 1` is the graph `G_φ` of SatyPy's search, `t = W` the graph on which SatyPy runs Siriaisa. `Satisfies cl τ`: every clause has a literal `(j, b)` with `τ j = b`. `litSet` is the set of literal vertices, `assignSet q t τ` the literal vertices made true by `τ` (the set `D_τ` of the paper), and `readAssign D` makes `x_j` true when `Sum.inl (j, true) ∈ D`.

## Background modules (`Iris.Basic`, `Iris.Modulator`, `Iris.C0`, `Iris.Formula`)

These modules are those of the formalization of *Siriaisa on almost-tree graphs* (repository `asia`), with the namespace `Iris`. They define the choices `(I, D, M)` of the strategy `c0` of Siriaisa for an independent set `I` of a feedback vertex set `X` (`IsChoice`), the output of `c0` (`IsC0Output`) and of its guided choices (`IsGuidedOutput`), and prove `choice_isIDS`, `c0_additive` (`|T| ≤ |C| + |X|`) and the facts on formula graphs used below: `literals_forest`, `assign_isIDS`, `clause_copies`, `decode` (an independent dominating set with no clause vertex gives the satisfying assignment `readAssign D`, `t > 0`), `assign_choice` (at `I = assignSet τ` of a satisfying `τ` the choice is `(I, ∅, ∅)`), `ratio_decides` and `additive_decides`.

## Sets without clause vertices (`Iris.Forbidden`)

* `IsForbiddenIDS G F S`: `S` is an independent dominating set of `G` with no vertex of `F`. `clauseSet N q t` is the set of the clause vertices. This is the problem solved by `find_independent_dominating_set(graph, forbidden=…)` of the subpackage `satypy.siriaisa`.
* `forbidden_of_sat`: `assignSet q t τ` is such a set for every satisfying `τ` and every `t`.
* `sat_of_forbidden` (`t > 0`): such a set `S` is `assignSet q t (readAssign S)` and `readAssign S` satisfies the formula. `forbidden_iff_sat`: such a set exists exactly when the formula is satisfiable. `forbidden_card`: it has `N` vertices. `assignSet_injective`: `τ ↦ assignSet q t τ` is injective. (Theorem `thm:reduction`, Proposition `prop:forbidden`(a).)
* `assign_undominated_iff`: the vertices neither in `assignSet q t τ` nor adjacent to it are exactly the copies `Sum.inr (i, r)` of the clauses `i` that `τ` falsifies. (Proposition `prop:forbidden`(b), Proposition `prop:walk`(b).)
* `branch_split`: the formula is satisfiable exactly when it has a satisfying assignment that makes true some literal of a given clause. (Lemma `lem:branch`.)

## Siriaisa on the graph with clause copies (`Iris.Copies`)

* `IsSiriaisaOutput G X S`: `S` is an independent dominating set, `|S| ≤ |T|` for an output `T` of `c0` (`IsC0Output`), and `|S| ≤ 1` whenever some independent dominating set has at most one vertex. `IsGuidedSiriaisaOutput G X Is S`: the same with an `IsGuidedOutput` in place of `c0`. These are the properties of `c18` used.
* `card_vertices`: `formulaGraph cl t` has `2N + qt` vertices.
* `copies_card_ge`: for clauses of at most `t` literals that never hold both literals of a variable, an independent dominating set with a clause copy has at least `t + N` vertices. (Theorem `thm:copies`(a), (c).)
* `copies_decode` (`t > 0`): an independent dominating set with at most `N` vertices is `assignSet q t τ` for the satisfying assignment `τ = readAssign D`. `unsat_card_ge`: on an unsatisfiable formula every independent dominating set has at least `t + N` vertices. (Theorem `thm:copies`.)
* `siriaisa_copies`: with the literal vertices as `X`, the output of Siriaisa has at most `N` vertices exactly when the formula is satisfiable. (Theorem `thm:c0`(a)–(c); SatyPy uses it when `2N ≤ 8`, where `c0` enumerates every independent subset of `X`.)
* `guided_siriaisa_copies`: in the linear-time configuration, an output with at most `N` vertices gives a satisfying assignment, and the output has at most `N` vertices when `assignSet q t τ` is a guided choice for a satisfying `τ`. (Theorem `thm:c0`(b), (d).)

## Siriaisa applied directly (`Iris.Direct`)

* `satFormula N`: the clauses `x_0 ∨ x_j` over `Fin (N + 1)`, the clause `0` being `x_0`. `unsatFormula N`: the same followed by `¬x_0`. `satWitness N t`: `¬x_0, x_1, …, x_N` and the copies of `x_0`. `unsatWitness N t`: `x_0, …, x_N` and the copies of `¬x_0`.
* `direct_sat`: `satFormula N` is satisfied by the all-true assignment, and `satWitness N t` is an independent dominating set with `N + 1 + t` vertices.
* `direct_unsat`: `unsatFormula N` is unsatisfiable, and `unsatWitness N t` is an independent dominating set with `N + 1 + t` vertices.
* `direct_within`: `|satWitness N t| ≤ |C| + t` for every independent dominating set `C` of the graph of `satFormula N` (`card_ge_of_no_negative`: with no negative literal in any clause, every independent dominating set has at least `N + 1` vertices).

(Proposition `prop:direct`.) Corollary `cor:direct` of the paper follows by arithmetic: for `t ≤ 2(N + 1)` the set `satWitness N t` meets the additive bound `i(G) + |X|` of `c0`, and for `ρ ≥ 1 + t/(N + 1)` the ratio `ρ`, while it has the size of an independent dominating set of the graph of an unsatisfiable formula.

## Cited, not formalized

* The weighted local search of `satypy.siriaisa` (`forbidden_search.py`) and its work limit; the statement that its output with `u = 0` is a solution is `sat_of_forbidden`, applied to the set it returns.
* The simplification, XOR, 2-SAT, decoding and branching procedures of SatyPy, its running time, the hardness statements and the randomized-complexity results of the paper.
* The strategies of Siriaisa (Vega, `hexagon:2611.00043v2`, package `siriaisa` 0.1.0) beyond the properties of its output recorded above, and the tree dynamic program.
* The experiments; their stage counts are reported in Table `tab:stages` of the paper.
