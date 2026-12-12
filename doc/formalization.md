# Formalization notes

This document states what the Lean development proves, what it takes from the literature, and what it does not touch. The paper is `doc/article.tex`; its main theorem in this branch is `Iris.PVersusNP.p_eq_np_of_complete_search` (Theorem `thm:main`, below); the 17 statements compared by `lake comparator` are listed in `comparator.json` and, with the results of the paper, in its Table `tab:lean`.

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

## Main theorem: a polynomial-time complete search gives P = NP (`Iris.Complexity`, `Iris.PairProjection`, `Iris.FormulaRepair`, `Iris.PVersusNP`)

The main theorem of the branch `p-versus-np` is `Iris.PVersusNP.p_eq_np_of_complete_search` (Theorem `thm:main`(a) of the paper):

```lean
theorem p_eq_np_of_complete_search (comp : Iris.Complexity.TM2Composition)
    (cook : Iris.Complexity.CookLevin) (search : Iris.PVersusNP.CompleteSearch) :
    Iris.Complexity.PEqNP
```

* `Iris.Complexity`: a function on bit strings is computable in polynomial time when a Mathlib multi-stack Turing machine computes it in polynomially many steps (`PolyTimeComputable`, from `Turing.TM2ComputableInPolyTime` with the identity encoding); `InP`, `InNP` (projection of a language of `P` along witnesses of polynomial length, joined by `pairBits`) and `PEqNP`. A CNF formula is a list of clauses of literals `(v, s)`, `v : ℕ`, with value `σ v ^^ s` (`litVal`, `s = true` for `¬x_v`); `formulaBits` is its binary encoding (`natBits` writes the variable names), `SatCNF` its satisfiability and `SatLang` the language of the encodings of satisfiable formulas. `inP_preimage`: `P` is closed under polynomial-time reductions.
* `Iris.PVersusNP`: `listClauses φ` is the formula over `Fin (numVars φ)` (the literal `(v, s)` of `φ` is the literal `(v, !s)` of the graph), `HasForbiddenIDS φ` says that `formulaGraph (listClauses φ) 1` has an independent dominating set without clause vertices, and `hasForbiddenIDS_iff` (from `forbidden_iff_sat`) shows that this holds exactly when `SatCNF φ`. `CompleteSearch`: some function on bit strings computable in polynomial time returns `true` on `formulaBits φ` exactly when `HasForbiddenIDS φ`, for every formula `φ`; this is the answer of SatyPy's search on the formulas on which it is complete (Definition `def:complete`). `complete_search_of_p_eq_np` and `complete_search_iff_p_eq_np` give the converse (Theorem `thm:main`(b)).
* `Iris.FormulaRepair`: a seven-state automaton recognizes the encodings of CNF formulas (`accepts_iff`), the encoding is injective (`formulaBits_inj`), and a two-stack machine returns its input when it is an encoding and `[false]` (the formula with one empty clause) otherwise in at most `2|x| + 2` steps (`repair_spec`, `computable`); `cookLevin_wellFormed` composes it with the Cook–Levin reduction.
* `Iris.PairProjection`: a two-stack machine recovers `x` from `pairBits x []` in linear time (`computable`), so every language of `P` is in `NP` (`inNP_of_preimage`).
* Hypotheses: `CompleteSearch` (the hypothesis of Theorem `thm:main`(a)) and two cited results, `CookLevin` (Cook, 1971: `SatLang ∈ NP` and every language of `NP` reduces to it in polynomial time) and `TM2Composition` (the composition of two polynomial-time multi-stack machines is polynomial-time). Lean checks the rest, with the axioms `propext`, `Quot.sound` and `Classical.choice`.

These statements are checked by `lake build` and are not among the statements of `comparator.json`.

On Prove2.me the goal is `Iris.PVersusNP.thm_main (search : Iris.PVersusNP.CompleteSearch) : PNPMission.PEqNP`, with no other hypothesis. The definitions of `Iris.Complexity` have the bodies of the published definitions of the mission "P vs NP from MAX-XOROR gap hardness" (`PNPMission_Complexity`, `PNPMission_Instances`, and `litVal` of `PNP_ThmMain_Defs`); the generated tree imports those bundles in their place (`P2M_EXTERNAL_PREFIX`, `P2M_EXTERNAL_IMPORTS`, `P2M_RENAME`), and its solution applies `p_eq_np_of_complete_search` to the theorems `Turing.TM2ComputableInPolyTime.comp_of_polytime` and `PNPMission.sat_np_complete`, proved on Prove2.me (`P2M_WRAP`, `prove2me/platform_main/wrap.json`). `prove2me/platform_main/Definitions` and `Theorems` hold local copies of those definitions and signatures, used only for the build in the workflow.

The workflow `.github/workflows/thm-main.yml` builds the repository, generates the Prove2.me tree `prove2me/platform_main` (definition bundle `Iris_PVersusNP_Defs`, theorem stub and solution of `thm_main`, for Lean `v4.33.1`) with `prove2me/generate.py`, builds it, and uploads it with `prove2me/upload.py` when it is run with `execute`.

## Cited, not formalized

* The weighted local search of `satypy.siriaisa` (`forbidden_search.py`) and its work limit; the statement that its output with `u = 0` is a solution is `sat_of_forbidden`, applied to the set it returns.
* The simplification, XOR, 2-SAT, decoding and branching procedures of SatyPy, its running time, the hardness statements other than Theorem `thm:main` and the randomized-complexity results of the paper.
* The Cook–Levin theorem and the composition of polynomial-time multi-stack machines, which are hypotheses (`CookLevin`, `TM2Composition`) of Theorem `thm:main`.
* The strategies of Siriaisa (Vega, `hexagon:2611.00043v2`, package `siriaisa` 0.1.0) beyond the properties of its output recorded above, and the tree dynamic program.
* The experiments; their stage counts are reported in Table `tab:stages` of the paper.
