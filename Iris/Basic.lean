module

public import Mathlib

@[expose] public section

/-!
# Independent dominating sets and a modulator

`IsIndependent G S`: no two vertices of `S` are adjacent in the simple graph `G`.
`IsDominating G S`: every vertex of `G` lies in `S` or has a neighbour in `S`.
`IsIDS G S`: `S` is an independent dominating set of `G` (a maximal independent set).
`ForestOutside G X`: `G - X` is a forest (`X` is a feedback vertex set).
`Free G X I v`: `v` lies outside `X` and has no neighbour in `I`, that is, `v` is a vertex of `G - X`
that the independent set `I ⊆ X` does not dominate.
-/

namespace Iris

variable {V : Type*}

/-- No two vertices of `S` are adjacent. -/
def IsIndependent (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v

/-- Every vertex lies in `S` or has a neighbour in `S`. -/
def IsDominating (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ v, v ∈ S ∨ ∃ u ∈ S, G.Adj u v

/-- `S` is an independent dominating set of `G`. -/
def IsIDS (G : SimpleGraph V) (S : Finset V) : Prop :=
  IsIndependent G S ∧ IsDominating G S

/-- `G - X` is a forest. -/
def ForestOutside (G : SimpleGraph V) (X : Finset V) : Prop :=
  (G.induce {v | v ∉ X}).IsAcyclic

/-- `v` is outside `X` and has no neighbour in `I`. -/
def Free (G : SimpleGraph V) (X I : Finset V) (v : V) : Prop :=
  v ∉ X ∧ ∀ x ∈ I, ¬ G.Adj x v

end Iris
