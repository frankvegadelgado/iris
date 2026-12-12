module

public import Mathlib

@[expose] public section

set_option linter.unusedSectionVars false

/-!
# Canonical standalone challenge

This file intentionally imports only Mathlib so Palomar can compile it in an
isolated canonical environment. The implementation lives in the project
modules imported by `Solution.lean`.
-/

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

/-!
# Guessing the part of the solution inside the modulator

Let `X` be a set of vertices (a feedback vertex set when `G - X` is a forest). A minimum independent
dominating set `C` of `G` meets `X` in an independent set `I = C ∩ X`, and `C \ X` is an independent
dominating set of the part of `G - X` that `I` does not dominate (the vertices `Free G X I`), so
the minimum `D` of that part satisfies `|I| + |D| ≤ |C|` (`lower_bound`). The vertices of `X` that
`I ∪ D` leaves undominated (`Pending`) are completed by a maximal independent set `M` of them, and
`I ∪ D ∪ M` is an independent dominating set of `G` (`choice_isIDS`) with at most `|C| + |X|` vertices
when `I = C ∩ X` (`choice_card_le`).

The solution of the forest part is any minimum `ForestSol`; on a forest it is what the tree dynamic
program computes.
-/

namespace Iris

open Finset

variable {V : Type*} [DecidableEq V]

/-- `D` is a solution for the forest part: it avoids `X` and the neighbours of `I`, is independent,
and dominates every `Free` vertex. -/
def ForestSol (G : SimpleGraph V) (X I D : Finset V) : Prop :=
  (∀ v ∈ D, Free G X I v) ∧ IsIndependent G D ∧
    ∀ v, Free G X I v → v ∈ D ∨ ∃ u ∈ D, G.Adj u v

/-- `D` is a minimum solution for the forest part. -/
def IsMinForestSol (G : SimpleGraph V) (X I D : Finset V) : Prop :=
  ForestSol G X I D ∧ ∀ D' : Finset V, ForestSol G X I D' → D.card ≤ D'.card

/-- A vertex of `X` that `I ∪ D` does not dominate. -/
def Pending (G : SimpleGraph V) (X I D : Finset V) (x : V) : Prop :=
  x ∈ X ∧ x ∉ I ∧ ∀ y ∈ I ∪ D, ¬ G.Adj y x

/-- `M` is a maximal independent set of the pending vertices. -/
def IsCompletion (G : SimpleGraph V) (X I D M : Finset V) : Prop :=
  (∀ x ∈ M, Pending G X I D x) ∧ IsIndependent G M ∧
    ∀ x, Pending G X I D x → x ∈ M ∨ ∃ m ∈ M, G.Adj m x

/-- The choice made by the certified candidate for the independent set `I ⊆ X`. -/
def IsChoice (G : SimpleGraph V) (X I D M : Finset V) : Prop :=
  IsIndependent G I ∧ I ⊆ X ∧ IsMinForestSol G X I D ∧ IsCompletion G X I D M

/-- `I ∪ D ∪ M` is an independent dominating set of `G`. -/
theorem choice_isIDS (G : SimpleGraph V) (X I D M : Finset V) (hI : IsIndependent G I)
    (hD : ForestSol G X I D) (hM : IsCompletion G X I D M) : IsIDS G (I ∪ D ∪ M) := by
  obtain ⟨hDfree, hDind, hDdom⟩ := hD
  obtain ⟨hMpend, hMind, hMdom⟩ := hM
  refine ⟨?_, ?_⟩
  · intro u hu v hv huv
    simp only [mem_union] at hu hv
    rcases hu with (hu | hu) | hu <;> rcases hv with (hv | hv) | hv
    · exact hI u hu v hv huv
    · exact (hDfree v hv).2 u hu huv
    · exact (hMpend v hv).2.2 u (mem_union_left _ hu) huv
    · exact (hDfree u hu).2 v hv huv.symm
    · exact hDind u hu v hv huv
    · exact (hMpend v hv).2.2 u (mem_union_right _ hu) huv
    · exact (hMpend u hu).2.2 v (mem_union_left _ hv) huv.symm
    · exact (hMpend u hu).2.2 v (mem_union_right _ hv) huv.symm
    · exact hMind u hu v hv huv
  · intro v
    by_cases hvX : v ∈ X
    · by_cases hvI : v ∈ I
      · exact Or.inl (by simp [hvI])
      · by_cases hadj : ∃ y ∈ I ∪ D, G.Adj y v
        · obtain ⟨y, hy, hyv⟩ := hadj
          exact Or.inr ⟨y, by simp only [mem_union] at hy ⊢; tauto, hyv⟩
        · push Not at hadj
          rcases hMdom v ⟨hvX, hvI, hadj⟩ with hv | ⟨m, hm, hmv⟩
          · exact Or.inl (by simp [hv])
          · exact Or.inr ⟨m, by simp [hm], hmv⟩
    · by_cases hadj : ∃ x ∈ I, G.Adj x v
      · obtain ⟨x, hx, hxv⟩ := hadj
        exact Or.inr ⟨x, by simp [hx], hxv⟩
      · push Not at hadj
        rcases hDdom v ⟨hvX, hadj⟩ with hv | ⟨u, hu, huv⟩
        · exact Or.inl (by simp [hv])
        · exact Or.inr ⟨u, by simp [hu], huv⟩

/-- An independent dominating set `C` gives a solution `C \ X` for the forest part of `C ∩ X`. -/
theorem forestSol_of_ids (G : SimpleGraph V) (X C : Finset V) (hC : IsIDS G C) :
    ForestSol G X (C ∩ X) (C \ X) := by
  obtain ⟨hind, hdom⟩ := hC
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    rw [mem_sdiff] at hv
    refine ⟨hv.2, fun x hx hxv => ?_⟩
    exact hind x (mem_of_mem_inter_left hx) v hv.1 hxv
  · intro u hu v hv
    exact hind u (mem_sdiff.1 hu).1 v (mem_sdiff.1 hv).1
  · intro v hv
    rcases hdom v with hvC | ⟨u, huC, huv⟩
    · exact Or.inl (mem_sdiff.2 ⟨hvC, hv.1⟩)
    · by_cases huX : u ∈ X
      · exact absurd huv (hv.2 u (mem_inter.2 ⟨huC, huX⟩))
      · exact Or.inr ⟨u, mem_sdiff.2 ⟨huC, huX⟩, huv⟩

omit [DecidableEq V] in
/-- A minimum solution for the forest part exists as soon as some solution does. -/
theorem exists_minForestSol (G : SimpleGraph V) (X I D0 : Finset V) (h : ForestSol G X I D0) :
    ∃ D, IsMinForestSol G X I D := by
  classical
  have hex : ∃ n, ∃ D : Finset V, ForestSol G X I D ∧ D.card = n := ⟨D0.card, D0, h, rfl⟩
  obtain ⟨D, hD, hcard⟩ := Nat.find_spec hex
  refine ⟨D, hD, ?_⟩
  intro S hS
  rw [hcard]
  exact Nat.find_min' hex ⟨S, hS, rfl⟩

/-- A completion exists: a largest independent set of pending vertices is maximal. -/
theorem exists_completion (G : SimpleGraph V) (X I D : Finset V) :
    ∃ M, IsCompletion G X I D M := by
  classical
  let P : Finset V → Prop := fun M => (∀ x ∈ M, Pending G X I D x) ∧ IsIndependent G M
  have hne : (X.powerset.filter P).Nonempty :=
    ⟨∅, Finset.mem_filter.2 ⟨Finset.empty_mem_powerset _, by simp [P, IsIndependent]⟩⟩
  obtain ⟨M, hMmem, hMmax⟩ := Finset.exists_max_image (X.powerset.filter P) Finset.card hne
  rw [Finset.mem_filter, Finset.mem_powerset] at hMmem
  obtain ⟨hMX, hMpend, hMind⟩ := hMmem
  refine ⟨M, hMpend, hMind, ?_⟩
  intro x hx
  by_contra hcon
  push Not at hcon
  obtain ⟨hxM, hxn⟩ := hcon
  have hins : insert x M ∈ X.powerset.filter P := by
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.insert_subset hx.1 hMX, ?_, ?_⟩
    · intro y hy
      rcases mem_insert.1 hy with rfl | hy
      · exact hx
      · exact hMpend y hy
    · intro u hu v hv
      rcases mem_insert.1 hu with hu | hu <;> rcases mem_insert.1 hv with hv | hv
      · rw [hu, hv]; exact G.irrefl
      · rw [hu]; exact fun h => hxn v hv h.symm
      · rw [hv]; exact hxn u hu
      · exact hMind u hu v hv
  have := hMmax _ hins
  rw [Finset.card_insert_of_notMem hxM] at this
  omega

/-- `|I| + |D| ≤ |C|` for the minimum solution `D` of the forest part of `I = C ∩ X`. -/
theorem lower_bound (G : SimpleGraph V) (X C D : Finset V) (hC : IsIDS G C)
    (hD : IsMinForestSol G X (C ∩ X) D) : (C ∩ X).card + D.card ≤ C.card := by
  have h1 : D.card ≤ (C \ X).card := hD.2 _ (forestSol_of_ids G X C hC)
  have h2 : (C ∩ X).card + (C \ X).card = C.card := by
    rw [add_comm]; exact Finset.card_sdiff_add_card_inter C X
  omega

/-- The independent dominating set built at `I = C ∩ X` has at most `|C| + |X \ I|` vertices. -/
theorem choice_card_le (G : SimpleGraph V) (X C D M : Finset V) (hC : IsIDS G C)
    (hD : IsMinForestSol G X (C ∩ X) D) (hM : IsCompletion G X (C ∩ X) D M) :
    ((C ∩ X) ∪ D ∪ M).card + (C ∩ X).card ≤ C.card + X.card := by
  have h1 := lower_bound G X C D hC hD
  have hMsub : M ⊆ X \ (C ∩ X) := by
    intro x hx
    have := hM.1 x hx
    exact mem_sdiff.2 ⟨this.1, this.2.1⟩
  have h2 : M.card ≤ (X \ (C ∩ X)).card := card_le_card hMsub
  have h3 : (X \ (C ∩ X)).card + (C ∩ X).card = X.card :=
    Finset.card_sdiff_add_card_eq_card inter_subset_right
  have h4 : ((C ∩ X) ∪ D ∪ M).card ≤ (C ∩ X).card + D.card + M.card :=
    (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
  omega

end Iris

/-!
# The certified candidate `c0`

For every independent set `I ⊆ X` the candidate `c0` forms the choice `(I, D, M)` of `IsChoice` and
keeps the smallest `I ∪ D ∪ M` (`IsC0Output`). It is an independent dominating set (`c0_isIDS`)
with at most `|C| + |X|` vertices for every independent dominating set `C` (`c0_additive`),
`|I| + |D|` of a choice that minimises it is a lower bound on `|C|` (`c0_lower_bound`), and the two
are at most `|X|` apart (`c0_gap`). With a modulator of at most `ε|C|` vertices the cover has at
most `(1 + ε)|C|` vertices (`one_plus_eps`). `forest_free` states that the part of `G` solved by the
forest dynamic program is a forest when `G - X` is.
-/

namespace Iris

open Finset

variable {V : Type*} [DecidableEq V]

/-- `T` is the output of `c0`: the union of a choice that minimises `|I ∪ D ∪ M|` over the choices
of every independent `I ⊆ X`. -/
def IsC0Output (G : SimpleGraph V) (X I D M T : Finset V) : Prop :=
  IsChoice G X I D M ∧ T = I ∪ D ∪ M ∧
    ∀ I' D' M', IsChoice G X I' D' M' → T.card ≤ (I' ∪ D' ∪ M').card

/-- `I ∪ D` has the fewest vertices among the choices: `|I| + |D|` is the certified lower bound. -/
def IsLowerChoice (G : SimpleGraph V) (X I D M : Finset V) : Prop :=
  IsChoice G X I D M ∧ ∀ I' D' M', IsChoice G X I' D' M' → I.card + D.card ≤ I'.card + D'.card

/-- The output of `c0` is an independent dominating set of `G`. -/
theorem c0_isIDS (G : SimpleGraph V) (X I D M T : Finset V) (h : IsC0Output G X I D M T) :
    IsIDS G T := by
  obtain ⟨⟨hI, -, hD, hM⟩, rfl, -⟩ := h
  exact choice_isIDS G X I D M hI hD.1 hM

/-- Every independent dominating set `C` gives a choice at `I = C ∩ X`. -/
theorem exists_choice_of_ids (G : SimpleGraph V) (X C : Finset V) (hC : IsIDS G C) :
    ∃ D M, IsChoice G X (C ∩ X) D M := by
  obtain ⟨D, hD⟩ := exists_minForestSol G X (C ∩ X) (C \ X) (forestSol_of_ids G X C hC)
  obtain ⟨M, hM⟩ := exists_completion G X (C ∩ X) D
  exact ⟨D, M, fun u hu v hv => hC.1 u (mem_of_mem_inter_left hu) v (mem_of_mem_inter_left hv),
    inter_subset_right, hD, hM⟩

/-- The output of `c0` has at most `|C| + |X|` vertices, for every independent dominating set `C`. -/
theorem c0_additive (G : SimpleGraph V) (X I D M T C : Finset V) (h : IsC0Output G X I D M T)
    (hC : IsIDS G C) : T.card ≤ C.card + X.card := by
  obtain ⟨D', M', hch⟩ := exists_choice_of_ids G X C hC
  have h1 := h.2.2 _ D' M' hch
  have h2 := choice_card_le G X C D' M' hC hch.2.2.1 hch.2.2.2
  omega

/-- The certified lower bound: `|I| + |D| ≤ |C|` for every independent dominating set `C`. -/
theorem c0_lower_bound (G : SimpleGraph V) (X I D M C : Finset V) (h : IsLowerChoice G X I D M)
    (hC : IsIDS G C) : I.card + D.card ≤ C.card := by
  obtain ⟨D', M', hch⟩ := exists_choice_of_ids G X C hC
  have h1 := h.2 _ D' M' hch
  have h2 := lower_bound G X C D' hC hch.2.2.1
  omega

/-- The output of `c0` is at most `|X|` above the certified lower bound. -/
theorem c0_gap (G : SimpleGraph V) (X I D M T I0 D0 M0 : Finset V) (h : IsC0Output G X I D M T)
    (h0 : IsLowerChoice G X I0 D0 M0) : T.card ≤ (I0.card + D0.card) + X.card := by
  have h1 := h.2.2 I0 D0 M0 h0.1
  have h2 : (I0 ∪ D0 ∪ M0).card ≤ I0.card + D0.card + M0.card :=
    (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
  have h3 : M0.card ≤ X.card := by
    refine card_le_card (fun x hx => ?_)
    exact (h0.1.2.2.2.1 x hx).1
  omega

/-- Ratio form, for `|C| > 0`. -/
theorem c0_ratio (G : SimpleGraph V) (X I D M T C : Finset V) (h : IsC0Output G X I D M T)
    (hC : IsIDS G C) (hpos : 0 < C.card) :
    (T.card : ℚ) ≤ (1 + (X.card : ℚ) / C.card) * C.card := by
  have h1 : (T.card : ℚ) ≤ C.card + X.card := by exact_mod_cast c0_additive G X I D M T C h hC
  have hc : (0 : ℚ) < C.card := by exact_mod_cast hpos
  have : (1 + (X.card : ℚ) / C.card) * C.card = C.card + X.card := by
    field_simp
  linarith

/-- A modulator of at most `ε|C|` vertices gives at most `(1 + ε)|C|`. -/
theorem one_plus_eps (G : SimpleGraph V) (X I D M T C : Finset V) (ε : ℚ)
    (h : IsC0Output G X I D M T) (hC : IsIDS G C) (hX : (X.card : ℚ) ≤ ε * C.card) :
    (T.card : ℚ) ≤ (1 + ε) * C.card := by
  have h1 : (T.card : ℚ) ≤ C.card + X.card := by exact_mod_cast c0_additive G X I D M T C h hC
  linarith

/-- If the output exceeds `(1 + ε)|C|`, the modulator has more than `ε|C|` vertices. -/
theorem modulator_large_of_not_one_plus_eps (G : SimpleGraph V) (X I D M T C : Finset V) (ε : ℚ)
    (h : IsC0Output G X I D M T) (hC : IsIDS G C)
    (hbad : (1 + ε) * (C.card : ℚ) < (T.card : ℚ)) : ε * (C.card : ℚ) < (X.card : ℚ) := by
  have h1 : (T.card : ℚ) ≤ C.card + X.card := by exact_mod_cast c0_additive G X I D M T C h hC
  linarith

/-- An ensemble that keeps a set no larger than the output of `c0` inherits its guarantee. -/
theorem one_plus_eps_of_ensemble_choice (G : SimpleGraph V) (X I D M T0 S C : Finset V) (ε : ℚ)
    (h : IsC0Output G X I D M T0) (hle : S.card ≤ T0.card) (hC : IsIDS G C)
    (hX : (X.card : ℚ) ≤ ε * C.card) : (S.card : ℚ) ≤ (1 + ε) * C.card := by
  have h1 : (T0.card : ℚ) ≤ (1 + ε) * C.card := one_plus_eps G X I D M T0 C ε h hC hX
  have h2 : (S.card : ℚ) ≤ T0.card := by exact_mod_cast hle
  linarith

omit [DecidableEq V] in
/-- The part of `G` solved by the forest dynamic program is a forest when `G - X` is. -/
theorem forest_free (G : SimpleGraph V) (X I : Finset V) (h : ForestOutside G X) :
    (G.induce {v | Free G X I v}).IsAcyclic := by
  let f : G.induce {v | Free G X I v} →g G.induce {v | v ∉ X} :=
    { toFun := fun v => ⟨v.1, v.2.1⟩
      map_rel' := fun hr => hr }
  exact SimpleGraph.IsAcyclic.comap f (fun a b hab => Subtype.ext (Subtype.mk.inj hab)) h

/-- `T` is the output of the guided choices: the smallest `I ∪ D ∪ M` over the choices whose
independent set `I` belongs to the family `Is` (the parts inside `X` proposed by other strategies). -/
def IsGuidedOutput (G : SimpleGraph V) (X : Finset V) (Is : List (Finset V)) (T : Finset V) :
    Prop :=
  (∃ I D M, I ∈ Is ∧ IsChoice G X I D M ∧ T = I ∪ D ∪ M) ∧
    ∀ I ∈ Is, ∀ D M, IsChoice G X I D M → T.card ≤ (I ∪ D ∪ M).card

/-- The guided output is an independent dominating set. -/
theorem guided_isIDS (G : SimpleGraph V) (X : Finset V) (Is : List (Finset V)) (T : Finset V)
    (h : IsGuidedOutput G X Is T) : IsIDS G T := by
  obtain ⟨I, D, M, -, ⟨hI, -, hD, hM⟩, rfl⟩ := h.1
  exact choice_isIDS G X I D M hI hD.1 hM

/-- If the part `C ∩ X` of an independent dominating set `C` is among the guided choices, the
guided output has at most `|C| + |X|` vertices. -/
theorem guided_additive (G : SimpleGraph V) (X : Finset V) (Is : List (Finset V)) (T C : Finset V)
    (h : IsGuidedOutput G X Is T) (hC : IsIDS G C) (hmem : C ∩ X ∈ Is) :
    T.card ≤ C.card + X.card := by
  obtain ⟨D, M, hch⟩ := exists_choice_of_ids G X C hC
  have h1 := h.2 _ hmem D M hch
  have h2 := choice_card_le G X C D M hC hch.2.2.1 hch.2.2.2
  omega

end Iris

/-!
# Formula graphs are almost-trees

A formula in conjunctive normal form over the variables `Fin N` has `q` clauses `cl i`, each a
finset of literals `(j, b)` (`b = true` for `x_j`, `b = false` for `¬x_j`). The graph
`formulaGraph cl t` has one vertex per literal and `t` copies of every clause; the two literals of a
variable are adjacent, and every copy of a clause is adjacent to its literals.

The literal vertices `litSet` form a feedback vertex set with `2N` vertices: the clause vertices are
pairwise non-adjacent (`literals_forest`). A satisfying assignment gives an independent dominating
set of `N` vertices (`assign_isIDS`, `card_assignSet`); an independent dominating set that contains a
copy of a clause contains all `t` of them (`clause_copies`), hence has at least `t` vertices; an
independent dominating set with fewer than `t` vertices contains no clause vertex and is a
satisfying assignment (`decode_of_card_lt`). So every multiplicative guarantee `ρ` with `ρN < t`, and
every additive guarantee `i(G) + c|X|` with `N + c(2N) < t`, decides satisfiability
(`ratio_decides`, `additive_decides`).
-/

namespace Iris

open Finset

/-- A literal: a variable and a sign. -/
abbrev Lit (N : ℕ) := Fin N × Bool

/-- Vertices of the formula graph: literals, and copies `(i, r)` of the clauses. -/
abbrev FVertex (N q t : ℕ) := Lit N ⊕ (Fin q × Fin t)

/-- Adjacency of the formula graph. -/
def FormulaRel {N q t : ℕ} (cl : Fin q → Finset (Lit N)) : FVertex N q t → FVertex N q t → Prop
  | .inl a, .inl b => a.1 = b.1 ∧ a.2 ≠ b.2
  | .inr c, .inl b => b ∈ cl c.1
  | .inl a, .inr c => a ∈ cl c.1
  | .inr _, .inr _ => False

/-- The graph of a formula with `t` copies of every clause. -/
def formulaGraph {N q : ℕ} (cl : Fin q → Finset (Lit N)) (t : ℕ) : SimpleGraph (FVertex N q t) where
  Adj := FormulaRel cl
  symm := ⟨by
    rintro (a | a) (b | b) h <;> simp only [FormulaRel] at h ⊢
    · exact ⟨h.1.symm, h.2.symm⟩
    · exact h
    · exact h⟩
  loopless := ⟨by
    rintro (_ | _) h <;> simp [FormulaRel] at h⟩

/-- `τ` satisfies the formula: every clause has a literal made true by `τ`. -/
def Satisfies {N q : ℕ} (cl : Fin q → Finset (Lit N)) (τ : Fin N → Bool) : Prop :=
  ∀ i, ∃ ℓ ∈ cl i, τ ℓ.1 = ℓ.2

/-- The literal vertices. -/
def litSet (N q t : ℕ) : Finset (FVertex N q t) :=
  (univ : Finset (Lit N)).map Function.Embedding.inl

/-- The literal vertices of the literals made true by `τ`. -/
def assignSet {N : ℕ} (q t : ℕ) (τ : Fin N → Bool) : Finset (FVertex N q t) :=
  (univ : Finset (Fin N)).image (fun j => Sum.inl (j, τ j))

/-- The assignment read off a set of vertices: `x_j` is true when its literal vertex is in `D`. -/
def readAssign {N q t : ℕ} (D : Finset (FVertex N q t)) : Fin N → Bool :=
  fun j => decide (Sum.inl (j, true) ∈ D)

variable {N q t : ℕ} (cl : Fin q → Finset (Lit N))

theorem adj_iff (u v : FVertex N q t) : (formulaGraph cl t).Adj u v ↔ FormulaRel cl u v := Iff.rfl

theorem mem_assignSet (τ : Fin N → Bool) (v : FVertex N q t) :
    v ∈ assignSet q t τ ↔ ∃ j, Sum.inl (j, τ j) = v := by
  simp [assignSet]

theorem card_litSet : (litSet N q t).card = 2 * N := by
  simp [litSet, Fintype.card_prod, mul_comm]

theorem card_assignSet (τ : Fin N → Bool) : (assignSet q t τ).card = N := by
  rw [assignSet, card_image_of_injective _ (fun a b h => (Prod.mk.inj (Sum.inl_injective h)).1)]
  simp

/-- The literal vertices form a feedback vertex set: the clause vertices are pairwise
non-adjacent, so the rest of the graph is a forest. -/
theorem literals_forest : ForestOutside (formulaGraph cl t) (litSet N q t) := by
  refine SimpleGraph.IsAcyclic.anti (G' := ⊥) ?_ SimpleGraph.isAcyclic_bot
  rintro ⟨a, ha⟩ ⟨b, hb⟩ h
  have ha' : a ∉ litSet N q t := ha
  have hb' : b ∉ litSet N q t := hb
  have h' : FormulaRel cl a b := h
  rcases a with a | a
  · exact absurd (by simp [litSet]) ha'
  rcases b with b | b
  · exact absurd (by simp [litSet]) hb'
  exact h'.elim

/-- A satisfying assignment gives an independent dominating set with `N` vertices. -/
theorem assign_isIDS (τ : Fin N → Bool) (hτ : Satisfies cl τ) :
    IsIDS (formulaGraph cl t) (assignSet q t τ) := by
  refine ⟨?_, ?_⟩
  · intro u hu v hv huv
    obtain ⟨j, rfl⟩ := (mem_assignSet τ u).1 hu
    obtain ⟨j', rfl⟩ := (mem_assignSet τ v).1 hv
    obtain ⟨h1, h2⟩ := (adj_iff cl _ _).1 huv
    simp only at h1 h2
    subst h1
    exact h2 rfl
  · rintro (⟨j, b⟩ | ⟨i, r⟩)
    · by_cases hb : τ j = b
      · left
        exact (mem_assignSet τ _).2 ⟨j, by rw [hb]⟩
      · right
        refine ⟨Sum.inl (j, τ j), (mem_assignSet τ _).2 ⟨j, rfl⟩, ?_⟩
        exact (adj_iff cl _ _).2 ⟨rfl, hb⟩
    · right
      obtain ⟨ℓ, hℓ, htrue⟩ := hτ i
      refine ⟨Sum.inl (ℓ.1, τ ℓ.1), (mem_assignSet τ _).2 ⟨ℓ.1, rfl⟩, ?_⟩
      refine (adj_iff cl _ _).2 ?_
      show (ℓ.1, τ ℓ.1) ∈ cl i
      rw [htrue]
      exact hℓ

/-- An independent dominating set that contains one copy of a clause contains all of them. -/
theorem clause_copies {D : Finset (FVertex N q t)} (hD : IsIDS (formulaGraph cl t) D)
    {i : Fin q} {r : Fin t} (hr : Sum.inr (i, r) ∈ D) (s : Fin t) : Sum.inr (i, s) ∈ D := by
  rcases hD.2 (Sum.inr (i, s)) with h | ⟨u, hu, hus⟩
  · exact h
  · exfalso
    have hus' : FormulaRel cl u (Sum.inr (i, s)) := hus
    rcases u with ℓ | c
    · have hℓ : ℓ ∈ cl i := hus'
      exact hD.1 _ hu _ hr ((adj_iff cl _ _).2 hℓ)
    · exact hus'.elim

/-- An independent dominating set that contains a clause vertex has at least `t` vertices. -/
theorem card_ge_of_clause {D : Finset (FVertex N q t)} (hD : IsIDS (formulaGraph cl t) D)
    {i : Fin q} {r : Fin t} (hr : Sum.inr (i, r) ∈ D) : t ≤ D.card := by
  have hsub : (univ : Finset (Fin t)).image (fun s => (Sum.inr (i, s) : FVertex N q t)) ⊆ D := by
    intro v hv
    simp only [mem_image, mem_univ, true_and] at hv
    obtain ⟨s, rfl⟩ := hv
    exact clause_copies cl hD hr s
  have h1 := card_le_card hsub
  rw [card_image_of_injective _ (fun a b h => by simpa using h)] at h1
  simpa using h1

/-- An independent dominating set with no clause vertex is a satisfying assignment. -/
theorem decode (ht : 0 < t) {D : Finset (FVertex N q t)} (hD : IsIDS (formulaGraph cl t) D)
    (hno : ∀ c, Sum.inr c ∉ D) : Satisfies cl (readAssign D) := by
  intro i
  rcases hD.2 (Sum.inr (i, ⟨0, ht⟩)) with h | ⟨u, hu, hui⟩
  · exact absurd h (hno _)
  have hui' : FormulaRel cl u (Sum.inr (i, ⟨0, ht⟩)) := hui
  rcases u with ⟨j, b⟩ | c
  · have hmem : (j, b) ∈ cl i := hui'
    refine ⟨(j, b), hmem, ?_⟩
    cases b with
    | true => simp [readAssign, hu]
    | false =>
      have hnot : Sum.inl (j, true) ∉ D := by
        intro hT
        exact hD.1 _ hu _ hT ((adj_iff cl _ _).2 ⟨rfl, by simp⟩)
      simp [readAssign, hnot]
  · exact hui'.elim

/-- An independent dominating set with fewer than `t` vertices is a satisfying assignment. -/
theorem decode_of_card_lt (ht : 0 < t) {D : Finset (FVertex N q t)}
    (hD : IsIDS (formulaGraph cl t) D) (hlt : D.card < t) : Satisfies cl (readAssign D) := by
  refine decode cl ht hD (fun c hc => ?_)
  have := card_ge_of_clause cl hD (r := c.2) (i := c.1) hc
  omega

/-- If the formula is unsatisfiable, every independent dominating set has at least `t` vertices. -/
theorem unsat_card (ht : 0 < t) (hun : ¬ ∃ τ, Satisfies cl τ) {D : Finset (FVertex N q t)}
    (hD : IsIDS (formulaGraph cl t) D) : t ≤ D.card := by
  by_contra h
  exact hun ⟨_, decode_of_card_lt cl ht hD (by omega)⟩

/-- A set within a factor `ρ` of every independent dominating set decides satisfiability when
`ρN < t`: the formula is satisfiable exactly when the set has fewer than `t` vertices. -/
theorem ratio_decides (ρ : ℕ) (hρ : ρ * N < t) {S : Finset (FVertex N q t)}
    (hS : IsIDS (formulaGraph cl t) S)
    (hbound : ∀ C : Finset (FVertex N q t), IsIDS (formulaGraph cl t) C → S.card ≤ ρ * C.card) :
    (∃ τ, Satisfies cl τ) ↔ S.card < t := by
  constructor
  · rintro ⟨τ, hτ⟩
    have h1 := hbound _ (assign_isIDS cl τ hτ)
    rw [card_assignSet] at h1
    omega
  · intro hlt
    exact ⟨_, decode_of_card_lt cl (by omega) hS hlt⟩

/-- A set within `i(G) + c|X|` of every independent dominating set, `X` the literal vertices,
decides satisfiability when `N + c(2N) < t`. -/
theorem additive_decides (c : ℕ) (hc : N + c * (2 * N) < t) {S : Finset (FVertex N q t)}
    (hS : IsIDS (formulaGraph cl t) S)
    (hbound : ∀ C : Finset (FVertex N q t), IsIDS (formulaGraph cl t) C →
      S.card ≤ C.card + c * (litSet N q t).card) :
    (∃ τ, Satisfies cl τ) ↔ S.card < t := by
  rw [card_litSet] at hbound
  constructor
  · rintro ⟨τ, hτ⟩
    have h1 := hbound _ (assign_isIDS cl τ hτ)
    rw [card_assignSet] at h1
    omega
  · intro hlt
    exact ⟨_, decode_of_card_lt cl (by omega) hS hlt⟩

/-- At the independent set `I` of a satisfying assignment, the forest part is empty: no clause
vertex is free and no literal vertex is pending, so the choice is `(I, ∅, ∅)`. -/
theorem assign_choice [DecidableEq (FVertex N q t)] (τ : Fin N → Bool) (hτ : Satisfies cl τ) :
    IsChoice (formulaGraph cl t) (litSet N q t) (assignSet q t τ) ∅ ∅ := by
  refine ⟨(assign_isIDS cl τ hτ).1, ?_, ⟨⟨by simp, by simp [IsIndependent], ?_⟩, ?_⟩, ?_⟩
  · intro v hv
    obtain ⟨j, rfl⟩ := (mem_assignSet τ v).1 hv
    simp [litSet]
  · rintro v ⟨hvX, hvI⟩
    exfalso
    rcases v with ℓ | ⟨i, r⟩
    · exact hvX (by simp [litSet])
    · obtain ⟨ℓ, hℓ, htrue⟩ := hτ i
      refine hvI _ ((mem_assignSet τ _).2 ⟨ℓ.1, rfl⟩) ((adj_iff cl _ _).2 ?_)
      show (ℓ.1, τ ℓ.1) ∈ cl i
      rw [htrue]
      exact hℓ
  · intro D' _
    simp
  · refine ⟨by simp, by simp [IsIndependent], ?_⟩
    rintro x ⟨hxX, hxI, hxn⟩
    exfalso
    rcases x with ⟨j, b⟩ | c
    · have hb : τ j ≠ b := by
        intro h
        exact hxI ((mem_assignSet τ _).2 ⟨j, by rw [h]⟩)
      exact hxn (Sum.inl (j, τ j)) (mem_union_left _ ((mem_assignSet τ _).2 ⟨j, rfl⟩))
        ((adj_iff cl _ _).2 ⟨rfl, hb⟩)
    · simp [litSet] at hxX

/-- On a formula graph with `N < t`, the output `T` of `c0` with the literal vertices as the
modulator has at most `N` vertices exactly when the formula is satisfiable. -/
theorem c0_decides [DecidableEq (FVertex N q t)] (hN : N < t) {I D M T : Finset (FVertex N q t)}
    (h : IsC0Output (formulaGraph cl t) (litSet N q t) I D M T) :
    (∃ τ, Satisfies cl τ) ↔ T.card ≤ N := by
  constructor
  · rintro ⟨τ, hτ⟩
    have h1 := h.2.2 _ _ _ (assign_choice cl τ hτ)
    simp only [union_empty, card_assignSet] at h1
    exact h1
  · intro hT
    by_contra hun
    have := unsat_card cl (by omega) hun (c0_isIDS _ _ _ _ _ _ h)
    omega

end Iris

/-!
# Independent dominating sets without forbidden vertices

SatyPy runs the search of its subpackage `satypy.siriaisa` with the clause vertices forbidden
(`find_independent_dominating_set(..., forbidden=...)`). `clauseSet N q t` is the set of the clause
vertices of `formulaGraph cl t`, and `IsForbiddenIDS G F S` says that `S` is an independent
dominating set of `G` with no vertex of `F`.

For every `t`, the set `assignSet q t τ` of a satisfying assignment `τ` is an independent dominating
set without clause vertices (`forbidden_of_sat`). For `t > 0`, an independent dominating set without
clause vertices is `assignSet q t τ` for the satisfying assignment `τ = readAssign S`
(`sat_of_forbidden`), so such a set exists exactly when the formula is satisfiable
(`forbidden_iff_sat`); it has `N` vertices (`forbidden_card`), and `τ ↦ assignSet q t τ` is injective
(`assignSet_injective`). The vertices left undominated by `assignSet q t τ` are exactly the copies
of the clauses that `τ` falsifies (`assign_undominated_iff`). A formula is satisfiable exactly when it
has a satisfying assignment that makes true some literal of a given clause (`branch_split`).
-/

namespace Iris

open Finset

/-- `S` is an independent dominating set of `G` without vertices of `F`. -/
def IsForbiddenIDS {V : Type*} (G : SimpleGraph V) (F S : Finset V) : Prop :=
  IsIDS G S ∧ ∀ v ∈ S, v ∉ F

/-- The clause vertices of the formula graph. -/
def clauseSet (N q t : ℕ) : Finset (FVertex N q t) :=
  (univ : Finset (Fin q × Fin t)).map Function.Embedding.inr

variable {N q t : ℕ} (cl : Fin q → Finset (Lit N))

theorem mem_clauseSet (v : FVertex N q t) : v ∈ clauseSet N q t ↔ ∃ c, v = Sum.inr c := by
  constructor
  · intro h
    simp only [clauseSet, mem_map, mem_univ, true_and, Function.Embedding.inr_apply] at h
    obtain ⟨c, rfl⟩ := h
    exact ⟨c, rfl⟩
  · rintro ⟨c, rfl⟩
    simp [clauseSet]

/-- An independent dominating set without clause vertices holds exactly one literal vertex of every
variable. -/
theorem lit_true_iff {D : Finset (FVertex N q t)} (hD : IsIDS (formulaGraph cl t) D)
    (hno : ∀ c, Sum.inr c ∉ D) (j : Fin N) :
    Sum.inl (j, true) ∈ D ↔ Sum.inl (j, false) ∉ D := by
  constructor
  · intro hT hF
    exact hD.1 _ hT _ hF ((adj_iff cl _ _).2 ⟨rfl, by simp⟩)
  · intro hF
    rcases hD.2 (Sum.inl (j, true)) with h | ⟨u, hu, hadj⟩
    · exact h
    · have hadj' : FormulaRel cl u (Sum.inl (j, true)) := hadj
      rcases u with ⟨a, b⟩ | c
      · obtain ⟨h1, h2⟩ := hadj'
        simp only at h1 h2
        subst h1
        cases b
        · exact absurd hu hF
        · exact absurd rfl h2
      · exact absurd hu (hno c)

/-- An independent dominating set without clause vertices is the set of the literals made true by
the assignment that it defines. -/
theorem eq_assignSet_of_noClause {D : Finset (FVertex N q t)} (hD : IsIDS (formulaGraph cl t) D)
    (hno : ∀ c, Sum.inr c ∉ D) : D = assignSet q t (readAssign D) := by
  ext v
  rw [mem_assignSet]
  rcases v with ⟨j, b⟩ | c
  · constructor
    · intro hv
      refine ⟨j, ?_⟩
      cases b with
      | true => simp [readAssign, hv]
      | false =>
        have : Sum.inl (j, true) ∉ D := fun hT => (lit_true_iff cl hD hno j).1 hT hv
        simp [readAssign, this]
    · rintro ⟨j', e⟩
      simp only [Sum.inl.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      by_cases hT : Sum.inl (j', true) ∈ D
      · simp [readAssign, hT]
      · have hF : Sum.inl (j', false) ∈ D := by
          by_contra hF
          exact hT ((lit_true_iff cl hD hno j').2 hF)
        simp [readAssign, hT, hF]
  · constructor
    · intro hv
      exact absurd hv (hno c)
    · rintro ⟨j', e⟩
      exact absurd e (by simp)

/-- The set of a satisfying assignment is an independent dominating set without clause vertices. -/
theorem forbidden_of_sat (τ : Fin N → Bool) (hτ : Satisfies cl τ) :
    IsForbiddenIDS (formulaGraph cl t) (clauseSet N q t) (assignSet q t τ) := by
  refine ⟨assign_isIDS cl τ hτ, fun v hv hF => ?_⟩
  obtain ⟨j, rfl⟩ := (mem_assignSet τ v).1 hv
  obtain ⟨c, hc⟩ := (mem_clauseSet _).1 hF
  exact absurd hc (by simp)

/-- An independent dominating set without clause vertices is the set of a satisfying assignment. -/
theorem sat_of_forbidden (ht : 0 < t) {S : Finset (FVertex N q t)}
    (hS : IsForbiddenIDS (formulaGraph cl t) (clauseSet N q t) S) :
    Satisfies cl (readAssign S) ∧ S = assignSet q t (readAssign S) := by
  have hno : ∀ c, Sum.inr c ∉ S := fun c hc => hS.2 _ hc ((mem_clauseSet _).2 ⟨c, rfl⟩)
  exact ⟨decode cl ht hS.1 hno, eq_assignSet_of_noClause cl hS.1 hno⟩

/-- The formula graph has an independent dominating set without clause vertices exactly when the
formula is satisfiable. -/
theorem forbidden_iff_sat (ht : 0 < t) :
    (∃ S, IsForbiddenIDS (formulaGraph cl t) (clauseSet N q t) S) ↔ ∃ τ, Satisfies cl τ := by
  constructor
  · rintro ⟨S, hS⟩
    exact ⟨_, (sat_of_forbidden cl ht hS).1⟩
  · rintro ⟨τ, hτ⟩
    exact ⟨_, forbidden_of_sat cl τ hτ⟩

/-- An independent dominating set without clause vertices has `N` vertices. -/
theorem forbidden_card {S : Finset (FVertex N q t)}
    (hS : IsForbiddenIDS (formulaGraph cl t) (clauseSet N q t) S) : S.card = N := by
  have hno : ∀ c, Sum.inr c ∉ S := fun c hc => hS.2 _ hc ((mem_clauseSet _).2 ⟨c, rfl⟩)
  rw [eq_assignSet_of_noClause cl hS.1 hno, card_assignSet]

/-- The set of an assignment determines the assignment. -/
theorem assignSet_injective (τ σ : Fin N → Bool) (h : assignSet q t τ = assignSet q t σ) :
    τ = σ := by
  funext j
  have hmem : (Sum.inl (j, τ j) : FVertex N q t) ∈ assignSet q t σ := by
    rw [← h]
    exact (mem_assignSet τ _).2 ⟨j, rfl⟩
  obtain ⟨j', e⟩ := (mem_assignSet σ _).1 hmem
  simp only [Sum.inl.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, e2⟩ := e
  exact e2.symm

/-- The vertices that the set of an assignment `τ` leaves undominated are exactly the copies of the
clauses that `τ` falsifies. -/
theorem assign_undominated_iff (τ : Fin N → Bool) (v : FVertex N q t) :
    (v ∉ assignSet q t τ ∧ ∀ u ∈ assignSet q t τ, ¬ (formulaGraph cl t).Adj u v) ↔
      ∃ i r, v = Sum.inr (i, r) ∧ ∀ ℓ ∈ cl i, τ ℓ.1 ≠ ℓ.2 := by
  rcases v with ⟨j, b⟩ | ⟨i, r⟩
  · constructor
    · rintro ⟨hnot, hadj⟩
      exfalso
      by_cases hb : τ j = b
      · exact hnot ((mem_assignSet τ _).2 ⟨j, by rw [hb]⟩)
      · exact hadj (Sum.inl (j, τ j)) ((mem_assignSet τ _).2 ⟨j, rfl⟩)
          ((adj_iff cl _ _).2 ⟨rfl, hb⟩)
    · rintro ⟨i, r, e, -⟩
      exact absurd e (by simp)
  · constructor
    · rintro ⟨-, hadj⟩
      refine ⟨i, r, rfl, fun ℓ hℓ heq => ?_⟩
      refine hadj (Sum.inl (ℓ.1, τ ℓ.1)) ((mem_assignSet τ _).2 ⟨ℓ.1, rfl⟩) ((adj_iff cl _ _).2 ?_)
      show (ℓ.1, τ ℓ.1) ∈ cl i
      rw [heq]
      exact hℓ
    · rintro ⟨i', r', e, hfals⟩
      simp only [Sum.inr.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      refine ⟨fun hv => ?_, fun u hu hadj => ?_⟩
      · obtain ⟨j, e⟩ := (mem_assignSet τ _).1 hv
        exact absurd e (by simp)
      · obtain ⟨j, rfl⟩ := (mem_assignSet τ u).1 hu
        have hmem : (j, τ j) ∈ cl i := (adj_iff cl _ _).1 hadj
        exact hfals _ hmem rfl

/-- Branching on a clause is exact: the formula is satisfiable exactly when it has a satisfying
assignment that makes true some literal of the clause. -/
theorem branch_split (i : Fin q) :
    (∃ τ, Satisfies cl τ) ↔ ∃ ℓ ∈ cl i, ∃ τ, Satisfies cl τ ∧ τ ℓ.1 = ℓ.2 := by
  constructor
  · rintro ⟨τ, hτ⟩
    obtain ⟨ℓ, hℓ, htrue⟩ := hτ i
    exact ⟨ℓ, hℓ, τ, hτ, htrue⟩
  · rintro ⟨-, -, τ, hτ, -⟩
    exact ⟨τ, hτ⟩

end Iris

/-!
# Siriaisa on the graph with clause copies

When its search fails, SatyPy runs Siriaisa on `formulaGraph cl t` with `t = W` copies of every
clause, `W` the largest clause size, the `2N` literal vertices as the feedback vertex set of `c0`
and `N` as the lower bound. The graph has `2N + qt` vertices (`card_vertices`). For clauses of at
most `t` literals that never hold both literals of a variable, an independent dominating set that
contains a clause copy has at least `t + N` vertices (`copies_card_ge`), so one with at most `N`
vertices is the set of a satisfying assignment (`copies_decode`), and on an unsatisfiable formula
every independent dominating set has at least `t + N` vertices (`unsat_card_ge`).

`IsSiriaisaOutput` and `IsGuidedSiriaisaOutput` record the properties of the output `c18` of
Siriaisa that the proofs use: an independent dominating set no larger than the output of `c0`
(enumerating every independent subset of the feedback vertex set, or the guided choices of the
linear-time configuration), with one vertex when the graph has an independent dominating set of at
most one vertex. Then the output has at most `N` vertices exactly when the formula is satisfiable
(`siriaisa_copies`), and in the linear-time configuration an output with at most `N` vertices is a
satisfying assignment, and the output has at most `N` vertices when the set of a satisfying
assignment is a guided choice (`guided_siriaisa_copies`).
-/

namespace Iris

open Finset

section Output

variable {V : Type*} [DecidableEq V]

/-- `S` has the properties of the output `c18` of Siriaisa with `c0` enumerating every independent
subset of `X`. -/
def IsSiriaisaOutput (G : SimpleGraph V) (X S : Finset V) : Prop :=
  IsIDS G S ∧ (∃ I D M T, IsC0Output G X I D M T ∧ S.card ≤ T.card) ∧
    ((∃ C1, IsIDS G C1 ∧ C1.card ≤ 1) → S.card ≤ 1)

/-- `S` has the properties of the output `c18` of Siriaisa in the linear-time configuration, in which
`c0` takes the guided choices `Is`. -/
def IsGuidedSiriaisaOutput (G : SimpleGraph V) (X : Finset V) (Is : List (Finset V)) (S : Finset V) :
    Prop :=
  IsIDS G S ∧ (∃ T, IsGuidedOutput G X Is T ∧ S.card ≤ T.card) ∧
    ((∃ C1, IsIDS G C1 ∧ C1.card ≤ 1) → S.card ≤ 1)

end Output

/-- The number of vertices of the formula graph with `t` copies of every clause. -/
theorem card_vertices (N q t : ℕ) : Fintype.card (FVertex N q t) = 2 * N + q * t := by
  simp [Fintype.card_sum, Fintype.card_prod]
  ring

variable {N q t : ℕ} (cl : Fin q → Finset (Lit N))

/-- For clauses of at most `t` literals that never hold both literals of a variable, an independent
dominating set that contains a clause copy has at least `t + N` vertices. -/
theorem copies_card_ge (hW : ∀ i, (cl i).card ≤ t)
    (hcl : ∀ i j, (j, true) ∈ cl i → (j, false) ∉ cl i)
    {D : Finset (FVertex N q t)} (hD : IsIDS (formulaGraph cl t) D)
    (hc : ∃ c, Sum.inr c ∈ D) : t + N ≤ D.card := by
  classical
  -- the clauses with a copy in `D`
  let H : Finset (Fin q) := univ.filter (fun i => ∃ r, (Sum.inr (i, r) : FVertex N q t) ∈ D)
  have hH : ∀ i ∈ H, ∀ r, (Sum.inr (i, r) : FVertex N q t) ∈ D := by
    intro i hi r
    obtain ⟨r0, hr0⟩ := (mem_filter.1 hi).2
    exact clause_copies cl hD hr0 r
  have hk : 1 ≤ H.card := by
    obtain ⟨c, hc⟩ := hc
    exact card_pos.2 ⟨c.1, mem_filter.2 ⟨mem_univ _, c.2, hc⟩⟩
  -- the variables with no literal vertex in `D`
  let Λ : Finset (Fin N) :=
    univ.filter (fun j => (Sum.inl (j, true) : FVertex N q t) ∉ D ∧ Sum.inl (j, false) ∉ D)
  -- a missing literal vertex is dominated by a copy of a clause of `H` that contains the literal
  have hwit : ∀ j ∈ Λ, ∀ b : Bool, ∃ i ∈ H, (j, b) ∈ cl i := by
    intro j hj b
    obtain ⟨hT, hF⟩ := (mem_filter.1 hj).2
    have hnot : (Sum.inl (j, b) : FVertex N q t) ∉ D := by cases b <;> assumption
    rcases hD.2 (Sum.inl (j, b)) with h | ⟨u, hu, hadj⟩
    · exact absurd h hnot
    · have hadj' : FormulaRel cl u (Sum.inl (j, b)) := hadj
      rcases u with ⟨a, b'⟩ | ⟨i, r⟩
      · obtain ⟨h1, h2⟩ := hadj'
        simp only at h1 h2
        subst h1
        cases b <;> cases b' <;> simp_all
      · exact ⟨i, mem_filter.2 ⟨mem_univ _, r, hu⟩, hadj'⟩
  -- clause part
  let A : Finset (FVertex N q t) := (H ×ˢ (univ : Finset (Fin t))).image Sum.inr
  have hA : A ⊆ D := by
    intro v hv
    simp only [A, mem_image, mem_product, mem_univ, and_true] at hv
    obtain ⟨⟨i, r⟩, hi, rfl⟩ := hv
    exact hH i hi r
  have hAcard : A.card = H.card * t := by
    rw [card_image_of_injective _ Sum.inr_injective, card_product, card_univ, Fintype.card_fin]
  -- literal part
  let f : Fin N → FVertex N q t := fun j =>
    if (Sum.inl (j, true) : FVertex N q t) ∈ D then Sum.inl (j, true) else Sum.inl (j, false)
  let B : Finset (FVertex N q t) := (univ \ Λ).image f
  have hB : B ⊆ D := by
    intro v hv
    simp only [B, mem_image, mem_sdiff, mem_univ, true_and] at hv
    obtain ⟨j, hj, rfl⟩ := hv
    simp only [Λ, mem_filter, mem_univ, true_and, not_and, not_not] at hj
    by_cases hT : (Sum.inl (j, true) : FVertex N q t) ∈ D
    · simp [f, hT]
    · simp only [f, hT, ite_false]; exact hj hT
  have hBcard : B.card = N - Λ.card := by
    rw [card_image_of_injective]
    · rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    · intro a b hab
      simp only [f] at hab
      split_ifs at hab <;> simp_all
  have hAB : Disjoint A B := by
    rw [disjoint_left]
    intro v hvA hvB
    simp only [A, mem_image] at hvA
    simp only [B, mem_image] at hvB
    obtain ⟨_, _, rfl⟩ := hvA
    obtain ⟨j, _, hj⟩ := hvB
    simp only [f] at hj
    split_ifs at hj
  have hDcard : H.card * t + (N - Λ.card) ≤ D.card := by
    rw [← hAcard, ← hBcard, ← card_union_of_disjoint hAB]
    exact card_le_card (union_subset hA hB)
  -- occurrences of literals in the clauses of `H`
  let O := H.sigma (fun i => cl i)
  have hO : O.card ≤ H.card * t := by
    rw [card_sigma]
    calc ∑ i ∈ H, (cl i).card ≤ ∑ _i ∈ H, t := sum_le_sum (fun i _ => hW i)
      _ = H.card * t := by rw [sum_const, smul_eq_mul]
  obtain ⟨i0, -⟩ := card_pos.1 (lt_of_lt_of_le Nat.zero_lt_one hk)
  let w : Fin N → Bool → Fin q := fun j b =>
    if h : j ∈ Λ then Classical.choose (hwit j h b) else i0
  have hw : ∀ j ∈ Λ, ∀ b, w j b ∈ H ∧ (j, b) ∈ cl (w j b) := by
    intro j hj b
    have e : w j b = Classical.choose (hwit j hj b) := dite_eq_left_of_eq_true (eq_true hj)
    rw [e]
    exact Classical.choose_spec (hwit j hj b)
  have hΛ2 : 2 * Λ.card ≤ O.card := by
    have : (Λ ×ˢ (univ : Finset Bool)).card ≤ O.card := by
      refine card_le_card_of_injOn (fun p => ⟨w p.1 p.2, (p.1, p.2)⟩) ?_ ?_
      · rintro ⟨j, b⟩ hp
        have hj : j ∈ Λ := by simpa using hp
        exact mem_sigma.2 (hw j hj b)
      · rintro ⟨j, b⟩ _ ⟨j', b'⟩ _ h
        simp only [Sigma.mk.injEq] at h
        obtain ⟨-, h2⟩ := h
        have := eq_of_heq h2
        simp_all
    rw [card_product, card_univ, Fintype.card_bool] at this
    linarith
  have hΛ1 : H.card = 1 → Λ.card = 0 := by
    intro h1
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro j hj
    obtain ⟨i0, hi0⟩ := card_eq_one.1 h1
    have hT := hw j hj true
    have hF := hw j hj false
    rw [hi0, mem_singleton] at hT hF
    rw [hT.1] at hT
    rw [hF.1] at hF
    exact hcl i0 j hT.2 hF.2
  have hΛN : Λ.card ≤ N := by
    calc Λ.card ≤ (univ : Finset (Fin N)).card := card_le_card (subset_univ _)
      _ = N := by simp
  rcases Nat.lt_or_ge H.card 2 with hk2 | hk2
  · have h1 : H.card = 1 := by omega
    have := hΛ1 h1
    rw [h1] at hDcard
    omega
  · have hmul : 2 * Λ.card ≤ H.card * t := le_trans hΛ2 hO
    obtain ⟨k', hk'⟩ : ∃ k', H.card = k' + 2 := ⟨H.card - 2, by omega⟩
    rw [hk'] at hmul hDcard
    have e : (k' + 2) * t = k' * t + 2 * t := by ring
    rw [e] at hmul hDcard
    generalize k' * t = a at hmul hDcard
    omega

/-- With `t > 0` copies and clauses as in `copies_card_ge`, an independent dominating set with at
most `N` vertices is the set of a satisfying assignment. -/
theorem copies_decode (ht : 0 < t) (hW : ∀ i, (cl i).card ≤ t)
    (hcl : ∀ i j, (j, true) ∈ cl i → (j, false) ∉ cl i)
    {D : Finset (FVertex N q t)} (hD : IsIDS (formulaGraph cl t) D) (hcard : D.card ≤ N) :
    Satisfies cl (readAssign D) ∧ D = assignSet q t (readAssign D) := by
  have hno : ∀ c, Sum.inr c ∉ D := by
    intro c hc
    have := copies_card_ge cl hW hcl hD ⟨c, hc⟩
    omega
  exact ⟨decode cl ht hD hno, eq_assignSet_of_noClause cl hD hno⟩

/-- For an unsatisfiable formula whose clauses have at most `t` literals and never contain both
literals of a variable, every independent dominating set has at least `t + N` vertices. -/
theorem unsat_card_ge (ht : 0 < t) (hW : ∀ i, (cl i).card ≤ t)
    (hcl : ∀ i j, (j, true) ∈ cl i → (j, false) ∉ cl i) (hun : ¬ ∃ τ, Satisfies cl τ)
    {D : Finset (FVertex N q t)} (hD : IsIDS (formulaGraph cl t) D) : t + N ≤ D.card := by
  refine copies_card_ge cl hW hcl hD ?_
  by_contra hno
  push Not at hno
  exact hun ⟨_, decode cl ht hD hno⟩

/-- The output of Siriaisa on the graph with clause copies, with the literal vertices as the
feedback vertex set of `c0`, has at most `N` vertices exactly when the formula is satisfiable. -/
theorem siriaisa_copies [DecidableEq (FVertex N q t)] (ht : 0 < t) (hW : ∀ i, (cl i).card ≤ t)
    (hcl : ∀ i j, (j, true) ∈ cl i → (j, false) ∉ cl i) {S : Finset (FVertex N q t)}
    (h : IsSiriaisaOutput (formulaGraph cl t) (litSet N q t) S) :
    (∃ τ, Satisfies cl τ) ↔ S.card ≤ N := by
  obtain ⟨hS, ⟨I, D, M, T, hT, hle⟩, -⟩ := h
  constructor
  · rintro ⟨τ, hτ⟩
    have h1 := hT.2.2 _ _ _ (assign_choice cl τ hτ)
    simp only [union_empty, card_assignSet] at h1
    omega
  · intro hSN
    exact ⟨_, (copies_decode cl ht hW hcl hS hSN).1⟩

/-- In the linear-time configuration, an output of Siriaisa on the graph with clause copies with at
most `N` vertices is a satisfying assignment, and the output has at most `N` vertices whenever the
set of a satisfying assignment is a guided choice. -/
theorem guided_siriaisa_copies [DecidableEq (FVertex N q t)] (ht : 0 < t)
    (hW : ∀ i, (cl i).card ≤ t) (hcl : ∀ i j, (j, true) ∈ cl i → (j, false) ∉ cl i)
    {S : Finset (FVertex N q t)} {Is : List (Finset (FVertex N q t))}
    (h : IsGuidedSiriaisaOutput (formulaGraph cl t) (litSet N q t) Is S) :
    (S.card ≤ N → Satisfies cl (readAssign S)) ∧
      (∀ τ, Satisfies cl τ → assignSet q t τ ∈ Is → S.card ≤ N) := by
  obtain ⟨hS, ⟨T, hT, hle⟩, -⟩ := h
  refine ⟨fun hSN => (copies_decode cl ht hW hcl hS hSN).1, fun τ hτ hmem => ?_⟩
  have h1 := hT.2 _ hmem ∅ ∅ (assign_choice cl τ hτ)
  simp only [union_empty, card_assignSet] at h1
  omega

end Iris

/-!
# Siriaisa applied directly, without forbidden vertices

The formula `satFormula N` over the variables `x_0, …, x_N` has the clauses `x_0 ∨ x_j`,
`j = 0, …, N` (the clause `j = 0` is `x_0`), and `unsatFormula N` adds the clause `¬x_0`.
The first is satisfied by the assignment that makes every variable true, the second is
unsatisfiable, and for every `t` both formula graphs with `t` copies of every clause have an
independent dominating set with `N + 1 + t` vertices: `satWitness N t` (the literals `¬x_0` and
`x_1, …, x_N` and the copies of the clause `x_0`) and `unsatWitness N t` (the literals
`x_0, …, x_N` and the copies of the clause `¬x_0`) (`direct_sat`, `direct_unsat`). Every
independent dominating set of the graph of `satFormula N` has at least `N + 1` vertices, so
`satWitness N t` exceeds every independent dominating set by at most `t` (`direct_within`).
-/

namespace Iris

open Finset

/-- The clause `j` is `x_0 ∨ x_j`; the clause `0` is `x_0`. -/
def satFormula (N : ℕ) : Fin (N + 1) → Finset (Lit (N + 1)) :=
  fun j => {(0, true), (j, true)}

/-- The clauses of `satFormula N` followed by the clause `¬x_0`. -/
def unsatFormula (N : ℕ) : Fin (N + 2) → Finset (Lit (N + 1)) :=
  Fin.lastCases {(0, false)} (fun j => {(0, true), (j, true)})

/-- The `t` copies of the clause `i`. -/
def clauseCopies {N q : ℕ} (t : ℕ) (i : Fin q) : Finset (FVertex N q t) :=
  (univ : Finset (Fin t)).map ⟨fun r => Sum.inr (i, r), fun a b h => by simpa using h⟩

/-- The literals `¬x_0, x_1, …, x_N` and the copies of the clause `x_0`. -/
def satWitness (N t : ℕ) : Finset (FVertex (N + 1) (N + 1) t) :=
  assignSet (N + 1) t (fun j => decide (j ≠ 0)) ∪ clauseCopies t 0

/-- The literals `x_0, …, x_N` and the copies of the clause `¬x_0`. -/
def unsatWitness (N t : ℕ) : Finset (FVertex (N + 1) (N + 2) t) :=
  assignSet (N + 2) t (fun _ => true) ∪ clauseCopies t (Fin.last (N + 1))

theorem mem_clauseCopies {N q t : ℕ} (i : Fin q) (v : FVertex N q t) :
    v ∈ clauseCopies t i ↔ ∃ r, v = Sum.inr (i, r) := by
  simp only [clauseCopies, mem_map, mem_univ, true_and]
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨r, rfl⟩
  · rintro ⟨r, rfl⟩
    exact ⟨r, rfl⟩

theorem card_clauseCopies {N q t : ℕ} (i : Fin q) :
    (clauseCopies (N := N) t i).card = t := by
  simp [clauseCopies]

theorem card_union_witness {N q t : ℕ} (τ : Fin N → Bool) (i : Fin q) :
    (assignSet q t τ ∪ clauseCopies t i).card = N + t := by
  rw [card_union_of_disjoint, card_assignSet, card_clauseCopies]
  rw [disjoint_left]
  intro v hv hc
  obtain ⟨j, rfl⟩ := (mem_assignSet τ v).1 hv
  obtain ⟨r, e⟩ := (mem_clauseCopies i _).1 hc
  exact absurd e (by simp)

theorem unsatFormula_last (N : ℕ) : unsatFormula N (Fin.last (N + 1)) = {(0, false)} := by
  simp [unsatFormula]

theorem unsatFormula_castSucc (N : ℕ) (j : Fin (N + 1)) :
    unsatFormula N j.castSucc = {(0, true), (j, true)} := by
  simp [unsatFormula]

/-- If no clause contains the negative literal of `x_j`, every independent dominating set holds a
literal vertex of `x_j`. -/
theorem lit_mem_of_no_negative {N q t : ℕ} (cl : Fin q → Finset (Lit N)) (j : Fin N)
    (hneg : ∀ i, (j, false) ∉ cl i) {C : Finset (FVertex N q t)}
    (hC : IsIDS (formulaGraph cl t) C) :
    Sum.inl (j, true) ∈ C ∨ Sum.inl (j, false) ∈ C := by
  rcases hC.2 (Sum.inl (j, false)) with h | ⟨u, hu, hadj⟩
  · exact Or.inr h
  · have hadj' : FormulaRel cl u (Sum.inl (j, false)) := hadj
    rcases u with ⟨a, b⟩ | ⟨i, r⟩
    · obtain ⟨h1, h2⟩ := hadj'
      simp only at h1 h2
      subst h1
      cases b
      · exact absurd rfl h2
      · exact Or.inl hu
    · exact absurd hadj' (hneg i)

/-- If no clause contains a negative literal, every independent dominating set has at least `N`
vertices. -/
theorem card_ge_of_no_negative {N q t : ℕ} (cl : Fin q → Finset (Lit N))
    (hneg : ∀ i j, (j, false) ∉ cl i) {C : Finset (FVertex N q t)}
    (hC : IsIDS (formulaGraph cl t) C) : N ≤ C.card := by
  classical
  let f : Fin N → FVertex N q t := fun j =>
    if (Sum.inl (j, true) : FVertex N q t) ∈ C then Sum.inl (j, true) else Sum.inl (j, false)
  have hsub : (univ : Finset (Fin N)).image f ⊆ C := by
    intro v hv
    simp only [mem_image, mem_univ, true_and] at hv
    obtain ⟨j, rfl⟩ := hv
    by_cases hT : (Sum.inl (j, true) : FVertex N q t) ∈ C
    · simp [f, hT]
    · simp only [f, hT, ite_false]
      exact (lit_mem_of_no_negative cl j (fun i => hneg i j) hC).resolve_left hT
  have h1 := card_le_card hsub
  rwa [card_image_of_injective, card_univ, Fintype.card_fin] at h1
  intro a b hab
  simp only [f] at hab
  split_ifs at hab <;> simp_all

/-- `satFormula N` is satisfiable, and its graph with `t` copies of every clause has the
independent dominating set `satWitness N t`, with `N + 1 + t` vertices. -/
theorem direct_sat (N t : ℕ) :
    Satisfies (satFormula N) (fun _ => true) ∧
      IsIDS (formulaGraph (satFormula N) t) (satWitness N t) ∧
      (satWitness N t).card = N + 1 + t := by
  refine ⟨fun i => ⟨(0, true), by simp [satFormula], rfl⟩, ⟨?_, ?_⟩, card_union_witness _ _⟩
  · intro u hu v hv huv
    have huv' : FormulaRel (satFormula N) u v := huv
    simp only [satWitness, mem_union] at hu hv
    rcases hu with hu | hu <;> rcases hv with hv | hv
    · obtain ⟨j, rfl⟩ := (mem_assignSet _ _).1 hu
      obtain ⟨j', rfl⟩ := (mem_assignSet _ _).1 hv
      obtain ⟨h1, h2⟩ := huv'
      simp only at h1 h2
      subst h1
      exact h2 rfl
    · obtain ⟨j, rfl⟩ := (mem_assignSet _ _).1 hu
      obtain ⟨r, rfl⟩ := (mem_clauseCopies _ _).1 hv
      have hmem : (j, decide (j ≠ 0)) ∈ satFormula N 0 := huv'
      simp [satFormula] at hmem
    · obtain ⟨r, rfl⟩ := (mem_clauseCopies _ _).1 hu
      obtain ⟨j, rfl⟩ := (mem_assignSet _ _).1 hv
      have hmem : (j, decide (j ≠ 0)) ∈ satFormula N 0 := huv'
      simp [satFormula] at hmem
    · obtain ⟨r, rfl⟩ := (mem_clauseCopies _ _).1 hu
      obtain ⟨r', rfl⟩ := (mem_clauseCopies _ _).1 hv
      exact huv'
  · rintro (⟨j, b⟩ | ⟨i, r⟩)
    · by_cases hb : decide (j ≠ 0) = b
      · left
        exact mem_union_left _ ((mem_assignSet _ _).2 ⟨j, by rw [hb]⟩)
      · right
        refine ⟨Sum.inl (j, decide (j ≠ 0)),
          mem_union_left _ ((mem_assignSet _ _).2 ⟨j, rfl⟩), ?_⟩
        exact (adj_iff _ _ _).2 ⟨rfl, hb⟩
    · by_cases hi : i = 0
      · left
        subst hi
        exact mem_union_right _ ((mem_clauseCopies _ _).2 ⟨r, rfl⟩)
      · right
        refine ⟨Sum.inl (i, true), mem_union_left _ ((mem_assignSet (q := N + 1) (t := t)
          (fun j : Fin (N + 1) => decide (j ≠ 0)) _).2 ⟨i, by simp [hi]⟩), ?_⟩
        refine (adj_iff _ _ _).2 ?_
        show (i, true) ∈ satFormula N i
        simp [satFormula]

/-- `unsatFormula N` is unsatisfiable, and its graph with `t` copies of every clause has the
independent dominating set `unsatWitness N t`, with `N + 1 + t` vertices. -/
theorem direct_unsat (N t : ℕ) :
    (¬ ∃ τ, Satisfies (unsatFormula N) τ) ∧
      IsIDS (formulaGraph (unsatFormula N) t) (unsatWitness N t) ∧
      (unsatWitness N t).card = N + 1 + t := by
  refine ⟨?_, ⟨?_, ?_⟩, card_union_witness _ _⟩
  · rintro ⟨τ, hτ⟩
    obtain ⟨ℓ, hℓ, h1⟩ := hτ (Fin.last (N + 1))
    obtain ⟨ℓ', hℓ', h2⟩ := hτ (Fin.castSucc 0)
    rw [unsatFormula_last, mem_singleton] at hℓ
    rw [unsatFormula_castSucc] at hℓ'
    subst hℓ
    simp only [mem_insert, mem_singleton] at hℓ'
    rcases hℓ' with rfl | rfl <;> simp_all
  · intro u hu v hv huv
    have huv' : FormulaRel (unsatFormula N) u v := huv
    simp only [unsatWitness, mem_union] at hu hv
    rcases hu with hu | hu <;> rcases hv with hv | hv
    · obtain ⟨j, rfl⟩ := (mem_assignSet _ _).1 hu
      obtain ⟨j', rfl⟩ := (mem_assignSet _ _).1 hv
      obtain ⟨h1, h2⟩ := huv'
      simp only at h1 h2
      exact h2 rfl
    · obtain ⟨j, rfl⟩ := (mem_assignSet _ _).1 hu
      obtain ⟨r, rfl⟩ := (mem_clauseCopies _ _).1 hv
      have hmem : (j, true) ∈ unsatFormula N (Fin.last (N + 1)) := huv'
      simp [unsatFormula_last] at hmem
    · obtain ⟨r, rfl⟩ := (mem_clauseCopies _ _).1 hu
      obtain ⟨j, rfl⟩ := (mem_assignSet _ _).1 hv
      have hmem : (j, true) ∈ unsatFormula N (Fin.last (N + 1)) := huv'
      simp [unsatFormula_last] at hmem
    · obtain ⟨r, rfl⟩ := (mem_clauseCopies _ _).1 hu
      obtain ⟨r', rfl⟩ := (mem_clauseCopies _ _).1 hv
      exact huv'
  · rintro (⟨j, b⟩ | ⟨i, r⟩)
    · cases b
      · right
        exact ⟨Sum.inl (j, true), mem_union_left _ ((mem_assignSet _ _).2 ⟨j, rfl⟩),
          (adj_iff _ _ _).2 ⟨rfl, by simp⟩⟩
      · left
        exact mem_union_left _ ((mem_assignSet _ _).2 ⟨j, rfl⟩)
    · induction i using Fin.lastCases with
      | last =>
        left
        exact mem_union_right _ ((mem_clauseCopies _ _).2 ⟨r, rfl⟩)
      | cast j =>
        right
        refine ⟨Sum.inl (j, true), mem_union_left _ ((mem_assignSet _ _).2 ⟨j, rfl⟩), ?_⟩
        refine (adj_iff _ _ _).2 ?_
        show (j, true) ∈ unsatFormula N j.castSucc
        simp [unsatFormula_castSucc]

/-- `satWitness N t` has at most `t` more vertices than any independent dominating set of the graph
of `satFormula N` with `t` copies of every clause. -/
theorem direct_within (N t : ℕ) (C : Finset (FVertex (N + 1) (N + 1) t))
    (hC : IsIDS (formulaGraph (satFormula N) t) C) : (satWitness N t).card ≤ C.card + t := by
  have h1 := card_ge_of_no_negative (satFormula N) (fun i j => by simp [satFormula]) hC
  rw [(direct_sat N t).2.2]
  omega

end Iris

namespace Iris.Public

open Iris

theorem forbidden_of_sat {N q t : ℕ} (cl : Fin q → Finset (Lit N)) (τ : Fin N → Bool)
    (hτ : Satisfies cl τ) :
    IsForbiddenIDS (formulaGraph cl t) (clauseSet N q t) (assignSet q t τ) := by
  exact Iris.forbidden_of_sat cl τ hτ

theorem sat_of_forbidden {N q t : ℕ} (cl : Fin q → Finset (Lit N)) (ht : 0 < t)
    {S : Finset (FVertex N q t)} (hS : IsForbiddenIDS (formulaGraph cl t) (clauseSet N q t) S) :
    Satisfies cl (readAssign S) ∧ S = assignSet q t (readAssign S) := by
  exact Iris.sat_of_forbidden cl ht hS

theorem forbidden_iff_sat {N q t : ℕ} (cl : Fin q → Finset (Lit N)) (ht : 0 < t) :
    (∃ S, IsForbiddenIDS (formulaGraph cl t) (clauseSet N q t) S) ↔ ∃ τ, Satisfies cl τ := by
  exact Iris.forbidden_iff_sat cl ht

theorem forbidden_card {N q t : ℕ} (cl : Fin q → Finset (Lit N)) {S : Finset (FVertex N q t)}
    (hS : IsForbiddenIDS (formulaGraph cl t) (clauseSet N q t) S) : S.card = N := by
  exact Iris.forbidden_card cl hS

theorem assignSet_injective {N q t : ℕ} (τ σ : Fin N → Bool)
    (h : assignSet q t τ = assignSet q t σ) : τ = σ := by
  exact Iris.assignSet_injective τ σ h

theorem assign_undominated_iff {N q t : ℕ} (cl : Fin q → Finset (Lit N)) (τ : Fin N → Bool)
    (v : FVertex N q t) :
    (v ∉ assignSet q t τ ∧ ∀ u ∈ assignSet q t τ, ¬ (formulaGraph cl t).Adj u v) ↔
      ∃ i r, v = Sum.inr (i, r) ∧ ∀ ℓ ∈ cl i, τ ℓ.1 ≠ ℓ.2 := by
  exact Iris.assign_undominated_iff cl τ v

theorem branch_split {N q : ℕ} (cl : Fin q → Finset (Lit N)) (i : Fin q) :
    (∃ τ, Satisfies cl τ) ↔ ∃ ℓ ∈ cl i, ∃ τ, Satisfies cl τ ∧ τ ℓ.1 = ℓ.2 := by
  exact Iris.branch_split cl i

theorem card_vertices (N q t : ℕ) : Fintype.card (FVertex N q t) = 2 * N + q * t := by
  exact Iris.card_vertices N q t

theorem literals_forest {N q t : ℕ} (cl : Fin q → Finset (Lit N)) :
    ForestOutside (formulaGraph cl t) (litSet N q t) := by
  exact Iris.literals_forest cl

theorem copies_card_ge {N q t : ℕ} (cl : Fin q → Finset (Lit N)) (hW : ∀ i, (cl i).card ≤ t)
    (hcl : ∀ i j, (j, true) ∈ cl i → (j, false) ∉ cl i) {D : Finset (FVertex N q t)}
    (hD : IsIDS (formulaGraph cl t) D) (hc : ∃ c, Sum.inr c ∈ D) : t + N ≤ D.card := by
  exact Iris.copies_card_ge cl hW hcl hD hc

theorem copies_decode {N q t : ℕ} (cl : Fin q → Finset (Lit N)) (ht : 0 < t)
    (hW : ∀ i, (cl i).card ≤ t) (hcl : ∀ i j, (j, true) ∈ cl i → (j, false) ∉ cl i)
    {D : Finset (FVertex N q t)} (hD : IsIDS (formulaGraph cl t) D) (hcard : D.card ≤ N) :
    Satisfies cl (readAssign D) ∧ D = assignSet q t (readAssign D) := by
  exact Iris.copies_decode cl ht hW hcl hD hcard

theorem unsat_card_ge {N q t : ℕ} (cl : Fin q → Finset (Lit N)) (ht : 0 < t)
    (hW : ∀ i, (cl i).card ≤ t) (hcl : ∀ i j, (j, true) ∈ cl i → (j, false) ∉ cl i)
    (hun : ¬ ∃ τ, Satisfies cl τ) {D : Finset (FVertex N q t)}
    (hD : IsIDS (formulaGraph cl t) D) : t + N ≤ D.card := by
  exact Iris.unsat_card_ge cl ht hW hcl hun hD

theorem siriaisa_copies {N q t : ℕ} [DecidableEq (FVertex N q t)] (cl : Fin q → Finset (Lit N))
    (ht : 0 < t) (hW : ∀ i, (cl i).card ≤ t) (hcl : ∀ i j, (j, true) ∈ cl i → (j, false) ∉ cl i)
    {S : Finset (FVertex N q t)} (h : IsSiriaisaOutput (formulaGraph cl t) (litSet N q t) S) :
    (∃ τ, Satisfies cl τ) ↔ S.card ≤ N := by
  exact Iris.siriaisa_copies cl ht hW hcl h

theorem guided_siriaisa_copies {N q t : ℕ} [DecidableEq (FVertex N q t)]
    (cl : Fin q → Finset (Lit N)) (ht : 0 < t) (hW : ∀ i, (cl i).card ≤ t)
    (hcl : ∀ i j, (j, true) ∈ cl i → (j, false) ∉ cl i) {S : Finset (FVertex N q t)}
    {Is : List (Finset (FVertex N q t))}
    (h : IsGuidedSiriaisaOutput (formulaGraph cl t) (litSet N q t) Is S) :
    (S.card ≤ N → Satisfies cl (readAssign S)) ∧
      (∀ τ, Satisfies cl τ → assignSet q t τ ∈ Is → S.card ≤ N) := by
  exact Iris.guided_siriaisa_copies cl ht hW hcl h

theorem direct_sat (N t : ℕ) :
    Satisfies (satFormula N) (fun _ => true) ∧
      IsIDS (formulaGraph (satFormula N) t) (satWitness N t) ∧
      (satWitness N t).card = N + 1 + t := by
  exact Iris.direct_sat N t

theorem direct_unsat (N t : ℕ) :
    (¬ ∃ τ, Satisfies (unsatFormula N) τ) ∧
      IsIDS (formulaGraph (unsatFormula N) t) (unsatWitness N t) ∧
      (unsatWitness N t).card = N + 1 + t := by
  exact Iris.direct_unsat N t

theorem direct_within (N t : ℕ) (C : Finset (FVertex (N + 1) (N + 1) t))
    (hC : IsIDS (formulaGraph (satFormula N) t) C) : (satWitness N t).card ≤ C.card + t := by
  exact Iris.direct_within N t C hC

end Iris.Public
