module

public import Iris.Modulator

@[expose] public section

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
