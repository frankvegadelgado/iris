module

public import Iris.Basic

@[expose] public section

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
