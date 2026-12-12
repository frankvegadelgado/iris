module

public import Iris.C0

@[expose] public section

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
