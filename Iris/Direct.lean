module

public import Iris.Copies

@[expose] public section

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
