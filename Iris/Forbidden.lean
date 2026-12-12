module

public import Iris.Formula

@[expose] public section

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
