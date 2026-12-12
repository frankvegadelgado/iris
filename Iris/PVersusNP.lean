module

public import Iris.Forbidden
public import Iris.PairProjection
public import Iris.FormulaRepair

@[expose] public section

/-!
# Theorem `thm:main`: a polynomial-time complete search gives `P = NP`

A CNF formula `φ`, a list of clauses of literals `(v, s)` over `v : ℕ` (`s = true` for `¬x_v`),
has the variables `0, …, numVars φ - 1` and the clauses `listClauses φ i`, where the literal
`(v, s)` of `φ` is the literal `(v, !s)` of the formula graph (`(j, b)` is true when `x_j = b`).
`HasForbiddenIDS φ` says that the graph `G_φ = formulaGraph (listClauses φ) 1` has an independent
dominating set without clause vertices; this holds exactly when `φ` is satisfiable
(`hasForbiddenIDS_iff`, from `forbidden_iff_sat`).

`CompleteSearch` is the hypothesis that a function on bit strings computable in polynomial time
answers, on the encoding of every CNF formula `φ`, whether `G_φ` has an independent dominating set
without clause vertices. This is the answer of the search of SatyPy when it is complete
(Definition `def:complete`).

`p_eq_np_of_complete_search` (Theorem `thm:main`): under `TM2Composition` and `CookLevin`,
`CompleteSearch` implies `P = NP`. Every language of `NP` is mapped by the Cook–Levin reduction,
followed by the repair machine, to encodings of CNF formulas, and the test of `CompleteSearch`
decides them by `hasForbiddenIDS_iff`; `P ⊆ NP` is `PairProjection.inNP_of_preimage`.
Conversely `P = NP` gives `CompleteSearch` (`complete_search_of_p_eq_np`).

On Prove2.me the goal theorem is `Iris.PVersusNP.thm_main`, whose only hypothesis is
`CompleteSearch`: its solution applies `p_eq_np_of_complete_search` to the theorems
`Turing.TM2ComputableInPolyTime.comp_of_polytime` and `PNPMission.sat_np_complete`, proved on
Prove2.me in the mission "P vs NP from MAX-XOROR gap hardness" (`prove2me/platform_main/wrap.json`).
-/

open Iris Iris.Complexity Iris.PolyTime

namespace Iris.PVersusNP

/-- The variables that occur in a CNF formula. -/
def cnfVars (φ : List (List (ℕ × Bool))) : List ℕ :=
  φ.flatMap (fun c => c.map Prod.fst)

/-- A bound on the variables of a formula: every variable that occurs is below `numVars φ`. -/
def numVars (φ : List (List (ℕ × Bool))) : ℕ := (cnfVars φ).sum + 1

/-- The clauses of `φ` as clauses of the formula graph: the literal `(v, s)` of `φ` is the literal
`(v, !s)` over `Fin (numVars φ)`. -/
def listClauses (φ : List (List (ℕ × Bool))) : Fin φ.length → Finset (Lit (numVars φ)) :=
  fun i => Finset.univ.filter (fun ℓ : Lit (numVars φ) => ((ℓ.1 : ℕ), !ℓ.2) ∈ φ.get i)

/-- The graph `G_φ` of the formula `φ` has an independent dominating set without clause
vertices. -/
def HasForbiddenIDS (φ : List (List (ℕ × Bool))) : Prop :=
  ∃ S, IsForbiddenIDS (formulaGraph (listClauses φ) 1) (clauseSet (numVars φ) φ.length 1) S

/-- Hypothesis of Theorem `thm:main`: a function on bit strings, computable in polynomial time,
answers on the encoding of every CNF formula `φ` whether `G_φ` has an independent dominating set
without clause vertices. -/
def CompleteSearch : Prop :=
  ∃ D : List Bool → Bool,
    Nonempty (Turing.TM2ComputableInPolyTime bitStringEncoding boolEncoding D) ∧
      ∀ φ : List (List (ℕ × Bool)), D (formulaBits φ) = true ↔ HasForbiddenIDS φ

theorem nat_le_sum_of_mem {xs : List ℕ} {x : ℕ} (h : x ∈ xs) : x ≤ xs.sum := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.1 h with h | h
    · rw [h]
      exact Nat.le_add_right _ _
    · exact le_trans (ih h) (Nat.le_add_left _ _)

/-- Every variable that occurs in `φ` is below `numVars φ`. -/
theorem var_lt {φ : List (List (ℕ × Bool))} {c : List (ℕ × Bool)} (hc : c ∈ φ)
    {l : ℕ × Bool} (hl : l ∈ c) : l.1 < numVars φ := by
  have hv : l.1 ∈ cnfVars φ := List.mem_flatMap.2 ⟨c, hc, List.mem_map.2 ⟨l, hl, rfl⟩⟩
  have := nat_le_sum_of_mem hv
  unfold numVars
  omega

theorem mem_listClauses (φ : List (List (ℕ × Bool))) (i : Fin φ.length)
    (ℓ : Lit (numVars φ)) : ℓ ∈ listClauses φ i ↔ ((ℓ.1 : ℕ), !ℓ.2) ∈ φ.get i := by
  simp [listClauses]

theorem bool_xor_eq_true_iff (a b : Bool) : (a ^^ b) = true ↔ a = !b := by
  cases a <;> cases b <;> simp

/-- `φ` is satisfiable exactly when its clauses over `Fin (numVars φ)` are. -/
theorem satCNF_iff (φ : List (List (ℕ × Bool))) :
    SatCNF φ ↔ ∃ τ, Satisfies (listClauses φ) τ := by
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨fun j => σ j, fun i => ?_⟩
    have hci : φ.get i ∈ φ := List.mem_iff_get.2 ⟨i, rfl⟩
    obtain ⟨l, hl, hv⟩ := hσ (φ.get i) hci
    refine ⟨(⟨l.1, var_lt hci hl⟩, !l.2), ?_, ?_⟩
    · rw [mem_listClauses]
      simpa using hl
    · show σ l.1 = !l.2
      exact (bool_xor_eq_true_iff _ _).1 hv
  · rintro ⟨τ, hτ⟩
    refine ⟨fun v => if h : v < numVars φ then τ ⟨v, h⟩ else false, fun c hc => ?_⟩
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hc
    obtain ⟨ℓ, hℓ, hv⟩ := hτ i
    refine ⟨((ℓ.1 : ℕ), !ℓ.2), (mem_listClauses φ i ℓ).1 hℓ, ?_⟩
    have e : (if h : (ℓ.1 : ℕ) < numVars φ then τ ⟨ℓ.1, h⟩ else false) = τ ℓ.1 := by
      split
      · rfl
      · exact absurd ℓ.1.isLt ‹_›
    show ((if h : (ℓ.1 : ℕ) < numVars φ then τ ⟨ℓ.1, h⟩ else false) ^^ (!ℓ.2)) = true
    rw [e, bool_xor_eq_true_iff, Bool.not_not]
    exact hv

/-- Theorem `thm:reduction` for list formulas: `G_φ` has an independent dominating set without
clause vertices exactly when `φ` is satisfiable. -/
theorem hasForbiddenIDS_iff (φ : List (List (ℕ × Bool))) : HasForbiddenIDS φ ↔ SatCNF φ :=
  (Iris.forbidden_iff_sat (listClauses φ) Nat.one_pos).trans (satCNF_iff φ).symm

-- Theorem `thm:main`: under the composition of polynomial-time machines and the Cook–Levin
-- theorem, a polynomial-time function that answers whether `G_φ` has an independent dominating set
-- without clause vertices gives `P = NP`. (The Prove2.me goal theorem; no docstring, so that the
-- generated statement starts with `theorem`.)
theorem p_eq_np_of_complete_search (comp : Iris.PolyTime.TM2Composition)
    (cook : Iris.PolyTime.CookLevin) (search : Iris.PVersusNP.CompleteSearch) :
    Iris.Complexity.PEqNP := by
  obtain ⟨D, ⟨mD⟩, hD⟩ := search
  intro L
  refine ⟨fun hL => ?_,
    Iris.PairProjection.inNP_of_preimage (Iris.PolyTime.inP_preimage comp) L⟩
  obtain ⟨f, ⟨mf⟩, hf⟩ := Iris.FormulaRepair.cookLevin_wellFormed comp cook L hL
  refine ⟨D ∘ f, fun x => ?_, comp mf mD⟩
  obtain ⟨φ, hfx, hx⟩ := hf x
  show D (f x) = true ↔ x ∈ L
  rw [hfx, hD, Iris.PVersusNP.hasForbiddenIDS_iff]
  exact hx.symm

/-- Converse of Theorem `thm:main`: under the Cook–Levin theorem, `P = NP` gives a
polynomial-time function as in `CompleteSearch`. -/
theorem complete_search_of_p_eq_np (cook : Iris.PolyTime.CookLevin) (h : PEqNP) :
    CompleteSearch := by
  obtain ⟨g, hg, mg⟩ := (h SatLang).1 cook.1
  refine ⟨g, mg, fun φ => ?_⟩
  rw [hg, hasForbiddenIDS_iff]
  constructor
  · rintro ⟨ψ, hψ, hsat⟩
    rwa [Iris.FormulaRepair.formulaBits_inj φ ψ hψ]
  · intro hsat
    exact ⟨φ, rfl, hsat⟩

/-- Under the composition of polynomial-time machines and the Cook–Levin theorem, `CompleteSearch`
holds exactly when `P = NP`. -/
theorem complete_search_iff_p_eq_np (comp : Iris.PolyTime.TM2Composition)
    (cook : Iris.PolyTime.CookLevin) :
    CompleteSearch ↔ PEqNP :=
  ⟨p_eq_np_of_complete_search comp cook, complete_search_of_p_eq_np cook⟩

end Iris.PVersusNP
