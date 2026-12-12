module

public import Iris

public section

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
