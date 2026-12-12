module

public import Iris.Forbidden

@[expose] public section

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
