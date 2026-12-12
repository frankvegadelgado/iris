module

public import Iris.Complexity

@[expose] public section

/-!
# Every language of `P` is in `NP`

`dataBits` keeps the data bit of every marker/data pair, so it recovers `x` from `pairBits x []`. A
two-stack machine computes it in linear time (`computable`). Hence a language `L` of `P` is in `NP`
with the empty witness and the verifier `dataBits ⁻¹' L`, which is in `P` when `P` is closed under
polynomial-time reductions (`inNP_of_preimage`).
-/

namespace Iris.PairProjection

open Turing Iris.Complexity Iris.PolyTime

/-- Read the data bit of each complete marker/data pair. -/
def dataBits : List Bool → List Bool
  | _ :: b :: xs => b :: dataBits xs
  | _ => []

def program : Bool → TM2.Stmt (fun _ : Bool => Bool) Bool (Option Bool)
  | false =>
    .pop false (fun s _ => s) <| .pop false (fun _ b => b) <|
      .branch Option.isSome
        (.push true (fun s => s.getD false) (.goto (fun _ => false)))
        (.goto (fun _ => true))
  | true =>
    .pop true (fun _ b => b) <|
      .branch Option.isSome
        (.push false (fun s => s.getD false) (.goto (fun _ => true)))
        .halt

abbrev machine : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := false
  Γ := fun _ => Bool
  Λ := Bool
  main := false
  σ := Option Bool
  initialState := none
  m := program

def cfg (label state : Option Bool) (input aux : List Bool) : machine.Cfg :=
  ⟨label, state, fun (k : Bool) => cond k aux input⟩

abbrev advance : Option machine.Cfg → Option machine.Cfg :=
  fun s => s.bind machine.step

theorem cfg_eq {l s : Option Bool} {t : ∀ k, List (machine.Γ k)}
    {xs ys : List Bool} (hx : t false = xs) (hy : t true = ys) :
    (⟨l, s, t⟩ : machine.Cfg) = cfg l s xs ys := by
  unfold cfg
  congr 1
  funext k
  cases k <;> assumption

theorem scan_pair (a b : Bool) (xs acc : List Bool) (s : Option Bool) :
    advance (some (cfg (some false) s (a :: b :: xs) acc)) =
      some (cfg (some false) (some b) xs (b :: acc)) := by
  apply congrArg some
  apply cfg_eq <;> rfl

theorem scan_end (xs acc : List Bool) (s : Option Bool) (h : xs.length ≤ 1) :
    advance (some (cfg (some false) s xs acc)) = some (cfg (some true) none [] acc) := by
  cases xs with
  | nil => apply congrArg some; apply cfg_eq <;> rfl
  | cons a xs =>
    cases xs with
    | nil => apply congrArg some; apply cfg_eq <;> rfl
    | cons b xs => simp at h

theorem flush_cons (b : Bool) (xs acc : List Bool) (s : Option Bool) :
    advance (some (cfg (some true) s xs (b :: acc))) =
      some (cfg (some true) (some b) (b :: xs) acc) := by
  apply congrArg some
  apply cfg_eq <;> rfl

theorem flush_nil (xs : List Bool) (s : Option Bool) :
    advance (some (cfg (some true) s xs [])) = some (cfg none none xs []) := by
  apply congrArg some
  apply cfg_eq <;> rfl

theorem flush_run (acc xs : List Bool) (s : Option Bool) :
    advance^[acc.length + 1] (some (cfg (some true) s xs acc)) =
      some (cfg none none (acc.reverse ++ xs) []) := by
  induction acc generalizing xs s with
  | nil => simpa using flush_nil xs s
  | cons b acc ih =>
    rw [List.length_cons, Function.iterate_succ_apply, flush_cons, ih]
    simp

theorem scan_run (xs acc : List Bool) (s : Option Bool) :
    advance^[(dataBits xs).length + 1] (some (cfg (some false) s xs acc)) =
      some (cfg (some true) none [] ((dataBits xs).reverse ++ acc)) := by
  match xs with
  | [] => simpa [dataBits] using scan_end [] acc s (by decide)
  | [a] => simpa [dataBits] using scan_end [a] acc s (by simp)
  | a :: b :: tail =>
    simp only [dataBits, List.length_cons]
    rw [Function.iterate_succ_apply, scan_pair, scan_run tail]
    simp

theorem dataBits_length (xs : List Bool) : 2 * (dataBits xs).length ≤ xs.length := by
  match xs with
  | [] | [_] => simp [dataBits]
  | _ :: _ :: tail =>
    have := dataBits_length tail
    simp only [dataBits, List.length_cons]
    omega

/-- The two stacks scan the paired input and restore the selected bits in their original order. -/
theorem computable : PolyTimeComputable dataBits := by
  refine ⟨{ tm := machine, inputAlphabet := Equiv.refl Bool, outputAlphabet := Equiv.refl Bool,
            time := Polynomial.X + 2, outputsFun := ?_ }⟩
  intro xs
  let k := (dataBits xs).length + 1
  refine ⟨⟨k + k, ?_⟩, ?_⟩
  · have first := scan_run xs [] none
    have last := flush_run (dataBits xs).reverse [] none
    simp only [List.append_nil, List.length_reverse, List.reverse_reverse] at first last
    have run : advance^[k + k] (some (cfg (some false) none xs [])) =
        some (cfg none none (dataBits xs) []) := by
      rw [Function.iterate_add_apply, first, last]
    have hi : initList machine xs = cfg (some false) none xs [] := by
      apply cfg_eq <;> rfl
    have ho : haltList machine (dataBits xs) = cfg none none (dataBits xs) [] := by
      apply cfg_eq <;> rfl
    change advance^[k + k] (some (initList machine (xs.map id))) =
      some (haltList machine ((dataBits xs).map id))
    rw [List.map_id, List.map_id, hi, ho]
    exact run
  · simp [k, bitStringEncoding]
    have := dataBits_length xs
    omega

theorem dataBits_paired (x : List Bool) : dataBits (pairBits x []) = x := by
  induction x with
  | nil => rfl
  | cons b xs ih => exact congrArg (List.cons b) ih

theorem inNP_of_preimage
    (preimage : ∀ (D : Set (List Bool)) (f : List Bool → List Bool),
      InP D → PolyTimeComputable f → InP (f ⁻¹' D))
    (L : Set (List Bool)) (h : InP L) : InNP L := by
  refine ⟨dataBits ⁻¹' L, 0, preimage L dataBits h computable, ?_⟩
  intro x
  constructor
  · intro hx
    exact ⟨[], by simp, by simpa [Set.mem_preimage, dataBits_paired] using hx⟩
  · rintro ⟨w, hw, hwx⟩
    have hempty : w = [] := List.length_eq_zero_iff.mp (by simpa using hw)
    subst w
    simpa [Set.mem_preimage, dataBits_paired] using hwx

end Iris.PairProjection
