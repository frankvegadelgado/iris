module

public import Mathlib

@[expose] public section

/-!
# Polynomial time, `P`, `NP` and the language of satisfiable CNF formulas

Languages are sets of bit strings. A function on bit strings is computable in polynomial time
when Mathlib's multi-stack Turing machines compute it within a polynomial number of steps
(`Turing.TM2ComputableInPolyTime`, identity encoding on bit strings). A language is in `P` when its
characteristic function is computable in polynomial time, and in `NP` when it is the projection of
a language of `P` along witnesses of polynomial length (`pairBits` joins an input and a witness).
`PEqNP` is the equality of the two classes.

A CNF formula is a list of clauses, each a list of literals `(v, s)` with `v : ℕ`; the literal
`(v, s)` has the value `σ v ^^ s` under `σ`, so `s = true` marks a negated variable. `formulaBits`
writes a formula as a bit string (`natBits` is a self-delimiting binary code for the variable
names), and `SatLang` is the language of the encodings of satisfiable formulas.

The definitions of `Iris.Complexity` are the definitions of the Prove2.me mission
"P vs NP from MAX-XOROR gap hardness" (definition bundles `PNPMission_Complexity` and
`PNPMission_Instances`, with `litVal` of `PNP_ThmMain_Defs`), with the same bodies; the generated
Prove2.me tree imports those published bundles in their place.

Two results from the literature enter as explicit propositions (`Iris.PolyTime`): `TM2Composition`,
the composition of polynomial-time multi-stack machines, and `CookLevin`, the NP-completeness of
`SatLang` under polynomial-time many-one reductions. `inP_preimage` closes `P` under such
reductions. On Prove2.me both are theorems of the mission (`Turing.TM2ComputableInPolyTime.comp_of_polytime`,
`PNPMission.sat_np_complete`).
-/

namespace Iris.Complexity

/-- Encoding of bit strings over the alphabet `Bool` (the identity encoding). -/
def bitStringEncoding : List Bool → List Bool := id

/-- Encoding of a single bit as a one-symbol string. -/
def boolEncoding : Bool → List Bool := fun b => [b]

/-- A function on bit strings is computable in polynomial time by a multi-stack Turing machine. -/
def PolyTimeComputable (f : List Bool → List Bool) : Prop :=
  Nonempty (Turing.TM2ComputableInPolyTime bitStringEncoding bitStringEncoding f)

/-- A language `L` of bit strings is in `P`: its characteristic function is computable in
polynomial time. -/
def InP (L : Set (List Bool)) : Prop :=
  ∃ f : List Bool → Bool, (∀ x, f x = true ↔ x ∈ L) ∧
    Nonempty (Turing.TM2ComputableInPolyTime bitStringEncoding boolEncoding f)

/-- Pairing of an input `x` with a witness `w` as one bit string: every bit `b` of `x` is written
as `true, b`, then comes the separator `false`, then `w`. -/
def pairBits (x w : List Bool) : List Bool :=
  x.flatMap (fun b => [true, b]) ++ [false] ++ w

/-- A language `L` is in `NP`: there are a verifier language `V ∈ P` and a polynomial `p` such that
`x ∈ L` exactly when some witness `w` of length at most `p(|x|)` has `pairBits x w ∈ V`. -/
def InNP (L : Set (List Bool)) : Prop :=
  ∃ (V : Set (List Bool)) (p : Polynomial ℕ), InP V ∧
    ∀ x : List Bool, x ∈ L ↔ ∃ w : List Bool, w.length ≤ p.eval x.length ∧ pairBits x w ∈ V

/-- `P = NP`, as an equality of classes of languages of bit strings. -/
def PEqNP : Prop := ∀ L : Set (List Bool), InNP L ↔ InP L

/-- Self-delimiting binary encoding of a natural number `n`: each binary digit `d` of `n`
(least significant first) is written as `true, d`, followed by the terminator `false`. -/
def natBits (n : ℕ) : List Bool :=
  (Nat.digits 2 n).flatMap (fun d => [true, decide (d = 1)]) ++ [false]

/-- A literal `(v, s)` is written as `true`, the encoding of `v`, and the sign `s`. -/
def litBits (l : ℕ × Bool) : List Bool := [true] ++ natBits l.1 ++ [l.2]

/-- A clause (a list of literals) is written as its literals followed by `false`. -/
def clauseBits (c : List (ℕ × Bool)) : List Bool := c.flatMap litBits ++ [false]

/-- A formula (a list of clauses) is written as the concatenation of its clauses. -/
def formulaBits (φ : List (List (ℕ × Bool))) : List Bool := φ.flatMap clauseBits

/-- The value of the literal `(v, s)` under `σ`: `σ v` for `s = false`, its negation for
`s = true`. -/
def litVal {V : Type*} (σ : V → Bool) (l : V × Bool) : Bool := σ l.1 ^^ l.2

/-- A CNF formula is satisfiable when some assignment makes a literal true in every clause. -/
def SatCNF (φ : List (List (ℕ × Bool))) : Prop :=
  ∃ σ : ℕ → Bool, ∀ c ∈ φ, ∃ l ∈ c, litVal σ l = true

/-- The language of bit strings that encode satisfiable CNF formulas. -/
def SatLang : Set (List Bool) := {x | ∃ φ, x = formulaBits φ ∧ SatCNF φ}

end Iris.Complexity

namespace Iris.PolyTime

open Iris.Complexity

/-- The composition of two functions computable in polynomial time by multi-stack Turing machines
is computable in polynomial time (cited: the composition of polynomial-time machines). -/
def TM2Composition : Prop :=
  ∀ {α β γ αΓ βΓ γΓ : Type} {eα : α → List αΓ} {eβ : β → List βΓ} {eγ : γ → List γΓ}
    {f : α → β} {g : β → γ},
    Turing.TM2ComputableInPolyTime eα eβ f → Turing.TM2ComputableInPolyTime eβ eγ g →
      Nonempty (Turing.TM2ComputableInPolyTime eα eγ (g ∘ f))

/-- The Cook–Levin theorem: `SatLang` is in `NP`, and every language of `NP` reduces to it by a
polynomial-time many-one reduction (cited). -/
def CookLevin : Prop :=
  InNP SatLang ∧
    ∀ L : Set (List Bool), InNP L →
      ∃ f : List Bool → List Bool, PolyTimeComputable f ∧ ∀ x : List Bool, x ∈ L ↔ f x ∈ SatLang

/-- `P` is closed under polynomial-time many-one reductions. -/
theorem inP_preimage (comp : TM2Composition) (D : Set (List Bool)) (f : List Bool → List Bool)
    (hD : InP D) (hf : PolyTimeComputable f) : InP (f ⁻¹' D) := by
  obtain ⟨g, hg, ⟨mg⟩⟩ := hD
  obtain ⟨mf⟩ := hf
  exact ⟨g ∘ f, fun x => hg (f x), comp mf mg⟩

end Iris.PolyTime
