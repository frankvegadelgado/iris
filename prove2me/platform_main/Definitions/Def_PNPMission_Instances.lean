-- Local copy of the Prove2.me definition bundle Def_PNPMission_Instances (mission "P vs NP from MAX-XOROR gap hardness"), for checking only; it is not uploaded.
import Mathlib.Tactic
import Mathlib.Data.Nat.Digits.Defs
import Definitions.Def_PNP_ThmMain_Defs

namespace PNPMission

open PNP.Gadget PNP.Semantics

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

/-- A list of three-literal clauses, written as a formula. -/
def instanceBits (xs : List (Clause ℕ)) : List Bool :=
  formulaBits (xs.map fun c => [c.1, c.2.1, c.2.2])

/-- A CNF formula, a list of clauses each a list of literals `(v, s)` whose value under `σ` is
`σ v ^^ s`, is satisfiable when some assignment makes a literal true in every clause. -/
def SatCNF (φ : List (List (ℕ × Bool))) : Prop :=
  ∃ σ : ℕ → Bool, ∀ c ∈ φ, ∃ l ∈ c, litVal σ l = true

/-- The language of bit strings that encode satisfiable CNF formulas. -/
def SatLang : Set (List Bool) := {x | ∃ φ, x = formulaBits φ ∧ SatCNF φ}

/-- Natural-number names for the variables of `Ξ(Φ)`: a variable `v` of `Φ` is named `2v`, the
fresh variable `(i, j)` is named `2(3i + j) + 1`. -/
def tgtVar {m : ℕ} : Target ℕ m → ℕ
  | Sum.inl v => 2 * v
  | Sum.inr p => 2 * (3 * p.1.val + p.2.val) + 1

/-- A clause of `Ξ(Φ)` with its variables renamed by `tgtVar`. -/
def renameClause {m : ℕ} (c : Clause (Target ℕ m)) : Clause ℕ :=
  ((tgtVar c.1.1, c.1.2), (tgtVar c.2.1.1, c.2.1.2), (tgtVar c.2.2.1, c.2.2.2))

/-- The list of the `4m` clauses of the instance `Ξ(Φ)` with fresh-literal signs `sg`, over
natural-number variables. -/
def xiList {m : ℕ} (Φ : Fin m → Clause ℕ) (sg : Fin m → Fin 3 → Bool) : List (Clause ℕ) :=
  ((List.finRange m).flatMap (xiBlock Φ sg)).map renameClause

/-- The assignment of the variables `0, 1, 2, …` read from a bit string; variables beyond its
length are `false`. -/
def bitsToAssignment (bs : List Bool) : ℕ → Bool := fun v => bs.getD v false

end PNPMission
