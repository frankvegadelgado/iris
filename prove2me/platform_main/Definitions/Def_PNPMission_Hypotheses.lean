-- Local copy of the Prove2.me definition bundle Def_PNPMission_Hypotheses (mission "P vs NP from MAX-XOROR gap hardness"), for checking only; it is not uploaded.
import Mathlib
import Definitions.Def_PNP_ThmMain_Defs
import Definitions.Def_PNPMission_Complexity
import Definitions.Def_PNPMission_Instances

namespace PNPMission

open PNP.Gadget PNP.Semantics

/-- The MAX-XOROR Gap-Hardness Hypothesis on the family `𝓕` of instances `Ξ(Φ)`: there are rational
constants `0 ≤ n < y ≤ 1` with `n < 0.977 y` and a function `red` on bit strings, computable in
polynomial time, that maps (the encoding of) every CNF formula `φ` to (the encoding of) an
instance `Ξ(Φ)` with `m > 0` clauses in `Φ`, all on three distinct variables, such that the optimum
of `Ξ(Φ)` is at least `y·4m` if `φ` is satisfiable and at most `n·4m` otherwise. -/
def GapHardness : Prop :=
  ∃ (y n : ℚ), 0 ≤ n ∧ n < y ∧ y ≤ 1 ∧ n < 977 / 1000 * y ∧
    ∃ red : List Bool → List Bool, PolyTimeComputable red ∧
      ∀ φ : List (List (ℕ × Bool)),
        ∃ (m : ℕ) (Φ : Fin m → Clause ℕ) (sg : Fin m → Fin 3 → Bool),
          0 < m ∧ (∀ i, Distinct (Φ i)) ∧
          red (formulaBits φ) = instanceBits (xiList Φ sg) ∧
          (SatCNF φ → ∀ O : ℕ, XiOpt Φ sg O → y * ((4 * m : ℕ) : ℚ) ≤ (O : ℚ)) ∧
          (¬ SatCNF φ → ∀ O : ℕ, XiOpt Φ sg O → (O : ℚ) ≤ n * ((4 * m : ℕ) : ℚ))

end PNPMission
