-- Local signature of the Prove2.me theorem `PNPMission.sat_np_complete`, proved in the mission
-- "P vs NP from MAX-XOROR gap hardness" (https://prove2.me/missions/P_vs_NP_from_MAX-XOROR_gap_hardness),
-- for checking only; it is not uploaded.
import Mathlib
import Definitions.Def_PNP_ThmMain_Defs
import Definitions.Def_PNPMission_Complexity
import Definitions.Def_PNPMission_Instances
import Definitions.Def_PNPMission_Hypotheses
open PNP.Gadget PNP.Semantics
open PNPMission

theorem PNPMission.sat_np_complete :
    InNP SatLang ∧
      ∀ L : Set (List Bool), InNP L →
        ∃ f : List Bool → List Bool, PolyTimeComputable f ∧ ∀ x : List Bool, x ∈ L ↔ f x ∈ SatLang := by
  sorry
