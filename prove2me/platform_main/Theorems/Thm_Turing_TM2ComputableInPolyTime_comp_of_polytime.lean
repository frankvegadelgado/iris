-- Local signature of the Prove2Me theorem marked Proved.
-- https://prove2.me/theorems/5b3ff7b0-a6cd-4c33-b40a-6fd6334ba249
import Mathlib

theorem Turing.TM2ComputableInPolyTime.comp_of_polytime
    {α β γ αΓ βΓ γΓ : Type} {eα : α → List αΓ} {eβ : β → List βΓ} {eγ : γ → List γΓ}
    {f : α → β} {g : β → γ}
    (h1 : Turing.TM2ComputableInPolyTime eα eβ f) (h2 : Turing.TM2ComputableInPolyTime eβ eγ g) :
    Nonempty (Turing.TM2ComputableInPolyTime eα eγ (g ∘ f)) := by sorry
