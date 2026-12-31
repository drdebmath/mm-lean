module

public import MobilityMatters.Assemble.Matter.Silbot

@[expose] public section

/-!
# The view of a contracted particle among contracted particles (no sensing)

Shared helper of the SILBOT scattering pieces (hub task 4984, deduplicating `look_contracted`
of `Rows/SilbotRemaining/{Basic,Reversing,Slide}.lean`, namespaces `Easy`, `Rev`, `Slide`).

| source | Lean name | status |
|---|---|---|
| SILBOT one-hop view with sensing `⟨false,false⟩`, every particle contracted ([Navarra2025Scattering] §2, §4 p. 5) | `look_contracted` | PROVED |
-/

namespace MobilityMatters.Survey.ScatteringAmoebots.Shared

open MobilityMatters.Assemble.Matter

/-- **The view of a contracted particle in a configuration of contracted particles**, under the
sensing `⟨false,false⟩` (no exterior awareness): for every configuration `c` in which no particle
has a tail, every particle `i` and every orientation `o`, `Silbot.look` reads at each local port
`d` the cell of the neighbouring node `(c i).neighbour o d`, and its other three fields are the
constants `.hidden`, `false` and `false` (no particle is expanded, so no edge is used, and the
sensing reads nothing more). -/
theorem look_contracted {n : ℕ} (c : Fin n → Silbot.Shape) (hc : ∀ j, (c j).tail = none)
    (i : Fin n) (o : Matter.LocalOrientation) :
    Silbot.look ⟨false,false⟩ c i o =
      ⟨fun d => Silbot.cell ⟨false,false⟩ c ((c i).neighbour o d), fun _ _ => .hidden,
        fun _ => false, fun _ _ => false⟩ := by
  simp only [Silbot.look, Bool.false_and]
  congr
  all_goals simp [Silbot.edgeOccupied, Silbot.Uses, hc]

end MobilityMatters.Survey.ScatteringAmoebots.Shared
