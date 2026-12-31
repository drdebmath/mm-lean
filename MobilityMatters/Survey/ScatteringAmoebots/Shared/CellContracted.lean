module

public import MobilityMatters.Assemble.Matter.Silbot

@[expose] public section

/-!
# A contracted cell at a particle head

Shared helper of the SILBOT scattering pieces (hub task 4998, deduplicating `cell_contracted`
of `Rows/SilbotRemaining/{Basic,Reversing,Slide}.lean`, namespaces `Easy`, `Rev`, `Slide`).

| source | Lean name | status |
|---|---|---|
| SILBOT one-hop reading: a node whose head is a contracted particle reads `.contracted` ([Navarra2025Scattering] §2) | `cell_contracted` | PROVED |
-/

namespace MobilityMatters.Survey.ScatteringAmoebots.Shared

open MobilityMatters.Assemble.Matter

/-- **A contracted cell at a particle head**: if particle `j` of configuration `c` is contracted
(`(c j).tail = none`) with head `x`, then `Silbot.cell s c x = .contracted` for every sensing
`s`. -/
theorem cell_contracted {n : ℕ} (s : Silbot.Sensing) (c : Fin n → Silbot.Shape) (j : Fin n)
    (x : Matter.Node) (h : (c j).head = x) (ht : (c j).tail = none) :
    Silbot.cell s c x = .contracted := by
  simp only [Silbot.cell]
  rw [ite_eq_left ⟨j, h, ht⟩]

end MobilityMatters.Survey.ScatteringAmoebots.Shared
