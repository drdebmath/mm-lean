module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Qnschedule
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Qnframeinj
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Qnvectorocc
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Qnviewnone
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Qntransportorigin
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Qntransportframe

@[expose] public section

/-!
# Shared helpers of the `TAQNbr` runs on the hypercube, round robin

Declarations that the three files `HypercubeUPath3EndOutHighCOutTAQNbrRNear`, `...RStay` and
`...ROutFInBack` (hub task #6499) each repeated word for word: the coordinate of two equal flips,
the dependence of the no-multiplicity view on the occupied set, the injectivity and the view
invariance of the transport `Qntransportorigin.qnTransport`, and the round-robin schedule
`qnActive` of three robots.  Source: [Cicerone2025Gathering] §5.2 p.9 (the runs of the proof of
Corollary 1 p.8).

| Source | Lean name | Status |
| --- | --- | --- |
| §5.2 p.9, helper | `qnFlipIndex`, `qnViewOcc`, `qnTransportInj`, `qnTransportView` | PROVED |
| §3 p.4, round-robin schedule | `qnActive`, `qnSchedule` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Qntransportview

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06
open MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Qntransportorigin (qnTransport)

/-- If flipping `p` at `i` and at `j` give the same word, then the flipped coordinates coincide: `i = j`. -/
theorem qnFlipIndex {d : ℕ} {p : Fin d → Bool} {i j : Fin d}
    (h : flipR p i = flipR p j) : i = j := by
  by_contra hij
  have hi := congrFun h i
  cases hp : p i <;> simp [flipR, hp, hij] at hi

/-- The view (no multiplicity detection) depends only on the set of occupied nodes. -/
theorem qnViewOcc {d k k' : ℕ} (c : Fin k → Fin d → Bool) (c' : Fin k' → Fin d → Bool)
    (h : ∀ x, (∃ j, c j = x) ↔ (∃ j, c' j = x)) (p : Fin d → Bool)
    (π : Equiv.Perm (Fin d)) :
    hview .none c p π = hview .none c' p π := by
  funext z
  simp only [Shared.Qnviewnone.qnViewNone, h]

/-- The transport `qnTransport y q π` is injective: it is the composite of the injective frame maps `hframe y 1` and `hframe q π`. -/
theorem qnTransportInj {d : ℕ} (y q : Fin d → Bool) (π : Equiv.Perm (Fin d)) :
    Function.Injective (qnTransport y q π) :=
  (Shared.Qnframeinj.qnFrameInj q π).comp (Shared.Qnframeinj.qnFrameInj y 1)

/-- Transporting the three configuration entries `x₀`, `x₁`, `x₂` and the observer `p` from the frame at `y` with frame `1` to the frame at `q` under `π` leaves the no-multiplicity view unchanged. -/
theorem qnTransportView {d : ℕ} (y q x₀ x₁ x₂ p : Fin d → Bool)
    (π : Equiv.Perm (Fin d)) :
    hview .none ![qnTransport y q π x₀, qnTransport y q π x₁, qnTransport y q π x₂]
      (qnTransport y q π p) π = hview .none ![x₀, x₁, x₂] p 1 := by
  funext z
  simp only [Shared.Qnviewnone.qnViewNone, Shared.Qntransportframe.qnTransportFrame,
    Shared.Qnvectorocc.qnVectorOcc, (qnTransportInj y q π).eq_iff]

/-- The robot activated in round `t` of the round-robin schedule: the residue `t % 3`, viewed as an element of `Fin 3`. -/
def qnActive (t : ℕ) : Fin 3 := ⟨t % 3, by omega⟩

/-- Activating exactly the singleton `{qnActive t}` in each round `t` is allowed by the hypercube round-robin scheduler `Models.axes_hypercube_rr.scheduler` for its order. -/
theorem qnSchedule :
    Models.axes_hypercube_rr.scheduler.allows Models.axes_hypercube_rr.order
      (fun t => ({qnActive t} : Set (Fin 3))) :=
  Shared.Qnschedule.qnSchedule_of_mod qnActive (fun _ => rfl)

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Qntransportview
