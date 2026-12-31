module

public import MobilityMatters.Assemble.DynamicRing
public import MobilityMatters.Formalization.Claims.DynamicExploration.Ring

@[expose] public section

/-!
# The models of `DynamicRing` for the variant `Ring`

Moved on 13 Nov 2026 from `MobilityMatters/Assemble/DynamicRing.lean`, verbatim and in the same namespaces (the full
names are unchanged): the declarations that read the generated claims, so that a change
of a statement no longer rebuilds what imports `DynamicRing.lean` (`scripts/split_claims_readers.py`).
-/

namespace MobilityMatters.Assemble.DynamicRing

open MobilityMatters.Assemble.DynamicGraph
open MobilityMatters.Formalization
variable {State : Type}

/-- `State` is fixed per assembled model but may be any small type. The framework's
colour and bit fields are placeholders here: this assembler proves an agent bound,
not bounds on memory or colours. -/
noncomputable def assemble (State : Type) : Model where
  assumptions := Claims.dynamic_exploration.assumptions_ring
  World := World
  Algo := Algorithm State
  goal := Solves
  Solves := Solves
  team := World.team
  size := fun w => w.n + 3
  edges := fun w => w.n + 3
  degree := fun _ => 2
  agents := Algorithm.k
  colours := fun _ => 0
  bits := fun _ _ => 0
  time := decisionTime
  timeBounded := fun a w => ∃ T, UniformBound a w T
  admits := fun a w => w.team = a.k
  knownBound := fun w => w.n + 3 + w.boundSlack

/-- The model's time is the decision time (10 Nov 2026; before, it was `duration`). -/
theorem assemble_time (State : Type) : (assemble State).time = decisionTime := rfl

/-- The model's known bound `N` is the bound every agent reads (`observation`). -/
theorem assemble_knownBound (State : Type) (w : World) :
    (assemble State).knownBound w = w.n + 3 + w.boundSlack := rfl

theorem observation_upperBound (a : Algorithm State) (w : World) (c : Config a w) (i : Fin a.k) :
    (observation a w c i).upperBound = (assemble State).knownBound w := rfl

/-- The duration (the engine's convention, the stop counted in the configuration that records
it) is a uniform bound.  Until 10 Nov 2026 the conclusion read
`UniformBound a w ((assemble State).time a w)`, the same proposition while the model's time
was `duration`; the model's time is now the decision time (`decisionTime_is_bound`). -/
theorem duration_is_bound (a : Algorithm State) (w : World)
    (h : (assemble State).timeBounded a w) :
    UniformBound a w (duration a w) :=
  duration_spec a w h

/-- **The model's time is a uniform bound in the decision convention**: by configuration
`time`, in every execution, the ring is explored and every agent has decided to stop. -/
theorem decisionTime_is_bound (a : Algorithm State) (w : World)
    (h : (assemble State).timeBounded a w) :
    UniformDecision a w ((assemble State).time a w) :=
  decisionTime_spec a w h

/-- The model's time plus the round that records the stop is a uniform bound in the engine's
convention. -/
theorem time_succ_is_bound (a : Algorithm State) (w : World)
    (h : (assemble State).timeBounded a w) :
    UniformBound a w ((assemble State).time a w + 1) :=
  uniformBound_succ_of_uniformDecision a w _ (decisionTime_spec a w h)

/-- Any uniform execution bound is also an upper bound on the measured duration. -/
theorem duration_le_of_uniformBound (a : Algorithm State) (w : World) (T : ℕ)
    (h : UniformBound a w T) : (assemble State).time a w ≤ T :=
  decisionTime_le_of_uniformDecision a w T (uniformDecision_of_uniformBound a w T h)

/-- Any uniform decision bound is an upper bound on the model's time. -/
theorem time_le_of_uniformDecision (a : Algorithm State) (w : World) (T : ℕ)
    (h : UniformDecision a w T) : (assemble State).time a w ≤ T :=
  decisionTime_le_of_uniformDecision a w T h

theorem obligation_lb_DiLuna2020Dynamic_ring_0_assembled (State : Type) :
    Claims.dynamic_exploration.obligation_lb_DiLuna2020Dynamic_ring_0 (assemble State) rfl := by
  intro a w h hk
  exact no_small_team a w h hk

theorem admitted_small_team : (assemble ℕ).admits singleAlgorithm singleWorld ∧
    (assemble ℕ).agents singleAlgorithm < 2 := by
  change 1 = 1 ∧ 1 < 2
  decide

theorem witness_admitted : (assemble ℕ).admits witnessAlgorithm witnessWorld := by
  change 2 = 2
  rfl

#print axioms obligation_lb_DiLuna2020Dynamic_ring_0_assembled

#print axioms duration_is_bound

#print axioms duration_le_of_uniformBound

#print axioms decisionTime_is_bound

#print axioms time_succ_is_bound

#print axioms time_le_of_uniformDecision

#print axioms admitted_small_team

end MobilityMatters.Assemble.DynamicRing
