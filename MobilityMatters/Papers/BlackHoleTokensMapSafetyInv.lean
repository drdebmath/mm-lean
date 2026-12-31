module

public import MobilityMatters.Papers.BlackHoleTokensMapStepRead
public import MobilityMatters.Papers.BlackHoleTokensMapStepMove
public import MobilityMatters.Papers.BlackHoleTokensMapStepPost

@[expose] public section

/-!
# The safety invariant of the constant-token protocol (hub task 2653, piece 4a-i)

[Flocchini2012PingPong] §4 Theorems 3-4, on [Dobrev2006Searching] §5.  Along every execution of
`BlackHoleTokensMapProto.proto` on a simple 2-connected graph with the black hole `b ≠ h` (any
schedule), some agent is alive, and the history of every agent (dead, terminated or running)
satisfies the phase invariant `BlackHoleTokensMapPhases.PhInvT` (in particular `b` is unexplored in
its current phase).  The invariant is
our own (`BlackHoleTokensMapInvDesign.InvD`, task 6922); its steps are proved in tasks 6934 to 6936.

| source | Lean | status |
|---|---|---|
| some agent alive; every history satisfies the phase invariant | `safety_inv` | PROVED, for our own (repaired) program |
-/

namespace MobilityMatters.Papers.BlackHoleTokensMapSafetyInv

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel
open MobilityMatters.Papers.BlackHoleTokensMapProto

variable {V : Type} [Fintype V] [DecidableEq V] {D : ℕ}

/-- **The safety invariant**: some agent is alive, and every agent's history satisfies the phase
invariant `PhInvT`. -/
theorem safety_inv (G : PortGraph V D) (h b : V) (hG : NoLoops G) (h2 : TwoConnected G)
    (hb : b ≠ h) (σ : ℕ → Fin 2 × Bool) (t : ℕ) :
    (∃ i, Alive (run (net G) b h (proto G h) σ t) i) ∧
    ∀ i, MobilityMatters.Papers.BlackHoleTokensMapPhases.PhInvT G h b
      ((run (net G) b h (proto G h) σ t).state i).hist := by
  exact BlackHoleTokensMapInvDesign.safety_inv_of G h b hG h2 hb
    { first := BlackHoleTokensMapInvDesign.walkerFirst hG h2
      start := BlackHoleTokensMapStepRead.stepStart hG h2
      walk0 := BlackHoleTokensMapStepRead.stepWalk0 hG h2
      walk1 := BlackHoleTokensMapStepMove.stepWalk1
      walk2 := BlackHoleTokensMapStepRead.stepWalk2 hG h2
      walk3 := BlackHoleTokensMapStepMove.stepWalk3
      fetch := BlackHoleTokensMapStepMove.stepFetch
      tail := BlackHoleTokensMapStepPost.stepTail hG h2
      recyc := BlackHoleTokensMapStepMove.stepRecyc
      chase := BlackHoleTokensMapStepPost.stepChase hG h2 } σ t

end MobilityMatters.Papers.BlackHoleTokensMapSafetyInv
