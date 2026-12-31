module

public import MobilityMatters.Survey.CollisionFreeExploration.Models.TwoPresencePebbles
public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.ThreeColourPlace
public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.ThreeColourGenRun
public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.ThreeColourStarRun
public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.BipartiteProtocol

@[expose] public section

/-!
# Collision-free exploration of every graph with three pebble colours

Hub task 409 (split), lemma file of the family `collision-free-exploration`: the content of the
result row `obligation_Das2025Collisionfree_two_presence_pebbles_0` ([Das2025Collisionfree],
§2.2, Theorem 2.2, p. 28; the time `O(Δ^D)` is the remark of §2.3, p. 29), stated over the
generated model `Models.model_two_presence_pebbles` (two anonymous agents told `n`, sensing the
presence of the other agent on a neighbouring node, seeing the pebble of their own node and the
port by which they entered it; adversarial wake-up; connected graphs with `n ≥ 3`).

The theorem is the generated statement of the row with `M := model_two_presence_pebbles`
(`Claims.collision_free_exploration.obligation_Das2025Collisionfree_two_presence_pebbles_0`):
some admissible algorithm with at most `3` pebble colours solves every admitted instance, and
every agent has settled `O(Δ ^ D)` rounds after the later wake-up (`SettledBy`, counted from
`lastWake`), `Δ` the maximum degree and `D` the diameter.

## The algorithm (`ThreeColourAlgo.algo3`, hub task 494)

Pebbles `0`, `1` (R), `2` (B), `3` (G). The start pebble gives the role: `1`/`2` Y, `0`/`3` X.
General case: X waits on `x`; Y brings itself next to `x` (by `E(y)`, Das's iterative deepening
exploration, or along the pebbled path), signals by one round on a neighbour `a` of `x` followed
by waiting on `b ∉ N[x]`; X answers by probing its ports (Y senses it on `b`), rests, and explores
by `E(x)` until the pebble `3`; meanwhile Y travels the pebbled shortest path `P` in `G - x` to
its end `z` (the last node `E(x)` visits first) and stops there. Star case (a start of degree
`n - 1`): Y tours the neighbours of `y` skipping `x` (pebble `1`/`3` before it) and parks on a
marked `b` (pebble `2`/`3`) after the same handshake. The full description and its relation to
Das's four phases (§2.2.2, p. 8) are in the docstring of `Lemmas/ThreeColourAlgo.lean`.

**Where the bound comes from.** Both runs settle within `64 (n + Δ^D)` rounds after `lastWake`
(`ThreeColourGenRun.gen_run`, `ThreeColourStarRun.star_run`): two explorations `E(·)` of at most
`16 Δ^D` moves each (iterative deepening up to the diameter) and `O(n)` rounds of handshake,
waiting and path travel. With the Moore bound `n ≤ 2 Δ^D` (`ThreeColourAlgo.moore`) this is at
most `192 Δ^D` (`bound_le`). Das's `O(Δ^D)` is a remark without proof (§2.3, p. 29).

**Declared deviations of hub task 186 relied on.** Time from `lastWake` (`SettledBy`, at most the
paper's measure); exact `n` (E2: used for the `4n`, `2n`, `16n` waits and to recognise degree
`n - 1`); the entry port (E3: back moves of the probes and of `E(·)`, the DFS stack); the oracle
reads `(g, k, start)` only (E1); a sleeping agent is sensed (the model's presence; X may wait
asleep next to Y).

| source | Lean name | status |
|---|---|---|
| [Das2025Collisionfree] Theorem 2.2 (three colours) with the time of §2.3 | `three_colour_explore` | PROVED (via subtasks 652-655, all sorry-free: `ThreeColourAlgo` walk lemmas and `moore`, `ThreeColourPlace.pebbles_good`, `ThreeColourGenRun.gen_run`, `ThreeColourStarRun.star_run`; standard axioms) |
| the run on an admitted instance | `run_both` | PROVED (from the same subtasks) |
| `64 (n + Δ^D) ≤ 192 Δ^D + 192` | `bound_le` | PROVED (from `moore`) |
| non-vacuity: the path of three nodes (`BipartiteProtocol.p3`, imported) is admitted | `p3Inst_wf` | PROVED |
-/

namespace MobilityMatters.Survey.CollisionFreeExploration.ThreeColourProtocol

open MobilityMatters.Formalization hiding Covers
open MobilityMatters.Assemble.CollisionFree
open MobilityMatters.Survey.CollisionFreeExploration.Models

open MobilityMatters.Survey.CollisionFreeExploration.ThreeColourAlgo in
/-- **Every admitted instance is solved**, settled within `64 (n + Δ ^ D)` rounds after the
later wake-up. -/
theorem run_both (w : CFInstance) (hw : WellFormed ax w) :
    Solves ax algo3 w ∧ SettledBy ax algo3 w (64 * (w.g.n + dd w.g)) := by
  obtain ⟨a, b, hab, hg⟩ := ThreeColourPlace.pebbles_good w hw
  rcases hg with ⟨P, hP⟩ | ⟨iq, hS⟩
  · exact ThreeColourGenRun.gen_run w hw a b hab P hP
  · exact ThreeColourStarRun.star_run w hw a b hab iq hS

open MobilityMatters.Survey.CollisionFreeExploration.ThreeColourAlgo in
/-- The time bound as `O(Δ ^ D)`, by the Moore bound. -/
theorem bound_le (w : CFInstance) (hw : WellFormed ax w) :
    64 * (w.g.n + dd w.g) ≤ 192 * dd w.g + 192 := by
  have hm := moore w.g hw.1 hw.2.1 hw.2.2.2.1.2
  omega

/-! ## The path of three nodes: an admitted instance

The graph `p3` and its facts `p3_portsOk`, `p3_connected` are those of the lemma file
`Lemmas/BipartiteProtocol.lean` (imported); only the instance and its well-formedness under this
variant's `ax` are new here. -/

/-- One agent on an end, the other on the middle node, woken together, on the path of three nodes
`BipartiteProtocol.p3`. -/
abbrev p3Inst : CFInstance where
  g := BipartiteProtocol.p3
  k := 2
  start := ![0, 1]
  wake := ![0, 0]
  bound := 3

open MobilityMatters.Survey.CollisionFreeExploration.ThreeColourAlgo in
theorem p3Inst_wf : WellFormed ax p3Inst := by
  refine ⟨BipartiteProtocol.p3_portsOk, BipartiteProtocol.p3_connected, ?_, (⟨rfl, le_refl _⟩ : 2 = 2 ∧ 3 ≤ 3),
    fun h => absurd h (by decide), fun h => absurd h (by decide), trivial⟩
  intro a b hab
  change Fin 2 at a b
  fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab (by decide)

/-- **[Das2025Collisionfree] Theorem 2.2** over the generated model: three pebble colours suffice
for collision-free exploration of every connected graph by two agents sensing presence, in time
`O(Δ ^ D)`. -/
theorem three_colour_explore :
    ClaimT model_two_presence_pebbles (Bound.finite) (Bound.atMost (fun _ => 3)) (Bound.finite)
      (Bound.bigO (fun w => (model_two_presence_pebbles.degree w ^
        model_two_presence_pebbles.diameter w))) := by
  refine ⟨⟨ThreeColourAlgo.algo3, ThreeColourAlgo.algo3_admissible⟩, 0,
    ⟨⟨p3Inst, p3Inst_wf⟩, trivial, trivial⟩, fun _ _ => le_refl _, trivial,
    ⟨⟨192, ?_⟩, ?_⟩, ?_⟩
  · rintro ⟨w, hw⟩ -
    exact le_trans (time_le_of_settledBy ThreeColourAlgo.ax ThreeColourAlgo.algo3 w
      (run_both w hw).2) (bound_le w hw)
  · rintro ⟨w, hw⟩ -
    exact ⟨_, (run_both w hw).2⟩
  · rintro ⟨w, hw⟩ -
    exact (run_both w hw).1

end MobilityMatters.Survey.CollisionFreeExploration.ThreeColourProtocol
