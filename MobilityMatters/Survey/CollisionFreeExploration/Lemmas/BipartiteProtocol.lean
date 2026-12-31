module

public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.DartUXS
public import MobilityMatters.Survey.CollisionFreeExploration.Models.TwoPresencePebblesBipartite
public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.BipartiteSync
public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.BipartiteDart

@[expose] public section

/-!
# Collision-free exploration of bipartite graphs with two pebble colours in polynomial time

Hub task 410 (split), lemma file of the family `collision-free-exploration`: the content of the
result row `obligation_Das2025Collisionfree_two_presence_pebbles_bipartite_0`
([Das2025Collisionfree], §2.3, Theorem 2.3, p. 30), stated over the generated model
`Models.model_two_presence_pebbles_bipartite` (two anonymous agents told `n`, sensing the
presence of the other agent on a neighbouring node, seeing the pebble of their own node and the
port by which they entered it; adversarial wake-up; bipartite connected graphs with `n ≥ 3`).

The theorem is the generated statement of the row with `M := model_two_presence_pebbles_bipartite`
(`Claims.collision_free_exploration.obligation_Das2025Collisionfree_two_presence_pebbles_bipartite_0`):
some admissible algorithm with at most `2` pebble colours solves every admitted instance, and
every agent has stopped `O((n + 1) ^ p)` rounds after the later wake-up (`SettledBy`, counted
from `lastWake`, as the model's docstring records).

The universal word is `DartUXS.exists_dart_uxs`; two agents on adjacent nodes that follow it in
the same rounds never meet (`DartUXS.dartWalk_apart`).

## The algorithm (`BipartiteAlgo.bipAlgo`, hub task 493)

Pebble values `0`, `1`, `2` (two colours). With the mover on `x`, the waiter on `y`:
* `x` next to `y`: pebble `2` on `x` if port `0` of `x` leads to `y`, else `1`; `u := x` and
  `m` is the neighbour behind port `1` (resp. `0`), at distance `2` from `y`.
* `x` farther: pebble `1` on a shortest path from `x` to the neighbour `u` of `y`; `m` is the
  node before `u`. The mover walks the path by probing the ports of each path node in order
  (skipping the port it entered by) and going back from unpebbled nodes; `u` is the pebbled node
  where it senses presence.
* Handshake: the mover cycles "two rounds on `u`, `4n` rounds on `m`" until it senses presence
  on `m`; the waiter stays on `y` until it has sensed presence, presence, absence, then visits
  the neighbours of `y` in port order until it senses presence. Both sense it in the same round,
  on adjacent nodes, and from that round follow the universal dart word `word n` from the dart
  `(node, 0)`, one letter per round, and stop together.
The rule is a Mealy machine folded over the history (`BipartiteAlgo.tr`, `machine`); the oracle
places any pebbling meeting the contract `BipartiteAlgo.PlaceOk` (the shortest-path placement
above meets it, `BipartiteAlgo.placement_exists`).

**Relation to Das's algorithm (§2.3, pp. 29-30).** The same three phases (bring the mover next
to the waiter along a black-pebbled shortest path; learn a common round; run
ExploreUniversal(n) together) and the same red/black rule at distance `1`, with these changes:
(1) the waiter starts its handshake after *two* consecutive rounds of presence followed by
absence, not after one absence, so that the mover's one-round probes of the neighbours of `y`
cannot start it early; (2) both agents start the universal word from the two adjacent nodes
where they sensed each other (`m` and a neighbour of `y`), in that very round, instead of first
moving back to `u` and `y`; (3) the mover's cycle is two rounds on `u` and `4n` rounds on `m`
(Das: `2n` rounds); (4) the mover is the first start node unless the two are adjacent and it
has degree `1` (Das: the one of larger degree, with a special case for degree `n - 1`);
(5) the oracle is any pebbling meeting the contract, which the shortest-path placement does.
The proof of Theorem 2.3 bounds the first two phases by `O(m)` and `O(n)` rounds; here they take
at most `8 (n + 1) ^ 2` rounds from the later wake-up (`BipartiteAlgo.sync_phase`).

**Where the bound comes from.** Both agents have stopped `8 (n + 1) ^ 2 + |word n| + 1` rounds
after `lastWake` (`solves_stoppedBy`), and `|word n| ≤ c (n + 1) ^ q` (`BipartiteAlgo.word_spec`,
from `DartUXS.exists_dart_uxs`: `12 (n + 1) ^ 10`), so the exponent is `p = q + 2` and the
constant `9 + c` (`time_poly`). The time is counted from `lastWake`, as the model reads it.

**Declared deviations of hub task 187 relied on.** Time from `lastWake` (`SettledBy`, at most
the paper's measure); exact `n` (E2: the agents are told `n` itself, used for the word and the
`4n` wait); the entry port (E3: `View.entry`, used to go back from a probe, from `m` to `u`,
and for the pointer of the dart word); the oracle reads `(g, k, start)` only (E1: the placement
is a function of the graph and the start nodes).

| Source | Lean | Status |
|---|---|---|
| [Das2025Collisionfree] Theorem 2.3 (two colours, bipartite, polynomial time) | `bipartite_two_colour_poly` | PROVED (via `BipartiteAlgo.placement_exists`, `sync_phase`, `dart_phase`, hub tasks 503-505, all proved; up to the declared deviations below) |
| §2.3 the run on an admitted instance | `solves_stoppedBy` | PROVED |
| non-vacuity: the path of three nodes is admitted | `p3Inst_wf` | PROVED |
-/

namespace MobilityMatters.Survey.CollisionFreeExploration.BipartiteProtocol

open MobilityMatters.Formalization hiding Covers
open MobilityMatters.Assemble.CollisionFree
open MobilityMatters.Survey.CollisionFreeExploration.Models

/-! ## The path of three nodes: a covered instance -/

/-- The **path of three nodes** `0 - 1 - 2` (as `Proofs.p3`, repeated: `Proofs.lean` is a row
proof file and is not imported). -/
abbrev p3 : CFGraph where
  n := 3
  deg v := if v.val = 1 then 2 else 1
  nbr v p := if v.val = 1 then (if p = 0 then 0 else 2) else 1
  back v _ := if v.val = 1 then 0 else (if v.val = 0 then 0 else 1)

/-- The path of three nodes `p3` has consistent port numbering (`CFGraph.PortsOk`): the degree and neighbour tables are in range, the back-ports are correct, and distinct ports of a node lead to distinct neighbours. Proved by case analysis on the three nodes. -/
theorem p3_portsOk : p3.PortsOk := by
  refine ⟨by decide, by decide, ?_⟩
  intro v p q hp hq h
  change Fin 3 at v
  fin_cases v <;> simp [p3] at hp hq h ⊢ <;>
    first | omega | (split_ifs at h <;> omega)

/-- The path of three nodes `p3` is connected: for every pair of nodes there is an explicit port sequence leading from the first to the second, checked by `decide` on each of the nine cases. -/
theorem p3_connected : p3.Connected := by
  intro u v
  change Fin 3 at u v
  fin_cases u <;> fin_cases v
  exacts [⟨[], by decide⟩, ⟨[0], by decide⟩, ⟨[0, 1], by decide⟩, ⟨[0], by decide⟩,
    ⟨[], by decide⟩, ⟨[1], by decide⟩, ⟨[0, 0], by decide⟩, ⟨[0], by decide⟩, ⟨[], by decide⟩]

/-- One agent on an end, the other on the middle node, woken together. -/
abbrev p3Inst : CFInstance where
  g := p3
  k := 2
  start := ![0, 1]
  wake := ![0, 0]
  bound := 3

open MobilityMatters.Survey.CollisionFreeExploration.BipartiteAlgo in
/-- Non-vacuity: the instance `p3Inst` (two agents on the path of three nodes, woken together, bound `3`) is well-formed for the algorithm axioms `ax` in the bipartite model. It supplies valid ports, connectivity, `k = 2` and `n = 3 ≤ 3`, distinct start nodes, and a bipartition colouring by the parity of the node index. -/
theorem p3Inst_wf : WellFormed ax p3Inst := by
  refine ⟨p3_portsOk, p3_connected, ?_, (⟨rfl, le_refl _⟩ : 2 = 2 ∧ 3 ≤ 3),
    fun h => absurd h (by decide), fun h => absurd h (by decide),
    (⟨fun v => decide (v.val = 1), by decide⟩ : TopologyOk .bipartite p3)⟩
  intro a b hab
  change Fin 2 at a b
  fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab (by decide)

/-! ## The run on an admitted instance -/

open MobilityMatters.Survey.CollisionFreeExploration.BipartiteAlgo in
/-- **Every admitted instance is solved**, and both agents have stopped
`8 (n + 1) ^ 2 + |word n| + 1` rounds after the later wake-up. -/
theorem solves_stoppedBy (w : CFInstance) (hw : WellFormed ax w) :
    Solves ax bipAlgo w ∧
      StoppedBy ax bipAlgo w (8 * (w.g.n + 1) ^ 2 + (word w.g.n).length + 1) := by
  obtain ⟨a, b, hab, d, path, hpl⟩ := pebbles_good w hw
  obtain ⟨t, ht, hnc, hadj, hs⟩ := sync_phase w hw a b hab d path hpl
  obtain ⟨hnc2, hcov, hstop⟩ := dart_phase w hw a b hab t hadj hs
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro s i j hij
    by_cases hst : s ≤ t
    · exact hnc s hst i j hij
    · have := hnc2 (s - t) i j hij
      rwa [show t + (s - t) = s by omega] at this
  · intro v
    obtain ⟨s, i, h⟩ := hcov v
    exact ⟨t + s, i, h⟩
  · intro i
    exact ⟨_, hstop i, fun h => absurd h (by decide)⟩
  · intro i
    have h := run_add_of_stopped ax bipAlgo w _ i (hstop i)
      (lastWake w + (8 * (w.g.n + 1) ^ 2 + (word w.g.n).length + 1) -
        (t + (word w.g.n).length + 1))
    rw [show t + (word w.g.n).length + 1 + (lastWake w + (8 * (w.g.n + 1) ^ 2 +
        (word w.g.n).length + 1) - (t + (word w.g.n).length + 1)) =
        lastWake w + (8 * (w.g.n + 1) ^ 2 + (word w.g.n).length + 1) by omega] at h
    rw [h]; exact hstop i

/-- The time bound as a polynomial. -/
theorem time_poly (c q n L : ℕ) (hL : L ≤ c * (n + 1) ^ q) :
    8 * (n + 1) ^ 2 + L + 1 ≤ (9 + c) * (n + 1) ^ (q + 2) + (9 + c) := by
  have h1 : (n + 1) ^ 2 ≤ (n + 1) ^ (q + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : (n + 1) ^ q ≤ (n + 1) ^ (q + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : c * (n + 1) ^ q ≤ c * (n + 1) ^ (q + 2) := Nat.mul_le_mul_left _ h2
  nlinarith

/-- **[Das2025Collisionfree] Theorem 2.3** over the generated model: two pebble colours suffice
for collision-free exploration of bipartite graphs by two agents sensing presence, in time
polynomial in `n`. -/
theorem bipartite_two_colour_poly : ∃ p : ℕ,
    ClaimT model_two_presence_pebbles_bipartite (Bound.finite) (Bound.atMost (fun _ => 2))
      (Bound.finite)
      (Bound.bigO (fun w => (model_two_presence_pebbles_bipartite.size w + 1) ^ p)) := by
  obtain ⟨c, q, hlen, -⟩ := BipartiteAlgo.word_spec
  refine ⟨q + 2, ⟨BipartiteAlgo.bipAlgo, BipartiteAlgo.bipAlgo_admissible⟩, 0,
    ⟨⟨p3Inst, p3Inst_wf⟩, trivial, trivial⟩, fun _ _ => le_refl _, trivial, ⟨⟨9 + c, ?_⟩, ?_⟩, ?_⟩
  · rintro ⟨w, hw⟩ -
    have h := settledBy_of_stoppedBy BipartiteAlgo.ax BipartiteAlgo.bipAlgo w (solves_stoppedBy w hw).2
    exact le_trans (time_le_of_settledBy BipartiteAlgo.ax BipartiteAlgo.bipAlgo w h) (time_poly c q w.g.n _ (hlen _))
  · rintro ⟨w, hw⟩ -
    exact ⟨_, settledBy_of_stoppedBy BipartiteAlgo.ax BipartiteAlgo.bipAlgo w (solves_stoppedBy w hw).2⟩
  · rintro ⟨w, hw⟩ -
    exact (solves_stoppedBy w hw).1

end MobilityMatters.Survey.CollisionFreeExploration.BipartiteProtocol
