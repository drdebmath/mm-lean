module

public import MobilityMatters.Formalization.Bound.Dispersion.Directed
public import MobilityMatters.Formalization.Bound.Dispersion.DirectedHop

@[expose] public section

/-!
# No dispersion from a root that does not reach every node (variants `directed`, `directed_hop`)

Hub task #6377 (audits #204, #205; class of instances from #43).  [Italiano2022Directed] Theorem 2
(p. 4): "It may not always be possible to solve Dispersion on a directed graph that is not strongly
connected."  Its proof and the remark after it place `n` robots on one node `u` of a digraph with a
node `v` not reachable from `u`: the robots stay on nodes reachable from `u`, so `v` stays empty and
two of the `n` robots share a node.

| Source | Lean name | Status |
|---|---|---|
| [Italiano2022Directed] Theorem 2 (p. 4), local communication | `obligation_lb_Italiano2022Directed_directed_3_at_model` | PROVED |
| [Italiano2022Directed] Theorem 2 (p. 4), 1-hop communication | `obligation_lb_Italiano2022Directed_directed_hop_2_at_model` | PROVED (outgoing 1-hop view, see below) |
| the same with incoming 1-hop visibility | `impossible_inView` | PROVED (companion, not a survey row) |
| proof of Theorem 2: every robot stays on a node reachable from its start | `reach_of_moves` | PROVED |
| proof of Theorem 2: with `k = n`, two robots share a node in every round | `not_injective_of_moves` | PROVED |

**Reading.**  Both rows are `ImpossibleOnClassT`: the class `RootedUnreachable` (`k = n` robots with
distinct identifiers on one node `u`, some node not reachable from `u`) has an instance, and no
program solves dispersion on any instance of the class.  This is the instance family of the paper's
proof, for every such digraph and every program.

**Where the bound comes from.**  Only the movement rule is used: a robot leaves by an out-port or
stays (`moveBy`).  Nothing depends on what the robots see, on the identifiers or on the register
bound in `Solves`; already the first half of `DispersedAt` (distinct nodes in some round) fails in
every round.

**Declared deviations.**
* Audit #205 DM6 (engine finding GA-dir-in): `model_directed_hop` shows a robot the registers on its
  out-neighbours only, while the paper's 1-hop model is symmetric.  `impossible_inView` proves the
  same statement for the engine that also shows occupied in-neighbours
  (`composeDirectedInViewOutside`), so the result does not rest on the poorer view.
* Audit #204 M2: identifiers from `[0, k + k²)` for the paper's `[1, k^O(1)]`; not used by the proof.
* `DiGraph` admits self-loops and parallel arcs, so the class contains more digraphs than the paper's.
-/

namespace MobilityMatters.Survey.Dispersion.Rows.DirectedUnreachable

open MobilityMatters.Formalization
open MobilityMatters.Assemble.DirectedAgents
open MobilityMatters.Survey.Dispersion.Models

/-- One movement command keeps a robot on the nodes reachable from `u`: from a node reachable from
`u`, the node reached by naming any port (or none) is reachable from `u`. -/
theorem reach_moveBy {n : ℕ} {G : DiGraph n} {u v : Fin n} (h : G.Reach u v) (o : Option ℕ) :
    G.Reach u (moveBy G v o) := by
  cases o with
  | none => exact h
  | some p =>
    simp only [moveBy]
    split
    · rename_i hp
      induction h with
      | refl v => exact .step v ⟨p, hp⟩ _ (.refl _)
      | step v q _ _ ih => exact .step v q _ (ih hp)
    · exact h

/-- **The invariant of Theorem 2's proof** ([Italiano2022Directed] p. 4): when the positions change
only by movement commands, every robot is, in every round, on a node reachable from its start. -/
theorem reach_of_moves {n k : ℕ} {G : DiGraph n} {pos : ℕ → Fin k → Fin n}
    (hmove : ∀ t i, ∃ o, pos (t + 1) i = moveBy G (pos t i) o) (t : ℕ) (i : Fin k) :
    G.Reach (pos 0 i) (pos t i) := by
  induction t with
  | zero => exact .refl _
  | succ t ih =>
    obtain ⟨o, ho⟩ := hmove t i
    rw [ho]
    exact reach_moveBy ih o

/-- **Theorem 2's contradiction** ([Italiano2022Directed] p. 4): on an instance of the class
`RootedUnreachable`, whatever the movement commands, the robots are on distinct nodes in no round.
Distinct nodes for `k = n` robots would occupy the unreachable node. -/
theorem not_injective_of_moves {w : DInstance} (hw : RootedUnreachable w)
    {pos : ℕ → Fin w.team → Fin w.n} (h0 : ∀ i, pos 0 i = w.start i)
    (hmove : ∀ t i, ∃ o, pos (t + 1) i = moveBy w.G (pos t i) o) (t : ℕ) :
    ¬ Function.Injective (pos t) := by
  obtain ⟨hk, -, -, u, hu, v, hv⟩ := hw
  intro hinj
  obtain ⟨i, hi⟩ := ((Fintype.bijective_iff_injective_and_card (pos t)).2
    ⟨hinj, by simpa using hk⟩).2 v
  have h := reach_of_moves hmove t i
  rw [h0, hu, hi] at h
  exact hv h

/-- No program of the directed engine, with local (`hop = false`) or outgoing 1-hop (`hop = true`)
communication, is dispersed in any round on an instance of `RootedUnreachable`. -/
theorem not_dispersedAt {w : DInstance} (hw : RootedUnreachable w) (hop : Bool) (alg : DProgram)
    (t : ℕ) : ¬ DispersedAt hop alg w t := fun h =>
  not_injective_of_moves hw (pos := fun t i => (run hop alg w t i).1) (fun _ => rfl)
    (fun _ _ => ⟨_, rfl⟩) t h.1

/-- No program of the engine with incoming 1-hop visibility is dispersed in any round on an instance
of `RootedUnreachable`. -/
theorem not_dispersedAt_inView {w : DInstance} (hw : RootedUnreachable w) (alg : DInProgram)
    (t : ℕ) : ¬ InView.DispersedAt alg w t := fun h =>
  not_injective_of_moves hw (pos := fun t i => (InView.run alg w t i).1) (fun _ => rfl)
    (fun _ _ => ⟨_, rfl⟩) t h.1

/-- **Row `lb_directed_3`** ([Italiano2022Directed] Theorem 2, p. 4), local communication: the class
`RootedUnreachable` has an instance, and no program disperses on any of its instances. -/
theorem obligation_lb_Italiano2022Directed_directed_3_at_model :
    Claims.dispersion.obligation_lb_Italiano2022Directed_directed_3_at_model :=
  ⟨model_directed_outside_nonempty, fun alg _ hw hs =>
    hs.1.elim fun t ht => not_dispersedAt hw _ alg t ht⟩

/-- **Row `lb_directed_hop_2`** ([Italiano2022Directed] Theorem 2, p. 4), 1-hop communication: the
class `RootedUnreachable` has an instance, and no program disperses on any of its instances. -/
theorem obligation_lb_Italiano2022Directed_directed_hop_2_at_model :
    Claims.dispersion.obligation_lb_Italiano2022Directed_directed_hop_2_at_model :=
  ⟨model_directed_hop_outside_nonempty, fun alg _ hw hs =>
    hs.1.elim fun t ht => not_dispersedAt hw _ alg t ht⟩

/-- **Theorem 2 with incoming 1-hop visibility**: the same impossibility for the engine in which a
robot also reads the registers on occupied in-neighbours, for any axes and goal record. -/
theorem impossible_inView (axes : Assemble.GraphAgents.GraphAgentAxes)
    (goal : Assemble.GraphAgents.GraphAgentGoal) :
    ImpossibleOnClassT (composeDirectedInViewOutside axes goal) :=
  ⟨composeDirectedInViewOutside_nonempty axes goal, fun alg _ hw hs =>
    hs.1.elim fun t ht => not_dispersedAt_inView hw alg t ht⟩

end MobilityMatters.Survey.Dispersion.Rows.DirectedUnreachable

#print axioms MobilityMatters.Survey.Dispersion.Rows.DirectedUnreachable.obligation_lb_Italiano2022Directed_directed_3_at_model
#print axioms MobilityMatters.Survey.Dispersion.Rows.DirectedUnreachable.obligation_lb_Italiano2022Directed_directed_hop_2_at_model
#print axioms MobilityMatters.Survey.Dispersion.Rows.DirectedUnreachable.impossible_inView
