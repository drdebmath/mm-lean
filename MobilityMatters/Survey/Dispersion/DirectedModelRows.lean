module

public import MobilityMatters.Survey.Dispersion.DirectedRows
public import MobilityMatters.Assemble.GraphAgents.MemoryFacts
public import MobilityMatters.Survey.Dispersion.Models.Common
public import MobilityMatters.Survey.Dispersion.Models.Directed
public import MobilityMatters.Survey.Dispersion.Models.DirectedHop
public import MobilityMatters.Survey.Dispersion.Models.Assumptions.DirectedHop
public import MobilityMatters.Survey.Dispersion.Models.Assumptions.Directed
public import MobilityMatters.Assemble.GraphAgents.DirectedInViewOutside

@[expose] public section

/-!
# The rows of the `directed` dispersion variants over the directed engine (12 Nov 2026)

Defect queue item 37: since 12 Nov 2026 `model_directed` and `model_directed_hop` are
composed with `Assemble.DirectedAgents.composeDirected`, definitionally equal
to `Assemble.DirectedAgents.assemble` by the generated per-variant equalities
(out-ports only, strongly connected digraphs, degree parameter `Δ_out`).

* `lb_Italiano2022Directed_directed_0`, `lb_…_directed_hop_0` (`Ω(k)` rounds, Theorem 3; since
  hub tasks 204/205 over the rooted starts): the rooted directed cycle (`needsOmega_rooted`); not vacuous: the rotor program disperses on
  every admitted instance (`DirectedRows.rotor_solves`).
* `Italiano2022Directed_directed_1` (Thm 1(a): `O(k log (k + Δ_out))` bits, memory only; the full row, with
  `O(φ k² + m)` rounds, is proved in `DirectedMerge.lean`): the rotor program, `≤ 3 log₂ (k + Δ_out) + 4` bits
  (`DirectedRows.rotor_bits_le`).
* `Italiano2022Directed_directed_0` (Thm 1(b): `Θ(log (k + Δ_out))` bits, `O(k² Δ_out)` rounds) and
  `_directed_hop_0` (1-hop: `O(k log(k + Δ_out))` bits, `O(kD)` rounds): the rotor program meets the
  memory, its time is not shown to meet the source's bounds; the source's algorithms (a DFS with
  rank-based backtracking paths of at most `k − 1` arcs; a BFS in the 1-hop model) are not
  formalised.  Only the statements without the time slot are proved here
  (`…_memory_only`).  The full row `directed_0` is proved in `DirectedTime.lean` (task 7297), by another
  program of ours.

**The #1176 2b** (hub task #3099, 8 Dec 2026).  The generator patch of #1176 makes
`model_directed_hop` the in-view model `composeDirectedInView` (`Assemble/GraphAgents/DirectedInView.lean`):
its programs (`DInProgram`) also read the registers of the robots on occupied in-neighbours.
* `needsOmega_rooted_inView` RE-PROVES the `Ω(k)` bound over the rooted starts for every in-view
  program (not by lifting: an in-view program has more information).  The argument is unchanged,
  since it uses only movement: a robot advances at most one node per round on the rooted cycle
  (`inView_pos_le`), whatever it reads, so `k` robots are dispersed only from round `k − 1`
  (`inView_cycle_lower`).
* `rotor_claim_log_inView` and `rotor_inView_solves` lift the rotor program by `InView.lift`
  (same run, time and memory: `InView.run_lift`, `InView.dBits_lift`).
The `directed_hop` rows try the in-view proof first and fall back to the outgoing-only proof, so
this file builds before and after the 2b; the fallbacks can be dropped once the 2b is committed.
-/

namespace MobilityMatters.Survey.Dispersion.DirectedModelRows

open MobilityMatters.Formalization
open MobilityMatters.Assemble.DirectedAgents
open MobilityMatters.Survey.Dispersion.DirectedRows
open MobilityMatters.Survey.Dispersion.Models

/-- One admitted instance: one agent on the cycle of one node. -/
theorem cycle1_ok : InstanceOk (cycleInst 1 le_rfl) := cycleInst_ok 1 le_rfl

/-- `Ω(k)` rounds over the **rooted** starts (hub tasks 204/205, R2: the class of
[Italiano2022Directed] Thm 3, `INSTANCE_CLASS`): the witnesses of `needsOmega`, the rooted
directed cycles, are in the class. -/
theorem needsOmega_rooted (axes : MobilityMatters.Assemble.GraphAgents.GraphAgentAxes)
    (goal : MobilityMatters.Assemble.GraphAgents.GraphAgentGoal)
    (communication : MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.Meaning) :
    NeedsOmegaTimeT (composeDirected axes goal communication)
      (fun w => (composeDirected axes goal communication).team w)
      (fun w : DInstance => MobilityMatters.Graphs.Rooted w.start) := by
  intro alg hsol
  refine ⟨1, one_pos, fun N => ?_⟩
  have hk : 1 ≤ N + 1 := by omega
  refine ⟨cycleInst (N + 1) hk, cycleInst_ok _ hk, fun _ _ => rfl, Nat.le_succ_of_le le_rfl,
    Or.inr ?_⟩
  obtain ⟨⟨t, ht⟩, -⟩ := hsol _ (cycleInst_ok _ hk) (fun _ _ => rfl)
  have hb : ∃ T, DTimeBound _ alg (cycleInst (N + 1) hk) T := ⟨t, t, le_rfl, ht⟩
  have := dTime_ge hb (fun t' h => Nat.sub_le_of_le_add (cycle_lower _ alg (N + 1) hk t' h))
  show N + 1 ≤ 1 * dTime _ alg (cycleInst (N + 1) hk) + 1
  omega

/-- **Row `lb_directed_0`**: `Ω(k)` rounds on directed graphs, over the rooted starts (hub task
204, R2), with its non-vacuity witness. -/
theorem obligation_lb_Italiano2022Directed_directed_0_directed :
    Claims.dispersion.obligation_lb_Italiano2022Directed_directed_0 model_directed
        model_directed_assumptions (fun w => MobilityMatters.Graphs.Rooted w.start) ∧
      ∃ u : model_directed.Algo, ∀ w, model_directed.admits u w → model_directed.Solves u w :=
  ⟨needsOmega_rooted axes_directed familyGoal parts_directed.communication, rotorProg,
    fun _ hw => rotor_solves_mem hw⟩

/-- After `t` rounds every robot of an in-view program on the rooted cycle is on a node `≤ t`:
movement is by out-port, whatever the program reads. -/
theorem inView_pos_le (alg : DInProgram) (k : ℕ) (hk : 1 ≤ k) :
    ∀ t i, (InView.run alg (cycleInst k hk) t i).1.val ≤ t
  | 0, i => by simp [InView.run, cycleInst]
  | t + 1, i => by
    have ih := inView_pos_le alg k hk t i
    show (moveBy (cycleGraph k hk) _ _).val ≤ t + 1
    exact (moveBy_cycle_le k hk _ _).trans (by omega)

/-- **In-view programs are dispersed on the rooted cycle only from round `k − 1`.** -/
theorem inView_cycle_lower (alg : DInProgram) (k : ℕ) (hk : 1 ≤ k) (t : ℕ)
    (hd : InView.DispersedAt alg (cycleInst k hk) t) : k ≤ t + 1 := by
  have hinj := hd.1
  let g : Fin k → Fin (t + 1) := fun i =>
    ⟨(InView.run alg (cycleInst k hk) t i).1.val, Nat.lt_succ_of_le (inView_pos_le alg k hk t i)⟩
  have hg : Function.Injective g := by
    intro a b hab
    apply hinj
    exact Fin.ext (by simpa [g] using congrArg Fin.val hab)
  simpa using Fintype.card_le_of_injective g hg

/-- **`Ω(k)` rounds over the rooted starts for every in-view program** ([Italiano2022Directed]
Thm 3 in the 1-hop model with incoming visibility, the model of the #1176 2b): re-proved for all
`DInProgram`, not lifted. -/
theorem needsOmega_rooted_inView (axes : MobilityMatters.Assemble.GraphAgents.GraphAgentAxes)
    (goal : MobilityMatters.Assemble.GraphAgents.GraphAgentGoal) :
    NeedsOmegaTimeT (composeDirectedInView axes goal
        MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.HHop.meaning)
      (fun w => (composeDirectedInView axes goal
        MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.HHop.meaning).team w)
      (fun w : DInstance => MobilityMatters.Graphs.Rooted w.start) := by
  intro alg hsol
  refine ⟨1, one_pos, fun N => ?_⟩
  have hk : 1 ≤ N + 1 := by omega
  refine ⟨cycleInst (N + 1) hk, cycleInst_ok _ hk, fun _ _ => rfl, Nat.le_succ_of_le le_rfl,
    Or.inr ?_⟩
  obtain ⟨⟨t, ht⟩, -⟩ := hsol _ (cycleInst_ok _ hk) (fun _ _ => rfl)
  have hb : ∃ T, InView.DTimeBound alg (cycleInst (N + 1) hk) T := ⟨t, t, le_rfl, ht⟩
  have := InView.dTime_ge hb
    (fun t' h => Nat.sub_le_of_le_add (inView_cycle_lower alg (N + 1) hk t' h))
  show N + 1 ≤ 1 * InView.dTime alg (cycleInst (N + 1) hk) + 1
  omega

/-- The rotor program, lifted to the in-view engine, disperses with a register bound on every
admitted instance. -/
theorem rotor_inView_solves {w : DInstance} (hw : InstanceOk w) :
    (∃ t, InView.DispersedAt (InView.lift rotorProg) w t) ∧
      ∃ B, InView.MemBound (InView.lift rotorProg) w B := by
  obtain ⟨⟨t, ht⟩, B, hB⟩ := rotor_solves_mem (hop := true) hw
  exact ⟨⟨t, (InView.dispersedAt_lift _ w t).2 ht⟩, B, (InView.memBound_lift _ w B).2 hB⟩

/-- **Row `lb_directed_hop_0`**: the same in the 1-hop model (hub task 205, R2).  In-view proof
first (`needsOmega_rooted_inView`, the model after the #1176 2b), outgoing-only proof as the
fallback. -/
theorem obligation_lb_Italiano2022Directed_directed_hop_0_directed :
    Claims.dispersion.obligation_lb_Italiano2022Directed_directed_hop_0 model_directed_hop
        model_directed_hop_assumptions (fun w => MobilityMatters.Graphs.Rooted w.start) ∧
      ∃ u : model_directed_hop.Algo,
        ∀ w, model_directed_hop.admits u w → model_directed_hop.Solves u w := by
  first
  | exact ⟨needsOmega_rooted_inView axes_directed_hop familyGoal, InView.lift rotorProg,
      fun _ hw => rotor_inView_solves hw⟩
  | exact ⟨needsOmega_rooted axes_directed_hop familyGoal parts_directed_hop.communication,
      rotorProg, fun _ hw => rotor_solves_mem hw⟩

/-- The rotor program meets `O(log (k + Δ_out))` bits on every admitted instance of a directed
model, with no time slot. -/
theorem rotor_claim_log (M : Model) (axes : MobilityMatters.Assemble.GraphAgents.GraphAgentAxes)
    (communication : MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.Meaning)
    (hM : M = composeDirected axes familyGoal communication) :
    ClaimT M Bound.finite Bound.finite
      (Bound.bigO (fun w => Nat.log2 (M.team w + M.degree w))) Bound.finite := by
  subst hM
  refine ⟨rotorProg, 0, ⟨cycleInst 1 le_rfl, cycle1_ok, trivial⟩, trivial,
    ⟨4, fun w hw => ?_⟩, trivial, fun w hw => rotor_solves_mem hw.1⟩
  have := rotor_bits_le (hop := communication.hHop) hw.1
  show dBits _ rotorProg w ≤ 4 * Nat.log2 (w.team + w.G.maxOut) + 4
  omega

/-- **Row `directed_1`, memory only** ([Italiano2022Directed] Thm 1(a)): `O(k log (k + Δ_out))` bits (the rotor
program uses `O(log (k + Δ_out))`); the time is not constrained here (the full row is
`DirectedMerge.obligation_Italiano2022Directed_directed_1_merge`). -/
theorem obligation_Italiano2022Directed_directed_1_memory_only :
    ClaimT model_directed Bound.finite Bound.finite
      (Bound.bigO (fun w => model_directed.team w * Nat.log2 (model_directed.team w + model_directed.degree w)))
      Bound.finite := by
  obtain ⟨alg, C, hw, hc, hb, ht, hs⟩ := rotor_claim_log model_directed axes_directed parts_directed.communication rfl
  exact ⟨alg, C, hw, hc, UniformRotorUpper.bigO_log_le_team_log (fun w _ => w.hteam) hb, ht, hs⟩

/-- **Row `directed_0`, memory only** ([Italiano2022Directed] Thm 1(b)): `O(log (k + Δ_out))` bits;
the source's `O(k² Δ_out)` rounds are not shown here (the full row is
`DirectedTime.obligation_Italiano2022Directed_directed_0_directed`). -/
theorem obligation_Italiano2022Directed_directed_0_memory_only :
    ClaimT model_directed Bound.finite Bound.finite
      (Bound.bigO (fun w => Nat.log2 (model_directed.team w + model_directed.degree w)))
      Bound.finite :=
  rotor_claim_log model_directed axes_directed parts_directed.communication rfl

/-- The lifted rotor program meets `O(log (k + Δ_out))` bits on every admitted instance of the
1-hop in-view model, with no time slot. -/
theorem rotor_claim_log_inView (axes : MobilityMatters.Assemble.GraphAgents.GraphAgentAxes) :
    ClaimT (composeDirectedInView axes familyGoal
        MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.HHop.meaning)
      Bound.finite Bound.finite
      (Bound.bigO (fun w => Nat.log2 ((composeDirectedInView axes familyGoal
          MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.HHop.meaning).team w +
        (composeDirectedInView axes familyGoal
          MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.HHop.meaning).degree w)))
      Bound.finite := by
  refine ⟨InView.lift rotorProg, 0, ⟨cycleInst 1 le_rfl, cycle1_ok, trivial⟩, trivial,
    ⟨4, fun w hw => ?_⟩, trivial, fun w hw => rotor_inView_solves hw.1⟩
  change DInstance at w
  have := rotor_bits_le (hop := true) (w := w) hw.1
  change InView.dBits (InView.lift rotorProg) w ≤ 4 * Nat.log2 (w.team + w.G.maxOut) + 4
  rw [InView.dBits_lift]
  omega

/-- The memory-only statement of row `directed_hop_0` over the 1-hop in-view model:
`O(k log (k + Δ_out))` bits, by the lifted rotor program. -/
theorem memory_only_inView (axes : MobilityMatters.Assemble.GraphAgents.GraphAgentAxes) :
    ClaimT (composeDirectedInView axes familyGoal
        MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.HHop.meaning)
      Bound.finite Bound.finite
      (Bound.bigO (fun w => (composeDirectedInView axes familyGoal
          MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.HHop.meaning).team w *
        Nat.log2 ((composeDirectedInView axes familyGoal
          MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.HHop.meaning).team w +
        (composeDirectedInView axes familyGoal
          MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.HHop.meaning).degree w)))
      Bound.finite := by
  obtain ⟨alg, C, hw, hc, hb, ht, hs⟩ := rotor_claim_log_inView axes
  exact ⟨alg, C, hw, hc, UniformRotorUpper.bigO_log_le_team_log (fun w _ => w.hteam) hb, ht, hs⟩

/-- **Row `directed_hop_0`, memory only** ([Italiano2022Directed], 1-hop BFS): `O(k log (k +
Δ_out))` bits; the source's `O(kD)` rounds are not shown.  In-view proof first (the model after
the #1176 2b), outgoing-only proof as the fallback. -/
theorem obligation_Italiano2022Directed_directed_hop_0_memory_only :
    ClaimT model_directed_hop Bound.finite Bound.finite
      (Bound.bigO (fun w => model_directed_hop.team w *
        Nat.log2 (model_directed_hop.team w + model_directed_hop.degree w)))
      Bound.finite := by
  first
  | exact memory_only_inView axes_directed_hop
  | obtain ⟨alg, C, hw, hc, hb, ht, hs⟩ := rotor_claim_log model_directed_hop axes_directed_hop
      parts_directed_hop.communication rfl
    exact ⟨alg, C, hw, hc, UniformRotorUpper.bigO_log_le_team_log (fun w _ => w.hteam) hb, ht, hs⟩

end MobilityMatters.Survey.Dispersion.DirectedModelRows

#print axioms MobilityMatters.Survey.Dispersion.DirectedModelRows.obligation_lb_Italiano2022Directed_directed_0_directed
#print axioms MobilityMatters.Survey.Dispersion.DirectedModelRows.obligation_lb_Italiano2022Directed_directed_hop_0_directed
#print axioms MobilityMatters.Survey.Dispersion.DirectedModelRows.obligation_Italiano2022Directed_directed_1_memory_only
#print axioms MobilityMatters.Survey.Dispersion.DirectedModelRows.needsOmega_rooted_inView
#print axioms MobilityMatters.Survey.Dispersion.DirectedModelRows.obligation_Italiano2022Directed_directed_hop_0_memory_only
