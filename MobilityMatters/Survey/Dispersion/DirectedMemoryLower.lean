module

public import MobilityMatters.Survey.Dispersion.Models.DirectedHop
public import MobilityMatters.Formalization.Claims.Dispersion.DirectedHop
public import MobilityMatters.Survey.Dispersion.DirectedRows
public import MobilityMatters.Assemble.GraphAgents.DirectedInViewOutside

@[expose] public section

/-!
# Directed dispersion, 1-hop model: the Ω(log k) memory row by the identifier charge

Hub task 360 (from the ruling on audit #205, 19 Nov 2026); ported to the in-view engine of #1176
by hub task #3099 (8 Dec 2026).

| Source | Lean name | Status |
|---|---|---|
| [Italiano2022Directed] Theorem 6 and its proof (Ω(log k) bits for any deterministic algorithm, rooted start, memory counts the identifier) | `obligation_lb_Italiano2022Directed_directed_hop_3` | PROVED (by the engine's identifier charge; see below) |
| the same for every in-view program (`DInProgram`), the model of the #1176 2b | `lb_directed_hop_3_inView` | PROVED |
| non-vacuity: a program disperses on every admitted instance | `directed_hop_3_not_vacuous`, `directed_hop_3_inView_not_vacuous` | PROVED |

**Where the bound comes from.**  The bound holds because the directed engines store the
identifier: `dBits` (`Assemble/GraphAgents/DirectedCore.lean`) and the in-view `InView.dBits`
(`Assemble/GraphAgents/DirectedInView.lean`) add `Nat.clog 2 (k + k²)` bits to the register bound
of every program, with no label-blind exemption (engine finding "Identifier charge",
directed-engine amendment of 19 Nov 2026).  Since `Nat.log2 k ≤ Nat.clog 2 k ≤ Nat.clog 2 (k + k²)`,
every program, solving or not, uses at least `log₂ k` counted bits
(`DirectedRows.log2_team_le_dBits`; `InView.log2_team_le_dBits` for in-view programs, which also
read the registers on occupied in-neighbours: the charge does not depend on what a program sees).
This is weaker evidence than the paper's information-theoretic argument (Theorem 6 counts the
memory needed to distinguish the robots); the row stays booked as the engine reads it.  The growth
witnesses are the rooted directed cycles `cycleInst (2^N)` (`Survey/Dispersion/DirectedRows.lean`),
with team `2^N`, so they also lie in the paper's class of rooted starts; the generated row carries
no instance class.  The obligation would hold vacuously if no program solved the problem; the
rotor program (`DirectedRows.rotorProg`, `rotor_solves_mem`), lifted to the in-view engine by
`InView.lift`, disperses on every admitted instance.

**The #1176 2b.**  The generator patch of #1176 makes `model_directed_hop` the in-view model
`composeDirectedInView axes_directed_hop familyGoal parts_directed_hop.communication`.  The row
proofs below try the in-view proof first (`lb_directed_hop_3_inView`,
`directed_hop_3_inView_not_vacuous`, checked against the patched model by #3099) and fall back to
the outgoing-only proof, so this file builds before and after the 2b; the fallback branches can be
dropped once the 2b is committed.
-/

namespace MobilityMatters.Survey.Dispersion.DirectedMemoryLower

open MobilityMatters.Formalization
open MobilityMatters.Assemble.DirectedAgents
open MobilityMatters.Survey.Dispersion.DirectedRows
open MobilityMatters.Survey.Dispersion.Models

/-- **`Ω(log k)` bits for every in-view program**: the statement of row `lb_directed_hop_3` over
the 1-hop in-view model `composeDirectedInView`, by the identifier charge of `InView.dBits`. -/
theorem lb_directed_hop_3_inView (axes : MobilityMatters.Assemble.GraphAgents.GraphAgentAxes)
    (goal : MobilityMatters.Assemble.GraphAgents.GraphAgentGoal) :
    NeedsOmegaT (composeDirectedInView axes goal
        MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.HHop.meaning)
      (fun alg w => (composeDirectedInView axes goal
        MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.HHop.meaning).bits alg w)
      (fun w => Nat.log2 ((composeDirectedInView axes goal
        MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.HHop.meaning).team w)) := by
  intro alg _
  refine ⟨1, one_pos, fun N => ?_⟩
  have hk : 1 ≤ 2 ^ N := Nat.one_le_two_pow
  refine ⟨cycleInst (2 ^ N) hk, cycleInst_ok _ hk, trivial, ?_, ?_⟩
  · change N ≤ Nat.log2 (2 ^ N)
    rw [Nat.log2_eq_log_two, Nat.log_pow (by norm_num)]
  · have := InView.log2_team_le_dBits alg (cycleInst (2 ^ N) hk)
    change Nat.log2 (cycleInst (2 ^ N) hk).team ≤
      1 * InView.dBits alg (cycleInst (2 ^ N) hk) + 1
    omega

/-- **Non-vacuity in the in-view model**: the lifted rotor program disperses, with a register
bound, on every admitted instance. -/
theorem directed_hop_3_inView_not_vacuous
    (axes : MobilityMatters.Assemble.GraphAgents.GraphAgentAxes)
    (goal : MobilityMatters.Assemble.GraphAgents.GraphAgentGoal) :
    ∃ u : (composeDirectedInView axes goal
        MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.HHop.meaning).Algo,
      ∀ w, (composeDirectedInView axes goal
          MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.HHop.meaning).admits u w →
        (composeDirectedInView axes goal
          MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.HHop.meaning).Solves u w := by
  refine ⟨InView.lift rotorProg, fun w hw => ?_⟩
  obtain ⟨⟨t, ht⟩, B, hB⟩ := rotor_solves_mem (hop := true) (w := w) hw
  exact ⟨⟨t, (InView.dispersedAt_lift _ w t).2 ht⟩, B, (InView.memBound_lift _ w B).2 hB⟩

/-- **Row `lb_directed_hop_3`** ([Italiano2022Directed] Theorem 6): `Ω(log k)` bits, exactly as
generated, over `model_directed_hop`.  By the identifier charge of the engine (see the module
docstring), not by the paper's counting argument.  In-view proof first (the model after the #1176
2b), outgoing-only proof as the fallback. -/
theorem obligation_lb_Italiano2022Directed_directed_hop_3 :
    Claims.dispersion.obligation_lb_Italiano2022Directed_directed_hop_3 model_directed_hop rfl := by
  first
  | exact lb_directed_hop_3_inView axes_directed_hop familyGoal
  | intro alg _
    refine ⟨1, one_pos, fun N => ?_⟩
    have hk : 1 ≤ 2 ^ N := Nat.one_le_two_pow
    refine ⟨cycleInst (2 ^ N) hk, cycleInst_ok _ hk, trivial, ?_, ?_⟩
    · change N ≤ Nat.log2 (2 ^ N)
      rw [Nat.log2_eq_log_two, Nat.log_pow (by norm_num)]
    · have := log2_team_le_dBits parts_directed_hop.communication.hHop alg (cycleInst (2 ^ N) hk)
      change Nat.log2 (cycleInst (2 ^ N) hk).team ≤
        1 * dBits parts_directed_hop.communication.hHop alg (cycleInst (2 ^ N) hk) + 1
      omega

/-- **Non-vacuity**: a program (the rotor program, lifted to the in-view engine after the #1176 2b)
disperses on every admitted instance of `model_directed_hop`, so the hypothesis of the row is met
by some program. -/
theorem directed_hop_3_not_vacuous :
    ∃ u : model_directed_hop.Algo, ∀ w, model_directed_hop.admits u w → model_directed_hop.Solves u w := by
  first
  | exact directed_hop_3_inView_not_vacuous axes_directed_hop familyGoal
  | exact ⟨rotorProg, fun _ hw => rotor_solves_mem hw⟩

end MobilityMatters.Survey.Dispersion.DirectedMemoryLower

#print axioms MobilityMatters.Survey.Dispersion.DirectedMemoryLower.lb_directed_hop_3_inView
#print axioms MobilityMatters.Survey.Dispersion.DirectedMemoryLower.obligation_lb_Italiano2022Directed_directed_hop_3
