module

public import MobilityMatters.Assemble.GraphAgents.AdviceLabelMeasure
public import MobilityMatters.Assemble.GraphAgents.ComposeFacts
public import MobilityMatters.Survey.GatheringGraphs.Models.Homonymous

@[expose] public section

/-!
# A concrete common-advice witness for homonymous gathering

| Source | Lean name | Status |
|---|---|---|
| Devismes2026Homonymous §1.2 (pp. 2–3), positive labels and common binary advice | `advice_admitted` | PROVED for the two-node instance |
| Concrete engine check (gathering without detection, two-node path) | `advice_changes_gathering` | PROVED for the two-node instance |

The two agents start at opposite ends of an edge, with labels 40 and 41. When the first
advice bit is true, the agent with label 40 takes port zero and the other agent stays.
The advice-ignoring program receives the same string and always stays. This checks the engine's
gathering goal.
-/

namespace MobilityMatters.Survey.GatheringGraphs.HomonymousAdviceSanity

open MobilityMatters.Assemble.GraphAgents MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Assemble.GraphAgents.AdviceLabelMeasure
open MobilityMatters.Formalization MobilityMatters.Common MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Survey.GatheringGraphs.Models

noncomputable section

/-- The homonymous axes `axes_homonymous`, with only `labelSpace` changed to `.any`. -/
abbrev axes := { axes_homonymous with labelSpace := .any }

/-- Two agents with positive labels outside the original team range. -/
def instanceWithLabels : GraphAgentInstance :=
  { ComposeFacts.twoPathInstance with labels := fun i => 40 + i.val }

/-- The model used by the homonymous generator patch. -/
abbrev baseModel : Model :=
  composeArbitraryT axes familyGoal false parts_homonymous

/-- `parts_homonymous.arbitraryInstanceOk axes instanceWithLabels` for the two-node instance: the two agents have the positive labels `40 + i.val`, are distinct, and the underlying two-path instance is connected. -/
private theorem instanceOk : parts_homonymous.arbitraryInstanceOk axes instanceWithLabels := by
  refine ⟨by change 1 ≤ 2; decide, trivial, fun i => ?_, ⟨by decide, by decide, fun _ => rfl⟩,
    ?_, ComposeFacts.twoPath_connected, fun _ => ComposeFacts.twoPath_connected,
    fun _ _ _ h => h.symm, by change 1 ≤ 2; decide, ?_, rfl, trivial⟩
  · change 0 < 40 + i.val
    omega
  · intro i j h
    exact Fin.ext (congrArg Fin.val h)
  · exact graphSizeOf_ok_all .countable _

/-- The uniform program for advice string `K`: it has two states and one data state, starts in state `1` when `K.headD false` is true and in state `0` otherwise, and in `compute` leaves through port `0` only when the degree is positive, the first advice bit is true, and the agent's own label is `some 40`; in all other cases it stays. -/
def program (K : List Bool) : GraphUniformProgram where
  states := 2
  hstates := by decide
  dataStates := 1
  hdata := le_rfl
  init := if K.headD false then 1 else 0
  initLight := fun _ => ⟨⟨none, 0⟩, none, ()⟩
  compute := fun D s v =>
    (s, v.own, if h : 0 < D then
      if K.headD false && (v.own.label == some 40) then .leave ⟨0, h⟩ else .stay
      else .stay)
  output := fun _ => ⟨fun _ _ => ⟨none, none, none, none⟩⟩

/-- The `baseModel` algorithm obtained from `program K`, paired with the trivial proof `fun _ _ _ _ => rfl`. -/
def decoder (K : List Bool) : baseModel.Algo :=
  ⟨program K, fun _ _ _ _ => rfl⟩

/-- The `baseModel.withAdvice` algorithm whose decoding is `decoder` and whose oracle always returns the advice string `[true]`. -/
def advised : baseModel.withAdvice.Algo :=
  ⟨decoder, fun _ => [true], fun _ => rfl⟩

/-- The `baseModel.withAdvice` algorithm whose decoding ignores its advice argument and always uses `decoder []`, while keeping the same oracle as `advised`. -/
def ignoresAdvice : baseModel.withAdvice.Algo :=
  ⟨fun _ => decoder [], advised.oracle, fun _ => rfl⟩

/-- Both `advised` and `ignoresAdvice` are admitted on `instanceWithLabels`, every label of `instanceWithLabels` is positive, `advised.adviceSize instanceWithLabels = 1`, and the initial state of the run of `advised` is `1` while that of `ignoresAdvice` is `0`. -/
theorem advice_admitted :
    baseModel.withAdvice.admits advised instanceWithLabels ∧
      baseModel.withAdvice.admits ignoresAdvice instanceWithLabels ∧
      (∀ i, 0 < instanceWithLabels.labels i) ∧
      advised.adviceSize instanceWithLabels = 1 ∧
      ((advised.run instanceWithLabels).1.init : ℕ) = 1 ∧
      ((ignoresAdvice.run instanceWithLabels).1.init : ℕ) = 0 :=
  ⟨instanceOk, instanceOk, instanceOk.2.2.1, rfl, rfl, rfl⟩

/-- The `GraphAgentAlgorithm` obtained by running `program K` on `instanceWithLabels.team`. -/
abbrev algorithm (K : List Bool) : GraphAgentAlgorithm :=
  (program K).runAlgorithm instanceWithLabels.team

/-- The type of `GraphAgentExecution` for `algorithm K` on `instanceWithLabels`. -/
abbrev exec (K : List Bool) := GraphAgentExecution (algorithm K) instanceWithLabels

/-- The `baseModel.withAdvice` gathering goal holds for `advised` on `instanceWithLabels`: under the advice `[true]`, both agents are at node `1` after one step. -/
private theorem advised_gathers : baseModel.withAdvice.goal advised instanceWithLabels := by
  change parts_homonymous.graphTask axes (algorithm [true]) instanceWithLabels
    (fun e => parts_homonymous.read (algorithm [true]) instanceWithLabels e)
  refine ⟨rfl, ⟨fun _ _ _ _ => rfl, Parts.regBoundedOn_of_not_usesReg _ _ _ _ rfl⟩,
    (fun h => nomatch h), (fun _ => rfl), ?_⟩
  intro h e hf h0 hok
  change exec [true] at e
  have hstep : ∀ t i, e.FollowsStep t i := hok.1
  have hpos (i : Fin 2) : (e.conf 1 i).1.1 = (1 : Fin 2) := by
    have hi : i ∈ e.sched 0 := by
      rw [show e.sched 0 = Set.univ from hf 0]
      exact Set.mem_univ _
    have hmove := step_active_position (graphAgentSystem instanceWithLabels (algorithm [true]).program)
      ((algorithm [true]).program.toAlgorithm instanceWithLabels) (e.sched 0) (e.adv 0) (e.conf 0) hi
    refine (congrArg (fun c => c.1.1) (hstep 0 i)).trans (hmove.trans ?_)
    rw [h0]
    fin_cases i <;> rfl
  change Gathers (goodTeamOf (p := (algorithm [true]).program) (w := instanceWithLabels))
    (agentPosition e)
  exact ⟨1, (1 : Fin 2), fun i _ => ⟨hpos i, trivial⟩⟩

/-- The `baseModel.withAdvice` gathering goal does not hold for `ignoresAdvice` on `instanceWithLabels`: its constant execution keeps the two agents at distinct nodes `0` and `1`. -/
private theorem ignored_advice_stays :
    ¬ baseModel.withAdvice.goal ignoresAdvice instanceWithLabels := by
  intro hgoal
  change parts_homonymous.graphTask axes (algorithm []) instanceWithLabels
    (fun e => parts_homonymous.read (algorithm []) instanceWithLabels e) at hgoal
  let p := (algorithm []).program
  let c₀ := parts_homonymous.initialConf instanceWithLabels p rfl
  let e₀ : Execution (graphAgentSystem instanceWithLabels p) (p.toAlgorithm instanceWithLabels) :=
    { conf := fun _ => c₀
      sched := fun _ => Set.univ
      adv := fun _ => ⟨fun _ => 0, ()⟩
      step_eq := by
        intro t
        funext i
        simp only [step, Set.mem_univ, ite_true]
        rfl }
  have hg := hgoal.2.2.2.2 rfl e₀.toRelaxed (fun _ => rfl) rfl
    ⟨e₀.noFaults, fun _ _ _ => rfl, fun _ => rfl, fun h => nomatch h⟩
  change Gathers (goodTeamOf (p := p) (w := instanceWithLabels)) (agentPosition e₀.toRelaxed) at hg
  obtain ⟨t, v, hv⟩ := hg
  have hall (i : Fin 2) : i ∈ goodTeamOf (p := p) (w := instanceWithLabels) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩
  have hleft : (0 : Fin 2) = v := (hv (0 : Fin 2) (hall 0)).1
  have hright : (1 : Fin 2) = v := (hv (1 : Fin 2) (hall 1)).1
  exact (by decide : (0 : Fin 2) ≠ 1) (hleft.trans hright.symm)

/-- On `instanceWithLabels`, the `baseModel.withAdvice` gathering goal holds for `advised` and does not hold for `ignoresAdvice`. -/
theorem advice_changes_gathering :
    baseModel.withAdvice.goal advised instanceWithLabels ∧
      ¬ baseModel.withAdvice.goal ignoresAdvice instanceWithLabels :=
  ⟨advised_gathers, ignored_advice_stays⟩

end

end MobilityMatters.Survey.GatheringGraphs.HomonymousAdviceSanity
