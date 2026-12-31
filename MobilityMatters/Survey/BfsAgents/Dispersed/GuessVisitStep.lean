module

public import MobilityMatters.Survey.BfsAgents.Dispersed.GuessVisitDefs
public import MobilityMatters.Survey.BfsAgents.Dispersed.GuessVisitStepDefs
public import MobilityMatters.Survey.BfsAgents.Dispersed.GuessVisitStepFrag
public import MobilityMatters.Survey.BfsAgents.Dispersed.GuessVisitStepS1
public import MobilityMatters.Survey.BfsAgents.Dispersed.GuessVisitStepS2
public import MobilityMatters.Survey.BfsAgents.Dispersed.GuessVisitStepS3
public import MobilityMatters.Survey.BfsAgents.Dispersed.GuessVisitStepOut
public import MobilityMatters.Survey.BfsAgents.Dispersed.GuessVisitStepS4
public import MobilityMatters.Survey.BfsAgents.Dispersed.GuessVisitStepS5
public import MobilityMatters.Survey.BfsAgents.Dispersed.GuessVisitStepS6
public import MobilityMatters.Survey.BfsAgents.Dispersed.GuessVisitStepGood
public import MobilityMatters.Survey.BfsAgents.Dispersed.GuessVisitStepHalve

@[expose] public section

/-!
# bfs-agents / dispersed: one GHS phase of gvProg halves the fragments (GuessVisitStep.lean, gv_step_of) (subtask of hub task 3073)

Proves `GvStep`: from a good start of an active phase with at least two fragments, the phase ends in a good start with at most half as many fragments ([Chand2025Trees] Alg. 2-6).

| source | Lean name | status |
|---|---|---|
| Alg. 2-6, one phase | `gv_step_of` | PROVED |
-/

namespace MobilityMatters.Survey.BfsAgents.DispersedAbs

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- One GHS phase: good forest, fragments halve. -/
theorem gv_step_of (hF : GvFrozen) (hS : GvStamp) : GvStep := by
  -- the phase argument does not use the frozen and stamp invariants
  have _ := hF
  have _ := hS
  intro w hw L B hL hfits hK hT hfit ph hph hG h2
  have hc : GvPhCtx w L B ph := ⟨hw, hL, hfits, hK, hT, hfit, hph, hG, h2⟩
  obtain ⟨rt, dd, hf⟩ := gvStep_frag w L B ph hc
  have h1 := gvStep_s1 w L B ph hc rt dd hf
  obtain ⟨lb, lp, hm, h2'⟩ := gvStep_s2 w L B ph hc rt dd hf h1
  obtain ⟨aw, ap, ao, hca, h3⟩ := gvStep_s3 w L B ph hc rt dd hf h1 lb lp hm h2'
  have hr := gvStep_out w L B ph hc rt dd hf lb lp hm aw ap ao hca
  have h4 := gvStep_s4 w L B ph hc rt dd hf h1 lb lp h2' aw ap ao h3 hr
  have h5 := gvStep_s5 w L B ph hc rt dd hf h1 lb lp hm h2' aw ap ao h3 h4
  have h6 := gvStep_s6 w L B ph hc rt dd h1 lb lp h2' aw ap ao h3 h4 h5
  exact ⟨gvStep_good w L B ph hc rt dd hf h1 lb lp hm h2' aw ap ao hca h3 hr h4 h5 h6,
    gvStep_halve w L B ph hc rt dd hf h1 lb lp hm h2' aw ap ao hca h3 hr h4 h5 h6⟩

end MobilityMatters.Survey.BfsAgents.DispersedAbs
