module

public import MobilityMatters.Assemble.GraphAgents.DegreeKnowledgeTransfer.Runs

@[expose] public section

/-!
# Degree-knowledge transfer (#2985): Bits

Piece of hub task #2985 (item 3, the memory transfer).  See the parent file
`DegreeKnowledgeTransfer.lean`.  No paper statement is formalised here: these are engine lemmas
about the re-indexing `shrink` of #140.

For a blind program, local communication (`X.communication.glob = false`), a faults meaning that
admits exactly the fault-free runs (`FaultFree`) and agreeing visible labels, the admitted runs of
`w` from the initial configuration are exactly the lifts of those of `shrink w`
(`relaxed_lift`, `initialConf_lift`, `parts_execOk_liftRun`).  A lift keeps the positions, the
states, the registers, the schedule (hence the live schedule `bhSchedule` and the timing
predicate of `X.schedule e`) and the positions of agent 0 (hence `memoryHorizon`); it embeds the
entry port by `Fin.castLE (trueDelta_le_D w)`.

| Item | Lean name | Status |
|---|---|---|
| (3) the registers held agree | `parts_usedRegs_shrink` | PROVED |
| (3) memory contents of `w` = embedded ones of `shrink w` | `parts_usedMemory_eq_map` | PROVED |
| (3) the memory contents are as many | `parts_usedMemory_card_shrink` | PROVED |
| (3) the bits agree | `parts_instanceBits_shrink` | PROVED |

Faulty runs (a Byzantine light may hold a port `≥ trueDelta w`) and global communication are out
of scope: NOT FORMALISED (the hypotheses `hf` and `hlocal`).  Standard axioms only.
-/

namespace MobilityMatters.Assemble.GraphAgents.DegreeKnowledge

open MobilityMatters.Graphs.AgentsRound (AgentSnap AgentAct AgentLight AgentMemory AgentEnv)
open MobilityMatters.Assemble.GraphAgents.Compose (Readings Parts)
open MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.MaxLabel (trueDelta)

noncomputable section

/-! ## The memory of a blind program on `w` and on `shrink w` -/

/-- **The registers the agents hold agree.** -/
theorem parts_usedRegs_shrink (X : Parts) (axes : GraphAgentAxes) {w : GraphAgentInstance}
    (p : GraphAgentProgram) (hp : p.DegreeBlind)
    (hv : ∀ i : Fin w.team, X.ids.visible (shrink w) i = X.ids.visible w i)
    (hlocal : X.communication.glob = false) (hf : FaultFree X axes) :
    X.usedRegs axes (shrink w) p = X.usedRegs axes w p := by
  ext r
  constructor
  · rintro ⟨h, e, t, i, htim, h0, hok, hfol, hhor, hr⟩
    refine ⟨h, liftRun e, t, i, htim, ?_, (parts_execOk_liftRun (w := w) X axes hp h hlocal hf e).mpr hok,
      ?_, hhor, hr⟩
    · show liftConf (e.conf 0) = X.initialConf w p h
      rw [h0]
      exact (initialConf_lift (w := w) hp X h hv).symm
    · intro s hs
      have hs' := hfol s hs
      rw [hlocal] at hs' ⊢
      exact (run_lift (w := w) hp e s i).mpr hs'
  · rintro ⟨h, e, t, i, htim, h0, hok, hfol, hhor, hr⟩
    obtain ⟨e', -, h0', rfl⟩ := relaxed_lift hp _ e (h0.trans (initialConf_lift hp X h hv))
      (parts_execOk_followsStep X axes h hlocal hf e hok)
    refine ⟨h, e', t, i, htim, h0', (parts_execOk_liftRun X axes hp h hlocal hf e').mp hok,
      ?_, hhor, hr⟩
    intro s hs
    have hs' := hfol s hs
    rw [hlocal] at hs' ⊢
    exact (run_lift hp e' s i).mp hs'

/-- The embedding of the memory contents of `shrink w` into those of `w`: the entry port is
embedded by `Fin.castLE (trueDelta_le_D w)`. -/
def shrinkMemEmb (w : GraphAgentInstance) (p : GraphAgentProgram) :
    (Fin p.states × Fin p.dataStates × Option (Fin (shrink w).D)) ↪
      (Fin p.states × Fin p.dataStates × Option (Fin w.D)) where
  toFun x := (x.1, x.2.1, x.2.2.map (Fin.castLE (MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.MaxLabel.trueDelta_le_D w)))
  inj' := by
    rintro ⟨s1, d1, x1⟩ ⟨s2, d2, x2⟩ hxy
    simp only [Prod.mk.injEq] at hxy
    obtain ⟨rfl, rfl, hx⟩ := hxy
    rw [map_castLE_inj (MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.MaxLabel.trueDelta_le_D w) hx]

/-- **The memory contents of `w` are the embedded ones of `shrink w`.** -/
theorem parts_usedMemory_eq_map (X : Parts) (axes : GraphAgentAxes) {w : GraphAgentInstance}
    (p : GraphAgentProgram) (hp : p.DegreeBlind)
    (hv : ∀ i : Fin w.team, X.ids.visible (shrink w) i = X.ids.visible w i)
    (hlocal : X.communication.glob = false) (hf : FaultFree X axes) :
    X.usedMemory axes w p = (X.usedMemory axes (shrink w) p).map (shrinkMemEmb w p) := by
  ext x
  rw [Finset.mem_map]
  simp only [Parts.usedMemory, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h, e, t, i, htim, h0, hok, hhor, hx⟩
    obtain ⟨e', -, h0', rfl⟩ := relaxed_lift hp _ e (h0.trans (initialConf_lift hp X h hv))
      (parts_execOk_followsStep X axes h hlocal hf e hok)
    exact ⟨((e'.conf t i).2, (e'.conf t i).1.2.mem.data, (e'.conf t i).1.2.mem.entry),
      ⟨h, e', t, i, htim, h0', (parts_execOk_liftRun X axes hp h hlocal hf e').mp hok, hhor, rfl⟩,
      hx⟩
  · rintro ⟨y, ⟨h, e, t, i, htim, h0, hok, hhor, rfl⟩, rfl⟩
    refine ⟨h, liftRun e, t, i, htim, ?_, (parts_execOk_liftRun X axes hp h hlocal hf e).mpr hok,
      hhor, rfl⟩
    show liftConf (e.conf 0) = X.initialConf w p h
    rw [h0]
    exact (initialConf_lift hp X h hv).symm

/-- **The memory contents the agents take are as many** (the entry ports of `w`'s runs are the
embedded ones of `shrink w`'s runs). -/
theorem parts_usedMemory_card_shrink (X : Parts) (axes : GraphAgentAxes) {w : GraphAgentInstance}
    (p : GraphAgentProgram) (hp : p.DegreeBlind)
    (hv : ∀ i : Fin w.team, X.ids.visible (shrink w) i = X.ids.visible w i)
    (hlocal : X.communication.glob = false) (hf : FaultFree X axes) :
    (X.usedMemory axes (shrink w) p).card = (X.usedMemory axes w p).card := by
  rw [parts_usedMemory_eq_map X axes p hp hv hlocal hf, Finset.card_map]

/-- **The bits agree.** -/
theorem parts_instanceBits_shrink (X : Parts) (axes : GraphAgentAxes) {w : GraphAgentInstance}
    (p : GraphAgentProgram) (hp : p.DegreeBlind)
    (hv : ∀ i : Fin w.team, X.ids.visible (shrink w) i = X.ids.visible w i)
    (hlocal : X.communication.glob = false) (hf : FaultFree X axes) :
    X.instanceBits axes (shrink w) p = X.instanceBits axes w p := by
  unfold Parts.instanceBits Parts.registerBits
  rw [parts_usedMemory_card_shrink X axes p hp hv hlocal hf,
    parts_usedRegs_shrink X axes p hp hv hlocal hf]

end

end MobilityMatters.Assemble.GraphAgents.DegreeKnowledge
