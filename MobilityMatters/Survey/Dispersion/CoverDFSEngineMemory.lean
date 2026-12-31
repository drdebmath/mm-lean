module

public import MobilityMatters.Survey.Dispersion.CoverDFSEngine
public import MobilityMatters.Survey.Dispersion.CoverDFSMemory
public import MobilityMatters.Survey.Dispersion.Shared.Helpers16

@[expose] public section

namespace MobilityMatters.Survey.Dispersion.CoverDFSEngine

open Classical MobilityMatters.Common MobilityMatters.Schedule
open MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.Dispersion.CoverDFS
open MobilityMatters.Survey.Dispersion.CoverAbs
open MobilityMatters.Survey.Dispersion.CoverSim

variable {w : GraphAgentInstance} {k : ℕ}

/-- A program step always writes an encoded record. -/
theorem reg_canonical_step (e : Exec w k) (t : ℕ) (i : Fin (P k).agents)
    (hf : e.FollowsStep t i) (ha : i ∈ e.sched t) :
    (eLight e (t+1) i).reg = enc (eRec e (t+1) i) := by
  unfold RelaxedExecution.FollowsStep at hf
  unfold eRec eLight
  rw [hf, Common.step]
  simp only [ha, ↓reduceIte]
  simp only [P, GraphUniformProgram.runProgram, GraphAgentProgram.toAlgorithm,
    GraphAgentProgram.computeFixed, coverProgram, dec_enc]

/-- Registers in every cycle are bounded by the encoding of any bound `B` on the port degrees. -/
theorem record_size_degree (C : Ctx w.n w.D (P k).agents) (hG : C.G = w.G)
    (B : ℕ) (hdeg : ∀ v, C.G.degree v ≤ B)
    (e : Exec w k) (hs : IsFSync e.sched) (hnf : NoFaults e)
    (hpos : ∀ i, ePos e 0 i = C.root) (hrec : ∀ i, eRec e 0 i = {})
    (hlab : ∀ i, (eLight e 0 i).label = some (C.lab i))
    (hreg : ∀ i, (eLight e 0 i).reg = enc {}) :
    ∀ t i, Nat.size ((eLight e t i).reg) ≤ 64 * Nat.size (B + (P k).agents + 4) := by
  let R := toRun C hG e hs hnf hpos hrec hlab
  have hinv := (CoverAbs.main (maskCtx C)).1
  intro t i
  by_cases ht : t = 0
  · subst t
    rw [hreg]
    apply size_enc_le
    simp [Bounded, be, oe, ooe]
  · let j := t / 4
    let r := t % 4
    have hr : r < 4 := Nat.mod_lt _ (by decide)
    have heq : t = 4*j+r := by dsimp [j,r]; omega
    have hpos' : 0 < j ∨ 0 < r := by omega
    have hsim := (R.sim hinv j r hr hpos' i).2
    have hcan : (eLight e t i).reg = enc (eRec e t i) := by
      obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
      exact reg_canonical_step e s i (hnf s i) (by rw [hs s]; trivial)
    rw [hcan]
    apply size_enc_le
    rw [heq]
    change Bounded (R.rc (4*j+r) i) _
    rw [hsim]
    exact recR_bounded_degree (C := maskCtx C) B hdeg (hinv j) r hr i

/-- Registers in every cycle are bounded by the encoding of the field bound. -/
theorem record_size (C : Ctx w.n w.D (P k).agents) (hG : C.G = w.G)
    (e : Exec w k) (hs : IsFSync e.sched) (hnf : NoFaults e)
    (hpos : ∀ i, ePos e 0 i = C.root) (hrec : ∀ i, eRec e 0 i = {})
    (hlab : ∀ i, (eLight e 0 i).label = some (C.lab i))
    (hreg : ∀ i, (eLight e 0 i).reg = enc {}) :
    ∀ t i, Nat.size ((eLight e t i).reg) ≤ 64 * Nat.size (w.D + (P k).agents + 4) :=
  record_size_degree C hG w.D (fun v => C.G.degree_le v) e hs hnf hpos hrec hlab hreg

/-- The bound for any admitted rooted instance, for any bound `B` on the port degrees (the common
argument of `instance_record_size` and `instance_record_size_degree`, hub task 517). -/
private theorem instance_record_size_of (axes : GraphAgentAxes) (w : GraphAgentInstance)
    (hids : axes.ids = .unique) (hcount : axes.count = .kLeN)
    (hinit : axes.initial = .rooted) (hsync : axes.timing = .sync)
    (htop : (topologyOf axes.topology).connected)
    (hw : (partsOf axes Models.familyGoal).instanceOk axes w)
    (h : (P w.team).agents = w.team) (e : Exec w w.team)
    (htime : (timingOf axes.timing).predicate e.sched)
    (h0 : e.conf 0 = (partsOf axes Models.familyGoal).initialConf w (P w.team) h)
    (hnf : NoFaults e) (B : ℕ) (hB : ∀ v, w.G.degree v ≤ B) :
    ∀ t i, Nat.size ((eLight e t i).reg) ≤ 64 * Nat.size (B + w.team + 4) := by
  have hc : w.H.Connected := hw.2.2.2.2.2.2.1 htop
  let C := instanceCtx axes w hids hcount hc hw h
  have hs : IsFSync e.sched := by rw [hsync] at htime; exact htime
  have hp : ∀ i, ePos e 0 i = C.root := by
    intro i; unfold ePos; rw [h0]
    have hr : (initialOf axes.initial).ok w.start := hw.2.2.2.2.1
    rw [hinit] at hr
    exact hr _ _
  have hr : ∀ i, eRec e 0 i = {} := by
    intro i
    simp [eRec, eLight, h0, Parts.initialConf, P, GraphUniformProgram.runProgram, coverProgram]
  have hl : ∀ i, (eLight e 0 i).label = some (C.lab i) := by
    intro i
    simp [eLight, h0, Parts.initialConf, partsOf, hids, idsOf,
      Assumptions.Model.Ids.Unique.meaning, C, instanceCtx]
  have hg : ∀ i, (eLight e 0 i).reg = enc {} := by
    intro i
    simp [eLight, h0, Parts.initialConf, P, GraphUniformProgram.runProgram, coverProgram]
  have := record_size_degree C rfl B hB e hs hnf hp hr hl hg
  simpa [h] using this

/-- The same bound for any admitted rooted instance and its engine execution. -/
theorem instance_record_size (axes : GraphAgentAxes) (w : GraphAgentInstance)
    (hids : axes.ids = .unique) (hcount : axes.count = .kLeN)
    (hinit : axes.initial = .rooted) (hsync : axes.timing = .sync)
    (htop : (topologyOf axes.topology).connected)
    (hw : (partsOf axes Models.familyGoal).instanceOk axes w)
    (h : (P w.team).agents = w.team) (e : Exec w w.team)
    (htime : (timingOf axes.timing).predicate e.sched)
    (h0 : e.conf 0 = (partsOf axes Models.familyGoal).initialConf w (P w.team) h)
    (hnf : NoFaults e) :
    ∀ t i, Nat.size ((eLight e t i).reg) ≤ 64 * Nat.size (w.D + w.team + 4) :=
  instance_record_size_of axes w hids hcount hinit hsync htop hw h e htime h0 hnf w.D (fun v => w.G.degree_le v)

/-- The same bound with the number of nodes as the degree bound. -/
theorem instance_record_size_degree (axes : GraphAgentAxes) (w : GraphAgentInstance)
    (hids : axes.ids = .unique) (hcount : axes.count = .kLeN)
    (hinit : axes.initial = .rooted) (hsync : axes.timing = .sync)
    (htop : (topologyOf axes.topology).connected)
    (hw : (partsOf axes Models.familyGoal).instanceOk axes w)
    (h : (P w.team).agents = w.team) (e : Exec w w.team)
    (htime : (timingOf axes.timing).predicate e.sched)
    (h0 : e.conf 0 = (partsOf axes Models.familyGoal).initialConf w (P w.team) h)
    (hnf : NoFaults e) :
    ∀ t i, Nat.size ((eLight e t i).reg) ≤ 64 * Nat.size (w.n + w.team + 4) :=
  instance_record_size_of axes w hids hcount hinit hsync htop hw h e htime h0 hnf w.n (fun v => Shared.portGraph_degree_le_n w.G v)

/-- Registers counted by the assembler, for any bound `B` on the port degrees (hub task 517). -/
private theorem usedRegs_size_of (axes : GraphAgentAxes) (goal : GraphAgentGoal) (w : GraphAgentInstance)
    (hgoal : goal.family ≠ .blackHoleSearch)
    (hf : axes.faults = .none) (hids : axes.ids = .unique) (hcount : axes.count = .kLeN)
    (hinit : axes.initial = .rooted) (hsync : axes.timing = .sync)
    (htop : (topologyOf axes.topology).connected)
    (hw : (partsOf axes Models.familyGoal).instanceOk axes w)
    (B : ℕ) (hB : ∀ v, w.G.degree v ≤ B)
    (r : (P w.team).Reg) (hr : r ∈ (partsOf axes goal).usedRegs axes w (P w.team))
    (hcomm : (communicationOf axes.communication).glob = false := by decide) :
    (P w.team).regBits r ≤ 64 * Nat.size (B + w.team + 4) := by
  obtain ⟨h, e, t, i, htime, h0, hok, _, _, hr⟩ := hr
  have ht : (timingOf axes.timing).predicate e.sched := by
    have hsch : (partsOf axes goal).schedule e = e.sched := by
      simp [Parts.schedule, goalOf_live_false goal hgoal]
    rw [hsch] at htime; exact htime
  have hn : NoFaults e := execOk_noFaults hf hok hcomm
  have hb := instance_record_size_of axes w hids hcount hinit hsync htop hw h e ht h0 hn B hB t i
  change Nat.size r ≤ _
  rw [← hr]
  exact hb

/-- All registers counted by the assembler are within the explicit field bound. -/
theorem usedRegs_size (axes : GraphAgentAxes) (goal : GraphAgentGoal) (w : GraphAgentInstance)
    (hgoal : goal.family ≠ .blackHoleSearch)
    (hf : axes.faults = .none) (hids : axes.ids = .unique) (hcount : axes.count = .kLeN)
    (hinit : axes.initial = .rooted) (hsync : axes.timing = .sync)
    (htop : (topologyOf axes.topology).connected)
    (hw : (partsOf axes Models.familyGoal).instanceOk axes w)
    (r : (P w.team).Reg) (hr : r ∈ (partsOf axes goal).usedRegs axes w (P w.team))
    (hcomm : (communicationOf axes.communication).glob = false := by decide) :
    (P w.team).regBits r ≤ 64 * Nat.size (w.D + w.team + 4) :=
  usedRegs_size_of axes goal w hgoal hf hids hcount hinit hsync htop hw w.D (fun v => w.G.degree_le v) r hr hcomm

/-- Registers counted by the assembler, with the number of nodes as the degree bound. -/
theorem usedRegs_size_degree (axes : GraphAgentAxes) (goal : GraphAgentGoal) (w : GraphAgentInstance)
    (hgoal : goal.family ≠ .blackHoleSearch)
    (hf : axes.faults = .none) (hids : axes.ids = .unique) (hcount : axes.count = .kLeN)
    (hinit : axes.initial = .rooted) (hsync : axes.timing = .sync)
    (htop : (topologyOf axes.topology).connected)
    (hw : (partsOf axes Models.familyGoal).instanceOk axes w)
    (r : (P w.team).Reg) (hr : r ∈ (partsOf axes goal).usedRegs axes w (P w.team))
    (hcomm : (communicationOf axes.communication).glob = false := by decide) :
    (P w.team).regBits r ≤ 64 * Nat.size (w.n + w.team + 4) :=
  usedRegs_size_of axes goal w hgoal hf hids hcount hinit hsync htop hw w.n (fun v => Shared.portGraph_degree_le_n w.G v) r hr hcomm

/-- Register boundedness, for any bound `B` on the port degrees (hub task 517). -/
private theorem register_bound_of (axes : GraphAgentAxes) (goal : GraphAgentGoal) (w : GraphAgentInstance)
    (hgoal : goal.family ≠ .blackHoleSearch)
    (hf : axes.faults = .none) (hids : axes.ids = .unique) (hcount : axes.count = .kLeN)
    (hinit : axes.initial = .rooted) (hsync : axes.timing = .sync)
    (htop : (topologyOf axes.topology).connected)
    (hw : (partsOf axes Models.familyGoal).instanceOk axes w)
    (B : ℕ) (hB : ∀ v, w.G.degree v ≤ B)
    (hcomm : (communicationOf axes.communication).glob = false := by decide) :
    (partsOf axes goal).RegBoundedOn axes w (P w.team) ∧
      (partsOf axes goal).registerBits axes w (P w.team) ≤ 64 * Nat.size (B + w.team + 4) := by
  have hb : ∀ z ∈ (P w.team).regBits '' (partsOf axes goal).usedRegs axes w (P w.team),
      z ≤ 64 * Nat.size (B + w.team + 4) := by
    rintro _ ⟨r, hr, rfl⟩
    exact usedRegs_size_of axes goal w hgoal hf hids hcount hinit hsync htop hw B hB r hr hcomm
  exact ⟨⟨_, hb⟩, csSup_le' hb⟩

/-- The register is bounded on the instance, with the stated bound in bits. -/
theorem register_bound (axes : GraphAgentAxes) (goal : GraphAgentGoal) (w : GraphAgentInstance)
    (hgoal : goal.family ≠ .blackHoleSearch)
    (hf : axes.faults = .none) (hids : axes.ids = .unique) (hcount : axes.count = .kLeN)
    (hinit : axes.initial = .rooted) (hsync : axes.timing = .sync)
    (htop : (topologyOf axes.topology).connected)
    (hw : (partsOf axes Models.familyGoal).instanceOk axes w)
    (hcomm : (communicationOf axes.communication).glob = false := by decide) :
    (partsOf axes goal).RegBoundedOn axes w (P w.team) ∧
      (partsOf axes goal).registerBits axes w (P w.team) ≤ 64 * Nat.size (w.D + w.team + 4) :=
  register_bound_of axes goal w hgoal hf hids hcount hinit hsync htop hw w.D (fun v => w.G.degree_le v) hcomm

/-- Register boundedness with the number of nodes as the degree bound. -/
theorem register_bound_degree (axes : GraphAgentAxes) (goal : GraphAgentGoal) (w : GraphAgentInstance)
    (hgoal : goal.family ≠ .blackHoleSearch)
    (hf : axes.faults = .none) (hids : axes.ids = .unique) (hcount : axes.count = .kLeN)
    (hinit : axes.initial = .rooted) (hsync : axes.timing = .sync)
    (htop : (topologyOf axes.topology).connected)
    (hw : (partsOf axes Models.familyGoal).instanceOk axes w)
    (hcomm : (communicationOf axes.communication).glob = false := by decide) :
    (partsOf axes goal).RegBoundedOn axes w (P w.team) ∧
      (partsOf axes goal).registerBits axes w (P w.team) ≤ 64 * Nat.size (w.n + w.team + 4) :=
  register_bound_of axes goal w hgoal hf hids hcount hinit hsync htop hw w.n (fun v => Shared.portGraph_degree_le_n w.G v) hcomm

/-- Every active step resets the ordinary entry field. -/
theorem entry_none_step (e : Exec w k) (t : ℕ) (i : Fin (P k).agents)
    (hf : e.FollowsStep t i) (ha : i ∈ e.sched t) :
    (eLight e (t+1) i).mem.entry = none := by
  unfold RelaxedExecution.FollowsStep at hf
  unfold eLight
  rw [hf, Common.step]
  simp only [ha, ↓reduceIte]
  rfl

/-- No correct execution uses the ordinary entry field. -/
theorem entry_none (axes : GraphAgentAxes) (w : GraphAgentInstance)
    (h : (P w.team).agents = w.team) (e : Exec w w.team)
    (hs : IsFSync e.sched) (hn : NoFaults e)
    (h0 : e.conf 0 = (partsOf axes Models.familyGoal).initialConf w (P w.team) h) :
    ∀ t i, (eLight e t i).mem.entry = none := by
  intro t i
  cases t with
  | zero => simp [eLight, h0, Parts.initialConf, P, GraphUniformProgram.runProgram, coverProgram]
  | succ t => exact entry_none_step e t i (hn t i) (by rw [hs t]; trivial)

set_option backward.isDefEq.respectTransparency false in
/-- The control part of memory uses just one value on admitted executions. -/
theorem usedMemory_card_le_one (axes : GraphAgentAxes) (goal : GraphAgentGoal) (w : GraphAgentInstance)
    (hf : axes.faults = .none) (hsync : axes.timing = .sync)
    (hcomm : (communicationOf axes.communication).glob = false := by decide) :
    ((partsOf axes goal).usedMemory axes w (P w.team)).card ≤ 1 := by
  have hsub : (partsOf axes goal).usedMemory axes w (P w.team) ⊆
      {((0 : Fin 1), (0 : Fin 1), none)} := by
    intro x hx
    simp only [Parts.usedMemory, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨h, e, t, i, ht, h0, hok, -, hx⟩ := hx
    have hs : IsFSync e.sched := by
      change (timingOf axes.timing).predicate e.sched at ht
      rw [hsync] at ht; exact ht
    have hn : NoFaults e := execOk_noFaults hf hok hcomm
    have he := entry_none axes w h e hs hn h0 t i
    have hs0 : (e.conf t i).2 = (0 : Fin 1) := @Subsingleton.elim (Fin 1) inferInstance _ _
    have hd0 : (e.conf t i).1.2.mem.data = (0 : Fin 1) := @Subsingleton.elim (Fin 1) inferInstance _ _
    simp only [Finset.mem_singleton]
    rw [← hx]
    exact Prod.ext hs0 (Prod.ext hd0 he)
  calc ((partsOf axes goal).usedMemory axes w (P w.team)).card ≤
      ({((0 : Fin 1), (0 : Fin 1), none)} :
        Finset (Fin (P w.team).states × Fin (P w.team).dataStates × Option (Fin w.D))).card :=
      Finset.card_le_card hsub
    _ = 1 := Finset.card_singleton _

end MobilityMatters.Survey.Dispersion.CoverDFSEngine
