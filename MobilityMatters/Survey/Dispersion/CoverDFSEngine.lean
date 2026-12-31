module

public import MobilityMatters.Survey.Dispersion.CoverDFSSimRun
public import MobilityMatters.Assemble.GraphAgents.ComposeFacts
public import MobilityMatters.Survey.Dispersion.Models.Common
public import MobilityMatters.Techniques.GraphDFS.CoverDFSEngine

@[expose] public section

/-!
# The covering DFS in the generated models: admitted engine runs disperse

The engine-level part (`P`, `Exec`, `engine_step`, `others_eq_obs`, `labels`, `toRun`,
`cover_padj_of_connected`) moved on 18 Dec 2026 to `Techniques/GraphDFS/CoverDFSEngine.lean`
(hub task 4674, same names).  This file keeps what reads the parts of a model: the context of an
admitted instance (`instanceCtx`) and the dispersion of admitted runs (`admitted_run`).
-/

namespace MobilityMatters.Survey.Dispersion.CoverDFSEngine

open Classical MobilityMatters.Common MobilityMatters.Schedule MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.Dispersion.CoverDFS
open MobilityMatters.Survey.Dispersion.CoverAbs
open MobilityMatters.Survey.Dispersion.CoverSim

/-- The graph, labels, and root of an admitted instance form a cycle-machine context. -/
noncomputable def instanceCtx (axes : GraphAgentAxes) (w : GraphAgentInstance)
    (hids : axes.ids = .unique) (hcount : axes.count = .kLeN)
    (hconn : w.H.Connected) (hw : (partsOf axes Models.familyGoal).instanceOk axes w)
    (h : (P w.team).agents = w.team) : Ctx w.n w.D (P w.team).agents where
  G := w.G
  lab := fun i => w.labels (Fin.cast h i)
  hlab := by
    intro a b hab
    have hu : Function.Injective w.labels := by
      have : (idsOf axes.ids).admits w.labels := hw.2.1
      rw [hids] at this; exact this
    exact Fin.cast_injective h (hu hab)
  root := w.start ⟨0, w.hteam⟩
  hk := (P w.team).hagents
  hkn := by
    have hh : (countOf axes.count).ok w.team w.n := hw.1
    rw [hcount] at hh; rw [h]; exact hh.2
  hconn := cover_padj_of_connected w hconn
  hloop := by
    intro v p hp he
    exact w.H.irrefl ((w.compat v v).2 ⟨p, hp, he⟩)

/-- Every admitted synchronous, fault-free engine execution reaches stable dispersion in
`48 k + 12` rounds. -/
theorem admitted_run (axes : GraphAgentAxes) (w : GraphAgentInstance)
    (hf : axes.faults = .none) (hids : axes.ids = .unique) (hcount : axes.count = .kLeN)
    (hinit : axes.initial = .rooted) (hsync : axes.timing = .sync)
    (htop : (topologyOf axes.topology).connected)
    (hw : (partsOf axes Models.familyGoal).instanceOk axes w)
    (h : (P w.team).agents = w.team) (e : Exec w w.team)
    (htime : (timingOf axes.timing).predicate e.sched)
    (h0 : e.conf 0 = (partsOf axes Models.familyGoal).initialConf w (P w.team) h)
    (hnf : NoFaults e) :
    ∃ T ≤ 48 * w.team + 12, (∀ a b, a ≠ b → ePos e T a ≠ ePos e T b) ∧
      ∀ t, T ≤ t → ∀ a, ePos e t a = ePos e T a := by
  have hc : w.H.Connected := hw.2.2.2.2.2.2.1 htop
  let C := instanceCtx axes w hids hcount hc hw h
  have hs : IsFSync e.sched := by rw [hsync] at htime; exact htime
  have hp : ∀ i, ePos e 0 i = C.root := by
    intro i
    unfold ePos; rw [h0]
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
  let R := toRun C rfl e hs hnf hp hr hl
  obtain ⟨T, hT, hd, hstay⟩ := R.disperses
  exact ⟨T, by rw [h] at hT; exact hT, hd, hstay⟩

end MobilityMatters.Survey.Dispersion.CoverDFSEngine
