module

public import MobilityMatters.Techniques.GraphDFS.CoverDFSSimRun
public import MobilityMatters.Assemble.GraphAgents.Core
public import MobilityMatters.Graphs.PortGraphMask

@[expose] public section

/-!
# The covering DFS in the engine: engine runs are rule runs

The engine-level part of `Survey/Dispersion/CoverDFSEngine.lean`, moved verbatim (same namespace,
same names) on 18 Dec 2026 (hub task 4674, technique layer) because more than one family uses it
(dispersion, collaborative-exploration): the engine program `P k` of `coverProgram`, its
executions `Exec w k` and their readings (`ePos`, `eLight`, `eRec`, `eView`, `eOthers`), one engine
step follows the rule (`engine_step`), the view is the multiset of co-located records
(`others_eq_obs`), labels are kept (`labels`), and an admitted fault-free synchronous execution is
a rule run `CRun` (`toRun`).  The family file keeps what reads the parts of a model
(`instanceCtx`, `admitted_run`).
-/

namespace MobilityMatters.Survey.Dispersion.CoverDFSEngine

open Classical MobilityMatters.Common MobilityMatters.Schedule MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.CoverDFS
open MobilityMatters.Survey.Dispersion.CoverAbs
open MobilityMatters.Survey.Dispersion.CoverSim

/-- A connected underlying graph is connected through the ports (a local copy of
`UniformRotorSolver.padj_of_connected`, stated with `CoverAbs.Adj`, so that this file does not
depend on the group-DFS rows; hub task 421). -/
theorem cover_padj_of_connected (w : GraphAgentInstance) (hc : w.H.Connected) (u v : Fin w.n) :
    Relation.ReflTransGen (CoverAbs.Adj w.G) u v := by
  obtain ⟨p⟩ := hc.preconnected u v
  induction p with
  | nil => exact Relation.ReflTransGen.refl
  | cons h _ ih =>
    obtain ⟨q, hq, hnbr⟩ := (w.compat _ _).1 h
    exact Relation.ReflTransGen.head ⟨q, hq, hnbr⟩ ih

/-- The ports of `PortGraph.mask G` join the same nodes as the ports of `G`.  (The graph the engine
runs on is `PortGraph.mask G`: invalid ports are stays with themselves as arrival port.) -/
theorem adj_maskG {n D : ℕ} {G : PortGraph (Fin n) D} {u v : Fin n} (h : CoverAbs.Adj G u v) :
    CoverAbs.Adj G.mask u v := by
  obtain ⟨q, hq, he⟩ := h
  exact ⟨q, hq, by rw [PortGraph.mask_nbr G u q hq]; exact he⟩

/-- The context `C` with its graph replaced by the graph the engine runs on (`PortGraph.mask`): same
labels, root, team; connected and loop-free because `PortGraph.mask` agrees with `C.G` on valid ports. -/
def maskCtx {n D k : ℕ} (C : Ctx n D k) : Ctx n D k where
  G := C.G.mask
  lab := C.lab
  hlab := C.hlab
  root := C.root
  hk := C.hk
  hkn := C.hkn
  hconn u v := by
    induction C.hconn u v with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ h ih => exact ih.tail (adj_maskG h)
  hloop v p hp := by
    have hp' : p.val < C.G.degree v := hp
    show (C.G.mask).nbr v p ≠ v
    rw [PortGraph.mask_nbr C.G v p hp']
    exact C.hloop v p hp'

/-- The engine program of the covering DFS for a team of `k` agents: the index-free
`coverProgram` run with `k` agents (`GraphUniformProgram.runProgram`). -/
noncomputable abbrev P (k : ℕ) := coverProgram.runProgram k
variable {w : GraphAgentInstance} {k : ℕ}

/-- An engine execution of `P k` on the instance `w`: a relaxed execution of the graph-agent
system together with the algorithm of `P k`. Used by `toRun` and `admitted_run`. -/
abbrev Exec (w : GraphAgentInstance) (k : ℕ) :=
  RelaxedExecution (graphAgentSystem w (P k)) ((P k).toAlgorithm w)

/-- The node of agent `i` at round `t` of the execution `e`. -/
def ePos (e : Exec w k) (t : ℕ) (i : Fin (P k).agents) : Fin w.n := (e.conf t i).1.1
/-- The light (label, memory and register) of agent `i` at round `t` of `e`. -/
def eLight (e : Exec w k) (t : ℕ) (i : Fin (P k).agents) := (e.conf t i).1.2
/-- The rule record of agent `i` at round `t` of `e`: its register decoded with `dec`. -/
noncomputable def eRec (e : Exec w k) (t : ℕ) (i : Fin (P k).agents) : St :=
  dec (eLight e t i).reg
/-- The view that the system gives agent `i` at round `t` of `e`: `look` applied to the adversary
of that round and the positions and lights of all agents. -/
noncomputable def eView (e : Exec w k) (t : ℕ) (i : Fin (P k).agents) :=
  (graphAgentSystem w (P k)).look (e.adv t) (fun j => (e.conf t j).1) i
/-- The lights of the other agents at the node of agent `i` at round `t` of `e`, read from its
view by `collapseView`. `others_eq_obs` identifies their `(key, dec reg)` images with `obs`. -/
noncomputable def eOthers (e : Exec w k) (t : ℕ) (i : Fin (P k).agents) :=
  (collapseView (eView e t i)).others

/-- One active, fault-free engine step preserves the label and follows the rule. -/
theorem engine_step (e : Exec w k) (t : ℕ) (i : Fin (P k).agents)
    (hf : e.FollowsStep t i) (ha : i ∈ e.sched t) :
    ePos e (t+1) i = moveTo w.G.mask (ePos e t i)
      (toAct w.D (rule (w.G.degree (ePos e t i)) (arrN w.D (w.G.mask.rev (ePos e t i)))
        (key (eLight e t i), eRec e t i)
        ((eOthers e t i).map (fun m => (key m, dec m.reg)))).2) ∧
    eRec e (t+1) i = (rule (w.G.degree (ePos e t i)) (arrN w.D (w.G.mask.rev (ePos e t i)))
        (key (eLight e t i), eRec e t i)
        ((eOthers e t i).map (fun m => (key m, dec m.reg)))).1 ∧
    (eLight e (t+1) i).label = (eLight e t i).label := by
  unfold RelaxedExecution.FollowsStep at hf
  unfold ePos eRec eLight
  rw [hf, Common.step]
  simp only [ha, ↓reduceIte]
  simp only [ePos, eRec, eLight, eOthers, eView, graphAgentSystem, labelledAgentSystem,
    P, GraphUniformProgram.runProgram, GraphAgentProgram.toAlgorithm, coverProgram, dec_enc,
    moveTo, GraphAgentProgram.computeFixed, collapseView]
  exact ⟨rfl, rfl, trivial⟩

set_option backward.isDefEq.respectTransparency false in
/-- The engine view is exactly the multiset of co-located labelled records. -/
theorem others_eq_obs (e : Exec w k) (t : ℕ) (i : Fin (P k).agents)
    (C : Ctx w.n w.D (P k).agents) (hG : C.G = w.G)
    (hl : ∀ a, (eLight e t a).label = some (C.lab a)) :
    (eOthers e t i).map (fun m => (key m, dec m.reg)) = obs C (ePos e t) (eRec e t) i := by
  unfold eOthers eView collapseView obs graphAgentSystem labelledAgentSystem
  dsimp only
  rw [Multiset.map_filterMap, Multiset.filterMap_map]
  rw [Finset.filter_val, ← Multiset.filterMap_eq_map, Multiset.filterMap_filter]
  congr 1
  funext a
  by_cases ha : a = i
  · simp [ha]
  · by_cases hp : ePos e t a = ePos e t i
    · change (e.conf t a).1.1 = (e.conf t i).1.1 at hp
      have hl' := hl a
      change (e.conf t a).1.2.label = some (C.lab a) at hl'
      simp [ha, hp, ePos, eRec, eLight, key, hl']
    · change (e.conf t a).1.1 ≠ (e.conf t i).1.1 at hp
      simp [ha, hp, ePos]

/-- Correct executions retain their instance labels. -/
theorem labels (C : Ctx w.n w.D (P k).agents) (e : Exec w k)
    (hs : IsFSync e.sched) (hnf : NoFaults e)
    (h0 : ∀ i, (eLight e 0 i).label = some (C.lab i)) :
    ∀ t i, (eLight e t i).label = some (C.lab i) := by
  intro t
  induction t with
  | zero => exact h0
  | succ t ih =>
    intro i
    have hstep := engine_step e t i (hnf t i) (by rw [hs t]; trivial)
    rw [hstep.2.2, ih]

/-- An admitted fault-free synchronous engine execution induces a rule run on the graph the
engine runs on (`maskCtx C`: invalid ports are stays). -/
noncomputable def toRun (C : Ctx w.n w.D (P k).agents) (hG : C.G = w.G)
    (e : Exec w k) (hs : IsFSync e.sched) (hnf : NoFaults e)
    (hpos : ∀ i, ePos e 0 i = C.root)
    (hrec : ∀ i, eRec e 0 i = {})
    (hlab : ∀ i, (eLight e 0 i).label = some (C.lab i)) : CRun (maskCtx C) where
  pos := ePos e
  rc := eRec e
  hpos0 := hpos
  hrec0 := hrec
  hstep := by
    intro t i
    have hl := labels C e hs hnf hlab t
    have hv := others_eq_obs e t i C hG hl
    have hstep := engine_step e t i (hnf t i) (by rw [hs t]; trivial)
    have hk : key (eLight e t i) = C.lab i := by simp [key, hl i]
    rw [hv, hk] at hstep
    have hobs : obs C (ePos e t) (eRec e t) i = obs (maskCtx C) (ePos e t) (eRec e t) i := rfl
    rw [hobs] at hstep
    show _ = moveTo (C.G.mask) _ _ ∧ _
    simpa [out, hG, maskCtx, PortGraph.mask_degree] using And.intro hstep.1 hstep.2.1

end MobilityMatters.Survey.Dispersion.CoverDFSEngine
