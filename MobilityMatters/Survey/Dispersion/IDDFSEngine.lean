module

public import MobilityMatters.Survey.Dispersion.IDDFSInv
public import MobilityMatters.Techniques.GraphDFS.IDDFSEngine
public import MobilityMatters.Survey.Dispersion.Shared.EngineMask

@[expose] public section

/-!
# The ID-DFS walker in the engine (11 Nov 2026)

The engine runs of `IDDFS.idProgram` on an admitted synchronous instance, with no faults or with
at most one crash, are `IDDFS.IRun`s (`toIRun`): the record is the decoded register (`eRec`),
and the register of every agent is always the code of a well-formed record (`inv_all`).  Hence
(`run_final`): from the round `3 + 4 (B + 1)`, `B = min (∑ deg + k) (k (D + 1))`, the agents that
never crash stand on distinct nodes for ever; and every register the agents hold has at most
`8 (k + 1) (size (D + 2) + 1)` bits (`reg_size`).

The engine-level facts `padj_of_connected` and `moveTo_toAct` moved on 18 Dec 2026 to
`Techniques/GraphDFS/IDDFSEngine.lean` (hub task 4674, same names).
-/

namespace MobilityMatters.Survey.Dispersion.IDDFSEngine

open MobilityMatters.Survey.Dispersion.EngineMask
open Classical MobilityMatters.Common MobilityMatters.Schedule MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.Dispersion.IDDFS
open MobilityMatters.Survey.Dispersion.CoverDFS (toAct arrN key)
open MobilityMatters.Survey.Dispersion.UniformRotor (moveTo)

noncomputable section

/-- The ID-DFS program `idProgram` run with a team of `k` agents. -/
abbrev P (k : ℕ) := idProgram.runProgram k
variable {w : GraphAgentInstance} {k : ℕ}

/-- An engine execution of the program `P k` on the instance `w`, in the relaxed sense that lets
some agents deviate (crash); `Faults` records which agents follow the program. -/
abbrev Exec (w : GraphAgentInstance) (k : ℕ) :=
  RelaxedExecution (graphAgentSystem w (P k)) ((P k).toAlgorithm w)

/-- The node of agent `i` at round `t` in the execution `e`. -/
def ePos (e : Exec w k) (t : ℕ) (i : Fin (P k).agents) : Fin w.n := (e.conf t i).1.1
/-- The light (label and register) of agent `i` at round `t`. -/
def eLight (e : Exec w k) (t : ℕ) (i : Fin (P k).agents) := (e.conf t i).1.2
/-- The walker record held by agent `i` at round `t`: its register decoded with `dec`. Under
`inv_all` the register is `enc` of this record, which is well formed. -/
noncomputable def eRec (e : Exec w k) (t : ℕ) (i : Fin (P k).agents) : St :=
  dec w.D (eLight e t i).reg
/-- The view the engine gives agent `i` at round `t`: the system's `look` at the adversary's
choice `e.adv t` and the current positions and lights. -/
noncomputable def eView (e : Exec w k) (t : ℕ) (i : Fin (P k).agents) :=
  (graphAgentSystem w (P k)).look (e.adv t) (fun j => (e.conf t j).1) i
/-- The multiset of lights of the other agents on the node of `i`, read from `eView` after
`collapseView`. `others_eq_obs` identifies its decoded form with `obs`. -/
noncomputable def eOthers (e : Exec w k) (t : ℕ) (i : Fin (P k).agents) :=
  (collapseView (eView e t i)).others

/-- One active engine step of an agent that follows the program. -/
theorem engine_step (e : Exec w k) (t : ℕ) (i : Fin (P k).agents)
    (hf : e.FollowsStep t i) (ha : i ∈ e.sched t) :
    ePos e (t+1) i = moveTo (maskG w.G) (ePos e t i)
      (toAct w.D (rule (w.G.degree (ePos e t i)) (arrN w.D ((maskG w.G).rev (ePos e t i)))
        (key (eLight e t i), eRec e t i)
        ((eOthers e t i).map (fun m => (key m, dec w.D m.reg)))).2) ∧
    (eLight e (t+1) i).reg = enc w.D (rule (w.G.degree (ePos e t i))
        (arrN w.D ((maskG w.G).rev (ePos e t i))) (key (eLight e t i), eRec e t i)
        ((eOthers e t i).map (fun m => (key m, dec w.D m.reg)))).1 ∧
    (eLight e (t+1) i).label = (eLight e t i).label := by
  unfold RelaxedExecution.FollowsStep at hf
  unfold ePos eRec eLight
  rw [hf, Common.step]
  simp only [ha, ↓reduceIte]
  simp only [ePos, eRec, eLight, eOthers, eView, graphAgentSystem, labelledAgentSystem,
    P, GraphUniformProgram.runProgram, GraphAgentProgram.toAlgorithm, idProgram,
    moveTo, GraphAgentProgram.computeFixed, collapseView]
  exact ⟨rfl, rfl, trivial⟩

set_option backward.isDefEq.respectTransparency false in
/-- The engine view is the multiset of co-located labelled records. -/
theorem others_eq_obs (e : Exec w k) (t : ℕ) (i : Fin (P k).agents)
    (lab : Fin (P k).agents → ℕ)
    (hl : ∀ a, (eLight e t a).label = some (lab a)) :
    (eOthers e t i).map (fun m => (key m, dec w.D m.reg)) =
      obs lab (ePos e t) (eRec e t) i := by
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
      change (e.conf t a).1.2.label = some (lab a) at hl'
      simp [ha, hp, ePos, eRec, eLight, key, hl']
    · change (e.conf t a).1.1 ≠ (e.conf t i).1.1 at hp
      simp [ha, hp, ePos]

/-- The crash data the run needs: a set of at most one crashed agent, its crash round, the
agents that follow the program and the frozen ones. -/
structure Faults (e : Exec w k) where
  C : Set (Fin (P k).agents)
  hsub : C.Subsingleton
  tc : Fin (P k).agents → ℕ
  hfol : ∀ t i, (i ∉ C ∨ t < tc i) → e.FollowsStep t i
  hfroz : ∀ t i, i ∈ C → tc i ≤ t → e.conf (t + 1) i = e.conf t i

section run

variable {goal : GraphAgentGoal} (axes : GraphAgentAxes) (hids : axes.ids = .unique)
  (hw : (partsOf axes goal).instanceOk axes w)
  (hls : axes.labelSpace = .team)
  (h : (P w.team).agents = w.team) (e : Exec w w.team)
  (hs : ∀ t, e.sched t = Set.univ) (h0 : e.conf 0 = (partsOf axes goal).initialConf w (P w.team) h)
  (F : Faults e)

/-- The labels of the agents. -/
def labOf (w : GraphAgentInstance) (h : (P w.team).agents = w.team) :
    Fin (P w.team).agents → ℕ := fun i => w.labels (Fin.cast h i)

include hids hw hls hs h0 F in
/-- **The invariant of the engine run**: well-formed records, canonical registers, labels. -/
theorem inv_all : ∀ t i, WF w.D w.team (eRec e t i) ∧
    (eLight e t i).reg = enc w.D (eRec e t i) ∧ (eLight e t i).label = some (labOf w h i) := by
  have hlabk : ∀ i, labOf w h i < w.team := fun i => Parts.instanceOk_labels_lt_team hw hls _
  intro t
  induction t with
  | zero =>
    intro i
    have hreg : (eLight e 0 i).reg = enc w.D {} := by
      simp [eLight, h0, Parts.initialConf, P, GraphUniformProgram.runProgram, idProgram]
    have hrec : eRec e 0 i = {} := by
      unfold eRec; rw [hreg, dec_enc w.D {} (by simp)]
    refine ⟨by rw [hrec]; exact wf_init _ _, by rw [hreg, hrec], ?_⟩
    simp [eLight, h0, Parts.initialConf, partsOf, hids, idsOf,
      Assumptions.Model.Ids.Unique.meaning, labOf]
  | succ t ih =>
    intro i
    by_cases hfi : i ∉ F.C ∨ t < F.tc i
    · have hstep := engine_step e t i (F.hfol t i hfi) (by rw [hs t]; trivial)
      have hl : ∀ a, (eLight e t a).label = some (labOf w h a) := fun a => (ih a).2.2
      rw [others_eq_obs e t i (labOf w h) hl] at hstep
      have hk : key (eLight e t i) = labOf w h i := by simp [key, hl i]
      rw [hk] at hstep
      set out := rule (w.G.degree (ePos e t i)) (arrN w.D ((maskG w.G).rev (ePos e t i)))
        (labOf w h i, eRec e t i) (obs (labOf w h) (ePos e t) (eRec e t) i) with hout
      have hwf : WF w.D w.team out.1 := by
        apply rule_wf ((w.G.degree_le _)) (arrN_le w.D _) _ (ih i).1
        intro m hm
        unfold obs at hm
        simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_filter, Finset.mem_univ,
          true_and] at hm
        obtain ⟨a, -, rfl⟩ := hm
        exact hlabk a
      have hrec : eRec e (t + 1) i = out.1 := by
        unfold eRec; rw [hstep.2.1, dec_enc w.D _ hwf.stk_le]
      refine ⟨by rw [hrec]; exact hwf, by rw [hstep.2.1, hrec], by rw [hstep.2.2, hl i]⟩
    · push Not at hfi
      have hc := F.hfroz t i hfi.1 hfi.2
      have hL : eLight e (t + 1) i = eLight e t i := by unfold eLight; rw [hc]
      have hR : eRec e (t + 1) i = eRec e t i := by unfold eRec; rw [hL]
      rw [hR, hL]
      exact ih i

include hids hw hls hs h0 F in
/-- **The engine run is an `IRun`.** -/
noncomputable def toIRun (hcount : axes.count = .kLeN) (hconn : w.H.Connected) :
    IRun w.n w.D (P w.team).agents where
  G := maskG w.G
  pos := ePos e
  rc := eRec e
  lab := labOf w h
  hlab := by
    intro a b hab
    have hu : Function.Injective w.labels := by
      have : (idsOf axes.ids).admits w.labels := hw.2.1
      rw [hids] at this; exact this
    exact Fin.cast_injective h (hu hab)
  hlabk := fun i => by rw [h]; exact Parts.instanceOk_labels_lt_team hw hls _
  crashed := F.C
  hsub := F.hsub
  tc := F.tc
  hstep := by
    intro t i hfi
    have hinv := inv_all axes hids hw hls h e hs h0 F
    have hstep := engine_step e t i (F.hfol t i hfi) (by rw [hs t]; trivial)
    have hl : ∀ a, (eLight e t a).label = some (labOf w h a) := fun a => (hinv t a).2.2
    rw [others_eq_obs e t i (labOf w h) hl] at hstep
    have hk : key (eLight e t i) = labOf w h i := by simp [key, hl i]
    rw [hk] at hstep
    refine ⟨?_, ?_⟩
    · rw [hstep.1, moveTo_toAct]; rfl
    · have hwf : WF w.D w.team (rule (w.G.degree (ePos e t i))
          (arrN w.D ((maskG w.G).rev (ePos e t i))) (labOf w h i, eRec e t i)
          (obs (labOf w h) (ePos e t) (eRec e t) i)).1 := by
        apply rule_wf ((w.G.degree_le _)) (arrN_le w.D _) _ (hinv t i).1
        intro m hm
        unfold obs at hm
        simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_filter, Finset.mem_univ,
          true_and] at hm
        obtain ⟨a, -, rfl⟩ := hm
        exact Parts.instanceOk_labels_lt_team hw hls _
      show eRec e (t + 1) i = _
      unfold eRec; rw [hstep.2.1, dec_enc w.D _ hwf.stk_le]
      rfl
  hfrozen := by
    intro t i hi ht
    have hc := F.hfroz t i hi ht
    exact ⟨by unfold ePos; rw [hc], by unfold eRec eLight; rw [hc]⟩
  hinit := by
    intro i
    have hreg : (eLight e 0 i).reg = enc w.D {} := by
      simp [eLight, h0, Parts.initialConf, P, GraphUniformProgram.runProgram, idProgram]
    unfold eRec; rw [hreg, dec_enc w.D {} (by simp)]
  hkn := by
    have : (countOf axes.count).ok w.team w.n := hw.1
    rw [hcount] at this
    rw [h]; exact this.2
  hconn := fun u v => by
    induction padj_of_connected w hconn u v with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hab ih =>
      obtain ⟨q, hq, hn⟩ := hab
      exact ih.tail ⟨q, hq, by rw [maskG_nbr w.G _ _ hq]; exact hn⟩

end run

end

end MobilityMatters.Survey.Dispersion.IDDFSEngine
