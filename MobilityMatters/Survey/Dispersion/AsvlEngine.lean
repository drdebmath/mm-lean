module

public import MobilityMatters.Survey.Dispersion.AsvlRule
public import MobilityMatters.Survey.Dispersion.IDDFSEngine
public import MobilityMatters.Survey.Dispersion.Shared.EngineMask

@[expose] public section

/-!
# Asvl in the engine: the abstract run (11 Nov 2026)

The engine runs of `Asvl.asvlProgram` on an admitted synchronous fault-free instance are runs of
the abstract `ARun` (`toARun`): positions, the decoded records (`eRec`), the labels, and every
agent applying `Asvl.rule` to the records of its node in every round.  The register is always the
code of the record (`reg_eq`), so the memory of an agent is the size of `enc` of its record.

This is layer 2 of the plan in `proof/dispersion-next-rows.md` §9.3.
-/

namespace MobilityMatters.Survey.Dispersion.Asvl

open Classical
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Survey.Dispersion.IDDFS (nb rv)
open MobilityMatters.Survey.Dispersion.UniformRotor (PAdj)

variable {n D k : ℕ}

/-- The node a move leads to. -/
def mvA (G : PortGraph (Fin n) D) (v : Fin n) : Option ℕ → Fin n
  | some q => nb G v q
  | none => v

/-- What an agent reads of the co-located agents: their labels and records. -/
noncomputable def obsA (lab : Fin k → ℕ) (pos : Fin k → Fin n) (rc : Fin k → Rec) (i : Fin k) :
    Multiset (ℕ × Rec) :=
  (Finset.univ.filter (fun a => a ≠ i ∧ pos a = pos i)).val.map (fun a => (lab a, rc a))

/-- The outcome of the rule for the agent `i`. -/
noncomputable def outA (G : PortGraph (Fin n) D) (lab : Fin k → ℕ) (pos : Fin k → Fin n)
    (rc : Fin k → Rec) (i : Fin k) : Rec × Option ℕ :=
  rule (G.degree (pos i)) (rv G (pos i)) (lab i, rc i) (obsA lab pos rc i)

/-- **A synchronous fault-free run of Asvl.** -/
structure ARun (n D k : ℕ) where
  G : PortGraph (Fin n) D
  pos : ℕ → Fin k → Fin n
  rc : ℕ → Fin k → Rec
  lab : Fin k → ℕ
  hlab : Function.Injective lab
  hlabk : ∀ a, lab a < k
  hstep : ∀ t i,
    pos (t + 1) i = mvA G (pos t i) (outA G lab (pos t) (rc t) i).2 ∧
    rc (t + 1) i = (outA G lab (pos t) (rc t) i).1
  hinit : ∀ i, rc 0 i = {}
  hkn : k ≤ n
  hconn : ∀ u v, Relation.ReflTransGen (PAdj G) u v

end MobilityMatters.Survey.Dispersion.Asvl

namespace MobilityMatters.Survey.Dispersion.AsvlEngine

open Classical MobilityMatters.Common MobilityMatters.Schedule MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.Dispersion.Asvl
open MobilityMatters.Survey.Dispersion.IDDFS (nb rv)
open MobilityMatters.Survey.Dispersion.CoverDFS (toAct arrN key)
open MobilityMatters.Survey.Dispersion.UniformRotor (moveTo)
open MobilityMatters.Survey.Dispersion.EngineMask

noncomputable section

/-- The Asvl program `asvlProgram` run with team size `k`. -/
abbrev P (k : ℕ) := asvlProgram.runProgram k
variable {w : GraphAgentInstance} {k : ℕ}

/-- An engine execution of `P k` on the instance `w`: a relaxed execution of the graph-agent system. -/
abbrev Exec (w : GraphAgentInstance) (k : ℕ) :=
  RelaxedExecution (graphAgentSystem w (P k)) ((P k).toAlgorithm w)

/-- The node of agent `i` at round `t` of the engine execution `e`. -/
def ePos (e : Exec w k) (t : ℕ) (i : Fin (P k).agents) : Fin w.n := (e.conf t i).1.1
/-- The light (label and register) of agent `i` at round `t`. -/
def eLight (e : Exec w k) (t : ℕ) (i : Fin (P k).agents) := (e.conf t i).1.2
/-- The record of agent `i` at round `t`: the decoding `dec` of its register. -/
def eRec (e : Exec w k) (t : ℕ) (i : Fin (P k).agents) : Rec := dec (eLight e t i).reg
/-- The view of agent `i` at round `t`, as the graph-agent system's `look` gives it. -/
def eView (e : Exec w k) (t : ℕ) (i : Fin (P k).agents) :=
  (graphAgentSystem w (P k)).look (e.adv t) (fun j => (e.conf t j).1) i
/-- The lights of the co-located agents other than `i` at round `t`, read from its view. -/
def eOthers (e : Exec w k) (t : ℕ) (i : Fin (P k).agents) :=
  (collapseView (eView e t i)).others

/-- One active engine step of an agent that follows the program. -/
theorem engine_step (e : Exec w k) (t : ℕ) (i : Fin (P k).agents)
    (hf : e.FollowsStep t i) (ha : i ∈ e.sched t) :
    ePos e (t+1) i = moveTo (maskG w.G) (ePos e t i)
      (toAct w.D (actOf (rule (w.G.degree (ePos e t i)) (arrN w.D ((maskG w.G).rev (ePos e t i)))
        (key (eLight e t i), eRec e t i)
        ((eOthers e t i).map (fun m => (key m, dec m.reg)))).2)) ∧
    (eLight e (t+1) i).reg = enc (rule (w.G.degree (ePos e t i))
        (arrN w.D ((maskG w.G).rev (ePos e t i))) (key (eLight e t i), eRec e t i)
        ((eOthers e t i).map (fun m => (key m, dec m.reg)))).1 ∧
    (eLight e (t+1) i).label = (eLight e t i).label := by
  unfold RelaxedExecution.FollowsStep at hf
  unfold ePos eRec eLight
  rw [hf, Common.step]
  simp only [ha, ↓reduceIte]
  simp only [ePos, eRec, eLight, eOthers, eView, graphAgentSystem, labelledAgentSystem,
    P, GraphUniformProgram.runProgram, GraphAgentProgram.toAlgorithm, asvlProgram,
    moveTo, GraphAgentProgram.computeFixed, collapseView]
  exact ⟨rfl, rfl, trivial⟩

set_option backward.isDefEq.respectTransparency false in
/-- The engine view is the multiset of co-located labelled records. -/
theorem others_eq_obs (e : Exec w k) (t : ℕ) (i : Fin (P k).agents)
    (lab : Fin (P k).agents → ℕ)
    (hl : ∀ a, (eLight e t a).label = some (lab a)) :
    (eOthers e t i).map (fun m => (key m, dec m.reg)) =
      obsA lab (ePos e t) (eRec e t) i := by
  unfold eOthers eView collapseView obsA graphAgentSystem labelledAgentSystem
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

/-- For a port graph on `Fin w.n`, moving by the engine action of an optional port equals the abstract move `mvA`. -/
theorem moveTo_actOf (G : PortGraph (Fin w.n) w.D) (v : Fin w.n) (o : Option ℕ) :
    moveTo G v (toAct w.D (actOf o)) = mvA G v o := by
  cases o with
  | none => rfl
  | some q =>
    simp only [actOf, toAct, mvA, nb]
    split <;> rfl

section run

variable {goal : GraphAgentGoal} (axes : GraphAgentAxes) (hids : axes.ids = .unique)
  (hw : (partsOf axes goal).instanceOk axes w)
  (hls : axes.labelSpace = .team)
  (h : (P w.team).agents = w.team) (e : Exec w w.team)
  (hs : ∀ t, e.sched t = Set.univ) (h0 : e.conf 0 = (partsOf axes goal).initialConf w (P w.team) h)
  (hnf : NoFaults e)

/-- The labels of the agents. -/
def labOf (w : GraphAgentInstance) (h : (P w.team).agents = w.team) :
    Fin (P w.team).agents → ℕ := fun i => w.labels (Fin.cast h i)

include hids hs h0 hnf in
/-- **The engine run**: canonical registers and the instance labels, in every round. -/
theorem reg_eq : ∀ t i, (eLight e t i).reg = enc (eRec e t i) ∧
    (eLight e t i).label = some (labOf w h i) := by
  intro t
  induction t with
  | zero =>
    intro i
    refine ⟨?_, ?_⟩
    · simp [eRec, eLight, h0, Parts.initialConf, P, GraphUniformProgram.runProgram, asvlProgram]
    · simp [eLight, h0, Parts.initialConf, partsOf, hids, idsOf,
        Assumptions.Model.Ids.Unique.meaning, labOf]
  | succ t ih =>
    intro i
    have hstep := engine_step e t i (hnf t i) (by rw [hs t]; trivial)
    refine ⟨?_, by rw [hstep.2.2, (ih i).2]⟩
    unfold eRec; rw [hstep.2.1, dec_enc]

include hids hw hls hs h0 hnf in
/-- **The engine run is an `ARun`.** -/
def toARun (hcount : axes.count = .kLeN) (hconn : w.H.Connected) :
    ARun w.n w.D (P w.team).agents where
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
  hstep := by
    intro t i
    have hinv := reg_eq axes hids h e hs h0 hnf
    have hstep := engine_step e t i (hnf t i) (by rw [hs t]; trivial)
    have hl : ∀ a, (eLight e t a).label = some (labOf w h a) := fun a => (hinv t a).2
    rw [others_eq_obs e t i (labOf w h) hl] at hstep
    have hk : key (eLight e t i) = labOf w h i := by simp [key, hl i]
    rw [hk] at hstep
    refine ⟨by rw [hstep.1, moveTo_actOf]; rfl, ?_⟩
    show eRec e (t + 1) i = _
    unfold eRec; rw [hstep.2.1, dec_enc]; rfl
  hinit := by
    intro i
    simp [eRec, eLight, h0, Parts.initialConf, P, GraphUniformProgram.runProgram, asvlProgram]
  hkn := by
    have : (countOf axes.count).ok w.team w.n := hw.1
    rw [hcount] at this
    rw [h]; exact this.2
  hconn := fun u v => by
    induction IDDFSEngine.padj_of_connected w hconn u v with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hab ih =>
      obtain ⟨q, hq, hn⟩ := hab
      exact ih.tail ⟨q, hq, by rw [maskG_nbr w.G _ _ hq]; exact hn⟩

end run

end

end MobilityMatters.Survey.Dispersion.AsvlEngine
