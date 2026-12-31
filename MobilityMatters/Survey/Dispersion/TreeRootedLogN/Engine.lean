module

public import MobilityMatters.Survey.Dispersion.TreeRootedLogN.Abstract
public import MobilityMatters.Survey.Dispersion.Shared.EngineMask

@[expose] public section

/-!
# Rooted trees, `k = n`: the engine runs of Rooted-Tree-LogN are the abstract run

Subtask of hub task 514.  The engine run of `logNProgram` (`Program.lean`) on an admitted
instance of `model_tree_rooted` (synchronous: every agent active in every round; no faults; all
agents start at `w.start ⟨0, _⟩`, the rooted start; unique labels `some (w.labels i)`) is the
abstract run `absRun` (`Abstract.lean`): the positions agree in every round (and the registers
decode to the abstract records, the induction hypothesis).

| source | Lean name | status |
|---|---|---|
| model reading of audit #217 (synchronous LCM rounds, co-located lights) | `engine_pos_eq` (from `logN_engine_inv`) | proved |
-/

namespace MobilityMatters.Survey.Dispersion.TreeRootedLogN

open MobilityMatters.Common
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.Dispersion.Models
open MobilityMatters.Survey.Dispersion.EngineMask

/-- The engine's move of an agent: through the port it leaves by, or nowhere. -/
theorem logN_sys_move (w : GraphAgentInstance) (p : GraphAgentProgram)
    (env : (graphAgentSystem w p).Adv)
    (c : Fin p.agents → (graphAgentSystem w p).Pos × (graphAgentSystem w p).Light)
    (i : Fin p.agents) (act : AgentAct (Fin w.D)) :
    (graphAgentSystem w p).move env c i act =
      (match act with
        | .leave q => (maskG w.G).nbr (c i).1 q
        | _ => (c i).1) := by
  cases act <;> rfl

/-- **Reading another agent in the engine look.** In the look of agent `i` under the configuration `c`, the entry of agent `a` is `some m` exactly when `a` is a different agent at the same node as `i`, i.e. `(c a).1 = (c i).1`, and its light is `m`. Used in `logN_engine_inv` to rewrite the multiset of co-located lights. -/
theorem logN_look_others_some (w : GraphAgentInstance) (p : GraphAgentProgram)
    (env : (graphAgentSystem w p).Adv)
    (c : Fin p.agents → (graphAgentSystem w p).Pos × (graphAgentSystem w p).Light)
    (i a : Fin p.agents) (m : (graphAgentSystem w p).Light) :
    ((graphAgentSystem w p).look env c i).others a = some m ↔
      a ≠ i ∧ (c a).1 = (c i).1 ∧ (c a).2 = m := by
  unfold graphAgentSystem labelledAgentSystem
  dsimp only
  split_ifs with h1 h2 <;> simp_all
  exact Option.some_inj

/-- A `filterMap` whose function is `some ∘ L` on a predicate and `none` off it. -/
theorem logN_filterMap_eq {α β : Type*} (g : α → Option β) (P : α → Prop) [DecidablePred P]
    (L : α → β) (hg : ∀ a, P a → g a = some (L a)) (hn : ∀ a, ¬ P a → g a = none)
    (s : Multiset α) : s.filterMap g = (s.filter P).map L := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    by_cases hp : P a
    · simp [Multiset.filterMap_cons_some _ _ _ (hg a hp), Multiset.filter_cons_of_pos _ hp, ih]
    · simp [Multiset.filterMap_cons_none _ _ (hn a hp), Multiset.filter_cons_of_neg _ hp, ih]

/-- Reindexing a filtered sum over `Finset.univ` by an equivalence. -/
theorem logN_reindex {α β γ : Type*} [Fintype α] [Fintype β] (σ : α ≃ β) (p : β → Prop)
    [DecidablePred p] (g : β → γ) :
    (Finset.univ.filter (fun a => p (σ a))).val.map (fun a => g (σ a)) =
      (Finset.univ.filter p).val.map g := by
  rw [← Finset.map_univ_equiv σ, Finset.filter_map, Finset.map_val, Multiset.map_map]
  rfl

/-- The action of a port choice (`none`: stay; a port out of range: stay). -/
def logNAct (D : ℕ) (o : Option ℕ) : AgentAct (Fin D) :=
  match o with
  | some q => if h : q < D then .leave ⟨q, h⟩ else .stay
  | none => .stay

/-- The output of `step` on a uniform view. -/
def logNStep (D : ℕ) (v : GraphUniformView (logNProgram.Mem D) (Fin D) ℕ ℕ) : Rec × Option ℕ :=
  step v.degree (fun q => if h : q < D then (v.arrival ⟨q, h⟩).val else 0)
    (lab v.own.label) (Rec.dec v.own.reg)
    (v.others.map (fun m => (lab m.label, Rec.dec m.reg)))

/-- The move `logNProgram` computes on a uniform view. -/
theorem logN_compute_act (D : ℕ) (s : Fin logNProgram.states)
    (v : GraphUniformView (logNProgram.Mem D) (Fin D) ℕ ℕ) :
    (logNProgram.compute D s v).2.2 = logNAct D (logNStep D v).2 := by
  rcases ho : (logNStep D v).2 with _ | q
  · unfold logNStep at ho
    simp only [logNProgram, logNAct]
    split
    · rename_i heq
      exact absurd (ho.symm.trans heq) (by simp)
    · rfl
  · unfold logNStep at ho
    simp only [logNProgram, logNAct]
    split
    · rename_i q' heq
      cases Option.some.inj (ho.symm.trans heq)
      rfl
    · rename_i heq
      exact absurd (ho.symm.trans heq) (by simp)

/-- The register `logNProgram` computes on a uniform view. -/
theorem logN_compute_reg (D : ℕ) (s : Fin logNProgram.states)
    (v : GraphUniformView (logNProgram.Mem D) (Fin D) ℕ ℕ) :
    (logNProgram.compute D s v).2.1.reg = (logNStep D v).1.enc := by
  simp only [logNProgram, logNStep]

/-- The Compute of the program a team runs. -/
theorem logN_run_compute (k D : ℕ) (s : Fin (logNProgram.runProgram k).states)
    (v : AgentSnap (Fin (logNProgram.runProgram k).agents) ((logNProgram.runProgram k).Mem D)
      (Fin D) ℕ ℕ) :
    (logNProgram.runProgram k).compute D s v = logNProgram.compute D s (collapseView v) := rfl

/-- The node an agent at `x` reaches with the port choice `o`. -/
def logNPosNext (w : GraphAgentInstance) (x : Fin w.n) (o : Option ℕ) : Fin w.n :=
  match o with
  | some q => if h : q < w.D then (maskG w.G).nbr x ⟨q, h⟩ else x
  | none => x

/-- **The move matches the port choice.** The engine move of an agent at node `x` taking the action `logNAct w.D o` is `logNPosNext w x o`: a port choice `some q` with `q < w.D` moves to the neighbour `(maskG w.G).nbr x q`, while `none` or a port out of range stays at `x`. Used in `logN_engine_step`. -/
theorem logN_move_act (w : GraphAgentInstance) (x : Fin w.n) (o : Option ℕ) :
    (match logNAct w.D o with
      | AgentAct.leave q => (maskG w.G).nbr x q
      | _ => x) = logNPosNext w x o := by
  rcases o with _ | q
  · rfl
  · by_cases hq : q < w.D
    · simp [hq, logNAct, logNPosNext]
    · simp [hq, logNAct, logNPosNext]

/-- The uniform view of agent `i` in round `t` of an engine run. -/
noncomputable def logNView (w : GraphAgentInstance)
    (e : RelaxedExecution (graphAgentSystem w (logNProgram.runProgram w.team))
      ((logNProgram.runProgram w.team).toAlgorithm w))
    (t : ℕ) (i : Fin (logNProgram.runProgram w.team).agents) :
    GraphUniformView (logNProgram.Mem w.D) (Fin w.D) ℕ ℕ :=
  collapseView ((graphAgentSystem w (logNProgram.runProgram w.team)).look (e.adv t)
    (fun j => (e.conf t j).1) i)

/-- The output of `step` for agent `i` in round `t` of an engine run. -/
noncomputable def logNOut (w : GraphAgentInstance)
    (e : RelaxedExecution (graphAgentSystem w (logNProgram.runProgram w.team))
      ((logNProgram.runProgram w.team).toAlgorithm w))
    (t : ℕ) (i : Fin (logNProgram.runProgram w.team).agents) : Rec × Option ℕ :=
  logNStep w.D (logNView w e t i)

/-- **One engine round** of an active agent that follows the program. -/
theorem logN_engine_step (w : GraphAgentInstance)
    (e : RelaxedExecution (graphAgentSystem w (logNProgram.runProgram w.team))
      ((logNProgram.runProgram w.team).toAlgorithm w))
    (t : ℕ) (i : Fin (logNProgram.runProgram w.team).agents) (hf : e.FollowsStep t i)
    (ha : i ∈ e.sched t) :
    (e.conf (t + 1) i).1.1 = logNPosNext w (e.conf t i).1.1 (logNOut w e t i).2 ∧
      Rec.dec (e.conf (t + 1) i).1.2.reg = (logNOut w e t i).1 ∧
      (e.conf (t + 1) i).1.2.label = (e.conf t i).1.2.label := by
  unfold RelaxedExecution.FollowsStep at hf
  rw [hf, Common.step]
  simp only [ha, ↓reduceIte, GraphAgentProgram.toAlgorithm, GraphAgentProgram.computeFixed,
    logN_sys_move]
  erw [logN_run_compute w.team w.D]
  erw [logN_compute_act, logN_compute_reg, Rec.dec_enc]
  refine ⟨?_, rfl, rfl⟩
  exact logN_move_act w _ _

/-- **The induction**: position, decoded register and label of every agent agree with the
abstract run in every round. -/
theorem logN_engine_inv (w : GraphAgentInstance)
    (hw : (partsOf axes_tree_rooted familyGoal).instanceOk axes_tree_rooted w)
    (h : (logNProgram.runProgram w.team).agents = w.team)
    (e : RelaxedExecution (graphAgentSystem w (logNProgram.runProgram w.team))
      ((logNProgram.runProgram w.team).toAlgorithm w))
    (htime : (partsOf axes_tree_rooted familyGoal).timing.predicate e.sched)
    (h0 : e.conf 0 = (partsOf axes_tree_rooted familyGoal).initialConf w
      (logNProgram.runProgram w.team) h)
    (hok : (partsOf axes_tree_rooted familyGoal).execOk axes_tree_rooted w h e)
    (t : ℕ) (i : Fin (logNProgram.runProgram w.team).agents) :
    (e.conf t i).1.1 = (absRun (maskInst w) (w.start ⟨0, w.hteam⟩) t (Fin.cast h i)).1 ∧
      Rec.dec (e.conf t i).1.2.reg = (absRun (maskInst w) (w.start ⟨0, w.hteam⟩) t (Fin.cast h i)).2 ∧
      (e.conf t i).1.2.label = some (w.labels (Fin.cast h i)) := by
  have hnf : NoFaults e := execOk_noFaults rfl hok
  induction t generalizing i with
  | zero =>
    have h0i := congrFun h0 i
    simp [Parts.initialConf, partsOf] at h0i
    rw [h0i]
    have hr : (initialOf axes_tree_rooted.initial).ok w.start := hw.2.2.2.2.1
    refine ⟨hr _ _, ?_, ?_⟩
    · rfl
    · simp [idsOf, axes_tree_rooted, Assumptions.Model.Ids.Unique.meaning]
  | succ t ih =>
    have ha : i ∈ e.sched t := by rw [show e.sched t = Set.univ from htime t]; trivial
    obtain ⟨hp, hr, hl⟩ := logN_engine_step w e t i (hnf t i) ha
    obtain ⟨hp0, hr0, hl0⟩ := ih i
    have hO : (logNView w e t i).others.map (fun m => (lab m.label, Rec.dec m.reg)) =
        absObs (maskInst w) (absRun (maskInst w) (w.start ⟨0, w.hteam⟩) t) (Fin.cast h i) := by
      classical
      unfold logNView collapseView
      dsimp only
      rw [Multiset.filterMap_map]
      erw [logN_filterMap_eq _ (fun a => a ≠ i ∧ (e.conf t a).1.1 = (e.conf t i).1.1)
        (fun a => (e.conf t a).1.2)]
      · erw [Multiset.map_map]
        unfold absObs
        rw [← logN_reindex (finCongr h), Finset.filter_val]
        have hfun : ((fun m : (logNProgram.runProgram w.team).Mem w.D =>
            (lab m.label, Rec.dec m.reg)) ∘ fun a => (e.conf t a).1.2) =
            fun a => (w.labels ((finCongr h) a),
              (absRun (maskInst w) (w.start ⟨0, w.hteam⟩) t ((finCongr h) a)).2) := by
          funext a
          simp only [Function.comp, finCongr_apply]
          rw [(ih a).2.2, (ih a).2.1]
          rfl
        erw [hfun]
        congr 1
        apply Multiset.filter_congr
        intro a _
        rw [(ih a).1, hp0, finCongr_apply]
        exact and_congr (not_congr (Fin.cast_inj h).symm) Iff.rfl
      · intro a ha
        exact (logN_look_others_some w _ (e.adv t) (fun j => (e.conf t j).1) i a _).2
          ⟨ha.1, ha.2, rfl⟩
      · intro a ha
        simp only [Function.comp, id]
        rcases hx : ((graphAgentSystem w (logNProgram.runProgram w.team)).look (e.adv t)
          (fun j => (e.conf t j).1) i).others a with _ | m
        · rfl
        · obtain ⟨h1, h2, -⟩ := (logN_look_others_some w _ _ _ i a m).1 hx
          exact absurd ⟨h1, h2⟩ ha
    have hout : logNOut w e t i = step (w.G.degree (absRun (maskInst w) (w.start ⟨0, w.hteam⟩) t (Fin.cast h i)).1)
        (fun q => if hq : q < w.D then
          ((maskG w.G).rev (absRun (maskInst w) (w.start ⟨0, w.hteam⟩) t (Fin.cast h i)).1 ⟨q, hq⟩).val else 0)
        (w.labels (Fin.cast h i)) (absRun (maskInst w) (w.start ⟨0, w.hteam⟩) t (Fin.cast h i)).2
        (absObs (maskInst w) (absRun (maskInst w) (w.start ⟨0, w.hteam⟩) t) (Fin.cast h i)) := by
      unfold logNOut logNStep
      rw [hO]
      change step (w.G.degree (e.conf t i).1.1)
        (fun q => if hq : q < w.D then ((maskG w.G).rev (e.conf t i).1.1 ⟨q, hq⟩).val else 0)
        (lab (e.conf t i).1.2.label) (Rec.dec (e.conf t i).1.2.reg) _ = _
      rw [hp0, hr0, hl0]
      rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [hp, hp0, hout]
      rfl
    · rw [hr, hout]
      rfl
    · rw [hl, hl0]

/-- **Simulation**: in every admitted run of `logNProgram` over `model_tree_rooted` (synchronous,
fault-free, rooted start), every agent is in every round where the abstract run puts it. -/
theorem engine_pos_eq (w : GraphAgentInstance)
    (hw : (partsOf axes_tree_rooted familyGoal).instanceOk axes_tree_rooted w)
    (h : (logNProgram.runProgram w.team).agents = w.team)
    (e : RelaxedExecution (graphAgentSystem w (logNProgram.runProgram w.team))
      ((logNProgram.runProgram w.team).toAlgorithm w))
    (htime : (partsOf axes_tree_rooted familyGoal).timing.predicate e.sched)
    (h0 : e.conf 0 = (partsOf axes_tree_rooted familyGoal).initialConf w
      (logNProgram.runProgram w.team) h)
    (hok : (partsOf axes_tree_rooted familyGoal).execOk axes_tree_rooted w h e)
    (t : ℕ) (i : Fin (logNProgram.runProgram w.team).agents) :
    (e.conf t i).1.1 = (absRun (maskInst w) (w.start ⟨0, w.hteam⟩) t (Fin.cast h i)).1 := by
  exact (logN_engine_inv w hw h e htime h0 hok t i).1

end MobilityMatters.Survey.Dispersion.TreeRootedLogN
