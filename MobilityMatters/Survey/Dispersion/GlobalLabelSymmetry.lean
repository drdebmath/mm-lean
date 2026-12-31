module

public import MobilityMatters.Survey.Dispersion.Models.Global
public import MobilityMatters.Assemble.GraphAgents.Execution
public import MobilityMatters.Survey.Dispersion.Shared.Helpers17

@[expose] public section

/-!
# Label symmetry for global dispersion
Kshemkalyani2022GlobalJ, Theorem 2.3, PDF p.5 → sym_run, not_labelBlind.
Status: PROVED (hub targeted build and standard-axiom audit passed). The deterministic global program has counted identifiers;
co-located agents of a label-blind program remain together.
The ring witnesses have anonymous nodes, unique labels and no faults.
-/

namespace MobilityMatters.Survey.Dispersion.GlobalLabelSymmetry

open MobilityMatters.Common MobilityMatters.Formalization
open MobilityMatters.Graphs MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.Dispersion.Models
open Fin.CommRing

-- `others_swap`, `eview`, `eview_eq`, `mv`, `round_parts`, `sym_round`, `sym_run`:
-- one copy in `Dispersion/Shared/Helpers17.lean` (namespace `LabelSymmetry`, task 4637).
open MobilityMatters.Survey.Dispersion.LabelSymmetry

/-- The ring of `m + 3` nodes: port `0` leads to the successor, port `1` to the
predecessor. -/
def ringPG (m : ℕ) : PortGraph (Fin (m + 3)) 2 where
  degree := fun _ => 2
  degree_le := fun _ => le_rfl
  nbr := fun v q => if q.val = 0 then v + 1 else v - 1
  nbr_inj := by
    intro v p q _ _ hpq
    have h2 : (2 : Fin (m + 3)) ≠ 0 := by
      intro h
      have := congrArg Fin.val h
      simp at this
      rw [Nat.mod_eq_of_lt (by omega : 2 < m + 3)] at this
      exact absurd this (by decide)
    fin_cases p <;> fin_cases q
    · exact absurd rfl hpq
    · simp only [↓reduceIte, one_ne_zero]
      intro h
      apply h2
      have : v + 1 - (v - 1) = 0 := by rw [h]; ring
      rw [← this]; ring
    · simp only [one_ne_zero, ↓reduceIte]
      intro h
      apply h2
      have : v + 1 - (v - 1) = 0 := by rw [h]; ring
      rw [← this]; ring
    · exact absurd rfl hpq
  rev := fun _ q => if q.val = 0 then 1 else 0
  rev_valid := by intro v q _; split <;> decide
  rev_spec := by
    intro v q _
    fin_cases q <;> simp

/-- The ring instance: `k ≤ m + 3` agents, all on node `0`, with labels `0, …, k-1`. -/
def ringInst (m k : ℕ) (hk : 1 ≤ k) : GraphAgentInstance where
  n := m + 3
  D := 2
  G := ringPG m
  H := SimpleGraph.cycleGraph (m + 3)
  hAdj := inferInstance
  compat := by
    intro v w
    rw [SimpleGraph.cycleGraph_adj]
    constructor
    · rintro (h | h)
      · refine ⟨1, (by change ((1 : Fin 2) : ℕ) < 2; decide), ?_⟩
        change (if (1 : Fin 2).val = 0 then v + 1 else v - 1) = w
        simp only [Fin.isValue, Fin.val_one, one_ne_zero, ↓reduceIte]
        rw [← h]; ring
      · refine ⟨0, (by change ((0 : Fin 2) : ℕ) < 2; decide), ?_⟩
        change (if (0 : Fin 2).val = 0 then v + 1 else v - 1) = w
        simp only [Fin.isValue, Fin.val_zero, ↓reduceIte]
        rw [← h]; ring
    · rintro ⟨q, _, hq⟩
      change (if q.val = 0 then v + 1 else v - 1) = w at hq
      split at hq
      · right; rw [← hq]; ring
      · left; rw [← hq]; ring
  team := k
  hteam := hk
  start := fun _ => 0
  labels := fun i => i.val
  blackHole := 0
  goodCount := k
  hgoodCount := le_rfl
  weights := fun _ => 0
  treasure := 0


/-- Every ring in the unbounded family is admitted by the global model. -/
theorem ring_ok (m k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ m + 3) :
    parts_global.instanceOk axes_global (ringInst m k hk) := by
  have hconn : (SimpleGraph.cycleGraph (m + 3)).Connected :=
    SimpleGraph.cycleGraph_connected (n := m + 2)
  refine ⟨⟨hk, hkn⟩, ?_, ?_, ⟨hk, le_rfl, fun _ => rfl⟩,
    trivial, hconn, ?_, ?_, hk, ?_, rfl, ?_⟩
  · intro a b hab
    exact Fin.val_injective hab
  · intro i
    exact i.isLt
  · intro _; exact hconn
  · intro _ u v huv; exact huv.symm
  · change Countable (Fin (m + 3))
    infer_instance
  · exact LabelSpaceOk.of_zero _ _ rfl

/-- With every agent on one node, the global view is the co-located one (hub task 362). -/
theorem look_viewAs_of_coLocated {w : GraphAgentInstance} {p : GraphAgentProgram} (b : Bool)
    (env : (graphAgentSystem w p).Adv)
    (c : Fin p.agents → (graphAgentSystem w p).Pos × (graphAgentSystem w p).Light)
    (i : Fin p.agents) (hco : ∀ a, (c a).1 = (c i).1) :
    (graphAgentSystemG b w p).look env c i = (graphAgentSystem w p).look env c i := by
  cases b
  · rfl
  · show AgentSnap.mk _ _ _ _ _ _ _ _ = AgentSnap.mk _ _ _ _ _ _ _ _
    congr 1
    funext a
    simp only [Bool.cond_true]
    by_cases ha : a = i
    · rw [if_pos ha, if_pos ha]
    · rw [if_neg ha, if_neg ha]; exact (if_pos (hco a)).symm

/-- With every agent on one node, a round of the global view is a round of the system. -/
theorem step_viewAs_of_coLocated {w : GraphAgentInstance} {p : GraphAgentProgram} (b : Bool)
    (A : Set (Fin p.agents)) (env : (graphAgentSystem w p).Adv)
    (c : Common.Configuration (graphAgentSystem w p) p.stateType)
    (hco : ∀ a a', (c a).1.1 = (c a').1.1) :
    Common.step (graphAgentSystemG b w p) (p.toAlgorithmG w b) A env c =
      Common.step (graphAgentSystem w p) (p.toAlgorithm w) A env c := by
  funext i
  by_cases hi : i ∈ A
  · unfold Common.step
    simp only [hi, ite_true]
    rw [look_viewAs_of_coLocated b env (fun j => (c j).1) i (fun a => hco a i)]
    rfl
  · exact (Common.step_inactive _ _ _ _ _ hi).trans (Common.step_inactive _ _ _ _ _ hi).symm
/-- The full synchronous execution satisfies all global execution guards, when its agents stay
on one node (hub task 362: global communication, whose view is then the co-located one). -/
theorem full_admitted {a : GraphAgentAlgorithm} {w : GraphAgentInstance}
    (h : a.program.agents = w.team)
    (hco : ∀ t i j, ((graphAgentExecution w a.program
      (parts_global.initialConf w a.program h)).toRelaxed.conf t i).1.1 =
      ((graphAgentExecution w a.program
        (parts_global.initialConf w a.program h)).toRelaxed.conf t j).1.1) :
    let e := (graphAgentExecution w a.program
      (parts_global.initialConf w a.program h)).toRelaxed
    parts_global.timing.predicate e.sched ∧
      e.conf 0 = parts_global.initialConf w a.program h ∧
      parts_global.execOk axes_global w h e := by
  intro e
  have hnf : Common.NoFaults (e.viewAs true) := by
    intro t i
    have hl : e.FollowsStep t i := Execution.noFaults _ t i
    show e.conf (t + 1) i = Common.step (graphAgentSystemG true w a.program)
      (a.program.toAlgorithmG w true) (e.sched t) (e.adv t) (e.conf t) i
    rw [step_viewAs_of_coLocated true _ _ _ (hco t)]
    exact hl
  refine ⟨?_, rfl, ?_⟩
  · intro t; rfl
  · refine ⟨hnf, ?_, ?_, ?_⟩
    · intro _ t v; rfl
    · intro _; rfl
    · intro hb; cases hb

/-- A global solver must read labels. -/
theorem not_labelBlind (u : model_global.Algo)
    (hsol : ∀ w, model_global.admits u w → model_global.Solves u w) :
    ¬ u.1.LabelBlind := by
  classical
  intro hb
  let w := ringInst 0 2 (by norm_num)
  have hadm : model_global.admits u w := by
    exact ⟨rfl, ring_ok 0 2 (by norm_num) (by norm_num)⟩
  have hS := hsol w hadm
  let alg : GraphAgentAlgorithm := u.1.runAlgorithm w.team
  have h : alg.program.agents = w.team := rfl
  change parts_global.graphTask axes_global alg w
    (fun e => parts_global.read alg w e) at hS
  let E := (graphAgentExecution w alg.program
    (parts_global.initialConf w alg.program h)).toRelaxed
  have hco := sym_run (w := w) (k := w.team) hb
    (parts_global.initialConf w alg.program h) (fun i j => ⟨rfl, rfl, rfl⟩)
  have hadmE := full_admitted (a := alg) h hco
  have hread := hS.2.2.2.2 h E hadmE.1 hadmE.2.1 hadmE.2.2
  change GoodDisperses (goodTeam (a := alg) (w := w)) (trajectory E) at hread
  obtain ⟨T, hdT, _⟩ := hread
  have h2 : alg.program.agents = 2 := rfl
  have hgood : ∀ a : Fin alg.program.agents, a ∈ goodTeam (a := alg) (w := w) := by
    intro a
    simp [goodTeam, goodTeamOf, w, ringInst]
    have := a.isLt
    omega
  let i0 : Fin alg.program.agents := ⟨0, by omega⟩
  let i1 : Fin alg.program.agents := ⟨1, by omega⟩
  have hsym := sym_run (w := w) (k := w.team) hb
    (parts_global.initialConf w alg.program h)
    (fun i j => ⟨rfl, rfl, rfl⟩) T i0 i1
  have hne : i0 ≠ i1 := fun he => by
    have := congrArg Fin.val he
    simp [i0, i1] at this
  exact hdT i0 i1 (hgood _) (hgood _) hne hsym

end MobilityMatters.Survey.Dispersion.GlobalLabelSymmetry
