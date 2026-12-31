module

public import MobilityMatters.Assemble.GraphAgents.ComposeFacts
public import MobilityMatters.Techniques.GraphInstances.RingInstance
public import MobilityMatters.Survey.GatheringGraphs.Models.Common
public import MobilityMatters.Survey.GatheringGraphs.Models.WeakByzantine

@[expose] public section

/-!
# A lone agent on an oriented ring, and why no program gathers with termination on every admitted instance

Shared lemmas of the family `gathering-graphs` (hub task #6086), moved verbatim out of
`Survey/GatheringGraphs/HiroseImpossibility.lean` (names and namespace kept), so that the rows of
the variants `weak-byzantine` and `byzantine` use them without importing each other's proof file.

* `soloSeq`, `soloDisp`: the run of an agent that is alone on its node in every round of an
  oriented ring; it does not depend on the size of the ring.
* `solo_eventually_still`: a program that gathers with termination on the ring of three nodes,
  with one good agent and one weakly Byzantine agent that keeps away from it, makes the good
  agent stop.
* `apart`: two good agents that start far apart on a large ring stop before they meet.
* `no_program_gathers`: so no program gathers with termination on every admitted instance.

| source | Lean name | status |
|---|---|---|
| [Hirose2025SelfStabilizing], Theorem 3.1, Cases 1 and 2 | `no_program_gathers` | PROVED, over the parts of `model_weak_byzantine`; the row itself is in `HiroseImpossibility.lean` |
-/

set_option linter.unusedVariables false

namespace MobilityMatters.Survey.GatheringGraphs.HiroseImpossibility

open Classical
open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.GatheringGraphs.Models
open MobilityMatters.Survey.Dispersion.RingTimeLower (ringPG ringInst)
open Fin.CommRing

/-! ## The solo run of an agent on an oriented ring -/

section solo

variable (u : GraphUniformProgram)

/-- The light of an agent when the degree bound is `2`. -/
abbrev L2 := u.Mem 2

/-- The arrival ports of every node of the oriented ring. -/
def ringArrival : Fin 2 → Fin 2 := fun q => if q.val = 0 then 1 else 0

/-- The **view of a lone agent** on an oriented ring: degree two, the ring's arrival ports, its
own light, nobody else, an empty whiteboard, one agent on the node. -/
noncomputable def soloView (m : L2 u) : GraphUniformView (L2 u) (Fin 2) ℕ ℕ where
  entry := m.mem.entry
  degree := 2
  arrival := ringArrival
  own := m
  others := 0
  board := 0
  extra := 1

/-- One round of a lone agent: its new state, its new light (the label is read-only) and its
action. -/
noncomputable def soloNext (x : Fin u.states × L2 u) : Fin u.states × L2 u × AgentAct (Fin 2) :=
  ((u.compute 2 x.1 (soloView u x.2)).1,
    { (u.compute 2 x.1 (soloView u x.2)).2.1 with label := x.2.label },
    (u.compute 2 x.1 (soloView u x.2)).2.2)

/-- The **solo run**: the state and the light of a lone agent, round by round. -/
noncomputable def soloSeq (m0 : L2 u) : ℕ → Fin u.states × L2 u
  | 0 => (u.init, m0)
  | t + 1 => ((soloNext u (soloSeq m0 t)).1, (soloNext u (soloSeq m0 t)).2.1)

/-- The displacement of one action along the oriented ring: port `0` is `+1`, port `1` is `-1`. -/
def actDisp : AgentAct (Fin 2) → ℤ
  | .stay => 0
  | .leave p => if p.val = 0 then 1 else -1
  | .terminate => 0

/-- The action of the lone agent in round `t`. -/
noncomputable def soloAct (m0 : L2 u) (t : ℕ) : AgentAct (Fin 2) := (soloNext u (soloSeq u m0 t)).2.2

/-- The **displacement** of the lone agent after `t` rounds. -/
noncomputable def soloDisp (m0 : L2 u) : ℕ → ℤ
  | 0 => 0
  | t + 1 => soloDisp m0 t + actDisp (soloAct u m0 t)

/-- The initial light of an agent labelled `ℓ`. -/
def light0 (ℓ : ℕ) : L2 u := ⟨(u.initLight 2).mem, some ℓ, (u.initLight 2).reg⟩

/-- Every action on the oriented ring displaces the agent by at most one node: `stay` and `terminate` displace it by `0`, and `leave p` displaces it by `+1` for port `0` and by `-1` otherwise. -/
theorem actDisp_abs_le (a : AgentAct (Fin 2)) : |actDisp a| ≤ 1 := by
  cases a with
  | stay => simp [actDisp]
  | leave p => simp only [actDisp]; split_ifs <;> simp
  | terminate => simp [actDisp]

/-- The solo run preserves the label of its initial light `m0`: at every round `t`, the light `(soloSeq u m0 t).2` has the same `label` as `m0`, since `soloNext` only replaces the light while keeping its label. -/
theorem soloSeq_label (m0 : L2 u) (t : ℕ) : (soloSeq u m0 t).2.label = m0.label := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [soloSeq, soloNext]; exact ih

/-- The displacement of the solo run from the initial light `m0` after `t` rounds never exceeds `t` in absolute value: each of the `t` rounds contributes an action whose displacement has absolute value at most `1` by `actDisp_abs_le`. -/
theorem soloDisp_abs_le (m0 : L2 u) (t : ℕ) : |soloDisp u m0 t| ≤ t := by
  induction t with
  | zero => simp [soloDisp]
  | succ t ih =>
    simp only [soloDisp]
    have := actDisp_abs_le (soloAct u m0 t)
    calc |soloDisp u m0 t + actDisp (soloAct u m0 t)|
        ≤ |soloDisp u m0 t| + |actDisp (soloAct u m0 t)| := abs_add_le _ _
      _ ≤ t + 1 := by linarith
      _ = ((t + 1 : ℕ) : ℤ) := by push_cast; ring

/-- **A solo run that stops by round `T` stays within `T` of its start.** -/
theorem solo_bounded (m0 : L2 u) (T : ℕ) (hT : ∀ t ≥ T, soloDisp u m0 t = soloDisp u m0 T)
    (t : ℕ) : |soloDisp u m0 t| ≤ T := by
  rcases le_total t T with h | h
  · exact (soloDisp_abs_le u m0 t).trans (by exact_mod_cast h)
  · rw [hT t h]; exact soloDisp_abs_le u m0 T

end solo

/-! ## The ring instances -/

section ring

variable {m : ℕ}

/-- A move on the oriented ring of `m + 3` nodes. -/
theorem ring_move (x : Fin (m + 3)) (a : AgentAct (Fin 2)) :
    (match a with
      | .stay => x
      | .leave p => (ringPG m).nbr x p
      | .terminate => x) = x + ((actDisp a : ℤ) : Fin (m + 3)) := by
  cases a with
  | stay => simp [actDisp]
  | leave p =>
    simp only [ringPG, actDisp]
    split_ifs <;> simp [sub_eq_add_neg]
  | terminate => simp [actDisp]

/-- The ring of `m + 3` nodes with a team of two: starts `s`, labels `lab`, `g` good agents. -/
def ringW (m : ℕ) (s : Fin 2 → Fin (m + 3)) (lab : Fin 2 → ℕ) (g : ℕ) (hg : g ≤ 2) :
    GraphAgentInstance where
  n := m + 3
  D := 2
  G := ringPG m
  H := SimpleGraph.cycleGraph (m + 3)
  hAdj := inferInstance
  compat := (ringInst m 1 le_rfl).compat
  team := 2
  hteam := by norm_num
  start := s
  labels := lab
  blackHole := 0
  goodCount := g
  hgoodCount := hg
  weights := fun _ => 0
  treasure := 0

/-- The ring instances are **admitted** by the model of the variant "Weakly Byzantine agents":
two agents with distinct labels `< 2` on distinct nodes of a ring, and one or two good agents. -/
theorem ringW_ok (m : ℕ) (s : Fin 2 → Fin (m + 3)) (lab : Fin 2 → ℕ) (g : ℕ) (hg : g ≤ 2)
    (hs : Function.Injective s) (hl : Function.Injective lab) (hl2 : ∀ i, lab i < 2)
    (hg1 : 1 ≤ g) : (partsOf axes_weak_byzantine familyGoal).instanceOk axes_weak_byzantine (ringW m s lab g hg) := by
  have hconn : (SimpleGraph.cycleGraph (m + 3)).Connected :=
    SimpleGraph.cycleGraph_connected (n := m + 2)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, partsOf_graphSize_ok _ _ _, rfl, LabelSpaceOk.of_zero _ _ rfl⟩
  · show 1 ≤ 2; norm_num
  · exact hl
  · exact hl2
  · exact ⟨hg1, hg, fun h => absurd h (by decide)⟩
  · exact hs
  · exact hconn
  · intro _; exact hconn
  · intro _ u v huv; exact huv.symm
  · show 1 ≤ 2; norm_num

end ring

/-! ## A lone agent runs its solo run -/

section engine

variable (u : GraphUniformProgram) {m : ℕ} {s : Fin 2 → Fin (m + 3)} {lab : Fin 2 → ℕ}
  {g : ℕ} {hg : g ≤ 2}

/-- The program run by the team of two. -/
noncomputable abbrev P : GraphAgentProgram := u.runProgram 2

/-- The environment of every round: empty whiteboards. -/
def env0 (w : GraphAgentInstance) : (graphAgentSystem w (P u)).Adv := ⟨fun _ => 0, ()⟩

/-- The configuration of a lone agent that has run its solo run for `t` rounds from `x`. -/
noncomputable def soloConf (x : Fin (m + 3)) (ℓ : ℕ) (t : ℕ) :
    (Fin (m + 3) × L2 u) × Fin u.states :=
  ((x + ((soloDisp u (light0 u ℓ) t : ℤ) : Fin (m + 3)), (soloSeq u (light0 u ℓ) t).2),
    (soloSeq u (light0 u ℓ) t).1)

/-- **The view of a lone agent is its solo view.** -/
theorem view_alone
    (c : Fin (P u).agents → (graphAgentSystem (ringW m s lab g hg) (P u)).Pos ×
      (graphAgentSystem (ringW m s lab g hg) (P u)).Light)
    (i : Fin (P u).agents) (halone : ∀ j, j ≠ i → (c j).1 ≠ (c i).1) :
    collapseView ((graphAgentSystem (ringW m s lab g hg) (P u)).look (env0 u _) c i)
      = soloView u (c i).2 := by
  have hothers : ∀ a, ((graphAgentSystem (ringW m s lab g hg) (P u)).look (env0 u _) c i).others a
      = none := by
    intro a
    unfold graphAgentSystem labelledAgentSystem
    dsimp only
    split_ifs with h1 h2
    · rfl
    · exact absurd h2 (halone a h1)
    · rfl
  unfold collapseView soloView
  congr 1
  · -- the arrival ports: every port of the ring is valid (degree `2`, `D = 2`)
    funext q
    exact (ite_eq_left (show q.val < 2 from q.isLt)).trans rfl
  · -- the co-located agents: none
    apply Multiset.eq_zero_of_forall_notMem
    intro x hx
    simp only [Multiset.mem_filterMap, Multiset.mem_map, Finset.mem_val, Finset.mem_univ,
      true_and, id] at hx
    obtain ⟨y, ⟨a, ha⟩, hy⟩ := hx
    rw [hothers a] at ha
    subst ha
    simp at hy
  · -- the number of agents on the node: one
    unfold graphAgentSystem labelledAgentSystem
    dsimp only
    rw [Finset.card_eq_one]
    refine ⟨i, ?_⟩
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h; by_contra ha; exact halone a ha h
    · rintro rfl; rfl

/-- A configuration of the team of two on a ring instance, as a plain function. -/
abbrev RConf (m : ℕ) (s : Fin 2 → Fin (m + 3)) (lab : Fin 2 → ℕ) (g : ℕ) (hg : g ≤ 2) :=
  Fin (P u).agents → ((graphAgentSystem (ringW m s lab g hg) (P u)).Pos ×
    (graphAgentSystem (ringW m s lab g hg) (P u)).Light) × (P u).stateType

/-- One synchronous round of an agent, with its uniform view named. -/
theorem step_eq_of (c : RConf u m s lab g hg) (i : Fin (P u).agents)
    (V : GraphUniformView (L2 u) (Fin 2) ℕ ℕ)
    (hV : collapseView ((graphAgentSystem (ringW m s lab g hg) (P u)).look (env0 u _)
      (fun j => (c j).1) i) = V) :
    Common.step (graphAgentSystem (ringW m s lab g hg) (P u))
      ((P u).toAlgorithm (ringW m s lab g hg)) Set.univ (env0 u _) c i =
      (((graphAgentSystem (ringW m s lab g hg) (P u)).move (env0 u _) (fun j => (c j).1) i
          (u.compute 2 (c i).2 V).2.2,
        ({ (u.compute 2 (c i).2 V).2.1 with label := (c i).1.2.label } : L2 u)),
        (u.compute 2 (c i).2 V).1) := by
  subst hV
  simp only [Common.step, Set.mem_univ, ite_true]
  rfl

/-- A move of the engine on the ring instance. -/
theorem move_eq (cfg : Fin (P u).agents → (graphAgentSystem (ringW m s lab g hg) (P u)).Pos ×
      (graphAgentSystem (ringW m s lab g hg) (P u)).Light) (i : Fin (P u).agents)
    (a : AgentAct (Fin 2)) :
    (graphAgentSystem (ringW m s lab g hg) (P u)).move (env0 u _) cfg i a =
      (match a with
        | .stay => (cfg i).1
        | .leave p => (ringPG m).nbr (cfg i).1 p
        | .terminate => (cfg i).1) := by
  cases a with
  | leave p => exact ite_eq_left (show p.val < 2 from p.isLt)
  | _ => rfl

/-- **One round of a lone agent is one round of its solo run.** -/
theorem step_alone (c : RConf u m s lab g hg)
    (i : Fin (P u).agents) (x : Fin (m + 3)) (ℓ t : ℕ) (hci : c i = soloConf u x ℓ t)
    (halone : ∀ j, j ≠ i → (c j).1.1 ≠ (c i).1.1) :
    Common.step (graphAgentSystem (ringW m s lab g hg) (P u))
      ((P u).toAlgorithm (ringW m s lab g hg)) Set.univ (env0 u _) c i =
      soloConf u x ℓ (t + 1) := by
  rw [step_eq_of u c i _ (view_alone u (fun j => (c j).1) i halone), move_eq, hci]
  have key := ring_move (x + ((soloDisp u (light0 u ℓ) t : ℤ) : Fin (m + 3)))
    (soloAct u (light0 u ℓ) t)
  simp only [soloConf, soloSeq, soloDisp, Int.cast_add, ← add_assoc]
  rw [← key]
  rfl

end engine

/-! ## Small facts about the two agents and the ring -/

/-- The program `P u` for the uniform program `u` has a team of two agents: `(P u).agents = 2`. -/
theorem P_agents (u : GraphUniformProgram) : (P u).agents = 2 := rfl

/-- The first agent of the team of two. -/
def a0 (u : GraphUniformProgram) : Fin (P u).agents := ⟨0, (by norm_num : 0 < 2)⟩

/-- The second agent of the team of two. -/
def a1 (u : GraphUniformProgram) : Fin (P u).agents := ⟨1, (by norm_num : 1 < 2)⟩

/-- The second agent, as an agent of the algorithm. -/
def b1 (u : GraphUniformProgram) : Fin (u.runAlgorithm 2).program.agents :=
  ⟨1, (by norm_num : 1 < 2)⟩

/-- When the index type has exactly two elements (`hk : k = 2`), every `i : Fin k` has index `0` or `1`. -/
theorem fin2_cases {k : ℕ} (hk : k = 2) (i : Fin k) : i.val = 0 ∨ i.val = 1 := by
  have := i.isLt; omega

/-- Picking `a` at index `0` and `b` at every other index of `Fin 2` is injective, provided the two picked values are distinct (`hab : a ≠ b`). -/
theorem pick_injective {α : Type*} {a b : α} (hab : a ≠ b) :
    Function.Injective (fun i : Fin 2 => if i.val = 0 then a else b) := by
  intro i j h
  rcases fin2_cases rfl i with hi | hi <;> rcases fin2_cases rfl j with hj | hj <;>
    simp only [hi, hj, ite_true, one_ne_zero, ite_false] at h <;>
    first | exact Fin.ext (hi.trans hj.symm) | exact absurd h hab | exact absurd h.symm hab

/-- On a ring of `m + 3` nodes, stepping one node forward never returns to the starting node `x`: `x + 1 ≠ x`. -/
theorem add_one_ne_self {m : ℕ} (x : Fin (m + 3)) : x + 1 ≠ x := by
  intro h
  have h1 : (1 : Fin (m + 3)) = 0 := by
    have := congrArg (· - x) h
    simp at this
  have := congrArg Fin.val h1
  simp at this

/-- **A move that does not change the node is no move** (on a ring of at least three nodes). -/
theorem actDisp_eq_zero {m : ℕ} (a : AgentAct (Fin 2))
    (h : ((actDisp a : ℤ) : Fin (m + 3)) = 0) : actDisp a = 0 := by
  cases a with
  | stay => rfl
  | terminate => rfl
  | leave p =>
    simp only [actDisp] at h ⊢
    split_ifs at h ⊢ with hp
    · exfalso
      have := add_one_ne_self (0 : Fin (m + 3))
      simp only [Int.cast_one] at h
      rw [zero_add] at this
      exact this h
    · exfalso
      have := add_one_ne_self (0 : Fin (m + 3))
      simp only [Int.cast_neg, Int.cast_one, neg_eq_zero] at h
      rw [zero_add] at this
      exact this h

/-- An integer strictly between `0` and `N` is not `0` in `Fin N`. -/
theorem intCast_ne_zero {N : ℕ} [NeZero N] (z : ℤ) (h0 : 0 < z) (hN : z < N) :
    ((z : ℤ) : Fin N) ≠ 0 := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, z = k := ⟨z.toNat, (Int.toNat_of_nonneg h0.le).symm⟩
  rw [Int.cast_natCast]
  intro h
  have := congrArg Fin.val h
  rw [Fin.val_natCast, Fin.val_zero, Nat.mod_eq_of_lt (by exact_mod_cast hN)] at this
  omega

/-! ## Case 1: a lone good agent must stop -/

section case1

variable (u : GraphUniformProgram)

/-- The instance of Case 1, for the good agent labelled `ℓ`: the ring of three nodes, the good
agent (labelled `ℓ`) on node `0`, the other agent (labelled `1 - ℓ`) on node `1`, one good agent. -/
def wA (ℓ : ℕ) : GraphAgentInstance :=
  ringW 0 (fun i => if i.val = 0 then 0 else 1) (fun i => if i.val = 0 then ℓ else 1 - ℓ) 1
    (by norm_num)

/-- The Case 1 instance `wA ℓ` is admitted by the weak-Byzantine parts, when the good agent's label satisfies `hℓ : ℓ < 2`: its two starts and its two labels are distinct, its labels are `< 2`, and it has exactly one good agent. -/
theorem wA_ok (ℓ : ℕ) (hℓ : ℓ < 2) : (partsOf axes_weak_byzantine familyGoal).instanceOk axes_weak_byzantine (wA ℓ) := by
  refine ringW_ok _ _ _ _ _ (pick_injective (by decide)) (pick_injective (by omega)) ?_ le_rfl
  intro i; split_ifs <;> omega

/-- The node of the good agent of Case 1 in round `t`: its solo run from node `0`. -/
noncomputable def posA (ℓ t : ℕ) : Fin 3 := (soloConf u (0 : Fin (0 + 3)) ℓ t).1.1

/-- The run of Case 1: the good agent runs its solo run; the weakly Byzantine agent stands, in
every round, on the node after the good agent's, and keeps its label. -/
noncomputable def confA (ℓ : ℕ) (t : ℕ) :
    RConf u 0 (fun i => if i.val = 0 then 0 else 1) (fun i => if i.val = 0 then ℓ else 1 - ℓ) 1
      (by norm_num) :=
  fun i => if i.val = 0 then soloConf u (0 : Fin (0 + 3)) ℓ t
    else (((posA u ℓ t + 1 : Fin 3), light0 u (1 - ℓ)), u.init)

/-- The run of Case 1, as a relaxed execution. -/
noncomputable def runA (ℓ : ℕ) : GraphAgentExecution (u.runAlgorithm 2) (wA ℓ) where
  conf := confA u ℓ
  sched := fun _ => Set.univ
  adv := fun _ => env0 u _

/-- The Case 1 run `runA u ℓ` follows a step of the good agent `a0 u` in round `t`: the other agent stays on the node after the good agent's, so the good agent is alone and its next configuration is its solo step. -/
theorem runA_follows (ℓ t : ℕ) : (runA u ℓ).FollowsStep t (a0 u) := by
  show confA u ℓ (t + 1) (a0 u) = _
  refine Eq.trans ?_ (step_alone u (confA u ℓ t) (a0 u) 0 ℓ t ?_ ?_).symm
  · simp only [confA, a0]; rfl
  · simp only [confA, a0]; rfl
  · intro j hj
    have hj' : j.val ≠ 0 := fun h => hj (Fin.ext h)
    simp only [confA, a0, hj']
    exact add_one_ne_self _

/-- **The run of Case 1 is admitted**: synchronous, from the initial configuration, and with at
most one weakly Byzantine agent -- the second one, which is not good and keeps its label. -/
theorem runA_admitted (ℓ : ℕ) (h : (u.runAlgorithm 2).program.agents = (wA ℓ).team) :
    (timingOf axes_weak_byzantine.timing).predicate (runA u ℓ).sched ∧
    (runA u ℓ).conf 0 = (partsOf axes_weak_byzantine familyGoal).initialConf (wA ℓ) (u.runAlgorithm 2).program h ∧
    (partsOf axes_weak_byzantine familyGoal).execOk axes_weak_byzantine (wA ℓ) h (runA u ℓ) := by
  refine ⟨fun _ => rfl, ?_, ?_⟩
  · funext i
    have hv : (Fin.cast h i).val = i.val := rfl
    show confA u ℓ 0 i = (((if (Fin.cast h i).val = 0 then (0 : Fin 3) else 1),
      (⟨(u.initLight 2).mem, some (if (Fin.cast h i).val = 0 then ℓ else 1 - ℓ), (u.initLight 2).reg⟩ : L2 u)), u.init)
    rw [hv]
    rcases fin2_cases rfl i with hi | hi
    · have e1 : confA u ℓ 0 i = soloConf u 0 ℓ 0 := ite_eq_left hi
      rw [e1, ite_eq_left hi, ite_eq_left hi]
      rfl
    · have hi' : i.val ≠ 0 := by omega
      have e1 : confA u ℓ 0 i = (((posA u ℓ 0 + 1 : Fin 3), light0 u (1 - ℓ)), u.init) :=
        ite_eq_right hi'
      rw [e1, ite_eq_right hi', ite_eq_right hi']
      rfl
  · refine ⟨⟨({b1 u} : Set (Fin (u.runAlgorithm 2).program.agents)),
      ⟨Set.finite_singleton _, by rw [Set.ncard_singleton]; rfl⟩, ?_, ?_, ?_, ?_⟩,
      fun _ _ _ => rfl, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    · intro t i hi
      have : i = a0 u := by
        rcases fin2_cases rfl i with h0 | h1
        · exact Fin.ext h0
        · exact absurd (Fin.ext h1 : i = b1 u) hi
      subst this
      exact runA_follows u ℓ t
    · intro t i
      have hv : (Fin.cast h i).val = i.val := rfl
      show (confA u ℓ t i).1.2.label = some (if (Fin.cast h i).val = 0 then ℓ else 1 - ℓ)
      rw [hv]
      rcases fin2_cases rfl i with hi | hi
      · rw [show confA u ℓ t i = soloConf u 0 ℓ t from ite_eq_left hi, ite_eq_left hi]
        exact soloSeq_label u _ t
      · have hi' : i.val ≠ 0 := by omega
        rw [show confA u ℓ t i = (((posA u ℓ t + 1 : Fin 3), light0 u (1 - ℓ)), u.init) from
          ite_eq_right hi', ite_eq_right hi']
        rfl
    · intro i hi
      obtain rfl : i = b1 u := hi
      simp [goodTeamOf, b1, wA, ringW]
    · -- the weakly Byzantine agent walks (hub task 355): on the ring of three nodes any two
      -- distinct nodes are neighbours
      intro t i hi
      obtain rfl : i = b1 u := hi
      exact (show ∀ x y : Fin 3, y = x ∨ (SimpleGraph.cycleGraph 3).Adj x y by
        intro x y; rw [SimpleGraph.cycleGraph_adj']; revert x y; decide) _ _

/-- **Case 1: a lone good agent stops** -- its solo displacement is constant from some round on.
If a program meets the goal on the instance of Case 1, the good agent, which is alone on its
node in every round, stays on one node from some round `T` on, so its solo run makes no move
from round `T` on. -/
theorem solo_eventually_still (ℓ : ℕ)
    (hsolve : (partsOf axes_weak_byzantine familyGoal).graphTask axes_weak_byzantine (u.runAlgorithm 2) (wA ℓ)
      (fun e => (partsOf axes_weak_byzantine familyGoal).read (u.runAlgorithm 2) (wA ℓ) e)) :
    ∃ T, ∀ t ≥ T, soloDisp u (light0 u ℓ) t = soloDisp u (light0 u ℓ) T := by
  have h : (u.runAlgorithm 2).program.agents = (wA ℓ).team := rfl
  obtain ⟨hs, hi, hok⟩ := runA_admitted u ℓ h
  have hread := hsolve.2.2.2.2 h (runA u ℓ) hs hi hok
  obtain ⟨T, v, hstay, -⟩ := hread
  have hgood : a0 u ∈ goodTeamOf (p := (u.runAlgorithm 2).program) (w := wA ℓ) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, show 0 < 1 by norm_num⟩
  have hpos : ∀ t ≥ T, posA u ℓ t = posA u ℓ T := fun t ht =>
    (hstay t ht (a0 u) hgood).trans (hstay T le_rfl (a0 u) hgood).symm
  have hstep : ∀ t ≥ T, actDisp (soloAct u (light0 u ℓ) t) = 0 := by
    intro t ht
    apply actDisp_eq_zero (m := 0)
    have h1 := hpos (t + 1) (by omega)
    have h2 := hpos t ht
    simp only [posA, soloConf, soloDisp, Int.cast_add, ← add_assoc] at h1 h2
    rw [h2] at h1
    exact add_left_cancel (h1.trans (add_zero _).symm)
  refine ⟨T, fun t ht => ?_⟩
  induction t, ht using Nat.le_induction with
  | base => rfl
  | succ t ht ih => rw [soloDisp, hstep t ht, add_zero, ih]

end case1

/-! ## Case 2: two good agents far apart never meet -/

section case2

variable (u : GraphUniformProgram)

/-- The start of Case 2 on the ring of `2R + 3` nodes: node `0` and node `R + 1`. -/
noncomputable def sB (R : ℕ) : Fin 2 → Fin (2 * R + 3) :=
  fun i => if i.val = 0 then 0 else ((R + 1 : ℕ) : Fin (2 * R + 3))

/-- The labels of Case 2: `0` and `1`. -/
def labB : Fin 2 → ℕ := fun i => if i.val = 0 then 0 else 1

/-- The instance of Case 2: the ring of `2R + 3` nodes, the agents labelled `0` and `1` on the
nodes `0` and `R + 1`, both good. -/
noncomputable def wB (R : ℕ) : GraphAgentInstance := ringW (2 * R) (sB R) labB 2 le_rfl

/-- The Case 2 starts `sB R` are distinct: node `0` and node `R + 1` on the ring of `2 * R + 3` nodes. -/
theorem sB_injective (R : ℕ) : Function.Injective (sB R) := by
  apply pick_injective
  intro h
  have := congrArg Fin.val h
  rw [Fin.val_zero, Fin.val_natCast, Nat.mod_eq_of_lt (by omega)] at this
  omega

/-- The Case 2 instance `wB R` is admitted by the weak-Byzantine parts: its starts `sB R` and its labels `labB` are injective, its labels are `< 2`, and it has two good agents. -/
theorem wB_ok (R : ℕ) : (partsOf axes_weak_byzantine familyGoal).instanceOk axes_weak_byzantine (wB R) :=
  ringW_ok _ _ _ _ _ (sB_injective R) (pick_injective (by decide))
    (by intro i; simp only [labB]; split_ifs <;> omega) (by norm_num)

/-- **The two solo runs never meet**, when they stay within `T₀` and `T₁` of their starts and
the starts are `R + 1 = T₀ + T₁ + 1` nodes apart on a ring of `2R + 3` nodes. -/
theorem apart (T₀ T₁ : ℕ)
    (h0 : ∀ t, |soloDisp u (light0 u 0) t| ≤ T₀) (h1 : ∀ t, |soloDisp u (light0 u 1) t| ≤ T₁)
    (t : ℕ) :
    (soloConf u (0 : Fin (2 * (T₀ + T₁) + 3)) 0 t).1.1 ≠
      (soloConf u (((T₀ + T₁ + 1 : ℕ) : Fin (2 * (T₀ + T₁) + 3))) 1 t).1.1 := by
  simp only [soloConf, zero_add]
  intro h
  have key : ((((T₀ + T₁ + 1 : ℕ) : ℤ) + soloDisp u (light0 u 1) t - soloDisp u (light0 u 0) t : ℤ) :
      Fin (2 * (T₀ + T₁) + 3)) = 0 := by
    rw [Int.cast_sub, Int.cast_add, Int.cast_natCast]
    exact sub_eq_zero.mpr h.symm
  have a0' := abs_le.mp (h0 t)
  have a1' := abs_le.mp (h1 t)
  exact intCast_ne_zero _ (by push_cast; linarith) (by push_cast; linarith) key

/-- The run of Case 2: both agents run their solo runs. -/
noncomputable def confB (R : ℕ) (t : ℕ) : RConf u (2 * R) (sB R) labB 2 le_rfl :=
  fun i => if i.val = 0 then soloConf u (0 : Fin (2 * R + 3)) 0 t
    else soloConf u (((R + 1 : ℕ) : Fin (2 * R + 3))) 1 t

/-- The run of Case 2, as a relaxed execution. -/
noncomputable def runB (R : ℕ) : GraphAgentExecution (u.runAlgorithm 2) (wB R) where
  conf := confB u R
  sched := fun _ => Set.univ
  adv := fun _ => env0 u _

end case2

/-! ## The impossibility -/

/-- **No program gathers weakly Byzantine agents with termination on every admitted instance**
([Hirose2025SelfStabilizing], Theorem 3.1), in the generated model of the variant: Case 1 forces
each lone good agent to stop within a bounded excursion, and Case 2 places two good agents far
enough apart that they never meet. -/
theorem no_program_gathers (u : GraphUniformProgram)
    (hall : ∀ w, (partsOf axes_weak_byzantine familyGoal).instanceOk axes_weak_byzantine w →
      (partsOf axes_weak_byzantine familyGoal).graphTask axes_weak_byzantine (u.runAlgorithm w.team) w
        (fun e => (partsOf axes_weak_byzantine familyGoal).read (u.runAlgorithm w.team) w e)) :
    False := by
  obtain ⟨T₀, hT₀⟩ := solo_eventually_still u 0 (hall _ (wA_ok 0 (by norm_num)))
  obtain ⟨T₁, hT₁⟩ := solo_eventually_still u 1 (hall _ (wA_ok 1 (by norm_num)))
  have hb0 := solo_bounded u (light0 u 0) T₀ hT₀
  have hb1 := solo_bounded u (light0 u 1) T₁ hT₁
  set R := T₀ + T₁ with hR
  have hap : ∀ t, (confB u R t (a0 u)).1.1 ≠ (confB u R t (a1 u)).1.1 := by
    intro t
    exact apart u T₀ T₁ hb0 hb1 t
  have hfollow : ∀ t i, (runB u R).FollowsStep t i := by
    intro t i
    show confB u R (t + 1) i = _
    rcases fin2_cases rfl i with hi | hi
    · have hia : i = a0 u := Fin.ext hi
      subst hia
      refine Eq.trans ?_ (step_alone u (confB u R t) (a0 u) 0 0 t ?_ ?_).symm
      · simp only [confB, a0]; rfl
      · simp only [confB, a0]; rfl
      · intro j hj
        have hja : j = a1 u := by
          rcases fin2_cases rfl j with h' | h'
          · exact absurd (Fin.ext h') hj
          · exact Fin.ext h'
        subst hja
        exact (hap t).symm
    · have hia : i = a1 u := Fin.ext hi
      subst hia
      refine Eq.trans ?_ (step_alone u (confB u R t) (a1 u) ((R + 1 : ℕ) : Fin (2 * R + 3)) 1 t
        ?_ ?_).symm
      · simp only [confB, a1, one_ne_zero]; rfl
      · simp only [confB, a1, one_ne_zero]; rfl
      · intro j hj
        have hja : j = a0 u := by
          rcases fin2_cases rfl j with h' | h'
          · exact Fin.ext h'
          · exact absurd (Fin.ext h') hj
        subst hja
        exact hap t
  have h : (u.runAlgorithm 2).program.agents = (wB R).team := rfl
  have hsolve := hall (wB R) (wB_ok R)
  have hread := hsolve.2.2.2.2 h (runB u R) (fun _ => rfl) ?_ ?_
  · obtain ⟨T, v, hstay, -⟩ := hread
    have hg0 : a0 u ∈ goodTeamOf (p := (u.runAlgorithm 2).program) (w := wB R) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, show 0 < 2 by norm_num⟩
    have hg1 : a1 u ∈ goodTeamOf (p := (u.runAlgorithm 2).program) (w := wB R) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, show 1 < 2 by norm_num⟩
    exact hap T ((hstay T le_rfl _ hg0).trans (hstay T le_rfl _ hg1).symm)
  · funext i
    have hv : (Fin.cast h i).val = i.val := rfl
    show confB u R 0 i = (((if (Fin.cast h i).val = 0 then (0 : Fin (2 * R + 3))
        else ((R + 1 : ℕ) : Fin (2 * R + 3))),
      (⟨(u.initLight 2).mem, some (if (Fin.cast h i).val = 0 then 0 else 1), (u.initLight 2).reg⟩ : L2 u)), u.init)
    rw [hv]
    rcases fin2_cases rfl i with hi | hi
    · have e1 : confB u R 0 i = soloConf u 0 0 0 := ite_eq_left hi
      rw [e1, ite_eq_left hi, ite_eq_left hi]
      simp only [soloConf, soloSeq, soloDisp, Int.cast_zero, add_zero]
      rfl
    · have hi' : i.val ≠ 0 := by omega
      have e1 : confB u R 0 i = soloConf u ((R + 1 : ℕ) : Fin (2 * R + 3)) 1 0 := ite_eq_right hi'
      rw [e1, ite_eq_right hi', ite_eq_right hi']
      simp only [soloConf, soloSeq, soloDisp, Int.cast_zero, add_zero]
      rfl
  · refine ⟨⟨∅, AtMostFaulty.empty _, fun t i _ => hfollow t i, ?_, by simp⟩,
      fun _ _ _ => rfl, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    intro t i
    have hv : (Fin.cast h i).val = i.val := rfl
    show (confB u R t i).1.2.label = some (if (Fin.cast h i).val = 0 then 0 else 1)
    rw [hv]
    rcases fin2_cases rfl i with hi | hi
    · rw [show confB u R t i = soloConf u 0 0 t from ite_eq_left hi, ite_eq_left hi]
      exact soloSeq_label u _ t
    · have hi' : i.val ≠ 0 := by omega
      rw [show confB u R t i = soloConf u ((R + 1 : ℕ) : Fin (2 * R + 3)) 1 t from ite_eq_right hi',
        ite_eq_right hi']
      exact soloSeq_label u _ t

end MobilityMatters.Survey.GatheringGraphs.HiroseImpossibility
