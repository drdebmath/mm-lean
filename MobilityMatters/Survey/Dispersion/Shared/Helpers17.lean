module

public import MobilityMatters.Assemble.GraphAgents.Execution

@[expose] public section

/-!
# Shared label-symmetry helpers for dispersion (cleanup batch 17, hub task 4637)

One copy of helper lemmas that were proved verbatim in `CountedMemoryLower`,
`CrashGridLabelSymmetry` and `GlobalLabelSymmetry` (and, for `clog_ge_log2`, in
`Rows/TreeRooted`). The argument: in the fully synchronous run of a **label-blind** uniform
program, agents that start on one node with the same state and the same light up to the label see
the same label-erased view (`eview_eq`), so they compute the same step (`sym_round`) and stay
together for ever (`sym_run`).

Imports only `Assemble.GraphAgents.Execution` (engine definitions); no proof file, no other family.
Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace MobilityMatters.Survey.Dispersion.LabelSymmetry

open MobilityMatters.Formalization MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Graphs.AgentsRound

/-- The co-located lights of two agents agree up to the labels: removing agent `i` or agent `j`
from the multiset of lights `L` gives the same multiset after erasing with `er`, when every erased
light is `ℓ` (the two are exchanged by the transposition `Equiv.swap i j`). -/
theorem others_swap {ι M : Type} [Fintype ι] [DecidableEq ι] (L : ι → M) (er : M → M) (ℓ : M)
    (hl : ∀ a, er (L a) = ℓ) (i j : ι) :
    ((Finset.univ.val.map fun a => if a = i then none else some (L a)).filterMap id).map er =
      ((Finset.univ.val.map fun a => if a = j then none else some (L a)).filterMap id).map er := by
  rw [Multiset.filterMap_map, Multiset.filterMap_map, Multiset.map_filterMap,
    Multiset.map_filterMap]
  have hE : ∀ i' : ι, (fun x => Option.map er ((id ∘ fun a => if a = i' then none else some (L a)) x))
      = fun a => if a = i' then none else some ℓ := by
    intro i'
    funext a
    simp only [Function.comp_apply, id]
    split_ifs <;> simp [hl]
  rw [hE i, hE j]
  have hσ : (fun a => if a = j then none else some ℓ) =
      (fun a => if a = i then none else some ℓ) ∘ Equiv.swap i j := by
    funext a
    simp only [Function.comp_apply, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]
  rw [hσ, ← Multiset.filterMap_map, Multiset.map_univ_val_equiv]

section sym

variable (u : GraphUniformProgram) (w : GraphAgentInstance) (k : ℕ)

/-- The view of agent `a` in the round, collapsed and with the labels erased. -/
noncomputable abbrev eview (c : GraphAgentConf w (u.runProgram k)) (a : Fin (u.runProgram k).agents) :
    GraphUniformView (u.Mem w.D) (Fin w.D) ℕ ℕ :=
  u.eraseView w.D (collapseView ((graphAgentSystem w (u.runProgram k)).look ⟨fun _ => 0, ()⟩
    (fun b => (c b).1) a))

/-- If every agent of `c` sits on the node `x` and all label-erased lights
`eraseLabelLight (c a).1.2` equal `ℓ`, then any two agents `i`, `j` have the same collapsed,
label-erased view `eview u w k c`. Used in `sym_round`. -/
theorem eview_eq (c : GraphAgentConf w (u.runProgram k)) (x : Fin w.n) (ℓ : u.Mem w.D)
    (hall : ∀ a, (c a).1.1 = x) (hl : ∀ a, eraseLabelLight (c a).1.2 = ℓ)
    (i j : Fin (u.runProgram k).agents) : eview u w k c i = eview u w k c j := by
  have hmem : ∀ a, (c a).1.2.mem = ℓ.mem := fun a => by
    have := congrArg AgentLight.mem (hl a); exact this
  simp only [eview, GraphUniformProgram.eraseView, collapseView, graphAgentSystem,
    labelledAgentSystem, hall, hmem, ite_true]
  congr 1
  · exact (hl i).trans (hl j).symm
  · exact others_swap (fun a => (c a).1.2) eraseLabelLight ℓ hl i j

/-- The node an action leads to (leaving through a port the node does not have is a stay). -/
def mv (x : Fin w.n) (a : AgentAct (Fin w.D)) : Fin w.n :=
  match a with
  | .leave q => if q.val < w.G.degree x then w.G.nbr x q else x
  | _ => x

/-- Componentwise description of one round of agent `a` in `graphAgentRound`: the new node is `mv`
of the action computed by `u.compute` from the collapsed view, the label-erased light is that of
the computed light, and the new state is the computed state. Used in `sym_round`. -/
theorem round_parts (c : GraphAgentConf w (u.runProgram k)) (a : Fin (u.runProgram k).agents) :
    (graphAgentRound w (u.runProgram k) c a).1.1 =
        mv w (c a).1.1 (u.compute w.D (c a).2 (collapseView
          ((graphAgentSystem w (u.runProgram k)).look ⟨fun _ => 0, ()⟩ (fun b => (c b).1) a))).2.2 ∧
      eraseLabelLight (graphAgentRound w (u.runProgram k) c a).1.2 =
        eraseLabelLight (u.compute w.D (c a).2 (collapseView
          ((graphAgentSystem w (u.runProgram k)).look ⟨fun _ => 0, ()⟩ (fun b => (c b).1) a))).2.1 ∧
      (graphAgentRound w (u.runProgram k) c a).2 =
        (u.compute w.D (c a).2 (collapseView
          ((graphAgentSystem w (u.runProgram k)).look ⟨fun _ => 0, ()⟩ (fun b => (c b).1) a))).1 := by
  have hmv : ∀ act, (graphAgentSystem w (u.runProgram k)).move ⟨fun _ => 0, ()⟩
      (fun b => (c b).1) a act = mv w (c a).1.1 act := by
    intro act; cases act <;> rfl
  unfold graphAgentRound Common.step
  rw [ite_eq_left (Set.mem_univ a)]
  refine ⟨?_, rfl, rfl⟩
  dsimp only
  exact hmv _

variable {u w k}

/-- **A label-blind program keeps co-located agents together, round by round:** if all agents are
on node `x`, share the label-erased light `ℓ` and the state `s`, then after one round any two agents
`i` and `j` still have equal node, label-erased light and state. Used in `sym_run`. -/
theorem sym_round (hb : u.LabelBlind) (c : GraphAgentConf w (u.runProgram k)) (x : Fin w.n)
    (ℓ : u.Mem w.D) (s : Fin u.states) (hall : ∀ a, (c a).1.1 = x)
    (hl : ∀ a, eraseLabelLight (c a).1.2 = ℓ) (hs : ∀ a, (c a).2 = s)
    (i j : Fin (u.runProgram k).agents) :
    (graphAgentRound w (u.runProgram k) c i).1.1 = (graphAgentRound w (u.runProgram k) c j).1.1 ∧
      eraseLabelLight (graphAgentRound w (u.runProgram k) c i).1.2 =
        eraseLabelLight (graphAgentRound w (u.runProgram k) c j).1.2 ∧
      (graphAgentRound w (u.runProgram k) c i).2 = (graphAgentRound w (u.runProgram k) c j).2 := by
  have hv := eview_eq u w k c x ℓ hall hl i j
  obtain ⟨hp1, hl1, hs1⟩ := round_parts u w k c i
  obtain ⟨hp2, hl2, hs2⟩ := round_parts u w k c j
  obtain ⟨e1, f1, g1⟩ := hb.1 w.D (c i).2 (collapseView
    ((graphAgentSystem w (u.runProgram k)).look ⟨fun _ => 0, ()⟩ (fun b => (c b).1) i))
  obtain ⟨e2, f2, g2⟩ := hb.1 w.D (c j).2 (collapseView
    ((graphAgentSystem w (u.runProgram k)).look ⟨fun _ => 0, ()⟩ (fun b => (c b).1) j))
  refine ⟨?_, ?_, ?_⟩
  · rw [hp1, hp2, hall i, hall j, g1, g2, hs i, hs j]
    exact congrArg (fun v => mv w x (u.compute w.D s v).2.2) hv
  · rw [hl1, hl2, f1, f2, hs i, hs j]
    exact congrArg (fun v => eraseLabelLight (u.compute w.D s v).2.1) hv
  · rw [hs1, hs2, e1, e2, hs i, hs j]
    exact congrArg (fun v => (u.compute w.D s v).1) hv

/-- **The run of a label-blind program from a co-located start keeps the agents together:** if at
`c₀` every pair `i`, `j` shares node, label-erased light and state, then at every round `t` agents
`i` and `j` occupy the same node. -/
theorem sym_run (hb : u.LabelBlind) (c₀ : GraphAgentConf w (u.runProgram k))
    (h0 : ∀ i j, (c₀ i).1.1 = (c₀ j).1.1 ∧ eraseLabelLight (c₀ i).1.2 = eraseLabelLight (c₀ j).1.2 ∧
      (c₀ i).2 = (c₀ j).2) :
    ∀ t i j, (graphAgentRun w (u.runProgram k) c₀ t i).1.1 =
      (graphAgentRun w (u.runProgram k) c₀ t j).1.1 := by
  have key : ∀ t i j, (graphAgentRun w (u.runProgram k) c₀ t i).1.1 =
        (graphAgentRun w (u.runProgram k) c₀ t j).1.1 ∧
      eraseLabelLight (graphAgentRun w (u.runProgram k) c₀ t i).1.2 =
        eraseLabelLight (graphAgentRun w (u.runProgram k) c₀ t j).1.2 ∧
      (graphAgentRun w (u.runProgram k) c₀ t i).2 = (graphAgentRun w (u.runProgram k) c₀ t j).2 := by
    intro t
    induction t with
    | zero => exact h0
    | succ t ih =>
      intro i j
      exact sym_round hb _ _ _ _ (fun a => (ih a i).1) (fun a => (ih a i).2.1)
        (fun a => (ih a i).2.2) i j
  exact fun t i j => (key t i j).1

end sym

/-- `Nat.log2 n ≤ Nat.clog 2 n`: the floor binary logarithm is at most the ceiling one. Used to
compare the identifier charge `⌈log₂ k⌉` of the counted model with `log₂ k`. -/
theorem clog_ge_log2 (n : ℕ) : Nat.log2 n ≤ Nat.clog 2 n := by
  rw [Nat.log2_eq_log_two]
  exact Nat.log_le_clog 2 n

end MobilityMatters.Survey.Dispersion.LabelSymmetry
