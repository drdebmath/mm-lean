module

public import MobilityMatters.Survey.Exploration.TreeStack
public import MobilityMatters.Survey.Exploration.TreeStopOrbit
public import MobilityMatters.Survey.Exploration.Models.TreesReturn
public import MobilityMatters.Survey.Exploration.Models.TreesStop

@[expose] public section

/-!
# Diks's STACK-OF-PORTS explores every tree with return (Diks et al. 2004, Theorem 4.2)

Diks, Fraigniaud, Kranakis, Pelc, *Tree exploration with little memory*, J. Algorithms 51
(2004), §4, Algorithm STACK-OF-PORTS and Theorem 4.2 (`papers/Diks2004Tree.pdf`, p. 595):
the agent performs a depth-first search; it pushes the port by which it enters a new node
and pops it after the last visit of the node.  It explores every tree with return.

The program is `TreeStack.stackProgram` (one agent, two control states, a register holding
the stack of ports).  At the start the stack is empty; at the start node the ports are taken
in increasing order (`TreeStack.rootPort`) and, after the last one, the agent stays for good;
at every other node it follows CHOOSE-NEXT, pops when the port is the one on top of the stack
(the port towards the start) and pushes the arrival port otherwise.

**What is proved.**

* `StackInv` -- the register of the agent at a node `x` is the stack of the ports towards the
  start along the path from `x` to the start (`StackInv.pop_step`, `StackInv.push_step`, with
  `parent_unique`: in a tree a node has at most one neighbour closer to the start).
* `orbit_good` -- until it is back at its start through the last port, the agent follows the
  CHOOSE-NEXT orbit of the dart `(start, 0)`; it is back there after exactly one period of the
  orbit, and then stays for good (`stF_stop`).  The orbit visits every node within one period
  (`TreeStopOrbit.period_covers_nodes`).
* `stack_solves_return`, `stack_solves_stop` -- in the generated models `model_trees_return`
  and `model_trees_stop` (fair asynchronous rounds, the start chosen by the adversary), the
  algorithm solves **every admitted instance**: it visits every node and halts, at its start
  for return; its register is bounded on every instance (`RegBoundedOn`), by the stack of the
  deepest node (`StackInv.le_bound`).

This is the **same-model solver** that makes the memory lower bounds of the two variants
non-vacuous.  No memory bound in terms of `n` is claimed for it: the stack has one entry per
level of the tree (Diks's `O(D log Δ)`), and the pairing code used here is larger still.
-/

namespace MobilityMatters.Survey.Exploration.TreeDiksStack

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.Exploration.Models
open MobilityMatters.Survey.Exploration.ChooseNextTree
open MobilityMatters.Survey.Exploration.TreeStack
open MobilityMatters.Schedule
open MobilityMatters.Problems

/-! ## Trees: the neighbour towards the start is unique -/

section tree

variable {V : Type*} {D : ℕ}

/-- In a tree a node has at most one neighbour closer to a given node `s`. -/
theorem parent_unique {H : SimpleGraph V} (ht : H.IsTree) {s x y₁ y₂ : V}
    (h₁ : H.Adj y₁ x) (h₂ : H.Adj y₂ x)
    (d₁ : H.dist s y₁ + 1 = H.dist s x) (d₂ : H.dist s y₂ + 1 = H.dist s x) : y₁ = y₂ := by
  obtain ⟨p₁, hp₁⟩ := (ht.connected.preconnected s y₁).exists_walk_length_eq_dist
  obtain ⟨p₂, hp₂⟩ := (ht.connected.preconnected s y₂).exists_walk_length_eq_dist
  have hq₁ : (p₁.concat h₁).IsPath :=
    SimpleGraph.Walk.isPath_of_length_eq_dist _ (by rw [SimpleGraph.Walk.length_concat, hp₁, d₁])
  have hq₂ : (p₂.concat h₂).IsPath :=
    SimpleGraph.Walk.isPath_of_length_eq_dist _ (by rw [SimpleGraph.Walk.length_concat, hp₂, d₂])
  have he := congrArg Subtype.val ((ht.isAcyclic.subsingleton_path s x).elim ⟨_, hq₁⟩ ⟨_, hq₂⟩)
  obtain ⟨hv, -⟩ := SimpleGraph.Walk.concat_inj he
  exact hv

variable (G : PortGraph V D) (H : SimpleGraph V) (s : V)

/-- **The stack invariant**: `StackInv x stk` says that `stk` is the stack of the ports of the
nodes of the path from `x` back to `s`, each the port leading one step closer to `s`, the port
of `x` on top.  The empty stack (`0`) is the one of `s`. -/
inductive StackInv : V → ℕ → Prop
  | root : StackInv s 0
  | child {x : V} {stk : ℕ} (q : Fin D) (hx : StackInv x stk) (hq : q.val < G.degree x)
      (hd : H.dist s (G.nbr x q) = H.dist s x + 1) :
      StackInv (G.nbr x q) (push (G.rev x q).val stk)

variable {G H s}

/-- The stack is empty exactly at the start. -/
theorem StackInv.zero_iff {x : V} {stk : ℕ} (h : StackInv G H s x stk) : stk = 0 ↔ x = s := by
  cases h with
  | root => simp
  | child q hx hq hd =>
    constructor
    · intro h0; exact absurd h0 (push_ne_zero _ _)
    · intro hxs
      rw [hxs, SimpleGraph.dist_self] at hd
      omega

/-- **Pop**: away from the start, leaving by the port on top of the stack leads to the node
whose stack is the rest. -/
theorem StackInv.pop_step {x : V} {stk : ℕ} (h : StackInv G H s x stk) (hxs : x ≠ s)
    (q : Fin D) (hq : q.val = top stk) : StackInv G H s (G.nbr x q) (pop stk) := by
  cases h with
  | root => exact absurd rfl hxs
  | child q₀ hx hq₀ hd =>
    rw [top_push] at hq
    have hqq : q = G.rev _ q₀ := Fin.ext hq
    subst hqq
    rw [G.rev_spec _ _ hq₀, pop_push]
    exact hx

/-- **Push**: leaving by any other valid port leads one step away from `s`, and the arrival
port goes on top. -/
theorem StackInv.push_step
    (compat : ∀ v w, H.Adj v w ↔ ∃ p : Fin D, p.val < G.degree v ∧ G.nbr v p = w)
    (ht : H.IsTree) {x : V} {stk : ℕ} (h : StackInv G H s x stk) (q : Fin D)
    (hq : q.val < G.degree x) (hnot : x ≠ s → q.val ≠ top stk) :
    StackInv G H s (G.nbr x q) (push (G.rev x q).val stk) := by
  refine StackInv.child q h hq ?_
  have hadj : H.Adj x (G.nbr x q) := (compat _ _).2 ⟨q, hq, rfl⟩
  rcases ht.dist_eq_dist_add_one_of_adj s hadj with h1 | h1
  · exfalso
    by_cases hxs : x = s
    · subst hxs
      rw [SimpleGraph.dist_self] at h1
      omega
    · have hne := hnot hxs
      cases h with
      | root => exact hxs rfl
      | @child xp stk₀ q₀ hx hq₀ hd =>
        have hadjp : H.Adj xp (G.nbr xp q₀) := (compat _ _).2 ⟨q₀, hq₀, rfl⟩
        have hy := parent_unique ht hadj.symm hadjp h1.symm hd.symm
        have hr : G.nbr (G.nbr xp q₀) (G.rev xp q₀) = xp := G.rev_spec _ _ hq₀
        rw [top_push] at hne
        have hqne : q ≠ G.rev xp q₀ := fun e => hne (by rw [e])
        exact G.nbr_inj _ _ _ hq (G.rev_valid _ _ hq₀) hqne (hy.trans hr.symm)
  · exact h1

/-- A bound on the codes of the stacks of depth `k`. -/
def stackBound (D : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => push D (stackBound D k)

/-- `Nat.pair` is monotone in both arguments; used for the stack-code bound in `StackInv.le_bound`. -/
theorem pair_mono {a b c d : ℕ} (h₁ : a ≤ c) (h₂ : b ≤ d) : Nat.pair a b ≤ Nat.pair c d := by
  have m₁ : Monotone (fun a => Nat.pair a b) :=
    StrictMono.monotone (fun _ _ h => Nat.pair_lt_pair_left b h)
  have m₂ : Monotone (fun b => Nat.pair c b) :=
    StrictMono.monotone (fun _ _ h => Nat.pair_lt_pair_right c h)
  exact (m₁ h₁).trans (m₂ h₂)

/-- `stackBound D` is monotone in the depth; used in `stack_regBounded` to pass from the depth of a node to the diameter. -/
theorem stackBound_mono (D : ℕ) : Monotone (stackBound D) := by
  apply monotone_nat_of_le_succ
  intro k
  show stackBound D k ≤ Nat.pair D (stackBound D k) + 1
  have := Nat.right_le_pair D (stackBound D k)
  omega

/-- The stack of a node at distance `k` from `s` is at most `stackBound D k`. -/
theorem StackInv.le_bound {x : V} {stk : ℕ} (h : StackInv G H s x stk) :
    stk ≤ stackBound D (H.dist s x) := by
  induction h with
  | root => simp [stackBound]
  | @child y stk₀ q hx hq hd ih =>
    rw [hd]
    show Nat.pair (G.rev y q).val stk₀ + 1 ≤ Nat.pair D (stackBound D (H.dist s y)) + 1
    have := pair_mono (le_of_lt (G.rev y q).isLt) ih
    omega

end tree


/-! ## The program, one activation at a time -/

/-- The configuration of the lone agent: its node, its light, its control state. -/
abbrev ACfg (w : GraphAgentInstance) : Type :=
  (Fin w.n × stackProgram.Mem w.D) × Fin stackProgram.states

/-- The stopped control state. -/
def stopSt : Fin stackProgram.states := ⟨1, by decide⟩

/-- The running control state. -/
def runSt : Fin stackProgram.states := ⟨0, by decide⟩

/-- **One activation of STACK-OF-PORTS** on the lone agent's configuration. -/
def stF (w : GraphAgentInstance) (c : ACfg w) : ACfg w :=
  if c.2 = stopSt then c
  else
    match decideMove c.1.2.mem.entry (w.G.degree c.1.1) (w.G.rev c.1.1) c.1.2.reg with
    | (none, _) => (c.1, stopSt)
    | (some p, r) =>
        ((w.G.nbr c.1.1 p, ⟨⟨some (w.G.rev c.1.1 p), ⟨0, by decide⟩⟩, c.1.2.label, r⟩), runSt)

/-- In the stopped control state, `stF` leaves the configuration unchanged. -/
theorem stF_of_stop (w : GraphAgentInstance) (x : ACfg w) (hs : x.2 = stopSt) : stF w x = x := by
  unfold stF; rw [ite_eq_left_iff.mpr (fun h => (h hs).elim)]

/-- If `decideMove` gives no port, `stF` keeps node and light and enters the stopped state. -/
theorem stF_of_none (w : GraphAgentInstance) (x : ACfg w) (hs : x.2 ≠ stopSt) (r : ℕ)
    (hdm : decideMove x.1.2.mem.entry (w.G.degree x.1.1) (w.G.rev x.1.1) x.1.2.reg = (none, r)) :
    stF w x = (x.1, stopSt) := by
  unfold stF; simp only [hs, ite_false, hdm]

/-- If `decideMove` gives port `p` and register `r`, `stF` crosses `p`, stores the arrival port as entry and `r` as register, and stays running. -/
theorem stF_of_some (w : GraphAgentInstance) (x : ACfg w) (hs : x.2 ≠ stopSt) (p : Fin w.D)
    (r : ℕ)
    (hdm : decideMove x.1.2.mem.entry (w.G.degree x.1.1) (w.G.rev x.1.1) x.1.2.reg = (some p, r)) :
    stF w x = ((w.G.nbr x.1.1 p, ⟨⟨some (w.G.rev x.1.1 p), ⟨0, by decide⟩⟩, x.1.2.label, r⟩),
      runSt) := by
  unfold stF; simp only [hs, ite_false, hdm]

/-- `decideMove` reads the arrival ports only below the degree: two arrival functions that agree
there give the same decision.  (The engine masks the arrival port at ports `≥ degree`.) -/
theorem decideMove_congr {D : ℕ} (entry : Option (Fin D)) (degree : ℕ)
    (arr arr' : Fin D → Fin D) (h : ∀ q : Fin D, q.val < degree → arr q = arr' q) (stack : ℕ) :
    decideMove entry degree arr stack = decideMove entry degree arr' stack := by
  unfold decideMove
  by_cases h0 : stack = 0
  · simp only [h0, ↓reduceIte]
    split_ifs with h1
    · rw [h _ h1.1]
    · rfl
  · simp only [h0, ↓reduceIte]
    split_ifs with h1 h2
    · rfl
    · rw [h _ h1.1]
    · rfl

/-- A port chosen by `decideMove` is a port of the node (below the degree). -/
theorem decideMove_valid {D : ℕ} (entry : Option (Fin D)) (degree : ℕ) (arr : Fin D → Fin D)
    (stack : ℕ) (p : Fin D) (r : ℕ) (h : decideMove entry degree arr stack = (some p, r)) :
    p.val < degree := by
  by_cases h0 : stack = 0
  · simp only [decideMove, h0, ↓reduceIte] at h
    split_ifs at h with h1
    · simp only [Prod.mk.injEq, Option.some.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact h1.1
    · simp at h
  · simp only [decideMove, h0, ↓reduceIte] at h
    split_ifs at h with h1 h2
    · simp only [Prod.mk.injEq, Option.some.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact h1.1
    · simp only [Prod.mk.injEq, Option.some.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact h1.1
    · simp at h

/-- An activated agent applies `stF`. -/
theorem step_active (w : GraphAgentInstance) (active : Set (Fin stackProgram.agents))
    (adv : (graphAgentSystem w stackProgram).Adv) (c : GraphAgentConf w stackProgram)
    (i : Fin stackProgram.agents) (hi : i ∈ active) :
    Common.step (graphAgentSystem w stackProgram) (stackProgram.toAlgorithm w) active adv c i =
      stF w (c i) := by
  unfold Common.step
  simp only [hi, ite_true]
  by_cases hs : (c i).2 = stopSt
  · refine Eq.trans ?_ (stF_of_stop w (c i) hs).symm
    simp only [GraphAgentProgram.toAlgorithm, GraphAgentProgram.computeFixed, stackProgram]
    split
    · exact Prod.ext rfl hs.symm
    · rename_i hn; exact (hn hs).elim
  · -- the engine shows the masked arrival; `decideMove` reads it only below the degree
    have hcg : decideMove (c i).1.2.mem.entry (w.G.degree (c i).1.1)
        ((graphAgentSystem w stackProgram).look adv (fun j => (c j).1) i).arrival (c i).1.2.reg =
        decideMove (c i).1.2.mem.entry (w.G.degree (c i).1.1) (w.G.rev (c i).1.1)
          (c i).1.2.reg :=
      decideMove_congr _ _ _ _ (fun q hq => ite_eq_left hq) _
    rcases hdm : decideMove (c i).1.2.mem.entry (w.G.degree (c i).1.1) (w.G.rev (c i).1.1)
      (c i).1.2.reg with ⟨_ | p, r⟩
    · refine Eq.trans ?_ (stF_of_none w (c i) hs _ hdm).symm
      simp only [GraphAgentProgram.toAlgorithm, GraphAgentProgram.computeFixed, stackProgram]
      split
      · rename_i hn; exact (hs hn).elim
      · split
        · rfl
        · rename_i p' r' heq
          have := hdm.symm.trans (hcg.symm.trans heq)
          simp at this
    · refine Eq.trans ?_ (stF_of_some w (c i) hs p r hdm).symm
      simp only [GraphAgentProgram.toAlgorithm, GraphAgentProgram.computeFixed, stackProgram]
      split
      · rename_i hn; exact (hs hn).elim
      · split
        · rename_i r' heq
          have := hdm.symm.trans (hcg.symm.trans heq)
          simp at this
        · rename_i p' r' heq
          have := hdm.symm.trans (hcg.symm.trans heq)
          simp only [Prod.mk.injEq, Option.some.injEq] at this
          obtain ⟨rfl, rfl⟩ := this
          have hp : p.val < w.G.degree (c i).1.1 := decideMove_valid _ _ _ _ _ _ hdm
          have ha : ((graphAgentSystem w stackProgram).look adv (fun j => (c j).1) i).arrival p =
              w.G.rev (c i).1.1 p := ite_eq_left hp
          have hm : (graphAgentSystem w stackProgram).move adv (fun j => (c j).1) i (.leave p) =
              w.G.nbr (c i).1.1 p := ite_eq_left hp
          refine Prod.ext (Prod.ext hm ?_) rfl
          dsimp only
          erw [ha]
          rfl

/-! ## The control rule, case by case -/

/-- The three outcomes of a move of `decideMove`: from the empty stack (the start), a pop, a
push. -/
theorem decide_cases {D : ℕ} (entry : Option (Fin D)) (degree : ℕ) (arrival : Fin D → Fin D)
    (stack : ℕ) (p : Fin D) (r : ℕ) (h : decideMove entry degree arrival stack = (some p, r)) :
    (stack = 0 ∧ r = push (arrival p).val stack) ∨
      (stack ≠ 0 ∧ p.val = top stack ∧ r = pop stack) ∨
      (stack ≠ 0 ∧ p.val ≠ top stack ∧ r = push (arrival p).val stack) := by
  by_cases h0 : stack = 0
  · subst h0
    simp only [decideMove, ↓reduceIte] at h
    split_ifs at h with h1
    · simp only [Prod.mk.injEq, Option.some.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact Or.inl ⟨rfl, rfl⟩
    · simp at h
  · simp only [decideMove, h0, ↓reduceIte] at h
    split_ifs at h with h1 h2
    · simp only [Prod.mk.injEq, Option.some.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact Or.inr (Or.inl ⟨h0, h2, rfl⟩)
    · simp only [Prod.mk.injEq, Option.some.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact Or.inr (Or.inr ⟨h0, h2, rfl⟩)
    · simp at h

/-! ## The run of one agent: the invariant and the orbit -/

section run

variable (w : GraphAgentInstance) (s : Fin w.n) (L : Option ℕ)

/-- The register of a configuration, as a number. -/
def regN (x : ACfg w) : ℕ := x.1.2.reg

/-- The register of the configuration is the stack of its node. -/
def InvC (x : ACfg w) : Prop := StackInv w.G w.H s x.1.1 x.1.2.reg

/-- **The stack invariant is preserved** by every activation. -/
theorem invC_step (htree : w.H.IsTree) (x : ACfg w) (hx : InvC w s x) :
    InvC w s (stF w x) := by
  by_cases hs : x.2 = stopSt
  · rw [stF_of_stop w x hs]; exact hx
  · rcases hdm : decideMove x.1.2.mem.entry (w.G.degree x.1.1) (w.G.rev x.1.1) x.1.2.reg
      with ⟨_ | p, r⟩
    · rw [stF_of_none w x hs r hdm]; exact hx
    · rw [stF_of_some w x hs p r hdm]
      have hp : p.val < w.G.degree x.1.1 := decide_port_valid _ _ _ _ _ _ hdm
      show StackInv w.G w.H s (w.G.nbr x.1.1 p) r
      rcases decide_cases _ _ _ _ _ _ hdm with ⟨h0, hr⟩ | ⟨h0, ht, hr⟩ | ⟨h0, ht, hr⟩
      · rw [hr]
        exact StackInv.push_step w.compat htree hx p hp
          (fun hne => absurd ((hx.zero_iff).1 h0) hne)
      · rw [hr]
        exact hx.pop_step (fun he => h0 ((hx.zero_iff).2 he)) p ht
      · rw [hr]
        exact StackInv.push_step w.compat htree hx p hp (fun _ => ht)

/-- The configuration follows the dart `d` of the CHOOSE-NEXT orbit. -/
def Good (x : ACfg w) (d : Dart w.G) : Prop :=
  x.1.1 = d.1.1 ∧
    MobilityMatters.Survey.Exploration.ChooseNext.cnPort x.1.2.mem.entry (w.G.degree x.1.1)
      = d.1.2.val ∧
    x.2 = runSt ∧
    (∀ e, x.1.2.mem.entry = some e → e.val < w.G.degree x.1.1)

/-- The running and stopped control states differ. -/
theorem runSt_ne_stopSt : runSt ≠ stopSt := by decide

/-- **One activation follows CHOOSE-NEXT**, unless the agent is at the start after its last
port. -/
theorem good_step (x : ACfg w) (d : Dart w.G) (hg : Good w x d) (hx : InvC w s x)
    (hroot : x.1.1 = s → rootPort x.1.2.mem.entry < w.G.degree s) :
    Good w (stF w x) (next w.G d) ∧ (stF w x).1.2.mem.entry ≠ none := by
  obtain ⟨hpos, hport, hst, hent⟩ := hg
  have hs : x.2 ≠ stopSt := by rw [hst]; exact runSt_ne_stopSt
  have hdeg : 0 < w.G.degree x.1.1 := by rw [hpos]; exact Nat.lt_of_le_of_lt (Nat.zero_le _) d.2
  have hmv : ∃ p r, decideMove x.1.2.mem.entry (w.G.degree x.1.1) (w.G.rev x.1.1) x.1.2.reg
      = (some p, r) := by
    by_cases h0 : regN w x = 0
    · have hxs : x.1.1 = s := (hx.zero_iff).1 h0
      have hr := hroot hxs
      rw [← hxs] at hr
      have hrD : rootPort x.1.2.mem.entry < w.D := lt_of_lt_of_le hr (w.G.degree_le _)
      have h0' : @Eq ℕ x.1.2.reg 0 := h0
      rw [h0']
      exact ⟨⟨_, hrD⟩, _,
        decide_root_move x.1.2.mem.entry (w.G.degree x.1.1) (w.G.rev x.1.1) ⟨hr, hrD⟩⟩
    · exact decide_nonroot_moves _ _ _ _ h0 hdeg (w.G.degree_le _)
  obtain ⟨p, r, hdm⟩ := hmv
  rw [stF_of_some w x hs p r hdm]
  have hpv : p.val = MobilityMatters.Survey.Exploration.ChooseNext.cnPort x.1.2.mem.entry
      (w.G.degree x.1.1) := decide_next _ _ _ _ _ _ hdm
  have hpd : p = d.1.2 := Fin.ext (hpv.trans hport)
  have hp : p.val < w.G.degree x.1.1 := decide_port_valid _ _ _ _ _ _ hdm
  refine ⟨⟨?_, ?_, rfl, ?_⟩, by simp⟩
  · show w.G.nbr x.1.1 p = (next w.G d).1.1
    rw [next_tail, hpd, hpos]
  · show MobilityMatters.Survey.Exploration.ChooseNext.cnPort (some (w.G.rev x.1.1 p))
      (w.G.degree (w.G.nbr x.1.1 p)) = (next w.G d).1.2.val
    rw [next_port_val, ← hpd, ← hpos]
    rfl
  · intro e he
    simp only [Option.some.injEq] at he
    subst he
    exact w.G.rev_valid _ _ hp

/-- The configuration the agent starts in, at `s`. -/
def x0 : ACfg w := ((s, ⟨⟨none, ⟨0, by decide⟩⟩, L, (0 : ℕ)⟩), runSt)

/-- The initial configuration at `s` satisfies the stack invariant, with the empty stack. -/
theorem x0_inv : InvC w s (x0 w s L) := StackInv.root

/-- The stack invariant holds along every iterate of `stF`, on a tree, from a configuration satisfying it. -/
theorem invC_iter (htree : w.H.IsTree) (x : ACfg w) (hx : InvC w s x) (j : ℕ) :
    InvC w s ((stF w)^[j] x) := by
  induction j with
  | zero => exact hx
  | succ j ih => rw [Function.iterate_succ_apply']; exact invC_step w s htree _ ih

/-- **The stop**: at the start, after its last port, the agent enters the stopped state. -/
theorem stF_root_done (x : ACfg w) (hst : x.2 = runSt) (hx : InvC w s x) (hxs : x.1.1 = s)
    (hr : ¬ rootPort x.1.2.mem.entry < w.G.degree s) : stF w x = (x.1, stopSt) := by
  have h0 : regN w x = 0 := (hx.zero_iff).2 hxs
  have h0' : @Eq ℕ x.1.2.reg 0 := h0
  have hs : x.2 ≠ stopSt := by rw [hst]; exact runSt_ne_stopSt
  apply stF_of_none w x hs 0
  rw [h0']
  apply decide_root_done
  rw [hxs]
  exact fun h => hr h.1

/-- **The run of STACK-OF-PORTS from `s`**: within `M` activations it has visited every
node, from activation `M` on it never changes, and it is then at `s`. -/
theorem stack_run (htree : w.H.IsTree) :
    ∃ M, (∀ v, ∃ j ≤ M, ((stF w)^[j] (x0 w s L)).1.1 = v) ∧
      (∀ k, M ≤ k → (stF w)^[k] (x0 w s L) = (stF w)^[M] (x0 w s L)) ∧
      ((stF w)^[M] (x0 w s L)).1.1 = s := by
  -- a configuration fixed by `stF` stays fixed
  have hfix : ∀ (M : ℕ), stF w ((stF w)^[M] (x0 w s L)) = (stF w)^[M] (x0 w s L) →
      ∀ k, M ≤ k → (stF w)^[k] (x0 w s L) = (stF w)^[M] (x0 w s L) := by
    intro M hM k hk
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k _ ih => rw [Function.iterate_succ_apply', ih, hM]
  by_cases hdeg : 0 < w.G.degree s
  · let d0 : Dart w.G := ⟨(s, ⟨0, lt_of_lt_of_le hdeg (w.G.degree_le s)⟩), hdeg⟩
    have hper : d0 ∈ Function.periodicPts (next w.G) := by
      obtain ⟨n, hn, hp⟩ := exists_period w.G d0
      exact ⟨n, hn, hp⟩
    set N := Function.minimalPeriod (next w.G) d0 with hNdef
    have hN : 0 < N := Function.minimalPeriod_pos_of_mem_periodicPts hper
    have hNp : (next w.G)^[N] d0 = d0 := Function.isPeriodicPt_minimalPeriod _ _
    have key : ∀ j ≤ N, Good w ((stF w)^[j] (x0 w s L)) (orb w.G d0 j) ∧
        InvC w s ((stF w)^[j] (x0 w s L)) ∧
        (0 < j → ((stF w)^[j] (x0 w s L)).1.2.mem.entry ≠ none) := by
      intro j
      induction j with
      | zero =>
        intro _
        refine ⟨⟨rfl, rfl, rfl, fun e he => by cases he⟩, x0_inv w s L, fun h => absurd h (by omega)⟩
      | succ j ih =>
        intro hj
        obtain ⟨hg, hi, hne⟩ := ih (by omega)
        have hroot : ((stF w)^[j] (x0 w s L)).1.1 = s →
            rootPort ((stF w)^[j] (x0 w s L)).1.2.mem.entry < w.G.degree s := by
          intro hxs
          rcases Nat.eq_zero_or_pos j with hj0 | hj0
          · subst hj0
            exact hdeg
          · obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.mp (hne hj0)
            rw [he]
            show e.val + 1 < w.G.degree s
            by_contra hc
            have he' : e.val < w.G.degree s := by
              have := hg.2.2.2 e he; rwa [hxs] at this
            have hes : e.val + 1 = w.G.degree s := by omega
            have hport := hg.2.1
            rw [he, hxs] at hport
            have h0 : (orb w.G d0 j).1.2.val = 0 := by
              rw [← hport]
              show (e.val + 1) % w.G.degree s = 0
              rw [hes, Nat.mod_self]
            have hd : orb w.G d0 j = d0 := by
              apply Subtype.ext
              apply Prod.ext
              · exact hg.1.symm.trans hxs
              · exact Fin.ext h0
            have := Function.IsPeriodicPt.minimalPeriod_le hj0 (show
              Function.IsPeriodicPt (next w.G) j d0 from hd)
            omega
        have hs := good_step w s _ _ hg hi hroot
        rw [Function.iterate_succ_apply', orb_succ]
        exact ⟨hs.1, invC_step w s htree _ hi, fun _ => hs.2⟩
    obtain ⟨hg, hi, hne⟩ := key N le_rfl
    have hoN : orb w.G d0 N = d0 := hNp
    rw [hoN] at hg
    have hxs : ((stF w)^[N] (x0 w s L)).1.1 = s := hg.1
    obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.mp (hne hN)
    have he' : e.val < w.G.degree s := by
      have := hg.2.2.2 e he; rwa [hxs] at this
    have hr : ¬ rootPort ((stF w)^[N] (x0 w s L)).1.2.mem.entry < w.G.degree s := by
      rw [he]
      show ¬ e.val + 1 < w.G.degree s
      intro hlt
      have hport := hg.2.1
      rw [he, hxs] at hport
      have : (e.val + 1) % w.G.degree s = 0 := hport
      rw [Nat.mod_eq_of_lt hlt] at this
      omega
    have hstop := stF_root_done w s _ hg.2.2.1 hi hxs hr
    have hM : (stF w)^[N + 1] (x0 w s L) = (((stF w)^[N] (x0 w s L)).1, stopSt) := by
      rw [Function.iterate_succ_apply', hstop]
    refine ⟨N + 1, ?_, ?_, ?_⟩
    · intro v
      obtain ⟨k, hk, hkv⟩ := TreeStopOrbit.period_covers_nodes w.G w.H w.compat htree d0 N hN hNp v
      exact ⟨k, by omega, ((key k hk.le).1.1).trans hkv⟩
    · apply hfix
      rw [hM]
      exact stF_of_stop w _ rfl
    · rw [hM]; exact hxs
  · have hd0 : w.G.degree s = 0 := by omega
    have hstop : stF w (x0 w s L) = ((x0 w s L).1, stopSt) := by
      apply stF_root_done w s _ rfl (x0_inv w s L) rfl
      show ¬ 0 < w.G.degree s
      omega
    refine ⟨1, ?_, ?_, ?_⟩
    · intro v
      refine ⟨0, by omega, ?_⟩
      show s = v
      obtain ⟨wk⟩ := htree.connected.preconnected s v
      cases wk with
      | nil => rfl
      | cons hadj _ =>
        obtain ⟨p, hp, -⟩ := (w.compat _ _).1 hadj
        omega
    · apply hfix
      show stF w (stF w (x0 w s L)) = stF w (x0 w s L)
      rw [hstop]
      exact stF_of_stop w _ rfl
    · show (stF w (x0 w s L)).1.1 = s
      rw [hstop]
      rfl

end run

/-! ## Fair asynchronous executions -/

section exec

variable {w : GraphAgentInstance}

/-- In a round the agent either applies `stF` or does not change. -/
theorem conf_succ
    (e : Common.RelaxedExecution (graphAgentSystem w stackProgram) (stackProgram.toAlgorithm w))
    (i : Fin stackProgram.agents) (t : ℕ) (hf : e.FollowsStep t i) :
    e.conf (t + 1) i = stF w (e.conf t i) ∨ e.conf (t + 1) i = e.conf t i := by
  by_cases hi : i ∈ e.sched t
  · left
    exact hf.trans (step_active w _ _ _ i hi)
  · right
    exact Common.RelaxedExecution.inactive_unchanged hf hi

/-- Every configuration of the agent is an iterate of `stF` on its first one. -/
theorem conf_iter
    (e : Common.RelaxedExecution (graphAgentSystem w stackProgram) (stackProgram.toAlgorithm w))
    (i : Fin stackProgram.agents) (t : ℕ) (hf : ∀ r < t, e.FollowsStep r i) :
    ∃ j, e.conf t i = (stF w)^[j] (e.conf 0 i) := by
  induction t with
  | zero => exact ⟨0, rfl⟩
  | succ t ih =>
    obtain ⟨j, hj⟩ := ih (fun r hr => hf r (by omega))
    rcases conf_succ e i t (hf t (by omega)) with h | h
    · exact ⟨j + 1, h.trans ((congrArg (stF w) hj).trans
        (Function.iterate_succ_apply' (stF w) j _).symm)⟩
    · exact ⟨j, h.trans hj⟩

/-- **Under fairness every iterate is reached.** -/
theorem conf_reaches
    (e : Common.RelaxedExecution (graphAgentSystem w stackProgram) (stackProgram.toAlgorithm w))
    (i : Fin stackProgram.agents) (hfair : e.sched.Fair) (hf : ∀ t, e.FollowsStep t i) :
    ∀ j, ∃ t, e.conf t i = (stF w)^[j] (e.conf 0 i) := by
  classical
  intro j
  induction j with
  | zero => exact ⟨0, rfl⟩
  | succ j ih =>
    obtain ⟨t, ht⟩ := ih
    have hex : ∃ t', t ≤ t' ∧ i ∈ e.sched t' := by
      obtain ⟨t', h1, h2⟩ := hfair i t; exact ⟨t', h1, h2⟩
    let t' := Nat.find hex
    have hspec : t ≤ t' ∧ i ∈ e.sched t' := Nat.find_spec hex
    have hconst : ∀ r, t ≤ r → r ≤ t' → e.conf r i = e.conf t i := by
      intro r hr
      induction r, hr using Nat.le_induction with
      | base => intro _; rfl
      | succ r hr ih =>
        intro hle
        have hna : i ∉ e.sched r := fun hin => Nat.find_min hex (by omega) ⟨hr, hin⟩
        exact (Common.RelaxedExecution.inactive_unchanged (hf r) hna).trans (ih (by omega))
    refine ⟨t' + 1, ?_⟩
    have h1 : e.conf (t' + 1) i = stF w (e.conf t' i) := (hf t').trans (step_active w _ _ _ i hspec.2)
    rw [h1, hconst t' hspec.1 le_rfl, ht]
    exact (Function.iterate_succ_apply' (stF w) j _).symm

/-- After a fixed point of `stF` is reached, the agent never changes again. -/
theorem conf_after
    (e : Common.RelaxedExecution (graphAgentSystem w stackProgram) (stackProgram.toAlgorithm w))
    (i : Fin stackProgram.agents) (hf : ∀ t, e.FollowsStep t i) (T : ℕ) (x : ACfg w)
    (hT : e.conf T i = x) (hx : stF w x = x) : ∀ t, T ≤ t → e.conf t i = x := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact hT
  | succ t _ ih =>
    rcases conf_succ e i t (hf t) with h | h
    · rw [h, ih, hx]
    · rw [h, ih]

/-- **Exploration with return** in every fair run: the core of the two solvers. -/
theorem stack_explores (axes : GraphAgentAxes) (htree : w.H.IsTree)
    (h : stackProgram.agents = w.team)
    (e : Common.RelaxedExecution (graphAgentSystem w stackProgram) (stackProgram.toAlgorithm w))
    (i : Fin stackProgram.agents) (hfair : e.sched.Fair)
    (h0 : e.conf 0 = (partsOf axes familyGoal).initialConf w stackProgram h) (hf : ∀ t, e.FollowsStep t i) :
    ExploreReturn (fun t => (e.conf t i).1.1) := by
  set s := w.start (Fin.cast h i)
  set L := (idsOf axes.ids).visible w (Fin.cast h i)
  obtain ⟨M, hcov, hfixM, hposM⟩ := stack_run w s L htree
  have hc0 : e.conf 0 i = x0 w s L := by rw [h0]; rfl
  have hfixed : stF w ((stF w)^[M] (x0 w s L)) = (stF w)^[M] (x0 w s L) := by
    rw [← Function.iterate_succ_apply' (stF w) M]
    exact hfixM (M + 1) (by omega)
  obtain ⟨T, hT⟩ := conf_reaches e i hfair hf M
  rw [hc0] at hT
  have hafter := conf_after e i hf T _ hT hfixed
  refine ⟨T, ?_, ?_, ?_⟩
  · intro v
    obtain ⟨j, -, hjv⟩ := hcov v
    obtain ⟨t, ht⟩ := conf_reaches e i hfair hf j
    rw [hc0] at ht
    by_cases htT : t ≤ T
    · exact ⟨t, htT, by show (e.conf t i).1.1 = v; rw [ht]; exact hjv⟩
    · refine ⟨T, le_rfl, ?_⟩
      show (e.conf T i).1.1 = v
      have h1 := hafter t (by omega)
      rw [hT, ← hjv, ← ht, h1]
  · intro t ht
    show (e.conf t i).1.1 = (e.conf T i).1.1
    rw [hafter t ht, hT]
  · show (e.conf T i).1.1 = (e.conf 0 i).1.1
    rw [hT, hc0, hposM]
    rfl

/-- **The register is bounded on every tree**: every register the agent holds is the stack of
a node, of depth at most the diameter. -/
theorem stack_regBounded (axes : GraphAgentAxes) (goal : GraphAgentGoal) (htree : w.H.IsTree)
    (hglob : (communicationOf axes.communication).glob = false := by decide) :
    (partsOf axes goal).RegBoundedOn axes w stackProgram := by
  classical
  let M := Finset.univ.sup (fun x : Fin w.n => Finset.univ.sup (fun y : Fin w.n => w.H.dist x y))
  refine ⟨Nat.size (stackBound w.D M), ?_⟩
  rintro _ ⟨r, ⟨h, e, t, i, -, h0, -, hf, -, hr⟩, rfl⟩
  obtain ⟨j, hj⟩ := conf_iter e i t (fun s hs => cond_of_false hglob (hf s hs))
  set s := w.start (Fin.cast h i)
  set L := (idsOf axes.ids).visible w (Fin.cast h i)
  have hc0 : e.conf 0 i = x0 w s L := by rw [h0]; rfl
  rw [hc0] at hj
  have hinv : InvC w s (e.conf t i) := by
    rw [hj]; exact invC_iter w s htree _ (x0_inv w s L) j
  have hle : regN w (e.conf t i) ≤ stackBound w.D M := by
    refine (StackInv.le_bound hinv).trans (stackBound_mono _ ?_)
    exact (Finset.le_sup (f := fun y : Fin w.n => w.H.dist s y) (Finset.mem_univ _)).trans
      (Finset.le_sup (f := fun x : Fin w.n => Finset.univ.sup (fun y : Fin w.n => w.H.dist x y))
        (Finset.mem_univ s))
  show Nat.size r ≤ _
  rw [← hr]
  exact Nat.size_le_size hle

end exec

/-! ## The two generated models -/

/-- **Diks et al. 2004, Theorem 4.2, in the generated model.**  STACK-OF-PORTS, of one agent,
explores with return every admitted tree of `model_trees_return`. -/
theorem stack_solves_return (w : GraphAgentInstance)
    (hw : model_trees_return.admits ⟨stackAlgorithm, stack_admissible axes_trees_return⟩ w) :
    model_trees_return.Solves ⟨stackAlgorithm, stack_admissible axes_trees_return⟩ w := by
  obtain ⟨hteam, hok⟩ := hw
  have hteam1 : w.team = 1 := hteam
  obtain ⟨-, -, -, -, -, htopo, -, -, -, -⟩ := hok
  have htree : w.H.IsTree := htopo
  refine ⟨hteam.symm, ⟨stack_admissible axes_trees_return, stack_regBounded axes_trees_return familyGoal htree⟩, fun _ => hteam1,
    fun h => absurd h (by decide), ?_⟩
  intro h e hT h0 hexec
  have hfair : e.sched.Fair := hT
  let i0 : Fin stackProgram.agents := ⟨0, by decide⟩
  obtain ⟨F, hF, hfol, -⟩ := hexec.1
  have hi0 : i0 ∉ F := by
    intro hin
    have h1 : 0 < F.ncard := (Set.ncard_pos hF.1).2 ⟨i0, hin⟩
    have h2 : F.ncard ≤ 0 := hF.2
    omega
  exact stack_explores axes_trees_return htree h e i0 hfair h0 (fun t => hfol t i0 hi0)

/-- STACK-OF-PORTS explores with stop every admitted tree of `model_trees_stop`. -/
theorem stack_solves_stop (w : GraphAgentInstance)
    (hw : model_trees_stop.admits ⟨stackAlgorithm, stack_admissible axes_trees_stop⟩ w) :
    model_trees_stop.Solves ⟨stackAlgorithm, stack_admissible axes_trees_stop⟩ w := by
  obtain ⟨hteam, hok⟩ := hw
  have hteam1 : w.team = 1 := hteam
  obtain ⟨-, -, -, -, -, htopo, -, -, -, -⟩ := hok
  have htree : w.H.IsTree := htopo
  refine ⟨hteam.symm, ⟨stack_admissible axes_trees_stop, stack_regBounded axes_trees_stop familyGoal htree⟩, fun _ => hteam1,
    fun h => absurd h (by decide), ?_⟩
  intro h e hT h0 hexec
  have hfair : e.sched.Fair := hT
  let i0 : Fin stackProgram.agents := ⟨0, by decide⟩
  obtain ⟨F, hF, hfol, -⟩ := hexec.1
  have hi0 : i0 ∉ F := by
    intro hin
    have h1 : 0 < F.ncard := (Set.ncard_pos hF.1).2 ⟨i0, hin⟩
    have h2 : F.ncard ≤ 0 := hF.2
    omega
  obtain ⟨T, hcov, hhalt, -⟩ :=
    stack_explores axes_trees_stop htree h e i0 hfair h0 (fun t => hfol t i0 hi0)
  exact ⟨T, hcov, hhalt⟩

end MobilityMatters.Survey.Exploration.TreeDiksStack
