module

public import MobilityMatters.Assemble.GraphAgents.Execution
public import MobilityMatters.Assemble.GraphAgents.Idle
public import MobilityMatters.Survey.Exploration.Models.Common
public import MobilityMatters.Survey.Exploration.Models.Stop

@[expose] public section

set_option linter.style.haveILetI false
set_option linter.unusedVariables false

/-!
# Exploration with stop, nothing known: the trap argument, in the repaired model

The survey records, for the variant `stop` of the family `exploration` ("Exploration with stop,
nothing known"), that no algorithm meets the goal ([Dieudonne2012Tokens]: without a token, a
lone agent cannot explore with stop).  The four obligations
`obligation_lb_Dieudonne2012Tokens_stop_0`, `..._stop_1`, `obligation_optimal_memory_stop`,
`obligation_optimal_time_stop` are all `Question M finite finite finite finite`, that is, the
negation of `Claim`: *no* algorithm of the model solves every instance it admits.

A previous proof of this rested on the **frozen** execution (nobody ever acts) and was
withdrawn.  This file proves it with a **fair** execution: the fully synchronous one, every
agent acts in every round (`graphAgentExecution`, whose schedule is fair).

## The argument

The program is **uniform**: it receives `D = w.D` and the snapshots of the engine, and nothing
else.  On the oriented cycle `C_n` (`n ≥ 3`; port `0` leads to `i + 1`, port `1` to `i - 1`,
`D = 2`) a lone agent's snapshot -- entry port, degree `2`, arrival ports, own memory, nobody
else, empty whiteboard, one agent at the node -- is the same on every cycle.  Hence the run of
a program is described by a *universal* run (`uRun`) -- state, memory, and displacement `d_t ∈ ℤ`
-- that does not depend on `n`, and the position on `C_n` is `d_t mod n`
(`graphAgentRun_eq_uRun`).

If the algorithm solves `C_3`, the walk covers `C_3` and halts at some time `T`; since a step
changes the displacement by `0` or `±1`, and the position is the same mod `3`, the displacement
is constant from `T` on.  On `C_{T+3}` the same displacement sequence visits at most `T + 1`
nodes, fewer than `T + 3`: the walk does not cover the cycle.  So the algorithm does not solve
`C_{T+3}`.

An algorithm of any other team size `k ≠ 1` is not solving anything either: `graphTask` asks
for a team of one agent for the family `exploration`, and the cycle has an instance of every
team (all agents start at node `0`).

## Non-vacuity

`stop_nonvacuous`: the idle program of one agent, on the instance with one node, is admitted and
solves it, so the model has an algorithm that meets the goal on some admitted instance.  (The
degenerate witness is the one the model can exhibit with certainty: a one-node graph is explored
at time `0`.)  A stronger witness -- for every `n` an algorithm with `n` states that explores
`C_n` with stop -- is `known_n_needs_log_bits_witness` in the model of `ExplorationKnownN`; it is
exactly the uniformity of the program that the theorem here uses.
-/

namespace MobilityMatters.Survey.Exploration.StopImpossible

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Exploration.Models
open MobilityMatters.Common
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Goals
open MobilityMatters.Problems
open MobilityMatters.Schedule
open scoped Fin.CommRing

/-! ## The oriented cycle as a port-labelled graph -/

/-- In `Fin (m + 3)`, a type with at least three elements, `2 ≠ 0`.  Used to show that the two
ports of the oriented cycle `cycPG m` lead to different nodes (`i + 1 ≠ i - 1`). -/
theorem fin_two_ne (m : ℕ) : (2 : Fin (m + 3)) ≠ 0 := by
  intro h
  have := congrArg Fin.val h
  rw [Fin.val_two, Fin.val_zero] at this
  omega

/-- In `Fin (m + 3)`, `1 ≠ 0`.  Used to show that a step of displacement `±1` changes the node
modulo `3` (`d_const_of_halts`, with `m = 0`). -/
theorem fin_one_ne (m : ℕ) : (1 : Fin (m + 3)) ≠ 0 := by
  intro h
  have := congrArg Fin.val h
  rw [Fin.val_one, Fin.val_zero] at this
  omega

/-- The oriented cycle `C_{m+3}` as a port-labelled graph with `D = 2`: at the node `i` the port
`0` leads to `i + 1` and the port `1` to `i - 1` (indices mod `m + 3`); both ends of an edge are
reached through the other port. -/
def cycPG (m : ℕ) : PortGraph (Fin (m + 3)) 2 where
  degree := fun _ => 2
  degree_le := by intro v; simp
  nbr := fun v p => if p.val = 0 then v + 1 else v - 1
  nbr_inj := by
    intro v p q hp hq hpq
    have hp2 : p.val < 2 := p.isLt
    have hq2 : q.val < 2 := q.isLt
    by_cases hp0 : p.val = 0
    · have hq1 : q.val ≠ 0 := by
        intro hq0
        exact hpq (Fin.ext (by omega))
      simp only [hp0, hq1, ite_true, ite_false]
      intro h
      apply fin_two_ne m
      linear_combination h
    · have hq0 : q.val = 0 := by
        by_contra hq0
        exact hpq (Fin.ext (by omega))
      simp only [hp0, hq0, ite_true, ite_false]
      intro h
      apply fin_two_ne m
      linear_combination -h
  rev := fun v p => ⟨1 - p.val, by omega⟩
  rev_valid := by
    intro v p _
    show (1 - p.val) < 2
    omega
  rev_spec := by
    intro v p hp
    have hp2 : p.val < 2 := p.isLt
    by_cases hp0 : p.val = 0
    · have : (1 - p.val) ≠ 0 := by omega
      simp [hp0]
    · have hp1 : p.val = 1 := by omega
      simp [hp1]

/-- The **instance** `C_{m+3}` with a team of `k` agents, all starting at node `0`, no labels
(`0` for all), the other fields irrelevant for the family `exploration`. -/
def cycInst (m k : ℕ) (hk : 1 ≤ k) : GraphAgentInstance where
  n := m + 3
  D := 2
  G := cycPG m
  H := SimpleGraph.cycleGraph (m + 3)
  hAdj := inferInstance
  compat := by
    intro v w
    refine (SimpleGraph.cycleGraph_adj (n := m + 1) (u := v) (v := w)).trans ?_
    constructor
    · rintro (h | h)
      · refine ⟨⟨1, by omega⟩, by simp [cycPG], ?_⟩
        show (if (1 : ℕ) = 0 then v + 1 else v - 1) = w
        simp
        linear_combination h
      · refine ⟨⟨0, by omega⟩, by simp [cycPG], ?_⟩
        show (if (0 : ℕ) = 0 then v + 1 else v - 1) = w
        simp
        linear_combination -h
    · rintro ⟨p, _, hp⟩
      have hp2 : p.val < 2 := p.isLt
      have hp' : (if p.val = 0 then v + 1 else v - 1) = w := hp
      by_cases hp0 : p.val = 0
      · right
        rw [if_pos hp0] at hp'
        linear_combination -hp'
      · left
        rw [if_neg hp0] at hp'
        linear_combination hp'
  team := k
  hteam := hk
  start := fun _ => 0
  labels := fun _ => 0
  blackHole := 0
  goodCount := k
  hgoodCount := le_rfl
  weights := fun _ => 0
  treasure := 0

/-- The underlying simple graph of the instance `cycInst m k hk`, the cycle graph on `m + 3`
nodes, is connected, for every `m` and every team size `k ≥ 1`. -/
theorem cycInst_connected (m k : ℕ) (hk : 1 ≤ k) : (cycInst m k hk).H.Connected :=
  cycleGraph_connected_of_three (by omega)

/-- The instance is admitted by the axes of the variant `stop`. -/
theorem cycInst_ok (m k : ℕ) (hk : 1 ≤ k) : parts_stop.instanceOk axes_stop (cycInst m k hk) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hk
  · trivial
  · intro i
    show 0 < k
    omega
  · refine ⟨hk, le_rfl, ?_⟩
    intro h
    exact absurd h (by decide)
  · trivial
  · exact cycInst_connected m k hk
  · intro _
    exact cycInst_connected m k hk
  · intro _ u v huv
    exact compat_undirected huv
  · exact hk
  · exact ⟨by exact (inferInstance : Countable (Fin (m + 3))), by first | rfl | decide, LabelSpaceOk.of_zero _ _ rfl⟩

/-! ## The universal run -/

/-- The snapshot of a **lone agent** on an oriented cycle, with the memory `l`: entry port from
its memory, degree `2`, arrival port `1 - p`, nobody else at the node, an empty whiteboard, one
agent at the node.  It does not depend on the length of the cycle. -/
def uSnap (p : GraphAgentProgram) (l : p.Mem 2) :
    AgentSnap (Fin p.agents) (p.Mem 2) (Fin 2) ℕ ℕ where
  entry := l.mem.entry
  degree := 2
  arrival := fun q => ⟨1 - q.val, by omega⟩
  own := l
  others := fun _ => none
  board := 0
  extra := 1

/-- If `k = 1`, then `Fin k` is a subsingleton: a team of size one has a single agent index. -/
theorem fin_subsingleton_of_one {k : ℕ} (h : k = 1) : Subsingleton (Fin k) :=
  ⟨fun a b => Fin.ext (by have := a.isLt; have := b.isLt; omega)⟩

/-- **The engine's snapshot of a lone agent on `C_{m+3}` is `uSnap`**, whatever the cycle. -/
theorem look_cyc (m : ℕ) (p : GraphAgentProgram) (h : p.agents = 1)
    (c : Fin p.agents → Fin (m + 3) × p.Mem 2)
    (i : Fin p.agents) :
    (graphAgentSystem (cycInst m 1 le_rfl) p).look ⟨fun _ => 0, ()⟩ c i = uSnap p (c i).2 := by
  haveI := fin_subsingleton_of_one h
  unfold graphAgentSystem labelledAgentSystem
  simp only [uSnap]
  congr 1
  · funext q
    -- every port of the cycle is valid (degree `2`, `D = 2`)
    exact if_pos (show q.val < 2 from q.isLt)
  · funext a
    simp [Subsingleton.elim a i] <;> rfl
  · rw [Finset.card_eq_one]
    refine ⟨i, ?_⟩
    ext a
    simp [Subsingleton.elim a i]

/-- The displacement of an action: port `0` is `+1`, port `1` is `-1`, anything else is `0`. -/
def delta : AgentAct (Fin 2) → ℤ
  | .leave q => if q.val = 0 then 1 else -1
  | _ => 0

/-- The displacement `delta a` of any action `a` is `0`, `1` or `-1`. -/
theorem delta_cases (a : AgentAct (Fin 2)) : delta a = 0 ∨ delta a = 1 ∨ delta a = -1 := by
  cases a with
  | stay => left; rfl
  | terminate => left; rfl
  | leave q =>
    by_cases h : q.val = 0
    · right; left; simp [delta, h]
    · right; right; simp [delta, h]

/-- The universal state of a lone agent: its internal state, its memory, and its displacement. -/
structure UState (p : GraphAgentProgram) where
  s : Fin p.states
  l : p.Mem 2
  d : ℤ

/-- One round of the universal run. -/
def uStep (p : GraphAgentProgram) (u : UState p) : UState p :=
  ⟨(p.computeFixed 2 u.s (uSnap p u.l)).1, (p.computeFixed 2 u.s (uSnap p u.l)).2.1,
    u.d + delta (p.computeFixed 2 u.s (uSnap p u.l)).2.2⟩

/-- The **universal run** of a program: it does not mention the length of the cycle. -/
def uRun (p : GraphAgentProgram) : ℕ → UState p
  | 0 => ⟨p.init, ⟨(p.initLight 2).mem, none, (p.initLight 2).reg⟩, 0⟩
  | t + 1 => uStep p (uRun p t)

/-- The configuration `c` of the engine on `C_{m+3}` is the universal state `u`. -/
def Inv (m : ℕ) (p : GraphAgentProgram) (c : GraphAgentConf (cycInst m 1 le_rfl) p)
    (u : UState p) : Prop :=
  ∀ i, (c i).2 = u.s ∧ (c i).1.2 = u.l ∧ (c i).1.1 = ((u.d : ℤ) : Fin (m + 3))

/-- **One move on `C_{m+3}`**: on the one-agent instance `cycInst m 1 le_rfl`, if the agent `i` of
the configuration `c` is at the node `d mod (m + 3)` for some `d : ℤ`, then, in any environment
`env`, the engine moves it under the action `a` to the node `(d + delta a) mod (m + 3)`. -/
theorem move_cyc (m : ℕ) (p : GraphAgentProgram) (c : Fin p.agents → Fin (m + 3) × p.Mem 2)
    (env) (i : Fin p.agents) (d : ℤ) (hc : (c i).1 = (d : Fin (m + 3))) (a : AgentAct (Fin 2)) :
    (graphAgentSystem (cycInst m 1 le_rfl) p).move env c i a = ((d + delta a : ℤ) : Fin (m + 3)) := by
  unfold graphAgentSystem labelledAgentSystem
  cases a with
  | stay => simp [delta, hc] <;> rfl
  | terminate => simp [delta, hc] <;> rfl
  | leave q =>
    by_cases hq : q.val = 0
    · have hq' : q = 0 := Fin.ext hq
      simp [delta, hq, hq', hc, cycInst, cycPG] <;> rfl
    · have hq' : q ≠ 0 := fun h => hq (by rw [h]; rfl)
      simp [delta, hq, hq', hc, cycInst, cycPG, sub_eq_add_neg] <;>
        first | rfl | (have := q.isLt; omega)

/-- **One round preserves the invariant**: for a program of one agent (`p.agents = 1`), if the
configuration `c` on `C_{m+3}` agrees with the universal state `u` (`Inv m p c u`), then the
configuration after one fully synchronous round, `graphAgentRound`, agrees with `uStep p u`. -/
theorem round_cyc (m : ℕ) (p : GraphAgentProgram) (h : p.agents = 1)
    (c : GraphAgentConf (cycInst m 1 le_rfl) p) (u : UState p) (hc : Inv m p c u) :
    Inv m p (graphAgentRound (cycInst m 1 le_rfl) p c) (uStep p u) := by
  intro i
  have hi : i ∈ (Set.univ : Set (Fin p.agents)) := Set.mem_univ i
  have hlook := look_cyc m p h (fun j => (c j).1) i
  obtain ⟨h1, h2, h3⟩ := hc i
  have hl : (uSnap p (c i).1.2) = uSnap p u.l := by rw [h2]
  unfold graphAgentRound
  refine ⟨?_, ?_, ?_⟩
  · refine (Common.step_active _ _ _ _ _ hi).trans ?_
    show (p.compute 2 (c i).2 _).1 = _
    rw [hlook, hl, h1]
    rfl
  · refine (Common.step_active_light _ _ _ _ _ hi).trans ?_
    show (p.computeFixed 2 (c i).2 _).2.1 = _
    rw [hlook, hl, h1]
    rfl
  · refine (Common.step_active_position _ _ _ _ _ hi).trans ?_
    refine (move_cyc m p _ _ i u.d h3 _).trans ?_
    show ((u.d + delta (p.compute 2 (c i).2 _).2.2 : ℤ) : Fin (m + 3)) = _
    rw [hlook, hl, h1]
    rfl

/-- **The start agrees with the universal run**: for a program of one agent, the initial
configuration of the variant `stop` on `C_{m+3}` agrees (`Inv`) with `uRun p 0`: initial state,
initial memory, and node `0`, the displacement `0`. -/
theorem init_inv (m : ℕ) (p : GraphAgentProgram) (h : p.agents = 1) :
    Inv m p (parts_stop.initialConf (cycInst m 1 le_rfl) p h) (uRun p 0) := by
  intro i
  refine ⟨rfl, ?_, ?_⟩
  · show (⟨(p.initLight (cycInst m 1 le_rfl).D).mem,
      parts_stop.ids.visible (cycInst m 1 le_rfl) (Fin.cast h i),
      (p.initLight (cycInst m 1 le_rfl).D).reg⟩ : p.Mem 2) = _
    rfl
  · show (0 : Fin (m + 3)) = ((0 : ℤ) : Fin (m + 3))
    simp

/-- **The run of the engine on `C_{m+3}` is the universal run**, at every round. -/
theorem run_inv (m : ℕ) (p : GraphAgentProgram) (h : p.agents = 1) (t : ℕ) :
    Inv m p (graphAgentRun (cycInst m 1 le_rfl) p (parts_stop.initialConf (cycInst m 1 le_rfl) p h) t)
      (uRun p t) := by
  induction t with
  | zero => exact init_inv m p h
  | succ t ih => exact round_cyc m p h _ _ ih

/-- A solved cycle gives the stop-exploration of the universal walk: if the algorithm solves the
instance `C_{m+3}` with one agent, then the walk `t ↦ d_t mod (m+3)` covers the cycle and halts.
The execution used is the **fair, fully synchronous** one (`graphAgentExecution`: every agent
acts in every round), which the axes admit. -/
theorem solves_walk (m : ℕ) (alg : model_stop.Algo) (h1 : alg.1.program.agents = 1)
    (hs : model_stop.Solves alg (cycInst m 1 le_rfl)) :
    ExploreStop (fun t => (((uRun alg.1.program t).d : ℤ) : Fin (m + 3))) := by
  have hs' : parts_stop.graphTask axes_stop alg.1 (cycInst m 1 le_rfl)
      (fun e => parts_stop.read alg.1 (cycInst m 1 le_rfl) e) := hs
  obtain ⟨-, -, -, -, hall⟩ := hs'
  set p := alg.1.program with hp
  have hk : 0 < p.agents := by omega
  let e := (graphAgentExecution (cycInst m 1 le_rfl) p
    (parts_stop.initialConf (cycInst m 1 le_rfl) p h1)).toRelaxed
  have hfair : parts_stop.timing.predicate e.sched := by
    intro a t
    exact ⟨t, le_rfl, Set.mem_univ _⟩
  have hok : parts_stop.execOk axes_stop (cycInst m 1 le_rfl) h1 e := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · show ∃ F : Set (Fin p.agents), AtMostFaulty axes_stop.crashes F ∧
        (∀ t i, i ∉ F → e.FollowsStep t i) ∧ (∀ i ∈ F, i ∉ goodTeamOf (p := p) (w := cycInst m 1 le_rfl)) ∧
        (∀ t, ∀ i ∈ F, agentPosition e (t + 1) i = agentPosition e t i ∨
          (cycInst m 1 le_rfl).H.Adj (agentPosition e t i) (agentPosition e (t + 1) i))
      refine ⟨∅, AtMostFaulty.empty _, ?_, ?_, fun _ i hi => absurd hi (Set.notMem_empty i)⟩
      · intro t i _
        exact congrFun ((graphAgentExecution (cycInst m 1 le_rfl) p
          (parts_stop.initialConf (cycInst m 1 le_rfl) p h1)).step_eq t) i
      · intro i hi
        exact absurd hi (Set.notMem_empty i)
    · intro _ t v
      rfl
    · intro hstart
      exact absurd hstart (by decide)
    · intro hfam
      exact absurd hfam (by decide)
  have hres := hall h1 e hfair rfl hok
  have hread : axes_stop.termination.goal (fun t => (e.conf t ⟨0, hk⟩).1.1) := hres
  have hw : (fun t => (e.conf t ⟨0, hk⟩).1.1) =
      fun t => (((uRun p t).d : ℤ) : Fin (m + 3)) :=
    funext fun t => (run_inv m p h1 t ⟨0, hk⟩).2.2
  rw [hw] at hread
  exact hread

/-! ## The displacement is eventually constant -/

/-- The displacement of the universal run at `t + 1` is the displacement at `t` plus `delta` of
the action that the program computes from its state and the lone-agent snapshot `uSnap` of its
memory at `t`.  It holds by definition (`rfl`). -/
theorem uRun_succ_d (p : GraphAgentProgram) (t : ℕ) :
    (uRun p (t + 1)).d = (uRun p t).d +
      delta (p.compute 2 (uRun p t).s (uSnap p (uRun p t).l)).2.2 := rfl

/-- If the walk of the universal run halts at `T` on `C_3`, the displacement is constant from
`T` on: a step changes it by `0` or `±1`, and `±1` is not `0` modulo `3`. -/
theorem d_const_of_halts (p : GraphAgentProgram) (T : ℕ)
    (hh : HaltsAt (fun t => (((uRun p t).d : ℤ) : Fin (0 + 3))) T) :
    ∀ t ≥ T, (uRun p t).d = (uRun p T).d := by
  have hstep : ∀ t ≥ T, (uRun p (t + 1)).d = (uRun p t).d := by
    intro t ht
    have h1 := hh (t + 1) (by omega)
    have h2 := hh t ht
    have h3 : (((uRun p (t + 1)).d : ℤ) : Fin (0 + 3)) = (((uRun p t).d : ℤ) : Fin (0 + 3)) :=
      h1.trans h2.symm
    rw [uRun_succ_d, Int.cast_add] at h3
    have h4 : ((delta (p.compute 2 (uRun p t).s (uSnap p (uRun p t).l)).2.2 : ℤ) : Fin (0 + 3))
        = 0 := by
      simpa using h3
    rw [uRun_succ_d]
    rcases delta_cases (p.compute 2 (uRun p t).s (uSnap p (uRun p t).l)).2.2 with h | h | h
    · rw [h]; simp
    · rw [h] at h4
      exact absurd (by simpa using h4) (fin_one_ne 0)
    · rw [h] at h4
      have h5 : ((1 : ℤ) : Fin (0 + 3)) = 0 := by
        have : -((1 : ℤ) : Fin (0 + 3)) = 0 := by simpa using h4
        simpa using this
      exact absurd (by simpa using h5) (fin_one_ne 0)
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => rfl
  | succ t ht ih => rw [hstep t ht, ih]

/-- **A walk that covers `C_{T+3}` has visited at least `T + 3` positions among the first
`T + 1` rounds, when the displacement is constant from `T` on**: impossible. -/
theorem not_covers (p : GraphAgentProgram) (T : ℕ)
    (hc : ∀ t ≥ T, (uRun p t).d = (uRun p T).d)
    (T' : ℕ) (hcov : CoversBy (fun t => (((uRun p t).d : ℤ) : Fin (T + 3))) T') : False := by
  let f : Fin (T + 1) → Fin (T + 3) := fun t => (((uRun p t.val).d : ℤ) : Fin (T + 3))
  have hsurj : Function.Surjective f := by
    intro v
    obtain ⟨t, -, ht⟩ := hcov v
    by_cases htT : t ≤ T
    · exact ⟨⟨t, by omega⟩, ht⟩
    · refine ⟨⟨T, by omega⟩, ?_⟩
      show (((uRun p T).d : ℤ) : Fin (T + 3)) = v
      rw [← ht]
      show _ = (((uRun p t).d : ℤ) : Fin (T + 3))
      rw [hc t (by omega)]
  have := Fintype.card_le_of_surjective f hsurj
  simp at this

/-- **Main lemma** (a lone agent, a team of one): an algorithm of one agent does not solve every
cycle. -/
theorem no_solver_one (alg : model_stop.Algo) (h1 : alg.1.program.agents = 1) :
    ∃ m : ℕ, ¬ model_stop.Solves alg (cycInst m 1 le_rfl) := by
  by_contra hall
  push Not at hall
  have hw0 := solves_walk 0 alg h1 (hall 0)
  obtain ⟨T, -, hhalt⟩ := hw0
  have hconst := d_const_of_halts alg.1.program T hhalt
  obtain ⟨T', hcov, -⟩ := solves_walk T alg h1 (hall T)
  exact not_covers alg.1.program T hconst T' hcov

/-- **No algorithm of the model solves every instance it admits.** -/
theorem no_solver (alg : model_stop.Algo) :
    ∃ w : model_stop.World, model_stop.admits alg w ∧ ¬ model_stop.Solves alg w := by
  by_cases h1 : alg.1.program.agents = 1
  · obtain ⟨m, hm⟩ := no_solver_one alg h1
    exact ⟨cycInst m 1 le_rfl, ⟨h1.symm, cycInst_ok m 1 le_rfl⟩, hm⟩
  · refine ⟨cycInst 0 alg.1.program.agents alg.1.program.hagents,
      ⟨rfl, cycInst_ok 0 _ _⟩, ?_⟩
    intro hs
    have hs' : parts_stop.graphTask axes_stop alg.1 (cycInst 0 alg.1.program.agents alg.1.program.hagents)
        (fun e => parts_stop.read alg.1
          (cycInst 0 alg.1.program.agents alg.1.program.hagents) e) := hs
    exact h1 (hs'.2.2.1 rfl)

/-- **The claim is false**: no algorithm of the model of the variant `stop` solves every instance
it admits, whatever the bounds on the measures. -/
theorem stop_question (a c b t : Bound model_stop.World) : Question model_stop a c b t := by
  rintro ⟨alg, -, -, -, -, -, hall⟩
  obtain ⟨w, hw, hn⟩ := no_solver alg
  exact hn (hall w hw)

/-! ## Non-vacuity: the model has an algorithm that meets the goal -/

/-- The port-labelled graph with one node and no edge. -/
def onePG : PortGraph (Fin 1) 2 where
  degree := fun _ => 0
  degree_le := by intro v; simp
  nbr := fun v _ => v
  nbr_inj := by intro v p q hp; exact absurd hp (by simp)
  rev := fun _ p => p
  rev_valid := by intro v p hp; exact absurd hp (by simp)
  rev_spec := by intro v p hp; exact absurd hp (by simp)

/-- The instance with a single node and a single agent. -/
def oneInst : GraphAgentInstance where
  n := 1
  D := 2
  G := onePG
  H := ⊥
  hAdj := inferInstance
  compat := by
    intro v w
    simp [onePG]
  team := 1
  hteam := le_rfl
  start := fun _ => 0
  labels := fun _ => 0
  blackHole := 0
  goodCount := 1
  hgoodCount := le_rfl
  weights := fun _ => 0
  treasure := 0

/-- The underlying simple graph of `oneInst` (no edge, one node) is connected. -/
theorem oneInst_connected : (oneInst.H).Connected := by
  haveI : Nonempty (Fin oneInst.n) := ⟨(0 : Fin 1)⟩
  exact ⟨fun u v => by rw [Subsingleton.elim (α := Fin 1) u v]⟩

/-- The instance `oneInst` (one node, one agent) is admitted by the axes of the variant `stop`. -/
theorem oneInst_ok : parts_stop.instanceOk axes_stop oneInst := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact le_rfl
  · trivial
  · intro i
    show 0 < 1
    omega
  · refine ⟨le_rfl, le_rfl, ?_⟩
    intro h
    exact absurd h (by decide)
  · trivial
  · exact oneInst_connected
  · intro _
    exact oneInst_connected
  · intro _ u v huv
    exact compat_undirected huv
  · exact le_rfl
  · exact ⟨by exact (inferInstance : Countable (Fin 1)), by first | rfl | decide, LabelSpaceOk.of_zero _ _ rfl⟩

/-- The idle algorithm of one agent. -/
noncomputable def idleSolver : model_stop.Algo :=
  ⟨idleAlgorithm 1 le_rfl, fun _ => idleProgram_silent 1 le_rfl⟩

/-- **The model of the variant `stop` is not vacuous**: the idle algorithm of one agent is
admitted on the instance with one node, and it solves it -- the one node is visited at round
`0` and the agent has halted there.  (A witness on a larger graph would need the program to
count; the lower bound of this file says exactly that no *uniform* program does it on every
graph.) -/
theorem stop_nonvacuous :
    ∃ (alg : model_stop.Algo) (w : model_stop.World),
      model_stop.admits alg w ∧ model_stop.Solves alg w := by
  refine ⟨idleSolver, oneInst, ⟨rfl, oneInst_ok⟩, ?_⟩
  show parts_stop.graphTask axes_stop (idleAlgorithm 1 le_rfl) oneInst
    (fun e => parts_stop.read (idleAlgorithm 1 le_rfl) oneInst e)
  refine ⟨rfl, ⟨fun _ => idleProgram_silent 1 le_rfl, ?_⟩, fun _ => rfl,
    fun h => absurd h (by decide), ?_⟩
  · refine ⟨0, ?_⟩
    rintro _ ⟨r, -, rfl⟩
    exact Nat.le_refl 0
  intro h e _ _ _
  show axes_stop.termination.goal _
  refine ⟨0, ?_, ?_⟩
  · intro v
    exact ⟨0, le_rfl, Subsingleton.elim (α := Fin 1) _ _⟩
  · intro t _
    exact Subsingleton.elim (α := Fin 1) _ _

end MobilityMatters.Survey.Exploration.StopImpossible
