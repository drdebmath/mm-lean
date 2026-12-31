module

public import MobilityMatters.Theorems.RingOblivious

@[expose] public section

/-!
# Terminating dispersion of anonymous randomized agents on a ring: the invisible-termination
model `M_inv`

This file formalises the deterministic content of **Theorem 1** of the report
`proof/dispersion-ring.md` ("Terminating O(1)-bit dispersion of anonymous randomized agents on
rings from arbitrary configurations"), namely

* **Step 1** (the lone agent): the run of a lone agent on the universal cover `ℤ` — its
  positions, its states and its termination round — depends only on its coins, and hence not
  on the size of the ring (`loneLine`, `loneLine_eq_run`, `lone_ring_run`);
* **the coupling lemma** (report, §3, Step 3, "Coupling lemma"): `coupling`;
* **the dummy lemma**: the dummy agent of the isolated run of the group is invisible, so the
  group behaves exactly as in the report's instance of `k = n - 1` agents at node `0`
  (`view_dummy_invisible`, `groupCfg_eq_genuine`, `groupCfg_dummy_pos`);
* **the deterministic consequence** (report, §3, Step 3, end): `combined_run_fails`;
* **the corollary** (`no_deterministic_dispersion'`): no uniform deterministic algorithm solves
  terminating dispersion in the model `M_inv` on all rings from all initial configurations.
  (`no_deterministic_dispersion` is the same statement in an intermediate form, in which the
  group is the run that carries the dummy agent.)

The probabilistic part of Theorem 1 (`σ(A) ≤ 1/(1+p)` for some `p > 0`, with `p` coming
from the law of the lone agent's termination round) is **not** formalised here; see the
"Correspondence" table at the end of this file.

## Linkage (audit task 327)

Class (c): a result in its own model `M_inv` (anonymous ring, invisible terminated agents), not
a proof of a generated row. Work-registry id `dispersion-anonymous-invisible-stop-obstruction`,
canonical theorem `no_deterministic_dispersion'`. Imported by `DispersionTerminating.lean` and
`Formalization/ObligationsDispersion.lean`. No record of `data/statement-catalogue.json` is
proved from it. It bears on two records, both open questions whose generated declarations are
`True` placeholders proved by `trivial` in `Survey/Dispersion/Proofs.lean`, so neither is proved
from this file:
`dispersion/ring/open/content-bc9a05bc6f4f03fd94c18d7855a44a04a6f9086220fa824f90e68047a1ccd3ba`
(`Claims.dispersion.open_ring_dispersion_0`) and
`dispersion/base/open/content-9908e7d958866b5a8e40b63da597cf4c99ee2d89c9043d81d66bcd870c2bd7e5`
(`Claims.dispersion.open_base_dispersion_1`). `ObligationsDispersion.Invisible` restates the
question in the Framework (`openRingTermination`) and answers it in the negative from this file
(`no_terminating_dispersion_invisible_ring`, `no_terminating_dispersion_invisible_base`), over
`ringInvisibleRingModel` / `ringInvisibleBaseModel`: these carry the survey's assumptions but
are the model `M_inv`, not the generated `model_ring` / `model_base`.

## The model `M_inv`

The report's model (report, §1 and §3, "Model `M_inv`"):

* the graph is an anonymous ring `C_n` (`n ≥ 3`), each node has two ports; the port labels are
  chosen by the adversary, so the only labelling used here is the *oriented* one (port `0` leads
  clockwise at every node), which the adversary is free to choose (report, §3, Step 1: "On every
  ring, use the *oriented* labelling");
* the agents are anonymous and identical; an agent carries a state of an arbitrary type `Q`, an
  entry port (`none` before its first move) and a flag saying whether it has terminated; an
  agent draws a private coin from a type `R` in each round;
* **rounds are synchronous**; in a round an *active* agent's next state and action are a
  function of (a) its own state, (b) its own coin for this round, (c) the port it entered
  through, and (d) the **multiset of `(state, coin)` of the other *active* agents at its
  node** (`Rule`, `view`);
* **terminated agents never move and are invisible**: they are not in the multiset (d) and no
  agent can tell them apart from an empty node — assumption (b) of the report, and the model
  of Molla–Moses 2019 and Das–Bose–Sau 2021, who say explicitly that "a robot cannot
  distinguish between an empty node and a node with a terminated robot";
* the transition rule does not mention the size `n` of the ring nor the number `k` of agents:
  this is the **uniformity** hypothesis (c) of the report;
* *success* on an instance means that all agents have terminated by some round and that the
  final configuration is dispersed, i.e. the final positions are pairwise distinct
  (`Succeeds`).

The report deviates from the papers in one respect, which we record here: the papers let the
agents *communicate* during a round, so the "view" of an agent is whatever the co-located
agents tell it.  The report replaces this by assumption (a), "the states/messages of the
**active** agents at its node".  We follow the report: the input of the rule is the multiset
of `(state, coin)` of the other active agents at the agent's node.  This is faithful to
assumption (a) for the purpose of the impossibility proof, which only uses that the view of
an agent does not change when it is alone.

## Two deviations, both harmless

1. **The isolated run of the group carries a dummy agent.**  The two runs of the coupling
   lemma (the isolated run of the group, and the combined instance) must have the same set of
   agents, so that their views can be compared.  We therefore use the index type
   `Option (Fin m)`: the agents `some j` are the group, and the index `none` carries, in the
   isolated run of the group, an agent that has already terminated at node `0`
   (`groupCfg`).  Such an agent is invisible (assumption (b)) and never moves, so the group
   behaves exactly as in the report's instance of `k = n - 1` agents at node `0`.  This is not
   left to the reader: the **dummy lemma** (`view_dummy_invisible`, `groupCfg_eq_genuine` and
   `groupCfg_dummy_pos`) proves that the run of `groupCfg` restricted to `some j` is the run of
   the genuine group of `m` agents at node `0` (`startCfg`), for every round, and that the
   dummy stays dead at node `0`.
   The dummy does make the *success condition* of the isolated run of the group stronger than
   dispersion: `Succeeds` on `groupCfg` also asks that no group agent ends on node `0`, the
   node of the dummy, which dispersion does not ask for.  The main corollary is therefore
   stated for the *genuine* instances (`SolvesDet`: every agent alive and in the initial
   state), and the facts about the group are transferred to the run with the dummy by the
   dummy lemma.
2. **The coupling lemma comes in two forms.**  `coupling` is the report's form, with the
   hypothesis `dist(u, 0) ≥ 2t + 1`; `coupling_aux` is the same statement with the node `u`
   given by an integer representative `ū` satisfying `2t + 1 ≤ ū ≤ n - 2t - 1`, which is
   the form used in the corollary (where the node is placed at `zstar - x`).

## The proof, in outline (report, §3, Theorem 1)

1. **Step 1 (a lone agent).**  Put one agent `c` alone on `C_n`.  It never meets anybody, so
   its state sequence and its displacement on the universal cover depend only on its coins;
   the joint law of `(T, D_T)` therefore does not depend on `n` (uniformity).
2. **Step 2 (a big group).**  For `n ≥ 6t + 3` let `G` be `n - 1` agents at node `0` of `C_n`.
   If `G` succeeds, its final set `S` has `n - 1` nodes; some `z* ∈ S` is at distance at
   least `3t + 1` from `0` (`card_near_zero`).  The isolated run of `G` used by the coupling
   lemma carries a dummy agent, but the dummy lemma transfers the final positions and the
   termination of the agents of `G` from the genuine instance of the report to that run.
3. **Step 3 (the combined instance `I`).**  Put `G` at node `0` and `c` alone at
   `u := z* - x`.  Then `dist(u, 0) ≥ 2t + 1` (`rdist_zero_ge`).
4. **Coupling lemma.**  Give every agent the same coins in `I` as in its isolated run.  If `c`
   terminates by round `t`, then every agent's position and state in `I` equal those in its
   isolated run, at every round (`coupling`).
5. **Conclusion.**  On the event of the coupling lemma, `c` ends on `u + x = z*` and some
   agent of `G` also ends on `z*`; the final configuration of `I` is not dispersed, so `I` is
   an instance on which the algorithm fails (`combined_run_fails`).
-/

namespace MobilityMatters.Theorems.DispersionRingInvisible

universe u

/-! ## The model `M_inv` -/

/-- The two ports of a node of the ring.  In the *oriented* labelling used throughout this
file (the labelling the adversary is free to choose, report §3, Step 1) `Port.zero` is the
clockwise port and `Port.one` the counterclockwise one. -/
inductive Port where
  | zero
  | one
  deriving DecidableEq, Repr

/-- What an agent does in a round: stay, leave through port `0`, leave through port `1`, or
terminate. -/
inductive Action where
  | stay
  | port0
  | port1
  | terminate
  deriving DecidableEq, Repr

/-- The local information an agent carries.  The report's model keeps the port an agent
entered through in the agent's memory, next to its state. -/
structure Agent (Q : Type) where
  /-- The state of the agent. -/
  state : Q
  /-- The port through which the agent entered its current node; `none` before the first
  move. -/
  port : Option Port
  /-- Whether the agent has terminated.  A terminated agent never moves again and is
  invisible: it does not appear in the view of the other agents. -/
  dead : Bool

variable {Q R : Type}

/-- The initial local information of an agent: the initial state, no entry port, not
terminated. -/
def initAgent (q : Q) : Agent Q := ⟨q, none, false⟩

/-- The transition rule of a **uniform** algorithm: from the agent's own state, its own coin
for this round, the port it entered through, and the multiset of `(state, coin)` of the
*other active* agents at its node, the agent's next state and its action.

The rule does not mention the node, the size of the ring, or the number of agents: this is
hypothesis (c) of the report (*uniformity*). -/
abbrev Rule (Q R : Type) := Q → R → Option Port → Multiset (Q × R) → Q × Action

/-- A uniform algorithm for terminating dispersion: the initial state of an agent and the
transition rule. -/
structure Algo (Q R : Type) where
  /-- The initial state of an agent. -/
  initState : Q
  /-- The transition rule; see `Rule`. -/
  rule : Rule Q R

variable {I G : Type} [Fintype I] [DecidableEq I] [DecidableEq G]

/-- A configuration of a set of agents: for each agent, the node it is on and its local
information.  Several agents may share a node. -/
abbrev Cfg (I G Q : Type) := I → G × Agent Q

/-- The **view** of agent `i` in round `t`: the multiset of `(state, coin)` of the other
*active* agents at its node.

Terminated agents are not in the multiset: they are invisible, assumption (b) of the report
("terminated agents never move and are undetectable"; in the papers of Molla–Moses and
Das–Bose–Sau a terminated agent cannot be told apart from an empty node). -/
def view (cfg : Cfg I G Q) (ω : I → ℕ → R) (t : ℕ) (i : I) : Multiset (Q × R) :=
  ((Finset.univ.filter fun j =>
      j ≠ i ∧ ¬ ((cfg j).2.dead = true) ∧ (cfg j).1 = (cfg i).1).val.map
    fun j => ((cfg j).2.state, ω j t))

/-- The view of a lone agent is empty. -/
lemma view_lone (cfg : Cfg (Fin 1) G Q) (ω : Fin 1 → ℕ → R) (t : ℕ) :
    view cfg ω t 0 = 0 := by
  have hfilter : (Finset.univ.filter fun j : Fin 1 =>
      j ≠ 0 ∧ ¬ ((cfg j).2.dead = true) ∧ (cfg j).1 = (cfg 0).1) = ∅ := by
    ext j
    have hj : j = 0 := by
      apply Fin.ext
      simp
    simp [Finset.mem_filter, hj]
  unfold view
  rw [hfilter]
  simp

variable [CommRing G]

/-- The output of the rule for an active agent: its next state and its action. -/
def ruleOut (A : Algo Q R) (ag : Agent Q) (c : R) (v : Multiset (Q × R)) : Q × Action :=
  A.rule ag.state c ag.port v

/-- The node an agent reaches, and whether it terminates, given its action.  Port `0` leads
clockwise, that is to `x + 1`; port `1` leads counterclockwise, that is to `x - 1`. -/
def moveOf (x : G) (act : Action) : G × Bool :=
  match act with
  | .terminate => (x, true)
  | .stay => (x, false)
  | .port0 => (x + 1, false)
  | .port1 => (x - 1, false)

/-- The port an agent enters its new node through, given its action.  An agent that leaves
through port `p` enters the next node through the *other* port, because in the oriented
labelling the two ports of a node lead to the two neighbours. -/
def portOf {Q : Type} (ag : Agent Q) (act : Action) : Option Port :=
  match act with
  | .terminate | .stay => ag.port
  | .port0 => some Port.one
  | .port1 => some Port.zero

/-- One round, for an active agent standing at node `x`: its new node and its new local
information. -/
def stepParts (A : Algo Q R) (ag : Agent Q) (c : R) (v : Multiset (Q × R)) (x : G) :
    G × Agent Q :=
  let out : Q × Action := ruleOut A ag c v
  let (x', dead) : G × Bool := moveOf x out.2
  (x', { state := out.1, port := portOf ag out.2, dead := dead })

/-- One round, for agent `i`.  A terminated agent does nothing at all. -/
def step (A : Algo Q R) (cfg : Cfg I G Q) (ω : I → ℕ → R) (t : ℕ) (i : I) : G × Agent Q :=
  if (cfg i).2.dead then cfg i
  else stepParts A (cfg i).2 (ω i t) (view cfg ω t i) (cfg i).1

/-- The run of the agents, in synchronous rounds. -/
def run (A : Algo Q R) (ω : I → ℕ → R) (cfg0 : Cfg I G Q) : ℕ → Cfg I G Q
  | 0 => cfg0
  | t + 1 => fun i => step A (run A ω cfg0 t) ω t i

/-- The algorithm succeeds on the instance: every agent has terminated by some round, and
the final configuration is dispersed (the final positions are pairwise distinct). -/
def Succeeds (A : Algo Q R) (cfg0 : Cfg I G Q) (ω : I → ℕ → R) : Prop :=
  ∃ T, ∀ i, (run A ω cfg0 T i).2.dead = true ∧
    ∀ i j, i ≠ j → (run A ω cfg0 T i).1 ≠ (run A ω cfg0 T j).1

/-! ## Genuine instances -/

/-- The **genuine initial configuration** of an instance of the dispersion problem: the `i`-th
agent starts *alive*, in the initial state, on the node `x i`.

Every instance of the report is of this form: the report describes an instance by the number
of agents `k` and by their starting nodes, and all agents start alive, in the initial state,
with the same program. -/
def startCfg (A : Algo Q R) (x : I → G) : Cfg I G Q := fun i => (x i, initAgent A.initState)

/-- **The algorithm solves terminating dispersion deterministically.**  The algorithm succeeds
on *every* instance of the model `M_inv`: on every ring `C_n` with `n ≥ 3`, from every initial
configuration with `k` agents, `1 ≤ k ≤ n`, all in the initial state.

The algorithm is uniform (its transition rule does not mention `n` or `k`, hypothesis (c) of the
report) and deterministic (`R = Unit`, so the stream of coins is the only possible one). -/
def SolvesDet (A : Algo Q Unit) : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (n : ℕ) (x : I → ZMod n),
    3 ≤ n → 1 ≤ Fintype.card I → Fintype.card I ≤ n →
    Succeeds A (startCfg A x) (fun _ _ => ())

/-! ## Step 1: a lone agent -/

/-- The coins of a lone agent: a stream of coins, one per round. -/
def loneCoins (ω : ℕ → R) : Fin 1 → ℕ → R := fun _ s => ω s

/-- The configuration of a lone agent standing at node `x`. -/
def loneCfg (A : Algo Q R) (x : G) : Cfg (Fin 1) G Q := fun _ => (x, initAgent A.initState)

/-- One round of a lone agent: its view is empty, so only its own coins matter. -/
def loneStep (A : Algo Q R) (ω : ℕ → R) (t : ℕ) (x : ℤ × Agent Q) : ℤ × Agent Q :=
  if x.2.dead then x
  else stepParts A x.2 (ω t) (0 : Multiset (Q × R)) x.1

/-- The run of a **lone** agent on the universal cover `ℤ`.  A lone agent never meets
anybody, so its view is always empty and its behaviour depends only on its coins.  This is
the object of Step 1 of the report: the positions (the displacements `D_r`), the states and
the termination round of the lone agent do not depend on the size of the ring. -/
def loneLine (A : Algo Q R) (ω : ℕ → R) : ℕ → ℤ × Agent Q
  | 0 => (0, initAgent A.initState)
  | t + 1 => loneStep A ω t (loneLine A ω t)

/-- A lone agent's step in the model is the lone agent's step on the universal cover. -/
lemma loneStep_eq_step (A : Algo Q R) (ω : ℕ → R) (t : ℕ) (x : ℤ × Agent Q) :
    loneStep A ω t x = step A (fun _ => x) (loneCoins ω) t 0 := by
  have hview : view (fun _ => x) (loneCoins ω) t 0 = 0 := view_lone _ _ _
  simp only [loneStep, step, hview]
  by_cases hd : x.2.dead = true
  · simp only [hd, ite_true]
  · simp only [hd, Bool.false_eq_true, ite_false]
    rfl

/-- **Step 1.**  The run of a lone agent on the universal cover is the run of the agent in
the model: the two coincide, because the view of a lone agent is always empty. -/
lemma loneLine_eq_run (A : Algo Q R) (ω : ℕ → R) (t : ℕ) :
    loneLine A ω t = run A (loneCoins ω) (loneCfg A (0 : ℤ)) t 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [loneLine]
    rw [ih]
    have hrec : run A (loneCoins ω) (loneCfg A (0 : ℤ)) (t + 1) 0
        = step A (run A (loneCoins ω) (loneCfg A (0 : ℤ)) t) (loneCoins ω) t 0 := rfl
    rw [hrec]
    exact (loneStep_eq_step A ω t _).symm

/-- Moving a configuration by `a` moves the whole step by `a`. -/
lemma step_translate (A : Algo Q R) (cfg : Cfg I G Q) (ω : I → ℕ → R) (t : ℕ) (a : G) (i : I)
    (hview : view (fun j => ((cfg j).1 + a, (cfg j).2)) ω t i = view cfg ω t i) :
    step A (fun j => ((cfg j).1 + a, (cfg j).2)) ω t i
      = ((step A cfg ω t i).1 + a, (step A cfg ω t i).2) := by
  have hdead : ((fun j => ((cfg j).1 + a, (cfg j).2)) i).2.dead = (cfg i).2.dead := rfl
  by_cases hd : (cfg i).2.dead = true
  · simp only [step, hd, ite_true]
  · simp only [step, hd, Bool.false_eq_true, ite_false]
    rw [hview]
    obtain ⟨q', act, hEq⟩ : ∃ q' : Q, ∃ act : Action,
        ruleOut A (cfg i).2 (ω i t) (view cfg ω t i) = (q', act) := ⟨_, _, rfl⟩
    simp only [stepParts]
    rw [hEq]
    cases act <;> simp only [moveOf, portOf, Prod.mk.injEq] <;>
      constructor <;> first | rfl | ring | simp_all

/-- Translating the initial configuration translates the whole run: the rule does not
mention the node. -/
lemma run_translate (A : Algo Q R) (ω : I → ℕ → R) (cfg : Cfg I G Q) (a : G) (t : ℕ) :
    ∀ i, run A ω (fun j => ((cfg j).1 + a, (cfg j).2)) t i
      = ((run A ω cfg t i).1 + a, (run A ω cfg t i).2) := by
  induction t with
  | zero => intro i; rfl
  | succ t ih =>
    intro i
    have hcfg : run A ω (fun j => ((cfg j).1 + a, (cfg j).2)) t
        = fun j => ((run A ω cfg t j).1 + a, (run A ω cfg t j).2) := by
      funext j
      exact Prod.ext (congrArg Prod.fst (ih j)) (congrArg Prod.snd (ih j))
    have hview : view (fun j => ((run A ω cfg t j).1 + a, (run A ω cfg t j).2)) ω t i
        = view (run A ω cfg t) ω t i := by
      unfold view
      have hf : (Finset.univ.filter fun j =>
            j ≠ i ∧ ¬ ((run A ω cfg t j).2.dead = true) ∧ (run A ω cfg t j).1 = (run A ω cfg t i).1)
          = (Finset.univ.filter fun j =>
            j ≠ i ∧ ¬ ((run A ω cfg t j).2.dead = true) ∧ (run A ω cfg t j).1 + a = (run A ω cfg t i).1 + a) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor <;> intro h
        · exact ⟨h.1, h.2.1, congrArg (fun z => z + a) h.2.2⟩
        · exact ⟨h.1, h.2.1, add_right_cancel h.2.2⟩
      rw [hf]
    have hrec : step A (run A ω (fun j => ((cfg j).1 + a, (cfg j).2)) t) ω t i
        = run A ω (fun j => ((cfg j).1 + a, (cfg j).2)) (t + 1) i := rfl
    have hrec' : step A (run A ω cfg t) ω t i = run A ω cfg (t + 1) i := rfl
    rw [← hrec, hcfg, ← hrec']
    exact step_translate A (run A ω cfg t) ω t a i hview

/-- The step of a lone agent on the ring `C_n` is the image modulo `n` of its step on the
universal cover, translated by the node it starts from. -/
lemma step_lone_ring (A : Algo Q R) (ω : ℕ → R) (ag : Agent Q) (t : ℕ) (a : ZMod n) (x : ℤ) :
    step A (fun _ => (a + ((x : ℤ) : ZMod n), ag)) (loneCoins ω) t 0
      = ((a + (((step A (fun _ => (x, ag)) (loneCoins ω) t 0).1 : ℤ) : ZMod n)),
        (step A (fun _ => (x, ag)) (loneCoins ω) t 0).2) := by
  by_cases hd : ag.dead = true
  · simp only [step, hd, ite_true]
  · simp only [step, hd, Bool.false_eq_true, ite_false]
    rw [view_lone, view_lone]
    obtain ⟨q', act, hEq⟩ : ∃ q' : Q, ∃ act : Action,
        ruleOut A ag (loneCoins ω 0 t) (0 : Multiset (Q × R)) = (q', act) := ⟨_, _, rfl⟩
    simp only [stepParts]
    rw [hEq]
    cases act <;> simp only [moveOf, portOf, Prod.mk.injEq] <;>
      constructor <;> first | rfl | (push_cast; ring) | simp_all

/-- **Step 1 (on the ring).**  On the ring `C_n` a lone agent that starts at node `a` is at
node `a + D_r` after `r` rounds, where `D_r` is its displacement on the universal cover, and
it has the state and the termination flag of the universal-cover run.  Nothing here depends
on `n`: this is the "the joint law of `(T, D_T)` does not depend on `n`" of the report. -/
lemma lone_ring_run (A : Algo Q R) (ω : ℕ → R) (n : ℕ) (a : ZMod n) (r : ℕ) :
    run A (loneCoins ω) (loneCfg A a) r 0
      = ((a + (((loneLine A ω r).1 : ℤ) : ZMod n)), (loneLine A ω r).2) := by
  induction r with
  | zero => simp [run, loneCfg, loneLine, initAgent]
  | succ r ih =>
    have hrec : run A (loneCoins ω) (loneCfg A a) (r + 1) 0
        = step A (run A (loneCoins ω) (loneCfg A a) r) (loneCoins ω) r 0 := rfl
    have hcfg : run A (loneCoins ω) (loneCfg A a) r
        = fun _ => ((a + (((loneLine A ω r).1 : ℤ) : ZMod n)), (loneLine A ω r).2) := by
      funext j
      have hj : j = 0 := by
        apply Fin.ext
        simp
      rw [hj, ih]
    rw [hrec, hcfg]
    rw [step_lone_ring]
    have hL : loneStep A ω r (loneLine A ω r) = loneLine A ω (r + 1) := rfl
    rw [← loneStep_eq_step A ω r, hL]



/-! ## The distance on the ring -/

section RingDistance

variable {n : ℕ} [NeZero n]

/-- The distance between two nodes of the ring `C_n`: the number of edges in the shorter of
the two ways around the ring.  This is the `dist` of the report. -/
def rdist (n : ℕ) (a b : ZMod n) : ℕ := min ((a - b).val) (n - (a - b).val)

/-- The distance from a node to itself is zero. -/
lemma rdist_self (a : ZMod n) : rdist n a a = 0 := by
  unfold rdist
  rw [show (a - a : ZMod n) = 0 from sub_self a, (ZMod.val_eq_zero (0 : ZMod n)).mpr rfl]
  simp

/-- The distance from `0` to a node `a` is the shorter of the two ways around the ring. -/
lemma rdist_zero (a : ZMod n) : rdist n a 0 = min a.val (n - a.val) := by
  unfold rdist
  rw [sub_zero]

/-- A node is at distance at least `2t + 1` from `0` exactly when its representative is far
from both `0` and `n`.  This is the condition `dist(u, 0) ≥ 2t + 1` of the report. -/
lemma rdist_zero_ge (a : ZMod n) (t : ℕ) :
    rdist n a 0 ≥ 2 * t + 1 ↔ 2 * t + 1 ≤ a.val ∧ a.val + (2 * t + 1) ≤ n := by
  have hle := ZMod.val_le a
  rw [rdist_zero, ge_iff_le, le_min_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by omega⟩
  · rintro ⟨h1, h2⟩
    constructor <;> omega

/-- The nodes of `C_n` whose representative is at most `t` are the images of `0, …, t`. -/
lemma card_val_le (t : ℕ) (h : t < n) :
    (Finset.univ.filter fun x : ZMod n => x.val ≤ t).card = t + 1 := by
  have hset : (Finset.univ.filter fun x : ZMod n => x.val ≤ t)
      = (Finset.range (t + 1)).image (fun k : ℕ => (k : ZMod n)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hx
      refine ⟨x.val, by omega, ZMod.natCast_zmod_val x⟩
    · rintro ⟨k, hk, rfl⟩
      have hk' : (k : ZMod n).val = k := ZMod.val_natCast_of_lt (by omega)
      omega
  rw [hset]
  have hinj : Set.InjOn (fun k : ℕ => (k : ZMod n)) (Finset.range (t + 1)) := by
    intro k1 hk1 k2 hk2 heq
    have hk1' : k1 < t + 1 := Finset.mem_range.mp hk1
    have hk2' : k2 < t + 1 := Finset.mem_range.mp hk2
    have h1 : (k1 : ZMod n).val = k1 := ZMod.val_natCast_of_lt (by omega)
    have h2 : (k2 : ZMod n).val = k2 := ZMod.val_natCast_of_lt (by omega)
    have h3 : (k1 : ZMod n).val = (k2 : ZMod n).val := congrArg ZMod.val heq
    omega
  rw [Finset.card_image_of_injOn hinj]
  simp

/-- The nodes of `C_n` whose representative is at least `n - t` are the images of
`n - t, …, n - 1`. -/
lemma card_val_ge (t : ℕ) (h : t ≤ n) :
    (Finset.univ.filter fun x : ZMod n => n - x.val ≤ t).card = t := by
  have hset : (Finset.univ.filter fun x : ZMod n => n - x.val ≤ t)
      = (Finset.range t).image (fun k : ℕ => ((n - t + k : ℕ) : ZMod n)) := by
    ext x
    have hlt := ZMod.val_lt x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hx
      have hx' : n - t ≤ x.val := by omega
      refine ⟨x.val - (n - t), by omega, ?_⟩
      have h2 : (n - t) + (x.val - (n - t)) = x.val := Nat.add_sub_of_le hx'
      have : ((n - t + (x.val - (n - t) : ℕ) : ℕ) : ZMod n) = x := by
        rw [h2]
        exact ZMod.natCast_zmod_val x
      exact this
    · rintro ⟨k, hk, rfl⟩
      have hk'' : ((n - t + k : ℕ) : ZMod n).val = n - t + k := by
        rw [ZMod.val_natCast_of_lt (by omega)]
      have hle := ZMod.val_le ((n - t + k : ℕ) : ZMod n)
      omega
  rw [hset]
  have hinj : Set.InjOn (fun k : ℕ => ((n - t + k : ℕ) : ZMod n)) (Finset.range t) := by
    intro k1 hk1 k2 hk2 heq
    have hk1' : k1 < t := Finset.mem_range.mp hk1
    have hk2' : k2 < t := Finset.mem_range.mp hk2
    have h1 : ((n - t + k1 : ℕ) : ZMod n).val = n - t + k1 := by
      rw [ZMod.val_natCast_of_lt (by omega)]
    have h2 : ((n - t + k2 : ℕ) : ZMod n).val = n - t + k2 := by
      rw [ZMod.val_natCast_of_lt (by omega)]
    have h3 : ((n - t + k1 : ℕ) : ZMod n).val = ((n - t + k2 : ℕ) : ZMod n).val :=
      congrArg ZMod.val heq
    omega
  rw [Finset.card_image_of_injOn hinj]
  simp

/-- The number of nodes of `C_n` within `t` steps of `0` is `2t + 1`. -/
lemma card_near_zero (t : ℕ) (h : 2 * t + 1 ≤ n) :
    (Finset.univ.filter fun x : ZMod n => rdist n x 0 ≤ t).card = 2 * t + 1 := by
  have hset : (Finset.univ.filter fun x : ZMod n => rdist n x 0 ≤ t)
      = (Finset.univ.filter fun x : ZMod n => x.val ≤ t)
        ∪ (Finset.univ.filter fun x : ZMod n => n - x.val ≤ t) := by
    ext x
    have hle := ZMod.val_le x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    rw [rdist_zero, min_le_iff]
  have hdisj : Disjoint (Finset.univ.filter fun x : ZMod n => x.val ≤ t)
      (Finset.univ.filter fun x : ZMod n => n - x.val ≤ t) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have hle := ZMod.val_lt x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
    omega
  rw [hset, Finset.card_union_of_disjoint hdisj]
  rw [card_val_le t (by omega), card_val_ge t (by omega)]
  omega

end RingDistance

/-! ## Displacements -/

/-- In a run, the node of an agent is its starting node plus its net displacement, and the
displacement is at most the number of rounds in absolute value. -/
lemma run_displacement (A : Algo Q R) (ω : I → ℕ → R) (cfg0 : Cfg I G Q) :
    ∀ t i, ∃ d : ℤ, (run A ω cfg0 t i).1 = (cfg0 i).1 + d ∧ Int.natAbs d ≤ t := by
  intro t
  induction t with
  | zero => intro i; exact ⟨0, by simp [run], by simp⟩
  | succ t ih =>
    intro i
    obtain ⟨d, hd, hdn⟩ := ih i
    have hrec : run A ω cfg0 (t + 1) i = step A (run A ω cfg0 t) ω t i := rfl
    rw [hrec]
    by_cases hdead : ((run A ω cfg0 t i).2.dead = true)
    · have hstep : step A (run A ω cfg0 t) ω t i
          = ((run A ω cfg0 t i).1, (run A ω cfg0 t i).2) := by
        simp [step, hdead]
      rw [hstep]
      refine ⟨d, ?_, le_trans hdn (Nat.le_succ _)⟩
      simp only [Prod.mk.injEq]
      rw [hd]
    · have hstep : step A (run A ω cfg0 t) ω t i
          = stepParts A (run A ω cfg0 t i).2 (ω i t) (view (run A ω cfg0 t) ω t i)
              (run A ω cfg0 t i).1 := by
        simp [step, hdead]
      rw [hstep]
      obtain ⟨q', act, hEq⟩ : ∃ q' : Q, ∃ act : Action,
          ruleOut A (run A ω cfg0 t i).2 (ω i t) (view (run A ω cfg0 t) ω t i) = (q', act) := ⟨_, _, rfl⟩
      simp only [stepParts]
      rw [hEq]
      cases act with
      | stay =>
        simp only [moveOf, portOf, Prod.mk.injEq]
        refine ⟨d, ?_, le_trans hdn (Nat.le_succ _)⟩
        rw [hd]
      | terminate =>
        simp only [moveOf, portOf, Prod.mk.injEq]
        refine ⟨d, ?_, le_trans hdn (Nat.le_succ _)⟩
        rw [hd]
      | port0 =>
        simp only [moveOf, portOf, Prod.mk.injEq]
        refine ⟨d + 1, ?_, ?_⟩
        · rw [hd, Int.cast_add]
          ring
        · have h := Int.natAbs_add_le d 1
          have h1 : Int.natAbs 1 = 1 := by simp
          omega
      | port1 =>
        simp only [moveOf, portOf, Prod.mk.injEq]
        refine ⟨d - 1, ?_, ?_⟩
        · rw [hd, Int.cast_sub]
          ring
        · have h := Int.natAbs_add_le d (-1)
          have h1 : Int.natAbs (-1) = 1 := by simp
          omega

/-- The lone agent moves at most one step per round on the universal cover. -/
lemma loneLine_speed (A : Algo Q R) (ω : ℕ → R) : ∀ r, Int.natAbs (loneLine A ω r).1 ≤ r := by
  intro r
  induction r with
  | zero => simp [loneLine]
  | succ r ih =>
    have hrec : loneLine A ω (r + 1) = loneStep A ω r (loneLine A ω r) := rfl
    rw [hrec]
    by_cases hd : (loneLine A ω r).2.dead = true
    · simp [loneStep, hd]
      exact le_trans ih (Nat.le_succ _)
    · have hstep : loneStep A ω r (loneLine A ω r)
          = stepParts A (loneLine A ω r).2 (ω r) (0 : Multiset (Q × R)) (loneLine A ω r).1 := by
        simp [loneStep, hd]
      rw [hstep]
      obtain ⟨q', act, hEq⟩ : ∃ q' : Q, ∃ act : Action,
          ruleOut A (loneLine A ω r).2 (ω r) (0 : Multiset (Q × R)) = (q', act) := ⟨_, _, rfl⟩
      simp only [stepParts]
      rw [hEq]
      cases act with
      | stay =>
        simp only [moveOf, portOf, Prod.mk.injEq]
        exact le_trans ih (Nat.le_succ _)
      | terminate =>
        simp only [moveOf, portOf, Prod.mk.injEq]
        exact le_trans ih (Nat.le_succ _)
      | port0 =>
        simp only [moveOf, portOf, Prod.mk.injEq]
        have h := Int.natAbs_add_le (loneLine A ω r).1 1
        have h1 : Int.natAbs 1 = 1 := by simp
        omega
      | port1 =>
        simp only [moveOf, portOf, Prod.mk.injEq]
        have h := Int.natAbs_add_le (loneLine A ω r).1 (-1)
        have h1 : Int.natAbs (-1) = 1 := by simp
        omega


/-! ## The instances of the report -/

variable {m : ℕ}

/-- The coins of the instance: the group `G` has the coins `ωG` and the lone agent `c` has
the coins `ωc`.  The index `none` carries the lone agent in the combined instance, and an
agent that has already terminated in the isolated run of the group. -/
def instCoins (ωG : Fin m → ℕ → R) (ωc : ℕ → R) : Option (Fin m) → ℕ → R :=
  fun i t => match i with
    | none => ωc t
    | some j => ωG j t

/-- The isolated run of the group `G`: the agents `some j` start at node `0` of the ring; the
index `none` carries an agent that has already terminated at node `0`.

Such an agent is invisible (assumption (b) of the report) and never moves, so the group
behaves exactly as in the report's instance of `k = n - 1` agents at node `0`.  We use this
dummy only so that the two runs have the same set of agents; the deviation from the report
is recorded in the module docstring. -/
def groupCfg (A : Algo Q R) (n : ℕ) : Cfg (Option (Fin m)) (ZMod n) Q :=
  fun i => match i with
    | none => (0, { initAgent A.initState with dead := true })
    | some _ => (0, initAgent A.initState)

/-- The combined instance `I`: the group `G` at node `0` and the lone agent `c` at node `u`. -/
def combCfg (A : Algo Q R) (n : ℕ) (u : ZMod n) : Cfg (Option (Fin m)) (ZMod n) Q :=
  fun i => match i with
    | none => (u, initAgent A.initState)
    | some _ => (0, initAgent A.initState)

/-! ## The coupling lemma -/

/-- If two configurations agree at an agent, and the agent's view is the same in the two
configurations, then the agent's step is the same in the two configurations.

This is `step_agree` for two runs whose *sets of agents* differ: the isolated run of the group
carries a dummy agent (`groupCfg`), the genuine run of the group does not.  The agent `i` of
the second run corresponds to the agent `i'` of the first one. -/
lemma step_agree_gen (A : Algo Q R) (I₁ I₂ : Type) [Fintype I₁] [DecidableEq I₁]
    [Fintype I₂] [DecidableEq I₂] (cfgG : Cfg I₁ G Q) (cfgC : Cfg I₂ G Q)
    (ωG : I₁ → ℕ → R) (ωC : I₂ → ℕ → R) (t : ℕ) (i : I₂) (i' : I₁)
    (hcoin : ωC i t = ωG i' t)
    (hview : view cfgC ωC t i = view cfgG ωG t i')
    (hpos : (cfgC i).1 = (cfgG i').1)
    (hstate : (cfgC i).2 = (cfgG i').2) :
    (step A cfgC ωC t i).1 = (step A cfgG ωG t i').1 ∧
      (step A cfgC ωC t i).2 = (step A cfgG ωG t i').2 := by
  by_cases hd : (cfgG i').2.dead = true
  · simp [step, hstate, hd, hpos]
  · simp only [step, hstate, hd, Bool.false_eq_true, ite_false]
    simp only [stepParts]
    rw [hcoin, hview]
    obtain ⟨q', act, hEq⟩ : ∃ q' : Q, ∃ act : Action,
        ruleOut A (cfgG i').2 (ωG i' t) (view cfgG ωG t i') = (q', act) := ⟨_, _, rfl⟩
    rw [hEq]
    cases act <;> simp only [moveOf, portOf, Prod.mk.injEq, hstate] <;>
      simp [hpos]

/-- If two configurations agree at an agent, and the agent's view is the same in the two
configurations, then the agent's step is the same in the two configurations. -/
lemma step_agree (A : Algo Q R) (cfgG cfgC : Cfg I G Q) (ωG ωC : I → ℕ → R) (t : ℕ) (i : I)
    (hcoin : ωC i t = ωG i t)
    (hview : view cfgC ωC t i = view cfgG ωG t i)
    (hpos : (cfgC i).1 = (cfgG i).1)
    (hstate : (cfgC i).2 = (cfgG i).2) :
    (step A cfgC ωC t i).1 = (step A cfgG ωG t i).1 ∧
      (step A cfgC ωC t i).2 = (step A cfgG ωG t i).2 :=
  step_agree_gen A I I cfgG cfgC ωG ωC t i i hcoin hview hpos hstate

/-- **The views of the group agents agree.**  If the two configurations agree on the group
agents, the lone agent of the first run has terminated, and the lone agent of the second run
is either terminated or elsewhere, then the view of a group agent is the same in the two
runs: the lone agent is invisible in the first case and out of reach in the second. -/
lemma view_agree (ω : Option (Fin m) → ℕ → R)
    (cfgG : Cfg (Option (Fin m)) (ZMod n) Q) (cfgC : Cfg (Option (Fin m)) (ZMod n) Q)
    (j : Fin m) (t : ℕ)
    (hpos : ∀ j', (cfgC (some j')).1 = (cfgG (some j')).1)
    (hstate : ∀ j', (cfgC (some j')).2 = (cfgG (some j')).2)
    (hdummy : (cfgG none).2.dead = true)
    (hc : (cfgC none).2.dead = true ∨ (cfgC none).1 ≠ (cfgC (some j)).1) :
    view cfgC ω t (some j) = view cfgG ω t (some j) := by
  unfold view
  have hfilt : (Finset.univ.filter fun j' : Option (Fin m) =>
        j' ≠ some j ∧ ¬ ((cfgC j').2.dead = true) ∧ (cfgC j').1 = (cfgC (some j)).1)
      = Finset.univ.filter fun j' : Option (Fin m) =>
        j' ≠ some j ∧ ¬ ((cfgG j').2.dead = true) ∧ (cfgG j').1 = (cfgG (some j)).1 := by
    ext j'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hne, hde, hn⟩
      rcases j' with _ | j''
      · exfalso
        rcases hc with hc | hc
        · exact hde hc
        · exact hc hn
      · refine And.intro hne (And.intro ?_ ?_)
        · rw [← hstate j'']
          exact hde
        · rw [← hpos j'', ← hpos j]
          exact hn
    · rintro ⟨hne, hde, hn⟩
      rcases j' with _ | j''
      · exfalso
        exact hde hdummy
      · refine And.intro hne (And.intro ?_ ?_)
        · rw [hstate j'']
          exact hde
        · rw [hpos j'', hpos j]
          exact hn
  rw [hfilt]
  refine Multiset.map_congr rfl ?_
  intro j' hj'
  rcases j' with _ | j''
  · exfalso
    have hj2 : none ∈ Finset.univ.filter (fun j' : Option (Fin m) =>
        j' ≠ some j ∧ ¬ ((cfgG j').2.dead = true) ∧ (cfgG j').1 = (cfgG (some j)).1) := by
      simpa using hj'
    exact (Finset.mem_filter.mp hj2).2.2.1 hdummy
  · simp only [hstate j'']

/-- The absolute value of `a - b - c` is at most the sum of the absolute values. -/
lemma natAbs_sub_sub_le (a b c : ℤ) :
    Int.natAbs (a - b - c) ≤ Int.natAbs a + Int.natAbs b + Int.natAbs c := by
  have h1 : a - b - c = a + (-(b + c)) := by ring
  have h2 : Int.natAbs (-(b + c)) = Int.natAbs (b + c) := Int.natAbs_neg _
  have h3 := Int.natAbs_add_le b c
  calc Int.natAbs (a - b - c) = Int.natAbs (a + (-(b + c))) := by rw [h1]
    _ ≤ Int.natAbs a + Int.natAbs (-(b + c)) := Int.natAbs_add_le a (-(b + c))
    _ = Int.natAbs a + Int.natAbs (b + c) := by rw [h2]
    _ ≤ Int.natAbs a + (Int.natAbs b + Int.natAbs c) := by omega
    _ = Int.natAbs a + Int.natAbs b + Int.natAbs c := by ring

/-- From `Int.natAbs a ≤ k` we get `-k ≤ a` and `a ≤ k`. -/
lemma natAbs_bounds (a : ℤ) (k : ℕ) (h : Int.natAbs a ≤ k) : -k ≤ a ∧ a ≤ k := by
  rcases le_total 0 a with ha | ha
  · have h1 := Int.natAbs_of_nonneg ha
    exact ⟨by omega, by omega⟩
  · have h1 := Int.ofNat_natAbs_of_nonpos ha
    exact ⟨by omega, by omega⟩

/-- The representative of an integer `k` with `0 ≤ k < n` is `k`. -/
lemma val_intCast_of_bounds (n : ℕ) [NeZero n] (k : ℤ) (h1 : 0 ≤ k) (h2 : k < (n : ℤ)) :
    ((k : ZMod n).val : ℤ) = k := by
  rw [ZMod.val_intCast]
  rw [Int.emod_eq_of_lt h1 h2]

/-- **No meeting.**  During the first `t` rounds no agent of the group meets the lone
agent: the group agents stay within `t` steps of the node `0`, the lone agent stays within
`t` steps of `u`, and the two balls are disjoint because `ū` is far from both `0` and `n`. -/
lemma no_meeting_aux (A : Algo Q R) (m : ℕ) (n : ℕ) (hn : n = m + 1)
    (ωG : Fin m → ℕ → R) (ωc : ℕ → R) (u : ZMod n) (ū : ℤ) (t : ℕ)
    (hū : u = (ū : ZMod n))
    (h1 : 2 * t + 1 ≤ ū) (h2 : ū + (2 * t + 1) ≤ n)
    (r : ℕ) (hr : r ≤ t) (j : Fin m)
    (hcpos : (run A (instCoins ωG ωc) (combCfg A n u) r none).1
      = u + (((loneLine A ωc r).1 : ℤ) : ZMod n)) :
    (run A (instCoins ωG ωc) (groupCfg A n) r (some j)).1
      ≠ (run A (instCoins ωG ωc) (combCfg A n u) r none).1 := by
  letI : NeZero n := ⟨by omega⟩
  obtain ⟨d, hd, hdn⟩ := run_displacement A (instCoins ωG ωc) (groupCfg A n) r (some j)
  have hd0 : (groupCfg A n (some j)).1 = 0 := rfl
  rw [hd0] at hd
  have hnode : (run A (instCoins ωG ωc) (groupCfg A n) r (some j)).1 = (d : ZMod n) := by
    rw [hd]; simp
  have hdc : Int.natAbs (loneLine A ωc r).1 ≤ r := loneLine_speed A ωc r
  intro heq
  rw [hnode, hcpos, hū] at heq
  have hdiv : (n : ℤ) ∣ (d : ℤ) - (loneLine A ωc r).1 - ū := by
    have hz : (((d : ℤ) - (loneLine A ωc r).1 - ū : ℤ) : ZMod n) = 0 := by
      rw [Int.cast_sub, Int.cast_sub]
      have h3 : ((d : ℤ) : ZMod n) - ((loneLine A ωc r).1 : ZMod n) = (ū : ZMod n) := by
        rw [sub_eq_iff_eq_add]
        exact heq
      rw [h3]
      simp
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
  have hbound : Int.natAbs ((d : ℤ) - (loneLine A ωc r).1 - ū) ≤ n - 1 := by
    have h3 := natAbs_sub_sub_le (d : ℤ) (loneLine A ωc r).1 ū
    have h6 := natAbs_bounds d r hdn
    have h7 := natAbs_bounds (loneLine A ωc r).1 r hdc
    have h8 : Int.natAbs ū ≤ ū := by
      rw [Int.natAbs_of_nonneg]
      omega
    omega
  have hz : (d : ℤ) - (loneLine A ωc r).1 - ū = 0 :=
    Int.eq_zero_of_abs_lt_dvd hdiv (by rw [Int.abs_eq_natAbs]; omega)
  have h6 := natAbs_bounds d r hdn
  have h7 := natAbs_bounds (loneLine A ωc r).1 r hdc
  have h8 : Int.natAbs ū ≤ ū := by
    rw [Int.natAbs_of_nonneg]
    omega
  omega

/-- **No meeting, in the form of the report** (`dist(u, 0) ≥ 2t + 1`). -/
lemma no_meeting (A : Algo Q R) (m : ℕ) (n : ℕ) (hn : n = m + 1)
    (ωG : Fin m → ℕ → R) (ωc : ℕ → R) (u : ZMod n) (t : ℕ)
    (hfar : rdist n u 0 ≥ 2 * t + 1) (r : ℕ) (hr : r ≤ t) (j : Fin m)
    (hcpos : (run A (instCoins ωG ωc) (combCfg A n u) r none).1
      = u + (((loneLine A ωc r).1 : ℤ) : ZMod n)) :
    (run A (instCoins ωG ωc) (groupCfg A n) r (some j)).1
      ≠ (run A (instCoins ωG ωc) (combCfg A n u) r none).1 := by
  letI : NeZero n := ⟨by omega⟩
  obtain ⟨h1, h2⟩ := (rdist_zero_ge u t).mp hfar
  have hū : u = ((u.val : ℤ) : ZMod n) :=
    (ZMod.natCast_zmod_val u).symm.trans (Int.cast_natCast (R := ZMod n) (u.val)).symm
  have h1' : (2 : ℤ) * (t : ℤ) + 1 ≤ (u.val : ℤ) := by omega
  have h2' : (u.val : ℤ) + (2 : ℤ) * (t : ℤ) + 1 ≤ (n : ℤ) := by omega
  exact no_meeting_aux A m n hn ωG ωc u (u.val : ℤ) t hū h1' h2' r hr j hcpos

/-- A terminated agent never moves again. -/
lemma run_dead_stable (A : Algo Q R) (ω : I → ℕ → R) (cfg : Cfg I G Q) (s : ℕ) (i : I)
    (h : (run A ω cfg s i).2.dead = true) :
    (run A ω cfg (s + 1) i).1 = (run A ω cfg s i).1 := by
  have hrec : run A ω cfg (s + 1) i = step A (run A ω cfg s) ω s i := rfl
  rw [hrec]
  simp [step, h]

/-- A terminated agent neither moves nor changes its state. -/
lemma run_dead_stable' (A : Algo Q R) (ω : I → ℕ → R) (cfg : Cfg I G Q) (s : ℕ) (i : I)
    (h : (run A ω cfg s i).2.dead = true) :
    (run A ω cfg (s + 1) i).1 = (run A ω cfg s i).1 ∧
      (run A ω cfg (s + 1) i).2 = (run A ω cfg s i).2 := by
  have hrec : run A ω cfg (s + 1) i = step A (run A ω cfg s) ω s i := rfl
  rw [hrec]
  simp [step, h]

/-- A terminated agent stays terminated. -/
lemma run_dead_mono (A : Algo Q R) (ω : I → ℕ → R) (cfg : Cfg I G Q) (s : ℕ) (i : I)
    (h : (run A ω cfg s i).2.dead = true) :
    (run A ω cfg (s + 1) i).2.dead = true := by
  have hrec : run A ω cfg (s + 1) i = step A (run A ω cfg s) ω s i := rfl
  rw [hrec]
  simp [step, h]

/-- An agent that has terminated by the end of a round has not moved in that round. -/
lemma run_pos_stable_of_dead_succ (A : Algo Q R) (ω : I → ℕ → R) (cfg : Cfg I G Q) (t : ℕ) (i : I)
    (h : (run A ω cfg (t + 1) i).2.dead = true) :
    (run A ω cfg (t + 1) i).1 = (run A ω cfg t i).1 := by
  have hrec : run A ω cfg (t + 1) i = step A (run A ω cfg t) ω t i := rfl
  rw [hrec] at h ⊢
  by_cases hd : (run A ω cfg t i).2.dead = true
  · simp only [step, hd, ite_true]
  · simp only [step, hd, Bool.false_eq_true, ite_false] at h ⊢
    obtain ⟨q', act, hEq⟩ : ∃ q' : Q, ∃ act : Action,
        ruleOut A (run A ω cfg t i).2 (ω i t) (view (run A ω cfg t) ω t i) = (q', act) := ⟨_, _, rfl⟩
    simp only [stepParts] at h ⊢
    rw [hEq] at h ⊢
    cases act with
    | terminate =>
      simp only [moveOf, portOf, Prod.mk.injEq] at h ⊢
    | stay =>
      simp only [moveOf, portOf, Prod.mk.injEq] at h
      simp at h
    | port0 =>
      simp only [moveOf, portOf, Prod.mk.injEq] at h
      simp at h
    | port1 =>
      simp only [moveOf, portOf, Prod.mk.injEq] at h
      simp at h

/-- From the round at which an agent has terminated on, its node does not change. -/
lemma run_dead_pos_const (A : Algo Q R) (ω : I → ℕ → R) (cfg : Cfg I G Q) (i : I) :
    ∀ s t, s ≤ t → (run A ω cfg s i).2.dead = true →
      (run A ω cfg t i).2.dead = true ∧ (run A ω cfg s i).1 = (run A ω cfg t i).1 := by
  intro s t
  induction t with
  | zero =>
    intro hst h
    have : s = 0 := by omega
    subst this
    exact ⟨h, rfl⟩
  | succ t ih =>
    intro hst h
    by_cases hst' : s = t + 1
    · subst hst'
      exact ⟨h, rfl⟩
    · have hlt : s ≤ t := by omega
      obtain ⟨hd_t, hpos⟩ := ih hlt h
      have hmono : (run A ω cfg (t + 1) i).2.dead = true := run_dead_mono A ω cfg t i hd_t
      exact ⟨hmono, hpos.trans (run_pos_stable_of_dead_succ A ω cfg t i hmono).symm⟩

/-- The dummy agent of the isolated run of the group has terminated at every round. -/
lemma groupCfg_dummy_dead (A : Algo Q R) (m : ℕ) (n : ℕ) (ωG : Fin m → ℕ → R) (ωc : ℕ → R)
    (r : ℕ) :
    (run A (instCoins ωG ωc) (groupCfg A n) r none).2.dead = true := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have hrec : run A (instCoins ωG ωc) (groupCfg A n) (r + 1) none
        = step A (run A (instCoins ωG ωc) (groupCfg A n) r) (instCoins ωG ωc) r none := rfl
    rw [hrec]
    simp [step, ih]

/-! ## The dummy agent of the isolated run of the group -/

/-- **The dummy is invisible.**  If the index `none` carries a terminated agent, then the view
of the group agent `some j` is the multiset of the `(state, coin)` of the other *active* group
agents at its node: the terminated agent at `none` is not in the view, because terminated
agents are invisible (assumption (b) of the report).

The configuration of the group *with* the dummy is given here on the index type
`Option (Fin m)`, the genuine configuration of the group on the index type `Fin m`; the two
configurations agree on the group agents, and the group agent `j` of the genuine run has the
same coins as the agent `some j` of the run with the dummy. -/
lemma view_dummy_invisible (A : Algo Q R) (m : ℕ) (n : ℕ) (ωG : Fin m → ℕ → R) (ωc : ℕ → R)
    (ωT : Fin m → ℕ → R) (hcoin : ∀ j t, ωG j t = ωT j t)
    (cfgG : Cfg (Option (Fin m)) (ZMod n) Q) (cfgT : Cfg (Fin m) (ZMod n) Q)
    (j : Fin m) (t : ℕ)
    (hdummy : (cfgG none).2.dead = true)
    (hpos : ∀ j', (cfgG (some j')).1 = (cfgT j').1)
    (hstate : ∀ j', (cfgG (some j')).2 = (cfgT j').2) :
    view cfgG (instCoins ωG ωc) t (some j) = view cfgT ωT t j := by
  have hmemG : ∀ j' : Fin m,
      (some j' ∈ (Finset.univ : Finset (Option (Fin m))).filter
        (fun j'' => j'' ≠ some j ∧ ¬ ((cfgG j'').2.dead = true)
          ∧ (cfgG j'').1 = (cfgG (some j)).1))
      ↔ (j' ∈ (Finset.univ : Finset (Fin m)).filter
        (fun j'' => j'' ≠ j ∧ ¬ ((cfgT j'').2.dead = true)
          ∧ (cfgT j'').1 = (cfgT j).1)) := by
    intro j'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hne, hde, hn⟩
      refine ⟨?_, ?_, ?_⟩
      · intro heq
        exact hne (congrArg some heq)
      · rw [← hstate j']
        exact hde
      · rw [← hpos j', ← hpos j]
        exact hn
    · rintro ⟨hne, hde, hn⟩
      refine ⟨?_, ?_, ?_⟩
      · intro heq
        exact hne (Option.some.inj heq)
      · rw [hstate j']
        exact hde
      · rw [hpos j', hpos j]
        exact hn
  have hfin :
      (Finset.univ : Finset (Option (Fin m))).filter
        (fun j'' => j'' ≠ some j ∧ ¬ ((cfgG j'').2.dead = true)
          ∧ (cfgG j'').1 = (cfgG (some j)).1)
      = ((Finset.univ : Finset (Fin m)).filter
        (fun j'' => j'' ≠ j ∧ ¬ ((cfgT j'').2.dead = true)
          ∧ (cfgT j'').1 = (cfgT j).1)).map
            ⟨fun j' => some j', fun j1 j2 h => Option.some.inj h⟩ := by
    ext x
    cases x with
    | none =>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      constructor
      · intro h
        exact absurd hdummy h.2.1
      · rintro ⟨a, ha, hsome⟩
        exact absurd (show some a = none from hsome) (by simp)
    | some j' =>
      rw [Finset.mem_map]
      constructor
      · intro h
        exact ⟨j', (hmemG j').mp h, rfl⟩
      · rintro ⟨a, ha, hsome⟩
        have heq : a = j' := Option.some.inj (show some a = some j' from hsome)
        have ha' : j' ∈ (Finset.univ : Finset (Fin m)).filter
            (fun j'' => j'' ≠ j ∧ ¬ ((cfgT j'').2.dead = true)
              ∧ (cfgT j'').1 = (cfgT j).1) := by
          rw [← heq]
          exact ha
        exact (hmemG j').mpr ha'
  have hval :
      ((Finset.univ : Finset (Option (Fin m))).filter
        (fun j'' => j'' ≠ some j ∧ ¬ ((cfgG j'').2.dead = true)
          ∧ (cfgG j'').1 = (cfgG (some j)).1)).val
      = ((Finset.univ : Finset (Fin m)).filter
        (fun j'' => j'' ≠ j ∧ ¬ ((cfgT j'').2.dead = true)
          ∧ (cfgT j'').1 = (cfgT j).1)).val.map (fun j' => some j') := by
    rw [hfin, Finset.map_val]
    rfl
  unfold view
  rw [hval]
  rw [Multiset.map_map]
  apply Multiset.map_congr rfl
  intro a ha
  simp only [Function.comp_apply, instCoins]
  rw [hstate a, hcoin a t]

/-- **The dummy lemma.**  The dummy agent of the isolated run of the group is invisible, so the
group behaves exactly as in the report's instance of `k = n - 1` agents at node `0`: the run of
`groupCfg` restricted to `some j` is the run of the genuine group of `m` agents at node `0`
(`startCfg`), for every round. -/
lemma groupCfg_eq_genuine (A : Algo Q R) (m : ℕ) (n : ℕ) (ωG : Fin m → ℕ → R) (ωc : ℕ → R)
    (ωT : Fin m → ℕ → R) (hcoin : ∀ j t, ωG j t = ωT j t) :
    ∀ r : ℕ, ∀ j : Fin m,
      (run A (instCoins ωG ωc) (groupCfg (m := m) A n) r (some j)).1
        = (run A ωT (startCfg A (fun _ : Fin m => (0 : ZMod n))) r j).1 ∧
      (run A (instCoins ωG ωc) (groupCfg (m := m) A n) r (some j)).2
        = (run A ωT (startCfg A (fun _ : Fin m => (0 : ZMod n))) r j).2 := by
  intro r
  induction r with
  | zero =>
    intro j
    exact ⟨rfl, rfl⟩
  | succ r ih =>
    intro j
    have hrec1 : run A (instCoins ωG ωc) (groupCfg (m := m) A n) (r + 1) (some j)
        = step A (run A (instCoins ωG ωc) (groupCfg (m := m) A n) r) (instCoins ωG ωc) r (some j) := rfl
    have hrec2 : run A ωT (startCfg A (fun _ : Fin m => (0 : ZMod n))) (r + 1) j
        = step A (run A ωT (startCfg A (fun _ : Fin m => (0 : ZMod n))) r) ωT r j := rfl
    rw [hrec1, hrec2]
    -- the dummy is dead, so the view of the group agent is the same in the two runs
    have hview : view (run A (instCoins ωG ωc) (groupCfg (m := m) A n) r) (instCoins ωG ωc) r (some j)
        = view (run A ωT (startCfg A (fun _ : Fin m => (0 : ZMod n))) r) ωT r j :=
      view_dummy_invisible A m n ωG ωc ωT hcoin _ _ j r
        (groupCfg_dummy_dead A m n ωG ωc r) (fun j' => (ih j').1) (fun j' => (ih j').2)
    -- the coins of the group agent are the same in the two runs
    have hcoin' : (instCoins ωG ωc) (some j) r = ωT j r := by
      simp only [instCoins]
      exact hcoin j r
    obtain ⟨h1, h2⟩ := step_agree_gen A (Fin m) (Option (Fin m))
      (run A ωT (startCfg A (fun _ : Fin m => (0 : ZMod n))) r)
      (run A (instCoins ωG ωc) (groupCfg (m := m) A n) r)
      ωT (instCoins ωG ωc) r (some j) j hcoin' hview (ih j).1 (ih j).2
    exact ⟨h1, h2⟩

/-- The dummy agent of the isolated run of the group stays dead at node `0`. -/
lemma groupCfg_dummy_pos (A : Algo Q R) (m : ℕ) (n : ℕ) (ωG : Fin m → ℕ → R) (ωc : ℕ → R)
    (r : ℕ) :
    (run A (instCoins ωG ωc) (groupCfg (m := m) A n) r none).1 = 0 ∧
      (run A (instCoins ωG ωc) (groupCfg (m := m) A n) r none).2.dead = true := by
  refine ⟨?_, groupCfg_dummy_dead A m n ωG ωc r⟩
  have hst := run_dead_pos_const A (instCoins ωG ωc) (groupCfg (m := m) A n) none 0 r (by omega) (by rfl)
  have h0 : (run A (instCoins ωG ωc) (groupCfg (m := m) A n) 0 none).1 = 0 := rfl
  exact hst.2.symm.trans h0

/-- A terminated lone agent does not move. -/
lemma loneLine_pos_stable (A : Algo Q R) (ω : ℕ → R) (s : ℕ)
    (h : (loneLine A ω s).2.dead = true) :
    (loneLine A ω (s + 1)).1 = (loneLine A ω s).1 := by
  have hrec : loneLine A ω (s + 1) = loneStep A ω s (loneLine A ω s) := rfl
  rw [hrec]
  simp [loneStep, h]

/-- The lone agent stays terminated once it has terminated. -/
lemma loneLine_dead_mono (A : Algo Q R) (ω : ℕ → R) (t : ℕ)
    (h : (loneLine A ω (t + 1)).2.dead = true) :
    ∀ s, t + 1 ≤ s → (loneLine A ω s).2.dead = true := by
  intro s
  induction s with
  | zero => intro hs; omega
  | succ s ih =>
    intro hs
    by_cases hst : s + 1 = t + 1
    · have hst' : s + 1 = t + 1 := hst
      rw [hst']
      exact h
    · have hprev : t + 1 ≤ s := by omega
      have hdead_s : (loneLine A ω s).2.dead = true := ih hprev
      have hrec : loneLine A ω (s + 1) = loneStep A ω s (loneLine A ω s) := rfl
      rw [hrec]
      simp [loneStep, hdead_s]

/-- A terminated lone agent does not move and does not change its state. -/
lemma loneLine_stable (A : Algo Q R) (ω : ℕ → R) (s : ℕ)
    (h : (loneLine A ω s).2.dead = true) :
    (loneLine A ω (s + 1)).1 = (loneLine A ω s).1 ∧
      (loneLine A ω (s + 1)).2 = (loneLine A ω s).2 := by
  have hrec : loneLine A ω (s + 1) = loneStep A ω s (loneLine A ω s) := rfl
  rw [hrec]
  simp [loneStep, h]

/-- If the lone agent is still active at round `r`, then `r ≤ t`. -/
lemma loneLine_alive_le (A : Algo Q R) (ω : ℕ → R) (t : ℕ)
    (hdead : (loneLine A ω (t + 1)).2.dead = true) (r : ℕ)
    (hlive : (loneLine A ω r).2.dead = false) : r ≤ t := by
  by_contra hcon
  have hr : t < r := Nat.lt_of_not_ge hcon
  have hdead_r : (loneLine A ω r).2.dead = true :=
    loneLine_dead_mono A ω t hdead r (Nat.succ_le_of_lt hr)
  rw [hlive] at hdead_r
  exact Bool.false_ne_true hdead_r

/-- **The coupling lemma** (report, §3, Step 3), in the form where the node `u` is given by
an integer representative `ū` with `2t + 1 ≤ ū ≤ n - 2t - 1`; this is the condition
`dist(u, 0) ≥ 2t + 1` of the report (see `coupling`).

Give every agent the same coins in the combined instance `I` as in its isolated run.  If the
lone agent has terminated by round `t` in its isolated run, then every agent's position and
state in `I` equal those in its isolated run, at every round. -/
theorem coupling_aux (A : Algo Q R) (m : ℕ) (n : ℕ) (hn : n = m + 1)
    (ωG : Fin m → ℕ → R) (ωc : ℕ → R) (u : ZMod n) (ū : ℤ) (t : ℕ)
    (hū : u = (ū : ZMod n))
    (h1 : 2 * t + 1 ≤ ū) (h2 : ū + (2 * t + 1) ≤ n)
    (hdead : (loneLine A ωc (t + 1)).2.dead = true) :
    ∀ r : ℕ,
      (∀ j : Fin m, (run A (instCoins ωG ωc) (combCfg A n u) r (some j)).1
          = (run A (instCoins ωG ωc) (groupCfg A n) r (some j)).1 ∧
        (run A (instCoins ωG ωc) (combCfg A n u) r (some j)).2
          = (run A (instCoins ωG ωc) (groupCfg A n) r (some j)).2) ∧
      ((run A (instCoins ωG ωc) (combCfg A n u) r none).1
          = u + ((loneLine A ωc r).1 : ZMod n)) ∧
      ((run A (instCoins ωG ωc) (combCfg A n u) r none).2 = (loneLine A ωc r).2) := by
  intro r
  induction r with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro j
      exact ⟨rfl, rfl⟩
    · simp [run, loneLine, combCfg, add_zero]
    · simp [run, loneLine, combCfg, initAgent]
  | succ r ih =>
    obtain ⟨hG, hcpos, hcstate⟩ := ih
    -- the lone agent is either terminated, or still active and not past round `t`
    have hcase : (run A (instCoins ωG ωc) (combCfg A n u) r none).2.dead = true ∨
        ((loneLine A ωc r).2.dead = false ∧ r ≤ t) := by
      by_cases hd : (run A (instCoins ωG ωc) (combCfg A n u) r none).2.dead = true
      · exact Or.inl hd
      · right
        have hlive : (loneLine A ωc r).2.dead = false := by
          have h2 : (run A (instCoins ωG ωc) (combCfg A n u) r none).2 = (loneLine A ωc r).2 := hcstate
          rw [h2] at hd
          exact Bool.eq_false_of_not_eq_true hd
        exact ⟨hlive, loneLine_alive_le A ωc t hdead r hlive⟩
    -- the view of a group agent is the same in the two runs
    have hview : ∀ j : Fin m,
        view (run A (instCoins ωG ωc) (combCfg A n u) r) (instCoins ωG ωc) r (some j)
        = view (run A (instCoins ωG ωc) (groupCfg A n) r) (instCoins ωG ωc) r (some j) := by
      intro j
      refine view_agree (instCoins ωG ωc) _ _ j r ?_ ?_ ?_ ?_
      · intro j'; exact (hG j').1
      · intro j'; exact (hG j').2
      · exact groupCfg_dummy_dead A m n ωG ωc r
      · rcases hcase with hd | ⟨hlive, hle⟩
        · exact Or.inl hd
        · right
          have hne : (run A (instCoins ωG ωc) (groupCfg A n) r (some j)).1
              ≠ (run A (instCoins ωG ωc) (combCfg A n u) r none).1 :=
            no_meeting_aux A m n hn ωG ωc u ū t hū h1 h2 r hle j hcpos
          exact fun heq => hne (((hG j).1 ▸ heq).symm)
    -- the group agents' next states and positions agree
    have hstepG : ∀ j : Fin m,
        (run A (instCoins ωG ωc) (combCfg A n u) (r + 1) (some j)).1
          = (run A (instCoins ωG ωc) (groupCfg A n) (r + 1) (some j)).1 ∧
        (run A (instCoins ωG ωc) (combCfg A n u) (r + 1) (some j)).2
          = (run A (instCoins ωG ωc) (groupCfg A n) (r + 1) (some j)).2 := by
      intro j
      have hrec1 : run A (instCoins ωG ωc) (combCfg A n u) (r + 1) (some j)
          = step A (run A (instCoins ωG ωc) (combCfg A n u) r) (instCoins ωG ωc) r (some j) := rfl
      have hrec2 : run A (instCoins ωG ωc) (groupCfg A n) (r + 1) (some j)
          = step A (run A (instCoins ωG ωc) (groupCfg A n) r) (instCoins ωG ωc) r (some j) := rfl
      rw [hrec1, hrec2]
      obtain ⟨h1, h2⟩ := step_agree A (run A (instCoins ωG ωc) (groupCfg A n) r)
        (run A (instCoins ωG ωc) (combCfg A n u) r) (instCoins ωG ωc) (instCoins ωG ωc) r (some j)
        rfl (hview j) (hG j).1 (hG j).2
      exact ⟨h1, h2⟩
    -- the view of the lone agent in the combined run is empty, unless it has terminated
    have hcv : view (run A (instCoins ωG ωc) (combCfg A n u) r) (instCoins ωG ωc) r none = 0 ∨
        (run A (instCoins ωG ωc) (combCfg A n u) r none).2.dead = true := by
      rcases hcase with hd | ⟨hlive, hle⟩
      · exact Or.inr hd
      · refine Or.inl ?_
        have hfilter : (Finset.univ.filter fun j' : Option (Fin m) =>
            j' ≠ none ∧ ¬ ((run A (instCoins ωG ωc) (combCfg A n u) r j').2.dead = true)
              ∧ (run A (instCoins ωG ωc) (combCfg A n u) r j').1
                = (run A (instCoins ωG ωc) (combCfg A n u) r none).1) = ∅ := by
          ext j'
          constructor
          · intro h
            rcases j' with _ | j
            · simp at h
            · have hne : (run A (instCoins ωG ωc) (groupCfg A n) r (some j)).1
                  ≠ (run A (instCoins ωG ωc) (combCfg A n u) r none).1 :=
                no_meeting_aux A m n hn ωG ωc u ū t hū h1 h2 r hle j hcpos
              have h1 := (Finset.mem_filter.mp h).2
              exact (hne ((hG j).1 ▸ h1.2.2)).elim
          · intro h
            simp at h
        unfold view
        rw [hfilter]
        simp
    -- the lone agent in the combined run
    have hpos1 : (run A (instCoins ωG ωc) (combCfg A n u) (r + 1) none).1
        = u + ((loneLine A ωc (r + 1)).1 : ZMod n) := by
      rcases hcase with hd | ⟨hlive, hle⟩
      · -- the lone agent has terminated: it does not move
        have hdead : (loneLine A ωc r).2.dead = true := by
          have h2 : (run A (instCoins ωG ωc) (combCfg A n u) r none).2 = (loneLine A ωc r).2 := hcstate
          rw [h2] at hd
          exact hd
        have hstable := loneLine_stable A ωc r hdead
        have hstab2 := run_dead_stable' A (instCoins ωG ωc) (combCfg A n u) r none hd
        rw [hstab2.1, hcpos, hstable.1]
      · -- the lone agent is active: its view is empty and it behaves as in the lone run
        have hcv' : view (run A (instCoins ωG ωc) (combCfg A n u) r) (instCoins ωG ωc) r none = 0 := by
          rcases hcv with h | h
          · exact h
          · have h2 : (run A (instCoins ωG ωc) (combCfg A n u) r none).2 = (loneLine A ωc r).2 := hcstate
            rw [h2] at h
            exact absurd h (by rw [hlive]; simp)
        have hcomb : (run A (instCoins ωG ωc) (combCfg A n u) r none)
            = ((u + ((loneLine A ωc r).1 : ZMod n)), (loneLine A ωc r).2) :=
          Prod.ext hcpos hcstate
        have hlr : (run A (loneCoins ωc) (loneCfg A u) r 0)
            = ((u + ((loneLine A ωc r).1 : ZMod n)), (loneLine A ωc r).2) := lone_ring_run A ωc n u r
        have hrec : run A (instCoins ωG ωc) (combCfg A n u) (r + 1) none
            = step A (run A (instCoins ωG ωc) (combCfg A n u) r) (instCoins ωG ωc) r none := rfl
        have hrec2 : run A (loneCoins ωc) (loneCfg A u) (r + 1) 0
            = step A (run A (loneCoins ωc) (loneCfg A u) r) (loneCoins ωc) r 0 := rfl
        have hstep : step A (run A (instCoins ωG ωc) (combCfg A n u) r) (instCoins ωG ωc) r none
            = step A (run A (loneCoins ωc) (loneCfg A u) r) (loneCoins ωc) r 0 := by
          simp only [step]
          rw [hcomb, hlr]
          rw [hcv', view_lone]
          simp only [instCoins, loneCoins]
        rw [hrec]
        rw [hstep]
        rw [← hrec2]
        have hlr' : (run A (loneCoins ωc) (loneCfg A u) (r + 1) 0)
            = ((u + ((loneLine A ωc (r + 1)).1 : ZMod n)), (loneLine A ωc (r + 1)).2) :=
          lone_ring_run A ωc n u (r + 1)
        rw [hlr']
    have hstate1 : (run A (instCoins ωG ωc) (combCfg A n u) (r + 1) none).2
        = (loneLine A ωc (r + 1)).2 := by
      rcases hcase with hd | ⟨hlive, hle⟩
      · have hdead : (loneLine A ωc r).2.dead = true := by
          have h2 : (run A (instCoins ωG ωc) (combCfg A n u) r none).2 = (loneLine A ωc r).2 := hcstate
          rw [h2] at hd
          exact hd
        have hstable := loneLine_stable A ωc r hdead
        have hstab2 := run_dead_stable' A (instCoins ωG ωc) (combCfg A n u) r none hd
        rw [hstab2.2, hcstate, hstable.2]
      · have hcv' : view (run A (instCoins ωG ωc) (combCfg A n u) r) (instCoins ωG ωc) r none = 0 := by
          rcases hcv with h | h
          · exact h
          · have h2 : (run A (instCoins ωG ωc) (combCfg A n u) r none).2 = (loneLine A ωc r).2 := hcstate
            rw [h2] at h
            exact absurd h (by rw [hlive]; simp)
        have hcomb : (run A (instCoins ωG ωc) (combCfg A n u) r none)
            = ((u + ((loneLine A ωc r).1 : ZMod n)), (loneLine A ωc r).2) :=
          Prod.ext hcpos hcstate
        have hlr : (run A (loneCoins ωc) (loneCfg A u) r 0)
            = ((u + ((loneLine A ωc r).1 : ZMod n)), (loneLine A ωc r).2) := lone_ring_run A ωc n u r
        have hrec2 : run A (loneCoins ωc) (loneCfg A u) (r + 1) 0
            = step A (run A (loneCoins ωc) (loneCfg A u) r) (loneCoins ωc) r 0 := rfl
        have hstep : step A (run A (instCoins ωG ωc) (combCfg A n u) r) (instCoins ωG ωc) r none
            = step A (run A (loneCoins ωc) (loneCfg A u) r) (loneCoins ωc) r 0 := by
          simp only [step]
          rw [hcomb, hlr]
          rw [hcv', view_lone]
          simp only [instCoins, loneCoins]
        have hrec : run A (instCoins ωG ωc) (combCfg A n u) (r + 1) none
            = step A (run A (instCoins ωG ωc) (combCfg A n u) r) (instCoins ωG ωc) r none := rfl
        rw [hrec]
        rw [hstep]
        rw [← hrec2]
        have hlr' : (run A (loneCoins ωc) (loneCfg A u) (r + 1) 0)
            = ((u + ((loneLine A ωc (r + 1)).1 : ZMod n)), (loneLine A ωc (r + 1)).2) :=
          lone_ring_run A ωc n u (r + 1)
        rw [hlr']
    exact ⟨hstepG, hpos1, hstate1⟩

/-- **The coupling lemma** (report, §3, Step 3).  Give every agent the same coins in the
combined instance `I` as in its isolated run.  If the lone agent has terminated by round `t`
in its isolated run, and `dist(u, 0) ≥ 2t + 1`, then every agent's position and state in `I`
equal those in its isolated run, at every round. -/
theorem coupling (A : Algo Q R) (m : ℕ) (n : ℕ) (hn : n = m + 1)
    (ωG : Fin m → ℕ → R) (ωc : ℕ → R) (u : ZMod n) (t : ℕ)
    (hfar : rdist n u 0 ≥ 2 * t + 1)
    (hdead : (loneLine A ωc (t + 1)).2.dead = true) :
    ∀ r : ℕ,
      (∀ j : Fin m, (run A (instCoins ωG ωc) (combCfg A n u) r (some j)).1
          = (run A (instCoins ωG ωc) (groupCfg A n) r (some j)).1 ∧
        (run A (instCoins ωG ωc) (combCfg A n u) r (some j)).2
          = (run A (instCoins ωG ωc) (groupCfg A n) r (some j)).2) ∧
      ((run A (instCoins ωG ωc) (combCfg A n u) r none).1
          = u + ((loneLine A ωc r).1 : ZMod n)) ∧
      ((run A (instCoins ωG ωc) (combCfg A n u) r none).2 = (loneLine A ωc r).2) := by
  letI : NeZero n := ⟨by omega⟩
  obtain ⟨h1, h2⟩ := (rdist_zero_ge u t).mp hfar
  have hū : u = ((u.val : ℤ) : ZMod n) :=
    (ZMod.natCast_zmod_val u).symm.trans (Int.cast_natCast (R := ZMod n) (u.val)).symm
  have h1' : (2 : ℤ) * (t : ℤ) + 1 ≤ (u.val : ℤ) := by omega
  have h2' : (u.val : ℤ) + (2 : ℤ) * (t : ℤ) + 1 ≤ (n : ℤ) := by omega
  exact coupling_aux A m n hn ωG ωc u (u.val : ℤ) t hū h1' h2' hdead

/-! ## The deterministic consequence and the corollary -/

/-- **The deterministic consequence** (report, §3, Step 3, end).  If the isolated run of the
group ends with an agent on `zstar`, and the lone agent terminates on `zstar` as well, then
the combined instance `I` fails: the two agents are on the same node, so the final
configuration of `I` is not dispersed. -/
theorem combined_run_fails (A : Algo Q R) (m : ℕ) (n : ℕ) (hn : n = m + 1)
    (ωG : Fin m → ℕ → R) (ωc : ℕ → R) (u : ZMod n) (ū : ℤ) (t : ℕ)
    (hū : u = (ū : ZMod n)) (h1 : 2 * t + 1 ≤ ū) (h2 : ū + (2 * t + 1) ≤ n)
    (hdead : (loneLine A ωc (t + 1)).2.dead = true)
    (zstar : ZMod n) (T : ℕ)
    (hGdead : ∀ j : Fin m, (run A (instCoins ωG ωc) (groupCfg A n) T (some j)).2.dead = true)
    (hzstar : ∃ j : Fin m, (run A (instCoins ωG ωc) (groupCfg A n) T (some j)).1 = zstar)
    (hzc : (run A (instCoins ωG ωc) (combCfg A n u) (t + 1) none).1 = zstar) :
    ¬ Succeeds A (combCfg A n u) (instCoins ωG ωc) := by
  rintro ⟨T', hT'⟩
  have hdead' : ∀ i : Option (Fin m), (run A (instCoins ωG ωc) (combCfg A n u) T' i).2.dead = true :=
    fun i => (hT' i).1
  have hdis : ∀ i j : Option (Fin m), i ≠ j →
      (run A (instCoins ωG ωc) (combCfg A n u) T' i).1
        ≠ (run A (instCoins ωG ωc) (combCfg A n u) T' j).1 :=
    fun i j hne => (hT' i).2 i j hne
  obtain ⟨j, hj⟩ := hzstar
  -- the group agent `j` is on `zstar` in the combined instance too
  have hcoupleT := coupling_aux A m n hn ωG ωc u ū t hū h1 h2 hdead T
  have hcoupleT' := coupling_aux A m n hn ωG ωc u ū t hū h1 h2 hdead T'
  have hdeadT' : (run A (instCoins ωG ωc) (groupCfg A n) T' (some j)).2.dead = true := by
    have h2 := (hcoupleT'.1 j).2
    exact h2.symm ▸ hdead' (some j)
  have hgroupT' : (run A (instCoins ωG ωc) (groupCfg A n) T' (some j)).1
      = (run A (instCoins ωG ωc) (groupCfg A n) T (some j)).1 := by
    by_cases hle : T ≤ T'
    · exact (run_dead_pos_const A (instCoins ωG ωc) (groupCfg A n) (some j) T T' hle (hGdead j)).2.symm
    · exact (run_dead_pos_const A (instCoins ωG ωc) (groupCfg A n) (some j) T' T (by omega)
        hdeadT').2
  have h1' : (run A (instCoins ωG ωc) (combCfg A n u) T' (some j)).1 = zstar := by
    have hposT' := (hcoupleT'.1 j).1
    rw [hposT', hgroupT']
    exact hj
  -- the lone agent is on `zstar` in the combined instance
  have hdead0 : (run A (instCoins ωG ωc) (combCfg A n u) (t + 1) none).2.dead = true := by
    have h2 := (coupling_aux A m n hn ωG ωc u ū t hū h1 h2 hdead (t + 1)).2.2
    rw [h2]
    exact hdead
  have h2' : (run A (instCoins ωG ωc) (combCfg A n u) T' none).1 = zstar := by
    have hconst : (run A (instCoins ωG ωc) (combCfg A n u) (t + 1) none).1
        = (run A (instCoins ωG ωc) (combCfg A n u) T' none).1 := by
      by_cases hle : t + 1 ≤ T'
      · exact (run_dead_pos_const A (instCoins ωG ωc) (combCfg A n u) none (t + 1) T' hle hdead0).2
      · exact ((run_dead_pos_const A (instCoins ωG ωc) (combCfg A n u) none T' (t + 1) (by omega)
          (hdead' none)).2).symm
    exact hconst.symm.trans hzc
  exact hdis (some j) none (by simp) (h1'.trans (h2'.symm.trans rfl))

/-- **Corollary (no uniform deterministic algorithm), intermediate form.**  No uniform
deterministic algorithm solves terminating dispersion in the model `M_inv`.

This is the same statement as `no_deterministic_dispersion'`, but the hypothesis is stated
for the runs that carry the dummy agent: the isolated run of the group is `groupCfg`, whose
success condition also asks that no group agent ends on the node `0` of the dummy.  The
hypothesis is therefore *stronger* than "the algorithm solves dispersion" (see
`no_deterministic_dispersion'` for the statement in terms of the genuine instances, and the
dummy lemma for the transfer). -/
theorem no_deterministic_dispersion (Q : Type) (A : Algo Q Unit) :
    ¬ (∀ (m : ℕ) (u : ZMod (m + 1)),
        Succeeds A (combCfg (m := m) A (m + 1) u) (instCoins (m := m) (fun _ _ => ()) (fun _ => ()))
        ∧ Succeeds A (groupCfg (m := m) A (m + 1)) (instCoins (m := m) (fun _ _ => ()) (fun _ => ()))
        ∧ Succeeds A (loneCfg A (0 : ZMod 3)) (loneCoins (fun _ => ()))) := by
  intro hsucc
  -- Step 1: the lone agent, alone on a ring, terminates; let `t` be the last round of
  -- activity and `x` its displacement.
  obtain ⟨T, hT⟩ := (hsucc 0 0).2.2
  have hdeadT : (loneLine A (fun _ => ()) T).2.dead = true := by
    have h0 := hT 0
    rw [lone_ring_run A (fun _ => ()) 3 (0 : ZMod 3) T] at h0
    exact h0.1
  have hT1 : 1 ≤ T := by
    have h0 : (run A (loneCoins (fun _ => ())) (loneCfg A (0 : ZMod 3)) 0 0).2.dead = false := rfl
    by_contra hcon
    have : T = 0 := by omega
    subst this
    exact absurd (hT 0).1 (by rw [h0]; simp)
  set t := T - 1 with ht
  have hteq : (t + 1 : ℕ) = T := by omega
  have hdead0 : (loneLine A (fun _ => ()) (t + 1)).2.dead = true := by
    have h := hdeadT
    rw [← hteq] at h
    exact h
  set x : ℤ := (loneLine A (fun _ => ()) (t + 1)).1 with hxdef
  have hx1 : -(t + 1 : ℤ) ≤ x ∧ x ≤ (t + 1 : ℤ) := natAbs_bounds x (t + 1) (by
    rw [hxdef]
    exact loneLine_speed A (fun _ => ()) (t + 1))
  -- Step 2: a big group at node `0`.
  set m := 6 * (t + 1) + 4 with hm
  have hn3 : 2 * (3 * (t + 1) + 1) + 1 ≤ m + 1 := by omega
  obtain ⟨T2, hT2⟩ := (hsucc m 0).2.1
  -- the final positions of the group
  let S : Finset (ZMod (m + 1)) :=
    (Finset.univ : Finset (Fin m)).image
      fun j => (run A (instCoins (m := m) (fun _ _ => ()) (fun _ => ()))
        (groupCfg (m := m) A (m + 1)) T2 (some j)).1
  have hinj : Function.Injective
      (fun j : Fin m => (run A (instCoins (m := m) (fun _ _ => ()) (fun _ => ()))
        (groupCfg (m := m) A (m + 1)) T2 (some j)).1) := by
    intro j1 j2 heq
    by_contra hne
    have hne' : some j1 ≠ some j2 := by
      intro hh
      exact hne (Option.some.inj hh)
    have h1 := (hT2 (some j1)).2 (some j1) (some j2) hne'
    have heq' : (run A (instCoins (m := m) (fun _ _ => ()) (fun _ => ()))
        (groupCfg (m := m) A (m + 1)) T2 (some j1)).1
        = (run A (instCoins (m := m) (fun _ _ => ()) (fun _ => ()))
        (groupCfg (m := m) A (m + 1)) T2 (some j2)).1 := heq
    rw [heq'] at h1
    exact h1 rfl
  have hcardS : S.card = m := by
    show ((Finset.univ : Finset (Fin m)).image
        (fun j => (run A (instCoins (m := m) (fun _ _ => ()) (fun _ => ()))
          (groupCfg (m := m) A (m + 1)) T2 (some j)).1)).card = m
    rw [Finset.card_image_of_injOn (Set.injOn_of_injective hinj)]
    simp
  have hdummy0 : (run A (instCoins (m := m) (fun _ _ => ()) (fun _ => ()))
      (groupCfg (m := m) A (m + 1)) T2 none).1 = 0 := by
    have hst := run_dead_pos_const A (instCoins (m := m) (fun _ _ => ()) (fun _ => ()))
      (groupCfg (m := m) A (m + 1)) none 0 T2 (by omega) (by rfl)
    have h0 : (run A (instCoins (m := m) (fun _ _ => ()) (fun _ => ()))
        (groupCfg (m := m) A (m + 1)) 0 none).1 = 0 := rfl
    have hh := hst.2
    rw [h0] at hh
    exact hh.symm
  have h0not : (0 : ZMod (m + 1)) ∉ S := by
    intro h0
    obtain ⟨j, hj, hjeq⟩ := Finset.mem_image.mp (show (0 : ZMod (m + 1)) ∈
        (Finset.univ : Finset (Fin m)).image
          (fun j => (run A (instCoins (m := m) (fun _ _ => ()) (fun _ => ()))
            (groupCfg (m := m) A (m + 1)) T2 (some j)).1) from h0)
    have hne : none ≠ some j := by simp
    have h1 := (hT2 none).2 none (some j) hne
    rw [hdummy0] at h1
    rw [hjeq] at h1
    exact h1 rfl
  -- Step 2 (the pigeonhole): a final position far from `0`
  letI : NeZero (m + 1) := ⟨by omega⟩
  have hnear := card_near_zero (n := m + 1) (3 * (t + 1) + 1) hn3
  have hex : ∃ zstar ∈ S, rdist (m + 1) zstar 0 ≥ 3 * (t + 1) + 2 := by
    by_contra hcon
    have hsub : S ⊆ Finset.univ.filter fun y : ZMod (m + 1) => rdist (m + 1) y 0 ≤ 3 * (t + 1) + 1 := by
      intro y hy
      have hlt : rdist (m + 1) y 0 < 3 * (t + 1) + 2 := by
        by_contra hcon2
        exact hcon ⟨y, hy, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Nat.le_of_lt_succ hlt
    have hle := Finset.card_le_card hsub
    omega
  obtain ⟨zstar, hzstarS, hzfar⟩ := hex
  have hzfar' : 3 * (t + 1) + 2 ≤ zstar.val ∧ zstar.val + (3 * (t + 1) + 2) ≤ m + 1 := by
    have h := rdist_zero (n := m + 1) zstar
    rw [h] at hzfar
    have hmin := le_min_iff.mp (show 3 * (t + 1) + 2 ≤ min zstar.val (m + 1 - zstar.val) from hzfar)
    constructor
    · exact hmin.1
    · have hle2 := ZMod.val_le zstar
      omega
  -- Step 3: the combined instance: the lone agent starts at `u = zstar - x`.
  set ū : ℤ := (zstar.val : ℤ) - x with hūdef
  set u : ZMod (m + 1) := (ū : ZMod (m + 1)) with hudef
  have hfar1 : 2 * (t : ℤ) + 1 ≤ ū := by
    rw [hūdef]
    have h1 : (3 * (t + 1) + 2 : ℤ) ≤ (zstar.val : ℤ) := by exact_mod_cast hzfar'.1
    omega
  have hfar2 : ū + (2 * (t : ℤ) + 1) ≤ m + 1 := by
    rw [hūdef]
    have h1 : (zstar.val : ℤ) + (3 * (t + 1) + 2 : ℤ) ≤ m + 1 := by exact_mod_cast hzfar'.2
    omega
  -- the lone agent terminates on `zstar`
  have hzc : (run A (instCoins (m := m) (fun _ _ => ()) (fun _ => ()))
      (combCfg (m := m) A (m + 1) u) (t + 1) none).1 = zstar := by
    have hcouple := coupling_aux A m (m + 1) rfl (fun _ _ => ()) (fun _ => ()) u ū t rfl
        hfar1 hfar2 hdead0 (t + 1)
    have hpos := (hcouple.2).1
    rw [hpos]
    have hcast : ((zstar.val : ℤ) : ZMod (m + 1)) = zstar := by
      rw [Int.cast_natCast (R := ZMod (m + 1)) zstar.val]
      exact (ZMod.natCast_zmod_val zstar)
    have h1 : (u : ZMod (m + 1)) + ((loneLine A (fun _ => ()) (t + 1)).1 : ZMod (m + 1))
        = ((zstar.val : ℤ) : ZMod (m + 1)) := by
      have hu : (u : ZMod (m + 1))
          = (((zstar.val : ℤ) - (loneLine A (fun _ => ()) (t + 1)).1 : ℤ) : ZMod (m + 1)) := by
        simp only [hudef, hūdef, hxdef]
      rw [hu]
      rw [Int.cast_sub]
      ring
    rw [h1, hcast]
  -- the group agent on `zstar` and the lone agent are on the same node: a contradiction
  obtain ⟨j, hj⟩ : ∃ j : Fin m,
      (run A (instCoins (m := m) (fun _ _ => ()) (fun _ => ()))
        (groupCfg (m := m) A (m + 1)) T2 (some j)).1 = zstar := by
    obtain ⟨j, hj, hjeq⟩ := Finset.mem_image.mp (show zstar ∈ (Finset.univ : Finset (Fin m)).image
        (fun j => (run A (instCoins (m := m) (fun _ _ => ()) (fun _ => ()))
          (groupCfg (m := m) A (m + 1)) T2 (some j)).1) from hzstarS)
    exact ⟨j, hjeq⟩
  have hGdead : ∀ j : Fin m,
      (run A (instCoins (m := m) (fun _ _ => ()) (fun _ => ()))
        (groupCfg (m := m) A (m + 1)) T2 (some j)).2.dead = true :=
    fun j => (hT2 (some j)).1
  exact combined_run_fails A m (m + 1) rfl (fun _ _ => ()) (fun _ => ()) u ū t rfl hfar1 hfar2
    hdead0 zstar T2 hGdead ⟨j, hj⟩ hzc (hsucc m u).1

/-- **Corollary (no uniform deterministic algorithm).**  No uniform deterministic algorithm
solves terminating dispersion in the model `M_inv`: there are a number of agents, a ring and
an initial configuration on which the algorithm fails to disperse the agents.

This is the deterministic content of Theorem 1 of the report: the proof is the proof of
Theorem 1 with `σ = 1` (the algorithm succeeds on every instance).  The hypothesis is
`SolvesDet`: the algorithm succeeds on every *genuine* instance, that is, on every ring
`C_n` with `n ≥ 3`, from every initial configuration with `1 ≤ k ≤ n` agents, all alive and
in the initial state.  The instances used in the proof are the three genuine instances of the
report: the lone agent, the group of `n - 1` agents at node `0`, and the combined instance
(the group at node `0` and the lone agent at `u`); the facts about the group are transferred
to the isolated run of the group, which carries a dummy agent, by the dummy lemma
`groupCfg_eq_genuine`. -/
theorem no_deterministic_dispersion' (Q : Type) (A : Algo Q Unit) : ¬ SolvesDet A := by
  intro hsucc
  -- Step 1: the lone agent, alone on a ring, terminates; let `t` be the last round of
  -- activity and `x` its displacement.
  obtain ⟨T, hT⟩ := hsucc (Fin 1) 3 (fun _ => (0 : ZMod 3)) (by omega) (by simp) (by simp)
  have hdeadT : (loneLine A (fun _ => ()) T).2.dead = true := by
    have h0 := (hT 0).1
    have h0' : (run A (loneCoins (fun _ => ())) (loneCfg A (0 : ZMod 3)) T 0).2.dead = true := by
      exact h0
    rw [lone_ring_run A (fun _ => ()) 3 (0 : ZMod 3) T] at h0'
    exact h0'
  have hT1 : 1 ≤ T := by
    have h0 : (run A (fun _ _ => ()) (startCfg A (fun _ : Fin 1 => (0 : ZMod 3))) 0 0).2.dead = false := rfl
    by_contra hcon
    have : T = 0 := by omega
    subst this
    exact absurd ((hT 0).1) (by rw [h0]; simp)
  set t := T - 1 with ht
  have hteq : (t + 1 : ℕ) = T := by omega
  have hdead0 : (loneLine A (fun _ => ()) (t + 1)).2.dead = true := by
    have h := hdeadT
    rw [← hteq] at h
    exact h
  set x : ℤ := (loneLine A (fun _ => ()) (t + 1)).1 with hxdef
  have hx1 : -(t + 1 : ℤ) ≤ x ∧ x ≤ (t + 1 : ℤ) := natAbs_bounds x (t + 1) (by
    rw [hxdef]
    exact loneLine_speed A (fun _ => ()) (t + 1))
  -- Step 2: a big group at node `0`.
  set m := 6 * (t + 1) + 4 with hm
  have hn3 : 2 * (3 * (t + 1) + 1) + 1 ≤ m + 1 := by omega
  obtain ⟨T2, hT2⟩ := hsucc (Fin m) (m + 1) (fun _ => (0 : ZMod (m + 1)))
    (by omega) (by simp only [Fintype.card_fin]; omega) (by simp only [Fintype.card_fin]; omega)
  -- the final positions of the group: they are pairwise distinct, because the group
  -- disperses (the genuine instance)
  let S : Finset (ZMod (m + 1)) :=
    (Finset.univ : Finset (Fin m)).image
      fun j => (run A (fun _ _ => ()) (startCfg A (fun _ : Fin m => (0 : ZMod (m + 1)))) T2 j).1
  have hinj : Function.Injective
      (fun j : Fin m => (run A (fun _ _ => ()) (startCfg A (fun _ : Fin m => (0 : ZMod (m + 1)))) T2 j).1) := by
    intro j1 j2 heq
    by_contra hne
    have h1 := (hT2 j1).2 j1 j2 hne
    have heq' : (run A (fun _ _ => ()) (startCfg A (fun _ : Fin m => (0 : ZMod (m + 1)))) T2 j1).1
        = (run A (fun _ _ => ()) (startCfg A (fun _ : Fin m => (0 : ZMod (m + 1)))) T2 j2).1 := heq
    exact h1 heq'
  have hcardS : S.card = m := by
    show ((Finset.univ : Finset (Fin m)).image
        (fun j => (run A (fun _ _ => ()) (startCfg A (fun _ : Fin m => (0 : ZMod (m + 1)))) T2 j).1)).card = m
    rw [Finset.card_image_of_injOn (Set.injOn_of_injective hinj)]
    simp
  -- Step 2 (the pigeonhole): a final position far from `0`
  letI : NeZero (m + 1) := ⟨by omega⟩
  have hnear := card_near_zero (n := m + 1) (3 * (t + 1) + 1) hn3
  have hex : ∃ zstar ∈ S, rdist (m + 1) zstar 0 ≥ 3 * (t + 1) + 2 := by
    by_contra hcon
    have hsub : S ⊆ Finset.univ.filter fun y : ZMod (m + 1) => rdist (m + 1) y 0 ≤ 3 * (t + 1) + 1 := by
      intro y hy
      have hlt : rdist (m + 1) y 0 < 3 * (t + 1) + 2 := by
        by_contra hcon2
        exact hcon ⟨y, hy, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Nat.le_of_lt_succ hlt
    have hle := Finset.card_le_card hsub
    omega
  obtain ⟨zstar, hzstarS, hzfar⟩ := hex
  have hzfar' : 3 * (t + 1) + 2 ≤ zstar.val ∧ zstar.val + (3 * (t + 1) + 2) ≤ m + 1 := by
    have h := rdist_zero (n := m + 1) zstar
    rw [h] at hzfar
    have hmin := le_min_iff.mp (show 3 * (t + 1) + 2 ≤ min zstar.val (m + 1 - zstar.val) from hzfar)
    constructor
    · exact hmin.1
    · have hle2 := ZMod.val_le zstar
      omega
  -- Step 3: the combined instance: the lone agent starts at `u = zstar - x`.
  set ū : ℤ := (zstar.val : ℤ) - x with hūdef
  set u : ZMod (m + 1) := (ū : ZMod (m + 1)) with hudef
  have hfar1 : 2 * (t : ℤ) + 1 ≤ ū := by
    rw [hūdef]
    have h1 : (3 * (t + 1) + 2 : ℤ) ≤ (zstar.val : ℤ) := by exact_mod_cast hzfar'.1
    omega
  have hfar2 : ū + (2 * (t : ℤ) + 1) ≤ m + 1 := by
    rw [hūdef]
    have h1 : (zstar.val : ℤ) + (3 * (t + 1) + 2 : ℤ) ≤ m + 1 := by exact_mod_cast hzfar'.2
    omega
  -- the lone agent terminates on `zstar`
  have hzc : (run A (instCoins (m := m) (fun _ _ => ()) (fun _ => ()))
      (combCfg (m := m) A (m + 1) u) (t + 1) none).1 = zstar := by
    have hcouple := coupling_aux A m (m + 1) rfl (fun _ _ => ()) (fun _ => ()) u ū t rfl
        hfar1 hfar2 hdead0 (t + 1)
    have hpos := (hcouple.2).1
    rw [hpos]
    have hcast : ((zstar.val : ℤ) : ZMod (m + 1)) = zstar := by
      rw [Int.cast_natCast (R := ZMod (m + 1)) zstar.val]
      exact (ZMod.natCast_zmod_val zstar)
    have h1 : (u : ZMod (m + 1)) + ((loneLine A (fun _ => ()) (t + 1)).1 : ZMod (m + 1))
        = ((zstar.val : ℤ) : ZMod (m + 1)) := by
      have hu : (u : ZMod (m + 1))
          = (((zstar.val : ℤ) - (loneLine A (fun _ => ()) (t + 1)).1 : ℤ) : ZMod (m + 1)) := by
        simp only [hudef, hūdef, hxdef]
      rw [hu]
      rw [Int.cast_sub]
      ring
    rw [h1, hcast]
  -- the group agent on `zstar`, in the isolated run of the group: the dummy lemma transfers
  -- the final position of the group from the genuine run to the run with the dummy
  have hdummy := groupCfg_eq_genuine A m (m + 1) (fun _ _ => ()) (fun _ => ()) (fun _ _ => ())
    (fun _ _ => rfl)
  obtain ⟨j, hj, hjeq⟩ := Finset.mem_image.mp (show zstar ∈ (Finset.univ : Finset (Fin m)).image
      (fun j => (run A (fun _ _ => ()) (startCfg A (fun _ : Fin m => (0 : ZMod (m + 1)))) T2 j).1) from hzstarS)
  have hj' : (run A (instCoins (m := m) (fun _ _ => ()) (fun _ => ()))
      (groupCfg (m := m) A (m + 1)) T2 (some j)).1 = zstar := by
    rw [(hdummy T2 j).1, hjeq]
  have hGdead : ∀ j : Fin m,
      (run A (instCoins (m := m) (fun _ _ => ()) (fun _ => ()))
        (groupCfg (m := m) A (m + 1)) T2 (some j)).2.dead = true := by
    intro j
    have h := (hdummy T2 j).2
    rw [h]
    exact (hT2 j).1
  -- the combined instance is a genuine instance: the algorithm succeeds on it
  have hcomb : Succeeds A (combCfg (m := m) A (m + 1) u)
      (instCoins (m := m) (fun _ _ => ()) (fun _ => ())) := by
    have h := hsucc (Option (Fin m)) (m + 1)
      (fun i => match i with
        | none => u
        | some _ => (0 : ZMod (m + 1)))
      (by omega)
      (by simp only [Fintype.card_option, Fintype.card_fin]; omega)
      (by simp only [Fintype.card_option, Fintype.card_fin]; omega)
    have hcfg : startCfg A (fun i => match i with
        | none => u
        | some _ => (0 : ZMod (m + 1))) = combCfg (m := m) A (m + 1) u := by
      funext i
      cases i with
      | none => rfl
      | some j => rfl
    have hcoins : (fun _ _ => ()) = instCoins (m := m) (fun _ _ => ()) (fun _ => ()) := by
      funext i t
      cases i with
      | none => rfl
      | some j => rfl
    rw [hcfg, hcoins] at h
    exact h
  -- the group agent on `zstar` and the lone agent are on the same node: a contradiction
  exact combined_run_fails A m (m + 1) rfl (fun _ _ => ()) (fun _ => ()) u ū t rfl hfar1 hfar2
    hdead0 zstar T2 hGdead ⟨j, hj'⟩ hzc hcomb

/-! ## Correspondence with the human proof

| human proof (report `proof/dispersion-ring.md`, §3) | Lean declaration | status |
|---|---|---|
| Model `M_inv`: uniform rule, invisible terminated agents, oriented labelling | `Rule`, `Algo`, `view`, `step`, `run`, `Succeeds` | formalised |
| a genuine instance: `k` agents, all alive, in the initial state, at given nodes | `startCfg` | formalised |
| the algorithm solves terminating dispersion on every instance | `SolvesDet` | formalised |
| Step 1: the lone agent's run does not depend on `n` | `loneLine`, `loneLine_eq_run`, `lone_ring_run` | formalised |
| Step 2: the group of `n - 1` agents at node `0`; a final position far from `0` | `card_near_zero`, `card_val_le`, `card_val_ge` | formalised |
| Step 3: the combined instance `I`, the placement `u = z* - x`, `dist(u,0) ≥ 2t+1` | `combCfg`, `groupCfg`, `rdist`, `rdist_zero_ge` | formalised |
| the dummy agent of the isolated run of the group is invisible: the group behaves as in the instance of `k = n - 1` agents at node `0` | `view_dummy_invisible`, `groupCfg_eq_genuine` (the dummy lemma), `groupCfg_dummy_pos` | formalised |
| Coupling lemma (report, §3, Step 3) | `coupling` (and `coupling_aux`) | formalised |
| the balls of radius `t` around `0` and `u` are disjoint: no meeting | `no_meeting` (and `no_meeting_aux`) | formalised |
| the deterministic consequence: two agents end on `z*`, so `I` fails | `combined_run_fails` | formalised |
| Corollary: no uniform deterministic algorithm solves terminating dispersion in `M_inv` | `no_deterministic_dispersion'` (and `no_deterministic_dispersion`, the intermediate form in which the group carries the dummy agent) | formalised |
| the probabilistic bound `σ(A) ≤ 1/(1+p)`, `p > 0` | — | **not formalised** (needs measure theory: the law of the lone agent's termination round and the independence of the two coin families) |

The last row is the only part of Theorem 1 that is missing: the formalisation above is the
deterministic content of the theorem, obtained by running the report's proof with `σ = 1`.
The probabilistic argument itself (choosing `t` and `x` with `P(T ≤ t, D_T = x) ≥ σ/(2(2t+1))`
and using the independence of the two coin families) is a measure-theoretic argument that is
not formalised in this file.
-/

end MobilityMatters.Theorems.DispersionRingInvisible
