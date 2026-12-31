module

public import MobilityMatters.Assemble.UniformDeploymentAsync
public import MobilityMatters.Survey.UniformDeploymentGraphs.Places
public import Mathlib.Data.Finset.Functor

@[expose] public section

/-!
# `LogDeploy`: uniform deployment with `O(log n)` bits on asynchronous unidirectional rings

The definitions of the program and of its *ideal* run, shared by the proof files of
`Survey/UniformDeploymentGraphs/LogDeploy/`.  The program is the algorithm of
[Shibata2018Uniform] §3.2 (Algorithms 2–3: selection by halving with the IDs
`(distance to the next active node, number of follower nodes in between)`, then deployment
started by the leaders' messages), in the event engine `Assemble/UniformDeploymentAsync.lean`,
with three changes that make its proof local; none of them adds a capability of the agents:

1. **A barrier lap.**  A leader makes one more circuit of the ring before it informs its
   followers.  Then no follower leaves its home, and no agent halts, before every active agent
   has finished its last circuit (the source starts the deployment at once and says "it is
   obvious" that this does not disturb the selection).
2. **Targets from the leader's message.**  The leader tells each follower of its segment the
   number of edges to its target, `(⌊r n / k⌋ - δ) mod n` for the follower of rank `r` at
   distance `δ` from the base (the source sends `tBase` and lets the followers claim vacant
   target nodes one after the other; a follower waiting at home on a target node then makes a
   claimer skip it).  The message has `O(log n)` bits.
3. **The circuit is counted in edges** (the agents know `n`; the source counts `k` tokens), and
   the number of the circuit is kept (`AS.j`, `O(log n)` bits, used by the proofs only).

## The program (`astep`)

* `start` (the first action, at home): with `k = 1` halt; else start the first circuit.
* `lap`: one circuit; at each node update the record (`lapStep`): a node with a token and no
  agent staying there is **active**, one with a token and an agent is a **follower node**; each
  active node closes a **segment** `(length, follower nodes)`, the first one is the agent's own
  ID, the second the ID of the next active agent; `ident` (all segments equal to the own ID)
  and `isMin` (no segment smaller).  Back home (`n` edges): **leader** if `ident`; **active**
  for the next circuit if `isMin` and the own ID is smaller than the next one; else
  **follower**, staying at home.
* `barrier`: one more circuit (leaders).
* `inform`: walk to the next base; at the `t`-th token node met (`t ≤` the own follower
  count) broadcast the number of edges to the target of the rank-`t` follower; at the next
  token node halt (it is the next base).
* `follower`: wait at home for the message `m`; `m = 0`: halt; else `deploy`.
* `deploy`: `m` more edges, then halt.

## The ideal run

`act H j` is the set of the homes of the agents active in circuit `j` (`act H 0 = H`); a circuit
in which every active agent has the same ID (`Identical`) is the last (`finalLap`), its active
agents are the **leaders**.  `lapFold` is the record an agent with home `h` computes in circuit
`j` when its views are the ideal ones (`act H j` for the active nodes).
-/

namespace MobilityMatters.Survey.UniformDeploymentGraphs.LogDeploy

open MobilityMatters.Assemble.UniformDeploymentAsync
open MobilityMatters.Survey.UniformDeploymentGraphs.Places (offs)

/-! ## IDs and the record of a circuit -/

/-- The lexicographic order of IDs `(distance, follower nodes)`. -/
def idLt (x y : ℕ × ℕ) : Bool := decide (x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2 < y.2))

/-- The record an agent keeps during a circuit (and, reused, during the deployment). -/
structure LapRec where
  /-- the edges walked in this circuit (barrier: in this circuit; inform: from the base;
  deploy: the edges still to walk) -/
  s : ℕ
  /-- the distance from home of the last active node met (`0`: the home) -/
  a : ℕ
  /-- the follower nodes met since it (inform: the followers informed) -/
  f : ℕ
  /-- the segments closed so far, capped at `2` -/
  seg : ℕ
  /-- the agent's own ID -/
  own : ℕ × ℕ
  /-- the ID of the next active agent -/
  nxt : ℕ × ℕ
  /-- every segment closed so far has the own ID -/
  ident : Bool
  /-- no segment closed so far is smaller than the own ID -/
  isMin : Bool
  deriving DecidableEq

/-- The record at the start of a circuit. -/
def LapRec.fresh : LapRec := ⟨0, 0, 0, 0, (0, 0), (0, 0), true, true⟩

/-- **One node of a circuit**: the agent arrives at the node at distance `s + 1` from home, with
or without a token, with or without an agent staying there. -/
def lapStep (n : ℕ) (r : LapRec) (tok occ : Bool) : LapRec :=
  if r.s + 1 = n ∨ (tok = true ∧ occ = false) then
    { s := r.s + 1, a := r.s + 1, f := 0, seg := min (r.seg + 1) 2,
      own := if r.seg = 0 then (r.s + 1 - r.a, r.f) else r.own,
      nxt := if r.seg = 1 then (r.s + 1 - r.a, r.f) else r.nxt,
      ident := r.ident && decide ((r.s + 1 - r.a, r.f) =
        (if r.seg = 0 then (r.s + 1 - r.a, r.f) else r.own)),
      isMin := r.isMin && !idLt (r.s + 1 - r.a, r.f)
        (if r.seg = 0 then (r.s + 1 - r.a, r.f) else r.own) }
  else if tok then { r with s := r.s + 1, f := r.f + 1 } else { r with s := r.s + 1 }

/-- The decision at the end of a circuit. -/
inductive Decision where
  | leader
  | next
  | follower
  deriving DecidableEq

/-- **The decision** from the record of a full circuit. -/
def decideLap (r : LapRec) : Decision :=
  if r.ident then .leader else if r.isMin && idLt r.own r.nxt then .next else .follower

/-! ## The program -/

/-- The phases of an agent. -/
inductive Phase where
  | start
  | lap
  | follower
  | barrier
  | inform
  | deploy
  | halt
  deriving DecidableEq

instance : Fintype Phase :=
  ⟨{.start, .lap, .follower, .barrier, .inform, .deploy, .halt}, by intro x; cases x <;> simp⟩

/-- **The abstract state** of an agent: its phase, the number of its current circuit, and its
record. -/
structure AS where
  ph : Phase
  j : ℕ
  r : LapRec
  deriving DecidableEq

/-- The initial state. -/
def AS.init : AS := ⟨.start, 0, LapRec.fresh⟩

/-- The message for the follower of rank `t` at distance `δ` from its base: the number of edges
to its target `⌊t n / k⌋` from the base. -/
def stepsMsg (n k t δ : ℕ) : ℕ := (offs n k t + n - δ) % n

/-- **The program** on abstract states: from the state and the view (messages as numbers), the
new state, the message to broadcast, and whether to leave. -/
def astep (n k : ℕ) (x : AS) (v : AView ℕ) : AS × Option ℕ × Bool :=
  match x.ph with
  | .start =>
    if k ≤ 1 then (⟨.halt, 0, x.r⟩, none, false) else (⟨.lap, 0, LapRec.fresh⟩, none, true)
  | .lap =>
    if (lapStep n x.r v.token v.occupied).s = n then
      match decideLap (lapStep n x.r v.token v.occupied) with
      | .leader => (⟨.barrier, x.j, { lapStep n x.r v.token v.occupied with s := 0 }⟩, none, true)
      | .next => (⟨.lap, x.j + 1, LapRec.fresh⟩, none, true)
      | .follower => (⟨.follower, x.j, lapStep n x.r v.token v.occupied⟩, none, false)
    else (⟨.lap, x.j, lapStep n x.r v.token v.occupied⟩, none, true)
  | .follower =>
    match v.inbox with
    | [] => (x, none, false)
    | m :: _ =>
      if m = 0 then (⟨.halt, x.j, x.r⟩, none, false)
      else (⟨.deploy, x.j, { x.r with s := m }⟩, none, true)
  | .barrier =>
    if x.r.s + 1 = n then (⟨.inform, x.j, { x.r with s := 0, f := 0 }⟩, none, true)
    else (⟨.barrier, x.j, { x.r with s := x.r.s + 1 }⟩, none, true)
  | .inform =>
    if v.token then
      if x.r.f < x.r.own.2 then
        (⟨.inform, x.j, { x.r with s := x.r.s + 1, f := x.r.f + 1 }⟩,
          some (stepsMsg n k (x.r.f + 1) (x.r.s + 1)), true)
      else (⟨.halt, x.j, x.r⟩, none, false)
    else (⟨.inform, x.j, { x.r with s := x.r.s + 1 }⟩, none, true)
  | .deploy =>
    if x.r.s ≤ 1 then (⟨.halt, x.j, x.r⟩, none, false)
    else (⟨.deploy, x.j, { x.r with s := x.r.s - 1 }⟩, none, true)
  | .halt => (x, none, false)

/-! ## The program with its states numbered -/

/-- The bounded states: every number at most `n`, `seg ≤ 2`. -/
abbrev LS (n : ℕ) : Type :=
  Phase × Fin (n + 1) × Fin (n + 1) × Fin (n + 1) × Fin (n + 1) × Fin 3 ×
    Fin (n + 1) × Fin (n + 1) × Fin (n + 1) × Fin (n + 1) × Bool × Bool

/-- A number, capped at `n`. -/
def cap (n x : ℕ) : Fin (n + 1) := ⟨min x n, by omega⟩

/-- The abstract state of a bounded state. -/
def toA {n : ℕ} (x : LS n) : AS :=
  ⟨x.1, x.2.1, ⟨x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1,
    (x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.1), (x.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.1),
    x.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2⟩⟩

/-- The bounded state of an abstract state (numbers capped). -/
def ofA (n : ℕ) (x : AS) : LS n :=
  (x.ph, cap n x.j, cap n x.r.s, cap n x.r.a, cap n x.r.f, ⟨min x.r.seg 2, by omega⟩,
    cap n x.r.own.1, cap n x.r.own.2, cap n x.r.nxt.1, cap n x.r.nxt.2, x.r.ident, x.r.isMin)

/-- An abstract state is **bounded** when the numbering does not cap it. -/
def Bounded (n : ℕ) (x : AS) : Prop :=
  x.j ≤ n ∧ x.r.s ≤ n ∧ x.r.a ≤ n ∧ x.r.f ≤ n ∧ x.r.seg ≤ 2 ∧ x.r.own.1 ≤ n ∧
    x.r.own.2 ≤ n ∧ x.r.nxt.1 ≤ n ∧ x.r.nxt.2 ≤ n

/-- **The algorithm `LogDeploy`**: the program `astep` on the bounded states, numbered; the
messages are the numbers `0, …, n`. -/
noncomputable def logDeploy : AAlgorithm where
  states n _ := Fintype.card (LS n)
  msgs n _ := n + 1
  init n _ := Fintype.equivFin (LS n) (ofA n AS.init)
  halted n _ s := decide ((toA ((Fintype.equivFin (LS n)).symm s)).ph = .halt)
  step n k s v :=
    let out := astep n k (toA ((Fintype.equivFin (LS n)).symm s))
      ⟨v.token, v.occupied, v.inbox.map Fin.val⟩
    (Fintype.equivFin (LS n) (ofA n out.1), out.2.1.map (cap n), out.2.2)

/-! ## The ideal run -/

section Ideal

variable {n : ℕ}

/-- The clockwise distance from `a` to `b`. -/
def cw (a b : ZMod n) : ℕ := (b - a).val

/-- **The gap** of `a` in `A`: the least `d ∈ [1, n]` with `a + d ∈ A` (`n` when there is none,
and when `a` is the only node of `A`). -/
noncomputable def gap (A : Finset (ZMod n)) (a : ZMod n) : ℕ := by
  classical
  exact if h : ∃ d, 1 ≤ d ∧ d ≤ n ∧ a + (d : ZMod n) ∈ A then Nat.find h else n

/-- The number of nodes of `H` at distance `1, …, δ` from `a`. -/
noncomputable def tokCount (H : Finset (ZMod n)) (a : ZMod n) (δ : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 δ).filter fun d => a + (d : ZMod n) ∈ H).card

/-- The follower nodes of the segment of `a`: the homes strictly between `a` and the next active
node. -/
noncomputable def fol (H A : Finset (ZMod n)) (a : ZMod n) : ℕ := tokCount H a (gap A a - 1)

/-- **The ID** of the active node `a`. -/
noncomputable def ID (H A : Finset (ZMod n)) (a : ZMod n) : ℕ × ℕ := (gap A a, fol H A a)

/-- Every active node has the same ID. -/
def Identical (H A : Finset (ZMod n)) : Prop := ∀ a ∈ A, ∀ b ∈ A, ID H A a = ID H A b

/-- The active node `a` stays active: its ID is the least, and less than the next one's. -/
def Survives (H A : Finset (ZMod n)) (a : ZMod n) : Prop :=
  (∀ b ∈ A, idLt (ID H A b) (ID H A a) = false) ∧
    idLt (ID H A a) (ID H A (a + (gap A a : ZMod n))) = true

/-- **The active homes of circuit `j`.** -/
noncomputable def act (H : Finset (ZMod n)) : ℕ → Finset (ZMod n)
  | 0 => H
  | j + 1 => by
    classical
    exact if Identical H (act H j) then act H j else (act H j).filter (Survives H (act H j))

/-- **The last circuit**: the first one whose active nodes have identical IDs. -/
noncomputable def finalLap (H : Finset (ZMod n)) : ℕ := by
  classical
  exact if h : ∃ j, Identical H (act H j) then Nat.find h else 0

/-- **The leaders**: the active homes of the last circuit. -/
noncomputable def leaders (H : Finset (ZMod n)) : Finset (ZMod n) := act H (finalLap H)

/-- **The circuit in which `h` stops being active** (the last circuit for a leader). -/
noncomputable def elimLap (H : Finset (ZMod n)) (h : ZMod n) : ℕ := by
  classical
  exact if hh : ∃ j, h ∉ act H (j + 1) ∧ j < finalLap H then Nat.find hh else finalLap H

/-- The views of a circuit of the agent with home `h` when the active homes are `A`: a token on
the homes, an agent staying on the homes that are not active. -/
noncomputable def lapFold (n : ℕ) (H A : Finset (ZMod n)) (h : ZMod n) : ℕ → LapRec
  | 0 => LapRec.fresh
  | s + 1 => by
    classical
    exact lapStep n (lapFold n H A h s) (decide (h + ((s + 1 : ℕ) : ZMod n) ∈ H))
      (decide (h + ((s + 1 : ℕ) : ZMod n) ∈ H ∧ h + ((s + 1 : ℕ) : ZMod n) ∉ A))

/-- The distance back from `o` to the last leader at or before it. -/
noncomputable def back (H : Finset (ZMod n)) (o : ZMod n) : ℕ := by
  classical
  exact if h : ∃ e, e < n ∧ o - (e : ZMod n) ∈ leaders H then Nat.find h else 0

/-- **The leader of the segment** of `o` (`o` itself for a leader). -/
noncomputable def leaderOf (H : Finset (ZMod n)) (o : ZMod n) : ZMod n :=
  o - (back H o : ZMod n)

/-- **The rank** of `o` in its segment: the homes in `(leader, o]` (`0` for a leader). -/
noncomputable def rankOf (H : Finset (ZMod n)) (o : ZMod n) : ℕ :=
  tokCount H (leaderOf H o) (back H o)

/-- **The target** of the agent with home `o`: `⌊rank · n / k⌋` after its leader. -/
noncomputable def target (H : Finset (ZMod n)) (o : ZMod n) : ZMod n :=
  leaderOf H o + (offs n H.card (rankOf H o) : ZMod n)

/-- **The final node** of the agent with home `o`: the next base for a leader, the target for a
follower. -/
noncomputable def finalPos (H : Finset (ZMod n)) (o : ZMod n) : ZMod n := by
  classical
  exact if o ∈ leaders H then o + (gap (leaders H) o : ZMod n) else target H o

end Ideal

end MobilityMatters.Survey.UniformDeploymentGraphs.LogDeploy
