module

public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolImplementation

@[expose] public section

/-!
# Regression runs for the repaired discrepancy recovery of the Dobrev token protocol

Source: S. Dobrev, P. Flocchini, R. Královič, N. Santoro, *Exploring an unknown dangerous graph
using tokens*, TCS 472 (2013) 28–45 [Dobrev2013Tokens], Algorithm 3 lines 14–15 (p. 34): after a
failed check the agent backs up along the steps it actually took. Hub #3112 repaired
`TokensProtocolImplementation.bChk`/`bBack` accordingly (deviation 10 there) after #17 proved
(`TokensProtocolSafety.dobrevProtocol_not_solvesNative`) that the accepted #16 reading, which
backed up through the *expected* reverse ports, lets all four agents die on a six-node graph.

This file replays #17's schedule on the repaired protocol, in #17's native semantics
(`TokenPlaces.Step`), on #17's six-node graph and on its variant without the edge 5–2 (where
the old reading requested a port beyond the degree of node 5). The schedule selects agent 0 for
12 events, then agents 1, 2, 3 for 38 events each (126 events), with the black hole at node 2
and the homebase at node 0. Under #16 agent 1 entered the black hole right after the
discrepancy of event 48, and agents 2 and 3 followed. On both graphs, for the repaired protocol:

* the first 68 events of the schedule can be followed (`*_prefix_exists`), and after every
  native prefix that follows them agents 1, 2 and 3 are alive (`*_prefix_survives`);
* event 68 cannot: the schedule selects agent 2, which is in transit behind agent 1 (alive, left
  in transit at its last selection) on the same link, so the FIFO links give it no step
  (`*_schedule_blocked`). Hence no execution has #17's 126 selections (`*_no_execution_follows`),
  and the literal statement "no execution following the schedule loses all agents by event
  126" (`*_execution_survives`) holds only vacuously;
* the schedule made admissible (`adaptSel`: a blocked selection is replaced by the agent at the
  head of its queue; `*Adapted`, 126 events, `*Adapted_length`) can be followed for all 126
  events, and after every native prefix or execution that follows it agents 1, 2 and 3 are alive
  at event 126 (`*_adapted_prefix_exists`, `*_adapted_survives`, `*_adapted_execution_survives`).

Every statement goes through one replay of the run (`replay`, evaluated by `cbv`): a replay event
is a native step (`tick_sound`), and the native step of a selected agent is unique
(`tick_complete`, using that `Chosen` is functional), so the statements about *every* prefix are
not about one chosen run. The replay also checks that along these runs every requested token
operation is legal (the guard never fires) and every requested move is below the degree. The
replay machinery follows #17's (`TokensProtocolSafety`, private there), generalised over the graph.

| Source | Lean name | Status |
| --- | --- | --- |
| Alg. 3 l. 14–15 (p. 34), repair of #16 on #17's counterexample (graph with edge 5–2) | `six_prefix_exists`, `six_prefix_survives`, `six_adapted_prefix_exists`, `six_adapted_survives`, `six_adapted_execution_survives` | PROVED (these schedules only) |
| same, the literal 126-event schedule | `six_schedule_blocked`, `six_no_execution_follows`; `six_execution_survives` | PROVED; the last is VACUOUS (no such execution) |
| same, variant without edge 5–2 (old reading: port beyond the degree) | `variant_*`, the same eight theorems | PROVED (these schedules only); `variant_execution_survives` VACUOUS |
| Theorem 1 (p. 37), `SolvesNative` for the repaired protocol | — | NOT FORMALISED here (hub #17) |

These are regression facts about one schedule, not a correctness proof.
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensProtocolRegression

open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Papers.BlackHoleModel hiding Protocol
open TokenPlaces TokensProtocolImplementation

/-! ## A replay of the native semantics with the memory kept decoded -/

section Replay

variable {w : GraphInst} {k : ℕ}

/-- The fields of a configuration needed to replay a run in which every activated agent either
arrives from a link or is at a node with an empty wait set. -/
structure Snapshot (w : GraphInst) (k : ℕ) where
  pos : Fin k → Fin w.n
  entry : Fin k → Option (Fin w.D)
  status : Fin k → Status w.D
  mem : Fin k → Mem
  resources : Resources w k
  queue : Fin w.n × Fin w.D → List (Fin k)

/-- The snapshot of the initial configuration. -/
def start (w : GraphInst) (k : ℕ) : Snapshot w k :=
  ⟨fun _ => w.h, fun _ => none, fun _ => .here, fun _ => mem0,
    ⟨fun _ => 0, fun _ => 1, 0⟩, fun _ => []⟩

/-- A snapshot describes a configuration (all wait sets empty). -/
structure Matches (s : Snapshot w k) (c : Configuration w k) : Prop where
  pos : c.agents.pos = s.pos
  entry : c.agents.entry = s.entry
  status : c.agents.status = s.status
  state : c.agents.state = fun i => Encodable.encode (s.mem i)
  resources : c.resources = s.resources
  queue : c.queue = s.queue
  waitFor : c.waitFor = fun _ => ∅

/-- The initial configuration of `dobrevProtocol w` matches the snapshot `start w k`:
all agents are at the homebase `w.h` with entry `none`, status `.here` and decoded memory
`mem0`, the resources carry no placed tokens, every agent carries one token and nothing is
lost, every queue is empty, and every wait set is empty. -/
theorem matches_initial : Matches (start w k) (initial w k (dobrevProtocol w)) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The local view of an agent of a snapshot. -/
def view (s : Snapshot w k) (i : Fin k) : LocalView w.D :=
  ⟨w.G.degree (s.pos i), s.entry i, fun p => s.resources.places (s.pos i, p),
    s.resources.carry i⟩

/-- If `h : Matches s c`, then the local view of agent `i` in `c` is the snapshot view
`view s i`: the degree of `s.pos i`, the entry port `s.entry i`, the token counts
`s.resources.places (s.pos i, p)` at each port `p`, and the number carried by `i`. -/
theorem view_matches {s : Snapshot w k} {c : Configuration w k} (h : Matches s c) (i : Fin k) :
    localView c i = view s i := by
  unfold localView view
  rw [h.pos, h.entry, h.resources]

/-- An atomic step of the core rule with an empty wait set. -/
structure Atom where
  op : Option (Bool × Option ℕ)
  act : CAct
  next : Mem

/-- The raw core reply of an atom `a` with next-state code `s`: the token operation `a.op`,
the state `s`, the action `a.act`, an empty wait list `[]`, and no output `none`. -/
def Atom.raw (a : Atom) (s : ℕ) : CReply :=
  ⟨a.op, s, a.act, [], none⟩

/-- The core rule of agent `i` run on its decoded memory; `none` unless the reply has an empty
wait set and every requested move is below the degree. -/
def instruction (Δ : ℕ) (s : Snapshot w k) (i : Fin k) : Option Atom :=
  let u := forget (view s i)
  match exec w.n Δ u 256 (r4auto u (arrive u (s.mem i))) with
  | .act o .wait [] m => some ⟨o, .wait, m⟩
  | .act o (.go p) [] m =>
    if p < u.degree then some ⟨o, .go p, {m with pending := some p}⟩ else none
  | _ => none

/-- If `instruction Δ s i` returns `some a`, then the core rule on the encoded decoded
memory of agent `i` and the forgotten snapshot view `forget (view s i)` returns exactly
`a.raw (Encodable.encode a.next)`: the atom `a` is the core reply, with `a.next` encoded. -/
theorem instruction_core {Δ : ℕ} {s : Snapshot w k} {i : Fin k} {a : Atom}
    (h : instruction Δ s i = some a) :
    coreRule w.n Δ (Encodable.encode (s.mem i)) (forget (view s i)) =
      a.raw (Encodable.encode a.next) := by
  unfold instruction at h
  unfold coreRule
  rw [Encodable.encodek]
  dsimp only at h
  split at h
  · cases h
    simp_all [Atom.raw]
  · split at h
    · cases h
      simp_all [Atom.raw]
    · simp at h
  · simp at h

/-- The resources after agent `i`, standing at `s.pos i`, performs the token operation `op`.
`none` leaves `s.resources` unchanged. `some (put, p)` adds one token at `(s.pos i, p)`
when `put` is true and removes one otherwise, and sets the carried count of `i` to `0`
for a put and `1` for a take; all other places and carried counts are unchanged. -/
def updateResources (s : Snapshot w k) (i : Fin k)
    (op : Option (Bool × Place w.D)) : Resources w k :=
  let r := s.resources
  match op with
  | none => r
  | some (put, p) =>
    let z := (s.pos i, p)
    { r with places := Function.update r.places z (if put then r.places z + 1 else r.places z - 1)
             carry := Function.update r.carry i (if put then 0 else 1) }

/-- If the token operation `op` is legal for agent `i` at `s.pos i`, as checked by
`opOK (view s i) op = true`, then `updateResources s i op` is the `Chosen` result of
performing `op` from `s.resources` at `(s.pos i, p)` for the place `p` in `op`, and
`TokenChange i (s.pos i) s.resources (updateResources s i op)` holds. -/
theorem resources_legal (s : Snapshot w k) (i : Fin k) (op : Option (Bool × Place w.D))
    (h : opOK (view s i) op = true) :
    Chosen s.resources (updateResources s i op) i (s.pos i) op ∧
      TokenChange i (s.pos i) s.resources (updateResources s i op) := by
  obtain ⟨r, hc, ht⟩ := chosen_of_opOK s.resources i (s.pos i) (view s i)
    rfl (fun _ => rfl) rfl op h
  have hr : r = updateResources s i op := by
    rcases op with _ | ⟨_ | _, p⟩
    · exact hc
    · exact hc.2.2.2
    · exact hc.2.2
  rw [← hr]
  exact ⟨hc, ht⟩

/-- The snapshot after agent `i` performs the atom `a`, as decorated by `decorate w.D (a.raw 0)`:
`i`'s status becomes `afterAct (net w.G) (s.pos i)` of the action, its memory becomes
`a.next`, the resources become `updateResources s i` of the operation, and a `.go p` action
enqueues `i` at `(s.pos i, p)` when `p.val` is below the degree of `s.pos i` (otherwise the
queue is unchanged); every other agent is unchanged. -/
def applyAtom (s : Snapshot w k) (i : Fin k) (a : Atom) : Snapshot w k :=
  let r := decorate w.D (a.raw 0)
  { s with status := Function.update s.status i (afterAct (net w.G) (s.pos i) r.action)
           mem := Function.update s.mem i a.next
           resources := updateResources s i r.operation
           queue := match r.action with
            | .go p => if p.val < w.G.degree (s.pos i) then
                Function.update s.queue (s.pos i, p) (s.queue (s.pos i, p) ++ [i])
              else s.queue
            | _ => s.queue }

/-- A node step: the core reply must pass the guard (a legal operation). -/
def atomic (Δ : ℕ) (s : Snapshot w k) (i : Fin k) : Option (Snapshot w k) := do
  let a ← instruction Δ s i
  if opOK (view s i) (decorate w.D (a.raw 0)).operation then some (applyAtom s i a) else none

/-- The snapshot after agent `i` arrives at the neighbour of `s.pos i` through port `p`:
its position becomes `w.G.nbr (s.pos i) p`, its entry port becomes `some (w.G.rev (s.pos i) p)`,
its status becomes `.here`, and the head of the queue at `(s.pos i, p)` is dropped. -/
def land (s : Snapshot w k) (i : Fin k) (p : Fin w.D) : Snapshot w k :=
  let x := s.pos i
  { s with pos := Function.update s.pos i (w.G.nbr x p)
           entry := Function.update s.entry i (some (w.G.rev x p))
           status := Function.update s.status i .here
           queue := Function.update s.queue (x, p) (s.queue (x, p)).tail }

/-- The snapshot after agent `i`, travelling through port `p`, dies in the black hole:
its status becomes `.dead`, the head of the queue at `(s.pos i, p)` is dropped, its
carried token count becomes `0`, and that carried count is added to `resources.lost`. -/
def vanish (s : Snapshot w k) (i : Fin k) (p : Fin w.D) : Snapshot w k :=
  { s with status := Function.update s.status i .dead
           queue := Function.update s.queue (s.pos i, p) (s.queue (s.pos i, p)).tail
           resources := {s.resources with
             carry := Function.update s.resources.carry i 0
             lost := s.resources.lost + s.resources.carry i} }

/-- One event of the selected agent `i` with black hole `b`; the flag is the death flag. -/
def tick (Δ : ℕ) (b : Fin w.n) (s : Snapshot w k) (i : Fin k) : Option (Snapshot w k × Bool) :=
  match s.status i with
  | .here => (atomic Δ s i).map (·, false)
  | .transit p =>
    match s.queue (s.pos i, p) with
    | [] => none
    | j :: _ =>
      if j = i then
        if w.G.nbr (s.pos i) p = b then some (vanish s i p, true)
        else (atomic Δ (land s i p) i).map (·, false)
      else none
  | _ => none

/-- Soundness of one node step. If `hΔ : delta w = Δ`, `hm : Matches s c`, and
`atomic Δ s i = some t`, then there is a resource update `r` such that `r` is the
`Chosen` result of the token operation of `(dobrevProtocol w).rule` run on agent `i`'s
state and local view in `c`, `TokenChange i (c.agents.pos i) c.resources r` holds, and
`t` matches `compute c i r` of that reply. -/
theorem atomic_sound {Δ : ℕ} (hΔ : delta w = Δ) {s t : Snapshot w k} {c : Configuration w k}
    (i : Fin k) (hm : Matches s c) (h : atomic Δ s i = some t) :
    ∃ r, let a := (dobrevProtocol w).rule (c.agents.state i) (localView c i)
      Chosen c.resources r i (c.agents.pos i) a.operation ∧
      TokenChange i (c.agents.pos i) c.resources r ∧ Matches t (compute c i r a) := by
  unfold atomic at h
  cases hi : instruction Δ s i with
  | none => simp [hi] at h
  | some a =>
    simp only [hi, Option.bind_eq_bind, Option.bind] at h
    let raw := decorate w.D (a.raw 0)
    have hok : opOK (view s i) raw.operation = true := by
      by_contra hn
      simp [raw, hn] at h
    have ht : applyAtom s i a = t := by simpa [raw, hok] using h
    subst t
    let reply : Reply w := ⟨raw.operation, Encodable.encode a.next, raw.action, ∅, none⟩
    have hrule : (dobrevProtocol w).rule (c.agents.state i) (localView c i) = reply := by
      rw [hm.state, view_matches hm i, dobrevProtocol_uniform]
      dsimp only
      rw [hΔ, instruction_core hi, guard_passes]
      · rfl
      · exact hok
    obtain ⟨hc, ht⟩ := resources_legal s i raw.operation hok
    refine ⟨updateResources s i raw.operation, ?_⟩
    dsimp only
    rw [hrule]
    refine ⟨by simpa only [reply, hm.resources, hm.pos] using hc,
      by simpa only [hm.resources, hm.pos] using ht, ?_⟩
    have hmem : Function.update (fun j => Encodable.encode (s.mem j)) i (Encodable.encode a.next)
        = fun j => Encodable.encode (Function.update s.mem i a.next j) := by
      funext j
      by_cases hji : j = i
      · subst j; simp
      · simp [Function.update_of_ne hji]
    constructor <;> cases he : (decorate w.D (a.raw 0)).action <;>
      simp [compute, applyAtom, reply, raw, he, actStep, hm.pos, hm.entry, hm.status,
        hm.state, hm.queue, hm.waitFor, hmem, net]
    all_goals split <;> rfl

/-- If `hm : Matches s c` and the neighbour of `s.pos i` through port `p` is not the black
hole `b`, then the snapshot `land s i p` matches `delivered c b i p`, the native delivery
of agent `i` through `p` into a safe node. -/
theorem land_matches {b : Fin w.n} {s : Snapshot w k} {c : Configuration w k} (hm : Matches s c)
    (i : Fin k) (p : Fin w.D) (h : w.G.nbr (s.pos i) p ≠ b) :
    Matches (land s i p) (delivered c b i p) := by
  constructor <;> simp [land, delivered, arriveStep, hm.pos, hm.entry, hm.status,
    hm.state, hm.queue, hm.waitFor, hm.resources, net, h]

/-- If `hm : Matches s c` and the neighbour of `s.pos i` through port `p` is the black
hole `b`, then the snapshot `vanish s i p` matches `destroy c b i p`, the native
destruction of agent `i` on arrival through `p`. -/
theorem vanish_matches {b : Fin w.n} {s : Snapshot w k} {c : Configuration w k}
    (hm : Matches s c) (i : Fin k) (p : Fin w.D) (h : w.G.nbr (s.pos i) p = b) :
    Matches (vanish s i p) (destroy c b i p) := by
  constructor <;> simp [vanish, destroy, delivered, arriveStep, hm.pos, hm.entry,
    hm.status, hm.state, hm.queue, hm.waitFor, hm.resources, net, h]

/-- A replay event is a native step. -/
theorem tick_sound {Δ : ℕ} (hΔ : delta w = Δ) {b : Fin w.n} {s t : Snapshot w k}
    {c : Configuration w k} {i : Fin k} {fatal : Bool}
    (hm : Matches s c) (h : tick Δ b s i = some (t, fatal)) :
    ∃ d, Step b (dobrevProtocol w) c d i fatal ∧ Matches t d := by
  unfold tick at h
  cases hs : s.status i with
  | here =>
    simp only [hs, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨u, hu, rfl, rfl⟩ := h
    have enabled : Enabled c i := ⟨(congrFun hm.status i).trans hs,
      Or.inr (Or.inl (congrFun hm.waitFor i))⟩
    obtain ⟨r, hc, ht, hh⟩ := atomic_sound hΔ i hm hu
    exact ⟨_, Step.node c i r enabled hc ht, hh⟩
  | transit p =>
    have ht : c.agents.status i = .transit p := (congrFun hm.status i).trans hs
    cases hq : s.queue (s.pos i, p) with
    | nil => simp [hs, hq] at h
    | cons j rest =>
      by_cases hj : j = i
      · subst j
        have hqueue : c.queue (c.agents.pos i, p) = i :: rest := by
          simpa only [hm.queue, hm.pos] using hq
        by_cases hb : w.G.nbr (s.pos i) p = b
        · have black : w.G.nbr (c.agents.pos i) p = b := by
            rw [hm.pos]
            exact hb
          simp [hs, hq, hb] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨_, Step.death c i p rest ht hqueue black, vanish_matches hm i p hb⟩
        · have safe : w.G.nbr (c.agents.pos i) p ≠ b := by
            rw [hm.pos]
            exact hb
          have hmap : (atomic Δ (land s i p) i).map (·, false) = some (t, fatal) := by
            simpa [hs, hq, hb] using h
          obtain ⟨u, hu, rfl, rfl⟩ := Option.map_eq_some_iff.mp hmap
          obtain ⟨r, hc, hchange, hh⟩ := atomic_sound hΔ i (land_matches hm i p hb) hu
          have hp := delivered_pos c b i p safe
          rw [hp] at hc hchange
          exact ⟨_, Step.arrival c i p rest ht hqueue safe r hc hchange, hh⟩
      · simp [hs, hq, hj] at h
  | done _ => simp [hs] at h
  | dead => simp [hs] at h

/-- The protocol, not the scheduler, chooses the token operation: `Chosen` is functional. -/
theorem chosen_unique {r s₁ s₂ : Resources w k} {i : Fin k} {x : Fin w.n}
    {op : Option (Bool × Place w.D)} (h₁ : Chosen r s₁ i x op) (h₂ : Chosen r s₂ i x op) :
    s₁ = s₂ := by
  rcases op with _ | ⟨_ | _, p⟩ <;> simp only [Chosen] at h₁ h₂
  · rw [h₁, h₂]
  · rw [h₁.2.2.2, h₂.2.2.2]
  · rw [h₁.2.2, h₂.2.2]

/-- The native step of the selected agent is the replay event: the death flag and the next
configuration are determined. -/
theorem tick_complete {Δ : ℕ} (hΔ : delta w = Δ) {b : Fin w.n} {s t : Snapshot w k}
    {c d : Configuration w k} {i : Fin k} {fatal fatal' : Bool}
    (hm : Matches s c) (h : tick Δ b s i = some (t, fatal))
    (hs : Step b (dobrevProtocol w) c d i fatal') : fatal' = fatal ∧ Matches t d := by
  have hst : c.agents.status i = s.status i := congrFun hm.status i
  cases hs with
  | delay _ asleep notTransit =>
    exfalso
    unfold tick at h
    cases hx : s.status i with
    | here => exact asleep ⟨hst.trans hx, Or.inr (Or.inl (congrFun hm.waitFor i))⟩
    | transit p => exact notTransit p (hst.trans hx)
    | done _ => simp [hx] at h
    | dead => simp [hx] at h
  | node _ r enabled hc _ =>
    have hx : s.status i = .here := hst.symm.trans enabled.1
    unfold tick at h
    simp only [hx, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨u, hu, rfl, rfl⟩ := h
    obtain ⟨r', hc', _, hmt⟩ := atomic_sound hΔ i hm hu
    rw [chosen_unique hc hc']
    exact ⟨rfl, hmt⟩
  | arrival _ p tail htr hfifo safe r hc _ =>
    have hx : s.status i = .transit p := hst.symm.trans htr
    have hq : s.queue (s.pos i, p) = i :: tail := by
      rw [← hm.queue, ← hm.pos]
      exact hfifo
    have hb : w.G.nbr (s.pos i) p ≠ b := by
      rw [← hm.pos]
      exact safe
    unfold tick at h
    have hmap : (atomic Δ (land s i p) i).map (·, false) = some (t, fatal) := by
      simpa [hx, hq, hb] using h
    obtain ⟨u, hu, rfl, rfl⟩ := Option.map_eq_some_iff.mp hmap
    obtain ⟨r', hc', _, hmt⟩ := atomic_sound hΔ i (land_matches hm i p hb) hu
    rw [delivered_pos c b i p safe] at hc'
    rw [chosen_unique hc hc']
    exact ⟨rfl, hmt⟩
  | death _ p tail htr hfifo black =>
    have hx : s.status i = .transit p := hst.symm.trans htr
    have hq : s.queue (s.pos i, p) = i :: tail := by
      rw [← hm.queue, ← hm.pos]
      exact hfifo
    have hb : w.G.nbr (s.pos i) p = b := by
      rw [← hm.pos]
      exact black
    unfold tick at h
    simp [hx, hq, hb] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, vanish_matches hm i p hb⟩

/-- Replay a list of selections; `none` as soon as an event is not a replayable step. -/
def replay (Δ : ℕ) (b : Fin w.n) : List (Fin k) → Snapshot w k → Option (Snapshot w k)
  | [], s => some s
  | i :: rest, s =>
    match tick Δ b s i with
    | none => none
    | some (t, _) => replay Δ b rest t

/-- Agent `j` of a snapshot is not dead. -/
def alive (s : Snapshot w k) (j : Fin k) : Bool :=
  match s.status j with
  | .dead => false
  | _ => true

/-- The Boolean check of a regression run: the replay succeeds and the agents `js` are alive. -/
def survives (Δ : ℕ) (b : Fin w.n) (sel js : List (Fin k)) : Bool :=
  match replay Δ b sel (start w k) with
  | none => false
  | some s => js.all (alive s)

/-- Soundness of `alive` under a matching snapshot: if `hm : Matches s c` and
`alive s j = true`, then agent `j` is not dead in `c`, i.e.
`c.agents.status j ≠ .dead`. The hypothesis `h` rules out `s.status j = .dead`
(the only case in which `alive` returns `false`), and `hm.status` transfers the
status from `s` to `c`. -/
theorem alive_sound {s : Snapshot w k} {c : Configuration w k} (hm : Matches s c) {j : Fin k}
    (h : alive s j = true) : c.agents.status j ≠ .dead := by
  rw [hm.status]
  intro hd
  simp [alive, hd] at h

/-- Soundness of the replay: the run exists as a prefix of native steps. -/
theorem replay_sound {Δ : ℕ} (hΔ : delta w = Δ) {b : Fin w.n} :
    ∀ (sel : List (Fin k)) {s s' : Snapshot w k} {c : Configuration w k},
      Matches s c → replay Δ b sel s = some s' →
      ∃ (cs : ℕ → Configuration w k) (fatal : ℕ → Bool), cs 0 = c ∧
        (∀ t (ht : t < sel.length), Step b (dobrevProtocol w) (cs t) (cs (t + 1)) sel[t] (fatal t)) ∧
        Matches s' (cs sel.length)
  | [], s, s', c, hm, h => by
    simp only [replay, Option.some.injEq] at h
    subst h
    exact ⟨fun _ => c, fun _ => false, rfl, fun t ht => absurd ht (Nat.not_lt_zero t), hm⟩
  | i :: rest, s, s', c, hm, h => by
    simp only [replay] at h
    cases htk : tick Δ b s i with
    | none => simp [htk] at h
    | some ev =>
      obtain ⟨t, f⟩ := ev
      rw [htk] at h
      obtain ⟨d, hstep, hd⟩ := tick_sound hΔ hm htk
      obtain ⟨cs, fs, h0, hsteps, hend⟩ := replay_sound hΔ rest hd h
      refine ⟨fun n => match n with | 0 => c | n + 1 => cs n,
        fun n => match n with | 0 => f | n + 1 => fs n, rfl, ?_, hend⟩
      intro n hn
      cases n with
      | zero =>
        show Step b (dobrevProtocol w) c (cs 0) i f
        rw [h0]
        exact hstep
      | succ n =>
        have := hsteps n (by simpa using hn)
        simpa [List.getElem_cons_succ] using this

/-- Completeness of the replay: every prefix of native steps with these selections is the
replayed run. -/
theorem replay_complete {Δ : ℕ} (hΔ : delta w = Δ) {b : Fin w.n} :
    ∀ (sel : List (Fin k)) {s s' : Snapshot w k} (cs : ℕ → Configuration w k)
      (fatal : ℕ → Bool), Matches s (cs 0) → replay Δ b sel s = some s' →
      (∀ t (ht : t < sel.length), Step b (dobrevProtocol w) (cs t) (cs (t + 1)) sel[t] (fatal t)) →
      Matches s' (cs sel.length)
  | [], s, s', cs, fatal, hm, h, _ => by
    simp only [replay, Option.some.injEq] at h
    subst h
    exact hm
  | i :: rest, s, s', cs, fatal, hm, h, hsteps => by
    simp only [replay] at h
    cases htk : tick Δ b s i with
    | none => simp [htk] at h
    | some ev =>
      obtain ⟨t, f⟩ := ev
      rw [htk] at h
      have h0 := hsteps 0 (by simp)
      obtain ⟨_, hd⟩ := tick_complete hΔ hm htk h0
      have := replay_complete hΔ rest (fun n => cs (n + 1)) (fun n => fatal (n + 1)) hd h
        (fun n hn => by
          have := hsteps (n + 1) (by simpa using hn)
          simpa [Nat.add_assoc, Nat.add_comm 1, List.getElem_cons_succ] using this)
      simpa [Nat.add_comm] using this

/-- The regression statement for one graph, schedule and black hole: the schedule can be
followed for its whole length, and every native prefix that follows it ends with a live agent. -/
theorem regression_of_survives {Δ : ℕ} (hΔ : delta w = Δ) {b : Fin w.n} (sel js : List (Fin k))
    (h : survives Δ b sel js = true) :
    (∃ (cs : ℕ → Configuration w k) (fatal : ℕ → Bool), cs 0 = initial w k (dobrevProtocol w) ∧
        ∀ t (ht : t < sel.length), Step b (dobrevProtocol w) (cs t) (cs (t + 1)) sel[t] (fatal t)) ∧
      ∀ (cs : ℕ → Configuration w k) (fatal : ℕ → Bool), cs 0 = initial w k (dobrevProtocol w) →
        (∀ t (ht : t < sel.length), Step b (dobrevProtocol w) (cs t) (cs (t + 1)) sel[t] (fatal t)) →
        ∀ j ∈ js, (cs sel.length).agents.status j ≠ .dead := by
  unfold survives at h
  cases hr : replay Δ b sel (start w k) with
  | none => simp [hr] at h
  | some s =>
    rw [hr] at h
    refine ⟨?_, ?_⟩
    · obtain ⟨cs, fs, h0, hsteps, _⟩ := replay_sound hΔ sel matches_initial hr
      exact ⟨cs, fs, h0, hsteps⟩
    · intro cs fatal h0 hsteps j hj
      have hm0 : Matches (start w k) (cs 0) := h0 ▸ matches_initial
      exact alive_sound (replay_complete hΔ sel cs fatal hm0 hr hsteps) (List.all_eq_true.mp h j hj)

/-- The same for executions whose first selections are `sel`. -/
theorem execution_of_survives {Δ : ℕ} (hΔ : delta w = Δ) {b : Fin w.n} (sel js : List (Fin k))
    (h : survives Δ b sel js = true) (e : Execution w k b (dobrevProtocol w))
    (hsel : ∀ t (ht : t < sel.length), e.selected t = sel[t]) :
    ∀ j ∈ js, (e.config sel.length).agents.status j ≠ .dead :=
  (regression_of_survives hΔ sel js h).2 e.config e.death e.starts
    (fun t ht => by rw [← hsel t ht]; exact e.next t)

/-- Agent `i` is in transit but not at the head of the FIFO queue of its link. -/
def isBlocked (s : Snapshot w k) (i : Fin k) : Bool :=
  match s.status i with
  | .transit p =>
    match s.queue (s.pos i, p) with
    | j :: _ => decide (j ≠ i)
    | [] => true
  | _ => false

/-- A blocked agent has no native step (no delay either: it is in transit). -/
theorem blocked_no_step {b : Fin w.n} {s : Snapshot w k} {c d : Configuration w k} {i : Fin k}
    {f : Bool} (hm : Matches s c) (h : isBlocked s i = true)
    (hs : Step b (dobrevProtocol w) c d i f) : False := by
  have hst : c.agents.status i = s.status i := congrFun hm.status i
  unfold isBlocked at h
  cases hs with
  | delay _ _ notTransit =>
    cases hx : s.status i with
    | transit p => exact notTransit p (hst.trans hx)
    | here => simp [hx] at h
    | done _ => simp [hx] at h
    | dead => simp [hx] at h
  | node _ _ enabled _ _ =>
    have hx : s.status i = .here := hst.symm.trans enabled.1
    simp [hx] at h
  | arrival _ p tail htr hfifo _ _ _ _ =>
    have hx : s.status i = .transit p := hst.symm.trans htr
    have hq : s.queue (s.pos i, p) = i :: tail := by
      rw [← hm.queue, ← hm.pos]
      exact hfifo
    simp [hx, hq] at h
  | death _ p tail htr hfifo _ =>
    have hx : s.status i = .transit p := hst.symm.trans htr
    have hq : s.queue (s.pos i, p) = i :: tail := by
      rw [← hm.queue, ← hm.pos]
      exact hfifo
    simp [hx, hq] at h

/-- After the selections `pre`, agent `i` is blocked. -/
def blockedAfter (Δ : ℕ) (b : Fin w.n) (pre : List (Fin k)) (i : Fin k) : Bool :=
  match replay Δ b pre (start w k) with
  | none => false
  | some s => isBlocked s i

/-- If agent `i` is blocked after `pre`, no native prefix following `pre` continues with `i`. -/
theorem no_step_of_blocked {Δ : ℕ} (hΔ : delta w = Δ) {b : Fin w.n} (pre : List (Fin k))
    (i : Fin k) (h : blockedAfter Δ b pre i = true) (cs : ℕ → Configuration w k)
    (fatal : ℕ → Bool) (h0 : cs 0 = initial w k (dobrevProtocol w))
    (hsteps : ∀ t (ht : t < pre.length),
      Step b (dobrevProtocol w) (cs t) (cs (t + 1)) pre[t] (fatal t))
    {d : Configuration w k} {f : Bool} :
    ¬ Step b (dobrevProtocol w) (cs pre.length) d i f := by
  intro hs
  unfold blockedAfter at h
  cases hr : replay Δ b pre (start w k) with
  | none => simp [hr] at h
  | some s =>
    rw [hr] at h
    have hm0 : Matches (start w k) (cs 0) := h0 ▸ matches_initial
    exact blocked_no_step (replay_complete hΔ pre cs fatal hm0 hr hsteps) h hs

/-- The scheduled agent, or, if it is blocked in transit, the agent at the head of its queue. -/
def headOf (s : Snapshot w k) (i : Fin k) : Fin k :=
  match s.status i with
  | .transit p =>
    match s.queue (s.pos i, p) with
    | j :: _ => j
    | [] => i
  | _ => i

/-- A schedule made admissible: each selection is replaced by `headOf` (the agent ahead of it on
its link when it is blocked); the list stops at the first event that cannot be replayed. -/
def adaptSel (Δ : ℕ) (b : Fin w.n) : List (Fin k) → Snapshot w k → List (Fin k)
  | [], _ => []
  | i :: rest, s =>
    match tick Δ b s (headOf s i) with
    | none => [headOf s i]
    | some (t, _) => headOf s i :: adaptSel Δ b rest t

end Replay

/-! ## #17's schedule -/

/-- Agent 0 for 12 events, then agents 1, 2, 3 for 38 events each (#17, notes of 8 Dec). -/
def selections : List (Fin 4) :=
  List.replicate 12 0 ++ List.replicate 38 1 ++ List.replicate 38 2 ++ List.replicate 38 3

/-- `selections` has length `126`: `12` copies of `0` followed by `38` copies
of each of `1`, `2` and `3`, so `12 + 38 + 38 + 38 = 126`. -/
theorem selections_length : selections.length = 126 := by simp [selections]

/-- The black hole of #17's run. -/
abbrev hole : Fin 6 := 2

/-- The root of the routes certifying two-connectivity after deleting node `z`. -/
def root (z : Fin 6) : Fin 6 := if z = 0 then 1 else 0

/-! ## The six-node graph of #17 -/

/-- The degree of each node of the six-node graph of #17, in node order
`0, 1, 2, 3, 4, 5`: nodes `0`, `1`, `2` and `5` have degree `3`, and nodes
`3` and `4` have degree `2`. Every entry is at most `3`, the bound `D` of
`sixGraph`. -/
def degrees : Fin 6 → ℕ := ![3, 3, 3, 2, 2, 3]
 /-- The neighbour reached from node `x` through port `p` of `x` in the
six-node graph of #17: node `0` goes to `1, 2, 3`, node `1` to `0, 4, 2`,
node `2` to `0, 1, 5`, node `3` to `0, 5`, node `4` to `5, 1` and node `5`
to `4, 3, 2`, by port `0, 1, 2` in that order. Entries with
`p.val >= degrees x` (the third entry of nodes `3` and `4`) are unused
placeholders, since such ports are invalid at those nodes. -/
def neighbours : Fin 6 → Fin 3 → Fin 6 :=
  ![![1, 2, 3], ![0, 4, 2], ![0, 1, 5], ![0, 5, 0], ![5, 1, 0], ![4, 3, 2]]
 /-- The reverse port in the six-node graph of #17: for a valid port `p` of
node `x`, `reversePorts x p` is the port of `neighbours x p` through which
`x` is reached. The entries are, by node, `![0, 0, 0]`, `![0, 1, 1]`,
`![1, 2, 2]`, `![2, 1, 0]`, `![0, 1, 0]` and `![0, 1, 2]`. Entries with
`p.val >= degrees x` are unused placeholders. -/
def reversePorts : Fin 6 → Fin 3 → Fin 3 :=
  ![![0, 0, 0], ![0, 1, 1], ![1, 2, 2], ![2, 1, 0], ![0, 1, 0], ![0, 1, 2]]

/-- The six-node `PortGraph` of #17 on `Fin 6` with bound `D = 3`, bundling
`degrees` as `degree`, `neighbours` as `nbr` and `reversePorts` as `rev`.
The fields `degree_le`, `nbr_inj`, `rev_valid` and `rev_spec` are the
`PortGraph` axioms for this table, discharged by `decide`. -/
def sixGraph : PortGraph (Fin 6) 3 where
  degree := degrees
  degree_le := by decide
  nbr := neighbours
  nbr_inj := by decide
  rev := reversePorts
  rev_valid := by decide
  rev_spec := by decide

/-- A route to the root in each one-node deletion, indexed by deleted node and start. -/
def routes : Fin 6 → Fin 6 → List (Fin 3) :=
  ![![[], [], [1], [1, 0, 1], [1], [0, 1]], ![[], [], [0], [0], [0, 1, 0], [1, 0]],
    ![[], [0], [], [0], [1, 0], [1, 0]], ![[], [0], [0], [], [1, 0], [2, 0]],
    ![[], [0], [0], [0], [], [1, 0]], ![[], [0], [0], [0], [1, 0], []]]

/-- Whether the port list `ps` leads from `x` to `root z` while avoiding the
deleted node `z` in the six-node graph. The empty list is accepted exactly
when `x = root z`; a head port `p` is accepted exactly when `x ≠ z`, the
neighbour `neighbours x p` is different from `z`, and `p` is valid at `x`
(`p.val < degrees x`), and the remaining ports are checked from that
neighbour. -/
def routeOK (z : Fin 6) (x : Fin 6) : List (Fin 3) → Bool
  | [] => decide (x = root z)
  | p :: ps =>
    let y := neighbours x p
    decide (x ≠ z ∧ y ≠ z ∧ p.val < degrees x) && routeOK z y ps

/-- Soundness of `routeOK`: if `routeOK z x ps = true`, then there is a
`Relation.ReflTransGen` chain from `x` to `root z` whose steps
`a → b` satisfy `a ≠ z`, `b ≠ z` and `Adj sixGraph a b`. Each checked port
contributes one such step, and the empty list contributes the reflexive step
at `root z`. -/
theorem route_sound (z x : Fin 6) (ps : List (Fin 3)) (h : routeOK z x ps = true) :
    Relation.ReflTransGen (fun a b => a ≠ z ∧ b ≠ z ∧ Adj sixGraph a b) x (root z) := by
  induction ps generalizing x with
  | nil =>
    have he : x = root z := of_decide_eq_true h
    subst he
    exact .refl
  | cons p ps ih =>
    simp only [routeOK, Bool.and_eq_true, decide_eq_true_eq] at h
    exact Relation.ReflTransGen.head ⟨h.1.1, h.1.2.1, ⟨p, h.1.2.2, rfl⟩⟩ (ih _ h.2)

/-- #17's six-node instance, homebase 0. -/
abbrev sixInst : GraphInst where
  n := 6
  D := 3
  G := sixGraph
  h := 0
  noLoops := by unfold NoLoops; decide
  twoConnected := by
    refine ⟨by decide, ?_⟩
    intro z x y hx hy
    have h : ∀ z x, x ≠ z → routeOK z x (routes z x) = true := by decide
    apply (route_sound z x _ (h z x hx)).trans
    refine Relation.ReflTransGen.mono ?_ (root z) y (route_sound z y _ (h z y hy)).swap
    intro a b he
    obtain ⟨ha, hb, p, hp, e⟩ := he
    exact ⟨hb, ha, sixGraph.rev b p, e ▸ sixGraph.rev_valid b p hp,
      e ▸ sixGraph.rev_spec b p hp⟩

/-- The degree bound `delta sixInst` is `3`: every degree in `sixGraph` is at
most `3`, and node `0` attains degree `3`. -/
theorem delta_six : delta sixInst = 3 := by
  unfold delta
  exact le_antisymm (Finset.sup_le fun x _ => sixGraph.degree_le x)
    (Finset.le_sup (f := sixInst.G.degree) (Finset.mem_univ (0 : Fin 6)))

/-- The first 68 events of #17's schedule (agent 0 for 12 events, agent 1 for 38, agent 2 for
18). -/
abbrev sixPre : List (Fin 4) := selections.take 68

/-- #17's schedule made admissible on #17's graph (`adaptSel`): sixAdapted_length shows it has all
126 events. -/
def sixAdapted : List (Fin 4) := adaptSel (w := sixInst) 3 hole selections (start sixInst 4)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
/-- The first `68` events of #17's schedule replay on `sixInst` with black
hole `hole`: `survives 3 hole sixPre [1, 2, 3] = true`, so the replay of
`sixPre` from `start sixInst 4` succeeds and agents `1`, `2` and `3` are
alive in the final snapshot. -/
theorem six_pre_checked : survives (w := sixInst) 3 hole sixPre [1, 2, 3] = true := by cbv

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
/-- After the first `68` events of #17's schedule on `sixInst` with black
hole `hole`, agent `2` is blocked: `blockedAfter 3 hole sixPre 2 = true`,
i.e. the replay of `sixPre` succeeds and `isBlocked` holds of agent `2` in
the final snapshot. -/
theorem six_blocked_checked : blockedAfter (w := sixInst) 3 hole sixPre 2 = true := by cbv

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
/-- The admissible schedule `sixAdapted` replays on `sixInst` with black hole
`hole`: `survives 3 hole sixAdapted [1, 2, 3] = true`, so the replay of
`sixAdapted` from `start sixInst 4` succeeds and agents `1`, `2` and `3`
are alive in the final snapshot. -/
theorem six_adapted_checked : survives (w := sixInst) 3 hole sixAdapted [1, 2, 3] = true := by cbv

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem sixAdapted_length : sixAdapted.length = 126 := by cbv

/-- On #17's graph, the repaired protocol can follow the first 68 events of #17's schedule. -/
theorem six_prefix_exists :
    ∃ (cs : ℕ → Configuration sixInst 4) (fatal : ℕ → Bool),
      cs 0 = initial sixInst 4 (dobrevProtocol sixInst) ∧
      ∀ t (ht : t < sixPre.length),
        Step hole (dobrevProtocol sixInst) (cs t) (cs (t + 1)) sixPre[t] (fatal t) :=
  (regression_of_survives delta_six sixPre [1, 2, 3] six_pre_checked).1

/-- **Regression, literal schedule.** On #17's graph, after any native prefix that follows the first
68 events of #17's schedule, agents 1, 2 and 3 are not dead. (Under #16, agent 1 entered the
black hole by the expected reverse port of `bBack` right after the discrepancy of event 48.) -/
theorem six_prefix_survives (cs : ℕ → Configuration sixInst 4) (fatal : ℕ → Bool)
    (h0 : cs 0 = initial sixInst 4 (dobrevProtocol sixInst))
    (hsteps : ∀ t (ht : t < sixPre.length),
      Step hole (dobrevProtocol sixInst) (cs t) (cs (t + 1)) sixPre[t] (fatal t)) :
    ∀ j ∈ ([1, 2, 3] : List (Fin 4)), (cs 68).agents.status j ≠ .dead :=
  (regression_of_survives delta_six sixPre [1, 2, 3] six_pre_checked).2 cs fatal h0 hsteps

/-- At event 68 #17's schedule selects agent 2, which is then in transit behind agent 1 on the same
link (agent 1, alive, was left in transit at its last selection): the selection has no native
step, so the literal schedule cannot be followed further. -/
theorem six_schedule_blocked (cs : ℕ → Configuration sixInst 4) (fatal : ℕ → Bool)
    (h0 : cs 0 = initial sixInst 4 (dobrevProtocol sixInst))
    (hsteps : ∀ t (ht : t < sixPre.length),
      Step hole (dobrevProtocol sixInst) (cs t) (cs (t + 1)) sixPre[t] (fatal t))
    (d : Configuration sixInst 4) (f : Bool) :
    ¬ Step hole (dobrevProtocol sixInst) (cs 68) d 2 f :=
  no_step_of_blocked delta_six sixPre 2 six_blocked_checked cs fatal h0 hsteps

/-- Hence no execution of the repaired protocol has #17's 126 selections; in particular none loses
all agents by event 126 following it (this half is vacuous; the content is in `six_prefix_survives`
and `six_adapted_survives`). -/
theorem six_no_execution_follows (e : Execution sixInst 4 hole (dobrevProtocol sixInst))
    (hsel : ∀ t (ht : t < selections.length), e.selected t = selections[t]) : False := by
  have hlen : selections.length = 126 := selections_length
  have hpre : ∀ t (ht : t < sixPre.length),
      Step hole (dobrevProtocol sixInst) (e.config t) (e.config (t + 1)) sixPre[t] (e.death t) := by
    intro t ht
    have ht' : t < selections.length := by
      simp only [sixPre, List.length_take] at ht
      omega
    rw [List.getElem_take, ← hsel t ht']
    exact e.next t
  have h68 : e.selected 68 = 2 := by
    rw [hsel 68 (by omega)]
    rfl
  exact six_schedule_blocked e.config e.death e.starts hpre (e.config 69) (e.death 68)
    (h68 ▸ e.next 68)

theorem six_execution_survives (e : Execution sixInst 4 hole (dobrevProtocol sixInst))
    (hsel : ∀ t (ht : t < selections.length), e.selected t = selections[t]) :
    ∃ i, (e.config 126).agents.status i ≠ .dead :=
  (six_no_execution_follows e hsel).elim

/-- The adapted schedule can be followed for all 126 events. -/
theorem six_adapted_prefix_exists :
    ∃ (cs : ℕ → Configuration sixInst 4) (fatal : ℕ → Bool),
      cs 0 = initial sixInst 4 (dobrevProtocol sixInst) ∧
      ∀ t (ht : t < sixAdapted.length),
        Step hole (dobrevProtocol sixInst) (cs t) (cs (t + 1)) sixAdapted[t] (fatal t) :=
  (regression_of_survives delta_six sixAdapted [1, 2, 3] six_adapted_checked).1

/-- **Regression, 126 events.** On #17's graph, every native prefix that follows #17's schedule made
admissible (`sixAdapted`) ends at event 126 with agents 1, 2 and 3 not dead. -/
theorem six_adapted_survives (cs : ℕ → Configuration sixInst 4) (fatal : ℕ → Bool)
    (h0 : cs 0 = initial sixInst 4 (dobrevProtocol sixInst))
    (hsteps : ∀ t (ht : t < sixAdapted.length),
      Step hole (dobrevProtocol sixInst) (cs t) (cs (t + 1)) sixAdapted[t] (fatal t)) :
    ∀ j ∈ ([1, 2, 3] : List (Fin 4)), (cs 126).agents.status j ≠ .dead := by
  have h := (regression_of_survives delta_six sixAdapted [1, 2, 3] six_adapted_checked).2
    cs fatal h0 hsteps
  rwa [sixAdapted_length] at h

/-- The same for executions whose first 126 selections are the adapted schedule. -/
theorem six_adapted_execution_survives (e : Execution sixInst 4 hole (dobrevProtocol sixInst))
    (hsel : ∀ t (ht : t < sixAdapted.length), e.selected t = sixAdapted[t]) :
    ∀ j ∈ ([1, 2, 3] : List (Fin 4)), (e.config 126).agents.status j ≠ .dead := by
  have h := execution_of_survives delta_six sixAdapted [1, 2, 3] six_adapted_checked e hsel
  rwa [sixAdapted_length] at h

/-! ## The variant without the edge 5–2 -/

def vDegrees : Fin 6 → ℕ := ![3, 3, 2, 2, 2, 2]
def vNeighbours : Fin 6 → Fin 3 → Fin 6 :=
  ![![1, 2, 3], ![0, 4, 2], ![0, 1, 0], ![0, 5, 0], ![5, 1, 0], ![4, 3, 0]]
def vReversePorts : Fin 6 → Fin 3 → Fin 3 :=
  ![![0, 0, 0], ![0, 1, 1], ![1, 2, 0], ![2, 1, 0], ![0, 1, 0], ![0, 1, 0]]

def variantGraph : PortGraph (Fin 6) 3 where
  degree := vDegrees
  degree_le := by decide
  nbr := vNeighbours
  nbr_inj := by decide
  rev := vReversePorts
  rev_valid := by decide
  rev_spec := by decide

def vRoutes : Fin 6 → Fin 6 → List (Fin 3) :=
  ![![[], [], [1], [1, 0, 1], [1], [0, 1]], ![[], [], [0], [0], [0, 1, 0], [1, 0]],
    ![[], [0], [], [0], [1, 0], [1, 0]], ![[], [0], [0], [], [1, 0], [0, 1, 0]],
    ![[], [0], [0], [0], [], [1, 0]], ![[], [0], [0], [0], [1, 0], []]]

def vRouteOK (z : Fin 6) (x : Fin 6) : List (Fin 3) → Bool
  | [] => decide (x = root z)
  | p :: ps =>
    let y := vNeighbours x p
    decide (x ≠ z ∧ y ≠ z ∧ p.val < vDegrees x) && vRouteOK z y ps

theorem vRoute_sound (z x : Fin 6) (ps : List (Fin 3)) (h : vRouteOK z x ps = true) :
    Relation.ReflTransGen (fun a b => a ≠ z ∧ b ≠ z ∧ Adj variantGraph a b) x (root z) := by
  induction ps generalizing x with
  | nil =>
    have he : x = root z := of_decide_eq_true h
    subst he
    exact .refl
  | cons p ps ih =>
    simp only [vRouteOK, Bool.and_eq_true, decide_eq_true_eq] at h
    exact Relation.ReflTransGen.head ⟨h.1.1, h.1.2.1, ⟨p, h.1.2.2, rfl⟩⟩ (ih _ h.2)

/-- The variant instance: #17's graph without the edge 5–2, homebase 0. -/
abbrev variantInst : GraphInst where
  n := 6
  D := 3
  G := variantGraph
  h := 0
  noLoops := by unfold NoLoops; decide
  twoConnected := by
    refine ⟨by decide, ?_⟩
    intro z x y hx hy
    have h : ∀ z x, x ≠ z → vRouteOK z x (vRoutes z x) = true := by decide
    apply (vRoute_sound z x _ (h z x hx)).trans
    refine Relation.ReflTransGen.mono ?_ (root z) y (vRoute_sound z y _ (h z y hy)).swap
    intro a b he
    obtain ⟨ha, hb, p, hp, e⟩ := he
    exact ⟨hb, ha, variantGraph.rev b p, e ▸ variantGraph.rev_valid b p hp,
      e ▸ variantGraph.rev_spec b p hp⟩

theorem delta_variant : delta variantInst = 3 := by
  unfold delta
  exact le_antisymm (Finset.sup_le fun x _ => variantGraph.degree_le x)
    (Finset.le_sup (f := variantInst.G.degree) (Finset.mem_univ (0 : Fin 6)))

/-- The first 68 events of #17's schedule (agent 0 for 12 events, agent 1 for 38, agent 2 for
18). -/
abbrev variantPre : List (Fin 4) := selections.take 68

/-- #17's schedule made admissible on #17's graph without the edge 5–2 (`adaptSel`): variantAdapted_length shows it has all
126 events. -/
def variantAdapted : List (Fin 4) := adaptSel (w := variantInst) 3 hole selections (start variantInst 4)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem variant_pre_checked : survives (w := variantInst) 3 hole variantPre [1, 2, 3] = true := by cbv

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem variant_blocked_checked : blockedAfter (w := variantInst) 3 hole variantPre 2 = true := by cbv

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem variant_adapted_checked : survives (w := variantInst) 3 hole variantAdapted [1, 2, 3] = true := by cbv

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem variantAdapted_length : variantAdapted.length = 126 := by cbv

/-- On #17's graph without the edge 5–2, the repaired protocol can follow the first 68 events of #17's schedule. -/
theorem variant_prefix_exists :
    ∃ (cs : ℕ → Configuration variantInst 4) (fatal : ℕ → Bool),
      cs 0 = initial variantInst 4 (dobrevProtocol variantInst) ∧
      ∀ t (ht : t < variantPre.length),
        Step hole (dobrevProtocol variantInst) (cs t) (cs (t + 1)) variantPre[t] (fatal t) :=
  (regression_of_survives delta_variant variantPre [1, 2, 3] variant_pre_checked).1

/-- **Regression, literal schedule.** On #17's graph without the edge 5–2, after any native prefix that follows the first
68 events of #17's schedule, agents 1, 2 and 3 are not dead. (Under #16, agent 1 entered the
black hole by the expected reverse port of `bBack` right after the discrepancy of event 48.) -/
theorem variant_prefix_survives (cs : ℕ → Configuration variantInst 4) (fatal : ℕ → Bool)
    (h0 : cs 0 = initial variantInst 4 (dobrevProtocol variantInst))
    (hsteps : ∀ t (ht : t < variantPre.length),
      Step hole (dobrevProtocol variantInst) (cs t) (cs (t + 1)) variantPre[t] (fatal t)) :
    ∀ j ∈ ([1, 2, 3] : List (Fin 4)), (cs 68).agents.status j ≠ .dead :=
  (regression_of_survives delta_variant variantPre [1, 2, 3] variant_pre_checked).2 cs fatal h0 hsteps

/-- At event 68 #17's schedule selects agent 2, which is then in transit behind agent 1 on the same
link (agent 1, alive, was left in transit at its last selection): the selection has no native
step, so the literal schedule cannot be followed further. -/
theorem variant_schedule_blocked (cs : ℕ → Configuration variantInst 4) (fatal : ℕ → Bool)
    (h0 : cs 0 = initial variantInst 4 (dobrevProtocol variantInst))
    (hsteps : ∀ t (ht : t < variantPre.length),
      Step hole (dobrevProtocol variantInst) (cs t) (cs (t + 1)) variantPre[t] (fatal t))
    (d : Configuration variantInst 4) (f : Bool) :
    ¬ Step hole (dobrevProtocol variantInst) (cs 68) d 2 f :=
  no_step_of_blocked delta_variant variantPre 2 variant_blocked_checked cs fatal h0 hsteps

/-- Hence no execution of the repaired protocol has #17's 126 selections; in particular none loses
all agents by event 126 following it (this half is vacuous; the content is in `variant_prefix_survives`
and `variant_adapted_survives`). -/
theorem variant_no_execution_follows (e : Execution variantInst 4 hole (dobrevProtocol variantInst))
    (hsel : ∀ t (ht : t < selections.length), e.selected t = selections[t]) : False := by
  have hlen : selections.length = 126 := selections_length
  have hpre : ∀ t (ht : t < variantPre.length),
      Step hole (dobrevProtocol variantInst) (e.config t) (e.config (t + 1)) variantPre[t] (e.death t) := by
    intro t ht
    have ht' : t < selections.length := by
      simp only [variantPre, List.length_take] at ht
      omega
    rw [List.getElem_take, ← hsel t ht']
    exact e.next t
  have h68 : e.selected 68 = 2 := by
    rw [hsel 68 (by omega)]
    rfl
  exact variant_schedule_blocked e.config e.death e.starts hpre (e.config 69) (e.death 68)
    (h68 ▸ e.next 68)

theorem variant_execution_survives (e : Execution variantInst 4 hole (dobrevProtocol variantInst))
    (hsel : ∀ t (ht : t < selections.length), e.selected t = selections[t]) :
    ∃ i, (e.config 126).agents.status i ≠ .dead :=
  (variant_no_execution_follows e hsel).elim

/-- The adapted schedule can be followed for all 126 events. -/
theorem variant_adapted_prefix_exists :
    ∃ (cs : ℕ → Configuration variantInst 4) (fatal : ℕ → Bool),
      cs 0 = initial variantInst 4 (dobrevProtocol variantInst) ∧
      ∀ t (ht : t < variantAdapted.length),
        Step hole (dobrevProtocol variantInst) (cs t) (cs (t + 1)) variantAdapted[t] (fatal t) :=
  (regression_of_survives delta_variant variantAdapted [1, 2, 3] variant_adapted_checked).1

/-- **Regression, 126 events.** On #17's graph without the edge 5–2, every native prefix that follows #17's schedule made
admissible (`variantAdapted`) ends at event 126 with agents 1, 2 and 3 not dead. -/
theorem variant_adapted_survives (cs : ℕ → Configuration variantInst 4) (fatal : ℕ → Bool)
    (h0 : cs 0 = initial variantInst 4 (dobrevProtocol variantInst))
    (hsteps : ∀ t (ht : t < variantAdapted.length),
      Step hole (dobrevProtocol variantInst) (cs t) (cs (t + 1)) variantAdapted[t] (fatal t)) :
    ∀ j ∈ ([1, 2, 3] : List (Fin 4)), (cs 126).agents.status j ≠ .dead := by
  have h := (regression_of_survives delta_variant variantAdapted [1, 2, 3] variant_adapted_checked).2
    cs fatal h0 hsteps
  rwa [variantAdapted_length] at h

/-- The same for executions whose first 126 selections are the adapted schedule. -/
theorem variant_adapted_execution_survives (e : Execution variantInst 4 hole (dobrevProtocol variantInst))
    (hsel : ∀ t (ht : t < variantAdapted.length), e.selected t = variantAdapted[t]) :
    ∀ j ∈ ([1, 2, 3] : List (Fin 4)), (e.config 126).agents.status j ≠ .dead := by
  have h := execution_of_survives delta_variant variantAdapted [1, 2, 3] variant_adapted_checked e hsel
  rwa [variantAdapted_length] at h

#print axioms six_prefix_exists
#print axioms six_prefix_survives
#print axioms six_schedule_blocked
#print axioms six_no_execution_follows
#print axioms six_execution_survives
#print axioms six_adapted_prefix_exists
#print axioms six_adapted_survives
#print axioms six_adapted_execution_survives
#print axioms variant_prefix_exists
#print axioms variant_prefix_survives
#print axioms variant_schedule_blocked
#print axioms variant_no_execution_follows
#print axioms variant_execution_survives
#print axioms variant_adapted_prefix_exists
#print axioms variant_adapted_survives
#print axioms variant_adapted_execution_survives

end MobilityMatters.Survey.BlackHoleSearch.TokensProtocolRegression
