module

public import MobilityMatters.Papers.BlackHoleModel
public import MobilityMatters.Papers.BlackHoleIgnoranceSafety
public import MobilityMatters.Graphs.AgentsRound

@[expose] public section

/-!
# Ignorance: bookkeeping and a conditional cost calculation

This file does **not** define the Ignorance protocol or prove the survey row.
It records two prerequisites for such a proof. `Counts` is only an abstraction
of the counters in Algorithm 1 of Dobrev et al., not an engine execution. In
particular the counterexample below is not a formal counterexample to the paper's
theorem. It pinpoints a missing transition in the printed bookkeeping rule.

The `PrintedTrace` namespace below additionally proves an engine-level finite
trace for one explicit, trace-specific interpretation of the paper’s steps.
It is not a correctness or complexity theorem for Ignorance.

The `quadratic_of_charges` theorem is a conditional arithmetic bound: none of its hypotheses
has yet been proved for an execution. The home-node exception and the number
of travelling agents are included explicitly, so the resulting constant is
independent of the degree-class parameter and of the graph.

One possible repair to investigate is to leave the residual asking counter at
an expanded node and retire its requests through ordinary assignments, making
such assignments return without probing. The balance lemmas below apply to the
corresponding aggregate events, but they do not prove this repaired protocol
correct or establish its cost.

There is also a separate termination issue to resolve. Informally, on a
six-node ring with an added edge from home 0 to safe node 2, two agents can be
delayed in opposite directions on that safe edge while other agents expand
all five safe nodes. For example, use degree-class bound 4 and five agents;
the other two black-hole incident edges can have one destroyed agent each,
leaving a fifth agent to report the last expansion. Thus the printed assertion
that every dangerous port leads to the black hole as soon as `ce = n - 1`
needs more than the retained-request repair. This is a proposed interleaving,
not a Lean theorem. A complete protocol must also justify how every survivor
obtains a valid output path in the presence of delayed safe traversals.
-/

namespace MobilityMatters.Papers.BlackHoleIgnoranceRun

/-- Aggregate counts used in the invariant in the proof of Theorem 3.7.
`asking` is the sum of all local asking counters. -/
structure Counts where
  home : ℕ
  asking : ℕ
  searching : ℕ
  registering : ℕ
  deriving DecidableEq, Repr

/-- The equation asserted in the paper's proof. -/
def Balanced (c : Counts) : Prop :=
  c.home + c.searching + 2 * c.registering = c.asking

/-- A waiting agent takes a home request; only applied when `home > 0`. -/
def reserve (c : Counts) : Counts :=
  { c with home := c.home - 1, searching := c.searching + 1 }

/-- A searching agent takes one local request; only applied when both counts
are positive. -/
def assign (c : Counts) : Counts :=
  { c with asking := c.asking - 1, searching := c.searching - 1 }

/-- A first visit creates two local requests and one pending registration. -/
def discover (c : Counts) : Counts :=
  { c with asking := c.asking + 2, registering := c.registering + 1 }

/-- The discovering agent increments the home counter by two. -/
def register (c : Counts) : Counts :=
  { c with home := c.home + 2, registering := c.registering - 1 }

/-- Completion clears `r` remaining local requests, without a home-counter
adjustment, as printed in Algorithm 1. Only applied for `r ≤ asking`. -/
def clear (c : Counts) (r : ℕ) : Counts :=
  { c with asking := c.asking - r }

/-- Taking a home request preserves the aggregate equation. -/
theorem reserve_preserves_balance (c : Counts) (hb : Balanced c) (hh : 0 < c.home) :
    Balanced (reserve c) := by
  simp only [Balanced, reserve] at *
  omega

/-- Taking a local request preserves the aggregate equation. -/
theorem assign_preserves_balance (c : Counts) (hb : Balanced c)
    (hs : 0 < c.searching) (ha : 0 < c.asking) : Balanced (assign c) := by
  simp only [Balanced, assign] at *
  omega

/-- A discovery creates exactly the registration debt needed for balance. -/
theorem discover_preserves_balance (c : Counts) (hb : Balanced c) :
    Balanced (discover c) := by
  simp only [Balanced, discover] at *
  omega

/-- Registering the discovery discharges that debt. -/
theorem register_preserves_balance (c : Counts) (hb : Balanced c)
    (hr : 0 < c.registering) : Balanced (register c) := by
  simp only [Balanced, register] at *
  omega

/-- The source's balance equation is destroyed when a positive unfilled local
request is cleared and the other counters remain unchanged. -/
theorem clear_breaks_balance (c : Counts) (r : ℕ)
    (hb : Balanced c) (hr : 0 < r) (hbound : r ≤ c.asking) :
    ¬ Balanced (clear c r) := by
  simp only [Balanced, clear] at *
  omega

/-- A concrete aggregate trace of the printed operations. It is consistent with
a six-node ring: the first agent discovers a safe neighbour of home and dies on
the other home edge; a second completes home, is assigned to the first safe
neighbour, discovers the next safe node, and completes its assigned node with
one unfilled request. The invariant holds immediately before that completion
and fails immediately afterward. This calculation does not formalise the graph,
scheduler, or an engine `run`. -/
theorem printed_counter_trace :
    let start : Counts := ⟨2, 2, 0, 0⟩
    let firstVisit := register (discover (assign (reserve start)))
    let homeCompleted := assign (reserve firstVisit)
    let nextVisit := register (discover (assign (reserve homeCompleted)))
    Balanced nextVisit ∧ nextVisit = ⟨3, 3, 0, 0⟩ ∧
      clear nextVisit 1 = ⟨3, 2, 0, 0⟩ ∧ ¬ Balanced (clear nextVisit 1) := by
  simp [Balanced, reserve, assign, discover, register, clear]

/-- Continuing the aggregate trace, two agents reserve and claim the two
requests at the newest node. A third reservation then creates a searcher with
no request anywhere. On the six-node ring described above, the two remaining
agents can carry out those claims; one leaves on the next safe edge but is
delayed in transit, while the other completes the node and takes the stale
request. If the literal search rule repeatedly traverses the tree while no
request exists, an arbitrarily long *finite* transit delay permits arbitrarily
many search moves before any solution. The aggregate equality below is proved;
that full graph/schedule argument is not yet formalised in the engine. -/
theorem printed_counter_stranded_search :
    let afterClear : Counts := ⟨3, 2, 0, 0⟩
    let twoClaims := assign (reserve (assign (reserve afterClear)))
    twoClaims = ⟨1, 0, 0, 0⟩ ∧
      reserve twoClaims = ⟨0, 0, 1, 0⟩ := by
  simp [reserve, assign]

/-- A conditional, degree-independent charging calculation. `probes` counts
oriented port probes, `discoveries` safe-node discoveries, `searches` all
assignment searches (including home), and `returns` trips needed by agents
away from home. The move inequality is a hypothesis, not a claim about the
unimplemented protocol. In particular, `returns ≤ searches` must be proved
even when the team is much larger than the graph. -/
theorem quadratic_of_charges
    (n probes discoveries searches returns moves : ℕ)
    (hp : probes ≤ n * n)
    (hd : discoveries ≤ n)
    (hs : searches ≤ 3 * n)
    (hr : returns ≤ searches)
    (hm : moves ≤ 2 * probes + 4 * n * discoveries + 2 * n * searches + n * returns) :
    moves ≤ 15 * n ^ 2 + 15 := by
  nlinarith

/-! ## Retaining requests: partial invariants for a repair

These are facts about local bookkeeping, not an implementation or verification
of a black-hole-search protocol. In particular they do not establish that the
sum equation holds throughout an asynchronous engine execution.
-/

/-- If the aggregate balance holds, any searching agent has at least one
outstanding local request, including a request retained at an expanded node. -/
theorem request_exists_of_searcher {V : Type*} [Fintype V] (ask : V → ℕ)
    (home searching registering : ℕ)
    (balance : home + searching + 2 * registering = ∑ v, ask v)
    (hs : 0 < searching) : ∃ v, 0 < ask v := by
  classical
  by_contra h
  have hz : ∀ v, ask v = 0 := by
    intro v
    have hn : ¬ 0 < ask v := by
      intro hp
      exact h ⟨v, hp⟩
    omega
  simp [hz] at balance
  omega

/-- If every destroyed agent can be traced to a valid edge into the black hole,
and distinct destroyed agents have distinct source nodes, those deaths use
distinct ports at the black hole. This is conditional: an implementation must
still prove the source-edge and distinctness hypotheses for every execution. -/
theorem survivor_of_distinct_dead_sources {V S W : Type*} {D k : ℕ}
    (G : MobilityMatters.Graphs.AgentsRound.PortGraph V D) (b : V)
    (c : MobilityMatters.Papers.BlackHoleModel.Config V S W D k)
    (hk : G.degree b < k) (p : Fin k → Fin D)
    (hvalid : ∀ i, c.status i = .dead → (p i).val < G.degree (c.pos i))
    (hedge : ∀ i, c.status i = .dead → G.nbr (c.pos i) (p i) = b)
    (hsource : Function.Injective (fun i : {i : Fin k // c.status i = .dead} =>
      c.pos i.val)) : ∃ i, MobilityMatters.Papers.BlackHoleModel.Alive c i := by
  let charge (i : {i : Fin k // c.status i = .dead}) : Fin (G.degree b) :=
    ⟨(G.rev (c.pos i.val) (p i.val)).val, by
      have hv := G.rev_valid (c.pos i.val) (p i.val) (hvalid i.val i.property)
      simpa [hedge i.val i.property] using hv⟩
  apply MobilityMatters.Papers.BlackHoleIgnoranceSafety.survivor_of_injective_dead_charge
    c hk charge
  intro i j hij
  apply hsource
  have hport : G.rev (c.pos i.val) (p i.val) = G.rev (c.pos j.val) (p j.val) := by
    apply Fin.ext
    have hv : (charge i).val = (charge j).val :=
      congrArg (fun x : Fin (G.degree b) => x.val) hij
    exact hv
  have hi := G.rev_spec (c.pos i.val) (p i.val) (hvalid i.val i.property)
  have hj := G.rev_spec (c.pos j.val) (p j.val) (hvalid j.val j.property)
  rw [hedge i.val i.property] at hi
  rw [hedge j.val j.property] at hj
  change c.pos i.val = c.pos j.val
  rw [← hi, ← hj, hport]

/-- The same distinct-source hypothesis bounds the *number* of destroyed
agents by the degree of the black hole. -/
theorem dead_card_le_of_distinct_sources {V S W : Type*} {D k : ℕ}
    (G : MobilityMatters.Graphs.AgentsRound.PortGraph V D) (b : V)
    (c : MobilityMatters.Papers.BlackHoleModel.Config V S W D k)
    (p : Fin k → Fin D)
    (hvalid : ∀ i, c.status i = .dead → (p i).val < G.degree (c.pos i))
    (hedge : ∀ i, c.status i = .dead → G.nbr (c.pos i) (p i) = b)
    (hsource : Function.Injective (fun i : {i : Fin k // c.status i = .dead} =>
      c.pos i.val)) :
    Fintype.card {i : Fin k // c.status i = .dead} ≤ G.degree b := by
  let charge (i : {i : Fin k // c.status i = .dead}) : Fin (G.degree b) :=
    ⟨(G.rev (c.pos i.val) (p i.val)).val, by
      have hv := G.rev_valid (c.pos i.val) (p i.val) (hvalid i.val i.property)
      simpa [hedge i.val i.property] using hv⟩
  have hcharge : Function.Injective charge := by
    intro i j hij
    apply hsource
    have hport : G.rev (c.pos i.val) (p i.val) = G.rev (c.pos j.val) (p j.val) := by
      apply Fin.ext
      have hv : (charge i).val = (charge j).val :=
        congrArg (fun x : Fin (G.degree b) => x.val) hij
      exact hv
    have hi := G.rev_spec (c.pos i.val) (p i.val) (hvalid i.val i.property)
    have hj := G.rev_spec (c.pos j.val) (p j.val) (hvalid j.val j.property)
    rw [hedge i.val i.property] at hi
    rw [hedge j.val j.property] at hj
    change c.pos i.val = c.pos j.val
    rw [← hi, ← hj, hport]
  simpa using Fintype.card_le_of_injective charge hcharge

/-- Bookkeeping at one non-home node: completing it keeps its requests; a
searching agent retires one request by the ordinary assignment step. -/
structure RetainedWork where
  available : ℕ
  assigned : ℕ
  expanded : Bool
  deriving DecidableEq

def retainOnCompletion (w : RetainedWork) : RetainedWork := { w with expanded := true }

def retireRequest (w : RetainedWork) : RetainedWork :=
  if 0 < w.available then
    { w with available := w.available - 1, assigned := w.assigned + 1 }
  else w

/-- Completion with retained requests preserves the per-node assignment cap. -/
theorem retain_preserves_cap (w : RetainedWork) (h : w.available + w.assigned ≤ 2) :
    (retainOnCompletion w).available + (retainOnCompletion w).assigned ≤ 2 := by
  simpa [retainOnCompletion] using h

/-- Retiring an ordinary assignment also preserves that cap. -/
theorem retire_preserves_cap (w : RetainedWork) (h : w.available + w.assigned ≤ 2) :
    (retireRequest w).available + (retireRequest w).assigned ≤ 2 := by
  by_cases hp : 0 < w.available <;> simp [retireRequest, hp] <;> omega

/-- Once a node is expanded, taking a retained request leaves it expanded and
consumes exactly one request. Avoiding a further probe is an additional rule
that an operational protocol must implement. -/
theorem retire_expanded_request (w : RetainedWork) (he : w.expanded = true)
    (hp : 0 < w.available) :
    (retireRequest w).expanded = true ∧
    (retireRequest w).available + 1 = w.available ∧
    (retireRequest w).assigned = w.assigned + 1 := by
  simp [retireRequest, hp, he]
  omega

/-! ## Operational search fragment for retained requests

This fragment performs the atomic local search/claim step, including the new
rule for an expanded node. It is **not** a complete `Protocol`: initialization,
expansion, discovery and registration, return-to-home routing, termination,
output dissemination, and the encodings are not implemented here.
-/

/-- The parts of a local whiteboard needed by the search step. -/
structure SearchBoard (D : ℕ) where
  asking : ℕ
  expanded : Bool
  parent : Option (Fin D)
  children : List (Fin D)

/-- The next phase after the search step. `returning` still needs a routing
implementation that brings the agent to the home base. -/
inductive SearchPhase
  | searching | expanding | returning
  deriving DecidableEq

/-- The cyclic successor of the entering tree port, or the first tree port if
the agent has no entry or the entry is the last port in the list. -/
def nextTreePort {D : ℕ} (ports : List (Fin D)) (entry : Option (Fin D)) :
    Option (Fin D) :=
  match entry with
  | none => ports.head?
  | some p => ((ports.dropWhile (fun q => q != p)).drop 1).head? <|> ports.head?

/-- Tree ports in the fixed cyclic order of their port numbers. -/
def sortedTreePorts {D : ℕ} (w : SearchBoard D) : List (Fin D) :=
  (w.parent.toList ++ w.children).mergeSort (fun p q => p.val ≤ q.val)

/-- Atomic search at one node. A request at an expanded node is retired and
the agent switches to `returning`; it does not probe another port there. -/
def repairedSearchStep {D : ℕ} (v : MobilityMatters.Papers.BlackHoleModel.View (SearchBoard D) D) :
    SearchPhase × SearchBoard D × MobilityMatters.Papers.BlackHoleModel.Action D :=
  if 0 < v.board.asking then
    (if v.board.expanded then .returning else .expanding,
      { v.board with asking := v.board.asking - 1 }, .wait)
  else
    let ports := sortedTreePorts v.board
    match nextTreePort ports v.entry with
    | none => (.searching, v.board, .wait)
    | some p => (.searching, v.board, .go p)

/-- Completing a node changes the expanded flag but does not clear requests. -/
def repairedComplete {D : ℕ} (w : SearchBoard D) : SearchBoard D :=
  { w with expanded := true }

/-- The cyclic choice never selects a port outside the recorded tree ports. -/
theorem nextTreePort_mem {D : ℕ} (ports : List (Fin D)) (entry : Option (Fin D))
    (p : Fin D) (h : nextTreePort ports entry = some p) : p ∈ ports := by
  cases entry with
  | none => exact List.mem_of_head? h
  | some q =>
    change (((ports.dropWhile (fun x => x != q)).drop 1).head? <|> ports.head?) = some p at h
    cases hx : ((ports.dropWhile (fun x => x != q)).drop 1).head? with
    | none =>
      rw [hx] at h
      exact List.mem_of_head? h
    | some r =>
      rw [hx] at h
      change some r = some p at h
      cases h
      exact (List.dropWhile_sublist _).subset ((List.drop_sublist _ _).subset (List.mem_of_head? hx))

/-- Every move made by this search fragment uses a recorded tree port. Whether
that port is safe is a separate invariant of the unimplemented protocol. -/
theorem repaired_search_moves_only_tree {D : ℕ}
    (v : MobilityMatters.Papers.BlackHoleModel.View (SearchBoard D) D) (p : Fin D)
    (h : (repairedSearchStep v).2.2 = .go p) :
    p ∈ v.board.parent.toList ++ v.board.children := by
  by_cases hp : 0 < v.board.asking
  · simp [repairedSearchStep, hp] at h
  · cases hn : nextTreePort (sortedTreePorts v.board) v.entry with
    | none => simp [repairedSearchStep, hp, hn] at h
    | some q =>
      have heq : q = p := by simpa [repairedSearchStep, hp, hn] using h
      subst q
      have hm := nextTreePort_mem _ _ _ hn
      simpa [sortedTreePorts] using hm

theorem repaired_complete_retains_requests {D : ℕ} (w : SearchBoard D) :
    (repairedComplete w).expanded = true ∧
    (repairedComplete w).asking = w.asking := by
  simp [repairedComplete]

theorem repaired_search_retires_expanded {D : ℕ}
    (v : MobilityMatters.Papers.BlackHoleModel.View (SearchBoard D) D)
    (hp : 0 < v.board.asking) (he : v.board.expanded = true) :
    (repairedSearchStep v).1 = .returning ∧
    (repairedSearchStep v).2.1.asking + 1 = v.board.asking ∧
    (repairedSearchStep v).2.2 = .wait := by
  simp [repairedSearchStep, hp, he]
  omega

theorem repaired_search_assigns_unexpanded {D : ℕ}
    (v : MobilityMatters.Papers.BlackHoleModel.View (SearchBoard D) D)
    (hp : 0 < v.board.asking) (he : v.board.expanded = false) :
    (repairedSearchStep v).1 = .expanding ∧
    (repairedSearchStep v).2.1.asking + 1 = v.board.asking ∧
    (repairedSearchStep v).2.2 = .wait := by
  simp [repairedSearchStep, hp, he]
  omega

end MobilityMatters.Papers.BlackHoleIgnoranceRun


/-!
## A guarded six-node engine trace

This is a **trace-specific interpretation**, not a general implementation of
Ignorance: the three lists below fix the choices taken along this finite prefix.
The agents' engine transitions read only their local state and whiteboard. The
local guard theorem checks each scheduled action against the listed source-rule
preconditions, including tree edges and port states; it is not a formal semantics
of all of Algorithm 1. The source says to clear `ca(u)` after returning home,
although `ca(u)` is stored at `u`; this executable interpretation clears it at
`u` before returning. No other agent acts between that clearing and the return.
The paper does not specify this resolution of the remote write.

The prefix uses the simple, 2-connected six-node ring, with home 0 and black
hole 5. The first agent dies on edge 0–5. A second discovers 1 and 2, clears the
remaining request at 1, then claims 2 and leaves on the safe edge 2–3. The third
claims and completes 2, reserves the stale home request, and searches to 2.
`infiniteSchedule` extends this finite prefix by a fair round-robin schedule.
At the end of the prefix the agent on edge 2–3 is merely delayed, and the
searcher has no remaining request at any node. For each number of repetitions,
a fair extension lets the trace-specific searcher cycle that many times before
the delayed traversal resumes. The theorems do not give a full semantics of
Algorithm 1, a `movesBefore` cost theorem, or a refutation of Dobrev et al.'s
Theorem 3.7.
-/

open MobilityMatters.Papers.BlackHoleModel

namespace MobilityMatters.Papers.BlackHoleIgnoranceRun.PrintedTrace
inductive PortStatus | fresh | dangerous | safe deriving DecidableEq, Repr
structure Board where
  seen : Bool := false
  home : Bool := false
  expanded : Bool := false
  parent : Bool := false
  child : Bool := false
  ask : ℕ := 0
  need : ℕ := 0
  doneCount : ℕ := 0
  p0 : PortStatus := .fresh
  p1 : PortStatus := .fresh
  deriving DecidableEq, Repr
inductive Cmd | boot | reserve | claim | probe0 | probe1 | discoverBack | mark0 | register | complete | finish | move0 | move1 | search0 deriving DecidableEq, Repr

def ascript : List Cmd := [.boot,.reserve,.claim,.probe0,.discoverBack,.mark0,.register,.probe1]
def bscript : List Cmd := [.reserve,.claim,.complete,.finish,.reserve,.search0,.claim,.probe0,.discoverBack,.mark0,.move1,.register,.move0,.complete,.move1,.finish,.reserve,.search0,.search0,.claim,.probe0]
def cscript : List Cmd := [.reserve,.search0,.search0,.claim,.complete,.move1,.move1,.finish,.reserve,.search0,.search0]

def doCmd (cmd : Cmd) (w : Board) : Board × Action 2 :=
  match cmd with
  | .boot => ({w with seen := true, home := true, ask := 2, need := 2}, .wait)
  | .reserve => ({w with need := w.need-1}, .wait)
  | .claim => ({w with ask := w.ask-1}, .wait)
  | .probe0 => ({w with p0 := .dangerous}, .go 0)
  | .probe1 => ({w with p1 := .dangerous}, .go 1)
  | .discoverBack => ({w with seen := true, ask := 2, parent := true, p1 := .safe}, .go 1)
  | .mark0 => ({w with p0 := .safe, child := true}, .wait)
  | .register => ({w with need := w.need+2}, .wait)
  | .complete => ({w with expanded := true, ask := 0}, .wait)
  | .finish => ({w with doneCount := w.doneCount+1}, .wait)
  | .move0 => (w, .go 0)
  | .move1 => (w, .go 1)
  | .search0 => (w, .go 0)

def pre (cmd : Cmd) (v : View Board 2) : Bool :=
  match cmd with
  | .boot => !v.board.seen && v.entry.isNone && v.deg == 2
  | .reserve => v.board.home && (v.board.doneCount < 5) && (0 < v.board.need)
  | .claim => v.board.seen && (0 < v.board.ask)
  | .probe0 => v.board.seen && (v.board.p0 == .fresh)
  | .probe1 => v.board.seen && (v.board.p1 == .fresh)
  | .discoverBack => !v.board.seen && (v.entry == some 1)
  | .mark0 => (v.board.p0 == .dangerous) && (v.entry == some 0)
  | .register | .finish => v.board.home
  | .complete => v.board.seen && !v.board.expanded && (v.board.p0 != .fresh) && (v.board.p1 != .fresh)
  | .move0 => (v.board.p0 == .safe) && v.board.child
  | .move1 => (v.board.p1 == .safe) && v.board.parent
  | .search0 => (v.board.ask == 0) && (v.board.p0 == .safe) && v.board.child &&
      (v.board.home || v.entry == some 1)

/-- The repaired local completion step for this trace representation. This is
only one local operation, not an implementation of the complete algorithm. -/
def retainedCompletion (w : Board) : Board := { w with expanded := true }

/-- A search cannot pass a retained request under the search guard. -/
theorem retained_request_blocks_search (v : View Board 2) (h : 0 < v.board.ask) :
    pre .search0 { v with board := retainedCompletion v.board } = false := by
  simp [pre, retainedCompletion, Nat.ne_of_gt h]

def proto : Protocol (List Cmd) Board 2 where
  init := fun i => if i = 0 then ascript else if i = 1 then bscript else cscript
  board0 := {}
  act := fun s v => match s with
    | [] => ([], v.board, .go (if v.board.home then 0 else if v.entry = some 0 then 1 else if v.board.p0 = .safe then 0 else 1))
    | a::rest => let res := doCmd a v.board; (rest, res.1, res.2)

def N : Net (ZMod 6) 2 := net (ring 6 (by decide) 2 (by decide))
abbrev Conf := Config (ZMod 6) (List Cmd) Board 2 3

def doStep (c : Conf) (i : Fin 3) : Conf :=
  match c.status i with
  | .here =>
    let r := proto.act (c.state i) (viewOf N c i)
    { c with
      state := Function.update c.state i r.1
      board := Function.update c.board (c.pos i) r.2.1
      status := Function.update c.status i (afterAct N (c.pos i) r.2.2) }
  | .transit p =>
    if N.nbr (c.pos i) p = 5 then
      {c with status := Function.update c.status i .dead}
    else
      { c with
        pos := Function.update c.pos i (N.nbr (c.pos i) p)
        entry := Function.update c.entry i (some (N.rev (c.pos i) p))
        status := Function.update c.status i .here }
  | _ => c

def legalStep (c : Conf) (i : Fin 3) : Bool :=
  match c.status i with
  | .here => match c.state i with
    | [] => true
    | x::_ => pre x (viewOf N c i)
  | _ => true

def schedule : List (Fin 3) := List.replicate 11 0 ++ List.replicate 29 1 ++ List.replicate 17 2

structure Agent where
  pos : ZMod 6 := 0
  status : Status 2 := .here
  entry : Option (Fin 2) := none
  state : List Cmd := []
  deriving DecidableEq
structure Flat where
  a0 : Agent
  a1 : Agent
  a2 : Agent
  w0 : Board
  w1 : Board
  w2 : Board
  w3 : Board
  w4 : Board
  w5 : Board
  deriving DecidableEq

def getA (f : Flat) (i : Fin 3) : Agent := if i = 0 then f.a0 else if i = 1 then f.a1 else f.a2
def putA (f : Flat) (i : Fin 3) (a : Agent) : Flat :=
 if i = 0 then {f with a0 := a} else if i = 1 then {f with a1 := a} else {f with a2 := a}
def getW (f : Flat) (v : ZMod 6) : Board :=
 if v = 0 then f.w0 else if v = 1 then f.w1 else if v = 2 then f.w2 else
 if v = 3 then f.w3 else if v = 4 then f.w4 else f.w5
def putW (f : Flat) (v : ZMod 6) (w : Board) : Flat :=
 if v = 0 then {f with w0 := w} else if v = 1 then {f with w1 := w} else
 if v = 2 then {f with w2 := w} else if v = 3 then {f with w3 := w} else
 if v = 4 then {f with w4 := w} else {f with w5 := w}

def flatInit : Flat := ⟨⟨0,.here,none,ascript⟩, ⟨0,.here,none,bscript⟩,
  ⟨0,.here,none,cscript⟩, {}, {}, {}, {}, {}, {}⟩

def toConf (f : Flat) : Conf where
  pos := fun i => (getA f i).pos
  status := fun i => (getA f i).status
  entry := fun i => (getA f i).entry
  state := fun i => (getA f i).state
  board := getW f

def flatStep (f : Flat) (i : Fin 3) : Flat := Id.run do
  let a := getA f i
  match a.status with
  | .here =>
      let v : View Board 2 := ⟨2, getW f a.pos, a.entry⟩
      let r := proto.act a.state v
      let f := putW f a.pos r.2.1
      return putA f i {a with state := r.1, status := afterAct N a.pos r.2.2}
  | .transit p =>
      if N.nbr a.pos p = 5 then return putA f i {a with status := .dead}
      else return putA f i {a with pos := N.nbr a.pos p, entry := some (N.rev a.pos p), status := .here}
  | _ => return f

def flatLegal (f : Flat) (i : Fin 3) : Bool :=
  let a := getA f i
  match a.status with
  | .here => match a.state with
    | [] => true
    | x::_ => pre x ⟨2, getW f a.pos, a.entry⟩
  | _ => true

def flatRun : List (Fin 3) → Flat → Flat
  | [], f => f
  | i::is, f => flatRun is (flatStep f i)
def flatValid : List (Fin 3) → Flat → Bool
  | [], _ => true
  | i::is, f => flatLegal f i && flatValid is (flatStep f i)



set_option maxHeartbeats 400000 in
theorem flat_trace : flatValid schedule flatInit = true := by decide


@[simp] theorem getA_putA (f : Flat) (i j : Fin 3) (a : Agent) :
  getA (putA f i a) j = if j = i then a else getA f j := by
  fin_cases i <;> fin_cases j <;> rfl

@[simp] theorem getW_putW (f : Flat) (v u : ZMod 6) (w : Board) :
  getW (putW f v w) u = if u = v then w else getW f u := by
  fin_cases v <;> fin_cases u <;> rfl

@[simp] theorem getA_putW (f : Flat) (v : ZMod 6) (w : Board) (i : Fin 3) :
  getA (putW f v w) i = getA f i := by
  fin_cases v <;> fin_cases i <;> rfl

@[simp] theorem getW_putA (f : Flat) (i : Fin 3) (a : Agent) (v : ZMod 6) :
  getW (putA f i a) v = getW f v := by
  fin_cases i <;> fin_cases v <;> rfl

theorem conf_ext (c d : Conf) (h₁ : c.pos = d.pos) (h₂ : c.status = d.status)
    (h₃ : c.entry = d.entry) (h₄ : c.state = d.state) (h₅ : c.board = d.board) : c = d := by
  cases c; cases d; simp_all

theorem step_bridge (f : Flat) (i : Fin 3) : toConf (flatStep f i) = doStep (toConf f) i := by
  cases hs : (getA f i).status with
  | here =>
      apply conf_ext <;> funext j <;>
        simp [flatStep, doStep, toConf, viewOf, hs, Function.update_apply, N, net, ring] <;>
        split_ifs <;> simp_all
  | transit p =>
      by_cases hb : N.nbr (getA f i).pos p = 5
      · apply conf_ext <;> funext j <;>
          simp [flatStep, doStep, toConf, hs, hb, Function.update_apply] <;>
          split_ifs <;> simp_all
      · apply conf_ext <;> funext j <;>
          simp [flatStep, doStep, toConf, hs, hb, Function.update_apply] <;>
          split_ifs <;> simp_all
  | dead => simp [flatStep, doStep, toConf, hs]
  | done o => simp [flatStep, doStep, toConf, hs]


theorem engine_step (c : Conf) (i : Fin 3) :
    doStep c i = step N 5 proto c (i, true) := by
  cases h : c.status i with
  | here =>
    simp only [doStep, step, h, ↓reduceIte, actStep]
    congr 1
    funext x
    by_cases hx : x = c.pos i <;> simp [hx]
  | transit p => simp [doStep, step, h, arriveStep]
  | dead => simp [doStep, step, h]
  | done o => simp [doStep, step, h]

theorem flatRun_append (xs ys : List (Fin 3)) (f : Flat) :
    flatRun (xs ++ ys) f = flatRun ys (flatRun xs f) := by
  induction xs generalizing f with
  | nil => rfl
  | cons i xs ih => simp [flatRun, ih]

theorem init_bridge : toConf flatInit = init proto (0 : ZMod 6) := by
  apply conf_ext <;> funext j <;> fin_cases j <;>
    simp [toConf, flatInit, init, getA, proto, getW]

def infiniteSchedule (t : ℕ) : Fin 3 × Bool :=
  if h : t < schedule.length then (schedule[t], true)
  else roundRobin 3 (by decide) (t - schedule.length)

theorem infiniteSchedule_fair : Fair infiniteSchedule := by
  intro i t
  obtain ⟨u, hu, heu⟩ := roundRobin_fair 3 (by decide) i t
  refine ⟨schedule.length + u, by omega, ?_⟩
  simp [infiniteSchedule, heu]

theorem run_prefix (t : ℕ) (ht : t ≤ schedule.length) :
    run N 5 0 proto infiniteSchedule t = toConf (flatRun (schedule.take t) flatInit) := by
  induction t with
  | zero => simp [run, flatRun, ← init_bridge]
  | succ t ih =>
      have hlt : t < schedule.length := by omega
      rw [run, infiniteSchedule, dite_eq_left hlt]
      rw [ih (by omega), ← engine_step, ← step_bridge]
      rw [List.take_succ_eq_append_getElem hlt, flatRun_append]
      rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 400000 in
theorem flat_final : let f := flatRun schedule flatInit
    f.a0.status = .dead ∧ f.a1.status = .transit 0 ∧ f.a2.status = .here ∧
    f.a1.pos = 2 ∧ f.a2.pos = 2 ∧ f.a2.state = [] ∧
    f.w0.ask = 0 ∧ f.w1.ask = 0 ∧ f.w2.ask = 0 ∧
    f.w3.ask = 0 ∧ f.w4.ask = 0 ∧ f.w5.ask = 0 ∧
    f.w0.need = 0 ∧ f.w0.doneCount = 3 ∧ f.w3.seen = false := by decide

theorem toConf_final (f : Flat) (hf :
    f.a0.status = .dead ∧ f.a1.status = .transit 0 ∧ f.a2.status = .here ∧
    f.a1.pos = 2 ∧ f.a2.pos = 2 ∧ f.a2.state = [] ∧
    f.w0.ask = 0 ∧ f.w1.ask = 0 ∧ f.w2.ask = 0 ∧
    f.w3.ask = 0 ∧ f.w4.ask = 0 ∧ f.w5.ask = 0 ∧
    f.w0.need = 0 ∧ f.w0.doneCount = 3 ∧ f.w3.seen = false) :
    let c := toConf f
    c.status 0 = .dead ∧ c.status 1 = .transit 0 ∧ c.status 2 = .here ∧
    c.pos 1 = 2 ∧ c.pos 2 = 2 ∧ c.state 2 = [] ∧
    (c.board 0).ask = 0 ∧ (c.board 1).ask = 0 ∧ (c.board 2).ask = 0 ∧
    (c.board 3).ask = 0 ∧ (c.board 4).ask = 0 ∧ (c.board 5).ask = 0 ∧
    (c.board 0).need = 0 ∧ (c.board 0).doneCount = 3 ∧ (c.board 3).seen = false := by
  norm_num [toConf, getA, getW] at ⊢
  exact hf

theorem six_node_stranded : Fair infiniteSchedule ∧
    let c := run N 5 0 proto infiniteSchedule schedule.length
    c.status 0 = .dead ∧ c.status 1 = .transit 0 ∧ c.status 2 = .here ∧
    c.pos 1 = 2 ∧ c.pos 2 = 2 ∧ c.state 2 = [] ∧
    (c.board 0).ask = 0 ∧ (c.board 1).ask = 0 ∧ (c.board 2).ask = 0 ∧
    (c.board 3).ask = 0 ∧ (c.board 4).ask = 0 ∧ (c.board 5).ask = 0 ∧
    (c.board 0).need = 0 ∧ (c.board 0).doneCount = 3 ∧ (c.board 3).seen = false := by
  refine ⟨infiniteSchedule_fair, ?_⟩
  rw [run_prefix _ (by omega), List.take_length]
  exact toConf_final _ flat_final

theorem legal_bridge (f : Flat) (i : Fin 3) :
    flatLegal f i = legalStep (toConf f) i := by
  simp [flatLegal, legalStep, toConf, viewOf, N, net, ring]

theorem valid_nth (xs : List (Fin 3)) (f : Flat) (t : ℕ) (ht : t < xs.length)
    (hv : flatValid xs f = true) :
    flatLegal (flatRun (xs.take t) f) xs[t] = true := by
  induction xs generalizing f t with
  | nil => simp at ht
  | cons a xs ih =>
    simp only [flatValid, Bool.and_eq_true] at hv
    cases t with
    | zero => simpa [flatRun] using hv.1
    | succ t =>
      have hlt : t < xs.length := by simpa using ht
      have hv' : flatValid xs (flatStep f a) = true := hv.2
      simpa [flatRun] using ih (flatStep f a) t hlt hv'

theorem prefix_local_guards (t : ℕ) (ht : t < schedule.length) :
    legalStep (run N 5 0 proto infiniteSchedule t) schedule[t] = true := by
  rw [run_prefix t (by omega), ← legal_bridge]
  exact valid_nth schedule flatInit t ht flat_trace

theorem six_ring_model : NoLoops (ring 6 (by decide) 2 (by decide)) ∧
    TwoConnected (ring 6 (by decide) 2 (by decide)) :=
  ⟨ring_noLoops (n := 6) (by decide) (D := 2) (by decide), ring_twoConnected (n := 6) (by decide) (D := 2) (by decide)⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 400000 in
theorem flat_clear_trace :
    let before := flatRun (schedule.take 29) flatInit
    let after := flatRun (schedule.take 30) flatInit
    before.w0.need = 3 ∧ before.w1.ask = 1 ∧ before.w2.ask = 2 ∧
    after.w0.need = 3 ∧ after.w1.ask = 0 ∧ after.w2.ask = 2 := by decide

@[simp] theorem toConf_w0 (f : Flat) : (toConf f).board 0 = f.w0 := by
  norm_num [toConf, getW]
@[simp] theorem toConf_w1 (f : Flat) : (toConf f).board 1 = f.w1 := by
  have h : (1 : ZMod 6) ≠ 0 := by decide
  simp [toConf, getW, h]
@[simp] theorem toConf_w2 (f : Flat) : (toConf f).board 2 = f.w2 := by
  have h : (2 : ZMod 6) ≠ 0 := by decide
  have h' : (2 : ZMod 6) ≠ 1 := by decide
  simp [toConf, getW, h, h']

theorem engine_clear_trace :
    let before := run N 5 0 proto infiniteSchedule 29
    let after := run N 5 0 proto infiniteSchedule 30
    (before.board 0).need = 3 ∧ (before.board 1).ask = 1 ∧ (before.board 2).ask = 2 ∧
    (after.board 0).need = 3 ∧ (after.board 1).ask = 0 ∧ (after.board 2).ask = 2 := by
  rw [run_prefix 29 (by decide), run_prefix 30 (by decide)]
  simp only [toConf_w0, toConf_w1, toConf_w2]
  exact flat_clear_trace

theorem safe_delayed_edge : N.nbr 2 0 = 3 ∧ (3 : ZMod 6) ≠ 5 := by decide

/-! ### Fair schedules with arbitrarily many search cycles -/

set_option maxRecDepth 10000 in
set_option maxHeartbeats 500000 in
theorem search_cycle_of_conditions (f : Flat)
  (hp : f.a2.pos = 2) (hs : f.a2.status = .here)
  (he : f.a2.entry = some 1) (ha : f.a2.state = [])
  (h0 : f.w0.home = true) (h1 : f.w1.home = false)
  (h2 : f.w2.home = false) (h1p : f.w1.p0 = .safe)
  (h2p : f.w2.p0 ≠ .safe) :
  flatRun (List.replicate 8 2) f = f := by
  have z10 : (1 : ZMod 6) ≠ 0 := by decide
  have z20 : (2 : ZMod 6) ≠ 0 := by decide
  have z21 : (2 : ZMod 6) ≠ 1 := by decide
  have z1sub : (1 : ZMod 6) - 1 = 0 := by decide
  have z2sub : (2 : ZMod 6) - 1 = 1 := by decide
  have z1add : (1 : ZMod 6) + 1 = 2 := by decide
  have z15 : (1 : ZMod 6) ≠ 5 := by decide
  have z05 : (0 : ZMod 6) ≠ 5 := by decide
  have z25 : (2 : ZMod 6) ≠ 5 := by decide
  simp [flatRun, flatStep, getA, putA, getW, putW, proto, N, net, ring,
    afterAct, hp, hs, he, ha, h0, h1, h2, h1p, h2p, z10, z20, z21, z2sub, z1add, z15, z05, z25]
  cases f with
  | mk a0 a1 a2 w0 w1 w2 w3 w4 w5 =>
    cases a2
    simp_all

set_option maxRecDepth 10000 in
set_option maxHeartbeats 400000 in
theorem search_cycle_conditions : let f := flatRun schedule flatInit
    f.a2.pos = 2 ∧ f.a2.status = .here ∧ f.a2.entry = some 1 ∧ f.a2.state = [] ∧
    f.w0.home = true ∧ f.w1.home = false ∧ f.w2.home = false ∧
    f.w1.p0 = .safe ∧ f.w2.p0 ≠ .safe := by decide

theorem search_cycle : flatRun (List.replicate 8 2) (flatRun schedule flatInit) = flatRun schedule flatInit := by
  obtain ⟨hp, hs, he, ha, h0, h1, h2, h1p, h2p⟩ := search_cycle_conditions
  exact search_cycle_of_conditions _ hp hs he ha h0 h1 h2 h1p h2p

theorem search_cycles (m : ℕ) :
    flatRun (List.replicate (8 * m) 2) (flatRun schedule flatInit) = flatRun schedule flatInit := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [Nat.mul_succ, List.replicate_add, flatRun_append, ih]
      exact search_cycle

def extendSchedule (xs : List (Fin 3)) (t : ℕ) : Fin 3 × Bool :=
  if h : t < xs.length then (xs[t], true)
  else roundRobin 3 (by decide) (t - xs.length)

theorem extendSchedule_fair (xs : List (Fin 3)) : Fair (extendSchedule xs) := by
  intro i t
  obtain ⟨u, hu, heu⟩ := roundRobin_fair 3 (by decide) i t
  refine ⟨xs.length + u, by omega, ?_⟩
  simp [extendSchedule, heu]

theorem run_extended_prefix (xs : List (Fin 3)) (t : ℕ) (ht : t ≤ xs.length) :
    run N 5 0 proto (extendSchedule xs) t = toConf (flatRun (xs.take t) flatInit) := by
  induction t with
  | zero => simp [run, flatRun, ← init_bridge]
  | succ t ih =>
      have hlt : t < xs.length := by omega
      rw [run, extendSchedule, dite_eq_left hlt]
      rw [ih (by omega), ← engine_step, ← step_bridge]
      rw [List.take_succ_eq_append_getElem hlt, flatRun_append]
      rfl

theorem arbitrarily_many_fair_cycles (m : ℕ) :
    let xs := schedule ++ List.replicate (8 * m) 2
    Fair (extendSchedule xs) ∧
    run N 5 0 proto (extendSchedule xs) xs.length =
      run N 5 0 proto infiniteSchedule schedule.length := by
  refine ⟨extendSchedule_fair _, ?_⟩
  rw [run_extended_prefix _ _ (by omega), run_prefix _ (by omega)]
  simp only [List.take_length, flatRun_append, search_cycles]

end MobilityMatters.Papers.BlackHoleIgnoranceRun.PrintedTrace
