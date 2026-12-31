module

public import MobilityMatters.Survey.BlackHoleSearch.TokenPlaces
public import Mathlib.Tactic.DeriveEncodable
public import Mathlib.Tactic.DeriveCountable
public import Mathlib.Logic.Equiv.List

@[expose] public section

/-!
# The Dobrev–Flocchini–Královič–Santoro token protocol as a `TokenPlaces.Protocol`

Source: S. Dobrev, P. Flocchini, R. Královič, N. Santoro, *Exploring an unknown dangerous graph
using tokens*, TCS 472 (2013) 28–45 [Dobrev2013Tokens]; model §2 pp. 30–31, algorithm §3
pp. 32–37 (printed pages). Semantics: `TokenPlaces.lean` (hub #25). This file is the
**implementation only** (hub #16); correctness (`SolvesNative`) is hub #17. The discrepancy
recovery of Alg. 3 lines 14–15 was repaired by hub #3112 (deviation 10) after #17 refuted the
accepted reading; the regression runs are in `TokensProtocolRegression.lean`.

## How the protocol is written

An agent's local memory is the structure `Mem` (local map `map`, the walk `trace` since the
homebase, storeroom knowledge `sr1 sr2 dang1`, the registers `ex` of Explore/Verify, two flags
and a control stack `stk` of program points `Fr`). The protocol state is its code
`Encodable.encode : Mem → ℕ` (`Encodable.ofCountable`, so the protocol is `noncomputable`).
One computational step (p. 31: change the state, at most one token operation, then wait or
leave) is `coreRule N Δ s u` on the view `u = forget v` with natural-number ports: decode the memory, record the arrival (`arrive`), apply the automatic R4
trigger (`r4auto`), then run control frames (`step1`, at most 256 per step, `exec`) until a frame
issues an atomic step (`Res.act`: token operation, `wait` with a waiting set, or `go p`) or
terminates (`Res.fin`). `decorate D` types the reply at the port bound `D`, and `guard` keeps
legal replies and turns an illegal request into `holdReply` (no operation, same state, wait);
`genRule = guard ∘ decorate D ∘ coreRule N Δ`. Ports `#1 … #d` of the paper are `0 … d-1`; `Sr1`/`Sr2` are the
neighbours of H through ports `0`/`1`. Positions are never read: only the local view
(degree, entry port, tokens at the centre and at each port, carried tokens).

## Source → Lean name → status

| Source (page) | Lean | Status |
| --- | --- | --- |
| p. 31 agents know only `N`, `Δ`; same rules, start at H | `coreRule N Δ` over `NView` (no `D`, no graph in its type), `forget`, `decorate`, `guard`, `genRule`, `ofGeneric`, `dobrevProtocol`, `dobrevProtocol_uniform` | DEFINED; uniformity PROVED (`rfl` factorisation through `w.n`, `delta w` and the view; `w.D` only types the reply, and on real views it never changes a move: `localView_degree_le`, `coreRule_go_lt`, `dobrev_port_bound_inert`, `dobrev_go_valid` PROVED) |
| p. 31 step: state change, ≤ 1 token op, wait or leave | `coreRule`, `exec`, `step1`, `Res`, `GAct`, `CReply`, `CAct` | DEFINED |
| p. 31 port classes unexplored / dangerous / safe / quasi-safe | `NodeRec` tags `0` (not in map; dangerous iff marked), `1`, `2` | DEFINED |
| p. 32 Alg. 1 (main loop: traverse, Explore, Terminate, Suspend) | `Fr.mainLoop`, `Fr.scan` (prog = false), `count0`, `output` | DEFINED |
| p. 33 Alg. 2 Initialize | `Fr.ini0`, `Fr.ini1`; `dang1` = Sr1 seen marked | DEFINED |
| p. 32 R1 cautious step | `Fr.cs0` (put on link and leave), `cs1` (return), `cs2` (take, Wake-Up), `cs3` (traverse) | DEFINED |
| p. 33 R2 put in empty node | H: `sus0` (centre and known safe links of H free); storeroom: `vSr`, `wk1` (put, go to H, return) | DEFINED |
| p. 33 R3 put on a link after the centre is empty | `cs0` | DEFINED |
| p. 33 β_w, Claim 1 | `mkBeta`, `mkNodes`, `pathSteps`, `pathNodes` | DEFINED (Claim 1 NOT FORMALISED) |
| p. 34 Alg. 3 Explore, lines 1–23 | `exStart` (l. 1–2), `exCand` (l. 2, 23 via `addNode`), `exBeta` (l. 3), `bGo` (l. 4–5, 10–13), `cyc`/`bWait` (l. 6–8), `bChk` (l. 14; records the actual entry port in `ExCtx.ret`), `bBack` (l. 11, 15; backs up along `ret`), `exAfter` (l. 18–21, `addQuasi`) | DEFINED |
| p. 34 Alg. 3 l. 14–15: on a discrepancy, return by the ports actually used (repair, hub #3112) | `ExCtx.ret`, `bChk`, `bBack` | DEFINED; regression on #17's six-node graph and its variant without edge 5–2 (`TokensProtocolRegression`): agents 1–3 alive after the first 68 events of #17's schedule and after all 126 events of its admissible adaptation, PROVED; the literal schedule has no step at event 68 (agent 2 behind the live agent 1 on a FIFO link), PROVED; correctness in general is #17 |
| p. 34 Property 1, bound `K` | `Kb N Δ` | DEFINED (Property 1 NOT FORMALISED) |
| p. 36 Alg. 4 Verify, lines 1–27 | `vStart` (1–2), `vH`/`vSr`/`vSrWait` (3–10), `vLoop`/`vOther` (11–12), `vH13` (13), `vFwd` (14–19), `vBack` (20–27) | DEFINED |
| p. 35 R4 (items 1–4, triggers) | `r4auto`, `inhibit`, `r4go`, `r4take`, `r4grab`, `r4wake`, `r4fin`; triggers in `vBack 0` and `grab3` | DEFINED |
| p. 36 Alg. 5 Grab-Token | `grab0`–`grab3` | DEFINED |
| p. 37 Alg. 6 Suspend | `sus0`–`sus5`, `scan … true` (progress traversal) | DEFINED |
| p. 37 Alg. 7 Wake-Up | `wk0`, `wk1` | DEFINED |
| p. 31 termination with a map | `Fr.scan` end, `output`, `toMapOutput`, action `.stop []` with `Reply.output` | DEFINED |
| initial rule legal at H (cf. `illegal_take_no_step`) | `dobrev_initial_step`, `dobrev_no_take_full_hand`, `dobrev_not_illegal_take` | PROVED |
| every requested operation is legal; a put puts one token on an empty place | `dobrev_rule_opOK`, `dobrev_put_on_empty`, `dobrev_take_present` | PROVED |
| node and arrival progress clauses of `ProtocolProgress` | `dobrev_node_step`, `dobrev_arrival_step`, `dobrev_progress_clauses` (every configuration) | PROVED |
| p. 30 “never two tokens on the same location” | `dobrev_no_stacking` (every `Reachable` configuration) | PROVED for the guarded protocol (through the guard, see 1 below) |
| guard is a wait, not a dropped step: memory kept | `guard_fires_keeps_state`, `guard_passes` | PROVED |
| p. 30, Claims 2–3: the frames never request an illegal operation (guard never fires) | `GuardNeverFires` | STATED ONLY (hub #17) |
| no undecodable state is reached | `Coded`, `dobrev_rule_coded`, `dobrev_states_coded` (every `Reachable` configuration) | PROVED |
| scheduler-admissible execution, `QueueCoherent`, `SolvesNative`, Theorem 1 | — | NOT FORMALISED (hub #17) |
| memory O(M log N), move bound | — | NOT FORMALISED |

## Reading choices and deviations (honest list)

1. **Legality guard.** When the core reply requests an operation that the current view shows
   to be illegal (put without a token or onto an occupied place, take into a full hand or from
   an empty place, a port beyond the degree), `guard` replaces the whole reply by `holdReply`:
   no operation, no move, the **same state** (`guard_fires_keeps_state`), and a wait (for a put
   onto an occupied place, until that place is empty). The agent's memory therefore never
   advances past a request that did not happen (the first attempt of #16 dropped only the
   operation and advanced the memory; review of 4 Dec 2026). The paper's Claims 2–3 and its
   p. 30 sentence say the guard never fires; that is `GuardNeverFires`, STATED ONLY, for #17.
   So `dobrev_no_stacking` and the progress clauses are facts about the guarded protocol and
   rest on the guard, not on the paper's invariants; with `GuardNeverFires` the guarded and the
   unguarded protocol take the same steps on reachable configurations. Every put of the frames
   is issued in the same step as the check that its place is empty.
2. `K`: the paper's `(4N+1)M(N-1)(Δ+1)` uses `M`, which the agents do not know (p. 31); `Kb`
   uses the bound `M ≤ N·Δ`. Property 1 ("fewer than `K`") still gives what the paper uses.
3. β_w always runs `Sr → H → u → v → (tree path of w reversed) → H → Sr` (length ≤ 2N+1
   instead of ≤ 2N−2). The forward walk from `Sr` and the backward walk from its end are the
   same walk, so Claim 1 holds for it as in the paper.
4. Alg. 3 line 14 is also applied at `v` itself: a candidate `w` is kept only if its degree is
   `d(v)` and its port `l2` is not yet a map edge (`exStart`). The traversal of the local map
   (Alg. 1 line 3, Alg. 6 line 6) visits each map node by its safe-tree path from H and returns
   (O(N²) moves instead of O(N)).
5. The cautious step is abandoned (flag `abort`) when, once the centre is empty, the link is
   found marked; Explore then returns to the main loop, Initialize restarts, a β step re-checks
   the port. Grab-Token line 4: if the other storeroom is empty (the paper says it is not), the
   agent returns to H and restarts Grab-Token.
6. R4 is not applied during Initialize, while the agent's token is on a link (`cs1`, `cs2`) or
   inside R4 (besides the paper's exclusions: Verify line 20 and its β traversals, Grab-Token).
   R4 resets the map to H (the paper's simplification, p. 35).
7. Conjunctive waits (R2 at H, Verify line 13) wait for one violated condition and re-check, so
   the proofs of #17 can use the latched reading (`Configuration.awake`). A token operation
   with no move is a step followed by an immediate (empty-set) wait.
8. An agent terminates at H (`current = 0`); the `stop` path is `[]` (`Solved` reads the map
   output only). An undecodable state makes the agent wait with an empty waiting set; it is
   never reached (`dobrev_states_coded`, PROVED). An empty stack or 256 control frames without
   an atomic step also make the agent wait with an empty waiting set: not reached in the runs
   below, NOT PROVED (a possible silent livelock that #17 must exclude).
   A frame that requests `.go p` with `p ≥ u.degree` becomes a wait in `coreRule`, but the
   operation is still performed and the state advances to the memory after the frames (not the
   old state): a move recorded that never happened. `GuardNeverFires` does not cover this branch
   and `coreRule_go_lt` holds only because of it; that it is never taken on `Reachable`
   configurations is NOT PROVED (#17 must show it; coordinator acceptance note, 8 Dec 2026).
   Since the repair (10) `bBack` moves only through recorded entry ports, which are below the
   degree of the node they were read at; the out-of-degree request found by #17 is gone.
9. `toMapOutput` reads map numbers into `Fin w.n` modulo `w.n` and ports modulo `w.D`;
   `GMap.black` is the map length and `reverse` is not filtered for non-edges. Whether the
   output satisfies `Solved`/`Accurate` is #17.

10. **Discrepancy recovery (hub #3112).** The accepted #16 reading backed up after a failed
   check of Alg. 3 line 14 through the *expected* reverse ports `β[j].2`, including the step
   just taken, whose actual entry port had just been seen to differ. #17 proved that this loses
   all four agents (`TokensProtocolSafety.dobrevProtocol_not_solvesNative`: six-node graph, the
   expected port 2 at node 5 leads into the black hole; without edge 5–2 the expected port is
   beyond the degree). Following Alg. 3 lines 14–15 (p. 34), `bChk` now records the actual entry
   port of every checked step of β (from the start of the candidate test at `u`) in `ExCtx.ret`,
   whether the check succeeds or fails, and `bBack` returns along `ret`, last step first, to the
   start of the candidate test: an expected reverse port is never taken. `exBeta` clears `ret`;
   `bGo`'s give-up branch (`K` waits) backs up the same way. Nothing else of #16 changed.

Sanity runs of the #16 reading, before the repair (evidence only, not proofs and not reproducible from this file): a scratch interpreter of `exec` with the semantics of `TokenPlaces`
under a pseudo-random scheduler terminated with an accurate map, at most Δ agents lost, on
rings of 5 and 6 nodes (every black-hole position), on `K₄` and on the 6-node prism.
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensProtocolImplementation
open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Survey.BlackHoleSearch.TokenPlaces

/-! ## Agent memory -/

/-- A node of the local map. Port tags: `0` not in the map (unexplored or dangerous),
`1` safe edge, `2` quasi-safe edge; the other two numbers are the far node and its port.
`par` = (parent, port at parent, port at this node) of the safe spanning tree. -/
structure NodeRec where
  deg : ℕ
  ports : List (ℕ × ℕ × ℕ)
  par : ℕ × ℕ × ℕ
  deriving Inhabited

/-- Written out: Mathlib's `deriving Encodable` does not work for public types of a module. -/
instance : Encodable NodeRec :=
  Encodable.ofLeftInverse (fun r => (r.deg, r.ports, r.par)) (fun t => ⟨t.1, t.2.1, t.2.2⟩)
    fun _ => rfl

/-- The registers of procedure Explore and Verify (Algorithms 3 and 4). -/
structure ExCtx where
  u : ℕ := 0
  l1 : ℕ := 0
  l2 : ℕ := 0
  dv : ℕ := 0
  w : ℕ := 0
  cands : List ℕ := []
  beta : List (ℕ × ℕ) := []
  nodes : List ℕ := []
  k : ℕ := 0
  pos : ℕ := 0
  neg : ℕ := 0
  ret : List ℕ := []
  deriving Inhabited

/-- Written out, as for `NodeRec`. -/
instance : Encodable ExCtx :=
  Encodable.ofLeftInverse
    (fun r => (r.u, r.l1, r.l2, r.dv, r.w, r.cands, r.beta, r.nodes, r.k, r.pos, r.neg, r.ret))
    (fun ⟨u, l1, l2, dv, w, cands, beta, nodes, k, pos, neg, ret⟩ =>
      ⟨u, l1, l2, dv, w, cands, beta, nodes, k, pos, neg, ret⟩)
    fun _ => rfl

/-- Program points (frames of the control stack). -/
inductive Fr
  | mainLoop | home | route (ps : List ℕ) | scan (x : ℕ) (here prog : Bool)
  | ini0 | ini1 (x : ℕ)
  | cs0 (l : ℕ) (ini : Bool) | cs1 (l : ℕ) (ini : Bool) | cs2 (l : ℕ) (ini : Bool) | cs3 (l : ℕ)
  | exStart (u l1 : ℕ) | exCand | exBeta | bGo (j lp : ℕ) | bChk (j : ℕ)
  | cyc (fwd : Bool) (j left : ℕ) | bWait (o : ℕ) | bBack | exAfter
  | vStart | vH | vSr | vSrWait | vLoop | vOther | vH13 | vFwd (j : ℕ) | vBack (j : ℕ)
  | grab0 | grab1 | grab2 | grab3
  | sus0 | sus1 | sus2 | sus3 | sus4 | sus5
  | wk0 | wk1
  | r4go (wake : Bool) | r4take | r4grab (wake : Bool) | r4wake (wake : Bool) | r4fin
  deriving Countable, Inhabited, DecidableEq

/-- Frames are coded through their countability (the derived `Encodable` handler times out
on 45 constructors). -/
noncomputable instance : Encodable Fr := Encodable.ofCountable Fr

/-- The whole local memory of an agent; its code `Encodable.encode` is the protocol state. -/
structure Mem where
  map : List NodeRec := []
  trace : List (ℕ × ℕ) := []
  pending : Option ℕ := none
  sr1 : Bool := false
  sr2 : Bool := false
  dang1 : Bool := false
  flag : Bool := false
  abort : Bool := false
  ex : ExCtx := {}
  stk : List Fr := [Fr.ini0]
  deriving Countable

noncomputable instance : Encodable Mem := Encodable.ofCountable Mem

/-- The initial memory. -/
def mem0 : Mem := {}

/-! ## Helpers -/

/-- Number of tokens on a place of a `LocalView`, the place given by a natural number
(`none` = centre; a port number `≥ D` has no tokens). -/
def tokL {D : ℕ} (v : LocalView D) : Option ℕ → ℕ
  | none => v.tokens none
  | some q => if h : q < D then v.tokens (some ⟨q, h⟩) else 0

/-- The local view with port labels as natural numbers: the only input of the protocol's
core rule (no port bound `D` in its type). -/
structure NView where
  degree : ℕ
  entry : Option ℕ
  tokens : Option ℕ → ℕ
  carried : ℕ

/-- Forget the port bound of a `LocalView`. -/
def forget {D : ℕ} (v : LocalView D) : NView :=
  ⟨v.degree, v.entry.map Fin.val, tokL v, v.carried⟩

/-- Number of tokens on a place. -/
def tok (v : NView) (q : Option ℕ) : ℕ := v.tokens q

/-- The entry port as a number. -/
def entryN (v : NView) : ℕ :=
  match v.entry with
  | some e => e
  | none => 0

/-- Convert a natural-number port, as `Option ℕ` (`none` for the centre), to a
`Place D` (which is `Option (Fin D)`). `none` becomes `some none` (the centre);
`some q` with `q < D` becomes `some (some ⟨q, h⟩)`; `some q` with `q ≥ D` becomes
`none`, since no such place exists for the bound `D`. -/
def convPlace (D : ℕ) : Option ℕ → Option (Place D)
  | none => some none
  | some q => if h : q < D then some (some ⟨q, h⟩) else none

/-- Convert a natural-number token operation, `Option (Bool × Option ℕ)` where
`true` is a put and `false` is a take (as in `opOK`), to `Option (Bool × Place D)`,
by converting its place with `convPlace D`. `none` stays `none`; `some (b, p)`
becomes `some (b, q)` when `convPlace D p` is `some q`, and `none` when the port
in `p` is at or beyond the bound `D`. -/
def convOp (D : ℕ) : Option (Bool × Option ℕ) → Option (Bool × Place D)
  | none => none
  | some (b, p) =>
    match convPlace D p with
    | some q => some (b, q)
    | none => none

/-- The `NodeRec` at index `x` in the local map `mp`, or `default` when `x` is
beyond the length of `mp`. -/
def nodeAt (mp : List NodeRec) (x : ℕ) : NodeRec := mp.getD x default

/-- The tag (first component) of port `p` in the record `nodeAt mp x`: `0` not in
the map, `1` a safe edge, `2` a quasi-safe edge. When `p` is beyond the port list
of that record, the default triple `(0, 0, 0)` is used, so the tag is `0`. -/
def portTag (mp : List NodeRec) (x p : ℕ) : ℕ := ((nodeAt mp x).ports.getD p (0, 0, 0)).1

/-- The map `mp` with the entry for port `p` in node `x` replaced by `val`. The
node is taken through `nodeAt`, so an out-of-range `x` uses `default` and an
out-of-range `p` leaves the port list unchanged; `List.set` likewise leaves the
list unchanged when `x` or `p` is beyond its length. All other nodes and ports
are unchanged. -/
def setPort (mp : List NodeRec) (x p : ℕ) (val : ℕ × ℕ × ℕ) : List NodeRec :=
  mp.set x { nodeAt mp x with ports := (nodeAt mp x).ports.set p val }

/-- The far nodes `t.2.1` of the port entries `t` of `nodeAt mp x` whose tag
`t.1` is not `0` (safe or quasi-safe edges), in the order they occur in the port
list. -/
def nbrs (mp : List NodeRec) (x : ℕ) : List ℕ :=
  ((nodeAt mp x).ports.filter (fun t => t.1 ≠ 0)).map (fun t => t.2.1)

/-- The safe-tree path from the homebase to `x`, as (outgoing, incoming) port pairs. -/
def pathSteps (mp : List NodeRec) : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | f + 1, x =>
    if x = 0 then [] else
      pathSteps mp f (nodeAt mp x).par.1 ++ [((nodeAt mp x).par.2.1, (nodeAt mp x).par.2.2)]

/-- The nodes reached after each step of `pathSteps`. -/
def pathNodes (mp : List NodeRec) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f + 1, x => if x = 0 then [] else pathNodes mp f (nodeAt mp x).par.1 ++ [x]

/-- The sequence β_w (p. 33): from the storeroom `Sr x` to H, along the safe tree to `u`,
over the new edge `(l1, l2)`, along the reversed safe-tree path of `w` to H and back to `Sr x`. -/
def mkBeta (mp : List NodeRec) (prim e u l1 l2 w : ℕ) : List (ℕ × ℕ) :=
  [(e, prim)] ++ pathSteps mp mp.length u ++ [(l1, l2)] ++
    ((pathSteps mp mp.length w).reverse.map (fun s => (s.2, s.1))) ++ [(prim, e)]

/-- The map node (plus one; `0` = not in the map) expected at each position of β if `v = w`. -/
def mkNodes (mp : List NodeRec) (u w : ℕ) : List ℕ :=
  [0, 1] ++ (pathNodes mp mp.length u).map (· + 1) ++ [w + 1] ++
    ((0 :: pathNodes mp mp.length w).reverse.tail.map (· + 1)) ++ [0]

/-- Ports of the local map not identified as edges (unexplored or dangerous). -/
def count0 (mp : List NodeRec) : ℕ :=
  (mp.map (fun nd => (nd.ports.filter (fun t => t.1 = 0)).length)).sum

/-- The links at H known to be safe: map edges at H and the known storerooms. -/
def knownSafeH (m : Mem) : List ℕ :=
  ((List.range (nodeAt m.map 0).ports.length).filter (fun p => portTag m.map 0 p ≠ 0)) ++
    (if m.sr1 then [0] else []) ++ (if m.sr2 then [1] else [])

/-- The port of H leading to the primary storeroom (`Sr1` = port 0 if known safe, else `Sr2`). -/
def primP (m : Mem) : ℕ := if m.sr1 then 0 else 1

/-- The port leading one step back towards H along the trace. -/
def backP (m : Mem) : ℕ :=
  match m.trace with
  | s :: _ => s.2
  | [] => 0

/-- The bound `K` of Property 1 (p. 34) with the unknown `M` replaced by its bound `N * Δ`. -/
def Kb (N Δ : ℕ) : ℕ := (4 * N + 1) * (N * Δ) * (N - 1) * (Δ + 1)

/-- The memory `m` with the frames `fs` prepended to its control stack `stk`
(so `fs` runs before the frames already on the stack). All other fields of `m`
are unchanged. -/
def push (m : Mem) (fs : List Fr) : Mem := { m with stk := fs ++ m.stk }

/-- Record a newly discovered node from the Explore registers `e := m.ex`: append
a `NodeRec` of degree `e.dv` whose port `e.l2` is the safe edge `(1, e.u, e.l1)`
back to `e.u`, with parent `(e.u, e.l1, e.l2)`, and set port `e.l1` of node
`e.u` in `m.map` to the safe edge `(1, b, e.l2)`, where `b := m.map.length` is
the index of the appended node. All other fields of `m` are unchanged. -/
def addNode (m : Mem) : Mem :=
  let e := m.ex
  let b := m.map.length
  let nd : NodeRec := ⟨e.dv, (List.replicate e.dv (0, 0, 0)).set e.l2 (1, e.u, e.l1), (e.u, e.l1, e.l2)⟩
  { m with map := setPort m.map e.u e.l1 (1, b, e.l2) ++ [nd] }

/-- Mark the edge between the Explore nodes `e.u` and `e.w` (from `e := m.ex`)
quasi-safe in both directions: set port `e.l1` of node `e.u` to `(2, e.w, e.l2)`
and then port `e.l2` of node `e.w` to `(2, e.u, e.l1)`, using the map produced
by the first update for the second. All other fields of `m` are unchanged. -/
def addQuasi (m : Mem) : Mem :=
  let e := m.ex
  { m with map := setPort (setPort m.map e.u e.l1 (2, e.w, e.l2)) e.w e.l2 (2, e.u, e.l1) }

/-- Reset a local map to its homebase node only: `[]` stays `[]`, and `nd :: _`
becomes the single record `⟨nd.deg, List.replicate nd.deg (0, 0, 0), (0, 0, 0)⟩`,
keeping the first node's degree, clearing every port tag and the parent triple,
and discarding all other nodes. -/
def resetMap : List NodeRec → List NodeRec
  | [] => []
  | nd :: _ => [⟨nd.deg, List.replicate nd.deg (0, 0, 0), (0, 0, 0)⟩]

/-- Whether the Wake-Up frame `Fr.wk0` occurs anywhere in the control stack
`stk`. -/
def hasWake (stk : List Fr) : Bool := stk.contains Fr.wk0

/-- Frames during which rule R4 is not applied (p. 35: Verify line 20 and its β traversals,
Grab-Token; also while a token is out on a link (cs1, cs2), during Initialize and inside R4). -/
def inhibit (stk : List Fr) : Bool :=
  stk.any fun f => match f with
    | .grab0 | .grab1 | .grab2 | .grab3 | .vFwd _ | .vBack _ | .cs1 _ _ | .cs2 _ _
    | .ini0 | .ini1 _ | .r4go _ | .r4take | .r4grab _ | .r4wake _ | .r4fin => true
    | _ => false

/-- The map the agent outputs when it terminates (Algorithm 1 line 9). -/
structure GMap where
  home : ℕ
  current : ℕ
  black : ℕ
  degree : ℕ → ℕ
  target : ℕ → ℕ → ℕ
  reverse : ℕ → ℕ → ℕ

/-- The `GMap` output from the local map `m.map`, with `b := m.map.length`:
`home` and `current` are `0` and `black` is `b`. `degree x` is the degree of
`nodeAt m.map x` when `x < b` and `0` otherwise. `target x p` is the far node
`t.2.1` of the port entry `t` of node `x` when `x < b` and `t.1 ≠ 0`, and `b`
(the black-hole sentinel) otherwise, using `(0, 0, 0)` when `p` is beyond the
port list. `reverse x p` is the return port `t.2.2` of that same port entry
(with the same default), without the `x < b` or tag check. -/
def output (m : Mem) : GMap :=
  let b := m.map.length
  { home := 0, current := 0, black := b,
    degree := fun x => if x < b then (nodeAt m.map x).deg else 0,
    target := fun x p =>
      let t := (nodeAt m.map x).ports.getD p (0, 0, 0)
      if x < b ∧ t.1 ≠ 0 then t.2.1 else b,
    reverse := fun x p => ((nodeAt m.map x).ports.getD p (0, 0, 0)).2.2 }

inductive GAct
  | wait
  | go (p : ℕ)

/-- Result of interpreting one frame. -/
inductive Res
  | act (o : Option (Bool × Option ℕ)) (a : GAct) (wf : List (Option ℕ)) (m : Mem)
  | ctl (m : Mem)
  | fin (g : GMap) (m : Mem)

/-! ## The rules -/

/-- One frame. `m.stk` is the stack below the frame. -/
def step1 (N Δ : ℕ) (v : NView) (m : Mem) : Fr → Res
  | .mainLoop => .ctl (push m [.home, .scan 0 false false, .mainLoop])
  | .home =>
    match m.trace with
    | [] => .ctl m
    | s :: _ => .act none (.go s.2) [] (push m [.home])
  | .route ps =>
    match ps with
    | [] => .ctl m
    | p :: ps => .act none (.go p) [] (push m [.route ps])
  | .scan x here prog =>
    if !here then
      if m.map.length ≤ x then
        if prog then .ctl m
        else if m.map.length + 1 = N ∧ count0 m.map ≤ Δ then .fin (output m) m
        else .ctl (push m [.home, .sus0])
      else .ctl (push m [.route ((pathSteps m.map m.map.length x).map Prod.fst), .scan x true prog])
    else
      match (List.range (nodeAt m.map x).deg).find?
          (fun p => decide (portTag m.map x p = 0 ∧ tok v (some p) = 0)) with
      | some p =>
        if prog then .ctl (push { m with flag := true } [.home])
        else .ctl (push m [.cs0 p false, .exStart x p])
      | none => .ctl (push m [.home, .scan (x + 1) false prog])
  | .ini0 =>
    let m := if m.map.isEmpty then
      { m with map := [⟨v.degree, List.replicate v.degree (0, 0, 0), (0, 0, 0)⟩] } else m
    if 0 < tok v (some 0) ∧ 0 < tok v (some 1) then
      .act none .wait [some 0, some 1] (push m [.ini0])
    else
      let x := if tok v (some 0) = 0 then 0 else 1
      .ctl (push { m with dang1 := decide (x = 1) } [.cs0 x true, .ini1 x])
  | .ini1 _ =>
    if m.abort then .ctl (push { m with abort := false } [.ini0])
    else .act none (.go (entryN v)) [] (push m [.mainLoop])
  | .cs0 l ini =>
    if 0 < tok v none then .act none .wait [none] (push m [.cs0 l ini])
    else if 0 < tok v (some l) then .ctl { m with abort := true }
    else .act (some (true, some l)) (.go l) [] (push m [.cs1 l ini])
  | .cs1 l ini => .act none (.go (entryN v)) [] (push m [.cs2 l ini])
  | .cs2 l ini =>
    let m := if ini then (if l = 0 then { m with sr1 := true } else { m with sr2 := true }) else m
    .act (some (false, some l)) .wait []
      (push m [.home, .wk0, .home, .route (m.trace.reverse.map Prod.fst), .cs3 l])
  | .cs3 l => .act none (.go l) [] m
  | .exStart u l1 =>
    if m.abort then .ctl { m with abort := false }
    else
      let l2 := entryN v
      let dv := v.degree
      let cs := (List.range m.map.length).filter (fun x => decide (x ≠ u ∧ x ∉ nbrs m.map u ∧
        (nodeAt m.map x).deg = dv ∧ portTag m.map x l2 = 0))
      .ctl (push { m with ex := { m.ex with u := u, l1 := l1, l2 := l2, dv := dv, cands := cs } }
        [.exCand])
  | .exCand =>
    match m.ex.cands with
    | [] => .ctl (addNode m)
    | x :: rest =>
      .ctl (push { m with ex := { m.ex with w := x, cands := rest } }
        [.home, .route [primP m], .exBeta])
  | .exBeta =>
    let b := mkBeta m.map (primP m) (entryN v) m.ex.u m.ex.l1 m.ex.l2 m.ex.w
    let ns := mkNodes m.map m.ex.u m.ex.w
    let kk := 2 + (pathSteps m.map m.map.length m.ex.u).length
    .ctl (push { m with ex := { m.ex with beta := b, nodes := ns, k := kk, ret := [] } } [.bGo 0 0])
  | .bGo j lp =>
    let n := m.ex.beta.length
    if n ≤ j then .ctl (push m [.vStart, .exAfter])
    else
      let s := m.ex.beta.getD j (0, 0)
      if j < m.ex.k then .act none (.go s.1) [] (push m [.bGo (j + 1) 0])
      else if 0 < tok v (some s.1) then
        if lp < Kb N Δ then
          .ctl (push m [.cyc false j n, .bWait s.1, .cyc true j n, .bGo j (lp + 1)])
        else .ctl (push m [.bBack, .exCand])
      else .ctl (push m [.cs0 s.1 false, .bChk j])
  | .bChk j =>
    if m.abort then .ctl (push { m with abort := false } [.bGo j 0])
    else
      let s := m.ex.beta.getD j (0, 0)
      let nd := m.ex.nodes.getD (j + 1) 0
      let m := { m with ex := { m.ex with ret := entryN v :: m.ex.ret } }
      if entryN v = s.2 ∧ (nd = 0 ∨ v.degree = (nodeAt m.map (nd - 1)).deg) then
        .ctl (push m [.bGo (j + 1) 0])
      else .ctl (push m [.bBack, .exCand])
  | .cyc fwd j left =>
    let n := m.ex.beta.length
    if left = 0 ∨ n = 0 then .ctl m
    else if fwd then
      .act none (.go (m.ex.beta.getD j (0, 0)).1) [] (push m [.cyc true ((j + 1) % n) (left - 1)])
    else
      let j' := (j + n - 1) % n
      .act none (.go (m.ex.beta.getD j' (0, 0)).2) [] (push m [.cyc false j' (left - 1)])
  | .bWait o =>
    if 0 < tok v (some o) then .act none .wait [some o] (push m [.bWait o]) else .ctl m
  | .bBack =>
    match m.ex.ret with
    | [] => .ctl m
    | e :: rest => .act none (.go e) [] (push { m with ex := { m.ex with ret := rest } } [.bBack])
  | .exAfter => if m.flag then .ctl (addQuasi m) else .ctl (push m [.exCand])
  | .vStart => .ctl (push { m with ex := { m.ex with pos := 0, neg := 0 } } [.home, .vH])
  | .vH =>
    if 0 < tok v none then .act none .wait [none] (push m [.vH])
    else .act none (.go (primP m)) [] (push m [.vSr])
  | .vSr =>
    if tok v none = 0 then
      .act (some (true, none)) (.go (backP m)) [] (push m [.route [primP m], .vLoop])
    else .ctl (push m [.vSrWait])
  | .vSrWait =>
    if 0 < tok v none then .act none .wait [none] (push m [.vSrWait])
    else .act none (.go (backP m)) [] (push m [.vH])
  | .vLoop =>
    if m.sr1 ∧ m.sr2 then .ctl (push m [.home, .route [1], .vOther, .home, .vH13])
    else .ctl (push m [.home, .vH13])
  | .vOther => if 0 < tok v none then .act none .wait [none] (push m [.vOther]) else .ctl m
  | .vH13 =>
    if 0 < tok v none then .act none .wait [none] (push m [.vH13])
    else
      match (knownSafeH m).find? (fun p => decide (0 < tok v (some p))) with
      | some p => .act none .wait [some p] (push m [.vH13])
      | none => .act none (.go (primP m)) [] (push m [.vFwd 0])
  | .vFwd j =>
    let n := m.ex.beta.length
    if n ≤ j then
      let m := if 0 < tok v none then { m with ex := { m.ex with pos := m.ex.pos + 1 } }
        else { m with ex := { m.ex with neg := m.ex.neg + 1 } }
      .ctl (push m [.vBack n])
    else .act none (.go (m.ex.beta.getD j (0, 0)).1) [] (push m [.vFwd (j + 1)])
  | .vBack j =>
    if j = 0 then
      if tok v none = 0 then .ctl { m with stk := [.r4go (hasWake m.stk), .r4fin] }
      else if m.ex.pos < Kb N Δ ∧ m.ex.neg < Kb N Δ then .ctl (push m [.vLoop])
      else .act (some (false, none)) .wait [] { m with flag := decide (Kb N Δ ≤ m.ex.pos) }
    else .act none (.go (m.ex.beta.getD (j - 1) (0, 0)).2) [] (push m [.vBack (j - 1)])
  | .grab0 =>
    if 0 < v.carried then .ctl m
    else if 0 < tok v none then .act (some (false, none)) .wait [] m
    else .act none (.go (primP m)) [] (push m [.grab1])
  | .grab1 =>
    if 0 < tok v none then .act (some (false, none)) .wait [] m
    else .act none (.go (backP m)) [] (push m [.grab2])
  | .grab2 =>
    if 0 < tok v none then .act (some (false, none)) .wait [] m
    else .act none (.go (1 - primP m)) [] (push m [.grab3])
  | .grab3 =>
    if 0 < tok v none then
      let known := if 1 - primP m = 0 then m.sr1 else m.sr2
      if known || m.stk.contains Fr.r4fin then .act (some (false, none)) .wait [] m
      else .act (some (false, none)) .wait [] { m with stk := [.r4wake (hasWake m.stk), .r4fin] }
    else .act none (.go (backP m)) [] (push m [.grab0])
  | .sus0 =>
    if 0 < tok v none then .act none .wait [none] (push m [.sus0])
    else
      match (knownSafeH m).find? (fun p => decide (0 < tok v (some p))) with
      | some p => .act none .wait [some p] (push m [.sus0])
      | none => .act (some (true, none)) (.go (primP m)) [] (push m [.sus1])
  | .sus1 => .act none (.go (backP m)) [] (push { m with flag := decide (0 < tok v none) } [.sus2])
  | .sus2 =>
    if tok v none = 0 then .ctl (push m [.grab0])
    else if !m.flag then .ctl (push { m with flag := false } [.scan 0 false true, .sus3])
    else .act (some (false, none)) (.go (primP m)) [] (push m [.sus5])
  | .sus3 => if m.flag then .ctl (push m [.grab0]) else .ctl (push m [.sus4])
  | .sus4 =>
    if tok v none = 0 then .ctl (push m [.grab0])
    else .act none .wait
      (none :: (if m.dang1 && !m.sr1 && decide (0 < tok v (some 0)) then [some 0] else []))
      (push m [.sus4])
  | .sus5 => if 0 < tok v none then .act none .wait [none] (push m [.sus5]) else .ctl m
  | .wk0 => if tok v none = 0 then .ctl m else .act none (.go (primP m)) [] (push m [.wk1])
  | .wk1 =>
    if 0 < tok v none then .ctl m
    else .act (some (true, none)) (.go (backP m)) [] (push m [.route [primP m], .home, .grab0])
  | .r4go wake =>
    if v.carried = 0 ∧ m.sr1 = false then
      .ctl (push m [.home, .route [1], .r4take, .home, .r4grab wake])
    else .ctl (push m [.home, .r4grab wake])
  | .r4take =>
    if 0 < tok v none ∧ v.carried = 0 then .act (some (false, none)) .wait [] m else .ctl m
  | .r4grab wake =>
    if v.carried = 0 then .ctl (push m [.grab0, .r4wake wake]) else .ctl (push m [.r4wake wake])
  | .r4wake wake => if wake then .ctl (push m [.home, .wk0]) else .ctl m
  | .r4fin =>
    let mp := resetMap m.map
    .ctl { m with sr1 := true, sr2 := true, dang1 := false, map := mp, stk := [.mainLoop] }

/-- Run control frames until an atomic computational step (bounded by `fuel`). -/
def exec (N Δ : ℕ) (v : NView) : ℕ → Mem → Res
  | 0, m => .act none .wait [] m
  | f + 1, m =>
    match m.stk with
    | [] => .act none .wait [] m
    | fr :: rest =>
      match step1 N Δ v { m with stk := rest } fr with
      | .ctl m' => exec N Δ v f m'
      | r => r

/-- Arrival bookkeeping: extend the trace by the step just taken, cancelling an immediate return. -/
def arrive (v : NView) (m : Mem) : Mem :=
  match m.pending with
  | none => m
  | some p =>
    match v.entry with
    | none => { m with pending := none }
    | some e =>
      { m with pending := none,
               trace := match m.trace with
                 | s :: t => if p = s.2 then t else (p, e) :: m.trace
                 | [] => [(p, e)] }

/-- Rule R4, automatic trigger (p. 35): at H, remembering that `Sr1` was marked dangerous,
the agent sees link #1 unmarked. -/
def r4auto (v : NView) (m : Mem) : Mem :=
  if m.trace.isEmpty && m.dang1 && !m.sr1 && decide (tok v (some 0) = 0) && !inhibit m.stk then
    { m with stk := [.r4go (hasWake m.stk), .r4fin] }
  else m

/-- A reply over natural-number-free types except the map output. -/
structure GReply (D : ℕ) where
  operation : Option (Bool × Place D)
  state : ℕ
  action : MobilityMatters.Papers.BlackHoleModel.Action D
  waitFor : Finset (Place D)
  output : Option GMap

def placeOK {D : ℕ} (v : LocalView D) : Place D → Bool
  | none => true
  | some q => decide (q.val < v.degree)

/-- An operation is legal on the view: a put from a full hand onto an empty valid place,
a take into an empty hand from an occupied valid place. -/
def opOK {D : ℕ} (v : LocalView D) : Option (Bool × Place D) → Bool
  | none => true
  | some (true, p) => placeOK v p && decide (v.carried = 1) && decide (v.tokens p = 0)
  | some (false, p) => placeOK v p && decide (v.carried = 0) && decide (0 < v.tokens p)

/-- The action of the core rule. -/
inductive CAct
  | wait
  | go (p : ℕ)
  | stop

/-- A reply of the core rule, over natural-number ports (no port bound `D` in its type). -/
structure CReply where
  op : Option (Bool × Option ℕ)
  state : ℕ
  act : CAct
  wf : List (Option ℕ)
  out : Option GMap

/-- **The core rule** of one computational step (p. 31): decode the memory, record the
arrival, apply the R4 trigger, run the control frames. Its inputs are `N`, `Δ`, the state and
the local view with natural-number ports; nothing about the graph or the port bound `D`. A move
is requested only through a port below the degree. -/
noncomputable def coreRule (N Δ : ℕ) (s : ℕ) (u : NView) : CReply :=
  match Encodable.decode (α := Mem) s with
  | none => ⟨none, s, .wait, [], none⟩
  | some m0 =>
    match exec N Δ u 256 (r4auto u (arrive u m0)) with
    | .act o a wf m' =>
      match a with
      | .wait => ⟨o, Encodable.encode m', .wait, wf, none⟩
      | .go p =>
        if p < u.degree then ⟨o, Encodable.encode { m' with pending := some p }, .go p, wf, none⟩
        else ⟨o, Encodable.encode m', .wait, wf, none⟩
    | .fin g m' => ⟨none, Encodable.encode m', .stop, [], some g⟩
    | .ctl m' => ⟨none, Encodable.encode m', .wait, [], none⟩

/-- Typing of a core reply at the port bound `D`: ports become `Fin D`. This is the only place
where `D` enters; on a real view (`degree ≤ D`) it never changes a move (`dobrev_port_bound_inert`). -/
def decorate (D : ℕ) (r : CReply) : GReply D :=
  ⟨convOp D r.op, r.state,
   (match r.act with
    | .wait => .wait
    | .go p => if h : p < D then .go ⟨p, h⟩ else .wait
    | .stop => .stop []),
   (r.wf.filterMap (convPlace D)).toFinset, r.out⟩

/-- The reply when the requested operation is not legal on the view: no operation, the
**state is kept** (the agent's memory does not advance), and the agent waits; for a put onto an
occupied place it waits until that place is empty (the waiting of R2/R3, p. 33), otherwise it
re-evaluates at its next activation. -/
def holdReply {D : ℕ} (s : ℕ) (o : Option (Bool × Place D)) : GReply D :=
  ⟨none, s, .wait, (match o with | some (true, p) => {p} | _ => ∅), none⟩

/-- The legality guard: a legal reply passes unchanged, an illegal one becomes `holdReply`. -/
def guard {D : ℕ} (s : ℕ) (v : LocalView D) (r : GReply D) : GReply D :=
  if opOK v r.operation = true then r else holdReply s r.operation

/-- The generic rule: the core rule on the forgotten view, typed at `D`, behind the guard. -/
noncomputable def genRule (N Δ D : ℕ) (s : ℕ) (v : LocalView D) : GReply D :=
  guard s v (decorate D (coreRule N Δ s (forget v)))

theorem guard_opOK {D : ℕ} (s : ℕ) (v : LocalView D) (r : GReply D) :
    opOK v (guard s v r).operation = true := by
  unfold guard
  split
  · assumption
  · rfl

theorem genRule_opOK (N Δ D s : ℕ) (v : LocalView D) :
    opOK v (genRule N Δ D s v).operation = true := guard_opOK _ _ _

def toFin (w : GraphInst) (x : ℕ) : Fin w.n :=
  ⟨x % w.n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) w.h.isLt)⟩

def toMapOutput (w : GraphInst) (g : GMap) : MapOutput w where
  home := toFin w g.home
  current := toFin w g.current
  black := toFin w g.black
  degree := fun u => g.degree u.val
  target := fun u p => toFin w (g.target u.val p.val)
  reverse := fun u p => ⟨g.reverse u.val p.val % w.D, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) p.isLt)⟩

/-- A protocol on `w` from a generic rule; `w` enters through the types of the reply and, in
`toMapOutput`, through the values `w.n` and `w.D` (indices reduced modulo them). -/
noncomputable def ofGeneric (w : GraphInst) (g : ℕ → LocalView w.D → GReply w.D) : TokenPlaces.Protocol w where
  initialState := Encodable.encode mem0
  rule := fun s v =>
    let r := g s v
    ⟨r.operation, r.state, r.action, r.waitFor, r.output.map (toMapOutput w)⟩

/-- **The Dobrev–Flocchini–Královič–Santoro token protocol** (TCS 472 (2013), §3). -/
noncomputable def dobrevProtocol (w : GraphInst) : TokenPlaces.Protocol w :=
  ofGeneric w (genRule w.n (delta w) w.D)

/-! ## Sanity facts -/

/-- **Uniformity** (p. 31: the agents know only `N` and `Δ`). The rule of the protocol on `w`
is the guard and the `D`-typing applied to `coreRule w.n (delta w)`, whose type mentions neither
the graph nor the port bound: the rule reads `w` only through `w.n`, `delta w` and the local view
(`forget v`), plus the view itself in the guard. `D` only types the reply
(`dobrev_port_bound_inert`). -/
theorem dobrevProtocol_uniform (w : GraphInst) (s : ℕ) (v : LocalView w.D) :
    (dobrevProtocol w).rule s v =
      let r := guard s v (decorate w.D (coreRule w.n (delta w) s (forget v)))
      ⟨r.operation, r.state, r.action, r.waitFor, r.output.map (toMapOutput w)⟩ := rfl

/-- Every operation requested by the protocol is legal on the view in which it is requested. -/
theorem dobrev_rule_opOK (w : GraphInst) (s : ℕ) (v : LocalView w.D) :
    opOK v ((dobrevProtocol w).rule s v).operation = true :=
  genRule_opOK _ _ _ _ _

/-- A put requested by the protocol puts exactly the carried token on an empty valid place. -/
theorem dobrev_put_on_empty (w : GraphInst) (s : ℕ) (v : LocalView w.D) (p : Place w.D)
    (h : ((dobrevProtocol w).rule s v).operation = some (true, p)) :
    v.tokens p = 0 ∧ v.carried = 1 ∧ placeOK v p = true := by
  have hk := dobrev_rule_opOK w s v
  rw [h] at hk
  simp only [opOK, Bool.and_eq_true, decide_eq_true_eq] at hk
  exact ⟨hk.2, hk.1.2, hk.1.1⟩

/-- A take requested by the protocol is into an empty hand from an occupied valid place. -/
theorem dobrev_take_present (w : GraphInst) (s : ℕ) (v : LocalView w.D) (p : Place w.D)
    (h : ((dobrevProtocol w).rule s v).operation = some (false, p)) :
    0 < v.tokens p ∧ v.carried = 0 ∧ placeOK v p = true := by
  have hk := dobrev_rule_opOK w s v
  rw [h] at hk
  simp only [opOK, Bool.and_eq_true, decide_eq_true_eq] at hk
  exact ⟨hk.2, hk.1.2, hk.1.1⟩

theorem valid_of_placeOK {w : GraphInst} {x : Fin w.n} {v : LocalView w.D} {p : Place w.D}
    (hdeg : v.degree = w.G.degree x) (h : placeOK v p = true) :
    ∀ q, p = some q → q.val < w.G.degree x := by
  intro q hq
  subst hq
  simpa [placeOK, hdeg] using h

/-- A legal operation on a view that shows the resources at `x` is a `Chosen` token change. -/
theorem chosen_of_opOK {w : GraphInst} {k : ℕ} (r0 : Resources w k) (i : Fin k) (x : Fin w.n)
    (v : LocalView w.D) (hdeg : v.degree = w.G.degree x)
    (htok : ∀ p, v.tokens p = r0.places (x, p)) (hcar : v.carried = r0.carry i)
    (o : Option (Bool × Place w.D)) (h : opOK v o = true) :
    ∃ r, Chosen r0 r i x o ∧ TokenChange i x r0 r := by
  rcases o with _ | ⟨_ | _, p⟩
  · exact ⟨r0, rfl, TokenChange.keep r0⟩
  · simp only [opOK, Bool.and_eq_true, decide_eq_true_eq] at h
    have hv := valid_of_placeOK hdeg h.1.1
    have he : r0.carry i = 0 := hcar ▸ h.1.2
    have hp : 0 < r0.places (x, p) := htok p ▸ h.2
    exact ⟨_, ⟨hv, he, hp, rfl⟩, TokenChange.take r0 p hv he hp⟩
  · simp only [opOK, Bool.and_eq_true, decide_eq_true_eq] at h
    have hv := valid_of_placeOK hdeg h.1.1
    have he : r0.carry i = 1 := hcar ▸ h.1.2
    exact ⟨_, ⟨hv, he, rfl⟩, TokenChange.put r0 p hv he⟩

/-- An enabled agent always has a computational step (no illegal request blocks it). -/
theorem dobrev_node_step (w : GraphInst) {k : ℕ} (b : Fin w.n) (c : Configuration w k) (i : Fin k)
    (hen : Enabled c i) : ∃ d, Step b (dobrevProtocol w) c d i false := by
  obtain ⟨r, hc, ht⟩ := chosen_of_opOK c.resources i (c.agents.pos i) (localView c i) rfl
    (fun _ => rfl) rfl _ (dobrev_rule_opOK w _ _)
  exact ⟨_, Step.node c i r hen hc ht⟩

theorem delivered_pos {w : GraphInst} {k : ℕ} (c : Configuration w k) (b : Fin w.n) (i : Fin k)
    (p : Fin w.D) (safe : w.G.nbr (c.agents.pos i) p ≠ b) :
    (delivered c b i p).agents.pos i = w.G.nbr (c.agents.pos i) p := by
  simp [delivered, MobilityMatters.Papers.BlackHoleModel.arriveStep,
    MobilityMatters.Papers.BlackHoleModel.net, safe]

/-- The head of the queue of a safe link always has an arrival step. -/
theorem dobrev_arrival_step (w : GraphInst) {k : ℕ} (b : Fin w.n) (c : Configuration w k)
    (i : Fin k) (p : Fin w.D) (tail : List (Fin k))
    (transit : c.agents.status i = .transit p) (fifo : c.queue (c.agents.pos i, p) = i :: tail)
    (safe : w.G.nbr (c.agents.pos i) p ≠ b) : ∃ d, Step b (dobrevProtocol w) c d i false := by
  have hpos := delivered_pos c b i p safe
  obtain ⟨r, hc, ht⟩ := chosen_of_opOK c.resources i (w.G.nbr (c.agents.pos i) p)
    (localView (delivered c b i p) i)
    (by show w.G.degree ((delivered c b i p).agents.pos i) = _; rw [hpos])
    (fun q => by show c.resources.places ((delivered c b i p).agents.pos i, q) = _; rw [hpos])
    rfl _ (dobrev_rule_opOK w _ _)
  exact ⟨_, Step.arrival c i p tail transit fifo safe r hc ht⟩

/-- The two progress clauses of `ProtocolProgress` hold for the protocol, on every
configuration (reachable or not). The third clause (a scheduler-admissible execution) and
`SolvesNative` are task #17. -/
theorem dobrev_progress_clauses (w : GraphInst) (b : Fin w.n) :
    (∀ c : Configuration w (delta w + 1), Reachable b (dobrevProtocol w) c →
      ∀ i, Enabled c i → ∃ d, Step b (dobrevProtocol w) c d i false) ∧
    (∀ c : Configuration w (delta w + 1), Reachable b (dobrevProtocol w) c →
      ∀ i p tail, c.agents.status i = .transit p →
        c.queue (c.agents.pos i, p) = i :: tail → w.G.nbr (c.agents.pos i) p ≠ b →
        ∃ d, Step b (dobrevProtocol w) c d i false) :=
  ⟨fun c _ i hen => dobrev_node_step w b c i hen,
   fun c _ i p tail ht hf hs => dobrev_arrival_step w b c i p tail ht hf hs⟩

/-- The initial rule is legal at the homebase: every agent has a step from the initial
configuration (contrast `illegal_take_no_step`). -/
theorem dobrev_initial_step (w : GraphInst) {k : ℕ} (b : Fin w.n) (i : Fin k) :
    ∃ d, Step b (dobrevProtocol w) (initial w k (dobrevProtocol w)) d i false :=
  dobrev_node_step w b _ i ⟨rfl, Or.inr (Or.inl rfl)⟩

/-- With a full hand (as at the homebase initially) the protocol never asks to take a token. -/
theorem dobrev_no_take_full_hand (w : GraphInst) (s : ℕ) (v : LocalView w.D) (hv : v.carried = 1)
    (p : Place w.D) : ((dobrevProtocol w).rule s v).operation ≠ some (false, p) := by
  intro h
  have := (dobrev_take_present w s v p h).2.1
  omega

/-- The hypothesis of `illegal_take_no_step` fails for this protocol. -/
theorem dobrev_not_illegal_take (w : GraphInst) :
    ¬ ∀ v, ((dobrevProtocol w).rule (dobrevProtocol w).initialState v).operation =
      some (false, none) := fun h =>
  dobrev_no_take_full_hand w _ ⟨0, none, fun _ => 0, 1⟩ rfl none (h _)

theorem places_le_of_chosen {w : GraphInst} {k : ℕ} (r0 r : Resources w k) (i : Fin k)
    (x : Fin w.n) (v : LocalView w.D) (htok : ∀ p, v.tokens p = r0.places (x, p))
    (o : Option (Bool × Place w.D)) (h : opOK v o = true) (hc : Chosen r0 r i x o)
    (ih : ∀ z, r0.places z ≤ 1) : ∀ z, r.places z ≤ 1 := by
  classical
  rcases o with _ | ⟨_ | _, p⟩
  · have hr : r = r0 := hc
    subst hr; exact ih
  · obtain ⟨_, _, _, rfl⟩ := hc
    intro z
    by_cases hz : z = (x, p)
    · subst hz; simp only [replace, Function.update_self]; have := ih (x, p); omega
    · simp only [replace, Function.update_of_ne hz]; exact ih z
  · simp only [opOK, Bool.and_eq_true, decide_eq_true_eq] at h
    have h0 : r0.places (x, p) = 0 := htok p ▸ h.2
    obtain ⟨_, _, rfl⟩ := hc
    intro z
    by_cases hz : z = (x, p)
    · subst hz; simp only [replace, Function.update_self]; omega
    · simp only [replace, Function.update_of_ne hz]; exact ih z

/-- **No stacking.** On every finitely reachable configuration no place (node centre or port)
holds two tokens. -/
theorem dobrev_no_stacking (w : GraphInst) {k : ℕ} (b : Fin w.n) {c : Configuration w k}
    (h : Reachable b (dobrevProtocol w) c) : ∀ z, c.resources.places z ≤ 1 := by
  induction h with
  | initial => intro z; simp [initial]
  | @next c _ i _ _ hs ih =>
    cases hs with
    | delay => exact ih
    | node _ r en hc ht =>
      rw [compute_resources]
      exact places_le_of_chosen _ r i _ (localView c i) (fun _ => rfl) _
        (dobrev_rule_opOK w _ _) hc ih
    | arrival _ p tail transit fifo safe r hc ht =>
      rw [compute_resources]
      have hpos := delivered_pos c b i p safe
      exact places_le_of_chosen c.resources r i _ (localView (delivered c b i p) i)
        (fun q => by show c.resources.places ((delivered c b i p).agents.pos i, q) = _; rw [hpos])
        _ (dobrev_rule_opOK w _ _) hc ih
    | death i p tail transit fifo black => exact ih

/-! ## The guard keeps the memory, the port bound is inert, states are codes -/

/-- When the guard fires, the agent performs no operation, does not move and **keeps its
state**: its memory does not advance past the illegal request. -/
theorem guard_fires_keeps_state {D : ℕ} (s : ℕ) (v : LocalView D) (r : GReply D)
    (h : opOK v r.operation = false) :
    (guard s v r).state = s ∧ (guard s v r).operation = none ∧ (guard s v r).action = .wait := by
  simp [guard, h, holdReply]

/-- When the guard does not fire, the reply is the core reply unchanged. -/
theorem guard_passes {D : ℕ} (s : ℕ) (v : LocalView D) (r : GReply D)
    (h : opOK v r.operation = true) : guard s v r = r := by
  simp [guard, h]

/-- The core rule requests a move only through a port below the degree of the view. -/
theorem coreRule_go_lt (N Δ s : ℕ) (u : NView) (p : ℕ)
    (h : (coreRule N Δ s u).act = .go p) : p < u.degree := by
  unfold coreRule at h
  split at h
  · simp at h
  · split at h
    · split at h
      · simp at h
      · split at h
        · simp only [CAct.go.injEq] at h
          subst h
          assumption
        · simp at h
    · simp at h
    · simp at h

/-- Real views have degree at most the port bound. -/
theorem localView_degree_le {w : GraphInst} {k : ℕ} (c : Configuration w k) (i : Fin k) :
    (localView c i).degree ≤ w.D := w.G.degree_le _

theorem decorate_go {D : ℕ} (r : CReply) (p : ℕ) (hp : p < D) (h : r.act = .go p) :
    (decorate D r).action = .go ⟨p, hp⟩ := by
  simp [decorate, h, hp]

/-- **The port bound is inert on real views.** If the view has `degree ≤ D` (every
`localView`, `localView_degree_le`), each move of the core rule is typed at `D` as the same
port: the `p < D` test of `decorate` never turns a move into a wait. -/
theorem dobrev_port_bound_inert (w : GraphInst) (s : ℕ) (v : LocalView w.D)
    (hv : v.degree ≤ w.D) (p : ℕ) (h : (coreRule w.n (delta w) s (forget v)).act = .go p) :
    ∃ hp : p < w.D,
      (decorate w.D (coreRule w.n (delta w) s (forget v))).action = .go ⟨p, hp⟩ :=
  have hp : p < w.D := lt_of_lt_of_le (coreRule_go_lt _ _ _ _ p h) hv
  ⟨hp, decorate_go _ p hp h⟩

/-- Every move the protocol requests is through a valid port of the current node. -/
theorem dobrev_go_valid (w : GraphInst) (s : ℕ) (v : LocalView w.D) (q : Fin w.D)
    (h : ((dobrevProtocol w).rule s v).action = .go q) : q.val < v.degree := by
  change (genRule w.n (delta w) w.D s v).action = .go q at h
  unfold genRule guard at h
  split at h
  · unfold decorate at h
    simp only at h
    split at h
    · simp at h
    · rename_i p hact
      split at h
      · simp only [MobilityMatters.Papers.BlackHoleModel.Action.go.injEq] at h
        subst h
        exact coreRule_go_lt _ _ _ _ _ hact
      · simp at h
    · simp at h
  · simp [holdReply] at h

/-- A natural number is the code of an agent memory. -/
def Coded (s : ℕ) : Prop := ∃ m : Mem, s = Encodable.encode m

theorem coreRule_state (N Δ s : ℕ) (u : NView) :
    (coreRule N Δ s u).state = s ∨ Coded (coreRule N Δ s u).state := by
  unfold coreRule
  split
  · exact Or.inl rfl
  · split
    · split
      · exact Or.inr ⟨_, rfl⟩
      · split
        · exact Or.inr ⟨_, rfl⟩
        · exact Or.inr ⟨_, rfl⟩
    · exact Or.inr ⟨_, rfl⟩
    · exact Or.inr ⟨_, rfl⟩

theorem dobrev_rule_coded (w : GraphInst) (s : ℕ) (v : LocalView w.D) (hs : Coded s) :
    Coded ((dobrevProtocol w).rule s v).state := by
  change Coded (genRule w.n (delta w) w.D s v).state
  unfold genRule guard
  split
  · change Coded (coreRule w.n (delta w) s (forget v)).state
    rcases coreRule_state w.n (delta w) s (forget v) with h | h
    · rw [h]; exact hs
    · exact h
  · exact hs

theorem compute_state {w : GraphInst} {k : ℕ} (c : Configuration w k) (i : Fin k)
    (r : Resources w k) (a : Reply w) :
    (compute c i r a).agents.state = Function.update c.agents.state i a.state := by
  unfold compute
  split <;> (try split) <;> rfl

theorem delivered_state {w : GraphInst} {k : ℕ} (c : Configuration w k) (b : Fin w.n)
    (i : Fin k) (p : Fin w.D) : (delivered c b i p).agents.state = c.agents.state := by
  simp only [delivered, MobilityMatters.Papers.BlackHoleModel.arriveStep]
  split <;> rfl

/-- **Every state on a reachable configuration is the code of a memory**, so the
undecodable-state branch of `coreRule` (a wait with an empty waiting set) is never taken. -/
theorem dobrev_states_coded (w : GraphInst) {k : ℕ} (b : Fin w.n) {c : Configuration w k}
    (h : Reachable b (dobrevProtocol w) c) : ∀ i, Coded (c.agents.state i) := by
  induction h with
  | initial => intro i; exact ⟨mem0, rfl⟩
  | @next c _ i _ _ hs ih =>
    cases hs with
    | delay => exact ih
    | node _ r en hc ht =>
      intro j
      rw [compute_state]
      by_cases hj : j = i
      · subst hj; rw [Function.update_self]; exact dobrev_rule_coded w _ _ (ih j)
      · rw [Function.update_of_ne hj]; exact ih j
    | arrival _ p tail transit fifo safe r hc ht =>
      intro j
      rw [compute_state]
      by_cases hj : j = i
      · subst hj; rw [Function.update_self]
        exact dobrev_rule_coded w _ _ (by rw [delivered_state]; exact ih j)
      · rw [Function.update_of_ne hj, delivered_state]; exact ih j
    | death i p tail transit fifo black =>
      intro j
      show Coded ((delivered c b i p).agents.state j)
      rw [delivered_state]; exact ih j

/-- **STATED ONLY** (for hub #17; the paper's Claims 2–3 and its p. 30 sentence “there are never
two tokens placed on the same location”): on every reachable configuration of the team of
`Δ + 1` agents, the guard never fires, at a node step or at an arrival. With it,
`dobrev_no_stacking` and the progress clauses hold for the unguarded core rule. -/
def GuardNeverFires (w : GraphInst) (b : Fin w.n) : Prop :=
  (∀ c : Configuration w (delta w + 1), Reachable b (dobrevProtocol w) c → ∀ i, Enabled c i →
    opOK (localView c i) (decorate w.D (coreRule w.n (delta w) (c.agents.state i)
      (forget (localView c i)))).operation = true) ∧
  (∀ c : Configuration w (delta w + 1), Reachable b (dobrevProtocol w) c →
    ∀ i p tail, c.agents.status i = .transit p → c.queue (c.agents.pos i, p) = i :: tail →
      w.G.nbr (c.agents.pos i) p ≠ b →
      opOK (localView (delivered c b i p) i) (decorate w.D (coreRule w.n (delta w)
        ((delivered c b i p).agents.state i) (forget (localView (delivered c b i p) i)))).operation
        = true)

end MobilityMatters.Survey.BlackHoleSearch.TokensProtocolImplementation
