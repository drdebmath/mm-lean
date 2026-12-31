module

public import MobilityMatters.Survey.CollisionFreeExploration.Models.TwoPresencePebbles

@[expose] public section

/-!
# Collision-free exploration of every graph with three pebble colours: the algorithm

Hub task 494 (split), lemma file of the family `collision-free-exploration`, for the result row
`obligation_Das2025Collisionfree_two_presence_pebbles_0` ([Das2025Collisionfree] §2.2,
Theorem 2.2, p. 28; time `O(Δ^D)`: remark of §2.3, p. 29). This file holds the **algorithm**
`algo3` (the oracle `oracle3` and the rule `act3`, a Mealy machine `tr` folded over the
history), the **placement contract** (`GenOk`, `StarOk`, `Good`), and the graph facts about the
exploration `E(v)` (`eWalk`) and the Moore bound that the run analysis uses.

## The protocol (pebble values `0`; `1` R, `2` B, `3` G: three colours)

* Mode at wake-up: pebble `1`/`2` makes the agent Y (star mode if its degree is `n - 1`);
  pebble `0`/`3` makes it X (it stops at once if its degree is `n - 1`).
* `E(v)`: iterative deepening DFS over port walks from `v` (level `L = 1, 2, …`: all port walks
  of length `≤ L`, back by the entry port); first visits come in order of distance (`eWalk`).
* General case. X waits on `x` until presence, absence, absence; then probes every port of `x`
  out and back, rests `16 n` rounds and runs `E(x)` until its first pebble `3`, and stops.
  Y: if it senses no presence, it runs `E(y)` until it first enters a node `a` with presence
  (a neighbour of `x`) and goes back to the previous node `b`; if it senses presence, it travels
  the pebbled path `P` (each node scanned in the direction of its colour, skipping the entry
  port, probing out and back, staying on the first `1`/`2` node) until the first path node `b`
  without presence (`a` the one before). On `b`: wait `4 n` rounds, else one round on `a` and
  back, until presence (X probing); then hold `2 n` rounds, retrace the DFS stack to `y` (or stay
  on `P`) and travel `P` to its end `z`, and stop.
* Star case (`deg y = n - 1`). Y scans the neighbours of `y` in the direction of its colour; a
  pebble `1`/`3` means: skip the next one (that is `x`); a pebble `2`/`3` marks a node `b`, not a
  neighbour of `x`. Without `b` it stops on `y`; else it moves to `b` and alternates `4 n`
  rounds on `b` with one round on `y` until presence, and stops on `b`.

**Relation to Das's algorithm (§2.2.2, p. 8).** Das's four phases (bring Y next to X, learn a
common round, Y parks out of the way, X explores) with these changes: the handshake is X's
probe after Y's one-round visit of `a` (presence, absence, absence); Y parks on the end `z` of a
shortest path in `G - x` from `y` to the last node `E(x)` visits first; X's `E(x)` stops on the
pebble `3` placed on the last node of its first-visit order off the path, so it never meets Y;
the scan direction of each path node is its colour, so Y passes the next path node before `x`.

| source | Lean name | status |
|---|---|---|
| [Das2025Collisionfree] §2.2 p. 8, the algorithm of Theorem 2.2 (made precise as above) | `algo3`, `oracle3`, `act3`, `tr`, `machine` | DEFINED |
| the placement contract the run needs | `GenOk`, `StarOk`, `Good` | DEFINED |
| the exploration `E(v)` | `eWalk`, `Dfs`, `dfsArrive` | DEFINED |
| the oracle uses at most three colours | `algo3_admissible` | PROVED |
| Moore bound `n ≤ 2 Δ^D` (counting port words of length `≤ D`) | `moore` | PROVED |
| `E(v)` moves by real ports; first visits by distance within `16 Δ^D` moves | `eWalk_port`, `eWalk_first` | PROVED |
| `E(y)` reaches a neighbour of `x` within `16 Δ^D` moves, its stack leads back to `y` | `eWalk_hit`, `eWalk_stack` | PROVED |

The proofs (hub task 652) follow the DFS level by level: `tcLoop`/`tcSub_all` simulate the
recursive DFS below a node (move count `tcTm`), `tcLevel` one level (`≤ 4 Δ^L` moves,
`tcTm_le`), `tcInv`/`tcStep` keep the stack invariant (real back ports, earlier nodes).
-/

namespace MobilityMatters.Survey.CollisionFreeExploration.ThreeColourAlgo

open MobilityMatters.Assemble.CollisionFree
open MobilityMatters.Survey.CollisionFreeExploration.Models

/-- The state of the **iterative deepening DFS** over port walks (Das's exploration `E(v)`,
§2.2.2): the depth bound `L` of the current level, the stack of frames
`(port taken, port back to the parent)` from the current node up to the root (head first), and
the last move: `out = true` when the agent just moved out by port `p` of its parent,
`out = false` when it just came back from the child behind port `p`. -/
structure Dfs where
  L : ℕ
  stk : List (ℕ × ℕ)
  p : ℕ
  out : Bool

/-- The DFS on a node of degree `deg` whose stack is `stk`, next port `p`: go out by `p` while
the depth is below `L`, else go back to the parent; at the root, the level is over and the next
level starts by port `0`. Returns the new state and the port of the move. -/
def dfsNext (L : ℕ) (stk : List (ℕ × ℕ)) (p deg : ℕ) : Dfs × ℕ :=
  if stk.length < L ∧ p < deg then (⟨L, stk, p, true⟩, p)
  else match stk with
    | [] => (⟨L + 1, [], 0, true⟩, 0)
    | (q, b) :: rest => (⟨L, rest, q, false⟩, b)

/-- The DFS after arriving on a node of degree `deg` by the entry port `e`. -/
def dfsArrive (s : Dfs) (deg : ℕ) (e : Option ℕ) : Dfs × ℕ :=
  if s.out = true then dfsNext s.L ((s.p, e.getD 0) :: s.stk) 0 deg
  else dfsNext s.L s.stk (s.p + 1) deg

/-- The port of scan index `i` on a node seen in `v`: ascending (`R`, and any other colour) or
descending (`B`, pebble `2`). -/
def portAt (v : View) (i : ℕ) : ℕ := if v.pebble = 2 then v.deg - 1 - i else i

/-- The **memory** of an agent. -/
inductive Mem where
  /-- before the first view -/
  | init
  /-- X on its start node, with its presence bits of the two last rounds -/
  | xWait (p2 p1 : Bool)
  /-- X on the neighbour behind port `j` of its start node (the probe) -/
  | xPOut (j : ℕ)
  /-- X back on its start node after probing port `j` -/
  | xPBack (j : ℕ)
  /-- X resting on its start node, `c` rounds done -/
  | xRest (c : ℕ)
  /-- X running `E(x)` until the first pebble `3` (G) -/
  | xE (s : Dfs)
  /-- Y running `E(y)` until it first enters a node with presence -/
  | yE (s : Dfs)
  /-- Y on `b`, `c` rounds of waiting done; `ap` the port from `b` to `a`; `cont = none`: then
  continue the P-travel from `b`; `some stk`: then retrace the stack `stk` to `y` -/
  | osc (c ap : ℕ) (cont : Option (List (ℕ × ℕ)))
  /-- Y on `a`, going back to `b` -/
  | oscA (ap : ℕ) (cont : Option (List (ℕ × ℕ)))
  /-- Y on `b` after sensing presence, `c` rounds of holding done -/
  | yHold (c ap : ℕ) (cont : Option (List (ℕ × ℕ)))
  /-- Y retracing its DFS stack to `y` -/
  | retr (stk : List (ℕ × ℕ))
  /-- Y on a path node (P-travel), skipping the port `sk`, `seek`: stop on the first path node
  without presence; next scan index `i` -/
  | pNode (sk : Option ℕ) (seek : Bool) (i : ℕ)
  /-- Y on the neighbour behind scan index `i` of a path node -/
  | pProbe (sk : Option ℕ) (seek : Bool) (i : ℕ)
  /-- Y (star mode) on the neighbour behind scan index `j` (port `q`) of its start node; `b`: the
  port of the last marked (`B`/`G`) neighbour -/
  | stOut (j q : ℕ) (b : Option ℕ)
  /-- Y (star mode) back on its start node after scan index `j`; `sk`: skip the next index -/
  | stBack (j : ℕ) (sk : Bool) (b : Option ℕ)
  /-- Y (star mode) on `b` (port `b` of its start node), `c` rounds of waiting done -/
  | stOsc (c b : ℕ)
  /-- Y (star mode) on its start node, going back to `b` -/
  | stY (b : ℕ)
  /-- stopped -/
  | halt

/-- Y on a path node: probe the next scan index, skipping the port `sk`; stop when there is none
(the end `z` of the path). -/
def pNodeStep (sk : Option ℕ) (seek : Bool) (i : ℕ) (v : View) : Mem × CFAction :=
  if (if sk = some (portAt v i) then i + 1 else i) < v.deg then
    (.pProbe sk seek (if sk = some (portAt v i) then i + 1 else i),
      .move (portAt v (if sk = some (portAt v i) then i + 1 else i)))
  else (.halt, .stop)

/-- Y on `b`: hold on presence, else wait `4n` rounds, then go to `a`. -/
def oscStep (n c ap : ℕ) (cont : Option (List (ℕ × ℕ))) (v : View) : Mem × CFAction :=
  if v.presence = true then (.yHold 0 ap cont, .stay)
  else if c + 1 < 4 * n then (.osc (c + 1) ap cont, .stay)
  else (.oscA ap cont, .move ap)

/-- Y retracing its DFS stack; on `y`, start the P-travel (no port skipped). -/
def retrStep : List (ℕ × ℕ) → View → Mem × CFAction
  | [], v => pNodeStep none false 0 v
  | (_, bk) :: rest, _ => (.retr rest, .move bk)

/-- X waiting: start the probe after presence, absence, absence. -/
def xWaitStep (p2 p1 : Bool) (v : View) : Mem × CFAction :=
  if p2 = true ∧ p1 = false ∧ v.presence = false then (.xPOut 0, .move 0)
  else (.xWait p1 v.presence, .stay)

/-- X starts `E(x)`; it stops at once on a pebble `3`. -/
def xStartE (v : View) : Mem × CFAction :=
  if v.pebble = 3 then (.halt, .stop) else (.xE ⟨1, [], 0, true⟩, .move 0)

/-- Y (star mode) on its start node: probe scan index `j`, or after the last one go to `b`
(stop when there is none). -/
def starNext (j : ℕ) (b : Option ℕ) (v : View) : Mem × CFAction :=
  if j < v.deg then (.stOut j (portAt v j) b, .move (portAt v j))
  else match b with
    | none => (.halt, .stop)
    | some bp => (.stOsc 0 bp, .move bp)

/-- The **transition** of the machine for `n` nodes: the new memory and the action of the round,
from the memory and the view of the round. -/
def tr (n : ℕ) : Mem → View → Mem × CFAction
  | .init, v =>
    if v.pebble = 1 ∨ v.pebble = 2 then
      (if v.deg + 1 = n then starNext 0 none v
       else if v.presence = true then pNodeStep none true 0 v
       else (.yE ⟨1, [], 0, true⟩, .move 0))
    else if v.deg + 1 = n then (.halt, .stop)
    else xWaitStep false false v
  | .xWait p2 p1, v => xWaitStep p2 p1 v
  | .xPOut j, v => (.xPBack j, .move (v.entry.getD 0))
  | .xPBack j, v => if j + 1 < v.deg then (.xPOut (j + 1), .move (j + 1)) else (.xRest 0, .stay)
  | .xRest c, v => if c < 16 * n then (.xRest (c + 1), .stay) else xStartE v
  | .xE s, v =>
    if s.out = true ∧ v.pebble = 3 then (.halt, .stop)
    else (.xE (dfsArrive s v.deg v.entry).1, .move (dfsArrive s v.deg v.entry).2)
  | .yE s, v =>
    if s.out = true ∧ v.presence = true then (.osc 0 s.p (some s.stk), .move (v.entry.getD 0))
    else (.yE (dfsArrive s v.deg v.entry).1, .move (dfsArrive s v.deg v.entry).2)
  | .osc c ap cont, v => oscStep n c ap cont v
  | .oscA ap cont, v => (.osc 0 ap cont, .move (v.entry.getD 0))
  | .yHold c ap cont, v =>
    if c < 2 * n then (.yHold (c + 1) ap cont, .stay)
    else match cont with
      | none => pNodeStep (some ap) false 0 v
      | some stk => retrStep stk v
  | .retr stk, v => retrStep stk v
  | .pNode sk seek i, v => pNodeStep sk seek i v
  | .pProbe sk seek i, v =>
    if v.pebble = 1 ∨ v.pebble = 2 then
      (if seek = true ∧ v.presence = false then oscStep n 0 (v.entry.getD 0) none v
       else pNodeStep v.entry seek 0 v)
    else (.pNode sk seek (i + 1), .move (v.entry.getD 0))
  | .stOut j q b, v =>
    (.stBack j (decide (v.pebble = 1 ∨ v.pebble = 3))
      (if v.pebble = 2 ∨ v.pebble = 3 then some q else b), .move (v.entry.getD 0))
  | .stBack j sk b, v => starNext (if sk = true then j + 2 else j + 1) b v
  | .stOsc c b, v =>
    if v.presence = true then (.halt, .stop)
    else if c + 1 < 4 * n then (.stOsc (c + 1) b, .stay)
    else (.stY b, .move (v.entry.getD 0))
  | .stY b, _ => (.stOsc 0 b, .move b)
  | .halt, _ => (.halt, .stop)

/-- The machine folded over a history: the memory after it and the action of its last round. -/
def machine (n : ℕ) (h : List View) : Mem × CFAction :=
  h.foldl (fun s v => tr n s.1 v) (.init, .stay)

/-- Appending one view `v` to a history runs exactly one more transition: the machine on `h ++ [v]` is `tr n` applied to the memory produced by `machine n h` and the new view `v`. -/
theorem machine_snoc (n : ℕ) (h : List View) (v : View) :
    machine n (h ++ [v]) = tr n (machine n h).1 v := by
  simp [machine, List.foldl_append]

/-- The **rule** of the agents: run the machine on the history, for the `n` the agent is told. -/
def act3 (K : Know) (h : List View) : CFAction :=
  (machine (K.bound.getD 0) h).2

/-! ## The graph side: adjacency, `Δ ^ D`, the walk of `E(v)` -/

/-- `v` is a neighbour of `u` under the ports. -/
def Adj (g : CFGraph) (u v : Fin g.n) : Prop := ∃ p, p < g.deg u ∧ g.nbr u p = v

/-- `Δ ^ D`: the maximum degree to the power of the diameter (the time scale of the row). -/
noncomputable def dd (g : CFGraph) : ℕ :=
  Finset.univ.sup g.deg ^ MobilityMatters.Formalization.graphDiameter g.toSimpleGraph

/-- The **walk of `E(v)`** on the graph: after `k + 1` moves, the node, the entry port and the
DFS state of an agent that starts `E(v)` on `v` by the move `0` (as `tr` does). -/
def eWalk (g : CFGraph) (v : Fin g.n) : ℕ → Fin g.n × Option ℕ × Dfs
  | 0 => (g.nbr v 0, some (g.back v 0), ⟨1, [], 0, true⟩)
  | k + 1 =>
    (g.nbr (eWalk g v k).1 (dfsArrive (eWalk g v k).2.2 (g.deg (eWalk g v k).1)
        (eWalk g v k).2.1).2,
      some (g.back (eWalk g v k).1 (dfsArrive (eWalk g v k).2.2 (g.deg (eWalk g v k).1)
        (eWalk g v k).2.1).2),
      (dfsArrive (eWalk g v k).2.2 (g.deg (eWalk g v k).1) (eWalk g v k).2.1).1)

/-! ## The placement contract -/

/-- **The general case** (neither start node has degree `n - 1`): X on `x`, Y on `y`, the
path `P` from `y` to `z` (pebbles `1`/`2`, the scan direction), one pebble `3` on the node
where `E(x)` stops. -/
structure GenOk (g : CFGraph) (peb : Fin g.n → ℕ) (x y : Fin g.n) (P : List (Fin g.n)) :
    Prop where
  le3 : ∀ v, peb v ≤ 3
  degx : g.deg x + 1 ≠ g.n
  degy : g.deg y + 1 ≠ g.n
  head : P.head? = some y
  nodup : P.Nodup
  x_notin : x ∉ P
  col : ∀ v, (peb v = 1 ∨ peb v = 2) ↔ v ∈ P
  step : ∀ i u v, P[i]? = some u → P[i + 1]? = some v → Adj g u v
  induced : ∀ i j u v, P[i]? = some u → P[j]? = some v → Adj g u v → i + 1 = j ∨ j + 1 = i
  dir : ∀ i u v p q, P[i]? = some u → P[i + 1]? = some v → p < g.deg u → g.nbr u p = v →
    q < g.deg u → g.nbr u q = x → (if peb u = 2 then q < p else p < q)
  far : ∀ z, P.getLast? = some z → ¬ Adj g z x
  cost : (P.map g.deg).sum ≤ 3 * g.n
  e_stop : (peb x = 3 ∧ ∀ u, u ∉ P → u = x) ∨
    (peb x = 0 ∧ ∃ k, k ≤ 16 * dd g ∧ (eWalk g x k).2.2.out = true ∧
      peb (eWalk g x k).1 = 3 ∧
      (∀ j z, j < k → P.getLast? = some z → (eWalk g x j).1 ≠ z) ∧
      (∀ j, j < k → (eWalk g x j).2.2.out = true → peb (eWalk g x j).1 ≠ 3) ∧
      ∀ u, u ∉ P → u = x ∨ ∃ j, j ≤ k ∧ (eWalk g x j).1 = u)

/-- The scan port of index `i` on a node of degree `d` with pebble `c`. -/
def scanPort (c d i : ℕ) : ℕ := if c = 2 then d - 1 - i else i

/-- **The star case** (Y's start `y` has degree `n - 1`): `x` is behind scan index `iq ≥ 1` of
`y`, the neighbour before it (scan index `iq - 1`) has pebble `1` or `3` (skip the next), the
others `0` or `2`; with `x` of degree `n - 1` (case b) no neighbour of `y` other than `x` has
pebble `2` or `3`; otherwise (case a) `x` has pebble `3` and exactly one neighbour `b` of `y`,
not a neighbour of `x`, has pebble `2` or `3`. -/
structure StarOk (g : CFGraph) (peb : Fin g.n → ℕ) (x y : Fin g.n) (iq : ℕ) : Prop where
  le3 : ∀ v, peb v ≤ 3
  y_full : g.deg y + 1 = g.n
  y_col : peb y = 1 ∨ peb y = 2
  iq_pos : 1 ≤ iq
  iq_lt : iq < g.deg y
  iq_x : g.nbr y (scanPort (peb y) (g.deg y) iq) = x
  pred_col : peb (g.nbr y (scanPort (peb y) (g.deg y) (iq - 1))) = 1 ∨
    peb (g.nbr y (scanPort (peb y) (g.deg y) (iq - 1))) = 3
  rest_col : ∀ i, i < g.deg y → i + 1 ≠ iq → i ≠ iq →
    peb (g.nbr y (scanPort (peb y) (g.deg y) i)) = 0 ∨
      peb (g.nbr y (scanPort (peb y) (g.deg y) i)) = 2
  cases : (g.deg x + 1 = g.n ∧ (peb x = 0 ∨ peb x = 3) ∧
      ∀ i, i < g.deg y → i ≠ iq → peb (g.nbr y (scanPort (peb y) (g.deg y) i)) ≠ 2 ∧
        peb (g.nbr y (scanPort (peb y) (g.deg y) i)) ≠ 3) ∨
    (g.deg x + 1 ≠ g.n ∧ peb x = 3 ∧ ∃ ib, ib < g.deg y ∧ ib ≠ iq ∧
      (peb (g.nbr y (scanPort (peb y) (g.deg y) ib)) = 2 ∨
        peb (g.nbr y (scanPort (peb y) (g.deg y) ib)) = 3) ∧
      ¬ Adj g (g.nbr y (scanPort (peb y) (g.deg y) ib)) x ∧
      ∀ i, i < g.deg y → i ≠ iq → i ≠ ib →
        peb (g.nbr y (scanPort (peb y) (g.deg y) i)) ≠ 2 ∧
          peb (g.nbr y (scanPort (peb y) (g.deg y) i)) ≠ 3)

/-- A pebbling meets the contract for X on `x` and Y on `y`. -/
def Good (g : CFGraph) (peb : Fin g.n → ℕ) (x y : Fin g.n) : Prop :=
  (∃ P, GenOk g peb x y P) ∨ ∃ iq, StarOk g peb x y iq

open Classical in
/-- The **oracle**: a pebbling meeting the contract with X on the first start node, or else on
the second; no pebble when there is none (it reads the graph, the team and the start nodes). -/
noncomputable def oracle3 (w : CFInstance) : Fin w.g.n → ℕ :=
  if hk : 2 ≤ w.k then
    if h : ∃ peb, Good w.g peb (w.start ⟨0, by omega⟩) (w.start ⟨1, by omega⟩) then
      Classical.choose h
    else if h' : ∃ peb, Good w.g peb (w.start ⟨1, by omega⟩) (w.start ⟨0, by omega⟩) then
      Classical.choose h'
    else fun _ => 0
  else fun _ => 0

/-- The **algorithm**: three colours, the oracle `oracle3`, the rule `act3`. -/
noncomputable def algo3 : CFAlgo where
  colours := 3
  oracle := oracle3
  act := act3

/-- The axes of the variant (abbreviation). -/
abbrev ax : CFAxes := axes_two_presence_pebbles

/-- A pebbling meeting the placement contract (`Good`, in either the general `GenOk` case or the star `StarOk` case) uses only pebble values at most `3` at every node `v`; this is the `le3` field of the contract in both cases. -/
theorem good_le3 (g : CFGraph) (peb : Fin g.n → ℕ) (x y : Fin g.n) (h : Good g peb x y)
    (v : Fin g.n) : peb v ≤ 3 := by
  rcases h with ⟨P, hP⟩ | ⟨iq, hS⟩
  · exact hP.le3 v
  · exact hS.le3 v

/-- The oracle `oracle3` never places a pebble above `3`: when it returns a contract-meeting pebbling this follows from `good_le3`, and in every other case it returns the all-zero pebbling. -/
theorem oracle3_le (w : CFInstance) (v : Fin w.g.n) : oracle3 w v ≤ 3 := by
  classical
  unfold oracle3
  split_ifs with hk h h'
  · exact good_le3 _ _ _ _ (Classical.choose_spec h) v
  · exact good_le3 _ _ _ _ (Classical.choose_spec h') v
  · exact Nat.zero_le _
  · exact Nat.zero_le _

/-- The three-colour algorithm `algo3` is admissible for the two-presence-pebbles axes `ax`: its oracle `oracle3` respects the bound of `3` colours (`oracle3_le`), and the remaining admissibility condition is vacuous for this variant. -/
theorem algo3_admissible : Admissible ax algo3 :=
  ⟨fun w v => oracle3_le w v, fun h => by cases h⟩

/-! ## The exploration `E(v)` on the graph -/

/-- The node of `E(v)` after `k + 1` moves. -/
def eNode (g : CFGraph) (v : Fin g.n) (k : ℕ) : Fin g.n := (eWalk g v k).1

/-- The DFS state of `E(v)` after `k + 1` moves. -/
def eDfs (g : CFGraph) (v : Fin g.n) (k : ℕ) : Dfs := (eWalk g v k).2.2

/-- The node `E(v)` came from in its `(k + 1)`-th move (behind its entry port). -/
def eParent (g : CFGraph) (v : Fin g.n) (k : ℕ) : Fin g.n :=
  g.nbr (eWalk g v k).1 ((eWalk g v k).2.1.getD 0)

/-- Following the back ports of a DFS stack from `u`. -/
def backWalk (g : CFGraph) : Fin g.n → List (ℕ × ℕ) → Fin g.n
  | u, [] => u
  | u, (_, b) :: rest => backWalk g (g.nbr u b) rest

/-! ## Helpers: ports and walks of the simple graph, port words, the degree bound -/

/-- Under `hp` saying the ports of `g` are consistent, a real port `p` of `u` (`p < g.deg u`) leads to a genuine neighbour in the underlying simple graph: `g.nbr u p` is adjacent to `u`. -/
theorem tcPort_adj (g : CFGraph) (hp : g.PortsOk) {u : Fin g.n} {p : ℕ} (h : p < g.deg u) :
    g.toSimpleGraph.Adj u (g.nbr u p) := by
  rw [CFGraph.toSimpleGraph, SimpleGraph.fromRel_adj]
  exact ⟨fun e => hp.2.1 u p h e.symm, Or.inl ⟨p, h, rfl⟩⟩

/-- Conversely, under `hp` saying the ports of `g` are consistent, every adjacency in the underlying simple graph is realised by a port of `u`: if `w` is adjacent to `u` then some port `p < g.deg u` has `g.nbr u p = w`. -/
theorem tcAdj_port (g : CFGraph) (hp : g.PortsOk) {u w : Fin g.n}
    (h : g.toSimpleGraph.Adj u w) : ∃ p, p < g.deg u ∧ g.nbr u p = w := by
  rw [CFGraph.toSimpleGraph, SimpleGraph.fromRel_adj] at h
  rcases h.2 with ⟨p, hp', hpe⟩ | ⟨p, hp', hpe⟩
  · exact ⟨p, hp', hpe⟩
  · subst hpe
    exact ⟨g.back w p, (hp.1 w p hp').1, (hp.1 w p hp').2.1⟩

/-- Under `hp` saying the ports of `g` are consistent, a port word `w` that `g.walkEnd` evaluates successfully from `u` (starting entry port `e`, ending at `x` with entry port `e'`) gives a walk in the underlying simple graph from `u` to `x` of the same length as `w`. -/
theorem tcWalk_of_word (g : CFGraph) (hp : g.PortsOk) :
    ∀ (w : List ℕ) (u x : Fin g.n) (e e' : ℕ), g.walkEnd u e w = some (x, e') →
      ∃ W : g.toSimpleGraph.Walk u x, W.length = w.length
  | [], u, x, e, e', h => by
    simp only [CFGraph.walkEnd, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | p :: ps, u, x, e, e', h => by
    simp only [CFGraph.walkEnd] at h
    by_cases hpd : p < g.deg u
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hpd)] at h
      obtain ⟨W, hW⟩ := tcWalk_of_word g hp ps _ x _ e' h
      exact ⟨SimpleGraph.Walk.cons (tcPort_adj g hp hpd) W, by simp [hW]⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hpd)] at h
      cases h

/-- Under `hp` saying the ports of `g` are consistent, every walk `W` in the underlying simple graph from `u` to `x` is realised by a port word `w` of the same length, for any starting entry port `e`: `g.walkEnd u e w` ends at `x`. -/
theorem tcWord_of_walk (g : CFGraph) (hp : g.PortsOk) {u x : Fin g.n}
    (W : g.toSimpleGraph.Walk u x) :
    ∀ e : ℕ, ∃ w e', w.length = W.length ∧ g.walkEnd u e w = some (x, e') := by
  induction W with
  | nil => intro e; exact ⟨[], e, rfl, rfl⟩
  | @cons a b c h W ih =>
    intro e
    obtain ⟨p, hpd, hpn⟩ := tcAdj_port g hp h
    subst hpn
    obtain ⟨w, e', hl, hw⟩ := ih (g.back a p)
    exact ⟨p :: w, e', by simp [hl], by simp [CFGraph.walkEnd, hpd, hw]⟩

/-- In a connected graph `g` with at least three nodes (`hn`), every node `v` has positive degree: some other node is reachable from `v`, so `v` cannot be isolated. -/
theorem tcDeg_pos (g : CFGraph) (hc : g.Connected) (hn : 3 ≤ g.n) (v : Fin g.n) :
    0 < g.deg v := by
  obtain ⟨u, hu⟩ : ∃ u : Fin g.n, u ≠ v := by
    by_cases h : v.val = 0
    · exact ⟨⟨1, by omega⟩, fun e => by rw [← e] at h; simp at h⟩
    · exact ⟨⟨0, by omega⟩, fun e => by rw [← e] at h; simp at h⟩
  obtain ⟨w, hw⟩ := hc v u
  by_contra h0
  have hd : g.deg v = 0 := by omega
  cases w with
  | nil =>
    simp [CFGraph.endNode, CFGraph.walkEnd] at hw
    exact hu hw.symm
  | cons p ps => simp [CFGraph.endNode, CFGraph.walkEnd, hd] at hw

/-- Under `hp` saying the ports of `g` are consistent and `hc` saying `g` is connected by port words, any two nodes `u` and `x` are connected by a walk in the underlying simple graph. -/
theorem tcConn (g : CFGraph) (hp : g.PortsOk) (hc : g.Connected) (u x : Fin g.n) :
    g.toSimpleGraph.Reachable u x := by
  obtain ⟨w, hw⟩ := hc u x
  unfold CFGraph.endNode at hw
  cases h : g.walkEnd u 0 w with
  | none => rw [h] at hw; cases hw
  | some a =>
    rw [h] at hw
    obtain ⟨x', e'⟩ := a
    simp at hw
    subst hw
    obtain ⟨W, -⟩ := tcWalk_of_word g hp w u x' 0 e' h
    exact ⟨W⟩

/-- Under `hp` saying the ports of `g` are consistent, `hc` saying `g` is connected by port words, and `hn` saying there are at least three nodes, the underlying simple graph of `g` is connected. -/
theorem tcConnected (g : CFGraph) (hp : g.PortsOk) (hc : g.Connected) (hn : 3 ≤ g.n) :
    g.toSimpleGraph.Connected := by
  have : Nonempty (Fin g.n) := ⟨⟨0, by omega⟩⟩
  exact ⟨fun u x => tcConn g hp hc u x⟩

/-- Under `hp` saying the ports of `g` are consistent, `hc` saying `g` is connected by port words, and `hn` saying there are at least three nodes, the distance in the underlying simple graph from `u` to `x` is at most the diameter of that graph. -/
theorem tcDist_le_D (g : CFGraph) (hp : g.PortsOk) (hc : g.Connected) (hn : 3 ≤ g.n)
    (u x : Fin g.n) :
    g.toSimpleGraph.dist u x ≤ MobilityMatters.Formalization.graphDiameter g.toSimpleGraph := by
  have : Nonempty (Fin g.n) := ⟨⟨0, by omega⟩⟩
  exact SimpleGraph.dist_le_diam
    (SimpleGraph.connected_iff_ediam_ne_top.mp (tcConnected g hp hc hn))

/-- `x` is the end of a port word of length `l` from `u`. -/
def tcReach (g : CFGraph) (u : Fin g.n) (l : ℕ) (x : Fin g.n) : Prop :=
  ∃ w e', w.length = l ∧ g.walkEnd u 0 w = some (x, e')

/-- The starting entry port does not affect whether a port word succeeds, only the entry port it reports on an empty word. If `h` says `g.walkEnd` evaluates `w` from `u` with starting entry port `e` successfully to `x` (ending with entry port `e'`), then from any starting entry port `e0` the same word `w` also evaluates successfully to `x`, for some ending entry port `e''` (the first port taken, if any, fixes the rest of the evaluation). -/
theorem tcWalkEnd_entry (g : CFGraph) (u x : Fin g.n) (e e' : ℕ) (w : List ℕ)
    (h : g.walkEnd u e w = some (x, e')) (e0 : ℕ) : ∃ e'', g.walkEnd u e0 w = some (x, e'') := by
  cases w with
  | nil =>
    simp only [CFGraph.walkEnd, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact ⟨e0, rfl⟩
  | cons p ps => exact ⟨e', by simpa only [CFGraph.walkEnd] using h⟩

/-- Peeling the first step of a reachability witness. If `h` says `x` is reachable from `u` by a port word of length `l + 1` (see `tcReach`, starting entry port `0`), then its first port `p` satisfies `p < g.deg u`, and the remaining word of length `l` witnesses that `x` is reachable from the neighbour `g.nbr u p`. -/
theorem tcReach_succ (g : CFGraph) {u x : Fin g.n} {l : ℕ} (h : tcReach g u (l + 1) x) :
    ∃ p, p < g.deg u ∧ tcReach g (g.nbr u p) l x := by
  obtain ⟨w, e', hl, hw⟩ := h
  cases w with
  | nil => simp at hl
  | cons p ps =>
    simp only [CFGraph.walkEnd] at hw
    by_cases hpd : p < g.deg u
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hpd)] at hw
      obtain ⟨e'', h''⟩ := tcWalkEnd_entry g _ x _ e' ps hw 0
      exact ⟨p, hpd, ps, e'', by simpa using hl, h''⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hpd)] at hw
      cases hw

/-- A node at graph distance `d` is reachable by a port word of length exactly `d`. Under `hp` (the ports of `g` are consistent), `hc` (`g` is connected by port words) and `hn` (`g` has at least three nodes), a shortest walk from `v` to `x` in the underlying simple graph is realised, via `tcWord_of_walk`, by a port word of the same length, so `tcReach g v (g.toSimpleGraph.dist v x) x` holds. -/
theorem tcReach_dist (g : CFGraph) (hp : g.PortsOk) (hc : g.Connected) (hn : 3 ≤ g.n)
    (v x : Fin g.n) : tcReach g v (g.toSimpleGraph.dist v x) x := by
  obtain ⟨W, hW⟩ := (tcConnected g hp hc hn).exists_walk_length_eq_dist v x
  obtain ⟨w, e', hl, hw⟩ := tcWord_of_walk g hp W 0
  exact ⟨w, e', hl.trans hW, hw⟩

open Classical in
/-- The Moore counting bound for exact-length port words. The number of nodes `x` reachable from `u` by a port word of length exactly `l` (`tcReach g u l x`) is at most `(Finset.univ.sup g.deg) ^ l`: at most the maximum degree choices per step. Proved by induction on `l`, peeling the first port with `tcReach_succ`. No hypothesis on `g` is needed. -/
theorem tcReach_card (g : CFGraph) : ∀ (l : ℕ) (u : Fin g.n),
    (Finset.univ.filter (fun x => tcReach g u l x)).card ≤ (Finset.univ.sup g.deg) ^ l := by
  intro l
  induction l with
  | zero =>
    intro u
    refine (Finset.card_le_card (t := {u}) ?_).trans (by simp)
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨w, e', hl, hw⟩ := hx
    cases w with
    | nil =>
      simp only [CFGraph.walkEnd, Option.some.injEq, Prod.mk.injEq] at hw
      rw [Finset.mem_singleton]
      exact hw.1.symm
    | cons _ _ => simp at hl
  | succ l ih =>
    intro u
    calc (Finset.univ.filter (fun x => tcReach g u (l + 1) x)).card
        ≤ ((Finset.range (g.deg u)).biUnion
            (fun p => Finset.univ.filter (fun x => tcReach g (g.nbr u p) l x))).card := by
          apply Finset.card_le_card
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          obtain ⟨p, hpd, hr⟩ := tcReach_succ g hx
          simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
            true_and]
          exact ⟨p, hpd, hr⟩
      _ ≤ ∑ p ∈ Finset.range (g.deg u),
            (Finset.univ.filter (fun x => tcReach g (g.nbr u p) l x)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ p ∈ Finset.range (g.deg u), (Finset.univ.sup g.deg) ^ l :=
          Finset.sum_le_sum (fun p _ => ih _)
      _ = g.deg u * (Finset.univ.sup g.deg) ^ l := by simp
      _ ≤ (Finset.univ.sup g.deg) ^ (l + 1) := by
          rw [pow_succ]
          exact (Nat.mul_le_mul (Finset.le_sup (f := g.deg) (Finset.mem_univ u)) le_rfl).trans
            (le_of_eq (mul_comm _ _))

/-- A connected graph with at least three nodes has maximum degree at least `2`. -/
theorem tcDelta (g : CFGraph) (hp : g.PortsOk) (hc : g.Connected) (hn : 3 ≤ g.n) :
    2 ≤ Finset.univ.sup g.deg := by
  by_contra hlt
  push Not at hlt
  have hle : ∀ u, g.deg u ≤ 1 := fun u => by
    have := Finset.le_sup (f := g.deg) (Finset.mem_univ u); omega
  obtain ⟨v, hv0⟩ : ∃ v : Fin g.n, v.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
  have hv : 0 < g.deg v := tcDeg_pos g hc hn v
  have hb : g.back v 0 = 0 := by
    have := (hp.1 v 0 hv).1; have := hle (g.nbr v 0); omega
  have hbb : g.nbr (g.nbr v 0) 0 = v := by
    have := (hp.1 v 0 hv).2.1; rwa [hb] at this
  have key : ∀ (l : ℕ) (u x : Fin g.n), (u = v ∨ u = g.nbr v 0) → tcReach g u l x →
      x = v ∨ x = g.nbr v 0 := by
    intro l
    induction l with
    | zero =>
      intro u x hu hr
      obtain ⟨w, e', hl, hw⟩ := hr
      cases w with
      | nil =>
        simp only [CFGraph.walkEnd, Option.some.injEq, Prod.mk.injEq] at hw
        rw [← hw.1]; exact hu
      | cons _ _ => simp at hl
    | succ l ih =>
      intro u x hu hr
      obtain ⟨p, hpd, hr'⟩ := tcReach_succ g hr
      have hp0 : p = 0 := by have := hle u; omega
      subst hp0
      apply ih _ x _ hr'
      rcases hu with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl hbb
  have hall : ∀ x : Fin g.n, x = v ∨ x = g.nbr v 0 := fun x =>
    key _ v x (Or.inl rfl) (tcReach_dist g hp hc hn v x)
  rcases hall ⟨1, by omega⟩ with h1 | h1 <;> rcases hall ⟨2, by omega⟩ with h2 | h2
  · have := congrArg Fin.val h1; simp at this; omega
  · have := congrArg Fin.val h1; simp at this; omega
  · have := congrArg Fin.val h2; simp at this; omega
  · have := congrArg Fin.val (h1.trans h2.symm); simp at this

/-- **Moore bound**: a connected graph with `n ≥ 3` nodes has at most `2 Δ ^ D` nodes. -/
theorem moore (g : CFGraph) (hp : g.PortsOk) (hc : g.Connected) (hn : 3 ≤ g.n) :
    g.n ≤ 2 * dd g := by
  classical
  unfold dd
  have hD := tcDelta g hp hc hn
  obtain ⟨v, -⟩ : ∃ v : Fin g.n, v.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
  have hcov : (Finset.univ : Finset (Fin g.n)) ⊆
      (Finset.range (MobilityMatters.Formalization.graphDiameter g.toSimpleGraph + 1)).biUnion
        (fun l => Finset.univ.filter (fun x => tcReach g v l x)) := by
    intro x _
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
      true_and]
    exact ⟨_, Nat.lt_succ_of_le (tcDist_le_D g hp hc hn v x), tcReach_dist g hp hc hn v x⟩
  have h1 : g.n ≤ ∑ l ∈ Finset.range
      (MobilityMatters.Formalization.graphDiameter g.toSimpleGraph + 1),
        (Finset.univ.sup g.deg) ^ l := by
    calc g.n = (Finset.univ : Finset (Fin g.n)).card := by simp
      _ ≤ _ := Finset.card_le_card hcov
      _ ≤ _ := Finset.card_biUnion_le
      _ ≤ _ := Finset.sum_le_sum (fun l _ => tcReach_card g l v)
  have h2 : ∀ d, ∑ l ∈ Finset.range (d + 1), (Finset.univ.sup g.deg) ^ l + 1 ≤
      2 * (Finset.univ.sup g.deg) ^ d := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Finset.sum_range_succ, pow_succ]
      nlinarith [Nat.zero_le ((Finset.univ.sup g.deg) ^ d)]
  have := h2 (MobilityMatters.Formalization.graphDiameter g.toSimpleGraph)
  omega

/-! ## Helpers: the DFS of `E(v)`, its stack invariant and its levels -/

/-- The stack of the DFS after arriving on a node (the frame of the node pushed after a move out). -/
def tcCst (s : Dfs) (e : Option ℕ) : List (ℕ × ℕ) :=
  if s.out = true then (s.p, e.getD 0) :: s.stk else s.stk

/-- Arrival unfolds to one `dfsNext` step. `dfsArrive s d e` pushes the frame `(s.p, e.getD 0)` onto the stack when `s.out = true` (the agent just moved out, so the new node becomes a child of the previous one) and takes next port `0`, and otherwise keeps the stack and takes next port `s.p + 1`; this is exactly `dfsNext s.L (tcCst s e) (if s.out = true then 0 else s.p + 1) d`, where `tcCst` makes the same stack choice. -/
theorem tcArrive (s : Dfs) (d : ℕ) (e : Option ℕ) :
    dfsArrive s d e = dfsNext s.L (tcCst s e) (if s.out = true then 0 else s.p + 1) d := by
  unfold dfsArrive tcCst
  split_ifs <;> rfl

/-- The moving-out case of `dfsNext`. When `h` says the stack is shorter than the level bound `L` and the next port `i` is below the degree `d`, `dfsNext L stk i d` moves out by port `i`, keeping the level `L` and stack `stk` and setting the new state's port to `i` with `out = true`. -/
theorem tcNext_out {L : ℕ} {stk : List (ℕ × ℕ)} {i d : ℕ} (h : stk.length < L ∧ i < d) :
    dfsNext L stk i d = (⟨L, stk, i, true⟩, i) := by
  unfold dfsNext; rw [ite_eq_left_of_eq_true _ _ (eq_true h)]

/-- The moving-back case of `dfsNext`. When `h` says the moving-out condition fails for the nonempty stack `(q, b) :: rest` (stack length `< L` and `i < d` do not both hold), `dfsNext` returns to the parent by the back port `b` stored in the head frame, pops that frame, and sets the new state's port to `q` with `out = false`, keeping level `L`. -/
theorem tcNext_back {L : ℕ} {q b : ℕ} {rest : List (ℕ × ℕ)} {i d : ℕ}
    (h : ¬ (((q, b) :: rest).length < L ∧ i < d)) :
    dfsNext L ((q, b) :: rest) i d = (⟨L, rest, q, false⟩, b) := by
  unfold dfsNext; rw [ite_eq_right_of_eq_false _ _ (eq_false h)]

/-- The root case of `dfsNext`. When `h` says the moving-out condition fails for the empty stack, the current level is finished: `dfsNext L [] i d` starts the next level `L + 1` by port `0`, with an empty stack and `out = true`. -/
theorem tcNext_root {L i d : ℕ} (h : ¬ (([] : List (ℕ × ℕ)).length < L ∧ i < d)) :
    dfsNext L [] i d = (⟨L + 1, [], 0, true⟩, 0) := by
  unfold dfsNext; rw [ite_eq_right_of_eq_false _ _ (eq_false h)]

/-- Exhaustive classification of `dfsNext L stk i d`. Either the moving-out condition holds (`stk.length < L` and `i < d`) and the step is the `tcNext_out` case, or the stack is empty and the step restarts at the next level (the `tcNext_root` case), or the stack is nonempty, `(q, b) :: rest`, and the step returns by the back port `b` (the `tcNext_back` case). -/
theorem tcNext (L : ℕ) (stk : List (ℕ × ℕ)) (i d : ℕ) :
    (stk.length < L ∧ i < d ∧ dfsNext L stk i d = (⟨L, stk, i, true⟩, i)) ∨
    (stk = [] ∧ dfsNext L stk i d = (⟨L + 1, [], 0, true⟩, 0)) ∨
    (∃ q b rest, stk = (q, b) :: rest ∧ dfsNext L stk i d = (⟨L, rest, q, false⟩, b)) := by
  by_cases h : stk.length < L ∧ i < d
  · exact Or.inl ⟨h.1, h.2, tcNext_out h⟩
  · rcases stk with _ | ⟨⟨q, b⟩, rest⟩
    · exact Or.inr (Or.inl ⟨rfl, tcNext_root h⟩)
    · exact Or.inr (Or.inr ⟨q, b, rest, rfl, tcNext_back h⟩)

/-- The DFS step taken on the node after `k + 1` moves (new state, port). -/
def tcA (g : CFGraph) (v : Fin g.n) (k : ℕ) : Dfs × ℕ :=
  dfsArrive (eDfs g v k) (g.deg (eNode g v k)) (eWalk g v k).2.1

/-- The successor step of the exploration `E(v)` (`eWalk`). The state after `k + 2` moves is obtained from the state after `k + 1` moves by one arrival step `tcA g v k` (the `dfsArrive` of the current `Dfs` state, at the degree of `eNode g v k`, with the current entry port): the next node is `g.nbr (eNode g v k) (tcA g v k).2`, its entry port is `some (g.back (eNode g v k) (tcA g v k).2)`, and the new `Dfs` state is `(tcA g v k).1`. This holds definitionally. -/
theorem tcSucc (g : CFGraph) (v : Fin g.n) (k : ℕ) :
    eWalk g v (k + 1) = (g.nbr (eNode g v k) (tcA g v k).2,
      some (g.back (eNode g v k) (tcA g v k).2), (tcA g v k).1) := rfl

/-- `u` is `v` or visited within the first `k` moves. -/
def tcP (g : CFGraph) (v : Fin g.n) (k : ℕ) (u : Fin g.n) : Prop :=
  u = v ∨ ∃ j, j < k ∧ eNode g v j = u

/-- `tcP` grows with `k`: if `h` says `u` is `v` itself or is visited by `E(v)` within the first `k` moves (`tcP g v k u`), then the same witness (`u = v`, or a visit index `j < k`, hence also `j < k + 1`) gives `tcP g v (k + 1) u`. -/
theorem tcP_mono (g : CFGraph) (v : Fin g.n) {k : ℕ} {u : Fin g.n} (h : tcP g v k u) :
    tcP g v (k + 1) u := by
  rcases h with h | ⟨j, hj, hj'⟩
  · exact Or.inl h
  · exact Or.inr ⟨j, by omega, hj'⟩

/-- The back ports of a stack lead from `u` to `v` by real ports, through nodes with `P`. -/
def tcCh (g : CFGraph) (v : Fin g.n) (P : Fin g.n → Prop) : Fin g.n → List (ℕ × ℕ) → Prop
  | u, [] => u = v
  | u, (_, b) :: rest => P u ∧ b < g.deg u ∧ tcCh g v P (g.nbr u b) rest

/-- Weakening the node predicate in a stack chain. If `hPQ` says `P` implies `Q` at every node, then a chain condition `tcCh g v P u s` (the back ports of the stack `s` lead from `u` to `v` through nodes satisfying `P`, each back port below the degree of the node it is taken from) also holds with `Q` in place of `P`; the port and back-walk conditions are unchanged. -/
theorem tcCh_mono (g : CFGraph) (v : Fin g.n) {P Q : Fin g.n → Prop} (hPQ : ∀ u, P u → Q u) :
    ∀ (s : List (ℕ × ℕ)) (u : Fin g.n), tcCh g v P u s → tcCh g v Q u s
  | [], u, h => by simpa only [tcCh] using h
  | (q, b) :: rest, u, h => by
    simp only [tcCh] at h ⊢
    exact ⟨hPQ u h.1, h.2.1, tcCh_mono g v hPQ rest _ h.2.2⟩

/-- The head of a `tcCh` chain with predicate `tcP g v k` satisfies `tcP g v k`: if `h : tcCh g v (tcP g v k) u s`, then `u = v` when `s` is empty, and `P u`, i.e. `tcP g v k u`, is the first component when `s` is nonempty. -/
theorem tcCh_head (g : CFGraph) (v : Fin g.n) (k : ℕ) :
    ∀ (s : List (ℕ × ℕ)) (u : Fin g.n), tcCh g v (tcP g v k) u s → tcP g v k u
  | [], u, h => by simp only [tcCh] at h; exact Or.inl h
  | (q, b) :: rest, u, h => by simp only [tcCh] at h; exact h.1

/-- Following the back ports of a `tcCh` chain reaches the root. If `h : tcCh g v P u s`, then `backWalk g u s = v`, and for every `i < s.length` the back port of the `i`-th frame of `s` (the second component of `s[i]?`, defaulting to `0`) is below the degree of the node `backWalk g u (s.take i)` reached after the first `i` back steps, and `P` holds at that node. -/
theorem tcCh_back (g : CFGraph) (v : Fin g.n) (P : Fin g.n → Prop) :
    ∀ (s : List (ℕ × ℕ)) (u : Fin g.n), tcCh g v P u s →
      backWalk g u s = v ∧ ∀ i, i < s.length →
        ((s[i]?.map Prod.snd).getD 0 < g.deg (backWalk g u (s.take i)) ∧
          P (backWalk g u (s.take i)))
  | [], u, h => by
    simp only [tcCh] at h
    exact ⟨by rw [h]; rfl, fun i hi => by simp at hi⟩
  | (q, b) :: rest, u, h => by
    simp only [tcCh] at h
    obtain ⟨h1, h2⟩ := tcCh_back g v P rest _ h.2.2
    refine ⟨by simpa [backWalk] using h1, ?_⟩
    intro i hi
    cases i with
    | zero => simpa [backWalk] using ⟨h.2.1, h.1⟩
    | succ i =>
      have := h2 i (by simpa using hi)
      simpa [backWalk] using this

/-- One step of `E(v)` preserves the stack invariant. Given `hp : g.PortsOk`, `hv : 0 < g.deg v` and `hch`, the chain `tcCh g v (tcP g v (k + 1)) (eNode g v k) (tcCst (eDfs g v k) (eWalk g v k).2.1)`, the next port `(tcA g v k).2` is below `g.deg (eNode g v k)`; the chain holds at `k + 1` with predicate `tcP g v (k + 2)`; if the new state has `out = true`, then `eParent g v (k + 1)` satisfies `tcP g v (k + 1)`, its port `(eDfs g v (k + 1)).p` is below its degree, `g.nbr (eParent g v (k + 1)) (eDfs g v (k + 1)).p = eNode g v (k + 1)`, and the chain holds from the parent with stack `(eDfs g v (k + 1)).stk`; if `out = false`, then `tcP g v (k + 1) (eNode g v (k + 1))`. -/
theorem tcStep (g : CFGraph) (hp : g.PortsOk) (v : Fin g.n) (hv : 0 < g.deg v) (k : ℕ)
    (hch : tcCh g v (tcP g v (k + 1)) (eNode g v k) (tcCst (eDfs g v k) (eWalk g v k).2.1)) :
    (tcA g v k).2 < g.deg (eNode g v k) ∧
    tcCh g v (tcP g v (k + 2)) (eNode g v (k + 1))
      (tcCst (eDfs g v (k + 1)) (eWalk g v (k + 1)).2.1) ∧
    ((eDfs g v (k + 1)).out = true → tcP g v (k + 1) (eParent g v (k + 1)) ∧
       (eDfs g v (k + 1)).p < g.deg (eParent g v (k + 1)) ∧
       g.nbr (eParent g v (k + 1)) (eDfs g v (k + 1)).p = eNode g v (k + 1) ∧
       tcCh g v (tcP g v (k + 1)) (eParent g v (k + 1)) (eDfs g v (k + 1)).stk) ∧
    ((eDfs g v (k + 1)).out = false → tcP g v (k + 1) (eNode g v (k + 1))) := by
  have hS := tcSucc g v k
  have eN : eNode g v (k + 1) = g.nbr (eNode g v k) (tcA g v k).2 := congrArg Prod.fst hS
  have eD : eDfs g v (k + 1) = (tcA g v k).1 := congrArg (fun w => w.2.2) hS
  have eE : (eWalk g v (k + 1)).2.1 = some (g.back (eNode g v k) (tcA g v k).2) := by rw [hS]
  have eP : eParent g v (k + 1) =
      g.nbr (g.nbr (eNode g v k) (tcA g v k).2) (g.back (eNode g v k) (tcA g v k).2) := by
    unfold eParent; rw [hS]; rfl
  have hPk : tcP g v (k + 1) (eNode g v k) := Or.inr ⟨k, by omega, rfl⟩
  have hPk1 : tcP g v (k + 2) (eNode g v (k + 1)) := Or.inr ⟨k + 1, by omega, rfl⟩
  rw [eN] at hPk1
  have hA : tcA g v k = dfsNext (eDfs g v k).L (tcCst (eDfs g v k) (eWalk g v k).2.1)
      (if (eDfs g v k).out = true then 0 else (eDfs g v k).p + 1) (g.deg (eNode g v k)) :=
    tcArrive _ _ _
  rw [eN, eD, eE, eP]
  obtain ⟨A, hAe⟩ : ∃ A, tcA g v k = A := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, eNode g v k = c := ⟨_, rfl⟩
  obtain ⟨stk, hstk⟩ : ∃ stk, tcCst (eDfs g v k) (eWalk g v k).2.1 = stk := ⟨_, rfl⟩
  rw [hAe, hc]
  rw [hAe, hc, hstk] at hA
  rw [hc, hstk] at hch
  rw [hc] at hPk
  rw [hAe, hc] at hPk1
  rcases tcNext (eDfs g v k).L stk (if (eDfs g v k).out = true then 0 else (eDfs g v k).p + 1)
      (g.deg c) with ⟨_, h2, h3⟩ | ⟨h2, h3⟩ | ⟨q, b, rest, h2, h3⟩
  · rw [h3] at hA; subst hA
    dsimp only at hPk1 h2 ⊢
    have hb := hp.1 c _ h2
    refine ⟨h2, ?_, ?_, ?_⟩
    · simp only [tcCst, eq_self, ite_true, Option.getD_some, tcCh]
      rw [hb.2.1]
      exact ⟨hPk1, hb.1, tcCh_mono g v (fun u h => tcP_mono g v h) stk c hch⟩
    · intro _
      rw [hb.2.1]
      exact ⟨hPk, h2, rfl, hch⟩
    · intro h; cases h
  · rw [h3] at hA; subst hA; subst h2
    simp only [tcCh] at hch
    subst hch
    dsimp only at hPk1 ⊢
    have hb := hp.1 c 0 hv
    refine ⟨hv, ?_, ?_, ?_⟩
    · simp only [tcCst, eq_self, ite_true, Option.getD_some, tcCh]
      exact ⟨hPk1, hb.1, hb.2.1⟩
    · intro _
      rw [hb.2.1]
      exact ⟨Or.inl rfl, hv, rfl, rfl⟩
    · intro h; cases h
  · rw [h3] at hA; subst hA; subst h2
    simp only [tcCh] at hch
    dsimp only at hPk1 ⊢
    refine ⟨hch.2.1, ?_, ?_, ?_⟩
    · simp only [tcCst, Bool.false_eq_true, ite_false]
      exact tcCh_mono g v (fun u h => tcP_mono g v h) rest _ hch.2.2
    · intro h; cases h
    · intro _
      exact tcCh_head g v (k + 1) rest _ hch.2.2

/-- The stack invariant of `E(v)` holds at every `k`, by induction from `tcStep`: given `hp : g.PortsOk` and `hv : 0 < g.deg v`, for all `k`, `tcCh g v (tcP g v (k + 1)) (eNode g v k) (tcCst (eDfs g v k) (eWalk g v k).2.1)`. -/
theorem tcInv (g : CFGraph) (hp : g.PortsOk) (v : Fin g.n) (hv : 0 < g.deg v) :
    ∀ k, tcCh g v (tcP g v (k + 1)) (eNode g v k) (tcCst (eDfs g v k) (eWalk g v k).2.1)
  | 0 => by
    have hb := hp.1 v 0 hv
    show tcCh g v (tcP g v 1) (g.nbr v 0) [(0, g.back v 0)]
    simp only [tcCh]
    exact ⟨Or.inr ⟨0, by omega, rfl⟩, hb.1, hb.2.1⟩
  | k + 1 => (tcStep g hp v hv k (tcInv g hp v hv k)).2.1

/-- A node out of which `E(v)` first moves, or onto which it first steps back, is a first
visit only by a move out. -/
theorem tcFirst_out (g : CFGraph) (hp : g.PortsOk) (v : Fin g.n) (hv : 0 < g.deg v)
    (Q : Fin g.n → Prop) (hQv : ¬ Q v) (k0 : ℕ) (hk0 : Q (eNode g v k0))
    (hmin : ∀ j, j < k0 → ¬ Q (eNode g v j)) : (eDfs g v k0).out = true := by
  cases k0 with
  | zero => rfl
  | succ k =>
    by_contra hout
    have hf : (eDfs g v (k + 1)).out = false := by simpa using hout
    rcases (tcStep g hp v hv k (tcInv g hp v hv k)).2.2.2 hf with h | ⟨j, hj, hj'⟩
    · exact hQv (h ▸ hk0)
    · exact hmin j hj (hj' ▸ hk0)

/-- The moves of a full DFS of depth budget `m` below `u` (out and back by every port). -/
def tcTm (g : CFGraph) : ℕ → Fin g.n → ℕ
  | 0, _ => 0
  | m + 1, u => ∑ p ∈ Finset.range (g.deg u), (2 + tcTm g m (g.nbr u p))

/-- The moves of the DFS below `u` from port `i` on (budget `m + 1`). -/
def tcTf (g : CFGraph) (m : ℕ) (u : Fin g.n) (i : ℕ) : ℕ :=
  ∑ p ∈ Finset.Ico i (g.deg u), (2 + tcTm g m (g.nbr u p))

/-- Peeling the first port from the DFS move count from port `i` on. If `hi : i < g.deg u`, then `tcTf g m u i` splits into the cost `2 + tcTm g m (g.nbr u i)` of port `i` (out and back, plus the DFS below `g.nbr u i`) and the count `tcTf g m u (i + 1)` from the next port on. -/
theorem tcTf_succ (g : CFGraph) (m : ℕ) (u : Fin g.n) (i : ℕ) (hi : i < g.deg u) :
    tcTf g m u i = (2 + tcTm g m (g.nbr u i)) + tcTf g m u (i + 1) := by
  unfold tcTf; rw [Finset.sum_eq_sum_Ico_succ_bot hi]

/-- The DFS move count from port `g.deg u` on is `0`: the sum in `tcTf` ranges over `Finset.Ico (g.deg u) (g.deg u)`, which is empty. -/
theorem tcTf_deg (g : CFGraph) (m : ℕ) (u : Fin g.n) : tcTf g m u (g.deg u) = 0 := by
  simp [tcTf]

/-- A full DFS of depth budget `m + 1` below `u` costs the same as the DFS from port `0` on with budget `m`: `tcTm g (m + 1) u = tcTf g m u 0`, since `Finset.range (g.deg u)` is `Finset.Ico 0 (g.deg u)`. -/
theorem tcTm_succ (g : CFGraph) (m : ℕ) (u : Fin g.n) : tcTm g (m + 1) u = tcTf g m u 0 := by
  simp only [tcTm, tcTf, Finset.range_eq_Ico]

/-- After `k + 1` moves, `E(v)` is on `u` and its next step is `dfsNext L stk i`. -/
def tcPend (g : CFGraph) (v : Fin g.n) (k : ℕ) (u : Fin g.n) (L : ℕ) (stk : List (ℕ × ℕ))
    (i : ℕ) : Prop :=
  eNode g v k = u ∧ tcA g v k = dfsNext L stk i (g.deg u)

/-- A moving-out step of `E(v)`. If `h : tcPend g v k u L stk i`, `hl : stk.length < L` and `hi : i < g.deg u`, then `eNode g v (k + 1) = g.nbr u i` and the pending state at `k + 1` is on `g.nbr u i`, at level `L`, with stack `(i, g.back u i) :: stk` and next port `0`. -/
theorem tcOut (g : CFGraph) (v : Fin g.n) {k : ℕ} {u : Fin g.n} {L : ℕ}
    {stk : List (ℕ × ℕ)} {i : ℕ} (h : tcPend g v k u L stk i) (hl : stk.length < L)
    (hi : i < g.deg u) :
    eNode g v (k + 1) = g.nbr u i ∧
      tcPend g v (k + 1) (g.nbr u i) L ((i, g.back u i) :: stk) 0 := by
  have hA : tcA g v k = (⟨L, stk, i, true⟩, i) := by rw [h.2, tcNext_out ⟨hl, hi⟩]
  have hW : eWalk g v (k + 1) = (g.nbr u i, some (g.back u i), ⟨L, stk, i, true⟩) := by
    rw [tcSucc, hA, h.1]
  have eN : eNode g v (k + 1) = g.nbr u i := by unfold eNode; rw [hW]
  refine ⟨eN, eN, ?_⟩
  unfold tcA eDfs; rw [eN, hW]; rfl

/-- A moving-back step of `E(v)`. If `h : tcPend g v k c L ((q, b) :: rest) j`, `hn` says the moving-out condition `((q, b) :: rest).length < L ∧ j < g.deg c` fails, and `hw : g.nbr c b = w`, then the pending state at `k + 1` is on `w`, at level `L`, with stack `rest` and next port `q + 1`. -/
theorem tcRet (g : CFGraph) (v : Fin g.n) {k : ℕ} {c : Fin g.n} {L q b : ℕ}
    {rest : List (ℕ × ℕ)} {j : ℕ} (h : tcPend g v k c L ((q, b) :: rest) j)
    (hn : ¬ (((q, b) :: rest).length < L ∧ j < g.deg c)) (w : Fin g.n) (hw : g.nbr c b = w) :
    tcPend g v (k + 1) w L rest (q + 1) := by
  have hA : tcA g v k = (⟨L, rest, q, false⟩, b) := by rw [h.2, tcNext_back hn]
  have hW : eWalk g v (k + 1) = (w, some (g.back c b), ⟨L, rest, q, false⟩) := by
    rw [tcSucc, hA, h.1, hw]
  have eN : eNode g v (k + 1) = w := by unfold eNode; rw [hW]
  refine ⟨eN, ?_⟩
  unfold tcA eDfs; rw [eN, hW]; rfl

/-- `E(v)` has just started level `L` (its first move out of `v`, by port `0`). -/
def tcS (g : CFGraph) (v : Fin g.n) (k L : ℕ) : Prop :=
  eWalk g v k = (g.nbr v 0, some (g.back v 0), ⟨L, [], 0, true⟩)

/-- Restarting at the root of `E(v)`. If `h : tcPend g v k v L [] j` and `hn` says the moving-out condition for the empty stack fails, then `tcS g v (k + 1) (L + 1)` holds: `E(v)` has just started level `L + 1` by its first move out of `v`, by port `0`. -/
theorem tcRestart (g : CFGraph) (v : Fin g.n) {k L j : ℕ} (h : tcPend g v k v L [] j)
    (hn : ¬ (([] : List (ℕ × ℕ)).length < L ∧ j < g.deg v)) : tcS g v (k + 1) (L + 1) := by
  have hA : tcA g v k = (⟨L + 1, [], 0, true⟩, 0) := by rw [h.2, tcNext_root hn]
  unfold tcS; rw [tcSucc, hA, h.1]

/-- The pending state at the start of a level. If `h : tcS g v k L`, then `tcPend g v k (g.nbr v 0) L [(0, g.back v 0)] 0`: after the first move out of `v` by port `0`, the pending state is on `g.nbr v 0`, at level `L`, with the single frame `(0, g.back v 0)` and next port `0`. -/
theorem tcS_pend (g : CFGraph) (v : Fin g.n) {k L : ℕ} (h : tcS g v k L) :
    tcPend g v k (g.nbr v 0) L [(0, g.back v 0)] 0 := by
  unfold tcS at h
  have eN : eNode g v k = g.nbr v 0 := by unfold eNode; rw [h]
  refine ⟨eN, ?_⟩
  unfold tcA eDfs; rw [eN, h]; rfl

/-- `x` is joined to `v` by a walk of length at most `l`. -/
def tcW (g : CFGraph) (v x : Fin g.n) (l : ℕ) : Prop :=
  ∃ W : g.toSimpleGraph.Walk v x, W.length ≤ l

/-- Widening the length bound of a walk. If `h : tcW g v x l` and `hl : l ≤ l'`, then `tcW g v x l'` holds with the same walk, whose length is at most `l` and hence at most `l'`. -/
theorem tcW_mono {g : CFGraph} {v x : Fin g.n} {l l' : ℕ} (h : tcW g v x l) (hl : l ≤ l') :
    tcW g v x l' := by
  obtain ⟨W, hW⟩ := h
  exact ⟨W, hW.trans hl⟩

theorem tcW_step (g : CFGraph) (hp : g.PortsOk) {v u : Fin g.n} {l p : ℕ} (h : tcW g v u l)
    (hpd : p < g.deg u) : tcW g v (g.nbr u p) (l + 1) := by
  obtain ⟨W, hW⟩ := h
  exact ⟨W.concat (tcPort_adj g hp hpd), by rw [SimpleGraph.Walk.length_concat]; omega⟩

theorem tcW_nil (g : CFGraph) (v : Fin g.n) : tcW g v v 0 := ⟨SimpleGraph.Walk.nil, le_rfl⟩

/-- The DFS below `u` with depth budget `m` (from port `0`). -/
def tcSub (g : CFGraph) (v : Fin g.n) (m : ℕ) : Prop :=
  ∀ L k u stk, stk.length + m = L → tcW g v u stk.length → tcPend g v k u L stk 0 →
    (∃ j, tcPend g v (k + tcTm g m u) u L stk j ∧ ¬ (stk.length < L ∧ j < g.deg u)) ∧
    (∀ t, k ≤ t → t ≤ k + tcTm g m u → tcW g v (eNode g v t) L) ∧
    (∀ p ps x e', ps.length + 1 ≤ m → g.walkEnd u 0 (p :: ps) = some (x, e') →
      ∃ t, k < t ∧ t ≤ k + tcTm g m u ∧ eNode g v t = x)

theorem tcLoop (g : CFGraph) (hp : g.PortsOk) (v : Fin g.n) (m : ℕ) (hs : tcSub g v m)
    (L : ℕ) : ∀ (j k i : ℕ) (u : Fin g.n) (stk : List (ℕ × ℕ)),
    g.deg u - i = j → i ≤ g.deg u → stk.length + (m + 1) = L → tcW g v u stk.length →
    tcPend g v k u L stk i →
    (∃ j', tcPend g v (k + tcTf g m u i) u L stk j' ∧ ¬ (stk.length < L ∧ j' < g.deg u)) ∧
    (∀ t, k ≤ t → t ≤ k + tcTf g m u i → tcW g v (eNode g v t) L) ∧
    (∀ p ps x e', i ≤ p → ps.length ≤ m → g.walkEnd u 0 (p :: ps) = some (x, e') →
      ∃ t, k < t ∧ t ≤ k + tcTf g m u i ∧ eNode g v t = x)
  | 0, k, i, u, stk, hj, hi, hL, hW, hP => by
    have hid : i = g.deg u := by omega
    subst hid
    rw [tcTf_deg, Nat.add_zero]
    refine ⟨⟨g.deg u, hP, fun h => by omega⟩, ?_, ?_⟩
    · intro t h1 h2
      have : t = k := by omega
      subst this
      rw [hP.1]
      exact tcW_mono hW (by omega)
    · intro p ps x e' hip _ hw
      simp only [CFGraph.walkEnd] at hw
      rw [ite_eq_right_of_eq_false _ _ (eq_false (show ¬ p < g.deg u by omega))] at hw
      cases hw
  | j + 1, k, i, u, stk, hj, hi, hL, hW, hP => by
    have hiu : i < g.deg u := by omega
    obtain ⟨hN1, hP1⟩ := tcOut g v hP (by omega) hiu
    obtain ⟨⟨j1, hD1, hn1⟩, hW1, hV1⟩ := hs L (k + 1) (g.nbr u i) ((i, g.back u i) :: stk)
      (by simp only [List.length_cons]; omega) (tcW_step g hp hW hiu) hP1
    have hb := hp.1 u i hiu
    have hP2 := tcRet g v hD1 hn1 u hb.2.1
    obtain ⟨⟨j2, hD2, hn2⟩, hW2, hV2⟩ := tcLoop g hp v m hs L j _ (i + 1) u stk (by omega)
      (by omega) hL hW hP2
    have hk : k + tcTf g m u i =
        k + 1 + tcTm g m (g.nbr u i) + 1 + tcTf g m u (i + 1) := by
      rw [tcTf_succ g m u i hiu]; omega
    rw [hk]
    refine ⟨⟨j2, hD2, hn2⟩, ?_, ?_⟩
    · intro t h1 h2
      by_cases ht0 : t = k
      · subst ht0
        rw [hP.1]
        exact tcW_mono hW (by omega)
      by_cases ht1 : t ≤ k + 1 + tcTm g m (g.nbr u i)
      · exact hW1 t (by omega) ht1
      · exact hW2 t (by omega) h2
    · intro p ps x e' hip hps hw
      by_cases hpi : p = i
      · subst hpi
        simp only [CFGraph.walkEnd] at hw
        rw [ite_eq_left_of_eq_true _ _ (eq_true hiu)] at hw
        cases ps with
        | nil =>
          simp only [CFGraph.walkEnd, Option.some.injEq, Prod.mk.injEq] at hw
          exact ⟨k + 1, by omega, by omega, hN1.trans hw.1⟩
        | cons q qs =>
          obtain ⟨e'', hw'⟩ := tcWalkEnd_entry g _ x _ e' (q :: qs) hw 0
          obtain ⟨t, h1, h2, h3⟩ := hV1 q qs x e'' (by simp only [List.length_cons] at hps; omega)
            hw'
          exact ⟨t, by omega, by omega, h3⟩
      · obtain ⟨t, h1, h2, h3⟩ := hV2 p ps x e' (by omega) hps hw
        exact ⟨t, by omega, by omega, h3⟩

theorem tcSub_all (g : CFGraph) (hp : g.PortsOk) (v : Fin g.n) : ∀ m, tcSub g v m
  | 0 => by
    intro L k u stk hL hW hP
    simp only [tcTm, Nat.add_zero]
    refine ⟨⟨0, hP, fun h => by omega⟩, ?_, ?_⟩
    · intro t h1 h2
      have : t = k := by omega
      subst this
      rw [hP.1]
      exact tcW_mono hW (by omega)
    · intro p ps x e' h
      omega
  | m + 1 => by
    intro L k u stk hL hW hP
    obtain ⟨h1, h2, h3⟩ := tcLoop g hp v m (tcSub_all g hp v m) L _ k 0 u stk rfl (by omega)
      (by omega) hW hP
    rw [tcTm_succ]
    exact ⟨h1, h2, fun p ps x e' hps hw => h3 p ps x e' (by omega) (by omega) hw⟩

/-- One level of `E(v)`: from its start to the start of the next level. -/
theorem tcLevel (g : CFGraph) (hp : g.PortsOk) (v : Fin g.n) (hv : 0 < g.deg v) (m k : ℕ)
    (hS : tcS g v k (m + 1)) :
    tcS g v (k + tcTm g (m + 1) v) (m + 2) ∧
    (∀ t, k ≤ t → t < k + tcTm g (m + 1) v → tcW g v (eNode g v t) (m + 1)) ∧
    (∀ p ps x e', ps.length ≤ m → g.walkEnd v 0 (p :: ps) = some (x, e') →
      ∃ t, k ≤ t ∧ t < k + tcTm g (m + 1) v ∧ eNode g v t = x) := by
  have hb := hp.1 v 0 hv
  have hP0 := tcS_pend g v hS
  have hW0 : tcW g v (g.nbr v 0) 1 := tcW_step g hp (tcW_nil g v) hv
  obtain ⟨⟨j1, hD1, hn1⟩, hW1, hV1⟩ := tcSub_all g hp v m (m + 1) k _ [(0, g.back v 0)]
    (by simp only [List.length_cons, List.length_nil]; omega) hW0 hP0
  have hP2 : tcPend g v (k + tcTm g m (g.nbr v 0) + 1) v (m + 1) [] 1 :=
    tcRet g v hD1 hn1 v hb.2.1
  obtain ⟨⟨j2, hD2, hn2⟩, hW2, hV2⟩ := tcLoop g hp v m (tcSub_all g hp v m) (m + 1) _ _ 1 v []
    rfl (by omega) (by simp) (tcW_nil g v) hP2
  have hR := tcRestart g v hD2 hn2
  have hk : k + tcTm g (m + 1) v =
      k + tcTm g m (g.nbr v 0) + 1 + tcTf g m v 1 + 1 := by
    rw [tcTm_succ, tcTf_succ g m v 0 hv, Nat.zero_add]; omega
  rw [hk]
  refine ⟨hR, ?_, ?_⟩
  · intro t h1 h2
    by_cases ht : t ≤ k + tcTm g m (g.nbr v 0)
    · exact hW1 t h1 ht
    · exact hW2 t (by omega) (by omega)
  · intro p ps x e' hps hw
    by_cases hp0 : p = 0
    · subst hp0
      simp only [CFGraph.walkEnd] at hw
      rw [ite_eq_left_of_eq_true _ _ (eq_true hv)] at hw
      cases ps with
      | nil =>
        simp only [CFGraph.walkEnd, Option.some.injEq, Prod.mk.injEq] at hw
        exact ⟨k, le_rfl, by omega, hP0.1.trans hw.1⟩
      | cons q qs =>
        obtain ⟨e'', hw'⟩ := tcWalkEnd_entry g _ x _ e' (q :: qs) hw 0
        obtain ⟨t, h1, h2, h3⟩ := hV1 q qs x e'' (by simp only [List.length_cons] at hps ⊢; omega)
          hw'
        exact ⟨t, by omega, by omega, h3⟩
    · obtain ⟨t, h1, h2, h3⟩ := hV2 p ps x e' (by omega) hps hw
      exact ⟨t, by omega, by omega, h3⟩

/-- The start of level `m + 1` of `E(v)`. -/
def tcTau (g : CFGraph) (v : Fin g.n) (m : ℕ) : ℕ := ∑ l ∈ Finset.range m, tcTm g (l + 1) v

theorem tcTau_succ (g : CFGraph) (v : Fin g.n) (m : ℕ) :
    tcTau g v (m + 1) = tcTau g v m + tcTm g (m + 1) v := by
  unfold tcTau; rw [Finset.sum_range_succ]

theorem tcTau_mono (g : CFGraph) (v : Fin g.n) {m m' : ℕ} (h : m ≤ m') :
    tcTau g v m ≤ tcTau g v m' :=
  Finset.sum_le_sum_of_subset (Finset.range_mono h)

theorem tcLevels (g : CFGraph) (hp : g.PortsOk) (v : Fin g.n) (hv : 0 < g.deg v) :
    ∀ m, tcS g v (tcTau g v m) (m + 1) ∧ ∀ t, t < tcTau g v m → tcW g v (eNode g v t) m
  | 0 => ⟨by simp only [tcTau, Finset.range_zero, Finset.sum_empty]; rfl,
      fun t ht => by simp [tcTau] at ht⟩
  | m + 1 => by
    obtain ⟨hS, hW⟩ := tcLevels g hp v hv m
    obtain ⟨hS', hW', -⟩ := tcLevel g hp v hv m _ hS
    rw [tcTau_succ]
    refine ⟨hS', fun t ht => ?_⟩
    by_cases h : t < tcTau g v m
    · exact tcW_mono (hW t h) (by omega)
    · exact hW' t (by omega) ht

theorem tcTm_le (g : CFGraph) (Δ : ℕ) (hΔ : 2 ≤ Δ) (hdeg : ∀ u, g.deg u ≤ Δ) :
    ∀ m u, tcTm g m u + 4 ≤ 4 * Δ ^ m
  | 0, u => by simp [tcTm]
  | m + 1, u => by
    have ih := fun u => tcTm_le g Δ hΔ hdeg m u
    simp only [tcTm]
    have hX : 1 ≤ Δ ^ m := Nat.one_le_pow m Δ (by omega)
    have h1 : ∑ p ∈ Finset.range (g.deg u), (2 + tcTm g m (g.nbr u p) + 2) ≤
        ∑ p ∈ Finset.range (g.deg u), 4 * Δ ^ m :=
      Finset.sum_le_sum (fun p _ => by have := ih (g.nbr u p); omega)
    rw [Finset.sum_add_distrib] at h1
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at h1
    rw [pow_succ]
    rcases (by omega : g.deg u ≤ 1 ∨ 2 ≤ g.deg u) with h | h
    · nlinarith [Nat.mul_le_mul h (le_refl (4 * Δ ^ m)), Nat.mul_le_mul hΔ (le_refl (Δ ^ m))]
    · nlinarith [Nat.mul_le_mul (hdeg u) (le_refl (4 * Δ ^ m))]

theorem tcTau_le (g : CFGraph) (v : Fin g.n) (Δ : ℕ) (hΔ : 2 ≤ Δ) (hdeg : ∀ u, g.deg u ≤ Δ) :
    ∀ m, tcTau g v m ≤ 8 * Δ ^ m
  | 0 => by simp [tcTau]
  | m + 1 => by
    have ih := tcTau_le g v Δ hΔ hdeg m
    have h1 := tcTm_le g Δ hΔ hdeg (m + 1) v
    rw [tcTau_succ]
    rw [pow_succ] at h1 ⊢
    nlinarith [Nat.mul_le_mul hΔ (le_refl (Δ ^ m))]

/-- `E(v)` moves by real ports. -/
theorem eWalk_port (g : CFGraph) (hp : g.PortsOk) (hc : g.Connected) (hn : 3 ≤ g.n)
    (v : Fin g.n) (k : ℕ) :
    0 < g.deg v ∧
      (dfsArrive (eDfs g v k) (g.deg (eNode g v k)) (eWalk g v k).2.1).2 <
        g.deg (eNode g v k) := by
  have hv := tcDeg_pos g hc hn v
  exact ⟨hv, (tcStep g hp v hv k (tcInv g hp v hv k)).1⟩

/-- **First visits of `E(v)` by distance**: every node `u ≠ v` is first visited (by a move out)
after `f u + 1` moves, `f u ≤ 16 Δ ^ D`, and nearer nodes are first visited earlier. -/
theorem eWalk_first (g : CFGraph) (hp : g.PortsOk) (hc : g.Connected) (hn : 3 ≤ g.n)
    (v : Fin g.n) : ∃ f : Fin g.n → ℕ,
    (∀ u, u ≠ v → eNode g v (f u) = u ∧ (eDfs g v (f u)).out = true ∧ f u ≤ 16 * dd g ∧
      ∀ j, j < f u → eNode g v j ≠ u) ∧
    ∀ u u', u ≠ v → u' ≠ v → g.toSimpleGraph.dist v u < g.toSimpleGraph.dist v u' →
      f u < f u' := by
  classical
  have : Nonempty (Fin g.n) := ⟨⟨0, by omega⟩⟩
  have hv := tcDeg_pos g hc hn v
  have hG := tcConnected g hp hc hn
  have hΔ := tcDelta g hp hc hn
  have hdeg : ∀ u, g.deg u ≤ Finset.univ.sup g.deg := fun u => Finset.le_sup (Finset.mem_univ u)
  have hlev := tcLevels g hp v hv
  have hvis : ∀ u m, g.toSimpleGraph.dist v u = m + 1 →
      ∃ t, tcTau g v m ≤ t ∧ t < tcTau g v (m + 1) ∧ eNode g v t = u := by
    intro u m hm
    obtain ⟨w, e', hl, hw⟩ := tcReach_dist g hp hc hn v u
    rw [hm] at hl
    cases w with
    | nil => simp at hl
    | cons p ps =>
      obtain ⟨-, -, hV⟩ := tcLevel g hp v hv m _ (hlev m).1
      obtain ⟨t, h1, h2, h3⟩ := hV p ps u e' (by simp only [List.length_cons] at hl; omega) hw
      exact ⟨t, h1, by rw [tcTau_succ]; exact h2, h3⟩
  have hbef : ∀ u m t, g.toSimpleGraph.dist v u = m + 1 → t < tcTau g v m →
      eNode g v t ≠ u := by
    intro u m t hm ht heq
    have hw : tcW g v u m := heq ▸ (hlev m).2 t ht
    obtain ⟨W, hW⟩ := hw
    have := SimpleGraph.dist_le W
    omega
  have hm_of : ∀ u, u ≠ v → ∃ m, g.toSimpleGraph.dist v u = m + 1 := fun u huv =>
    Nat.exists_eq_succ_of_ne_zero (fun h => huv (hG.dist_eq_zero_iff.mp h).symm)
  refine ⟨fun u => if h : ∃ t, eNode g v t = u then Nat.find h else 0, ?_, ?_⟩
  · intro u huv
    obtain ⟨m, hm⟩ := hm_of u huv
    obtain ⟨t, -, ht2, ht3⟩ := hvis u m hm
    have hex : ∃ t, eNode g v t = u := ⟨t, ht3⟩
    simp only [dite_eq_left_of_eq_true (eq_true hex)]
    have hle : Nat.find hex ≤ t := Nat.find_min' hex ht3
    refine ⟨Nat.find_spec hex, tcFirst_out g hp v hv (· = u) (fun h => huv h.symm) _
      (Nat.find_spec hex) (fun j hj => Nat.find_min hex hj), ?_, fun j hj => Nat.find_min hex hj⟩
    have h1 := tcTau_le g v _ hΔ hdeg (m + 1)
    have h2 : m + 1 ≤ MobilityMatters.Formalization.graphDiameter g.toSimpleGraph := by
      have := tcDist_le_D g hp hc hn v u; omega
    have h3 := Nat.pow_le_pow_right (by omega : 0 < Finset.univ.sup g.deg) h2
    unfold dd
    omega
  · intro u u' hu hu' hlt
    obtain ⟨m, hm⟩ := hm_of u hu
    obtain ⟨m', hm'⟩ := hm_of u' hu'
    obtain ⟨t, -, ht2, ht3⟩ := hvis u m hm
    obtain ⟨t', -, -, ht3'⟩ := hvis u' m' hm'
    have hex : ∃ t, eNode g v t = u := ⟨t, ht3⟩
    have hex' : ∃ t, eNode g v t = u' := ⟨t', ht3'⟩
    simp only [dite_eq_left_of_eq_true (eq_true hex), dite_eq_left_of_eq_true (eq_true hex')]
    have h1 : Nat.find hex ≤ t := Nat.find_min' hex ht3
    have h2 : tcTau g v m' ≤ Nat.find hex' := by
      by_contra hcon
      push Not at hcon
      exact hbef u' m' _ hm' hcon (Nat.find_spec hex')
    have h3 : tcTau g v (m + 1) ≤ tcTau g v m' := tcTau_mono g v (by omega)
    omega

/-- **`E(v)` reaches a neighbour of `x`** (with `v` neither `x` nor a neighbour of it) by a move
out within `16 Δ ^ D` moves, and before that it is never on `x` nor on a neighbour of `x`. -/
theorem eWalk_hit (g : CFGraph) (hp : g.PortsOk) (hc : g.Connected) (hn : 3 ≤ g.n)
    (v x : Fin g.n) (_hvx : v ≠ x) (hna : ¬ Adj g v x) :
    ∃ k, k ≤ 16 * dd g ∧ (eDfs g v k).out = true ∧ Adj g (eNode g v k) x ∧
      ∀ j, j < k → ¬ Adj g (eNode g v j) x ∧ eNode g v j ≠ x := by
  classical
  have hv := tcDeg_pos g hc hn v
  have hx := tcDeg_pos g hc hn x
  have hb := hp.1 x 0 hx
  have hwx : Adj g (g.nbr x 0) x := ⟨g.back x 0, hb.1, hb.2.1⟩
  have hwv : g.nbr x 0 ≠ v := fun h => hna (h ▸ hwx)
  obtain ⟨f, hf, -⟩ := eWalk_first g hp hc hn v
  obtain ⟨hfw, -, hfle, -⟩ := hf _ hwv
  have hex : ∃ k, Adj g (eNode g v k) x := ⟨f (g.nbr x 0), by rw [hfw]; exact hwx⟩
  have hnx : ∀ j, j < Nat.find hex → eNode g v j ≠ x := by
    intro j hj hjx
    cases j with
    | zero => exact hna ⟨0, hv, hjx⟩
    | succ j =>
      have hport := (tcStep g hp v hv j (tcInv g hp v hv j)).1
      exact Nat.find_min hex (by omega : j < Nat.find hex) ⟨_, hport, hjx⟩
  refine ⟨Nat.find hex, (Nat.find_min' hex (by rw [hfw]; exact hwx)).trans hfle,
    tcFirst_out g hp v hv (fun u => Adj g u x) hna _ (Nat.find_spec hex)
      (fun j hj => Nat.find_min hex hj), Nat.find_spec hex,
    fun j hj => ⟨Nat.find_min hex hj, hnx j hj⟩⟩

/-- **The DFS stack after a move out**: the move went from the parent by port `p`; following
the back ports of the stack from the parent leads to `v` by real ports, through `v` and nodes
visited before. -/
theorem eWalk_stack (g : CFGraph) (hp : g.PortsOk) (hc : g.Connected) (hn : 3 ≤ g.n)
    (v : Fin g.n) (k : ℕ) (hout : (eDfs g v k).out = true) :
    (eDfs g v k).p < g.deg (eParent g v k) ∧
      g.nbr (eParent g v k) (eDfs g v k).p = eNode g v k ∧
      backWalk g (eParent g v k) (eDfs g v k).stk = v ∧
      ∀ i, i < (eDfs g v k).stk.length →
        ((eDfs g v k).stk[i]?.map Prod.snd).getD 0 <
            g.deg (backWalk g (eParent g v k) ((eDfs g v k).stk.take i)) ∧
          (backWalk g (eParent g v k) ((eDfs g v k).stk.take i) = v ∨
            ∃ j, j < k ∧
              eNode g v j = backWalk g (eParent g v k) ((eDfs g v k).stk.take i)) := by
  have hv := tcDeg_pos g hc hn v
  cases k with
  | zero =>
    have hb := hp.1 v 0 hv
    have eP : eParent g v 0 = v := hb.2.1
    rw [eP]
    exact ⟨hv, rfl, rfl, fun i hi => by simp [eDfs, eWalk] at hi⟩
  | succ k =>
    obtain ⟨_, hpd, hnb, hch⟩ := (tcStep g hp v hv k (tcInv g hp v hv k)).2.2.1 hout
    obtain ⟨hbw, hst⟩ := tcCh_back g v _ _ _ hch
    exact ⟨hpd, hnb, hbw, hst⟩

end MobilityMatters.Survey.CollisionFreeExploration.ThreeColourAlgo
