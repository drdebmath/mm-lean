module

public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.DartUXS
public import MobilityMatters.Survey.CollisionFreeExploration.Models.TwoRadius2

@[expose] public section

/-!
# Collision-free exploration with vision of radius 2: the algorithm (hub task 495)

Lemma file of the family `collision-free-exploration`, variant `two_radius_2`, for the rows
`obligation_Bhagat2025Deterministic_two_radius_2_0` and `obligation_Papin2026Deterministic_two_radius_2_1`
(existence of a collision-free exploration by two identical agents with vision of radius 2, told
a bound `N ≥ n`, adversarial wake-up). This file holds only the **algorithm** `r2Algo` (no
pebbles; the rule `r2Act`, a Mealy machine `tr` folded over the history); its correctness is
stated and proved in `Lemmas/TwoRadius2Route.lean` (the single-agent route),
`Lemmas/TwoRadius2Safety.lean` (no collision) and `Lemmas/TwoRadius2Cover.lean` (coverage and
stop), assembled in `Lemmas/TwoRadius2Protocol.lean` (hub task 495).

| source | Lean name | status |
|---|---|---|
| the protocol (architecture of [Papin2026Deterministic] Alg. 1-2, own handshake) | `r2Algo`, `tr`, `machine` | DEFINED |
| no pebbles | `r2Algo_admissible` | PROVED |
| the radius-2 view shows the other agent exactly within distance 2 | `otherAt_isSome_iff` (with `occAt_view`, `degAt_view`) | PROVED (hub task 534) |

## The protocol

It follows the architecture of [Papin2026Deterministic] Algorithm 1 (§4, pp. 5-7): an
independent exploration phase, a wait, a synchronisation at the first *approach* (the other agent
within distance 2), a synchronised phase with Papin's priority rule (Def. 4.1, p. 5: the agent
with the smaller entering port at the common target has priority) and a common termination. The
synchronisation is a simpler handshake than [Bhagat2025Deterministic] §3 (time is not measured
by the rows, only existence), and the synchronised phase runs for a fixed number of steps after
an agreed round, so both agents stop in the same round (Papin's fix of Bhagat's ProvisionalStop,
§3).

* **Route.** `word m` is the universal dart word for `m` nodes (`DartUXS.exists_dart_uxs`); the
  route for the bound `N` follows the words for `m = 0, …, N` in turn, each from the current port
  `0` (`nextCross`: turns cost no round, a cross is one move). The segment `m = n` visits every
  node from any start.
* **Mode 0, explore** (Papin phase 1): if the other agent is in view (`otherAt`), start the
  handshake; otherwise take the next cross of the route; when the route is over, wait.
* **Mode 1, wait** (Papin phase 2): `2 · fuel N` rounds, then stop, unless an approach happens.
* **Mode 2, observe**: stay five rounds (the round of the approach and four more), recording
  where the other agent is (`seen`). Its base `wv` is the node seen at least three times
  (`majority`): an agent that started the handshake earlier is on its base at least three of any
  five consecutive round starts.
* **Mode 3, signal**: the *safe ports* `safePort` of the base `u` lead to a node `x ≠ v` within
  distance 2 of the other's base `v` and, if `x` is a common neighbour, with the smaller entering
  port at `x` (Papin's priority). The safe sets of the two agents are disjoint and do not contain
  the other base, and on a graph with at least three nodes one of them is not empty. An agent
  with a safe port (the least, `sx`) repeats the excursion `stay, stay, go, stay, back`; an agent
  without one waits until it has seen the other off its base and its excursion node `ox`, then
  signals once: to a neighbour other than `v` and `ox` (`free`), or, timed on the other's cycle,
  into the other's base while it is at `ox` (`intoBase`), or into `ox` while the other is at its
  base (`intoX`).
* **Mode 4, settle**: once an agent has been off its base and has seen the other off its base, it
  returns to its base and waits; the synchronised phase starts 3 rounds after that round (the
  round in which the second of the two agents first left its base, which both see).
* **Mode 5, joint** (Papin phase 3, procedure Progress, Algorithm 2): steps of two rounds for
  `2 · fuel N + 4` steps, the route restarted from the base and padded by `port 0, back`. Phase A:
  without an approach both move; with one, move if the target is free and either not adjacent to
  the other or with priority. Phase B: an agent that did not move moves if the other did not move
  (forced: a swap or a move into a node the other leaves), or if the other moved and the target is
  free. Then both stop in the same round.

The protocol was checked in simulation (the engine's rounds, wake-ups and stops; random
connected graphs with `3 ≤ n ≤ 8`, random ports, random and adversarial wake-up rounds, all
start pairs and wake-up offsets `0..40` on small graphs; and a line-by-line port of this machine
on views built as `viewCore` builds them): no collision, both agents visit every node, both stop.
-/

namespace MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Algo

open MobilityMatters.Assemble.CollisionFree
open MobilityMatters.Survey.CollisionFreeExploration.Models

/-! ## The route -/

/-- The universal dart word for `m` nodes (`DartUXS.exists_dart_uxs`). -/
noncomputable def word : ℕ → List (Option ℕ) := Classical.choose DartUXS.exists_dart_uxs

/-- Specification of `word`: its length is polynomially bounded (`c * (n + 1) ^ q`), and for every connected graph with valid ports, every start dart `(v, 0)` and every node `u`, some prefix of `word g.n` walks (`DartUXS.dartWalk`) from `v` to `u`. Hence the segment for `m = n` visits every node from any start. -/
theorem word_spec : ∃ c q : ℕ, (∀ n, (word n).length ≤ c * (n + 1) ^ q) ∧
    ∀ g : CFGraph, g.PortsOk → g.Connected → ∀ v u : Fin g.n,
      ∃ k ≤ (word g.n).length, (DartUXS.dartWalk g ((word g.n).take k) (v, 0)).1 = u := by
  obtain ⟨c, q, h1, h2⟩ := Classical.choose_spec DartUXS.exists_dart_uxs
  exact ⟨c, q, h1, h2⟩

/-- The fuel of the route for the bound `N` (an upper bound on its letters and segments). -/
noncomputable def fuel (N : ℕ) : ℕ := ∑ m ∈ Finset.range (N + 1), ((word m).length + 1) + 1

/-- **The next cross of the route** from segment `m`, letter `k`, current port `e`, on a node of
degree `d`: the port to take and the route position after it (`none`: the route is over). Turns
are applied on the spot; a new segment starts from the port `0`. -/
noncomputable def nextCross (N d : ℕ) : ℕ → ℕ → ℕ → ℕ → Option (ℕ × ℕ × ℕ)
  | 0, _, _, _ => none
  | f + 1, m, k, e =>
    if N < m then none else
    match (word m)[k]? with
    | none => nextCross N d f (m + 1) 0 0
    | some none => some (e, m, k + 1)
    | some (some a) => nextCross N d f m (k + 1) ((a + d - e) % d)

/-! ## Reading the ball of radius 2 -/

/-- Whether the other agent is on the end of the walk `w`. -/
def occAt (v : View) (w : List ℕ) : Bool :=
  match v.ball w with
  | some (_, c) => c.occupied
  | none => false

/-- The degree of the end of the walk `w` (`0` if not seen). -/
def degAt (v : View) (w : List ℕ) : ℕ :=
  match v.ball w with
  | some (_, c) => c.deg
  | none => 0

/-- The port by which the walk `w` enters its end (`0` if not seen). -/
def entAt (v : View) (w : List ℕ) : ℕ :=
  match v.ball w with
  | some (e, _) => e
  | none => 0

/-- The port walks of length at most 2 from the agent's node, in a fixed order. -/
def walks2 (v : View) : List (List ℕ) :=
  [] :: ((List.range v.deg).map (fun p => [p]) ++
    (List.range v.deg).flatMap (fun p => (List.range (degAt v [p])).map (fun q => [p, q])))

/-- **The other agent in view**: the first walk of `walks2` that ends on it. -/
def otherAt (v : View) : Option (List ℕ) := (walks2 v).find? (occAt v)

/-- The port of the end of `w` that leads to the end of `w'`, if any. -/
def adjPort (v : View) (w w' : List ℕ) : Option ℕ :=
  (List.range (degAt v w)).find? (fun q => v.link w q w')

/-- A walk `[q, r]` from the end of port `p` to the end of `w'`, if any. -/
def twoPath (v : View) (p : ℕ) (w' : List ℕ) : Option (List ℕ) :=
  (List.range (degAt v [p])).findSome? (fun q =>
    ((List.range (degAt v [p, q])).find? (fun r => v.link [p, q] r w')).map (fun r => [q, r]))

/-- A walk of length at most 2 from the end of port `p` to the end of `w'`. -/
def walkFrom (v : View) (p : ℕ) (w' : List ℕ) : Option (List ℕ) :=
  match adjPort v [p] w' with
  | some q => some [q]
  | none => twoPath v p w'

/-- **A safe port** of the base for the other's base `wv`: it leads to a node other than the
other's base, within distance 2 of it, and, if it is a common neighbour, with the smaller
entering port there ([Papin2026Deterministic] Def. 4.1). -/
def safePort (v : View) (wv : List ℕ) (p : ℕ) : Bool :=
  !(v.same [p] wv) &&
    (match adjPort v [p] wv with
     | some q => decide (entAt v [p] < q)
     | none => (twoPath v p wv).isSome)

/-- The port of the agent's node leading to the end of `w`, if any. -/
def portTo (v : View) (w : List ℕ) : Option ℕ :=
  (List.range v.deg).find? (fun p => v.same [p] w)

/-- The value seen at least three times. -/
def majority (l : List (Option (List ℕ))) : Option (List ℕ) :=
  match l.find? (fun o => decide (3 ≤ l.count o)) with
  | some (some w) => some w
  | _ => none

/-! ## The machine -/

/-- How an agent without a safe port signals. -/
inductive Kind where
  | none
  | free (p : ℕ)
  | intoBase (p : ℕ)
  | intoX (p : ℕ)
  deriving DecidableEq, Repr

/-- The **memory** of an agent. `mode`: 0 explore, 1 wait, 2 observe, 3 signal, 4 settle,
5 joint, 6 done; `cnt` the round counter of the mode; `rm rk re` the route position; `moved`:
a route move was made in the last round (its entry port becomes the current port). -/
structure Mem where
  mode : ℕ
  cnt : ℕ
  rm : ℕ
  rk : ℕ
  re : ℕ
  moved : Bool
  pad : Bool
  seen : List (Option (List ℕ))
  last : Option (List ℕ)
  wv : List ℕ
  sx : Option ℕ
  wvx : List ℕ
  away : Bool
  fSelf : Bool
  fOther : Bool
  ox : Option (List ℕ)
  kind : Kind
  appr : Bool
  movedA : Bool
  p0 : Option (List ℕ)

/-- The memory before the first view. -/
def Mem.init : Mem :=
  ⟨0, 0, 0, 0, 0, false, false, [], none, [], none, [], false, false, false, none, .none,
    false, false, none⟩

/-- The rounds of the wait. -/
noncomputable def waitLen (N : ℕ) : ℕ := 2 * fuel N

/-- The steps of the synchronised phase. -/
noncomputable def jointSteps (N : ℕ) : ℕ := 2 * fuel N + 4

/-- The current port after a route move is the entry port. -/
def upd (m : Mem) (v : View) : Mem :=
  if m.moved then { m with re := v.entry.getD 0, moved := false } else m

/-- The next route move: the port and the memory after it. -/
noncomputable def routeStep (N : ℕ) (m : Mem) (d : ℕ) : Option (ℕ × Mem) :=
  match nextCross N d (fuel N) m.rm m.rk m.re with
  | some (p, rm, rk) => some (p, { m with rm := rm, rk := rk, moved := true })
  | none => none

/-- The target of the synchronised phase: the next route move, or the padding `0, back`. -/
noncomputable def jointTarget (N : ℕ) (m : Mem) (v : View) : ℕ × Mem :=
  match routeStep N m v.deg with
  | some r => r
  | none => (if m.pad then v.entry.getD 0 else 0, { m with pad := !m.pad })

/-- Start the handshake: the round of the approach is the first observation. -/
def startObs (m : Mem) (v : View) : Mem × CFAction :=
  ({ m with mode := 2, cnt := 1, seen := [otherAt v], last := otherAt v, moved := false },
    .stay)

/-- One round of the synchronised phase (`m.cnt` rounds after the agreed round). -/
noncomputable def jointStep (N : ℕ) (m : Mem) (v : View) : Mem × CFAction :=
  if 2 * jointSteps N ≤ m.cnt then ({ m with mode := 6 }, .stop) else
  let t := jointTarget N m v
  let p := t.1
  let mv : Mem := { t.2 with cnt := m.cnt + 1 }
  let st : Mem := { m with cnt := m.cnt + 1 }
  if m.cnt % 2 = 0 then
    match otherAt v with
    | none => ({ mv with appr := false, movedA := true }, .move p)
    | some o =>
      let prio : Bool := match adjPort v [p] o with
        | none => true
        | some q => decide (entAt v [p] < q)
      if !(occAt v [p]) && prio then
        ({ mv with appr := true, movedA := true, p0 := some o }, .move p)
      else ({ st with appr := true, movedA := false, p0 := some o }, .stay)
  else
    if !m.appr || m.movedA then (st, .stay)
    else if occAt v (m.p0.getD []) then (mv, .move p)
    else if !(occAt v [p]) then (mv, .move p)
    else (st, .stay)

/-- Start the synchronised phase from the base, the route restarted. -/
def startJoint (m : Mem) : Mem :=
  let m := { m with mode := 5, cnt := 0, rm := 0, rk := 0, re := 0 }
  { m with moved := false, pad := false, appr := false, movedA := false, p0 := none }

/-- One round of the settling (`m.cnt` rounds after the agreed event). -/
noncomputable def settleStep (N : ℕ) (m : Mem) (v : View) : Mem × CFAction :=
  if 3 ≤ m.cnt then jointStep N (startJoint m) v
  else if m.away then ({ m with cnt := m.cnt + 1, away := false }, .move (v.entry.getD 0))
  else ({ m with cnt := m.cnt + 1 }, .stay)

/-- The signalling action, once the bookkeeping of the round is done: `m.cnt` rounds after the
observation, `prev` the other's position seen at the previous round start. -/
def signalAct (m : Mem) (v : View) : Mem × CFAction :=
  let o := otherAt v
  let prev := m.last
  let ph := m.cnt % 5
  let m := { m with cnt := m.cnt + 1, last := o }
  match m.sx with
  | some p =>
    if ph = 2 then ({ m with away := true }, .move p)
    else if ph = 4 then ({ m with away := false }, .move (v.entry.getD 0))
    else (m, .stay)
  | none =>
    if m.away then ({ m with away := false }, .move (v.entry.getD 0)) else
    match m.kind with
    | .free p => ({ m with away := true }, .move p)
    | .intoBase p =>
      if o = m.ox ∧ prev = some m.wv then ({ m with away := true }, .move p) else (m, .stay)
    | .intoX p =>
      if o = some m.wv ∧ prev = m.ox then ({ m with away := true }, .move p) else (m, .stay)
    | .none => (m, .stay)

/-- One round of signalling (`m.cnt` rounds after the observation). -/
noncomputable def signalStep (N : ℕ) (m : Mem) (v : View) : Mem × CFAction :=
  -- bookkeeping: is the other off its base?
  let off : Bool :=
    if !m.away then !(occAt v m.wv)
    else if m.sx.isSome then !(occAt v m.wvx)
    else false
  let fO := m.fOther || off
  let fS := m.fSelf || m.away
  let m := { m with fOther := fO, fSelf := fS }
  if fS && fO then settleStep N { m with mode := 4, cnt := 0 } v else
  -- an agent without a safe port records the other's excursion node and chooses its signal
  let o := otherAt v
  let m := if m.sx.isNone && !m.away && o.isSome && o ≠ some m.wv then { m with ox := o } else m
  let m :=
    if m.sx.isNone && m.kind = .none && m.fOther && m.ox.isSome then
      match (List.range v.deg).find?
          (fun p => !(v.same [p] m.wv) && !(v.same [p] (m.ox.getD []))) with
      | some p => { m with kind := .free p }
      | none =>
        match portTo v m.wv with
        | some p => { m with kind := .intoBase p }
        | none =>
          match portTo v (m.ox.getD []) with
          | some p => { m with kind := .intoX p }
          | none => m
    else m
  signalAct m v

/-- The end of the observation: the other's base, the safe port, then the first signal round. -/
noncomputable def endObs (N : ℕ) (m : Mem) (v : View) : Mem × CFAction :=
  let wv := (majority m.seen).getD []
  let sx := (List.range v.deg).find? (safePort v wv)
  let wvx := match sx with
    | some p => (walkFrom v p wv).getD []
    | none => []
  let fo := m.seen.any (fun o => o ≠ some wv)
  let m := { m with mode := 3, cnt := 0, wv := wv, sx := sx, wvx := wvx }
  signalStep N { m with fOther := fo, fSelf := false, away := false } v

/-- **The transition** for the bound `N`: the new memory and the action of the round. -/
noncomputable def tr (N : ℕ) (m0 : Mem) (v : View) : Mem × CFAction :=
  let m := upd m0 v
  match m.mode with
  | 0 =>
    if (otherAt v).isSome then startObs m v else
    match routeStep N m v.deg with
    | some (p, m') => (m', .move p)
    | none => ({ m with mode := 1, cnt := 1 }, .stay)
  | 1 =>
    if (otherAt v).isSome then startObs m v
    else if waitLen N ≤ m.cnt then ({ m with mode := 6 }, .stop)
    else ({ m with cnt := m.cnt + 1 }, .stay)
  | 2 =>
    if 5 ≤ m.cnt then endObs N m v
    else ({ m with cnt := m.cnt + 1, seen := m.seen ++ [otherAt v], last := otherAt v }, .stay)
  | 3 => signalStep N m v
  | 4 => settleStep N m v
  | 5 => jointStep N m v
  | _ => (m, .stop)

/-- The machine folded over a history. -/
noncomputable def machine (N : ℕ) (h : List View) : Mem × CFAction :=
  h.foldl (fun s v => tr N s.1 v) (Mem.init, .stay)

/-- Appending one view `v` to the history applies one transition `tr N` to the memory of the machine on the old history, so the machine can be computed round by round. -/
theorem machine_snoc (N : ℕ) (h : List View) (v : View) :
    machine N (h ++ [v]) = tr N (machine N h).1 v := by
  simp [machine, List.foldl_append]

/-- **The rule**: the machine on the history, for the bound the agent is told. -/
noncomputable def r2Act (K : Know) (h : List View) : CFAction :=
  (machine (K.bound.getD 0) h).2

/-- **The algorithm**: no pebbles. -/
noncomputable def r2Algo : CFAlgo where
  colours := 0
  oracle := fun _ _ => 0
  act := r2Act

/-- `r2Algo` is admissible for the axes `axes_two_radius_2`: it uses no pebble colours (`0 ≤ 0`) and its oracle is constantly `0`. -/
theorem r2Algo_admissible : Admissible axes_two_radius_2 r2Algo :=
  ⟨fun _ _ => le_refl 0, fun _ => rfl⟩

/-! ## Reading the view -/

/-- The other agent is on the end of a walk of the view exactly when the walk has length at most
2, is a port walk, and ends on the other agent's node. -/
theorem occAt_view (w : CFInstance) (posf : Fin w.k → Fin w.g.n) (i : Fin w.k) (e : Option ℕ)
    (ws : List ℕ) :
    occAt (viewAt axes_two_radius_2 r2Algo w posf i e) ws = true ↔
      ws.length ≤ 2 ∧ ∃ x, w.g.walkEnd (posf i) 0 ws = some x ∧ ∃ j, j ≠ i ∧ posf j = x.1 := by
  by_cases hl : ws.length ≤ 2
  · cases h : w.g.walkEnd (posf i) 0 ws with
    | none =>
      simp [occAt, viewAt, viewCore, axes_two_radius_2, CFVision.radius, hl, h]
    | some x =>
      simp [occAt, viewAt, viewCore, axes_two_radius_2, CFVision.radius, hl, h, occOf]
  · simp [occAt, viewAt, viewCore, axes_two_radius_2, CFVision.radius, hl]

/-- The degree the view shows at the end of a port. -/
theorem degAt_view (w : CFInstance) (posf : Fin w.k → Fin w.g.n) (i : Fin w.k) (e : Option ℕ)
    (p : ℕ) (hp : p < w.g.deg (posf i)) :
    degAt (viewAt axes_two_radius_2 r2Algo w posf i e) [p] = w.g.deg (w.g.nbr (posf i) p) := by
  simp [degAt, viewAt, viewCore, axes_two_radius_2, CFVision.radius, CFGraph.walkEnd, hp]

/-- **The other agent is in view** exactly when it is at the end of a port walk of length at most
2 from the agent's node (the radius-2 ball of `viewCore`). -/
theorem otherAt_isSome_iff (w : CFInstance) (posf : Fin w.k → Fin w.g.n) (i : Fin w.k)
    (e : Option ℕ) :
    (otherAt (viewAt axes_two_radius_2 r2Algo w posf i e)).isSome = true ↔
      ∃ j, j ≠ i ∧ ∃ ws : List ℕ, ws.length ≤ 2 ∧ w.g.endNode (posf i) ws = some (posf j) := by
  unfold otherAt
  have hdeg : (viewAt axes_two_radius_2 r2Algo w posf i e).deg = w.g.deg (posf i) := rfl
  constructor
  · intro h
    obtain ⟨ws, -, hws⟩ := List.find?_isSome.1 h
    obtain ⟨hl, x, hx, j, hj, hjx⟩ := (occAt_view w posf i e ws).1 hws
    exact ⟨j, hj, ws, hl, by simp [CFGraph.endNode, hx, hjx]⟩
  · rintro ⟨j, hj, ws, hl, hend⟩
    unfold CFGraph.endNode at hend
    obtain ⟨x, hx, hx1⟩ := Option.map_eq_some_iff.1 hend
    have hocc := (occAt_view w posf i e ws).2 ⟨hl, x, hx, j, hj, hx1.symm⟩
    apply List.find?_isSome.2
    refine ⟨ws, ?_, hocc⟩
    match ws, hl, hx with
    | [], _, _ => exact List.mem_cons_self
    | [p], _, hx =>
      have hp : p < w.g.deg (posf i) := by
        by_contra hp
        simp [CFGraph.walkEnd, hp] at hx
      exact List.mem_cons_of_mem _ (List.mem_append_left _
        (List.mem_map.2 ⟨p, List.mem_range.2 (hdeg ▸ hp), rfl⟩))
    | [p, q], _, hx =>
      have hp : p < w.g.deg (posf i) := by
        by_contra hp
        simp [CFGraph.walkEnd, hp] at hx
      have hq : q < w.g.deg (w.g.nbr (posf i) p) := by
        by_contra hq
        simp [CFGraph.walkEnd, hp, hq] at hx
      have hq' : q < degAt (viewAt axes_two_radius_2 r2Algo w posf i e) [p] := by
        rw [degAt_view w posf i e p hp]; exact hq
      exact List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_flatMap.2 ⟨p, List.mem_range.2 (hdeg ▸ hp),
          List.mem_map.2 ⟨q, List.mem_range.2 hq', rfl⟩⟩))
    | _ :: _ :: _ :: _, hl, _ => simp at hl

end MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Algo
