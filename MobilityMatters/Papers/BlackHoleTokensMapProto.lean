module

public import MobilityMatters.Papers.BlackHoleTokensMapPhases

@[expose] public section

/-!
# The constant-token `O(n log n)` protocol (hub task 452, piece 2: the definitions)

[Flocchini2012PingPong] §4 Theorems 3-4, on [Dobrev2006Searching] §5 (Algorithms 3/4, Lemma 5.2).
The protocol "T-marker Dobrev" of the approved design of hub task 452 (notes of 3-4 Dec 2026,
coordinator ruling of 4 Dec 2026, condition-(1) rule R), over the phases of
`Papers/BlackHoleTokensMapPhases.lean` (`pdT`, `nextT`).

**Tokens.** An agent's tokens are described by its state: marker `#1` (`m1`, node and code),
marker `#2` (`m2`), its start token at `h` (`sput`, weight 4) and at most one signal batch
(`bat`, node and value `g ∈ {1,2,3,4}`, weight 8); `own h s x` is what it has put down at `x`
(mixed radix `T + 4 S + 8 g`) and `used s ≤ 42` the total.  Every token operation
(`setM1`, `dropM1`, `setM2`, `dropM2`, `setBat`, `dropBat`, `putS`, `promote`) acts at the agent's
node `cur` only, and the written count is `board - own (cur) + own' (cur)` (`actF`): the token
discipline.  An agent reads the other agent's tokens at its node as `oc = board - own (cur)`:
marker code `oT`, start token `oS`, batch `oG` (number of signals `nRead`, parity `pRead`).

**Walk** (`walkAct`, persistent frontier by leapfrogged markers, design (C)): marker `#1` with
code `code k = k % 3 + 1` (phase `k`) on the node `R[a]` entered by the last new step (or on the
start); for the next new step `j = nextNew R Pt a`: walk `R[a..j]`, step to `R[j+1]` (stage 1),
put `#2` there, walk back to `R[a]` (stage 2), read, pick up `#1` (`#2` becomes `#1`), walk to
`R[j+1]` (stage 3).  With no new step left: read, remove `#1`, walk to the end of the route
(`tailAct`, rule R).  The agent reads (`fresh`, `readAdopt`) at every action at its marker node
(stage 0 offset 0, stage 2 offset 0, first action).  After adopting with `#2` out it first fetches
`#2` back (`Mode.fetch`, path `seg R a j`).

**Chase** (`chaseAct`, design (D)): along the other route, at a checkpoint (`isCk`: position `0`
or entered by a new step) with a later new step `j`, stop iff the other's marker code there is
the current code (or, in phase 0 at position 0, the other has not put its start token): event
`(i, j)`, a fresh batch posted there, and the next phase adopted there (`postNew`).

**Before chasing** (`preChase`, (D1)/(D2)): with a batch out, if the last event is its own and the
batch is at its node: the batch is unread iff the other's marker code there is still `bcode`,
or the batch is at `h` and the other has not put its start token there (fixed point (5), coordinator
ruling of 4 Dec 2026 after the counterexample of hub task 2653: an unstarted agent has no marker, so
its phase-0 batch at `h` is unread; this mirrors the unstarted case of `chaseAct`);
unread gives the chain event (`postChain`), read gives the pick-up; otherwise the batch was read,
and the agent fetches it along a path inside the explored set (`Mode.recyc`, `ePath`).

**Termination** (`begin`): an adoption leaving at most one unexplored node stops, reporting a
port path (`portPath`) to that node (`tgt`).

| source | Lean | status |
|---|---|---|
| state, tokens, decoding | `St`, `own`, `used`, `oT`, `oS`, `oG`, `fresh`, `code` | definitions |
| walk, chase, (D1)/(D2), fetch, termination | `walkAct`, `chaseAct`, `preChase`, `detourAct`, `begin` | definitions |
| the protocol | `plan`, `actF`, `proto`, `enc`, `dec` | definitions |
| coding, start, bound | `dec_enc`, `used_init`, `used_le`, `proto_board0` | proved |
| token frame of an action | `used_eq_sum`, `own_plan_off`, `plan_go`, `plan_cur` (helpers `Fr`, `Good`, `good_plan`) | proved |

Deviations from the papers (engine findings): tokens are stackable and counts visible (E10), the
agents have distinct identifiers (E3) and unbounded memory (E2), and the protocol depends on the
map `G, h`.
-/

namespace MobilityMatters.Papers.BlackHoleTokensMapProto

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel
open MobilityMatters.Papers.BlackHoleMapLogMoves MobilityMatters.Papers.BlackHoleTokensMapPhases
open MobilityMatters.Papers.BlackHoleRingTwoAgents (oth)

/-- The mode of an agent. -/
inductive Mode where
  /-- before its first action -/
  | start
  /-- the cautious walk of its own route -/
  | walk
  /-- fetching its marker `#2` back after an adoption -/
  | fetch
  /-- after its last new node, to the end of its route -/
  | tail
  /-- fetching its read batch back (D2) -/
  | recyc
  /-- walking the other route -/
  | chase
  deriving DecidableEq

/-- An injective index of the modes. -/
def Mode.idx : Mode → ℕ
  | .start => 0
  | .walk => 1
  | .fetch => 2
  | .tail => 3
  | .recyc => 4
  | .chase => 5

lemma Mode.idx_inj : Function.Injective Mode.idx := by
  intro x y hxy
  cases x <;> cases y <;> simp_all [Mode.idx]

/-- The state of an agent. -/
structure St (V : Type) where
  /-- its identifier -/
  id : Fin 2
  /-- the events it has adopted -/
  hist : List (Fin 2 × ℕ)
  /-- its mode -/
  mode : Mode
  /-- its node (in transit: the node it goes to) -/
  cur : V
  /-- walk: the position of its marker node on its route; tail, chase: its position -/
  a : ℕ
  /-- walk: the stage of the cautious cycle (`0..3`); detours: `0` out, `1` back -/
  stg : ℕ
  /-- walk, detours: the offset -/
  off : ℕ
  /-- the path of a detour -/
  dpath : List V
  /-- marker `#1`: node and code -/
  m1 : Option (V × ℕ)
  /-- marker `#2`: node and code -/
  m2 : Option (V × ℕ)
  /-- its start token is at `h` -/
  sput : Bool
  /-- its batch: node and value -/
  bat : Option (V × ℕ)
  /-- the number of batches it has posted -/
  bcnt : ℕ
  /-- the other's marker code at the batch node when the batch was posted -/
  bcode : ℕ
  /-- the parity of the last batch it has read -/
  rpar : ℕ

variable {V : Type} [Fintype V] [DecidableEq V] {D : ℕ}

/-- An injective tuple of a state. -/
def St.tup (s : St V) :=
  (s.id, s.hist, s.mode.idx, s.cur, s.a, s.stg, s.off, s.dpath, s.m1, s.m2, s.sput, s.bat, s.bcnt,
    s.bcode, s.rpar)

omit [Fintype V] [DecidableEq V] in
lemma St.tup_inj : Function.Injective (St.tup (V := V)) := by
  intro x y hxy
  cases x
  cases y
  simp only [St.tup, Prod.mk.injEq] at hxy
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := hxy
  have h3' := Mode.idx_inj h3
  subst h1 h2 h3' h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  rfl

omit [DecidableEq V] in
lemma St.countable : Countable (St V) := St.tup_inj.countable

section Tokens

variable (h : V)

/-- The tokens of a placed item at `x`, capped. -/
def tokAt (o : Option (V × ℕ)) (cap : ℕ) (x : V) : ℕ :=
  match o with
  | some (y, c) => if y = x then min c cap else 0
  | none => 0

/-- The tokens of a placed item, capped. -/
def tokAll (o : Option (V × ℕ)) (cap : ℕ) : ℕ :=
  match o with
  | some (_, c) => min c cap
  | none => 0

/-- **The tokens an agent has put down at `x`**: `T + 4 S + 8 g`. -/
def own (s : St V) (x : V) : ℕ :=
  tokAt s.m1 3 x + tokAt s.m2 3 x + (if s.sput = true ∧ x = h then 4 else 0) + 8 * tokAt s.bat 4 x

/-- **The number of tokens an agent has put down.** -/
def used (s : St V) : ℕ :=
  tokAll s.m1 3 + tokAll s.m2 3 + (if s.sput = true then 4 else 0) + 8 * tokAll s.bat 4

/-- Put marker `#1` (code `c`) at the agent's node. -/
def setM1 (s : St V) (c : ℕ) : St V :=
  if s.m1 = none ∨ s.m1.map Prod.fst = some s.cur then { s with m1 := some (s.cur, c) } else s

/-- Pick up marker `#1` at the agent's node. -/
def dropM1 (s : St V) : St V :=
  if s.m1.map Prod.fst = some s.cur then { s with m1 := none } else s

/-- Put marker `#2` (code `c`) at the agent's node. -/
def setM2 (s : St V) (c : ℕ) : St V :=
  if s.m2 = none ∨ s.m2.map Prod.fst = some s.cur then { s with m2 := some (s.cur, c) } else s

/-- Pick up marker `#2` at the agent's node. -/
def dropM2 (s : St V) : St V :=
  if s.m2.map Prod.fst = some s.cur then { s with m2 := none } else s

/-- Put (or replace) the batch, value `g`, at the agent's node. -/
def setBat (s : St V) (g : ℕ) : St V :=
  if s.bat = none ∨ s.bat.map Prod.fst = some s.cur then { s with bat := some (s.cur, g) } else s

/-- Pick up the batch at the agent's node. -/
def dropBat (s : St V) : St V :=
  if s.bat.map Prod.fst = some s.cur then { s with bat := none } else s

/-- Put the start token at `h`. -/
def putS (s : St V) : St V := if s.cur = h then { s with sput := true } else s

/-- Marker `#2` becomes marker `#1` (no token moves). -/
def promote (s : St V) : St V := if s.m1 = none then { s with m1 := s.m2, m2 := none } else s

end Tokens

/-! ### Decoding the other agent's tokens `oc` at a node -/

/-- The marker code. -/
def oT (oc : ℕ) : ℕ := oc % 4
/-- The start token. -/
def oS (oc : ℕ) : ℕ := oc / 4 % 2
/-- The batch value. -/
def oG (oc : ℕ) : ℕ := oc / 8
/-- The number of signals of a batch (`1` or `2`). -/
def nRead (oc : ℕ) : ℕ := (oG oc - 1) % 2 + 1
/-- The parity of a batch. -/
def pRead (oc : ℕ) : ℕ := (oG oc - 1) / 2
/-- A batch is there that the agent has not read. -/
def fresh (s : St V) (oc : ℕ) : Prop := oG oc ≠ 0 ∧ pRead oc ≠ s.rpar
/-- The marker code of the phase `k`. -/
def code (k : ℕ) : ℕ := k % 3 + 1

instance (s : St V) (oc : ℕ) : Decidable (fresh s oc) := by
  unfold fresh
  infer_instance

section Proto

variable (G : PortGraph V D) (h : V)

/-- The phase of a history. -/
noncomputable def phs (H : List (Fin 2 × ℕ)) : PD V := (pdT G h H).ph

open Classical in
/-- The first new step at or after the position `a`. -/
noncomputable def nextNew (r : List V) (Pt : Finset V) (a : ℕ) : Option ℕ :=
  ((List.range r.length).filter (fun t => decide (a ≤ t ∧ IsNew h r Pt t))).head?

/-- A **checkpoint** of a route: its start, or a position entered by a new step. -/
def isCk (r : List V) (Pt : Finset V) (p : ℕ) : Prop := p = 0 ∨ (1 ≤ p ∧ IsNew h r Pt (p - 1))

open Classical in
/-- A port path from `x` to `y` (read off the map). -/
noncomputable def portPath (x y : V) : List (Fin D) :=
  if hp : ∃ l : List (Fin D), follow (net G) x l = some y then Classical.choose hp else []

open Classical in
/-- The node reported at the end: an unexplored node. -/
noncomputable def tgt (P : PD V) : V := if hU : P.U.Nonempty then hU.choose else h

/-- A walk from `x` to `y` inside `X`, with at most `n` nodes. -/
structure IsPathIn (X : Finset V) (x y : V) (l : List V) : Prop where
  pos : 1 ≤ l.length
  first : l.getD 0 h = x
  last : l.getD (l.length - 1) h = y
  adj : ∀ t, t + 1 < l.length → Adj G (l.getD t h) (l.getD (t + 1) h)
  sub : ∀ t, t < l.length → l.getD t h ∈ X
  len : l.length ≤ Fintype.card V

open Classical in
/-- A path inside `X` from `x` to `y`. -/
noncomputable def ePath (X : Finset V) (x y : V) : List V :=
  if hp : ∃ l, IsPathIn G h X x y l then Classical.choose hp else [x]

/-- The nodes `R[a], ..., R[j+1]` of a route. -/
def seg (r : List V) (a j : ℕ) : List V := (List.range (j + 2 - a)).map (fun t => r.getD (a + t) h)

/-- Move to the neighbour `y` (the node is updated only by a real move). -/
noncomputable def goto (s : St V) (y : V) : St V × Action D :=
  match portTo G s.cur y with
  | some p => ({ s with cur := y }, .go p)
  | none => (s, .wait)

open Classical in
/-- **Adopt the history `H'`** at the agent's node: stop if at most one unexplored node is left,
else put (or recode) marker `#1` there with the new code and start the walk, after fetching
`#2` back along `fp` if it is out. -/
noncomputable def begin (s : St V) (H' : List (Fin 2 × ℕ)) (fp : Option (List V)) :
    St V × Action D :=
  if (phs G h H').U.card ≤ 1 then
    ({ s with hist := H' }, .stop (portPath G s.cur (tgt h (phs G h H'))))
  else
    match fp with
    | some p =>
      ({ setM1 { s with hist := H' } (code H'.length) with
          mode := .fetch, dpath := p, stg := 0, off := 0 }, .wait)
    | none =>
      ({ setM1 { s with hist := H' } (code H'.length) with
          mode := .walk, a := 0, stg := 0, off := 0 }, .wait)

/-- **Read a fresh batch** at the marker node (design (E)): adopt one event, or two (chain). -/
noncomputable def readAdopt (s : St V) (oc : ℕ) (fp : Option (List V)) : St V × Action D :=
  let H1 := s.hist ++ [(oth s.id, ((nextNew h ((phs G h s.hist).route s.id)
    ((phs G h s.hist).part s.id) s.a).getD 0))]
  let H2 := if nRead oc = 2 then
      H1 ++ [(oth s.id, ((nextNew h ((phs G h H1).route s.id) ((phs G h H1).part s.id) 0).getD 0))]
    else H1
  begin G h { s with rpar := pRead oc } H2 fp

/-- **Post a fresh batch** and adopt the event `e` (the chaser's stop, design (D)). -/
noncomputable def postNew (s : St V) (e : Fin 2 × ℕ) : St V × Action D :=
  begin G h { setBat s (1 + 2 * (s.bcnt % 2)) with
    bcnt := s.bcnt + 1, bcode := code s.hist.length } (s.hist ++ [e]) none

/-- **Post the chain event** `e` on the unread batch (D1): one signal becomes two (a batch
that already holds two is left as it is; that event always stops). -/
noncomputable def postChain (s : St V) (e : Fin 2 × ℕ) : St V × Action D :=
  let g := match s.bat with | some (_, g) => g | none => 0
  begin G h (setBat s (if g % 2 = 1 then g + 1 else g)) (s.hist ++ [e]) none

/-- **The cautious walk** (design (C), rule R). -/
noncomputable def walkAct (s : St V) (oc : ℕ) : St V × Action D :=
  let R := (phs G h s.hist).route s.id
  let Pt := (phs G h s.hist).part s.id
  match nextNew h R Pt s.a with
  | none =>
    if fresh s oc then readAdopt G h s oc none
    else ({ dropM1 s with mode := .tail }, .wait)
  | some j =>
    if s.stg = 0 then
      if s.off = 0 ∧ fresh s oc then readAdopt G h s oc none
      else if s.a + s.off < j then goto G { s with off := s.off + 1 } (R.getD (s.a + s.off + 1) h)
      else goto G { s with stg := 1 } (R.getD (j + 1) h)
    else if s.stg = 1 then
      goto G { setM2 s (code s.hist.length) with stg := 2, off := j - s.a } (R.getD j h)
    else if s.stg = 2 then
      if 0 < s.off then goto G { s with off := s.off - 1 } (R.getD (s.a + s.off - 1) h)
      else if fresh s oc then readAdopt G h s oc (some (seg h R s.a j))
      else if s.a = j then
        goto G { promote (dropM1 s) with a := j + 1, stg := 0, off := 0 } (R.getD (j + 1) h)
      else goto G { promote (dropM1 s) with stg := 3, off := 1 } (R.getD (s.a + 1) h)
    else
      if s.a + s.off < j then goto G { s with off := s.off + 1 } (R.getD (s.a + s.off + 1) h)
      else goto G { s with a := j + 1, stg := 0, off := 0 } (R.getD (j + 1) h)

/-- **A detour** along `dpath` and back: `atEnd` at the far end, `fin` on return. -/
noncomputable def detourAct (s : St V) (atEnd fin : St V → St V) : St V × Action D :=
  if s.stg = 0 then
    if s.off + 1 < s.dpath.length then
      goto G { s with off := s.off + 1 } (s.dpath.getD (s.off + 1) h)
    else goto G { atEnd s with stg := 1, off := s.off - 1 } (s.dpath.getD (s.off - 1) h)
  else if 0 < s.off then goto G { s with off := s.off - 1 } (s.dpath.getD (s.off - 1) h)
  else (fin s, .wait)

open Classical in
/-- **Before chasing** (D1/D2). -/
noncomputable def preChase (s : St V) (oc : ℕ) : St V × Action D :=
  match s.bat with
  | none => ({ s with mode := .chase, a := 0 }, .wait)
  | some (L1, _) =>
    if s.hist.getLast?.map Prod.fst = some s.id ∧ L1 = s.cur then
      if oT oc = s.bcode ∨ (L1 = h ∧ oS oc = 0) then
        postChain G h s (s.id, ((nextNew h ((phs G h s.hist).route (oth s.id))
          ((phs G h s.hist).part (oth s.id)) 0).getD 0))
      else ({ dropBat s with mode := .chase, a := 0 }, .wait)
    else if L1 = s.cur then ({ dropBat s with mode := .chase, a := 0 }, .wait)
    else
      let pth := ePath G h (phs G h s.hist).E s.cur L1
      ({ s with mode := .recyc, dpath := pth, stg := 0, off := 0 }, .wait)

/-- **To the end of the route** after the last new node. -/
noncomputable def tailAct (s : St V) (oc : ℕ) : St V × Action D :=
  if s.a + 1 < ((phs G h s.hist).route s.id).length then
    goto G { s with a := s.a + 1 } (((phs G h s.hist).route s.id).getD (s.a + 1) h)
  else preChase G h s oc

open Classical in
/-- **The chase** of the other route (design (D)). -/
noncomputable def chaseAct (s : St V) (oc : ℕ) : St V × Action D :=
  let R := (phs G h s.hist).route (oth s.id)
  let Pt := (phs G h s.hist).part (oth s.id)
  let mv : St V × Action D :=
    if s.a + 1 < R.length then goto G { s with a := s.a + 1 } (R.getD (s.a + 1) h) else (s, .wait)
  match nextNew h R Pt s.a with
  | some j =>
    if isCk h R Pt s.a ∧ (oT oc = code s.hist.length ∨ (s.hist = [] ∧ s.a = 0 ∧ oS oc = 0)) then
      postNew G h s (s.id, j)
    else mv
  | none => mv

/-- **The first action** at `h`: put the start token and marker `#1`, and read. -/
noncomputable def startAct (s : St V) (oc : ℕ) : St V × Action D :=
  if fresh s oc then readAdopt G h (setM1 (putS h s) (code 0)) oc none
  else ({ setM1 (putS h s) (code 0) with mode := .walk, a := 0, stg := 0, off := 0 }, .wait)

/-- **The plan of one action**, from the state and the other's tokens `oc` at the node. -/
noncomputable def plan (s : St V) (oc : ℕ) : St V × Action D :=
  match s.mode with
  | .start => startAct G h s oc
  | .walk => walkAct G h s oc
  | .fetch => detourAct G h s dropM2 (fun t => { t with mode := .walk, a := 0, stg := 0, off := 0 })
  | .tail => tailAct G h s oc
  | .recyc => detourAct G h s dropBat (fun t => { t with mode := .chase, a := 0 })
  | .chase => chaseAct G h s oc

/-- **One atomic action**: the new state, the new count of the node, the action. -/
noncomputable def actF (s : St V) (w : ℕ) : St V × ℕ × Action D :=
  ((plan G h s (w - own h s s.cur)).1,
    w - own h s s.cur + own h (plan G h s (w - own h s s.cur)).1 s.cur,
    (plan G h s (w - own h s s.cur)).2)

/-- The initial state of the agent `i`. -/
def initSt (i : Fin 2) : St V :=
  ⟨i, [], .start, h, 0, 0, 0, [], none, none, false, none, 0, 0, 1⟩

/-- **The protocol.** -/
noncomputable def proto : Protocol (St V) ℕ D where
  init k := initSt h ⟨k % 2, Nat.mod_lt _ (by norm_num)⟩
  board0 := 0
  act s v := actF G h s v.board

/-- The coding of the states. -/
noncomputable def enc : St V → ℕ :=
  Classical.choose (@Countable.exists_injective_nat (St V) St.countable)

/-- The decoding of the states. -/
noncomputable def dec : ℕ → St V :=
  haveI : Nonempty (St V) := ⟨initSt h 0⟩
  Function.invFun enc

omit [DecidableEq V] in
lemma dec_enc (s : St V) : dec h (enc s) = s := by
  have : Nonempty (St V) := ⟨initSt h 0⟩
  exact Function.leftInverse_invFun
    (Classical.choose_spec (@Countable.exists_injective_nat (St V) St.countable)) s

lemma proto_board0 : (proto (D := D) G h).board0 = 0 := rfl

lemma used_init (i : ℕ) : used ((proto (D := D) G h).init i) = 0 := rfl

omit [Fintype V] [DecidableEq V] in
lemma used_le (s : St V) : used s ≤ 42 := by
  unfold used tokAll
  rcases s.m1 with _ | ⟨_, c1⟩ <;> rcases s.m2 with _ | ⟨_, c2⟩ <;>
    rcases s.bat with _ | ⟨_, g⟩ <;> cases s.sput <;> simp <;> omega

/-- `used` is the sum of `own` over the nodes. -/
lemma used_eq_sum (s : St V) : used s = ∑ x, own h s x := by
  have hT : ∀ (o : Option (V × ℕ)) (cap : ℕ), tokAll o cap = ∑ x, tokAt o cap x := by
    intro o cap
    rcases o with _ | ⟨y, c⟩
    · simp [tokAll, tokAt]
    · simp [tokAll, tokAt]
  have hS : (if s.sput = true then 4 else 0) = ∑ x : V, (if s.sput = true ∧ x = h then 4 else 0) := by
    by_cases hs : s.sput = true
    · simp [hs]
    · simp [hs]
  unfold used own
  rw [hT s.m1, hT s.m2, hT s.bat, hS, Finset.mul_sum]
  simp only [Finset.sum_add_distrib]

/-- `t` has the node of `s` and the tokens of `s` away from it. -/
def Fr (s t : St V) : Prop := t.cur = s.cur ∧ ∀ x, x ≠ s.cur → own h t x = own h s x

lemma Fr.refl' {W : Type} [DecidableEq W] (h : W) (s : St W) : Fr h s s := ⟨rfl, fun _ _ => rfl⟩

lemma Fr.trans' {W : Type} [DecidableEq W] (h : W) {s t u : St W} (h1 : Fr h s t)
    (h2 : Fr h t u) : Fr h s u :=
  ⟨h2.1.trans h1.1, fun x hx => (h2.2 x (by rw [h1.1]; exact hx)).trans (h1.2 x hx)⟩

lemma Fr.congr' {W : Type} [DecidableEq W] (h : W) {s t u : St W} (h1 : Fr h s t)
    (hc : u.cur = t.cur) (h1' : u.m1 = t.m1)
    (h2' : u.m2 = t.m2) (h3' : u.sput = t.sput) (h4' : u.bat = t.bat) : Fr h s u := by
  refine ⟨hc.trans h1.1, fun x hx => ?_⟩
  rw [← h1.2 x hx]
  simp only [own, h1', h2', h3', h4']

lemma tokAt_off {W : Type} [DecidableEq W] {o : Option (W × ℕ)} {y : W}
    (ho : o = none ∨ o.map Prod.fst = some y)
    (cap c : ℕ) {x : W} (hx : x ≠ y) : tokAt (some (y, c)) cap x = tokAt o cap x := by
  rcases ho with ho | ho
  · subst ho; simp [tokAt, Ne.symm hx]
  · rcases o with _ | ⟨z, d⟩
    · simp at ho
    · simp only [Option.map_some, Option.some.injEq] at ho
      subst ho
      simp [tokAt, Ne.symm hx]

lemma tokAt_off0 {W : Type} [DecidableEq W] {o : Option (W × ℕ)} {y : W}
    (ho : o.map Prod.fst = some y)
    (cap : ℕ) {x : W} (hx : x ≠ y) : 0 = tokAt o cap x := by
  rcases o with _ | ⟨z, d⟩
  · simp at ho
  · simp only [Option.map_some, Option.some.injEq] at ho
    subst ho
    simp [tokAt, Ne.symm hx]

lemma fr_setM1 {W : Type} [DecidableEq W] (h : W) (s : St W) (c : ℕ) : Fr h s (setM1 s c) := by
  unfold setM1
  split_ifs with hs
  · refine ⟨rfl, fun x hx => ?_⟩
    simp only [own, tokAt_off hs 3 c hx]
  · exact Fr.refl' h s

lemma fr_setM2 {W : Type} [DecidableEq W] (h : W) (s : St W) (c : ℕ) : Fr h s (setM2 s c) := by
  unfold setM2
  split_ifs with hs
  · refine ⟨rfl, fun x hx => ?_⟩
    simp only [own, tokAt_off hs 3 c hx]
  · exact Fr.refl' h s

lemma fr_setBat {W : Type} [DecidableEq W] (h : W) (s : St W) (c : ℕ) : Fr h s (setBat s c) := by
  unfold setBat
  split_ifs with hs
  · refine ⟨rfl, fun x hx => ?_⟩
    simp only [own, tokAt_off hs 4 c hx]
  · exact Fr.refl' h s

lemma fr_dropM1 {W : Type} [DecidableEq W] (h : W) (s : St W) : Fr h s (dropM1 s) := by
  unfold dropM1
  split_ifs with hs
  · refine ⟨rfl, fun x hx => ?_⟩
    have := tokAt_off0 hs 3 hx
    simp only [own, tokAt] at this ⊢
    omega
  · exact Fr.refl' h s

lemma fr_dropM2 {W : Type} [DecidableEq W] (h : W) (s : St W) : Fr h s (dropM2 s) := by
  unfold dropM2
  split_ifs with hs
  · refine ⟨rfl, fun x hx => ?_⟩
    have := tokAt_off0 hs 3 hx
    simp only [own, tokAt] at this ⊢
    omega
  · exact Fr.refl' h s

lemma fr_dropBat {W : Type} [DecidableEq W] (h : W) (s : St W) : Fr h s (dropBat s) := by
  unfold dropBat
  split_ifs with hs
  · refine ⟨rfl, fun x hx => ?_⟩
    have := tokAt_off0 hs 4 hx
    simp only [own, tokAt] at this ⊢
    omega
  · exact Fr.refl' h s

lemma fr_putS {W : Type} [DecidableEq W] (h : W) (s : St W) : Fr h s (putS h s) := by
  unfold putS
  split_ifs with hs
  · refine ⟨rfl, fun x hx => ?_⟩
    have : x ≠ h := hs ▸ hx
    simp [own, this]
  · exact Fr.refl' h s

lemma fr_promote {W : Type} [DecidableEq W] (h : W) (s : St W) (hs : s.m1 = none) : ∀ x, own h
    (promote s) x = own h s x := by
  intro x
  simp only [promote, hs, ite_true, own, tokAt]
  rcases s.m2 with _ | ⟨y, c⟩ <;> simp

lemma fr_promote_dropM1 {W : Type} [DecidableEq W] (h : W) (s : St W) :
    Fr h s (promote (dropM1 s)) := by
  have h1 := fr_dropM1 h s
  unfold promote
  split_ifs with hs
  · refine ⟨h1.1, fun x hx => ?_⟩
    rw [← h1.2 x hx]
    simp only [own, hs, tokAt]
    rcases (dropM1 s).m2 with _ | ⟨y, c⟩ <;> simp
  · exact h1

/-- A result of an action: tokens unchanged away from the node of `s`, a move through a port of
`s.cur` to the recorded node, and no change of node without a move. -/
def Good (s : St V) (r : St V × Action D) : Prop :=
  (∀ x, x ≠ s.cur → own h r.1 x = own h s x) ∧
    (∀ p, r.2 = .go p → p.val < G.degree s.cur ∧ G.nbr s.cur p = r.1.cur) ∧
    ((∀ p, r.2 ≠ .go p) → r.1.cur = s.cur)

lemma good_wait {W : Type} [DecidableEq W] (G : PortGraph W D) (h : W) {s t : St W}
    (hf : Fr h s t) : Good G h s (t, .wait) :=
  ⟨hf.2, fun p hp => by simp at hp, fun _ => hf.1⟩

lemma good_stop {W : Type} [DecidableEq W] (G : PortGraph W D) (h : W) {s t : St W}
    (hf : Fr h s t) (l : List (Fin D)) : Good G h s (t, .stop l) :=
  ⟨hf.2, fun p hp => by simp at hp, fun _ => hf.1⟩

lemma good_goto {s t : St V} (hf : Fr h s t) (y : V) : Good G h s (goto G t y) := by
  unfold goto
  split
  · rename_i q hq
    refine ⟨hf.2, fun p hp => ?_, fun hp => absurd rfl (hp q)⟩
    simp only [Action.go.injEq] at hp
    subst hp
    rw [← hf.1]
    exact portTo_spec hq
  · exact good_wait G h hf

lemma good_begin {s t : St V} (hf : Fr h s t) (H' : List (Fin 2 × ℕ)) (fp : Option (List V)) :
    Good G h s (begin G h t H' fp) := by
  have h0 : Fr h s { t with hist := H' } := Fr.congr' h hf rfl rfl rfl rfl rfl
  have h1 := Fr.trans' h h0 (fr_setM1 h { t with hist := H' } (code H'.length))
  unfold begin
  split_ifs
  · apply good_stop
    exact h0
  · rcases fp with _ | p
    · apply good_wait
      exact Fr.congr' h h1 rfl rfl rfl rfl rfl
    · apply good_wait
      exact Fr.congr' h h1 rfl rfl rfl rfl rfl

lemma good_readAdopt {s t : St V} (hf : Fr h s t) (oc : ℕ) (fp : Option (List V)) :
    Good G h s (readAdopt G h t oc fp) := by
  unfold readAdopt
  apply good_begin
  exact Fr.congr' h hf rfl rfl rfl rfl rfl

lemma good_postNew (s : St V) (e : Fin 2 × ℕ) : Good G h s (postNew G h s e) := by
  unfold postNew
  apply good_begin
  exact Fr.congr' h (fr_setBat h s (1 + 2 * (s.bcnt % 2))) rfl rfl rfl rfl rfl

lemma good_postChain (s : St V) (e : Fin 2 × ℕ) : Good G h s (postChain G h s e) := by
  unfold postChain
  apply good_begin
  exact fr_setBat h s _

lemma good_detourAct (s : St V) (atEnd fin : St V → St V) (ha : Fr h s (atEnd s))
    (hfin : Fr h s (fin s)) : Good G h s (detourAct G h s atEnd fin) := by
  have r := Fr.refl' h s
  unfold detourAct
  split_ifs
  · apply good_goto
    exact Fr.congr' h r rfl rfl rfl rfl rfl
  · apply good_goto
    exact Fr.congr' h ha rfl rfl rfl rfl rfl
  · apply good_goto
    exact Fr.congr' h r rfl rfl rfl rfl rfl
  · apply good_wait
    exact hfin

lemma good_walkAct (s : St V) (oc : ℕ) : Good G h s (walkAct G h s oc) := by
  have r := Fr.refl' h s
  have hm2 := fr_setM2 h s (code s.hist.length)
  have hpd := fr_promote_dropM1 h s
  have hd1 := fr_dropM1 h s
  unfold walkAct
  dsimp only
  split
  · split_ifs
    · exact good_readAdopt G h r oc none
    · apply good_wait
      exact Fr.congr' h hd1 rfl rfl rfl rfl rfl
  · split_ifs
    all_goals first
      | with_reducible exact good_readAdopt G h r oc _
      | (with_reducible apply good_goto; exact Fr.congr' h r rfl rfl rfl rfl rfl)
      | (with_reducible apply good_goto; exact Fr.congr' h hm2 rfl rfl rfl rfl rfl)
      | (with_reducible apply good_goto; exact Fr.congr' h hpd rfl rfl rfl rfl rfl)

lemma good_preChase (s : St V) (oc : ℕ) : Good G h s (preChase G h s oc) := by
  have r := Fr.refl' h s
  have hdb := fr_dropBat h s
  unfold preChase
  split
  · apply good_wait
    exact Fr.congr' h r rfl rfl rfl rfl rfl
  · split_ifs
    all_goals first
      | with_reducible exact good_postChain G h s _
      | (with_reducible apply good_wait; exact Fr.congr' h hdb rfl rfl rfl rfl rfl)
      | (with_reducible apply good_wait; exact Fr.congr' h r rfl rfl rfl rfl rfl)

lemma good_tailAct (s : St V) (oc : ℕ) : Good G h s (tailAct G h s oc) := by
  unfold tailAct
  split_ifs
  · apply good_goto
    exact Fr.congr' h (Fr.refl' h s) rfl rfl rfl rfl rfl
  · exact good_preChase G h s oc

lemma good_chaseAct (s : St V) (oc : ℕ) : Good G h s (chaseAct G h s oc) := by
  have r := Fr.refl' h s
  unfold chaseAct
  dsimp only
  split
  all_goals split_ifs
  all_goals first
    | with_reducible exact good_postNew G h s _
    | (with_reducible apply good_goto; exact Fr.congr' h r rfl rfl rfl rfl rfl)
    | with_reducible exact good_wait G h r

lemma good_startAct (s : St V) (oc : ℕ) : Good G h s (startAct G h s oc) := by
  have hf := Fr.trans' h (fr_putS h s) (fr_setM1 h (putS h s) (code 0))
  unfold startAct
  split_ifs
  · exact good_readAdopt G h hf oc none
  · apply good_wait
    exact Fr.congr' h hf rfl rfl rfl rfl rfl

lemma good_plan (s : St V) (oc : ℕ) : Good G h s (plan G h s oc) := by
  have r := Fr.refl' h s
  unfold plan
  split
  · exact good_startAct G h s oc
  · exact good_walkAct G h s oc
  · apply good_detourAct
    · exact fr_dropM2 h s
    · exact Fr.congr' h r rfl rfl rfl rfl rfl
  · exact good_tailAct G h s oc
  · apply good_detourAct
    · exact fr_dropBat h s
    · exact Fr.congr' h r rfl rfl rfl rfl rfl
  · exact good_chaseAct G h s oc

/-- **An action changes the agent's tokens only at its node.** -/
lemma own_plan_off (s : St V) (oc : ℕ) {x : V} (hx : x ≠ s.cur) :
    own h (plan G h s oc).1 x = own h s x :=
  (good_plan G h s oc).1 x hx

/-- A move goes through an existing port to the node the new state records. -/
lemma plan_go (s : St V) (oc : ℕ) {p : Fin D} (hp : (plan G h s oc).2 = .go p) :
    p.val < G.degree s.cur ∧ G.nbr s.cur p = (plan G h s oc).1.cur :=
  (good_plan G h s oc).2.1 p hp

/-- Without a move the node of the state does not change. -/
lemma plan_cur (s : St V) (oc : ℕ) (hp : ∀ p, (plan G h s oc).2 ≠ .go p) :
    (plan G h s oc).1.cur = s.cur :=
  (good_plan G h s oc).2.2 hp

end Proto

end MobilityMatters.Papers.BlackHoleTokensMapProto
