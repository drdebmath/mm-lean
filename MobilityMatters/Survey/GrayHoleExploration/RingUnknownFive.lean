module

public import MobilityMatters.Survey.GrayHoleExploration.RingCoords
public import Mathlib.Data.Nat.Pairing

@[expose] public section

/-!
# Five agents explore a ring of unknown size: the protocol and its proof (hub tasks #6265, #6268)

The part that the two rows with `n` unknown share.  The rule of the protocol asks only which other
agents are at the node and in which states.  `Rows/RingF2fUnknownUpper.lean` (#6265) answers this by
messages between agents that meet, `Rows/RingWhiteboardsUnknownUpper.lean` (#6268) by the entries on the
board of the node.  The proof is the one of #6265, stated here for a run cut into steps (`Sys`, `Ctx`).

With boards a step has two rounds, so an agent on the hole can be destroyed in the first round while
another agent enters the hole safely in the second.  `Sys` therefore has two events, `ActS` (agents on
the hole are destroyed) and `ActE` (agents that enter it are destroyed).  With messages the two agree.

## Table: source → Lean name → status

| Source | Lean name | Status |
|---|---|---|
| a run cut into steps, and the laws the proof uses | `Sys`, `Ctx` | DEFINED |
| first run: the tight chain ([Bhattacharya2026GrayHole] Figure 11, Table 2) | `rule`, `period` | DEFINED, PROVED |
| missed meetings of the first run (Lemmas 9, 10, 11) | `miss_b`, `miss_c`, `lost_c` | PROVED (for this protocol) |
| second run (in place of Lemma 12) | `R`, `r_step`, `second_run` | DEFINED, PROVED |
| every run with these laws explores the ring | `explores` | PROVED |
| Algorithm 6 as printed | none | NOT STATED (it uses that the agents recognise the home) |

No survey row is stated in this file.

## The protocol

1. **First run.**  Agents 3 and 4 wait at the home.  Agents 0, 1, 2 (`A`, `B`, `C` in the source) form the
   tight chain.  In period `p` they start on `p, p, p + 1`; agent 0 goes to `p + 1`, agent 2 goes on to
   `p + 2`, agent 0 comes back to `p`, and agents 0 and 1 go to `p + 1` together.
2. **Agent 0 misses a partner.**  It stands still.  It is on the hole, so nobody counts on it again.
3. **Agent 1 misses agent 0.**  The hole is `p + 1`.  Agent 1 walks back to the home and counts its moves,
   which gives the clockwise distance `g` of the hole.  The second run starts.
4. **Agent 2 misses agent 0.**  The hole is one or two steps behind.  Agent 2 walks on to the home and
   learns `n` there.  Agents 2 and 3 take one candidate each.  If the home is one step behind, agent 2
   knows `n` already, the hole is two steps behind, and its tour starts at once.
5. **Second run**, counterclockwise, with `g` known.  Agent 3 stays at the home as its marker, agent 4 is
   the front and agent 1 the courier.  Period `a` starts with agents 1 and 4 together at distance `a`.  In
   the same step agent 4 goes to `a + 1` and agent 1 leaves for the home.  Agent 1 shows itself to
   agent 3 and goes to `a + 1`.
   * Agent 1 misses agent 4: the hole is at distance `a`, so `n = g + a`.
   * Agent 4 misses agent 1: the hole is behind agent 4.  It walks on to agent 3 and learns `n`.
   * Agent 3 misses agent 1: it waits `g + a + 5` steps and then starts the tour for `n = g + a`, whether
     or not agent 4 has come.  If agent 4 has not come, both are destroyed and the hole is at distance
     `a`.  If it has come, agent 4 explores by the case before.
6. **Tour.**  An agent that knows `n` and the hole goes back and forth on the other `n - 1` nodes.
-/

namespace MobilityMatters.Survey.GrayHoleExploration.RingUnknownFive

open MobilityMatters.Survey.GrayHoleExploration.RingCoords

set_option linter.unusedSectionVars false

/-! ## The protocol -/

/-- The states of the agents. -/
inductive Q where
  /-- the first round of agent `i ≤ 2` -/
  | pre (i : ℕ)
  /-- agent 0 after a missed meeting -/
  | halt
  /-- agents 0, 1, 2 in round `r` of period `p` of the chain; agent 2 keeps the size (0: unknown) -/
  | cA (p r : ℕ)
  | cB (p r : ℕ)
  | cC (p r nn : ℕ)
  /-- agent 1 on its way back to the home after `s` moves -/
  | back (s : ℕ)
  /-- agent 2 on its way on to the home, at coordinate `c`, after `s` moves -/
  | fwd (c s nn : ℕ)
  /-- agents 3 and 4 at the home -/
  | wait (i : ℕ)
  /-- the courier in round `r` of period `a` of the second run -/
  | cr (g a r : ℕ)
  /-- the front agent in round `r` of period `a` -/
  | fr (g a r : ℕ)
  /-- the front agent on its way on to the home, at counterclockwise coordinate `c` -/
  | frw (g c : ℕ)
  /-- the marker in round `r` of period `b` -/
  | mk (g b r : ℕ)
  /-- the marker after a missed visit, with `d` rounds left -/
  | mkw (g b d : ℕ)
  /-- step `m` of the tour for the size `N` -/
  | tour (N m : ℕ)

/-- Four numbers as one. -/
def tup (k x y z : ℕ) : ℕ := Nat.pair k (Nat.pair x (Nat.pair y z))

/-- The state as a number. -/
def enc : Q → ℕ
  | .pre i => tup 0 i 0 0
  | .halt => tup 1 0 0 0
  | .cA p r => tup 2 p r 0
  | .cB p r => tup 3 p r 0
  | .cC p r nn => tup 4 p r nn
  | .back s => tup 5 s 0 0
  | .fwd c s nn => tup 6 c s nn
  | .wait i => tup 7 i 0 0
  | .cr g a r => tup 8 g a r
  | .fr g a r => tup 9 g a r
  | .frw g c => tup 10 g c 0
  | .mk g b r => tup 11 g b r
  | .mkw g b d => tup 12 g b d
  | .tour N m => tup 13 N m 0

/-- The state with the tag `k`. -/
def ofTag (k x y z : ℕ) : Q :=
  if k = 0 then .pre x else if k = 1 then .halt else if k = 2 then .cA x y else
  if k = 3 then .cB x y else if k = 4 then .cC x y z else if k = 5 then .back x else
  if k = 6 then .fwd x y z else if k = 7 then .wait x else if k = 8 then .cr x y z else
  if k = 9 then .fr x y z else if k = 10 then .frw x y else if k = 11 then .mk x y z else
  if k = 12 then .mkw x y z else .tour x y

/-- The state of a number. -/
def dec (s : ℕ) : Q :=
  ofTag s.unpair.1 s.unpair.2.unpair.1 s.unpair.2.unpair.2.unpair.1 s.unpair.2.unpair.2.unpair.2

/-- Decoding the encoding of a state returns the state: `dec` and `enc` are inverse, so every `Q` value is recovered from its number. -/
theorem dec_enc (q : Q) : dec (enc q) = q := by
  cases q <;> simp [enc, dec, tup, ofTag, Nat.unpair_pair]

/-- The data of agent 2 on its way to the home. -/
def isF : Option Q → Option (ℕ × ℕ × ℕ)
  | some (.fwd c s nn) => some (c, s, nn)
  | _ => none

/-- The data of agent 1 on its way to the home. -/
def isB : Option Q → Option ℕ
  | some (.back s) => some s
  | _ => none

/-- A waiting agent. -/
def isW : Option Q → Bool
  | some (.wait _) => true
  | _ => false

/-- The size: `nn` if it is known, the coordinate `c` of the home otherwise. -/
def size (c nn : ℕ) : ℕ := if nn = 0 then c else nn

/-- Agent 2 learns the size when it meets agent 3 for the first time. -/
def upd (c nn : ℕ) (o : Option Q) : ℕ := if nn = 0 ∧ o.isSome = true then c else nn

/-- The next round of the second run: period `a` has `2a + 1` rounds. -/
def nx (a r : ℕ) : ℕ × ℕ := if 2 * a ≤ r then (a + 1, 0) else (a, r + 1)

/-- The rule of the protocol: `L j` is the state of agent `j` if it is at the node. -/
def rule : Q → (ℕ → Option Q) → Q × Option ℕ
  | .pre i, _ =>
    if i = 0 then (.cA 0 0, none) else if i = 1 then (.cB 0 0, none) else (.cC 0 0 0, some 0)
  | .halt, _ => (.halt, none)
  | .cA p r, L =>
    if r = 0 then (.cA p 1, some 0)
    else if r = 1 then (if (L 2).isSome = true then (.cA p 2, none) else (.halt, none))
    else if r = 2 then (.cA p 3, some 1)
    else if (L 1).isSome = true then (.cA (p + 1) 0, some 0) else (.halt, none)
  | .cB p r, L =>
    if r ≤ 2 then (.cB p (r + 1), none)
    else if (L 0).isSome = true then (.cB (p + 1) 0, some 0) else (.back 0, none)
  | .cC p r nn, L =>
    if r = 0 then (.cC p 1 (upd (p + 1) nn (L 3)), none)
    else if r = 1 then
      (if (L 0).isSome = true then (.cC p 2 (upd (p + 1) nn (L 3)), some 0)
      else if upd (p + 1) nn (L 3) ≠ 0 ∧ (p + 1) % upd (p + 1) nn (L 3) = 1 then
        (.tour (upd (p + 1) nn (L 3)) (upd (p + 1) nn (L 3) - 3), none)
      else (.fwd (p + 1) 0 (upd (p + 1) nn (L 3)), none))
    else if r = 2 then (.cC p 3 (upd (p + 2) nn (L 3)), none)
    else (.cC (p + 1) 0 (upd (p + 2) nn (L 3)), none)
  | .back s, L => if isW (L 3) = true then (.cr (s + 1) 0 0, none) else (.back (s + 1), some 1)
  | .fwd c s nn, L =>
    if isW (L 3) = true then (.tour (size c nn) (size c nn - s - 2), none)
    else (.fwd (c + 1) (s + 1) nn, some 0)
  | .wait i, L =>
    if i = 3 then
      (match isF (L 2) with
      | some (c, s, nn) => (.tour (size c nn) (size c nn - s - 3), none)
      | none => match isB (L 1) with
        | some s => (.mk (s + 1) 0 0, none)
        | none => (.wait i, none))
    else match isB (L 1) with
      | some s => (.fr (s + 1) 0 0, none)
      | none => (.wait i, none)
  | .cr g a r, L =>
    if r = 0 ∧ 0 < a ∧ (L 4).isSome = false then (.tour (g + a) (g + a - 2), some 0)
    else (.cr g (nx a r).1 (nx a r).2, if r < a then some 0 else some 1)
  | .fr g a r, L =>
    if (L 3).isSome = true ∧ 0 < (if r = 0 then a else a + 1) then
      (.tour (if r = 0 then a else a + 1) (g - 1), none)
    else if r = 0 ∧ 0 < a ∧ (L 1).isSome = false then (.frw g a, none)
    else (.fr g (nx a r).1 (nx a r).2, if r = 0 then some 1 else none)
  | .frw g c, L =>
    if (L 3).isSome = true then (.tour c (g - 1), none) else (.frw g (c + 1), some 1)
  | .mk g b r, L =>
    if r = b ∧ (L 1).isSome = false then (.mkw g b (g + b + 5), none)
    else (.mk g (nx b r).1 (nx b r).2, none)
  | .mkw g b d, _ => if d = 0 then (.tour (g + b) (g - 1), none) else (.mkw g b (d - 1), none)
  | .tour N m, _ => (.tour N ((m + 1) % (2 * (N - 2))), if m < N - 2 then some 1 else some 0)

/-! ## Runs, seen from the agents -/

/-- A run of five agents on a ring with `n` nodes, cut into steps.  A step is one round if the agents
exchange messages (`Rows/RingF2fUnknownUpper.lean`) and two rounds if they use the boards
(`Rows/RingWhiteboardsUnknownUpper.lean`). -/
structure Sys (n : ℕ) where
  /-- the hole -/
  g : Fin n
  /-- the node, the life and the state of an agent at the start of a step -/
  pos : ℕ → Fin 5 → Fin n
  alive : ℕ → Fin 5 → Prop
  st : ℕ → Fin 5 → Q
  /-- the agent carries out its action of the step -/
  Up : ℕ → Fin 5 → Prop
  /-- the hole destroys the agents that enter it in the step -/
  ActE : ℕ → Prop
  /-- the hole destroys the agents that are on it before they act -/
  ActS : ℕ → Prop
  act_mono : ∀ {t}, ActE t → ActS t
  up_alive : ∀ {t i}, Up t i → alive t i
  up_prev : ∀ {t i}, alive (t + 1) i → Up t i

open Classical in
/-- The state of agent `j`, if it is another acting agent at the node of agent `i`. -/
noncomputable def Sys.see {n : ℕ} (E : Sys n) (t : ℕ) (i : Fin 5) (j : ℕ) : Option Q :=
  if h : ∃ a : Fin 5, a.val = j ∧ a ≠ i ∧ E.Up t a ∧ E.pos t a = E.pos t i then
    some (E.st t h.choose) else none

/-- A step of the move `a` leads from the coordinate `z` to the coordinate `z'`. -/
def Leads (a : Option ℕ) (z z' : ℕ) : Prop :=
  (a = none ∧ z' = z) ∨ (a = some 0 ∧ z' = z + 1) ∨ (a = some 1 ∧ z = z' + 1)

section Run

variable {n : ℕ} [NeZero n] {E : Sys n} {H : ℕ}

/-- At the start of step `t` agent `i` is alive at `nd H z` in the state `q`. -/
def At (E : Sys n) (H t : ℕ) (i : Fin 5) (q : Q) (z : ℕ) : Prop :=
  E.alive t i ∧ E.st t i = q ∧ E.pos t i = nd H z

/-- The hole is `z` steps clockwise from the home. -/
def G (E : Sys n) (H z : ℕ) : Prop := (nd H z : Fin n) = E.g

/-- The run follows the rule of the protocol from the home `nd H 0`. -/
structure Ctx (E : Sys n) (H : ℕ) : Prop where
  hn : 3 ≤ n
  start : ∀ i : Fin 5, At E H 0 i (if i.val ≤ 2 then .pre i.val else .wait i.val) 0
  safe : (nd H 0 : Fin n) ≠ E.g
  /-- an alive agent acts unless it is at the active hole -/
  up_or : ∀ {t i}, E.alive t i → E.Up t i ∨ (¬ E.Up t i ∧ E.ActS t ∧ E.pos t i = E.g)
  /-- at an active hole no agent acts -/
  not_act : ∀ {t i}, E.Up t i → E.pos t i = E.g → ¬ E.ActS t
  /-- an agent that is alive at the hole did not enter it while it was active -/
  not_act_prev : ∀ {t i}, E.alive (t + 1) i → E.pos (t + 1) i = E.g → ¬ E.ActE t
  /-- one step of an acting agent -/
  step : ∀ {t i q q' a z z'}, At E H t i q z → E.Up t i → rule q (E.see t i) = (q', a) →
    Leads a z z' → At E H (t + 1) i q' z' ∨ (¬ E.Up (t + 1) i ∧ E.ActE t ∧ G E H z')

/-- An acting agent is alive: from `E.Up t i` the `up_alive` field of `Sys` gives `E.alive t i` at the same step `t`. -/
theorem Sys.Up.alive {t : ℕ} {i : Fin 5} (h : E.Up t i) : E.alive t i := E.up_alive h

/-- Being alive at the next step forces acting in the previous one: from `E.alive (t + 1) i` the `up_prev` field of `Sys` gives `E.Up t i`. -/
theorem up_prev {t : ℕ} {i : Fin 5} (h : E.alive (t + 1) i) : E.Up t i := E.up_prev h

/-- Not acting is monotone in time: if agent `i` does not act at step `s` and `s ≤ t`, then it does not act at any later step `t` either, since acting at `t` would, by `up_prev`, force acting at `s`. -/
theorem dn_mono {s t : ℕ} {i : Fin 5} (hs : ¬ E.Up s i) (hst : s ≤ t) : ¬ E.Up t i := by
  induction hst with
  | refl => exact hs
  | step _ ih => exact fun h => ih (up_prev h.alive)

/-- An alive agent acts unless it is at the active hole. -/
theorem At.up_or (C : Ctx E H) {t : ℕ} {i : Fin 5} {q : Q} {z : ℕ} (h : At E H t i q z) :
    E.Up t i ∨ (¬ E.Up t i ∧ E.ActS t ∧ G E H z) :=
  (C.up_or h.1).imp_right fun hh => ⟨hh.1, hh.2.1, h.2.2.symm.trans hh.2.2⟩

/-- An agent at coordinate `z` with `h : At E H t i q z` acts at step `t` when the hole is not there, i.e. `¬ G E H z`. The hypothesis rules out the only alternative in `At.up_or`, an inactive agent standing on the active hole. -/
theorem At.up (C : Ctx E H) {t : ℕ} {i : Fin 5} {q : Q} {z : ℕ} (h : At E H t i q z)
    (hz : ¬ G E H z) : E.Up t i :=
  (h.up_or C).resolve_right fun hh => hz hh.2.2

/-- At an active hole no agent acts. -/
theorem At.not_act (C : Ctx E H) {t : ℕ} {i : Fin 5} {q : Q} {z : ℕ} (h : At E H t i q z)
    (hu : E.Up t i) (hz : G E H z) : ¬ E.ActS t := C.not_act hu (h.2.2.trans hz)

/-- An agent that is alive at the hole did not enter it while it was active. -/
theorem At.not_act_prev (C : Ctx E H) {t : ℕ} {i : Fin 5} {q : Q} {z : ℕ}
    (h : At E H (t + 1) i q z) (hz : G E H z) : ¬ E.ActE t := C.not_act_prev h.1 (h.2.2.trans hz)

/-- Agent `i` sees agent `j` when `j ≠ i`, `j` acts at step `t` (`hu : E.Up t j`) and both are at the same node (`hp : E.pos t j = E.pos t i`); then `E.see t i j.val` is `some (E.st t j)`, the state of `j`. -/
theorem see_some {t : ℕ} {i j : Fin 5} (hji : j ≠ i) (hu : E.Up t j)
    (hp : E.pos t j = E.pos t i) : E.see t i j.val = some (E.st t j) := by
  have h : ∃ a : Fin 5, a.val = j.val ∧ a ≠ i ∧ E.Up t a ∧ E.pos t a = E.pos t i :=
    ⟨j, rfl, hji, hu, hp⟩
  have e : h.choose = j := Fin.ext h.choose_spec.1
  unfold Sys.see
  rw [dite_eq_left h, e]

/-- Agent `i` sees nothing under index `j` when no agent `a` with `a.val = j` satisfies all of `a ≠ i`, `E.Up t a` and `E.pos t a = E.pos t i`. The hypothesis `h` excludes each such `a`, so `E.see t i j` is `none`. -/
theorem see_none {t : ℕ} {i : Fin 5} {j : ℕ}
    (h : ∀ a : Fin 5, a.val = j → a ≠ i → E.Up t a → E.pos t a ≠ E.pos t i) :
    E.see t i j = none := by
  unfold Sys.see
  exact dite_eq_right fun ⟨a, h1, h2, h3, h4⟩ => h a h1 h2 h3 h4

/-- The `Ctx`-version of `see_some`: under `j ≠ i`, `E.Up t j` and `E.pos t j = E.pos t i`, agent `i` sees agent `j`'s state, `E.see t i j.val = some (E.st t j)`. The context `C` is unused. -/
theorem seen_some (_C : Ctx E H) {t : ℕ} {i j : Fin 5} (hji : j ≠ i) (hu : E.Up t j)
    (hp : E.pos t j = E.pos t i) : E.see t i j.val = some (E.st t j) := see_some hji hu hp

/-- The `Ctx`-version of `see_none`: if `E.Up t j` does not put `j` at agent `i`'s node (`E.pos t j ≠ E.pos t i`), then `E.see t i j.val` is `none`. The context `C` is unused. -/
theorem seen_none (_C : Ctx E H) {t : ℕ} {i j : Fin 5}
    (h : E.Up t j → E.pos t j ≠ E.pos t i) : E.see t i j.val = none :=
  see_none fun a h1 _ h3 => by
    obtain rfl : a = j := Fin.ext h1
    exact h h3

/-- An acting agent that stays is alive after the round. -/
theorem stepS (C : Ctx E H) {t : ℕ} {i : Fin 5} {q q' : Q} {z : ℕ}
    (h : At E H t i q z) (hu : E.Up t i)
    (hr : rule q ((E.see t i)) = (q', none)) : At E H (t + 1) i q' z :=
  (C.step h hu hr (.inl ⟨rfl, rfl⟩)).resolve_right fun hh => h.not_act C hu hh.2.2 (E.act_mono hh.2.1)

/-- A forward step of an acting agent: from `h : At E H t i q z`, `hu : E.Up t i` and `hr : rule q (E.see t i) = (q', some 0)`, agent `i` is at coordinate `z + 1` in state `q'` at step `t + 1`, unless the hole destroys it on entering (`¬ E.Up (t + 1) i ∧ E.ActE t ∧ G E H (z + 1)`). -/
theorem stepF (C : Ctx E H) {t : ℕ} {i : Fin 5} {q q' : Q} {z : ℕ}
    (h : At E H t i q z) (hu : E.Up t i)
    (hr : rule q ((E.see t i)) = (q', some 0)) :
    At E H (t + 1) i q' (z + 1) ∨ (¬ E.Up (t + 1) i ∧ E.ActE t ∧ G E H (z + 1)) :=
  C.step h hu hr (.inr (.inl ⟨rfl, rfl⟩))

/-- A backward step of an acting agent: from `h : At E H t i q z`, `hu : E.Up t i`, `hz : z = z' + 1` and `hr : rule q (E.see t i) = (q', some 1)`, agent `i` is at coordinate `z'` in state `q'` at step `t + 1`, unless the hole destroys it on entering (`¬ E.Up (t + 1) i ∧ E.ActE t ∧ G E H z'`). -/
theorem stepB (C : Ctx E H) {t : ℕ} {i : Fin 5} {q q' : Q} {z z' : ℕ}
    (h : At E H t i q z) (hu : E.Up t i) (hz : z = z' + 1)
    (hr : rule q ((E.see t i)) = (q', some 1)) :
    At E H (t + 1) i q' z' ∨ (¬ E.Up (t + 1) i ∧ E.ActE t ∧ G E H z') := by
  subst hz
  exact C.step h hu hr (.inr (.inr ⟨rfl, rfl⟩))

/-- `At` depends on the coordinate `z` only through the node `nd H z`: if `h : At E H t i q z` and `(nd H z : Fin n) = nd H z'`, then the same holds with `z'` in place of `z`. -/
theorem At.congr {t z z' : ℕ} {i : Fin 5} {q : Q} (h : At E H t i q z)
    (hz : (nd H z : Fin n) = nd H z') : At E H t i q z' := ⟨h.1, h.2.1, h.2.2.trans hz⟩

/-! ### The other agents at a node -/

/-- Agent `i` meets agent `j`. -/
theorem meet (C : Ctx E H) {t z z' : ℕ} {i j : Fin 5} {q q' : Q} (hi : At E H t i q z)
    (hj : At E H t j q' z') (hji : j ≠ i) (hu : E.Up t j)
    (hz : (nd H z' : Fin n) = nd H z) : (E.see t i) j.val = some q' := by
  rw [seen_some C hji hu (by rw [hi.2.2, hj.2.2, hz]), hj.2.1]

/-- Agent `i` does not see agent `j` at another node. -/
theorem apart (C : Ctx E H) {t z z' : ℕ} {i j : Fin 5} {q q' : Q} (hi : At E H t i q z)
    (hj : At E H t j q' z') (hz : (nd H z' : Fin n) ≠ nd H z) :
    (E.see t i) j.val = none :=
  seen_none C fun _ => by rw [hi.2.2, hj.2.2]; exact hz

/-- If agent `j` does not act at step `t` (`h : ¬ E.Up t j`), then agent `i` sees nothing under index `j.val`: `(E.see t i) j.val = none`. The context `C` supplies the seeing laws. -/
theorem gone (C : Ctx E H) {t : ℕ} {i j : Fin 5} (h : ¬ E.Up t j) :
    (E.see t i) j.val = none := seen_none C fun hu => absurd hu h

/-! ### Coordinates -/

/-- Coordinates `a` and `b` that are distinct and each lies within one ring length `n` of the other (`h1 : a < b + n`, `h2 : b < a + n`) give distinct nodes: `(nd H a : Fin n) ≠ nd H b`, since equality of the nodes with `a ≤ b` and `b < a + n` would force `a = b`. -/
theorem nd_ne {a b : ℕ} (h : a ≠ b) (h1 : a < b + n) (h2 : b < a + n) :
    (nd H a : Fin n) ≠ nd H b := by
  intro he
  rcases Nat.le_total a b with hab | hab
  · exact h (nd_inj he hab h2)
  · exact h (nd_inj he.symm hab h1).symm

/-- If `hg : G E H a`, i.e. `nd H a` is the hole `E.g`, and `b ≠ a` with `b < a + n` and `a < b + n`, then `¬ G E H b`: the node `nd H b` is distinct from `nd H a` by `nd_ne`, so it is not the hole. -/
theorem G.ne {a b : ℕ} (hg : G E H a) (h : b ≠ a) (h1 : b < a + n) (h2 : a < b + n) :
    ¬ G E H b := by
  unfold G at *
  rw [← hg]
  exact nd_ne h h1 h2

/-- The hole is periodic in its coordinate: if `hg : G E H a`, then `G E H (a + n)`, since `nd H (a + n) = nd H a` by `nd_add_n`. -/
theorem G.add {a : ℕ} (hg : G E H a) : G E H (a + n) := (nd_add_n H a).trans hg

/-- Adding a whole number `j` of ring lengths to a coordinate does not change its node: `(nd H (z + n * j) : Fin n) = nd H z`. -/
theorem nd_mul (z j : ℕ) : (nd H (z + n * j) : Fin n) = nd H z := by
  apply Fin.ext
  show (H + (z + n * j)) % n = (H + z) % n
  rw [← Nat.add_assoc, Nat.add_mul_mod_self_left]

/-! ### The tour -/

/-- Every safe node is visited again and again. -/
def Explored (E : Sys n) : Prop :=
  ∀ y, y ≠ E.g → ∀ T, ∃ t', T ≤ t' ∧ ∃ i, E.alive t' i ∧ E.pos t' i = y

/-- The coordinate of the tour in its step `m`, for the hole `δ`. -/
def tz (n δ m : ℕ) : ℕ := if m ≤ n - 2 then δ + n - 1 - m else δ + n - 1 - (2 * (n - 2) - m)

/-- An agent in the tour keeps touring: if the hole is at coordinate `δ` (`hg : G E H δ`), the starting step `m0` is within one tour (`hm0 : m0 < 2 * (n - 2)`), and agent `i` is at step `t` in state `.tour n m0` at coordinate `tz n δ m0` (`h`), then for every `s` it is at step `t + s` in state `.tour n ((m0 + s) % (2 * (n - 2)))` at coordinate `tz n δ ((m0 + s) % (2 * (n - 2)))`. -/
theorem tour_run (C : Ctx E H) {δ t m0 : ℕ} {i : Fin 5} (hg : G E H δ)
    (hm0 : m0 < 2 * (n - 2)) (h : At E H t i (.tour n m0) (tz n δ m0)) :
    ∀ s, At E H (t + s) i (.tour n ((m0 + s) % (2 * (n - 2))))
      (tz n δ ((m0 + s) % (2 * (n - 2)))) := by
  have hn := C.hn
  have hsafe : ∀ z, δ < z → z < δ + n → ¬ G E H z := fun z h1 h2 =>
    hg.ne (by omega) (by omega) (by omega)
  intro s
  induction s with
  | zero =>
    simp only [Nat.add_zero, Nat.mod_eq_of_lt hm0]
    exact h
  | succ s ih =>
    have hlt := Nat.mod_lt (m0 + s) (show 0 < 2 * (n - 2) by omega)
    have hnext : (m0 + (s + 1)) % (2 * (n - 2)) =
        ((m0 + s) % (2 * (n - 2)) + 1) % (2 * (n - 2)) := by
      rw [Nat.mod_add_mod, Nat.add_assoc]
    rw [hnext]
    obtain ⟨m, hm'⟩ : ∃ m, (m0 + s) % (2 * (n - 2)) = m := ⟨_, rfl⟩
    rw [hm'] at ih hlt ⊢
    clear hnext hm'
    by_cases hm : m < n - 2
    · have h1 : (m + 1) % (2 * (n - 2)) = m + 1 := Nat.mod_eq_of_lt (by omega)
      have hz : tz n δ m = tz n δ (m + 1) + 1 := by unfold tz; split_ifs <;> omega
      have hb : δ < tz n δ (m + 1) ∧ tz n δ (m + 1) + 1 < δ + n := by
        unfold tz; split_ifs <;> omega
      have := stepB C (q' := .tour n ((m + 1) % (2 * (n - 2)))) ih
        (ih.up C (hsafe _ (by omega) (by omega))) hz
        (by simp only [rule]; rw [ite_eq_left hm])
      rw [h1] at this ⊢
      exact this.resolve_right fun hh => hsafe _ (by omega) (by omega) hh.2.2
    · have hz : tz n δ ((m + 1) % (2 * (n - 2))) = tz n δ m + 1 := by
        by_cases h2 : m + 1 = 2 * (n - 2)
        · rw [h2, Nat.mod_self]
          unfold tz
          split_ifs <;> omega
        · rw [Nat.mod_eq_of_lt (by omega)]
          unfold tz
          split_ifs <;> omega
      have hb : δ < tz n δ m ∧ tz n δ m + 1 < δ + n := by
        unfold tz; split_ifs <;> omega
      rw [hz]
      exact (stepF C ih (ih.up C (hsafe _ (by omega) (by omega)))
        (by simp only [rule]; rw [ite_eq_right hm])).resolve_right
          fun hh => hsafe _ (by omega) (by omega) hh.2.2

/-- **An agent that starts the right tour explores the ring**: the hole is `m + 1` steps
clockwise. -/
theorem win (C : Ctx E H) {t m z : ℕ} {i : Fin 5} (h : At E H t i (.tour n m) z)
    (hm : m + 2 ≤ n) (hg : G E H (z + (m + 1))) : Explored E := by
  have hn := C.hn
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = z + (m + 1) := ⟨_, rfl⟩
  rw [← hδ] at hg
  have hz : (nd H z : Fin n) = nd H (tz n δ m) := by
    have : tz n δ m = z + n := by unfold tz; split_ifs <;> omega
    rw [this, nd_add_n]
  intro y hy T
  obtain ⟨x, h1, h2, h3⟩ := nd_surj H δ y
  have hx : δ ≠ x := by
    rintro rfl
    exact hy (h3.symm.trans hg)
  have hr := tour_run C hg (by omega) (h.congr hz)
    (2 * (n - 2) - m + (δ + n - 1 - x + 2 * (n - 2) * T))
  rw [show m + (2 * (n - 2) - m + (δ + n - 1 - x + 2 * (n - 2) * T)) =
    δ + n - 1 - x + 2 * (n - 2) * (T + 1) by rw [Nat.mul_add]; omega,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)] at hr
  have hT : T ≤ 2 * (n - 2) * T := Nat.le_mul_of_pos_left T (by omega)
  refine ⟨_, ?_, i, hr.1, ?_⟩
  · omega
  · rw [hr.2.2, ← h3]
    congr 1
    unfold tz
    split_ifs <;> omega

/-! ### The second run -/

/-- The start of period `a` of the second run, with the hole `g` steps clockwise from the home. -/
structure R (E : Sys n) (H t a g : ℕ) : Prop where
  x : At E H t 1 (.cr g a 0) (n - a)
  y : At E H t 4 (.fr g a 0) (n - a)
  z : At E H t 3 (.mk g a 0) 0
  ha : a < n

/-- The hole coordinate is unique in range: if the hole is at `g` (`hg : G E H g`) with `1 ≤ g` and `g < n`, and also at `z` (`h : G E H z`) with `z ≤ n`, then `z = g`. The context `_C` is unused. -/
theorem hole_iff (_C : Ctx E H) {g z : ℕ} (hg : G E H g) (h1 : 1 ≤ g) (h2 : g < n)
    (hz : z ≤ n) (h : G E H z) : z = g := by
  by_contra hne
  exact hg.ne hne (by omega) (by omega) h

/-- The home is safe: `¬ G E H 0`, i.e. `nd H 0 ≠ E.g`, the `safe` field of `C`. -/
theorem home_safe (C : Ctx E H) : ¬ G E H 0 := C.safe

/-- The marker in the first rounds of a period. -/
theorem mk_run (C : Ctx E H) {t b g : ℕ} (h : At E H t 3 (.mk g b 0) 0) :
    ∀ r, r ≤ b → At E H (t + r) 3 (.mk g b r) 0 := by
  intro r
  induction r with
  | zero => exact fun _ => h
  | succ r ih =>
    intro hr
    have h1 := ih (by omega)
    refine stepS C h1 (h1.up C (home_safe C)) ?_
    simp [rule, nx, show ¬ r = b by omega, show ¬ 2 * b ≤ r by omega]

/-- The marker after the visit of the courier. -/
theorem mk_run2 (C : Ctx E H) {t b g : ℕ} (h : At E H (t + b) 3 (.mk g b b) 0)
    (hs : ((E.see (t + b) 3) 1).isSome = true) :
    At E H (t + (2 * b + 1)) 3 (.mk g (b + 1) 0) 0 := by
  have key : ∀ r, b ≤ r → r ≤ 2 * b → At E H (t + (r + 1)) 3 (.mk g (nx b r).1 (nx b r).2) 0 := by
    intro r hr
    induction hr with
    | refl =>
      intro _
      exact stepS C h (h.up C (home_safe C)) (by simp [rule, hs])
    | step hr ih =>
      rename_i r
      intro h2
      have h1 := ih (by omega)
      have hr' : b ≤ r := hr
      have e : nx b r = (b, r + 1) := by simp [nx]; omega
      rw [e] at h1
      exact stepS C h1 (h1.up C (home_safe C)) (by simp [rule, show ¬ r + 1 = b by omega])
  have := key (2 * b) (by omega) le_rfl
  simpa [nx] using this

/-- The marker stays at the home for a long time. -/
theorem mk_stay (C : Ctx E H) {t b r g : ℕ} (h : At E H t 3 (.mk g b r) 0) :
    ∀ s, s ≤ g + b + 5 → ∃ q, At E H (t + s) 3 q 0 ∧
      ((∃ b' r', b ≤ b' ∧ q = .mk g b' r') ∨ ∃ b' d, g + b + 5 ≤ s + d ∧ q = .mkw g b' d) := by
  intro s
  induction s with
  | zero => exact fun _ => ⟨_, h, .inl ⟨b, r, le_rfl, rfl⟩⟩
  | succ s ih =>
    intro hs
    obtain ⟨q, h1, h2⟩ := ih (by omega)
    have hu := h1.up C (home_safe C)
    rcases h2 with ⟨b', r', hb, rfl⟩ | ⟨b', d, hd, rfl⟩
    · by_cases hc : r' = b' ∧ ((E.see (t + s) 3) 1).isSome = false
      · exact ⟨_, stepS C h1 hu (by simp only [rule]; exact ite_eq_left hc),
          .inr ⟨b', g + b' + 5, by omega, rfl⟩⟩
      · refine ⟨_, stepS C h1 hu (by simp only [rule]; exact ite_eq_right hc),
          .inl ⟨_, _, ?_, rfl⟩⟩
        unfold nx
        split_ifs <;> simp only <;> omega
    · exact ⟨_, stepS C h1 hu (by simp only [rule]; rw [ite_eq_right (by omega)]),
        .inr ⟨b', d - 1, by omega, rfl⟩⟩

/-- The marker stays at the home throughout its first period and the wait that follows: if agent `3` is in state `.mk g b 0` at coordinate `0` at step `t` (`h`), then for every `s ≤ b + (g + b + 5)` there is some state `q` with `At E H (t + s) 3 q 0`. -/
theorem mk_home (C : Ctx E H) {t b g : ℕ} (h : At E H t 3 (.mk g b 0) 0) (s : ℕ)
    (hs : s ≤ b + (g + b + 5)) : ∃ q, At E H (t + s) 3 q 0 := by
  rcases Nat.lt_or_ge b s with hb | hb
  · obtain ⟨q, h1, -⟩ := mk_stay C (mk_run C h b le_rfl) (s - b) (by omega)
    rw [show t + b + (s - b) = t + s by omega] at h1
    exact ⟨q, h1⟩
  · exact ⟨_, mk_run C h s hb⟩

/-- The marker misses the courier: the hole is the front node. -/
theorem mk_miss (C : Ctx E H) {t b g : ℕ} (hg : G E H g) (h1 : 1 ≤ g) (hb : g + b = n)
    (hb1 : 1 ≤ b) (h : At E H t 3 (.mk g b 0) 0) (hx : ¬ E.Up (t + b) 1) :
    Explored E := by
  have hs := home_safe C
  have h2 := mk_run C h b le_rfl
  have h3 : ∀ s, s ≤ g + b + 5 → At E H (t + b + 1 + s) 3 (.mkw g b (g + b + 5 - s)) 0 := by
    intro s
    induction s with
    | zero =>
      intro _
      have e : (E.see (t + b) 3) 1 = none := gone C (j := 1) hx
      exact stepS C h2 (h2.up C hs) (by simp [rule, e])
    | succ s ih =>
      intro hs'
      have h4 := ih (by omega)
      refine stepS C h4 (h4.up C hs) ?_
      simp only [rule]
      rw [ite_eq_right (by omega), show g + b + 5 - s - 1 = g + b + 5 - (s + 1) by omega]
  have h4 := h3 _ le_rfl
  have h5 := stepS C (q' := .tour n (g - 1)) h4 (h4.up C hs) (by simp [rule, hb])
  refine win C h5 (by omega) ?_
  rwa [show 0 + (g - 1 + 1) = g by omega]

/-- The coordinate of the courier. -/
def px (n a r : ℕ) : ℕ := if r ≤ a then n - a + r else n + a - r

/-- The courier in a period. -/
theorem cr_run (C : Ctx E H) {t a g : ℕ} (hg : G E H g) (h1 : 1 ≤ g) (h2 : g < n) (ha : a < n)
    (h : At E H t 1 (.cr g a 0) (n - a))
    (hs : 0 < a → ((E.see t 1) 4).isSome = true) :
    ∀ r, r ≤ 2 * a → At E H (t + r) 1 (.cr g a r) (px n a r) ∨
      (¬ E.Up (t + r) 1 ∧ n - a ≤ g) := by
  intro r
  induction r with
  | zero => exact fun _ => .inl (by simpa [px] using h)
  | succ r ih =>
    intro hr
    rcases ih (by omega) with h3 | ⟨h3, h4⟩
    · have hp : n - a ≤ px n a r ∧ px n a r ≤ n := by unfold px; split_ifs <;> omega
      have hp' : n - a ≤ px n a (r + 1) ∧ px n a (r + 1) ≤ n := by unfold px; split_ifs <;> omega
      rcases h3.up_or C with h4 | ⟨h4, -, h5⟩
      · have hc : ¬ (r = 0 ∧ 0 < a ∧ ((E.see (t + r) 1) 4).isSome = false) := by
          rintro ⟨rfl, h5, h6⟩
          have := hs h5
          rw [Nat.add_zero] at h6
          rw [this] at h6
          exact absurd h6 (by simp)
        have e : nx a r = (a, r + 1) := by simp [nx]; omega
        by_cases hra : r < a
        · have h5 := stepF C (q' := .cr g a (r + 1)) h3 h4
            (by simp only [rule]; rw [ite_eq_right hc, e, ite_eq_left hra])
          rw [show px n a r + 1 = px n a (r + 1) by unfold px; split_ifs <;> omega] at h5
          rcases h5 with h5 | ⟨h5, -, h6⟩
          · exact .inl h5
          · exact .inr ⟨h5, by rw [← hole_iff C hg h1 h2 hp'.2 h6]; exact hp'.1⟩
        · have h5 := stepB C (q' := .cr g a (r + 1)) (z' := px n a (r + 1)) h3 h4
            (by unfold px; split_ifs <;> omega)
            (by simp only [rule]; rw [ite_eq_right hc, e, ite_eq_right hra])
          rcases h5 with h5 | ⟨h5, -, h6⟩
          · exact .inl h5
          · exact .inr ⟨h5, by rw [← hole_iff C hg h1 h2 hp'.2 h6]; exact hp'.1⟩
      · exact .inr ⟨dn_mono h4 (by omega), by rw [← hole_iff C hg h1 h2 hp.2 h5]; exact hp.1⟩
    · exact .inr ⟨dn_mono h3 (by omega), h4⟩

/-- The front agent in a period. -/
theorem fr_run (C : Ctx E H) {t a g : ℕ} (hw : R E H t a g) (ha : a + 1 < n)
    (hu : E.Up t 4) (hs : 0 < a → ((E.see t 4) 1).isSome = true) :
    At E H (t + (2 * a + 1)) 4 (.fr g (a + 1) 0) (n - (a + 1)) ∨
      (¬ E.Up (t + (2 * a + 1)) 4 ∧ G E H (n - (a + 1))) := by
  have hn := C.hn
  have key : ∀ r, r ≤ 2 * a →
      At E H (t + (r + 1)) 4 (.fr g (nx a r).1 (nx a r).2) (n - (a + 1)) ∨
        (¬ E.Up (t + (r + 1)) 4 ∧ G E H (n - (a + 1))) := by
    intro r
    induction r with
    | zero =>
      intro _
      have hc : 0 < a → (E.see t 4) 3 = none := fun h2 =>
        apart C (j := 3) hw.y hw.z (nd_ne (by omega) (by omega) (by omega))
      have := stepB C (q' := .fr g (nx a 0).1 (nx a 0).2) (z' := n - (a + 1)) hw.y hu (by omega) (by
        rcases Nat.eq_zero_or_pos a with h0 | h0
        · simp [rule, h0]
        · simp [rule, hc h0, hs h0])
      rcases this with h | ⟨h, -, h'⟩
      · exact .inl h
      · exact .inr ⟨h, h'⟩
    | succ r ih =>
      intro hr
      rcases ih (by omega) with h | ⟨h, h'⟩
      · have e : nx a r = (a, r + 1) := by simp [nx]; omega
        rw [e] at h
        rcases h.up_or C with h1 | ⟨h1, -, h2⟩
        · refine .inl (stepS C h h1 ?_)
          have h3 : (E.see (t + (r + 1)) 4) 3 = none := by
            refine seen_none C (j := 3) fun _ => ?_
            have h4 : E.pos (t + (r + 1)) 3 = nd H 0 := by
              obtain ⟨q, h5⟩ := mk_home C hw.z (r + 1) (by omega)
              exact h5.2.2
            rw [h4, h.2.2]
            exact nd_ne (by omega) (by omega) (by omega)
          simp [rule, h3]
        · exact .inr ⟨dn_mono h1 (by omega), h2⟩
      · exact .inr ⟨dn_mono h (by omega), h'⟩
  have := key (2 * a) le_rfl
  simpa [nx] using this

/-- The front agent, beyond the hole, walks on to the marker and learns the size. -/
theorem frw_run (C : Ctx E H) {t c g : ℕ} (hg : G E H g) (h1 : 1 ≤ g) (h2 : g < n)
    (hc : c ≤ n) (hcg : n - c < g) (h : At E H t 4 (.frw g c) (n - c))
    (hz : ∀ s, s ≤ n - c → ∃ q, At E H (t + s) 3 q 0) : Explored E := by
  have key : ∀ s, s ≤ n - c → At E H (t + s) 4 (.frw g (c + s)) (n - c - s) := by
    intro s
    induction s with
    | zero => exact fun _ => h
    | succ s ih =>
      intro hs
      have h3 := ih (by omega)
      have hsafe : ∀ z, z < g → ¬ G E H z := fun z hz h4 => by
        have := hole_iff C hg h1 h2 (by omega) h4
        omega
      obtain ⟨q, h4⟩ := hz s (by omega)
      have h5 : (E.see (t + s) 4) 3 = none :=
        apart C (j := 3) h3 h4 (nd_ne (by omega) (by omega) (by omega))
      exact (stepB C (q' := .frw g (c + (s + 1))) (z' := n - c - (s + 1)) h3
        (h3.up C (hsafe _ (by omega))) (by omega) (by simp [rule, h5]; omega)).resolve_right
          fun hh => hsafe _ (by omega) hh.2.2
  have h3 := key _ le_rfl
  rw [show c + (n - c) = n by omega, Nat.sub_self] at h3
  obtain ⟨q, h4⟩ := hz _ le_rfl
  have h5 := meet C (j := 3) h3 h4 (by decide) (h4.up C (home_safe C)) rfl
  have h5' : (E.see (t + (n - c)) 4) 3 = some q := h5
  have h6 := stepS C (q' := .tour n (g - 1)) h3 (h3.up C (home_safe C)) (by simp [rule, h5'])
  refine win C h6 (by omega) ?_
  rwa [show 0 + (g - 1 + 1) = g by omega]

/-- **One period of the second run.** -/
theorem r_step (C : Ctx E H) {t a g : ℕ} (hg : G E H g) (h1 : 1 ≤ g) (h2 : g < n)
    (hw : R E H t a g) (hio : ¬ Explored E) : R E H (t + (2 * a + 1)) (a + 1) g := by
  have hn := C.hn
  have ha := hw.ha
  have hz := mk_run C hw.z a le_rfl
  have hs := home_safe C
  have hol : ∀ z, z ≤ n → G E H z → z = g := fun z hz h => hole_iff C hg h1 h2 hz h
  -- both agents act in the first round
  have hu : E.Up t 1 ∧ E.Up t 4 := by
    by_contra hc
    have hd : ¬ E.Up t 1 ∧ G E H (n - a) := by
      rcases hw.x.up_or C with h | h
      · rcases hw.y.up_or C with h' | h'
        · exact absurd ⟨h, h'⟩ hc
        · exact absurd h'.2.1 (hw.x.not_act C h h'.2.2)
      · exact ⟨h.1, h.2.2⟩
    have e := hol _ (by omega) hd.2
    exact hio (mk_miss C hg h1 (by omega) (by omega) hw.z (dn_mono hd.1 (by omega)))
  have m1 : ((E.see t 1) 4).isSome = true := by
    rw [show (E.see t 1) 4 = _ from meet C (j := 4) hw.x hw.y (by decide) hu.2 rfl]; rfl
  have m4 : ((E.see t 4) 1).isSome = true := by
    rw [show (E.see t 4) 1 = _ from meet C (j := 1) hw.y hw.x (by decide) hu.1 rfl]; rfl
  have hx := cr_run C hg h1 h2 ha hw.x fun _ => m1
  -- the front agent reaches the home
  have ha1 : a + 1 < n := by
    by_contra hc
    have e : nx a 0 = (a, 0 + 1) := by simp [nx]; omega
    have h3 : (E.see t 4) 3 = none :=
      apart C (j := 3) hw.y hw.z (nd_ne (by omega) (by omega) (by omega))
    have h4 := (stepB C (q' := .fr g a 1) (z' := 0) hw.y hu.2 (by omega)
      (by simp [rule, h3, m4, e])).resolve_right fun hh => hs hh.2.2
    have h5 := mk_run C hw.z 1 (by omega)
    have h6 : (E.see (t + 1) 4) 3 = _ := meet C (j := 3) h4 h5 (by decide) (h5.up C hs) rfl
    have h7 := stepS C (q' := .tour n (g - 1)) h4 (h4.up C hs)
      (by simp [rule, h6]; omega)
    refine hio (win C h7 (by omega) ?_)
    rwa [show 0 + (g - 1 + 1) = g by omega]
  have hy := fr_run C hw ha1 hu.2 fun _ => m4
  -- the marker at the end of the period
  have mark : ¬ n - a ≤ g ∨ At E H (t + a) 1 (.cr g a a) (px n a a) →
      At E H (t + (2 * a + 1)) 3 (.mk g (a + 1) 0) 0 := by
    intro h
    have h3 : At E H (t + a) 1 (.cr g a a) (px n a a) := by
      rcases h with h | h
      · exact (hx a (by omega)).resolve_right fun hh => h hh.2
      · exact h
    have h4 : At E H (t + a) 1 (.cr g a a) 0 := by
      refine h3.congr ?_
      rw [show px n a a = 0 + n by unfold px; split_ifs <;> omega, nd_add_n]
    refine mk_run2 C hz ?_
    rw [show (E.see (t + a) 3) 1 = _ from
      meet C (j := 1) hz h4 (by decide) (h4.up C hs) rfl]
    rfl
  -- both agents are lost at the front node
  have both : n - (a + 1) = g → ¬ E.Up (t + (2 * a + 1)) 1 → Explored E := by
    intro e h
    exact mk_miss C hg h1 (b := a + 1) (by omega) (by omega) (mark (.inl (by omega)))
      (dn_mono h (by omega))
  -- the end of the courier's walk
  have hxe : At E H (t + (2 * a + 1)) 1 (.cr g (a + 1) 0) (n - (a + 1)) ∨
      (¬ E.Up (t + (2 * a + 1)) 1 ∧ (n - a ≤ g ∨ (E.ActE (t + 2 * a) ∧ n - (a + 1) = g))) := by
    rcases hx (2 * a) le_rfl with h | ⟨h, h'⟩
    · have e : px n a (2 * a) = n - (a + 1) + 1 := by unfold px; split_ifs <;> omega
      rcases h.up_or C with h3 | ⟨h3, -, h4⟩
      · have hc : ¬ (2 * a = 0 ∧ 0 < a ∧ ((E.see (t + 2 * a) 1) 4).isSome = false) := by
          omega
        rcases stepB C (q' := .cr g (a + 1) 0) (z' := n - (a + 1)) h h3 e
          (by simp only [rule]; rw [ite_eq_right hc]; simp [nx]; omega) with h5 | ⟨h5, h6, h7⟩
        · exact .inl h5
        · exact .inr ⟨h5, .inr ⟨h6, hol _ (by omega) h7⟩⟩
      · refine .inr ⟨dn_mono h3 (by omega), .inl ?_⟩
        have := hol _ (by omega) h4
        omega
    · exact .inr ⟨dn_mono h (by omega), .inl h'⟩
  rcases hxe with hxe | ⟨hxe, hcause⟩
  · -- the courier is alive
    have h3 : At E H (t + a) 1 (.cr g a a) (px n a a) :=
      (hx a (by omega)).resolve_right fun hh => dn_mono hh.1 (show t + a ≤ t + 2 * a by omega)
        (up_prev hxe.1)
    have hzz := mark (.inr h3)
    rcases hy with hy | ⟨hy, hy'⟩
    · exact ⟨hxe, hy, hzz, ha1⟩
    · have e := hol _ (by omega) hy'
      exfalso
      apply hio
      rcases hxe.up_or C with h4 | ⟨h4, -, -⟩
      · have h5 : (E.see (t + (2 * a + 1)) 1) 4 = none := gone C (j := 4) hy
        have h6 := (stepF C (q' := .tour n (n - 2)) hxe h4
          (by simp [rule, h5]; omega)).resolve_right
            fun hh => hg.ne (by omega) (by omega) (by omega) hh.2.2
        refine win C h6 (by omega) ?_
        rw [show n - (a + 1) + 1 + (n - 2 + 1) = g + n by omega]
        exact hg.add
      · exact both e h4
  · rcases hy with hy | ⟨hy, hy'⟩
    · -- the front agent misses the courier
      have hng : n - (a + 1) < g := by
        rcases hcause with h | ⟨h, h'⟩
        · omega
        · exact absurd h (At.not_act_prev C (t := t + 2 * a) hy (h'.symm ▸ hg))
      have hyu : E.Up (t + (2 * a + 1)) 4 := hy.up C fun h => by
        have := hol _ (by omega) h
        omega
      obtain ⟨q, h3⟩ := mk_home C hw.z (2 * a + 1) (by omega)
      have h4 : (E.see (t + (2 * a + 1)) 4) 3 = none :=
        apart C (j := 3) hy h3 (nd_ne (by omega) (by omega) (by omega))
      have h5 : (E.see (t + (2 * a + 1)) 4) 1 = none := gone C (j := 1) hxe
      have h6 := stepS C (q' := .frw g (a + 1)) hy hyu (by simp [rule, h4, h5])
      refine absurd (frw_run C hg h1 h2 (by omega) hng h6 fun s hs => ?_) hio
      obtain ⟨q, h7⟩ := mk_home C hw.z (2 * a + 1 + 1 + s) (by omega)
      exact ⟨q, by rw [show t + (2 * a + 1) + 1 + s = t + (2 * a + 1 + 1 + s) by omega]; exact h7⟩
    · exact absurd (both (hol _ (by omega) hy') hxe) hio

/-- **The second run explores the ring.** -/
theorem second_run (C : Ctx E H) {t g : ℕ} (hg : G E H g) (h1 : 1 ≤ g) (h2 : g < n)
    (hw : R E H t 0 g) : Explored E := by
  by_contra hio
  have key : ∀ a, ∃ t', R E H t' a g := by
    intro a
    induction a with
    | zero => exact ⟨t, hw⟩
    | succ a ih =>
      obtain ⟨t', h⟩ := ih
      exact ⟨_, r_step C hg h1 h2 h hio⟩
  obtain ⟨t', h⟩ := key n
  exact absurd h.ha (by omega)

/-! ### The waiting agents -/

/-- Agents 3 and 4 wait at the home. -/
def W (E : Sys n) (H t : ℕ) : Prop :=
  At E H t 3 (.wait 3) 0 ∧ At E H t 4 (.wait 4) 0

/-- Agent 2 does not arrive at the home in round `t`. -/
def NoF (E : Sys n) (H t : ℕ) : Prop :=
  E.Up t 2 → E.pos t 2 = nd H 0 → isF (some (E.st t 2)) = none

/-- Agent 1 does not arrive at the home in round `t`. -/
def NoB (E : Sys n) (H t : ℕ) : Prop :=
  E.Up t 1 → E.pos t 1 = nd H 0 → isB (some (E.st t 1)) = none

/-- Agent `2` is not arriving as a forward traveller at step `t` if its state `q` carries no forward data: from `h : At E H t 2 q z` and `hq : isF (some q) = none`, `NoF E H t` holds — whenever agent `2` acts at the home, `isF` of its state is `none`. -/
theorem noF_q {t z : ℕ} {q : Q} (h : At E H t 2 q z) (hq : isF (some q) = none) :
    NoF E H t := fun _ _ => by rw [h.2.1]; exact hq

/-- Agent `1` is not arriving as a backward traveller at step `t` if its state `q` carries no backward data: from `h : At E H t 1 q z` and `hq : isB (some q) = none`, `NoB E H t` holds — whenever agent `1` acts at the home, `isB` of its state is `none`. -/
theorem noB_q {t z : ℕ} {q : Q} (h : At E H t 1 q z) (hq : isB (some q) = none) :
    NoB E H t := fun _ _ => by rw [h.2.1]; exact hq

/-- Agent `2` is not arriving at the home at step `t` if it is not at the home: from `h : At E H t 2 q z` and `hz : (nd H z : Fin n) ≠ nd H 0`, `NoF E H t` holds, since acting at the home would put its node `nd H z` equal to `nd H 0`. -/
theorem noF_z {t z : ℕ} {q : Q} (h : At E H t 2 q z) (hz : (nd H z : Fin n) ≠ nd H 0) :
    NoF E H t := fun _ hp => absurd (h.2.2.symm.trans hp) hz

/-- Agent `1` is not arriving as a backward traveller at step `t` if it is not at the home: from `h : At E H t 1 q z` and `hz : (nd H z : Fin n) ≠ nd H 0`, `NoB E H t` holds, since acting at the home would put its node `nd H z` equal to `nd H 0`. -/
theorem noB_z {t z : ℕ} {q : Q} (h : At E H t 1 q z) (hz : (nd H z : Fin n) ≠ nd H 0) :
    NoB E H t := fun _ hp => absurd (h.2.2.symm.trans hp) hz

/-- Agent `2` does not arrive at the home in round `t` if it does not act at step `t`: from `h : ¬ E.Up t 2`, `NoF E H t` holds vacuously, since `NoF` requires `E.Up t 2` before asking whether agent `2` is at the home with forward data. -/
theorem noF_d {t : ℕ} (h : ¬ E.Up t 2) : NoF E H t := fun hu => absurd hu h
/-- Agent `1` does not arrive at the home in round `t` if it does not act at step `t`: from `h : ¬ E.Up t 1`, `NoB E H t` holds vacuously, since `NoB` requires `E.Up t 1` before asking whether agent `1` is at the home with backward data. -/
theorem noB_d {t : ℕ} (h : ¬ E.Up t 1) : NoB E H t := fun hu => absurd hu h

/-- An agent `i ≠ 2` at the home sees no forward data from agent `2`: from `hi : i ≠ 2`, `hp : E.pos t i = nd H 0` and `h : NoF E H t`, `isF ((E.see t i) 2) = none`. If agent `2` acts at the same node, `h` gives `isF (some (E.st t 2)) = none`; otherwise agent `i` sees `none` at index `2`. -/
theorem isF_seen (C : Ctx E H) {t : ℕ} {i : Fin 5} (hi : i ≠ 2)
    (hp : E.pos t i = nd H 0) (h : NoF E H t) :
    isF ((E.see t i) 2) = none := by
  by_cases hc : E.Up t 2 ∧ E.pos t 2 = E.pos t i
  · rw [show (E.see t i) 2 = _ from seen_some C (j := 2) hi.symm hc.1 hc.2]
    exact h hc.1 (hc.2.trans hp)
  · rw [show (E.see t i) 2 = none from seen_none C (j := 2) fun h1 h2 => hc ⟨h1, h2⟩]
    rfl

/-- An agent `i ≠ 1` at the home sees no backward data from agent `1`: from `hi : i ≠ 1`, `hp : E.pos t i = nd H 0` and `h : NoB E H t`, `isB ((E.see t i) 1) = none`. If agent `1` acts at the same node, `h` gives `isB (some (E.st t 1)) = none`; otherwise agent `i` sees `none` at index `1`. -/
theorem isB_seen (C : Ctx E H) {t : ℕ} {i : Fin 5} (hi : i ≠ 1)
    (hp : E.pos t i = nd H 0) (h : NoB E H t) :
    isB ((E.see t i) 1) = none := by
  by_cases hc : E.Up t 1 ∧ E.pos t 1 = E.pos t i
  · rw [show (E.see t i) 1 = _ from seen_some C (j := 1) hi.symm hc.1 hc.2]
    exact h hc.1 (hc.2.trans hp)
  · rw [show (E.see t i) 1 = none from seen_none C (j := 1) fun h1 h2 => hc ⟨h1, h2⟩]
    rfl

/-- Agents `3` and `4` keep waiting at the home for one more step: from `w : W E H t`, `hf : NoF E H t` and `hb : NoB E H t`, `W E H (t + 1)` holds. Neither traveller arrives at the home, so the `rule` for `.wait 3` and `.wait 4` leaves both in their waiting states at coordinate `0`. -/
theorem w_step (C : Ctx E H) {t : ℕ} (w : W E H t) (hf : NoF E H t)
    (hb : NoB E H t) : W E H (t + 1) := by
  have hs := home_safe C
  constructor
  · refine stepS C w.1 (w.1.up C hs) ?_
    simp [rule, isF_seen C (i := 3) (by decide) w.1.2.2 hf,
      isB_seen C (i := 3) (by decide) w.1.2.2 hb]
  · refine stepS C w.2 (w.2.up C hs) ?_
    simp [rule, isB_seen C (i := 4) (by decide) w.2.2.2 hb]

/-- Agent 3 is seen at the home only. -/
theorem w_far (C : Ctx E H) {t z : ℕ} {i : Fin 5} {q : Q} (w : W E H t)
    (h : At E H t i q z) (hz : (nd H z : Fin n) ≠ nd H 0) : (E.see t i) 3 = none :=
  apart C (j := 3) h w.1 hz.symm

/-- An agent `i ≠ 3` at the home sees agent `3` waiting there: from `w : W E H t`, `h : At E H t i q z`, `hi : i ≠ 3` and `hz : (nd H z : Fin n) = nd H 0`, `(E.see t i) 3 = some (.wait 3)`. Agent `3` is at the home in state `.wait 3` by `w`, and acts there since the home is safe. -/
theorem w_near (C : Ctx E H) {t z : ℕ} {i : Fin 5} {q : Q} (w : W E H t)
    (h : At E H t i q z) (hi : i ≠ 3) (hz : (nd H z : Fin n) = nd H 0) :
    (E.see t i) 3 = some (.wait 3) :=
  meet C (j := 3) h w.1 hi.symm (w.1.up C (home_safe C)) hz.symm

/-! ### What agent 2 knows about the size -/

/-- Before the look at the node with coordinate `c`. -/
def NK (n c nn : ℕ) : Prop := (nn = 0 ∧ c ≤ n) ∨ nn = n

/-- After the look. -/
def NK' (n c nn : ℕ) : Prop := (nn = 0 ∧ c < n) ∨ nn = n

/-- The post-look knowledge `NK'` implies the pre-look knowledge `NK` at the same coordinate `c` and value `nn`: from `h : NK' n c nn`, either `nn = 0 ∧ c < n`, which gives `nn = 0 ∧ c ≤ n`, or `nn = n`, unchanged. -/
theorem NK'.weak {c nn : ℕ} (h : NK' n c nn) : NK n c nn := by unfold NK NK' at *; omega
theorem NK'.next {c nn : ℕ} (h : NK' n c nn) : NK n (c + 1) nn := by unfold NK NK' at *; omega

/-- Looking at the home updates agent `2`'s knowledge of the size: from `w : W E H t`, `h : At E H t 2 q c`, `hc : 1 ≤ c` and `hk : NK n c nn`, the value `upd c nn ((E.see t 2) 3)` satisfies `NK' n c`, i.e. it is `0` with `c < n` or it is `n`. The update `upd` takes `c` only when `nn = 0` and agent `3` is seen; at `c = n` agent `3` is seen by `w_near`, and for `c < n` it is not seen by `w_far`. -/
theorem nk_upd (C : Ctx E H) {t c nn : ℕ} {q : Q} (w : W E H t) (h : At E H t 2 q c)
    (hc : 1 ≤ c) (hk : NK n c nn) : NK' n c (upd c nn ((E.see t 2) 3)) := by
  have hn := C.hn
  rcases hk with ⟨rfl, hk⟩ | hk
  · by_cases hcn : c = n
    · subst hcn
      have := w_near C w h (by decide) (nd_n H)
      exact .inr (by simp [upd, this])
    · have := w_far C w h (nd_ne (by omega) (by omega) (by omega))
      exact .inl ⟨by simp [upd, this], by omega⟩
  · exact .inr (by rw [upd, ite_eq_right (by omega)]; exact hk)

/-! ### Agent 2 misses agent 0 -/

/-- Agent 0 is destroyed or stands still on the hole. -/
def Gone (E : Sys n) (t : ℕ) : Prop :=
  ¬ E.Up t 0 ∨ (E.alive t 0 ∧ E.st t 0 = .halt ∧ E.pos t 0 = E.g)

theorem Gone.next (C : Ctx E H) {t : ℕ} (h : Gone E t) : Gone E (t + 1) := by
  by_cases hu : E.Up t 0
  · obtain ⟨h1, h2, h3⟩ := h.resolve_left fun hh => hh hu
    obtain ⟨z, -, -, hz⟩ := nd_surj H 0 E.g
    have h4 : At E H t 0 .halt z := ⟨h1, h2, h3.trans hz.symm⟩
    have h5 := stepS C h4 hu rfl
    exact .inr ⟨h5.1, h5.2.1, h5.2.2.trans hz⟩
  · exact .inl (dn_mono hu (by omega))

/-- Agent `i` at a non-hole coordinate sees nothing from agent `0` when agent `0` is gone: from `h : Gone E t`, `hi : At E H t i q z` and `hz : ¬ G E H z`, `(E.see t i) 0 = none`. Either agent `0` does not act at step `t`, or it is alive, halted and on the hole, whose coordinate is not `z` by `hz`. -/
theorem gone_seen (C : Ctx E H) {t z : ℕ} {i : Fin 5} {q : Q} (h : Gone E t)
    (hi : At E H t i q z) (hz : ¬ G E H z) : (E.see t i) 0 = none := by
  refine seen_none C (j := 0) fun hu => ?_
  rw [(h.resolve_left fun hh => hh hu).2.2, hi.2.2]
  exact fun hh => hz hh.symm

/-- The place of the hole behind agent 2 at `c`. -/
def Behind (E : Sys n) (H c : ℕ) : Prop :=
  G E H (c + n - 1) ∨ (G E H (c + n - 2) ∧ 2 ≤ c)

/-- Agent 2 misses agent 0 and walks on, as long as agents 3 and 4 wait; its home is `k` moves
away. -/
theorem c_walk (C : Ctx E H) (hio : ¬ Explored E) {t p nn k : ℕ} (w : W E H t)
    (h : At E H t 2 (.cC p 1 nn) (p + 1)) (hk : NK n (p + 1) nn) (hg : Gone E t)
    (hb : Behind E H (p + 1)) (hkn : k < n) (hh : (nd H (p + 1 + k) : Fin n) = nd H 0) :
    ((G E H (p + 1 + n - 1) ∧ k + 2 ≤ n) ∨ (G E H (p + 1 + n - 2) ∧ k + 3 ≤ n)) ∧
    ∃ nn', NK' n (p + 1) nn' ∧ ∀ s, s ≤ k → (∀ u, t ≤ u → u < t + 1 + s → W E H u) →
      At E H (t + 1 + s) 2 (.fwd (p + 1 + s) s nn') (p + 1 + s) := by
  have hn := C.hn
  have hsafe : ∀ z, p + 1 ≤ z → z < p + 1 + n - 2 → ¬ G E H z := by
    intro z h1 h2
    rcases hb with hb | ⟨hb, -⟩ <;> exact hb.ne (by omega) (by omega) (by omega)
  have hs0 : ¬ G E H (p + 1) := hsafe _ le_rfl (by omega)
  have hhs : ¬ G E H (p + 1 + k) := fun h => home_safe C (hh.symm.trans h)
  have hu := h.up C hs0
  have a0 := gone_seen C hg h hs0
  have hk' := nk_upd C w h (by omega) hk
  obtain ⟨nn', hnn⟩ : ∃ x, upd (p + 1) nn ((E.see t 2) 3) = x := ⟨_, rfl⟩
  rw [hnn] at hk'
  by_cases hc : nn' ≠ 0 ∧ (p + 1) % nn' = 1
  · -- the home is one step behind
    exfalso
    apply hio
    have e : nn' = n := by unfold NK' at hk'; omega
    subst e
    have hdiv := Nat.div_add_mod (p + 1) nn'
    rw [hc.2] at hdiv
    have hp : p = 0 + nn' * ((p + 1) / nn') := by omega
    have hhome : (nd H p : Fin nn') = nd H 0 := by
      rw [hp]
      exact nd_mul 0 _
    have h1 := stepS C (q' := .tour nn' (nn' - 3)) h hu (by
      simp only [rule]
      rw [ite_eq_right (by omega), ite_eq_left trivial, a0, hnn, ite_eq_left hc]
      rfl)
    refine win C h1 (by omega) ?_
    rcases hb with hb | ⟨hb, -⟩
    · rw [show p + 1 + nn' - 1 = p + nn' by omega] at hb
      exact absurd (hhome.symm.trans ((nd_add_n H p).symm.trans hb)) (home_safe C)
    · rwa [show p + 1 + (nn' - 3 + 1) = p + 1 + nn' - 2 by omega]
  · have hkb : (G E H (p + 1 + n - 1) ∧ k + 2 ≤ n) ∨ (G E H (p + 1 + n - 2) ∧ k + 3 ≤ n) := by
      rcases hb with hb | ⟨hb, hp⟩
      · refine .inl ⟨hb, ?_⟩
        by_contra hlt
        apply hhs
        rwa [show p + 1 + k = p + 1 + n - 1 by omega]
      · refine .inr ⟨hb, ?_⟩
        by_contra hlt
        have h3 : k ≠ n - 2 := by
          rintro rfl
          apply hhs
          rwa [show p + 1 + (n - 2) = p + 1 + n - 2 by omega]
        have hhome : (nd H 0 : Fin n) = nd H p := by
          rw [← hh, show p + 1 + k = p + n by omega, nd_add_n]
        have hpn : ¬ p < n := fun hlt => by
          have := nd_inj hhome (by omega) (by omega)
          omega
        have e : nn' = n := by unfold NK' at hk'; omega
        apply hc
        refine ⟨by omega, ?_⟩
        have h4 : (H + 0) % n = (H + p) % n := congrArg Fin.val hhome
        have h5 : 0 % n = p % n := Nat.ModEq.add_left_cancel' H h4
        rw [e, Nat.add_mod, ← h5, Nat.zero_mod, Nat.mod_eq_of_lt (show 1 < n by omega), Nat.zero_add,
          Nat.mod_eq_of_lt (by omega)]
    refine ⟨hkb, nn', hk', ?_⟩
    intro s
    induction s with
    | zero =>
      intro _ _
      refine stepS C h hu ?_
      simp only [rule]
      rw [ite_eq_right (by omega), ite_eq_left trivial, a0, hnn, ite_eq_right hc]
      rfl
    | succ s ih =>
      intro hs hw
      have h1 := ih (by omega) fun u h1 h2 => hw u h1 (by omega)
      have h2 := w_far C (hw (t + 1 + s) (by omega) (by omega)) h1
        (by rw [← hh]; exact nd_ne (by omega) (by omega) (by omega))
      have hz : s + 1 + 2 ≤ n := by omega
      have h3 : ¬ G E H (p + 1 + s) := hsafe _ (by omega) (by omega)
      have h4 : ¬ G E H (p + 1 + s + 1) := by
        rcases hkb with ⟨hb, hk⟩ | ⟨hb, hk⟩ <;> exact hb.ne (by omega) (by omega) (by omega)
      exact (stepF C (q' := .fwd (p + 1 + (s + 1)) (s + 1) nn') h1 (h1.up C h3)
        (by simp [rule, h2, isW]; rfl)).resolve_right fun hh => h4 hh.2.2

/-- **Agent 2 misses agent 0** and no other agent comes to the home before it: agents 2 and 3 take the
two candidates. -/
theorem miss_c (C : Ctx E H) {t p nn k : ℕ} (w : W E H t)
    (h : At E H t 2 (.cC p 1 nn) (p + 1)) (hk : NK n (p + 1) nn) (hg : Gone E t)
    (hb : Behind E H (p + 1)) (hkn : k < n) (hh : (nd H (p + 1 + k) : Fin n) = nd H 0)
    (nb : ∀ s, t ≤ s → s < t + 1 + k → (∀ u, t ≤ u → u ≤ s → W E H u) → NoB E H s) :
    Explored E := by
  by_contra hio
  have hn := C.hn
  have hs := home_safe C
  obtain ⟨hkb, nn', hk', hwalk⟩ := c_walk C hio w h hk hg hb hkn hh
  have hw : ∀ s, s ≤ k + 1 → ∀ u, t ≤ u → u ≤ t + s → W E H u := by
    intro s
    induction s with
    | zero =>
      intro _ u h1 h2
      obtain rfl : u = t := by omega
      exact w
    | succ s ih =>
      intro hs' u h1 h2
      have ih' := ih (by omega)
      rcases Nat.lt_or_ge u (t + (s + 1)) with h3 | h3
      · exact ih' u h1 (by omega)
      · obtain rfl : u = t + s + 1 := by omega
        refine w_step C (ih' _ (by omega) le_rfl) ?_ (nb _ (by omega) (by omega) ih')
        rcases Nat.eq_zero_or_pos s with rfl | hpos
        · exact noF_q h rfl
        · obtain ⟨v, rfl⟩ : ∃ v, s = 1 + v := ⟨s - 1, by omega⟩
          have h4 := hwalk v (by omega) fun u h1 h2 => ih' u h1 (by omega)
          rw [Nat.add_assoc] at h4
          exact noF_z h4 (by rw [← hh]; exact nd_ne (by omega) (by omega) (by omega))
  have h1 := hwalk k le_rfl fun u h1 h2 => hw k (by omega) u h1 (by omega)
  have w1 : W E H (t + 1 + k) := hw (k + 1) le_rfl _ (by omega) (by omega)
  have h1' := h1.congr hh
  have hsz : size (p + 1 + k) nn' = n := by
    unfold size
    rcases hk' with ⟨rfl, hlt⟩ | rfl
    · rw [ite_eq_left rfl]
      have h2 : (nd H (p + 1 + k) : Fin n) = nd H n := hh.trans (nd_n H).symm
      by_contra hne
      exact nd_ne hne (by omega) (by omega) h2
    · rw [ite_eq_right (by omega)]
  have h2 := w_near C w1 h1' (by decide) rfl
  rcases hkb with ⟨hb, hk⟩ | ⟨hb, hk⟩
  · have h3 := stepS C (q' := .tour n (n - k - 2)) h1 (h1'.up C hs) (by simp [rule, h2, isW, hsz])
    refine hio (win C h3 (by omega) ?_)
    rwa [show p + 1 + k + (n - k - 2 + 1) = p + 1 + n - 1 by omega]
  · have h4 : (E.see (t + 1 + k) 3) 2 = some (.fwd (p + 1 + k) k nn') :=
      meet C (j := 2) w1.1 h1' (by decide) (h1'.up C hs) rfl
    have h3 := (stepS C (q' := .tour n (n - k - 3)) w1.1 (w1.1.up C hs)
      (by simp [rule, h4, isF, hsz])).congr hh.symm
    refine hio (win C h3 (by omega) ?_)
    rwa [show p + 1 + k + (n - k - 3 + 1) = p + 1 + n - 2 by omega]

/-- Agent `2` misses agent `0` and the ring is explored, when agent `1` does not act at step `t`: from `w : W E H t`, `h : At E H t 2 (.cC p 1 nn) (p + 1)`, `hk : NK n (p + 1) nn`, `hg : Gone E t`, `hb : Behind E H (p + 1)` and `hd : ¬ E.Up t 1`, `Explored E` holds. The hypothesis `hd` gives `NoB E H s` for every later step `s` by monotonicity of not acting, so `miss_c` applies with the home reached after `z - (p + 1)` moves. -/
theorem miss_c' (C : Ctx E H) {t p nn : ℕ} (w : W E H t)
    (h : At E H t 2 (.cC p 1 nn) (p + 1)) (hk : NK n (p + 1) nn) (hg : Gone E t)
    (hb : Behind E H (p + 1)) (hd : ¬ E.Up t 1) : Explored E := by
  obtain ⟨z, h1, h2, h3⟩ := nd_surj H (p + 1) (nd H 0 : Fin n)
  refine miss_c C w h hk hg hb (k := z - (p + 1)) (by omega)
    (by rw [show p + 1 + (z - (p + 1)) = z by omega]; exact h3) ?_
  exact fun s hs _ _ => noB_d (dn_mono hd hs)

/-! ### The rounds of agent 2 in the chain -/

/-- One look of agent `2` in the chain advances its round: from `w : W E H t`, `h : At E H t 2 (.cC p r nn) c`, `hu : E.Up t 2`, `hr : (r = 0 ∧ c = p + 1) ∨ (r = 2 ∧ c = p + 2)` and `hk : NK n c nn`, there is `nn'` with agent `2` in state `.cC p (r + 1) nn'` at coordinate `c` at step `t + 1` and `NK n c nn'`. The new value is the look `upd c nn ((E.see t 2) 3)`, whose `NK'` knowledge weakens to `NK`. -/
theorem c_look (C : Ctx E H) {t p r nn c : ℕ} (w : W E H t)
    (h : At E H t 2 (.cC p r nn) c) (hu : E.Up t 2)
    (hr : (r = 0 ∧ c = p + 1) ∨ (r = 2 ∧ c = p + 2)) (hk : NK n c nn) :
    ∃ nn', At E H (t + 1) 2 (.cC p (r + 1) nn') c ∧ NK n c nn' := by
  have hk' := nk_upd C w h (by omega) hk
  refine ⟨_, stepS C h hu ?_, hk'.weak⟩
  rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [rule]

theorem c_last (C : Ctx E H) {t p nn : ℕ} (w : W E H t)
    (h : At E H t 2 (.cC p 3 nn) (p + 2)) (hu : E.Up t 2) (hk : NK n (p + 2) nn) :
    ∃ nn', At E H (t + 1) 2 (.cC (p + 1) 0 nn') (p + 2) ∧ NK n (p + 2) nn' := by
  have hk' := nk_upd C w h (by omega) hk
  exact ⟨_, stepS C h hu (by simp [rule]), hk'.weak⟩

theorem c_go (C : Ctx E H) {t p nn : ℕ} (w : W E H t)
    (h : At E H t 2 (.cC p 1 nn) (p + 1)) (hu : E.Up t 2) (hk : NK n (p + 1) nn)
    (hs : ((E.see t 2) 0).isSome = true) :
    ∃ nn', NK n (p + 2) nn' ∧ (At E H (t + 1) 2 (.cC p 2 nn') (p + 2) ∨
      (¬ E.Up (t + 1) 2 ∧ E.ActE t ∧ G E H (p + 2))) := by
  have hk' := nk_upd C w h (by omega) hk
  exact ⟨_, hk'.next, stepF C h hu (by simp [rule, hs])⟩

/-! ### Agent 1 misses agent 0 -/

/-- **Agent 1 misses agent 0**: it goes back to the home and the second run starts, unless agent 2
comes to the home before. -/
theorem miss_b (C : Ctx E H) {t p : ℕ} (w : W E H t) (h : At E H t 1 (.cB p 3) p)
    (hg : G E H (p + 1)) (ha : Gone E t)
    (hc : ¬ E.Up t 2 ∨ ∃ nn, NK n (p + 2) nn ∧ At E H t 2 (.cC p 3 nn) (p + 2)) :
    Explored E := by
  have hn := C.hn
  have hs := home_safe C
  have hp : ¬ G E H p := hg.ne (by omega) (by omega) (by omega)
  obtain ⟨z, z1, z2, z3⟩ := nd_surj H (p + 1) (nd H 0 : Fin n)
  have z4 : z ≠ p + 1 := by
    rintro rfl
    exact hs (z3.symm.trans hg)
  obtain ⟨k, hk⟩ : ∃ k, k = p + n - z := ⟨_, rfl⟩
  have hsafe : ∀ s, s ≤ k → ¬ G E H (p + n - s) := fun s hs' =>
    hg.add.ne (by omega) (by omega) (by omega)
  have b0 := stepS C (q' := .back 0) h (h.up C hp) (by simp [rule, gone_seen C ha h hp])
  have hback : ∀ s, s ≤ k → (∀ u, t ≤ u → u < t + 1 + s → W E H u) →
      At E H (t + 1 + s) 1 (.back s) (p + n - s) := by
    intro s
    induction s with
    | zero => exact fun _ _ => b0.congr (nd_add_n H p).symm
    | succ s ih =>
      intro hs' hw
      have h1 := ih (by omega) fun u h1 h2 => hw u h1 (by omega)
      have h2 := w_far C (hw (t + 1 + s) (by omega) (by omega)) h1
        (by rw [← z3]; exact nd_ne (by omega) (by omega) (by omega))
      exact (stepB C (q' := .back (s + 1)) (z' := p + n - (s + 1)) h1
        (h1.up C (hsafe s (by omega))) (by omega) (by simp [rule, h2, isW])).resolve_right
          fun hh => hsafe (s + 1) hs' hh.2.2
  have hnb : ∀ s, t ≤ s → s < t + 1 + k → (∀ u, t ≤ u → u ≤ s → W E H u) → NoB E H s := by
    intro s h1 h2 hw
    rcases Nat.eq_or_lt_of_le h1 with rfl | h3
    · exact noB_q h rfl
    · obtain ⟨v, rfl⟩ : ∃ v, s = t + 1 + v := ⟨s - (t + 1), by omega⟩
      exact noB_z (hback v (by omega) fun u h1 h2 => hw u h1 (by omega))
        (by rw [← z3]; exact nd_ne (by omega) (by omega) (by omega))
  -- the second run
  have start : (∀ s, t ≤ s → s ≤ t + 1 + k → (∀ u, t ≤ u → u ≤ s → W E H u) → NoF E H s) →
      Explored E := by
    intro hnf
    have hw : ∀ s, s ≤ k + 1 → ∀ u, t ≤ u → u ≤ t + s → W E H u := by
      intro s
      induction s with
      | zero =>
        intro _ u h1 h2
        obtain rfl : u = t := by omega
        exact w
      | succ s ih =>
        intro hs' u h1 h2
        have ih' := ih (by omega)
        rcases Nat.lt_or_ge u (t + (s + 1)) with h3 | h3
        · exact ih' u h1 (by omega)
        · obtain rfl : u = t + s + 1 := by omega
          exact w_step C (ih' _ (by omega) le_rfl) (hnf _ (by omega) (by omega) ih')
            (hnb _ (by omega) (by omega) ih')
    have w1 : W E H (t + 1 + k) := hw (k + 1) le_rfl _ (by omega) (by omega)
    have f1 : NoF E H (t + 1 + k) :=
      hnf _ (by omega) le_rfl fun u h1 h2 => hw (k + 1) le_rfl u h1 (by omega)
    have h1 := hback k le_rfl fun u h1 h2 => hw k (by omega) u h1 (by omega)
    rw [show p + n - k = z by omega] at h1
    have h1' := h1.congr z3
    have hu := h1'.up C hs
    have s1 := w_near C w1 h1' (by decide) rfl
    have s3 : (E.see (t + 1 + k) 3) 1 = some (.back k) :=
      meet C (j := 1) w1.1 h1' (by decide) hu rfl
    have s4 : (E.see (t + 1 + k) 4) 1 = some (.back k) :=
      meet C (j := 1) w1.2 h1' (by decide) hu rfl
    have r1 := stepS C (q' := .cr (k + 1) 0 0) h1' hu (by simp [rule, s1, isW])
    have r3 := stepS C (q' := .mk (k + 1) 0 0) w1.1 (w1.1.up C hs)
      (by simp [rule, isF_seen C (i := 3) (by decide) w1.1.2.2 f1, s3, isB])
    have r4 := stepS C (q' := .fr (k + 1) 0 0) w1.2 (w1.2.up C hs) (by simp [rule, s4, isB])
    have hgk : G E H (k + 1) := by
      show nd H (k + 1) = E.g
      rw [← show (nd H (p + 1 + n) : Fin n) = E.g from hg.add]
      have h5 : (H + z) % n = (H + 0) % n := congrArg Fin.val z3
      apply Fin.ext
      show (H + (k + 1)) % n = (H + (p + 1 + n)) % n
      rw [show H + (p + 1 + n) = H + z + (k + 1) by omega, Nat.add_mod (H + z), h5, ← Nat.add_mod]
      congr 1
    exact second_run C hgk (by omega) (by omega)
      ⟨r1.congr (nd_n H).symm, r4.congr (nd_n H).symm, r3, by omega⟩
  rcases hc with hc | ⟨nn, hnk, hc⟩
  · exact start fun s hs' _ _ => noF_d (dn_mono hc hs')
  · have q0 : ¬ G E H (p + 2) := hg.ne (by omega) (by omega) (by omega)
    obtain ⟨n1, c1, k1⟩ := c_last C w hc (hc.up C q0) hnk
    have w1 := w_step C w (noF_q hc rfl) (noB_q h rfl)
    obtain ⟨n2, c2, k2⟩ := c_look C w1 c1 (c1.up C q0) (.inl ⟨rfl, rfl⟩) k1
    obtain ⟨y, y1, y2, y3⟩ := nd_surj H (p + 2) (nd H 0 : Fin n)
    have hbeh : Behind E H (p + 1 + 1) := .inl (by
      rw [show p + 1 + 1 + n - 1 = p + 1 + n by omega]; exact hg.add)
    have y4 : (nd H (p + 1 + 1 + (y - (p + 2))) : Fin n) = nd H 0 := by
      rw [show p + 1 + 1 + (y - (p + 2)) = y by omega]; exact y3
    by_cases hrace : t + 1 + k < t + 2 + 1 + (y - (p + 2))
    · by_contra hio
      refine hio (start fun s h1 h2 hw => ?_)
      rcases Nat.lt_or_ge s (t + 3) with h3 | h3
      · obtain rfl | rfl | rfl : s = t ∨ s = t + 1 ∨ s = t + 2 := by omega
        · exact noF_q hc rfl
        · exact noF_q c1 rfl
        · exact noF_q c2 rfl
      · have w2 := hw (t + 2) (by omega) (by omega)
        obtain ⟨-, n3, -, hwalk⟩ := c_walk C hio w2 c2 k2 ((ha.next C).next C) hbeh
          (k := y - (p + 2)) (by omega) y4
        obtain ⟨v, rfl⟩ : ∃ v, s = t + 2 + 1 + v := ⟨s - (t + 3), by omega⟩
        exact noF_z (hwalk v (by omega) fun u h1 h2 => hw u (by omega) (by omega))
          (by rw [← y4]; exact nd_ne (by omega) (by omega) (by omega))
    · have w2 := w_step C w1 (noF_q c1 rfl) (hnb (t + 1) (by omega) (by omega) fun u h1 h2 => by
          obtain rfl | rfl : u = t ∨ u = t + 1 := by omega
          · exact w
          · exact w1)
      refine miss_c C w2 c2 k2 ((ha.next C).next C) hbeh (k := y - (p + 2)) (by omega) y4 ?_
      intro s h1 h2 hw
      refine hnb s (by omega) (by omega) fun u h3 h4 => ?_
      rcases Nat.lt_or_ge u (t + 2) with h5 | h5
      · obtain rfl | rfl : u = t ∨ u = t + 1 := by omega
        · exact w
        · exact w1
      · exact hw u h5 h4

/-! ### The chain -/

/-- Agent 1 waits in the rounds 0, 1, 2 of a period. -/
theorem b_wait (C : Ctx E H) {t p r : ℕ} (hr : r ≤ 2) (h : At E H t 1 (.cB p r) p) :
    At E H (t + 1) 1 (.cB p (r + 1)) p ∨ (¬ E.Up t 1 ∧ E.ActS t ∧ G E H p) := by
  rcases h.up_or C with h1 | h1
  · exact .inl (stepS C h h1 (by simp only [rule]; rw [ite_eq_left hr]))
  · exact .inr h1

/-- Agent 2 was destroyed at `p + 1` before period `p`. -/
theorem lost_c (C : Ctx E H) {t p : ℕ} (w : W E H t) (a : At E H t 0 (.cA p 0) p)
    (b : At E H t 1 (.cB p 0) p) (c : ¬ E.Up t 2) (hg : G E H (p + 1)) :
    Explored E := by
  have hn := C.hn
  have hp : ¬ G E H p := hg.ne (by omega) (by omega) (by omega)
  have b1 := (b_wait C (by omega) b).resolve_right fun hh => hp hh.2.2
  have b2 := (b_wait C (by omega) b1).resolve_right fun hh => hp hh.2.2
  have b3 := (b_wait C (by omega) b2).resolve_right fun hh => hp hh.2.2
  have w1 := w_step C w (noF_d c) (noB_q b rfl)
  have w2 := w_step C w1 (noF_d (dn_mono c (by omega))) (noB_q b1 rfl)
  have w3 := w_step C w2 (noF_d (dn_mono c (by omega))) (noB_q b2 rfl)
  have g2 : Gone E (t + 1 + 1) := by
    rcases stepF C (q' := .cA p 1) a (a.up C hp) (by simp [rule]) with a1 | ⟨a1, -⟩
    · rcases a1.up_or C with u | ⟨u, -⟩
      · have s : (E.see (t + 1) 0) 2 = none := gone C (j := 2) (dn_mono c (by omega))
        have a2 := stepS C (q' := .halt) a1 u (by simp [rule, s])
        exact .inr ⟨a2.1, a2.2.1, a2.2.2.trans hg⟩
      · exact .inl (dn_mono u (by omega))
    · exact .inl (dn_mono a1 (by omega))
  exact miss_b C w3 b3 hg (g2.next C) (.inl (dn_mono c (by omega)))

theorem r_a1 {p : ℕ} {L : ℕ → Option Q} (h : (L 2).isSome = true) :
    rule (.cA p 1) L = (.cA p 2, none) := by simp only [rule]; simp [h]

theorem r_a3 {p : ℕ} {L : ℕ → Option Q} (h : (L 1).isSome = true) :
    rule (.cA p 3) L = (.cA (p + 1) 0, some 0) := by simp only [rule]; simp [h]

theorem r_b3 {p : ℕ} {L : ℕ → Option Q} (h : (L 0).isSome = true) :
    rule (.cB p 3) L = (.cB (p + 1) 0, some 0) := by simp only [rule]; simp [h]

/-- The start of period `p` of the chain, with all agents alive. -/
structure Ch (E : Sys n) (H t p nn : ℕ) : Prop where
  w : W E H t
  a : At E H t 0 (.cA p 0) p
  b : At E H t 1 (.cB p 0) p
  c : At E H t 2 (.cC p 0 nn) (p + 1)
  k : NK n (p + 1) nn

/-- **One period of the chain.** -/
theorem period (C : Ctx E H) (hio : ¬ Explored E) {t p nn : ℕ} (h : Ch E H t p nn) :
    ∃ nn', Ch E H (t + 4) (p + 1) nn' := by
  have hn := C.hn
  obtain ⟨w, a, b, c, k⟩ := h
  have see : ∀ {t z : ℕ} {i j : Fin 5} {q q' : Q}, At E H t i q z → At E H t j q' z →
      j ≠ i → E.Up t j → ((E.see t i) j.val).isSome = true := by
    intro t z i j q q' h1 h2 h3 h4
    rw [meet C h1 h2 h3 h4 rfl]
    rfl
  have w1 := w_step C w (noF_q c rfl) (noB_q b rfl)
  by_cases g0 : G E H p
  · -- the hole is `p`
    have g1 : ¬ G E H (p + 1) := g0.ne (by omega) (by omega) (by omega)
    have g2 : ¬ G E H (p + 2) := g0.ne (by omega) (by omega) (by omega)
    have hp : 1 ≤ p := by
      by_contra h0
      obtain rfl : p = 0 := by omega
      exact home_safe C g0
    obtain ⟨n1, c1, k1⟩ := c_look C w c (c.up C g1) (.inl ⟨rfl, rfl⟩) k
    have beh1 : Behind E H (p + 1) := .inl (by
      rw [show p + 1 + n - 1 = p + n by omega]; exact g0.add)
    have beh2 : Behind E H (p + 1 + 1) := .inr ⟨by
      rw [show p + 1 + 1 + n - 2 = p + n by omega]; exact g0.add, by omega⟩
    rcases a.up_or C with u0 | ⟨u0, act, -⟩
    · have nact := a.not_act C u0 g0
      have a1 := (stepF C (q' := .cA p 1) a u0 (by simp [rule])).resolve_right fun hh => g1 hh.2.2
      have b1 := (b_wait C (by omega) b).resolve_right fun hh => nact hh.2.1
      have w2 := w_step C w1 (noF_q c1 rfl) (noB_q b1 rfl)
      have a2 := stepS C (q' := .cA p 2) a1 (a1.up C g1)
        (r_a1 (see a1 c1 (by decide) (c1.up C g1)))
      obtain ⟨n2, k2, c2⟩ := c_go C w1 c1 (c1.up C g1) k1 (see c1 a1 (by decide) (a1.up C g1))
      have c2 := c2.resolve_right fun hh => g2 hh.2.2
      obtain ⟨n3, c3, k3⟩ := c_look C w2 c2 (c2.up C g2) (.inr ⟨rfl, rfl⟩) k2
      have a3 := stepB C (q' := .cA p 3) a2 (a2.up C g1) rfl (by simp [rule])
      have b2 := b_wait C (by omega) b1
      have nb2 : NoB E H (t + 1 + 1) := by
        rcases b2 with b2 | b2
        · exact noB_q b2 rfl
        · exact noB_d (dn_mono b2.1 (by omega))
      have w3 := w_step C w2 (noF_q c2 rfl) nb2
      have b3 : At E H (t + 1 + 1 + 1) 1 (.cB p 3) p ∨ (¬ E.Up (t + 1 + 1 + 1) 1) := by
        rcases b2 with b2 | b2
        · rcases b_wait C (by omega) b2 with b3 | b3
          · exact .inl b3
          · exact .inr (dn_mono b3.1 (by omega))
        · exact .inr (dn_mono b2.1 (by omega))
      obtain ⟨n4, c4, k4⟩ := c_last C w3 c3 (c3.up C g2) k3
      have nb3 : NoB E H (t + 1 + 1 + 1) := by
        rcases b3 with b3 | b3
        · exact noB_q b3 rfl
        · exact noB_d b3
      have w4 := w_step C w3 (noF_q c3 rfl) nb3
      by_cases ub : E.Up (t + 1 + 1 + 1) 1
      · have b3 := b3.resolve_right fun hh => hh ub
        have a3 := a3.resolve_right fun hh => At.not_act_prev C b3 g0 hh.2.1
        have ua : E.Up (t + 1 + 1 + 1) 0 :=
          (a3.up_or C).resolve_right fun hh => b3.not_act C ub g0 hh.2.1
        have a4 := (stepF C (q' := .cA (p + 1) 0) a3 ua
          (r_a3 (see a3 b3 (by decide) ub))).resolve_right
            fun hh => g1 hh.2.2
        have b4 := (stepF C (q' := .cB (p + 1) 0) b3 ub
          (r_b3 (see b3 a3 (by decide) ua))).resolve_right
            fun hh => g1 hh.2.2
        exact ⟨n4, w4, a4, b4, c4, k4⟩
      · exfalso
        apply hio
        have ga : Gone E (t + 1 + 1 + 1 + 1) := by
          rcases a3 with a3 | a3
          · by_cases ua : E.Up (t + 1 + 1 + 1) 0
            · have s : (E.see (t + 1 + 1 + 1) 0) 1 = none := gone C (j := 1) ub
              have a4 := stepS C (q' := .halt) a3 ua (by simp [rule, s])
              exact .inr ⟨a4.1, a4.2.1, a4.2.2.trans g0⟩
            · exact .inl (dn_mono ua (by omega))
          · exact .inl (dn_mono a3.1 (by omega))
        have ub4 : ¬ E.Up (t + 1 + 1 + 1 + 1) 1 := dn_mono ub (by omega)
        obtain ⟨n5, c5, k5⟩ := c_look C w4 c4 (c4.up C g2) (.inl ⟨rfl, rfl⟩) k4
        exact miss_c' C (w_step C w4 (noF_q c4 rfl) (noB_d ub4)) c5 k5 (ga.next C) beh2
          (dn_mono ub4 (by omega))
    · exfalso
      apply hio
      have ub : ¬ E.Up t 1 := fun hu => b.not_act C hu g0 act
      exact miss_c' C w1 c1 k1 (.inl (dn_mono u0 (by omega))) beh1 (dn_mono ub (by omega))
  · -- agent 1 is safe in this period
    have b1 := (b_wait C (by omega) b).resolve_right fun hh => g0 hh.2.2
    have b2 := (b_wait C (by omega) b1).resolve_right fun hh => g0 hh.2.2
    have b3 := (b_wait C (by omega) b2).resolve_right fun hh => g0 hh.2.2
    have ub := b3.up C g0
    have a1 := stepF C (q' := .cA p 1) a (a.up C g0) (by simp [rule])
    by_cases g1 : G E H (p + 1)
    · -- the hole is `p + 1`
      have g2 : ¬ G E H (p + 2) := g1.ne (by omega) (by omega) (by omega)
      have beh : Behind E H (p + 1 + 1) := .inl (by
        rw [show p + 1 + 1 + n - 1 = p + 1 + n by omega]; exact g1.add)
      by_cases ua : E.Up (t + 1) 0
      · have a1 := a1.resolve_right fun hh => hh.1 ua
        have uc : E.Up t 2 := by
          by_contra uc
          exact hio (lost_c C w a b uc g1)
        obtain ⟨n1, c1, k1⟩ := c_look C w c uc (.inl ⟨rfl, rfl⟩) k
        have uc1 : E.Up (t + 1) 2 :=
          (c1.up_or C).resolve_right fun hh => a1.not_act C ua g1 hh.2.1
        have w2 := w_step C w1 (noF_q c1 rfl) (noB_q b1 rfl)
        have a2 := stepS C (q' := .cA p 2) a1 ua
          (r_a1 (see a1 c1 (by decide) uc1))
        obtain ⟨n2, k2, c2⟩ := c_go C w1 c1 uc1 k1 (see c1 a1 (by decide) ua)
        have c2 := c2.resolve_right fun hh => g2 hh.2.2
        obtain ⟨n3, c3, k3⟩ := c_look C w2 c2 (c2.up C g2) (.inr ⟨rfl, rfl⟩) k2
        have w3 := w_step C w2 (noF_q c2 rfl) (noB_q b2 rfl)
        rcases a2.up_or C with ua2 | ⟨ua2, -⟩
        · have a3 := (stepB C (q' := .cA p 3) a2 ua2 rfl (by simp [rule])).resolve_right
            fun hh => g0 hh.2.2
          have ua3 := a3.up C g0
          have a4 := stepF C (q' := .cA (p + 1) 0) a3 ua3
            (r_a3 (see a3 b3 (by decide) ub))
          have b4 := stepF C (q' := .cB (p + 1) 0) b3 ub
            (r_b3 (see b3 a3 (by decide) ua3))
          obtain ⟨n4, c4, k4⟩ := c_last C w3 c3 (c3.up C g2) k3
          have w4 := w_step C w3 (noF_q c3 rfl) (noB_q b3 rfl)
          rcases a4 with a4 | ⟨a4, act, -⟩
          · have b4 := b4.resolve_right fun hh => At.not_act_prev C a4 g1 hh.2.1
            exact ⟨n4, w4, a4, b4, c4, k4⟩
          · exfalso
            apply hio
            have b4 : ¬ E.Up (t + 1 + 1 + 1 + 1) 1 := by
              rcases b4 with b4 | b4
              · exact absurd act (At.not_act_prev C b4 g1)
              · exact b4.1
            obtain ⟨n5, c5, k5⟩ := c_look C w4 c4 (c4.up C g2) (.inl ⟨rfl, rfl⟩) k4
            exact miss_c' C (w_step C w4 (noF_q c4 rfl) (noB_d b4)) c5 k5
              (.inl (dn_mono a4 (by omega))) beh (dn_mono b4 (by omega))
        · exact absurd (miss_b C w3 b3 g1 (.inl (dn_mono ua2 (by omega)))
            (.inr ⟨n3, k3, c3⟩)) hio
      · exfalso
        apply hio
        have uc : ¬ E.Up (t + 1) 2 := by
          intro uc
          have hu := up_prev uc.alive
          obtain ⟨n1, c1, -⟩ := c_look C w c hu (.inl ⟨rfl, rfl⟩) k
          rcases a1 with a1 | a1
          · rcases a1.up_or C with h1 | h1
            · exact ua h1
            · exact c1.not_act C uc g1 h1.2.1
          · exact At.not_act_prev C c1 g1 a1.2.1
        have w2 := w_step C w1 (noF_d uc) (noB_q b1 rfl)
        have w3 := w_step C w2 (noF_d (dn_mono uc (by omega))) (noB_q b2 rfl)
        exact miss_b C w3 b3 g1 (.inl (dn_mono ua (by omega))) (.inl (dn_mono uc (by omega)))
    · -- agent 0 is safe in this period
      have a1 := a1.resolve_right fun hh => g1 hh.2.2
      have ua := a1.up C g1
      obtain ⟨n1, c1, k1⟩ := c_look C w c (c.up C g1) (.inl ⟨rfl, rfl⟩) k
      have uc := c1.up C g1
      have w2 := w_step C w1 (noF_q c1 rfl) (noB_q b1 rfl)
      have a2 := stepS C (q' := .cA p 2) a1 ua
        (r_a1 (see a1 c1 (by decide) uc))
      have a3 := (stepB C (q' := .cA p 3) a2 (a2.up C g1) rfl (by simp [rule])).resolve_right
        fun hh => g0 hh.2.2
      have ua3 := a3.up C g0
      have a4 := (stepF C (q' := .cA (p + 1) 0) a3 ua3
        (r_a3 (see a3 b3 (by decide) ub))).resolve_right
          fun hh => g1 hh.2.2
      have b4 := (stepF C (q' := .cB (p + 1) 0) b3 ub
        (r_b3 (see b3 a3 (by decide) ua3))).resolve_right
          fun hh => g1 hh.2.2
      obtain ⟨n2, k2, c2⟩ := c_go C w1 c1 uc k1 (see c1 a1 (by decide) ua)
      -- agent 2 is destroyed at `p + 2` before the next period
      have lost : ∀ s, s ≤ t + 1 + 1 + 1 + 1 → G E H (p + 2) → ¬ E.Up s 2 →
          W E H (t + 1 + 1 + 1 + 1) → Explored E := fun s hs hg hd w4 =>
        lost_c C w4 a4 b4 (dn_mono hd hs) hg
      rcases c2 with c2 | ⟨c2, -, g2⟩
      · rcases c2.up_or C with u2 | ⟨u2, -, g2⟩
        · obtain ⟨n3, c3, k3⟩ := c_look C w2 c2 u2 (.inr ⟨rfl, rfl⟩) k2
          have w3 := w_step C w2 (noF_q c2 rfl) (noB_q b2 rfl)
          have w4 := w_step C w3 (noF_q c3 rfl) (noB_q b3 rfl)
          rcases c3.up_or C with u3 | ⟨u3, -, g2⟩
          · obtain ⟨n4, c4, k4⟩ := c_last C w3 c3 u3 k3
            exact ⟨n4, w4, a4, b4, c4, k4⟩
          · exact absurd (lost _ (by omega) g2 u3 w4) hio
        · have w3 := w_step C w2 (noF_d u2) (noB_q b2 rfl)
          have w4 := w_step C w3 (noF_d (dn_mono u2 (by omega))) (noB_q b3 rfl)
          exact absurd (lost _ (by omega) g2 u2 w4) hio
      · have w3 := w_step C w2 (noF_d c2) (noB_q b2 rfl)
        have w4 := w_step C w3 (noF_d (dn_mono c2 (by omega))) (noB_q b3 rfl)
        exact absurd (lost _ (by omega) g2 c2 w4) hio

/-- **The protocol explores every ring.** -/
theorem explores (C : Ctx E H) : Explored E := by
  by_contra hio
  have hn := C.hn
  have hs := home_safe C
  have i0 := C.start
  have a0 : At E H 0 0 (.pre 0) 0 := i0 0
  have b0 : At E H 0 1 (.pre 1) 0 := i0 1
  have d0 : At E H 0 2 (.pre 2) 0 := i0 2
  have w0 : W E H 0 := ⟨i0 3, i0 4⟩
  have a1 := stepS C (q' := .cA 0 0) a0 (a0.up C hs) rfl
  have b1 := stepS C (q' := .cB 0 0) b0 (b0.up C hs) rfl
  have d1 := stepF C (q' := .cC 0 0 0) d0 (d0.up C hs) rfl
  have w1 := w_step C w0 (noF_q d0 rfl) (noB_q b0 rfl)
  have key : ∀ p, ∃ nn, Ch E H (1 + 4 * p) p nn := by
    intro p
    induction p with
    | zero =>
      rcases d1 with d1 | d1
      · exact ⟨0, w1, a1, b1, d1, .inl ⟨rfl, by omega⟩⟩
      · exact absurd (lost_c C w1 a1 b1 d1.1 d1.2.2) hio
    | succ p ih =>
      obtain ⟨nn, h⟩ := ih
      exact period C hio h
  apply hio
  intro y _ T
  obtain ⟨z, -, -, h3⟩ := nd_surj H 0 y
  obtain ⟨nn, h⟩ := key (z + n * T)
  have hT : T ≤ n * T := Nat.le_mul_of_pos_left T (by omega)
  exact ⟨_, by omega, 1, h.b.1, h.b.2.2.trans ((nd_mul z T).trans h3)⟩
end Run

/-! ## Facts of the engine for honest agents -/

section Engine

open MobilityMatters.Assemble.GrayHole

variable {n D : ℕ} {E : Env n D 5} {t : ℕ} {c : Config n 5} {i : Fin 5}

theorem up_iff (hB : E.B = ∅) :
    E.up t c i = true ↔ c.alive i = true ∧ ¬ (E.active t = true ∧ c.pos i = E.g) := by
  by_cases h1 : c.alive i = true <;> by_cases h2 : E.active t = true <;>
    by_cases h3 : c.pos i = E.g <;> simp_all [Env.up]

theorem round_pos (hu : E.up t c i = true) : (E.round t c).pos i = (E.dest t c i).1 := by
  show (if E.up t c i = true then _ else _) = _
  exact ite_eq_left hu

theorem round_pos_move (hB : E.B = ∅) (hu : E.up t c i = true) :
    (E.round t c).pos i = (moveTo E.G (c.pos i) (c.entry i) (E.res t c i).2.move).1 := by
  rw [round_pos hu]
  unfold Env.dest
  rw [ite_eq_right (by simp [hB])]

theorem round_state (hB : E.B = ∅) (hu : E.up t c i = true) :
    (E.round t c).state i = (E.res t c i).1 := by
  show (if E.honestUp t c i = true then _ else _) = _
  exact ite_eq_left (by simp [Env.honestUp, hu, hB])

theorem round_alive (hB : E.B = ∅) : (E.round t c).alive i = true ↔
    E.up t c i = true ∧ ¬ (E.active t = true ∧ (E.round t c).pos i = E.g) := by
  have h : (E.round t c).alive i = (E.up t c i &&
    (decide (i ∈ E.B) || !E.active t || decide ((E.dest t c i).1 ≠ E.g))) := rfl
  by_cases hu : E.up t c i = true
  · rw [h, round_pos hu]
    by_cases h2 : E.active t = true <;> by_cases h3 : (E.dest t c i).1 = E.g <;> simp_all
  · simp [h, hu]

/-- The hole erases only when it is active. -/
theorem active_of_erasing (h : E.erasing t = true) : E.active t = true := by
  unfold Env.erasing at h
  unfold Env.active
  split at h <;> simp_all

theorem leads_move [NeZero n] (hr : OrientedRing E.G) {H z z' : ℕ} {a : Option ℕ}
    (h : Leads a z z') (e : Option ℕ) : (moveTo E.G (nd H z) e a).1 = nd H z' := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact move_fwd hr _ _ _
  · exact move_bwd hr _ _ _

theorem find_some {α β : Type*} {l : List α} {P : α → Bool} {f : α → β} {x : β}
    (h1 : ∃ p ∈ l, P p = true) (h2 : ∀ p ∈ l, P p = true → f p = x) :
    (l.find? P).map f = some x := by
  cases hf : l.find? P with
  | none =>
    obtain ⟨p, hp, h⟩ := h1
    exact absurd h (List.find?_eq_none.1 hf p hp)
  | some p =>
    show some (f p) = some x
    rw [h2 p (List.mem_of_find?_eq_some hf) (List.find?_some hf)]

theorem find_none {α β : Type*} {l : List α} {P : α → Bool} {f : α → β}
    (h : ∀ p ∈ l, ¬ P p = true) : (l.find? P).map f = none := by
  rw [List.find?_eq_none.2 h]
  rfl

/-- The instance with three nodes and five agents at the home `0`. -/
def inst5 : GHInst :=
  { inst 3 le_rfl with
    k := 5
    start := fun _ => ⟨0, by decide⟩
    start_safe := fun _ => by simp [inst] }

end Engine

end MobilityMatters.Survey.GrayHoleExploration.RingUnknownFive
