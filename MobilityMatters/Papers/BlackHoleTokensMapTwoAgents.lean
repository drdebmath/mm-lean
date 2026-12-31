module

public import MobilityMatters.Papers.BlackHoleMapTwoAgents

@[expose] public section

/-!
# Two agents with a map and four tokens each locate the black hole

In the papers' asynchronous model (`Papers/BlackHoleModel.lean`) with **tokens** instead of
whiteboards ([Flocchini2012PingPong], [Dobrev2006Searching] §2.1: a node holds a number of
identical tokens, an agent may drop tokens it carries or pick up tokens lying there, in one
atomic action), two agents that know the graph (the map) solve black hole search on every
port-labelled graph `G` with an st-numbering `S` from the home base `h`, using **four tokens
each**, whatever the size of the graph: `tokProto_solves`.

The whiteboard protocol of `BlackHoleMapTwoAgents.lean` reports the two counts of explored
nodes on the home base's whiteboard; a node holding at most the team's `8` tokens cannot hold
a count.  Here the counts are written **in the graph**, as the position of a token.

## The protocol

Agent `i` explores its order `ord i 0, ord i 1, …` of the st-numbering (`seq` forwards for
agent `0`, backwards for agent `1`), as in `BlackHoleMapTwoAgents`; every trip follows the
map's port path `path S j k` from `h` to `ord j k` through `h` and the first `k` nodes of the
order `j`, and back along its reverse.  Its count `c` is the number of nodes of its order it
has found safe, and its **tokens** say so:

* its **frontier marker**, one token on `ord i (c - 1)` (none while `c = 0`);
* its **home flag**, `wt i = i + 1` tokens on `h` once `c ≥ 1` (so the home base holds
  `[c₀ ≥ 1] + 2 [c₁ ≥ 1]` tokens, and each agent reads the other's flag there).

One round, from `h` with count `c`:
1. **read** the other's count `a`: if its flag is absent, `a = 0`; otherwise walk to
   `ord (oth i) 0, ord (oth i) 1, …` (each through the other's explored region) while no
   marker lies there; the first marker found, on `ord (oth i) (a - 1)`, gives `a`;
2. **decide** at `h`: if `m - 1 ≤ c + a` (`m` nodes besides `h`) stop, reporting the path to
   `ord i c`; otherwise
3. **trip** to `ord i c`; if it survives, drop a new marker there and come back;
4. if `c = 0` drop the home flag; otherwise **pick** the old marker up from `ord i (c - 1)`;
   then `c := c + 1`.

## Why at most one agent dies

The black hole is `ord i (mm i)`, and `mm 0 + mm 1 = m - 1`.  An agent is **committed**
(`Com`) when `c = mm i` and it has decided (or will decide) to go, from a read `a < mm (oth i)`.
A committed agent has finished moving its markers, so its tokens are *final*: one marker on
`ord i (mm i - 1)` and the flag.  An agent reading a final layout finds `a = mm`, so it
never commits against a committed agent: the reading that would commit it must find a marker
below `mm (oth i) - 1`, or no flag, and there is none.  A reader walks only on nodes the other
has found safe: it goes past a node only when no marker lies there, and the other drops its
new marker before it picks up the old one.

## The proof

The invariant (`Inv`): the facts of each agent (`AgOK`: position on its trip, the read so far
is at most the other's count `E`), the **token layout** (the tokens on every node are those
of the two agents' markers and flags, `tok`), and not both committed.  Liveness: every action
of a live, unstopped agent increases a bounded measure (`mu`).  Every state uses at most `4`
tokens (`used`), and each action changes the tokens on its node by exactly the change of
`used`, so the protocol is played with tokens without ever lacking one
(`BlackHoleTokensMapTwoAgents` is used through `Assemble.BlackHole.tokenize` in
`Survey/BlackHoleSearch/GeneratedTokensMap.lean`).
-/

namespace MobilityMatters.Papers.BlackHoleTokensMapTwoAgents

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel
open MobilityMatters.Papers.BlackHoleStNumbering
open MobilityMatters.Papers.BlackHoleMapTwoAgents (ord path len u dist portAt port_lemma len_pos
  u_zero u_len dist_le mm mm_lt mm_sum ord_eq_b_iff u_eq_b_iff Lsum len_le_Lsum follow_path
  idx_lt ord_mem ord_ne_h path_spec)
open MobilityMatters.Papers.BlackHoleRingTwoAgents (oth oth_ne oth_oth fin2_cases)

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {V : Type*} [DecidableEq V] {D : ℕ}

/-! ## The states -/

/-- The phase of an agent. -/
inductive Ph where
  /-- reading the other's count, stage `k` (`k = 0`: its flag at `h`; `k ≥ 1`: the round
  trip to `ord (oth i) (k - 1)`, no marker found yet) -/
  | rd (k : ℕ)
  /-- stage `k` found the other's marker: the other's count is `k` (walking back) -/
  | fd (k : ℕ)
  /-- at `h`, deciding with the other's count `a` -/
  | dec (a : ℕ)
  /-- the round trip to `ord i c`, dropping a new marker there -/
  | trip
  /-- the round trip to `ord i (c - 1)`, picking up the old marker -/
  | pick
  deriving DecidableEq

/-- The state of an agent: identifier, count, phase, and the number of actions done in the
current round trip. -/
structure St where
  /-- agent `0` explores `seq` forwards, agent `1` backwards -/
  id : Fin 2
  /-- the number of nodes of its order found safe -/
  c : ℕ
  /-- the phase -/
  ph : Ph
  /-- the number of actions done in the current round trip -/
  d : ℕ
  deriving DecidableEq

/-- The weight of the home flag of agent `i`. -/
def wt (i : Fin 2) : ℕ := i.val + 1

/-- The home flag of agent `i` lies in the count `x` of tokens of the home base
(`x = [c₀ ≥ 1] + 2 [c₁ ≥ 1]`). -/
def hasH (i : Fin 2) (x : ℕ) : Bool := if i.val = 0 then decide (x % 2 = 1) else decide (2 ≤ x)

/-! ## The round trips -/

section Trips

variable {G : PortGraph V D} {h : V} (S : StNumbering G h)

/-- The target of the current round trip: the order and the index of its far end. -/
def tgt (s : St) : Option (Fin 2 × ℕ) :=
  match s.ph with
  | .rd (k + 1) => some (oth s.id, k)
  | .fd (k + 1) => some (oth s.id, k)
  | .trip => some (s.id, s.c)
  | .pick => some (s.id, s.c - 1)
  | _ => none

/-- The length of the path of the current round trip (`0` at home). -/
noncomputable def Ln (s : St) : ℕ :=
  match tgt s with
  | some (j, k) => len S j k
  | none => 0

/-- The node after `n` steps of the path of the current round trip. -/
noncomputable def U (s : St) (n : ℕ) : V :=
  match tgt s with
  | some (j, k) => u S j k n
  | none => h

/-- The port of the action `d` of the current round trip. -/
noncomputable def pW (s : St) (d : ℕ) : Option (Fin D) :=
  match tgt s with
  | some (j, k) => portAt S j k d
  | none => none

lemma Ln_of (s : St) {j : Fin 2} {k : ℕ} (ht : tgt s = some (j, k)) : Ln S s = len S j k := by
  simp [Ln, ht]

lemma U_of (s : St) {j : Fin 2} {k : ℕ} (ht : tgt s = some (j, k)) (n : ℕ) :
    U S s n = u S j k n := by
  simp [U, ht]

lemma pW_of (s : St) {j : Fin 2} {k : ℕ} (ht : tgt s = some (j, k)) (d : ℕ) :
    pW S s d = portAt S j k d := by
  simp [pW, ht]

lemma Ln_none (s : St) (ht : tgt s = none) : Ln S s = 0 := by simp [Ln, ht]

lemma U_none (s : St) (ht : tgt s = none) (n : ℕ) : U S s n = h := by simp [U, ht]

lemma U_zero (s : St) : U S s 0 = h := by
  unfold U; split <;> simp [u_zero]

lemma tgt_rd (s : St) (k : ℕ) (hs : s.ph = .rd (k + 1)) : tgt s = some (oth s.id, k) := by
  simp [tgt, hs]

lemma tgt_fd (s : St) (k : ℕ) (hs : s.ph = .fd (k + 1)) : tgt s = some (oth s.id, k) := by
  simp [tgt, hs]

lemma tgt_trip (s : St) (hs : s.ph = .trip) : tgt s = some (s.id, s.c) := by
  simp [tgt, hs]

lemma tgt_pick (s : St) (hs : s.ph = .pick) : tgt s = some (s.id, s.c - 1) := by
  simp [tgt, hs]

lemma tgt_rd0 (s : St) (hs : s.ph = .rd 0) : tgt s = none := by simp [tgt, hs]

lemma tgt_fd0 (s : St) (hs : s.ph = .fd 0) : tgt s = none := by simp [tgt, hs]

lemma tgt_dec (s : St) (a : ℕ) (hs : s.ph = .dec a) : tgt s = none := by simp [tgt, hs]

/-- The target depends only on the identifier, the count and the phase. -/
lemma tgt_congr {s s' : St} (h1 : s'.id = s.id) (h2 : s'.c = s.c) (h3 : s'.ph = s.ph) :
    tgt s' = tgt s := by
  simp [tgt, h1, h2, h3]

lemma Ln_congr {s s' : St} (h1 : s'.id = s.id) (h2 : s'.c = s.c) (h3 : s'.ph = s.ph) :
    Ln S s' = Ln S s := by simp [Ln, tgt_congr h1 h2 h3]

lemma U_congr {s s' : St} (h1 : s'.id = s.id) (h2 : s'.c = s.c) (h3 : s'.ph = s.ph) (n : ℕ) :
    U S s' n = U S s n := by simp [U, tgt_congr h1 h2 h3]

lemma pW_congr {s s' : St} (h1 : s'.id = s.id) (h2 : s'.c = s.c) (h3 : s'.ph = s.ph) (n : ℕ) :
    pW S s' n = pW S s n := by simp [pW, tgt_congr h1 h2 h3]

end Trips

/-! ## The protocol -/

section Protocol

variable {G : PortGraph V D} {h : V} (S : StNumbering G h)

/-- The state after the action at the far end of a round trip (reading the tokens `x` there):
a reader that finds a marker records it. -/
def farSt (s : St) (x : ℕ) : St :=
  match s.ph with
  | .rd k => if 1 ≤ x then { s with ph := .fd k, d := s.d + 1 } else { s with d := s.d + 1 }
  | _ => { s with d := s.d + 1 }

/-- The tokens left at the far end of a round trip: a trip drops its new marker, a pick takes
the old one. -/
def farW (s : St) (x : ℕ) : ℕ :=
  match s.ph with
  | .trip => x + 1
  | .pick => x - 1
  | _ => x

/-- The action at home (`x`: the tokens on `h`). -/
noncomputable def endAct (s : St) (x : ℕ) : St × ℕ × Action D :=
  match s.ph with
  | .rd 0 => if hasH (oth s.id) x then ({ s with ph := .rd 1, d := 0 }, x, .wait)
      else ({ s with ph := .dec 0, d := 0 }, x, .wait)
  | .rd (k + 1) => ({ s with ph := .rd (k + 2), d := 0 }, x, .wait)
  | .fd 0 => (s, x, .wait)
  | .fd (k + 1) => ({ s with ph := .dec (k + 1), d := 0 }, x, .wait)
  | .dec a => if S.seq.length - 1 ≤ s.c + a then (s, x, .stop (path S s.id s.c))
      else ({ s with ph := .trip, d := 0 }, x, .wait)
  | .trip => if s.c = 0 then ({ s with c := 1, ph := .rd 0, d := 0 }, x + wt s.id, .wait)
      else ({ s with ph := .pick, d := 0 }, x, .wait)
  | .pick => ({ s with c := s.c + 1, ph := .rd 0, d := 0 }, x, .wait)

/-- **One atomic action** (`x`: the number of tokens on the node): on a round trip, the next
port (with the reading, the drop or the pick at the far end); at home, `endAct`. -/
noncomputable def actF (s : St) (x : ℕ) : St × ℕ × Action D :=
  if s.d < 2 * Ln S s then
    match pW S s s.d with
    | some p => if s.d = Ln S s then (farSt s x, farW s x, .go p)
        else ({ s with d := s.d + 1 }, x, .go p)
    | none => (s, x, .wait)
  else endAct S s x

/-- **The protocol** (internal form): the whiteboard of a node is its number of tokens. -/
noncomputable def tokProto : Protocol St ℕ D where
  init k := ⟨⟨k % 2, Nat.mod_lt _ (by norm_num)⟩, 0, .rd 0, 0⟩
  board0 := 0
  act s v := actF S s v.board

end Protocol

/-! ## The tokens of an agent -/

section Tokens

variable {G : PortGraph V D} {h : V} (S : StNumbering G h)

/-- The home flag. -/
def hT (s : St) : ℕ := if 1 ≤ s.c then wt s.id else 0

/-- The old marker, on `ord i (c - 1)`, is still there. -/
def OldM (s : St) : Prop := 1 ≤ s.c ∧ ¬ (s.ph = .pick ∧ len S s.id (s.c - 1) < s.d)

/-- The new marker, on `ord i c`, is there. -/
def NewM (s : St) : Prop := (s.ph = .trip ∧ len S s.id s.c < s.d) ∨ s.ph = .pick

noncomputable instance (s : St) : Decidable (OldM S s) := by unfold OldM; infer_instance

noncomputable instance (s : St) : Decidable (NewM S s) := by unfold NewM; infer_instance

/-- The tokens of the agent in state `s` on the node `y`. -/
noncomputable def tok (s : St) (y : V) : ℕ :=
  (if y = h then hT s else 0) + (if OldM S s ∧ y = ord S s.id (s.c - 1) then 1 else 0) +
    (if NewM S s ∧ y = ord S s.id s.c then 1 else 0)

/-- The tokens the agent in state `s` has put down. -/
noncomputable def used (s : St) : ℕ :=
  hT s + (if OldM S s then 1 else 0) + (if NewM S s then 1 else 0)

/-- The number of nodes of its order the agent has found safe, its new marker included:
what a reader may learn. -/
noncomputable def E (s : St) : ℕ := s.c + (if NewM S s then 1 else 0)

lemma hT_le (s : St) : hT s ≤ 2 := by
  unfold hT wt; split_ifs <;> omega

lemma used_le (s : St) : used S s ≤ 4 := by
  have := hT_le s
  unfold used; split_ifs <;> omega

end Tokens

/-! ## The nodes of the two orders -/

section Index

variable {G : PortGraph V D} {h : V} (S : StNumbering G h)

/-- The index in `seq` of the `j`-th node of the order of agent `i`. -/
def ix (i : Fin 2) (j : ℕ) : ℕ := if i.val = 0 then j else S.seq.length - 1 - j

lemma ord_eq_getElem (i : Fin 2) {j : ℕ} (hj : j < S.seq.length) :
    ord S i j = S.seq[ix S i j]'(by unfold ix; split_ifs <;> omega) := by
  unfold ord ix
  split_ifs
  · rw [List.getD_eq_getElem _ _ hj]
  · rw [List.getD_eq_getElem _ _ (by omega)]

lemma ord_eq_iff (i i' : Fin 2) {j j' : ℕ} (hj : j < S.seq.length) (hj' : j' < S.seq.length) :
    ord S i j = ord S i' j' ↔ ix S i j = ix S i' j' := by
  rw [ord_eq_getElem S i hj, ord_eq_getElem S i' hj']
  exact S.nodup.getElem_inj_iff

/-- The nodes of one order are distinct. -/
lemma ord_inj (i : Fin 2) {j j' : ℕ} (hj : j < S.seq.length) (hj' : j' < S.seq.length) :
    ord S i j = ord S i j' ↔ j = j' := by
  rw [ord_eq_iff S i i hj hj']
  unfold ix; split_ifs <;> omega

/-- A node of one order is a node of the other only at mirrored indices. -/
lemma ord_oth_ne (i : Fin 2) {j j' : ℕ} (hj : j < S.seq.length) (hj' : j' < S.seq.length)
    (hne : j + j' ≠ S.seq.length - 1) : ord S i j ≠ ord S (oth i) j' := by
  rw [Ne, ord_eq_iff S i (oth i) hj hj']
  fin_cases i <;> simp [ix, oth] <;> omega

end Index

/-! ## The tokens on a node -/

section Layout

variable {G : PortGraph V D} {h : V} (S : StNumbering G h)

lemma tok_h (s : St) (hc : s.c < S.seq.length) : tok S s h = hT s := by
  unfold tok
  have h1 : OldM S s → h ≠ ord S s.id (s.c - 1) := fun hO hh =>
    ord_ne_h S (i := s.id) (j := s.c - 1) (by omega) hh.symm
  have h2 : h ≠ ord S s.id s.c := fun hh => ord_ne_h S (i := s.id) hc hh.symm
  by_cases hO : OldM S s
  · simp [h1 hO, h2]
  · simp [hO, h2]

lemma tok_own (s : St) (hc : s.c < S.seq.length) {k : ℕ} (hk : k < S.seq.length) :
    tok S s (ord S s.id k) = (if OldM S s ∧ k = s.c - 1 then 1 else 0) +
      (if NewM S s ∧ k = s.c then 1 else 0) := by
  unfold tok
  have h0 : ord S s.id k ≠ h := ord_ne_h S hk
  have e1 : OldM S s → (ord S s.id k = ord S s.id (s.c - 1) ↔ k = s.c - 1) := fun hO =>
    ord_inj S s.id hk (by have := hO.1; omega)
  have e2 : ord S s.id k = ord S s.id s.c ↔ k = s.c := ord_inj S s.id hk hc
  by_cases hO : OldM S s
  · simp only [h0, ↓reduceIte, hO, true_and, e1 hO, e2, zero_add]
  · simp only [h0, ↓reduceIte, hO, false_and, e2, zero_add]

lemma tok_oth (s : St) (hc : s.c < S.seq.length) {k : ℕ} (hk : k < S.seq.length)
    (h1 : OldM S s → (s.c - 1) + k ≠ S.seq.length - 1)
    (h2 : NewM S s → s.c + k ≠ S.seq.length - 1) :
    tok S s (ord S (oth s.id) k) = 0 := by
  unfold tok
  have h0 : ord S (oth s.id) k ≠ h := ord_ne_h S hk
  have e2 : NewM S s → ord S (oth s.id) k ≠ ord S s.id s.c := fun hN hh =>
    ord_oth_ne S s.id hc hk (h2 hN) hh.symm
  have e1 : OldM S s → ord S (oth s.id) k ≠ ord S s.id (s.c - 1) := fun hO hh =>
    ord_oth_ne S s.id (by have := hO.1; omega) hk (h1 hO) hh.symm
  by_cases hO : OldM S s <;> by_cases hN : NewM S s <;>
    simp [h0, hO, hN, e1, e2]

/-- Reading the home base: the other's flag lies there exactly when its count is not `0`. -/
lemma hasH_iff (s so : St) (hid : so.id = oth s.id) :
    hasH (oth s.id) (hT s + hT so) = true ↔ 1 ≤ so.c := by
  unfold hasH hT
  rw [hid]
  rcases fin2_cases s.id 0 with h0 | h0
  · rw [h0]
    by_cases h1 : 1 ≤ s.c <;> by_cases h2 : 1 ≤ so.c <;> simp [h1, h2, wt, oth]
  · rw [h0]
    by_cases h1 : 1 ≤ s.c <;> by_cases h2 : 1 ≤ so.c <;> simp [h1, h2, wt, oth]

end Layout

/-! ## The invariant -/

section Inv

variable {G : PortGraph V D} {h : V} (S : StNumbering G h) (b : V)

/-- The configurations. -/
abbrev Cfg (V : Type*) (D : ℕ) := Config V St ℕ D 2

/-- Agent `i` is **committed**: it is at its black hole count and it goes (or has gone, or
will go) into the black hole, having read a count of the other below the other's. -/
def Com (i : Fin 2) (s : St) : Prop :=
  s.c = mm S b i ∧ (s.ph = .trip ∨ (∃ a, s.ph = .dec a ∧ a < mm S b (oth i)) ∨
    (∃ k, s.ph = .fd k ∧ k < mm S b (oth i)))

/-- The facts about agent `i`, in state `s`, status `st`, at node `x`, the other agent being in
state `so`. -/
structure AgOK (i : Fin 2) (s : St) (st : Status D) (x : V) (so : St) : Prop where
  hid : s.id = i
  hc : s.c ≤ mm S b i
  hd : s.d ≤ 2 * Ln S s
  hW : tgt s = none → s.d = 0
  hfd0 : s.ph ≠ .fd 0
  hpick : s.ph = .pick → 1 ≤ s.c ∧ s.c < mm S b i
  htrip : s.ph = .trip → s.c = mm S b i → s.d ≤ len S i s.c
  hhere : st = .here → x = U S s (dist (Ln S s) s.d) ∧
    (s.ph = .trip → s.c = mm S b i → s.d < len S i s.c)
  htr : ∀ p, st = .transit p → 1 ≤ s.d ∧ pW S s (s.d - 1) = some p ∧
    x = U S s (dist (Ln S s) (s.d - 1))
  hdead : st = .dead → s.ph = .trip ∧ s.c = mm S b i
  hdone : ∀ o, st = .done o → x = h ∧ o = path S i s.c ∧ s.c = mm S b i
  hrd : ∀ k, s.ph = .rd (k + 1) → (s.d ≤ Ln S s → k + 1 ≤ E S so) ∧
    (Ln S s < s.d → k + 2 ≤ E S so)
  hfd : ∀ k, s.ph = .fd k → k ≤ E S so
  hdec : ∀ a, s.ph = .dec a → a ≤ E S so

/-- The facts about agent `i` in `c`. -/
def AgOf (c : Cfg V D) (i : Fin 2) : Prop :=
  AgOK S b i (c.state i) (c.status i) (c.pos i) (c.state (oth i))

/-- **The invariant**: the facts of both agents, the token layout, and not both committed. -/
def Inv (c : Cfg V D) : Prop :=
  (∀ i, AgOf S b c i) ∧ (∀ y, c.board y = tok S (c.state 0) y + tok S (c.state 1) y) ∧
    ¬ (Com S b 0 (c.state 0) ∧ Com S b 1 (c.state 1))

variable {S b}

lemma AgOK.mono {i : Fin 2} {s : St} {st : Status D} {x : V} {so so' : St}
    (hA : AgOK S b i s st x so) (hE : E S so ≤ E S so') : AgOK S b i s st x so' :=
  { hA with
    hrd := fun k hk => ⟨fun h1 => ((hA.hrd k hk).1 h1).trans hE,
      fun h1 => ((hA.hrd k hk).2 h1).trans hE⟩
    hfd := fun k hk => (hA.hfd k hk).trans hE
    hdec := fun a ha => (hA.hdec a ha).trans hE }

/-- The new marker exists only below the black hole. -/
lemma AgOK.newM_lt {i : Fin 2} {s : St} {st : Status D} {x : V} {so : St}
    (hA : AgOK S b i s st x so) (hN : NewM S s) : s.c < mm S b i := by
  have hc := hA.hc
  rcases hN with ⟨htp, hlt⟩ | hp
  · by_contra hcon
    have := hA.htrip htp (by omega)
    rw [← hA.hid] at this
    omega
  · exact (hA.hpick hp).2

lemma AgOK.E_le {i : Fin 2} {s : St} {st : Status D} {x : V} {so : St}
    (hA : AgOK S b i s st x so) : E S s ≤ mm S b i := by
  unfold E
  by_cases hN : NewM S s
  · have := hA.newM_lt hN; simp [hN]; omega
  · simp [hN]; exact hA.hc

/-- A committed agent has its final tokens: no new marker, the old one in place. -/
lemma AgOK.com_final {i : Fin 2} {s : St} {st : Status D} {x : V} {so : St}
    (hA : AgOK S b i s st x so) (hC : Com S b i s) :
    ¬ NewM S s ∧ (OldM S s ↔ 1 ≤ s.c) := by
  obtain ⟨hcm, hph⟩ := hC
  have hnp : s.ph ≠ .pick := by
    rcases hph with h1 | ⟨a, h1, -⟩ | ⟨k, h1, -⟩ <;> rw [h1] <;> simp
  refine ⟨?_, ?_⟩
  · rintro (⟨htp, hlt⟩ | hp)
    · have := hA.htrip htp hcm; rw [← hA.hid] at this; omega
    · exact hnp hp
  · unfold OldM; simp [hnp]

end Inv

/-! ## Reading the other's tokens -/

section Read

variable {G : PortGraph V D} {h : V} {S : StNumbering G h} {b : V}

/-- On a node of the other's order below its count, only the other's tokens lie. -/
lemma read_tok (hb : b ≠ h) {j : Fin 2} {s so : St} {st st' : Status D} {x x' : V} {s2 : St}
    (hA : AgOK S b j s st x so) (hAo : AgOK S b (oth j) so st' x' s2) {k : ℕ}
    (hk : k + 1 ≤ E S so) :
    tok S s (ord S (oth j) k) = 0 ∧
      tok S so (ord S (oth j) k) = (if OldM S so ∧ k = so.c - 1 then 1 else 0) +
        (if NewM S so ∧ k = so.c then 1 else 0) := by
  have hsum := mm_sum S hb j
  have hmj := mm_lt S hb j
  have hmo := mm_lt S hb (oth j)
  have hEo := hAo.E_le
  have hc := hA.hc
  have hco := hAo.hc
  have hid := hA.hid
  have hido := hAo.hid
  refine ⟨?_, ?_⟩
  · rw [← hid]
    refine tok_oth S s (by omega) (by omega) (fun hO => ?_) (fun hN => ?_)
    · have := hO.1; omega
    · have := hA.newM_lt hN; omega
  · rw [← hido]
    exact tok_own S so (by omega) (by omega)

/-- A reader that finds no marker on the other's `k`-th node learns that the other found its
`k + 1`-th node safe. -/
lemma absent_next {so : St} {k : ℕ} (hk : k + 1 ≤ E S so)
    (h0 : (if OldM S so ∧ k = so.c - 1 then 1 else 0) +
      (if NewM S so ∧ k = so.c then 1 else 0) = 0) : k + 2 ≤ E S so := by
  unfold E at hk ⊢
  by_cases hN : NewM S so
  · simp only [hN, true_and, ↓reduceIte] at hk h0 ⊢
    split_ifs at h0 with h1 h2 <;> omega
  · have hnp : so.ph ≠ .pick := fun hp => hN (Or.inr hp)
    simp only [hN, false_and, ↓reduceIte, add_zero] at hk h0 ⊢
    have hO : OldM S so := ⟨by omega, fun hh => hnp hh.1⟩
    simp only [hO, true_and] at h0
    split_ifs at h0 with h1 <;> omega

/-- A committed agent has no marker below its last safe node. -/
lemma com_absent {i : Fin 2} {so : St} {st : Status D} {x : V} {s2 : St}
    (hA : AgOK S b i so st x s2) (hC : Com S b i so) {k : ℕ} (hk : k + 1 < mm S b i) :
    (if OldM S so ∧ k = so.c - 1 then 1 else 0) + (if NewM S so ∧ k = so.c then 1 else 0) = 0 := by
  obtain ⟨hN, -⟩ := hA.com_final hC
  have hcm := hC.1
  simp only [hN, false_and, ↓reduceIte, add_zero]
  split_ifs with h1
  · omega
  · rfl

end Read

/-! ## The measure -/

section Measure

variable {G : PortGraph V D} {h : V} (S : StNumbering G h)

/-- The rank of a phase, within a count. -/
def rank (m : ℕ) (s : St) : ℕ :=
  match s.ph with
  | .rd k => k
  | .fd k => k
  | .dec _ => m + 1
  | .trip => m + 2
  | .pick => m + 3

/-- The position of an agent in its round trip. -/
def tau (s : St) : Status D → ℕ
  | .here => 2 * s.d
  | .transit _ => 2 * s.d - 1
  | _ => 0

/-- **The measure**. -/
noncomputable def mu (s : St) (st : Status D) : ℕ :=
  s.c * ((S.seq.length + 4) * (4 * Lsum S + 4)) + rank S.seq.length s * (4 * Lsum S + 4) +
    tau s st

/-- The agent has stopped or is dead. -/
def Term (st : Status D) : Prop := st = .dead ∨ ∃ o, st = .done o

end Measure

/-! ## One step: what it must achieve -/

section Good

variable {G : PortGraph V D} {h : V} (S : StNumbering G h) (b : V)

/-- What a step of agent `j` must achieve: its new facts, its count `E` does not go down, the
tokens change by its own tokens, it commits only when the other is not committed, the tokens
it puts down change by the tokens on its node, and progress. -/
def Good (c c' : Cfg V D) (j : Fin 2) : Prop :=
  AgOK S b j (c'.state j) (c'.status j) (c'.pos j) (c.state (oth j)) ∧
  E S (c.state j) ≤ E S (c'.state j) ∧
  (∀ y, c'.board y + tok S (c.state j) y = c.board y + tok S (c'.state j) y) ∧
  (Com S b j (c'.state j) → Com S b j (c.state j) ∨ ¬ Com S b (oth j) (c.state (oth j))) ∧
  (c.status j = .here →
    c'.board (c.pos j) + used S (c.state j) = c.board (c.pos j) + used S (c'.state j)) ∧
  (Term (c'.status j) ∨ mu S (c.state j) (c.status j) < mu S (c'.state j) (c'.status j))

variable {S b}

lemma board_split {c : Cfg V D} (hI : Inv S b c) (j : Fin 2) (y : V) :
    c.board y = tok S (c.state j) y + tok S (c.state (oth j)) y := by
  rw [hI.2.1 y]
  fin_cases j
  · rfl
  · simp only [Fin.mk_one, oth]; exact add_comm _ _

lemma inv_glue (c c' : Cfg V D) (j : Fin 2) (hI : Inv S b c)
    (hst : c'.state (oth j) = c.state (oth j)) (hsta : c'.status (oth j) = c.status (oth j))
    (hpos : c'.pos (oth j) = c.pos (oth j)) (hG : Good S b c c' j) : Inv S b c' := by
  obtain ⟨hA, hE, hbd, hcom, -, -⟩ := hG
  have hAj : AgOf S b c' j := by unfold AgOf; rw [hst]; exact hA
  have hAo : AgOf S b c' (oth j) := by
    unfold AgOf; rw [hst, hsta, hpos, oth_oth]
    have := hI.1 (oth j); unfold AgOf at this; rw [oth_oth] at this
    exact this.mono hE
  have hboard : ∀ y, c'.board y = tok S (c'.state j) y + tok S (c'.state (oth j)) y := by
    intro y
    have h1 := hbd y
    have h2 := board_split hI j y
    rw [hst]; omega
  have hkey : ¬ (Com S b j (c'.state j) ∧ Com S b (oth j) (c'.state (oth j))) := by
    rintro ⟨h1, h2⟩
    rw [hst] at h2
    rcases hcom h1 with h3 | h3
    · rcases fin2_cases j 0 with rfl | rfl
      · exact hI.2.2 ⟨h3, h2⟩
      · exact hI.2.2 ⟨h2, h3⟩
    · exact h3 h2
  refine ⟨fun i => ?_, fun y => ?_, ?_⟩
  · rcases fin2_cases i j with rfl | rfl
    · exact hAj
    · exact hAo
  · rw [hboard y]
    rcases fin2_cases j 0 with rfl | rfl
    · rfl
    · simp only [oth, Fin.isValue]; exact add_comm _ _
  · rintro ⟨h0, h1⟩
    rcases fin2_cases j 0 with rfl | rfl
    · exact hkey ⟨h0, h1⟩
    · exact hkey ⟨h1, h0⟩

end Good

/-! ## One step of an agent at a node -/

section Act

variable {G : PortGraph V D} {h : V} {S : StNumbering G h} {b : V}

lemma actStep_eq (c : Cfg V D) (j : Fin 2) (s' : St) (w' : ℕ) (a : Action D)
    (hr : actF S (c.state j) (c.board (c.pos j)) = (s', w', a)) :
    actStep (net G) (tokProto S) c j =
      { c with state := Function.update c.state j s'
               board := Function.update c.board (c.pos j) w'
               status := Function.update c.status j (afterAct (net G) (c.pos j) a) } := by
  have : (tokProto S).act (c.state j) (viewOf (net G) c j) = (s', w', a) := hr
  simp only [actStep, this]
  congr
  exact Subsingleton.elim _ _

/-- **A step at a node, from facts about the state**: `Good` follows from the facts about the
new state, its tokens and its measure. -/
lemma good_of_act (c : Cfg V D) (j : Fin 2) (hs : c.status j = .here) (s' : St) (w' : ℕ)
    (a : Action D) (hr : actF S (c.state j) (c.board (c.pos j)) = (s', w', a))
    (hA : AgOK S b j s' (afterAct (net G) (c.pos j) a) (c.pos j) (c.state (oth j)))
    (hE : E S (c.state j) ≤ E S s')
    (htok : w' + tok S (c.state j) (c.pos j) = c.board (c.pos j) + tok S s' (c.pos j))
    (htok' : ∀ y, y ≠ c.pos j → tok S (c.state j) y = tok S s' y)
    (hcom : Com S b j s' → Com S b j (c.state j) ∨ ¬ Com S b (oth j) (c.state (oth j)))
    (hused : w' + used S (c.state j) = c.board (c.pos j) + used S s')
    (hmu : Term (afterAct (net G) (c.pos j) a) ∨
      mu S (c.state j) .here < mu S s' (afterAct (net G) (c.pos j) a)) :
    Good S b c (step (net G) b (tokProto S) c (j, true)) j := by
  rw [step_here _ _ _ c j hs, actStep_eq c j s' w' a hr]
  refine ⟨?_, ?_, fun y => ?_, ?_, fun _ => ?_, ?_⟩
  · simpa using hA
  · simpa using hE
  · by_cases hy : y = c.pos j
    · subst hy; simp only [Function.update_self]; exact htok
    · simp only [Function.update_of_ne hy, Function.update_self]; rw [htok' y hy]
  · simpa using hcom
  · simpa using hused
  · simp only [Function.update_self]; rw [hs]; exact hmu

lemma afterAct_go' (x : V) (p : Fin D) (hp : p.val < G.degree x) :
    afterAct (net G) x (.go p) = .transit p := by
  simp [afterAct, net, hp]

/-! ### The facts every action needs -/

/-- The target of a trip is safe, except the far end of a trip to the black hole. -/
lemma tgt_bound {j : Fin 2} {s so : St} {st st' : Status D} {x x' : V} {s2 : St}
    (hA : AgOK S b j s st x so) (hAo : AgOK S b (oth j) so st' x' s2) {j' : Fin 2} {k : ℕ}
    (ht : tgt s = some (j', k)) :
    k ≤ mm S b j' ∧ (k = mm S b j' → s.ph = .trip ∧ j' = j ∧ k = s.c) := by
  have hEo := hAo.E_le
  have hid := hA.hid
  cases hph : s.ph with
  | rd k' =>
    cases k' with
    | zero => simp [tgt, hph] at ht
    | succ k' =>
      simp only [tgt, hph, Option.some.injEq, Prod.mk.injEq] at ht
      obtain ⟨rfl, rfl⟩ := ht
      rw [hid]
      have h1 := hA.hrd k' hph
      have : k' + 1 ≤ E S so := by
        by_cases hd : s.d ≤ Ln S s
        · exact h1.1 hd
        · have := h1.2 (by omega); omega
      exact ⟨by omega, fun h2 => by omega⟩
  | fd k' =>
    cases k' with
    | zero => simp [tgt, hph] at ht
    | succ k' =>
      simp only [tgt, hph, Option.some.injEq, Prod.mk.injEq] at ht
      obtain ⟨rfl, rfl⟩ := ht
      rw [hid]
      have := hA.hfd (k' + 1) hph
      exact ⟨by omega, fun h2 => by omega⟩
  | dec a => simp [tgt, hph] at ht
  | trip =>
    simp only [tgt, hph, Option.some.injEq, Prod.mk.injEq] at ht
    obtain ⟨rfl, rfl⟩ := ht
    rw [hid]
    exact ⟨hA.hc, fun _ => ⟨rfl, rfl, rfl⟩⟩
  | pick =>
    simp only [tgt, hph, Option.some.injEq, Prod.mk.injEq] at ht
    obtain ⟨rfl, rfl⟩ := ht
    rw [hid]
    have := hA.hpick hph
    exact ⟨by omega, fun h2 => by omega⟩

end Act

/-! ## The actions, on the states -/

section Steps

variable {G : PortGraph V D} {h : V} (S : StNumbering G h) (b : V)

/-- What an action of agent `j` (state `s` at `x0`, `x` tokens there, the other in state `so`)
must achieve, on the new state `s'`, the tokens `w'` left and the action `a`. -/
structure StepOK (j : Fin 2) (s : St) (x0 : V) (x : ℕ) (so : St) (s' : St) (w' : ℕ)
    (a : Action D) : Prop where
  hA : AgOK S b j s' (afterAct (net G) x0 a) x0 so
  hE : E S s ≤ E S s'
  htok : w' + tok S s x0 = x + tok S s' x0
  htok' : ∀ y, y ≠ x0 → tok S s y = tok S s' y
  hcom : Com S b j s' → Com S b j s ∨ ¬ Com S b (oth j) so
  hused : w' + used S s = x + used S s'
  hmu : Term (afterAct (net G) x0 a) ∨ mu S s .here < mu S s' (afterAct (net G) x0 a)

variable {S b}

lemma tok_congr {s s' : St} (h1 : s'.id = s.id) (h2 : s'.c = s.c) (h3 : OldM S s' ↔ OldM S s)
    (h4 : NewM S s' ↔ NewM S s) :
    tok S s' = tok S s ∧ used S s' = used S s ∧ E S s' = E S s := by
  have hT' : hT s' = hT s := by simp [hT, h1, h2]
  refine ⟨funext fun y => ?_, ?_, ?_⟩
  · by_cases hO : OldM S s <;> by_cases hN : NewM S s <;>
      simp [tok, hT', h1, h2, h3, h4, hO, hN]
  · by_cases hO : OldM S s <;> by_cases hN : NewM S s <;> simp [used, hT', h3, h4, hO, hN]
  · by_cases hN : NewM S s <;> simp [E, h2, h4, hN]

lemma oldM_succ (s : St) (h1 : s.ph = .pick → s.d ≠ len S s.id (s.c - 1)) :
    OldM S { s with d := s.d + 1 } ↔ OldM S s := by
  unfold OldM
  simp only
  constructor
  · rintro ⟨h2, h3⟩; refine ⟨h2, fun ⟨h4, h5⟩ => h3 ⟨h4, by omega⟩⟩
  · rintro ⟨h2, h3⟩; refine ⟨h2, fun ⟨h4, h5⟩ => h3 ⟨h4, ?_⟩⟩
    have := h1 h4; omega

lemma newM_succ (s : St) (h1 : s.ph = .trip → s.d ≠ len S s.id s.c) :
    NewM S { s with d := s.d + 1 } ↔ NewM S s := by
  unfold NewM
  simp only
  constructor
  · rintro (⟨h2, h3⟩ | h2)
    · left; refine ⟨h2, ?_⟩; have := h1 h2; omega
    · right; exact h2
  · rintro (⟨h2, h3⟩ | h2)
    · left; exact ⟨h2, by omega⟩
    · right; exact h2

/-- A committed state depends only on the count and the phase. -/
lemma com_congr {i : Fin 2} {s s' : St} (h2 : s'.c = s.c) (h3 : s'.ph = s.ph) :
    Com S b i s' ↔ Com S b i s := by
  simp [Com, h2, h3]

lemma rank_congr {m : ℕ} {s s' : St} (h3 : s'.ph = s.ph) : rank m s' = rank m s := by
  simp [rank, h3]

/-- **A move on the round trip** that changes nothing but the position. -/
lemma step_plain {j : Fin 2} {s so : St} {x0 : V} {x : ℕ} (hA : AgOK S b j s .here x0 so)
    {j' : Fin 2} {k : ℕ} (ht : tgt s = some (j', k)) (hdl : s.d < 2 * Ln S s)
    (hP : s.ph = .pick → s.d ≠ Ln S s) (hT' : s.ph = .trip → s.d ≠ Ln S s)
    (hR : ∀ k', s.ph = .rd (k' + 1) → s.d = Ln S s → k' + 2 ≤ E S so) {p : Fin D}
    (hp : pW S s s.d = some p) (hval : p.val < G.degree x0) :
    StepOK S b j s x0 x so { s with d := s.d + 1 } x (.go p) := by
  obtain ⟨hx0, hlt⟩ := hA.hhere rfl
  have hgo := afterAct_go' (G := G) x0 p hval
  have hid := hA.hid
  have e1 : ({ s with d := s.d + 1 } : St).id = s.id := rfl
  have e2 : ({ s with d := s.d + 1 } : St).c = s.c := rfl
  have e3 : ({ s with d := s.d + 1 } : St).ph = s.ph := rfl
  have hLn : Ln S { s with d := s.d + 1 } = Ln S s := Ln_congr S e1 e2 e3
  have hO : OldM S { s with d := s.d + 1 } ↔ OldM S s :=
    oldM_succ s (fun hph hd => hP hph (by rw [hd, Ln_of S s (tgt_pick s hph)]))
  have hN : NewM S { s with d := s.d + 1 } ↔ NewM S s :=
    newM_succ s (fun hph hd => hT' hph (by rw [hd, Ln_of S s (tgt_trip s hph)]))
  obtain ⟨htk, hus, hE⟩ := tok_congr (S := S) e1 e2 hO hN
  refine ⟨⟨hA.hid, hA.hc, by rw [hLn]; simp only; omega, fun hn => ?_, hA.hfd0, hA.hpick,
    fun h1 h2 => ?_, (fun hh => by rw [hgo] at hh; cases hh), fun q hq => ?_,
    (fun hh => by rw [hgo] at hh; cases hh), (fun o hh => by rw [hgo] at hh; cases hh),
    fun k' hk' => ?_, fun k' hk' => hA.hfd k' hk', fun a' ha' => hA.hdec a' ha'⟩,
    hE.ge, (by rw [htk]), (fun y _ => by rw [htk]), (fun hc => Or.inl ((com_congr e2 e3).1 hc)),
    (by rw [hus]), Or.inr ?_⟩
  · rw [tgt_congr e1 e2 e3, ht] at hn; cases hn
  · have := hlt h1 h2; simp only; omega
  · rw [hgo] at hq; cases hq
    refine ⟨by simp, ?_, ?_⟩
    · simp only [Nat.add_sub_cancel]; rw [pW_congr S e1 e2 e3]; exact hp
    · simp only [Nat.add_sub_cancel]; rw [hLn, U_congr S e1 e2 e3]; exact hx0
  · rw [hLn]
    have h1 := hA.hrd k' hk'
    simp only
    refine ⟨fun hd => h1.1 (by omega), fun hd => ?_⟩
    by_cases hdL : s.d = Ln S s
    · exact hR k' hk' hdL
    · exact h1.2 (by omega)
  · rw [hgo]
    simp only [mu, tau, rank_congr e3]
    omega

lemma tok_newM_on {s s' : St} (h1 : s'.id = s.id) (h2 : s'.c = s.c) (h3 : OldM S s' ↔ OldM S s)
    (h4 : NewM S s') (h5 : ¬ NewM S s) :
    (∀ y, tok S s' y = tok S s y + (if y = ord S s.id s.c then 1 else 0)) ∧
      used S s' = used S s + 1 ∧ E S s' = E S s + 1 := by
  have hT' : hT s' = hT s := by simp [hT, h1, h2]
  refine ⟨fun y => ?_, ?_, ?_⟩
  · by_cases hO : OldM S s <;> simp [tok, hT', h1, h2, h3, h4, h5, hO]
  · by_cases hO : OldM S s <;> simp [used, hT', h3, h4, h5, hO]
  · simp [E, h2, h4, h5]

lemma tok_oldM_off {s s' : St} (h1 : s'.id = s.id) (h2 : s'.c = s.c) (h3 : OldM S s)
    (h4 : ¬ OldM S s') (h5 : NewM S s' ↔ NewM S s) :
    (∀ y, tok S s y = tok S s' y + (if y = ord S s.id (s.c - 1) then 1 else 0)) ∧
      used S s = used S s' + 1 ∧ E S s' = E S s := by
  have hT' : hT s' = hT s := by simp [hT, h1, h2]
  refine ⟨fun y => ?_, ?_, ?_⟩
  · by_cases hN : NewM S s <;> simp [tok, hT', h1, h2, h3, h4, h5, hN] <;> omega
  · by_cases hN : NewM S s <;> simp [used, hT', h3, h4, h5, hN]
  · simp [E, h2, h5]

/-- The facts after a move that changes only the position on the round trip. -/
lemma agOK_move {j : Fin 2} {s so : St} {x0 : V} (hA : AgOK S b j s .here x0 so)
    {j' : Fin 2} {k : ℕ} (ht : tgt s = some (j', k)) (hdl : s.d < 2 * Ln S s) {p : Fin D}
    (hp : pW S s s.d = some p)
    (htrip' : s.ph = .trip → s.c = mm S b j → s.d + 1 ≤ len S j s.c)
    (hrd' : ∀ k', s.ph = .rd (k' + 1) → (s.d + 1 ≤ Ln S s → k' + 1 ≤ E S so) ∧
      (Ln S s < s.d + 1 → k' + 2 ≤ E S so)) :
    AgOK S b j { s with d := s.d + 1 } (.transit p) x0 so := by
  obtain ⟨hx0, -⟩ := hA.hhere rfl
  have e1 : ({ s with d := s.d + 1 } : St).id = s.id := rfl
  have e2 : ({ s with d := s.d + 1 } : St).c = s.c := rfl
  have e3 : ({ s with d := s.d + 1 } : St).ph = s.ph := rfl
  have hLn : Ln S { s with d := s.d + 1 } = Ln S s := Ln_congr S e1 e2 e3
  refine ⟨hA.hid, hA.hc, by rw [hLn]; simp only; omega, fun hn => ?_, hA.hfd0, hA.hpick,
    htrip', (fun hh => by cases hh), fun q hq => ?_, (fun hh => by cases hh),
    (fun o hh => by cases hh), fun k' hk' => ?_, fun k' hk' => hA.hfd k' hk',
    fun a' ha' => hA.hdec a' ha'⟩
  · rw [tgt_congr e1 e2 e3, ht] at hn; cases hn
  · cases hq
    refine ⟨by simp, ?_, ?_⟩
    · simp only [Nat.add_sub_cancel]; rw [pW_congr S e1 e2 e3]; exact hp
    · simp only [Nat.add_sub_cancel]; rw [hLn, U_congr S e1 e2 e3]; exact hx0
  · rw [hLn]; exact hrd' k' hk'

/-- The far end of a round trip is the target node. -/
lemma far_node {j : Fin 2} {s so : St} {x0 : V} (hA : AgOK S b j s .here x0 so)
    {j' : Fin 2} {k : ℕ} (ht : tgt s = some (j', k)) (hk : k < S.seq.length)
    (hdL : s.d = Ln S s) : x0 = ord S j' k := by
  obtain ⟨hx0, -⟩ := hA.hhere rfl
  rw [hx0, U_of S s ht, hdL, Ln_of S s ht]
  simp only [BlackHoleMapTwoAgents.dist, le_refl, ↓reduceIte]
  exact u_len S hk

/-- **A reader finds the other's marker**: it records the other's count. -/
lemma step_read_found (hb : b ≠ h) {j : Fin 2} {s so : St} {x0 : V} {x : ℕ}
    (hA : AgOK S b j s .here x0 so) {st' : Status D} {x' : V} {s2 : St}
    (hAo : AgOK S b (oth j) so st' x' s2) {k : ℕ} (hph : s.ph = .rd (k + 1))
    (hdL : s.d = Ln S s) {p : Fin D} (hp : pW S s s.d = some p)
    (hval : p.val < G.degree x0) (hx : x = tok S s x0 + tok S so x0) (h1x : 1 ≤ x) :
    StepOK S b j s x0 x so { s with ph := .fd (k + 1), d := s.d + 1 } x (.go p) := by
  have hid := hA.hid
  have ht := tgt_rd s k hph
  have hk1 : k + 1 ≤ E S so := (hA.hrd k hph).1 (by omega)
  have hEo := hAo.E_le
  have hmo := mm_lt S hb (oth j)
  have hx0 := far_node hA ht (by omega) hdL
  rw [hid] at hx0
  obtain ⟨hz, hT⟩ := read_tok hb hA hAo hk1
  rw [← hx0] at hz hT
  have hgo := afterAct_go' (G := G) x0 p hval
  set s' : St := { s with ph := .fd (k + 1), d := s.d + 1 } with hs'
  have ht' : tgt s' = some (oth s.id, k) := tgt_fd s' k rfl
  have hLn : Ln S s' = Ln S s := by rw [Ln_of S s ht, Ln_of S s' ht']
  have hO : OldM S s' ↔ OldM S s := by simp [OldM, hs', hph]
  have hN : NewM S s' ↔ NewM S s := by simp [NewM, hs', hph]
  obtain ⟨htk, hus, hE⟩ := tok_congr (S := S) (s := s) (s' := s') rfl rfl hO hN
  have hL1 : 1 ≤ Ln S s := by rw [Ln_of S s ht]; exact len_pos S (by omega)
  obtain ⟨hx0', -⟩ := hA.hhere rfl
  refine ⟨⟨hA.hid, hA.hc, (by rw [hLn]; simp only [hs']; omega),
    (fun hn => by rw [ht'] at hn; cases hn),
    (by simp [hs']), (fun hh => by simp [hs'] at hh), (fun hh => by simp [hs'] at hh),
    (fun hh => by rw [hgo] at hh; cases hh), (fun q hq => ?_),
    (fun hh => by rw [hgo] at hh; cases hh), (fun o hh => by rw [hgo] at hh; cases hh),
    (fun k' hk' => by simp [hs'] at hk'), (fun k' hk' => ?_), (fun a' ha' => by simp [hs'] at ha')⟩,
    hE.ge, (by rw [htk]), (fun y _ => by rw [htk]), (fun hc => ?_), (by rw [hus]), Or.inr ?_⟩
  · rw [hgo] at hq; cases hq
    refine ⟨by simp [hs'], ?_, ?_⟩
    · simp only [hs', Nat.add_sub_cancel]; rw [pW_of S s' ht', ← pW_of S s ht]; exact hp
    · simp only [hs', Nat.add_sub_cancel]; rw [hLn, U_of S s' ht', ← U_of S s ht]; exact hx0'
  · simp only [hs', Ph.fd.injEq] at hk'; omega
  · right
    intro hC
    have hlt : k + 1 < mm S b (oth j) := by
      obtain ⟨-, hph'⟩ := hc
      rcases hph' with h1 | ⟨a, h1, -⟩ | ⟨k', h1, h2⟩
      · simp [hs'] at h1
      · simp [hs'] at h1
      · simp only [hs', Ph.fd.injEq] at h1; omega
    have := com_absent hAo hC hlt
    omega
  · rw [hgo]
    simp only [mu, tau, rank, hs', hph]
    omega

/-- **A trip reaches its node and survives**: it drops its new marker there. -/
lemma step_tripfar {j : Fin 2} {s so : St} {x0 : V} {x : ℕ} (hA : AgOK S b j s .here x0 so)
    (hb : b ≠ h) (hph : s.ph = .trip) (hdL : s.d = Ln S s) {p : Fin D}
    (hp : pW S s s.d = some p) (hval : p.val < G.degree x0) :
    StepOK S b j s x0 x so { s with d := s.d + 1 } (x + 1) (.go p) := by
  have hid := hA.hid
  have ht := tgt_trip s hph
  have hLs : Ln S s = len S j s.c := by rw [Ln_of S s ht, hid]
  have hcm : s.c < mm S b j := by
    have h1 := (hA.hhere rfl).2 hph
    have := hA.hc
    by_contra hh
    have := h1 (by omega); omega
  have hm := mm_lt S hb j
  have hx0 := far_node hA ht (by omega) hdL
  have hgo := afterAct_go' (G := G) x0 p hval
  have hL1 : 1 ≤ Ln S s := by rw [hLs]; exact len_pos S (by omega)
  have hO : OldM S { s with d := s.d + 1 } ↔ OldM S s := oldM_succ s (fun h1 => by rw [hph] at h1; cases h1)
  have hN : NewM S { s with d := s.d + 1 } := Or.inl ⟨hph, by simp only; rw [hid]; omega⟩
  have hN' : ¬ NewM S s := by
    rintro (⟨-, h2⟩ | h2)
    · rw [hid] at h2; omega
    · rw [hph] at h2; cases h2
  obtain ⟨htk, hus, hE⟩ := tok_newM_on (S := S) (s := s) (s' := { s with d := s.d + 1 }) rfl rfl
    hO hN hN'
  refine ⟨hgo ▸ agOK_move hA ht (by omega) hp (fun _ h2 => by omega) (fun k' hk' => by
      rw [hph] at hk'; cases hk'), (by omega), ?_, (fun y hy => ?_),
    (fun hc => Or.inl ((com_congr rfl rfl).1 hc)), (by omega), Or.inr ?_⟩
  · rw [htk x0, hx0, ite_eq_left rfl]; omega
  · rw [htk y, ite_eq_right (by rw [← hx0]; exact hy)]; rfl
  · rw [hgo]
    simp only [mu, tau, rank, hph]
    omega

/-- **A pick reaches the old marker**: it takes it. -/
lemma step_pickfar {j : Fin 2} {s so : St} {x0 : V} {x : ℕ} (hA : AgOK S b j s .here x0 so)
    (hb : b ≠ h) (hph : s.ph = .pick) (hdL : s.d = Ln S s) {p : Fin D}
    (hp : pW S s s.d = some p) (hval : p.val < G.degree x0)
    (hx : tok S s x0 ≤ x) :
    StepOK S b j s x0 x so { s with d := s.d + 1 } (x - 1) (.go p) := by
  have hid := hA.hid
  have ht := tgt_pick s hph
  have hLs : Ln S s = len S j (s.c - 1) := by rw [Ln_of S s ht, hid]
  obtain ⟨hc1, hcm⟩ := hA.hpick hph
  have hm := mm_lt S hb j
  have hx0 := far_node hA ht (by omega) hdL
  have hgo := afterAct_go' (G := G) x0 p hval
  have hL1 : 1 ≤ Ln S s := by rw [hLs]; exact len_pos S (by omega)
  have hO : OldM S s := ⟨hc1, fun ⟨_, h2⟩ => by rw [hid] at h2; omega⟩
  have hO' : ¬ OldM S { s with d := s.d + 1 } := fun ⟨_, h2⟩ =>
    h2 ⟨hph, by simp only; rw [hid]; omega⟩
  have hN : NewM S { s with d := s.d + 1 } ↔ NewM S s := ⟨fun _ => Or.inr hph, fun _ => Or.inr hph⟩
  obtain ⟨htk, hus, hE⟩ := tok_oldM_off (S := S) (s := s) (s' := { s with d := s.d + 1 }) rfl rfl
    hO hO' hN
  have h1 : tok S s x0 = tok S { s with d := s.d + 1 } x0 + 1 := by rw [htk x0, hx0, ite_eq_left rfl]
  refine ⟨hgo ▸ agOK_move hA ht (by omega) hp (fun h1 => by rw [hph] at h1; cases h1)
      (fun k' hk' => by rw [hph] at hk'; cases hk'), (by omega), (by omega), (fun y hy => ?_),
    (fun hc => Or.inl ((com_congr rfl rfl).1 hc)), (by omega), Or.inr ?_⟩
  · rw [htk y, ite_eq_right (by rw [← hx0]; exact hy)]; rfl
  · rw [hgo]
    simp only [mu, tau, rank, hph]
    omega

/-- At the end of a round trip the agent is at home. -/
lemma home_x0 {j : Fin 2} {s so : St} {x0 : V} (hA : AgOK S b j s .here x0 so)
    (hd2 : s.d = 2 * Ln S s) : x0 = h := by
  obtain ⟨hx0, -⟩ := hA.hhere rfl
  rw [hx0, hd2]
  have : BlackHoleMapTwoAgents.dist (Ln S s) (2 * Ln S s) = 0 := by
    unfold BlackHoleMapTwoAgents.dist; split_ifs <;> omega
  rw [this, U_zero]

/-- The facts of an agent at home, at the start of a phase. -/
lemma agOK_home (hb : b ≠ h) {j : Fin 2} {s' so : St} (hid : s'.id = j) (hc : s'.c ≤ mm S b j)
    (hd : s'.d = 0) (hfd0 : s'.ph ≠ .fd 0) (hpick : s'.ph = .pick → 1 ≤ s'.c ∧ s'.c < mm S b j)
    (hrd : ∀ k, s'.ph = .rd (k + 1) → k + 1 ≤ E S so) (hfd : ∀ k, s'.ph = .fd k → k ≤ E S so)
    (hdec : ∀ a, s'.ph = .dec a → a ≤ E S so) : AgOK S b j s' .here h so := by
  have hm := mm_lt S hb j
  refine ⟨hid, hc, by omega, fun _ => hd, hfd0, hpick, fun _ _ => by omega, fun _ => ⟨?_, ?_⟩,
    (fun q hq => by cases hq), (fun hh => by cases hh), (fun o hh => by cases hh),
    fun k hk => ⟨fun _ => hrd k hk, fun hh => by omega⟩, hfd, hdec⟩
  · rw [hd]; simp [BlackHoleMapTwoAgents.dist, U_zero]
  · intro _ h2; rw [hd, ← hid]; exact len_pos S (by omega)

lemma afterAct_wait'' (x : V) : afterAct (net G) x (.wait : Action D) = .here := rfl

/-- The tokens of the home base. -/
lemma board_h (hb : b ≠ h) {j : Fin 2} {s so : St} {st st' : Status D} {x x' : V} {s2 : St}
    (hA : AgOK S b j s st x so) (hAo : AgOK S b (oth j) so st' x' s2) :
    tok S s h + tok S so h = hT s + hT so := by
  have := mm_lt S hb j
  have := mm_lt S hb (oth j)
  rw [tok_h S s (by have := hA.hc; omega), tok_h S so (by have := hAo.hc; omega)]

/-- The measure's constants. -/
lemma Ln_le (hb : b ≠ h) {j : Fin 2} {s so : St} {st st' : Status D} {x x' : V} {s2 : St}
    (hA : AgOK S b j s st x so) (hAo : AgOK S b (oth j) so st' x' s2) : Ln S s ≤ Lsum S := by
  cases ht : tgt s with
  | none => rw [Ln_none S s ht]; omega
  | some jk =>
    obtain ⟨j', k⟩ := jk
    obtain ⟨hk, -⟩ := tgt_bound hA hAo ht
    rw [Ln_of S s ht]
    exact len_le_Lsum S (by have := mm_lt S hb j'; omega)

/-- The measure grows when the rank grows within a count. -/
lemma mu_lt_rank {s s' : St} (hc : s'.c = s.c)
    (hr : rank S.seq.length s + 1 ≤ rank S.seq.length s') (ht : 2 * s.d ≤ 4 * Lsum S) :
    mu S s .here < mu S s' .here := by
  simp only [mu, tau]
  rw [hc]
  have : (rank S.seq.length s + 1) * (4 * Lsum S + 4) ≤
      rank S.seq.length s' * (4 * Lsum S + 4) := Nat.mul_le_mul_right _ hr
  rw [add_mul, one_mul] at this
  omega

/-- The measure grows when the count grows. -/
lemma mu_lt_count {s s' : St} (hc : s'.c = s.c + 1) (hr : rank S.seq.length s ≤ S.seq.length + 3)
    (ht : 2 * s.d ≤ 4 * Lsum S) : mu S s .here < mu S s' .here := by
  simp only [mu, tau]
  rw [hc]
  have h1 : rank S.seq.length s * (4 * Lsum S + 4) ≤ (S.seq.length + 3) * (4 * Lsum S + 4) :=
    Nat.mul_le_mul_right _ hr
  have h2 : (s.c + 1) * ((S.seq.length + 4) * (4 * Lsum S + 4)) =
      s.c * ((S.seq.length + 4) * (4 * Lsum S + 4)) + (S.seq.length + 3) * (4 * Lsum S + 4) +
        (4 * Lsum S + 4) := by ring
  omega

/-! ### The actions at home -/

/-- Reading the flag: present. -/
lemma step_flag_yes (hb : b ≠ h) {j : Fin 2} {s so : St} {x : ℕ}
    (hA : AgOK S b j s .here h so) {st' : Status D} {x' : V} {s2 : St}
    (hAo : AgOK S b (oth j) so st' x' s2) (hph : s.ph = .rd 0)
    (hx : x = hT s + hT so) (hy : hasH (oth s.id) x = true) :
    StepOK S b j s h x so { s with ph := .rd 1, d := 0 } x .wait := by
  have hid := hA.hid
  have hido := hAo.hid
  rw [hx, hasH_iff s so (by rw [hido, hid])] at hy
  have hd0 : s.d = 0 := hA.hW (tgt_rd0 s hph)
  have hO : OldM S { s with ph := .rd 1, d := 0 } ↔ OldM S s := by simp [OldM, hph]
  have hN : NewM S { s with ph := .rd 1, d := 0 } ↔ NewM S s := by simp [NewM, hph]
  obtain ⟨htk, hus, hE⟩ := tok_congr (S := S) (s := s) (s' := { s with ph := .rd 1, d := 0 })
    rfl rfl hO hN
  refine ⟨?_, hE.ge, (by rw [htk]), (fun y _ => by rw [htk]), (fun hc => by simp [Com] at hc),
    (by rw [hus]), Or.inr ?_⟩
  · rw [afterAct_wait'']
    refine agOK_home hb hid hA.hc rfl (by simp) (by simp) (fun k hk => ?_) (by simp) (by simp)
    simp only [Ph.rd.injEq] at hk
    have : so.c ≤ E S so := by unfold E; omega
    omega
  · rw [afterAct_wait'']
    exact mu_lt_rank rfl (by simp [rank, hph]) (by omega)

/-- Reading the flag: absent, the other's count is `0`. -/
lemma step_flag_no (hb : b ≠ h) {j : Fin 2} {s so : St} {x : ℕ}
    (hA : AgOK S b j s .here h so) {st' : Status D} {x' : V} {s2 : St}
    (hAo : AgOK S b (oth j) so st' x' s2) (hph : s.ph = .rd 0)
    (hx : x = hT s + hT so) (hy : ¬ hasH (oth s.id) x = true) :
    StepOK S b j s h x so { s with ph := .dec 0, d := 0 } x .wait := by
  have hid := hA.hid
  have hido := hAo.hid
  rw [hx, hasH_iff s so (by rw [hido, hid])] at hy
  have hd0 : s.d = 0 := hA.hW (tgt_rd0 s hph)
  have hO : OldM S { s with ph := .dec 0, d := 0 } ↔ OldM S s := by simp [OldM, hph]
  have hN : NewM S { s with ph := .dec 0, d := 0 } ↔ NewM S s := by simp [NewM, hph]
  obtain ⟨htk, hus, hE⟩ := tok_congr (S := S) (s := s) (s' := { s with ph := .dec 0, d := 0 })
    rfl rfl hO hN
  refine ⟨?_, hE.ge, (by rw [htk]), (fun y _ => by rw [htk]), fun hc => Or.inr ?_,
    (by rw [hus]), Or.inr ?_⟩
  · rw [afterAct_wait'']
    exact agOK_home hb hid hA.hc rfl (by simp) (by simp) (by simp) (by simp)
      (fun a ha => by simp only [Ph.dec.injEq] at ha; omega)
  · intro hC
    obtain ⟨-, hph'⟩ := hc
    have h0 : 0 < mm S b (oth j) := by
      rcases hph' with h1 | ⟨a, h1, h2⟩ | ⟨k, h1, -⟩
      · simp at h1
      · simp only [Ph.dec.injEq] at h1; omega
      · simp at h1
    have := hC.1
    omega
  · rw [afterAct_wait'']
    exact mu_lt_rank rfl (by simp [rank, hph]) (by omega)

/-- Back from a stage without finding a marker: the next stage. -/
lemma step_stage (hb : b ≠ h) {j : Fin 2} {s so : St} {x : ℕ}
    (hA : AgOK S b j s .here h so) {st' : Status D} {x' : V} {s2 : St}
    (hAo : AgOK S b (oth j) so st' x' s2) {k : ℕ} (hph : s.ph = .rd (k + 1))
    (hd2 : s.d = 2 * Ln S s) :
    StepOK S b j s h x so { s with ph := .rd (k + 2), d := 0 } x .wait := by
  have hid := hA.hid
  have ht := tgt_rd s k hph
  have hk1 : k + 1 ≤ E S so := by
    by_cases hL : s.d ≤ Ln S s
    · exact (hA.hrd k hph).1 hL
    · have := (hA.hrd k hph).2 (by omega); omega
  have hEo := hAo.E_le
  have hmo := mm_lt S hb (oth j)
  have hL1 : 1 ≤ Ln S s := by rw [Ln_of S s ht]; exact len_pos S (by omega)
  have hk2 : k + 2 ≤ E S so := (hA.hrd k hph).2 (by omega)
  have hLs := Ln_le hb hA hAo
  have hO : OldM S { s with ph := .rd (k + 2), d := 0 } ↔ OldM S s := by simp [OldM, hph]
  have hN : NewM S { s with ph := .rd (k + 2), d := 0 } ↔ NewM S s := by simp [NewM, hph]
  obtain ⟨htk, hus, hE⟩ := tok_congr (S := S) (s := s)
    (s' := { s with ph := .rd (k + 2), d := 0 }) rfl rfl hO hN
  refine ⟨?_, hE.ge, (by rw [htk]), (fun y _ => by rw [htk]), (fun hc => by simp [Com] at hc),
    (by rw [hus]), Or.inr ?_⟩
  · rw [afterAct_wait'']
    exact agOK_home hb hid hA.hc rfl (by simp) (by simp)
      (fun k' hk' => by simp only [Ph.rd.injEq] at hk'; omega) (by simp) (by simp)
  · rw [afterAct_wait'']
    exact mu_lt_rank rfl (by simp [rank, hph]) (by omega)

/-- Back from the stage that found the marker: decide. -/
lemma step_found_home (hb : b ≠ h) {j : Fin 2} {s so : St} {x : ℕ}
    (hA : AgOK S b j s .here h so) {st' : Status D} {x' : V} {s2 : St}
    (hAo : AgOK S b (oth j) so st' x' s2) {k : ℕ} (hph : s.ph = .fd (k + 1))
    (hd2 : s.d = 2 * Ln S s) :
    StepOK S b j s h x so { s with ph := .dec (k + 1), d := 0 } x .wait := by
  have hid := hA.hid
  have hk1 : k + 1 ≤ E S so := hA.hfd (k + 1) hph
  have hEo := hAo.E_le
  have hmo := mm_lt S hb (oth j)
  have hLs := Ln_le hb hA hAo
  have hO : OldM S { s with ph := .dec (k + 1), d := 0 } ↔ OldM S s := by simp [OldM, hph]
  have hN : NewM S { s with ph := .dec (k + 1), d := 0 } ↔ NewM S s := by simp [NewM, hph]
  obtain ⟨htk, hus, hE⟩ := tok_congr (S := S) (s := s)
    (s' := { s with ph := .dec (k + 1), d := 0 }) rfl rfl hO hN
  refine ⟨?_, hE.ge, (by rw [htk]), (fun y _ => by rw [htk]), fun hc => Or.inl ?_,
    (by rw [hus]), Or.inr ?_⟩
  · rw [afterAct_wait'']
    exact agOK_home hb hid hA.hc rfl (by simp) (by simp) (by simp) (by simp)
      (fun a ha => by simp only [Ph.dec.injEq] at ha; omega)
  · obtain ⟨h1, h2⟩ := hc
    refine ⟨h1, Or.inr (Or.inr ⟨k + 1, hph, ?_⟩)⟩
    rcases h2 with h3 | ⟨a, h3, h4⟩ | ⟨k', h3, -⟩
    · simp at h3
    · simp only [Ph.dec.injEq] at h3; omega
    · simp at h3
  · rw [afterAct_wait'']
    exact mu_lt_rank rfl (by simp [rank, hph]; omega) (by omega)

/-- Deciding: the black hole is the next node; stop. -/
lemma step_stop (hb : b ≠ h) {j : Fin 2} {s so : St} {x : ℕ}
    (hA : AgOK S b j s .here h so) {st' : Status D} {x' : V} {s2 : St}
    (hAo : AgOK S b (oth j) so st' x' s2) {a : ℕ} (hph : s.ph = .dec a)
    (hle : S.seq.length - 1 ≤ s.c + a) :
    StepOK S b j s h x so s x (.stop (path S s.id s.c)) := by
  have hid := hA.hid
  have ha := hA.hdec a hph
  have hEo := hAo.E_le
  have hsum := mm_sum S hb j
  have hc := hA.hc
  have hcm : s.c = mm S b j := by omega
  refine ⟨⟨hA.hid, hA.hc, hA.hd, hA.hW, hA.hfd0, hA.hpick, hA.htrip, (fun hh => by cases hh),
    (fun q hq => by cases hq), (fun hh => by cases hh), fun o ho => ⟨rfl, ?_, hcm⟩,
    hA.hrd, hA.hfd, hA.hdec⟩, le_rfl, rfl, (fun _ _ => rfl), (fun hh => Or.inl hh), rfl,
    Or.inl (Or.inr ⟨_, rfl⟩)⟩
  cases ho; rw [hid]

/-- Deciding: go. -/
lemma step_go (hb : b ≠ h) {j : Fin 2} {s so : St} {x : ℕ}
    (hA : AgOK S b j s .here h so) {a : ℕ} (hph : s.ph = .dec a)
    (hle : ¬ S.seq.length - 1 ≤ s.c + a) :
    StepOK S b j s h x so { s with ph := .trip, d := 0 } x .wait := by
  have hid := hA.hid
  have hsum := mm_sum S hb j
  have hd0 : s.d = 0 := hA.hW (tgt_dec s a hph)
  have hO : OldM S { s with ph := .trip, d := 0 } ↔ OldM S s := by simp [OldM, hph]
  have hN : NewM S { s with ph := .trip, d := 0 } ↔ NewM S s := by simp [NewM, hph]
  obtain ⟨htk, hus, hE⟩ := tok_congr (S := S) (s := s) (s' := { s with ph := .trip, d := 0 })
    rfl rfl hO hN
  refine ⟨?_, hE.ge, (by rw [htk]), (fun y _ => by rw [htk]), fun hc => Or.inl ?_,
    (by rw [hus]), Or.inr ?_⟩
  · rw [afterAct_wait'']
    exact agOK_home hb hid hA.hc rfl (by simp) (by simp) (by simp) (by simp) (by simp)
  · obtain ⟨h1, -⟩ := hc
    refine ⟨h1, Or.inr (Or.inl ⟨a, hph, ?_⟩)⟩
    simp only at h1
    omega
  · rw [afterAct_wait'']
    exact mu_lt_rank rfl (by simp [rank, hph]) (by omega)

/-- Back from the first trip: drop the home flag. -/
lemma step_flag_drop (hb : b ≠ h) {j : Fin 2} {s so : St} {x : ℕ}
    (hA : AgOK S b j s .here h so) {st' : Status D} {x' : V} {s2 : St}
    (hAo : AgOK S b (oth j) so st' x' s2) (hph : s.ph = .trip)
    (hd2 : s.d = 2 * Ln S s) (hc0 : s.c = 0) :
    StepOK S b j s h x so { s with c := 1, ph := .rd 0, d := 0 } (x + wt s.id) .wait := by
  have hid := hA.hid
  have ht := tgt_trip s hph
  have hm := mm_lt S hb j
  have hc := hA.hc
  have hLs' : Ln S s = len S j s.c := by rw [Ln_of S s ht, hid]
  have hL1 : 1 ≤ Ln S s := by rw [hLs']; exact len_pos S (by omega)
  have hcm : s.c < mm S b j := by
    have h1 := (hA.hhere rfl).2 hph
    by_contra hh
    have := h1 (by omega); omega
  have hLs := Ln_le hb hA hAo
  have hNs : NewM S s := Or.inl ⟨hph, by rw [hid, ← hLs']; omega⟩
  have hOs : ¬ OldM S s := fun h1 => by have := h1.1; omega
  have hOs' : OldM S { s with c := 1, ph := .rd 0, d := 0 } := ⟨le_rfl, by simp⟩
  have hNs' : ¬ NewM S { s with c := 1, ph := .rd 0, d := 0 } := by simp [NewM]
  have hTs : hT s = 0 := by simp [hT, hc0]
  have hTs' : hT { s with c := 1, ph := .rd 0, d := 0 } = wt s.id := by simp [hT]
  have htk : ∀ y, tok S { s with c := 1, ph := .rd 0, d := 0 } y =
      (if y = h then wt s.id else 0) + tok S s y := by
    intro y
    unfold tok
    simp only [hTs, hTs', hOs', hNs', hOs, hNs, true_and, false_and, ↓reduceIte, hc0]
    by_cases hy : y = h <;> simp [hy]
  refine ⟨?_, ?_, ?_, fun y hy => ?_, (fun hc => by simp [Com] at hc), ?_, Or.inr ?_⟩
  · rw [afterAct_wait'']
    exact agOK_home hb hid (by simp; omega) rfl (by simp) (by simp) (by simp) (by simp)
      (by simp)
  · simp [E, hNs, hNs', hc0]
  · rw [htk h, ite_eq_left rfl]; omega
  · rw [htk y, ite_eq_right hy, zero_add]
  · simp [used, hTs, hTs', hOs, hOs', hNs, hNs']; omega
  · rw [afterAct_wait'']
    exact mu_lt_count (by simp [hc0]) (by simp [rank, hph]) (by omega)

/-- Back from a later trip: go and pick up the old marker. -/
lemma step_to_pick (hb : b ≠ h) {j : Fin 2} {s so : St} {x : ℕ}
    (hA : AgOK S b j s .here h so) {st' : Status D} {x' : V} {s2 : St}
    (hAo : AgOK S b (oth j) so st' x' s2) (hph : s.ph = .trip)
    (hd2 : s.d = 2 * Ln S s) (hc0 : s.c ≠ 0) :
    StepOK S b j s h x so { s with ph := .pick, d := 0 } x .wait := by
  have hid := hA.hid
  have ht := tgt_trip s hph
  have hm := mm_lt S hb j
  have hc := hA.hc
  have hLs' : Ln S s = len S j s.c := by rw [Ln_of S s ht, hid]
  have hL1 : 1 ≤ Ln S s := by rw [hLs']; exact len_pos S (by omega)
  have hcm : s.c < mm S b j := by
    have h1 := (hA.hhere rfl).2 hph
    by_contra hh
    have := h1 (by omega); omega
  have hLs := Ln_le hb hA hAo
  have hO : OldM S { s with ph := .pick, d := 0 } ↔ OldM S s := by
    simp [OldM, hph]
  have hlt : len S s.id s.c < s.d := by
    have : len S s.id s.c = Ln S s := by rw [hLs', hid]
    omega
  have hN : NewM S { s with ph := .pick, d := 0 } ↔ NewM S s := by
    simp [NewM, hph, hlt]
  obtain ⟨htk, hus, hE⟩ := tok_congr (S := S) (s := s) (s' := { s with ph := .pick, d := 0 })
    rfl rfl hO hN
  refine ⟨?_, hE.ge, (by rw [htk]), (fun y _ => by rw [htk]), (fun hc => by simp [Com] at hc),
    (by rw [hus]), Or.inr ?_⟩
  · rw [afterAct_wait'']
    exact agOK_home hb hid hA.hc rfl (by simp) (fun _ => ⟨by simp only; omega, hcm⟩) (by simp)
      (by simp) (by simp)
  · rw [afterAct_wait'']
    exact mu_lt_rank rfl (by simp [rank, hph]) (by omega)

/-- Back from picking up the old marker: the count goes up. -/
lemma step_pick_home (hb : b ≠ h) {j : Fin 2} {s so : St} {x : ℕ}
    (hA : AgOK S b j s .here h so) {st' : Status D} {x' : V} {s2 : St}
    (hAo : AgOK S b (oth j) so st' x' s2) (hph : s.ph = .pick)
    (hd2 : s.d = 2 * Ln S s) :
    StepOK S b j s h x so { s with c := s.c + 1, ph := .rd 0, d := 0 } x .wait := by
  have hid := hA.hid
  have ht := tgt_pick s hph
  obtain ⟨hc1, hcm⟩ := hA.hpick hph
  have hm := mm_lt S hb j
  have hLs' : Ln S s = len S j (s.c - 1) := by rw [Ln_of S s ht, hid]
  have hL1 : 1 ≤ Ln S s := by rw [hLs']; exact len_pos S (by omega)
  have hLs := Ln_le hb hA hAo
  have hNs : NewM S s := Or.inr hph
  have hOs : ¬ OldM S s := fun h1 => h1.2 ⟨hph, by rw [hid, ← hLs']; omega⟩
  have hOs' : OldM S { s with c := s.c + 1, ph := .rd 0, d := 0 } := ⟨by simp, by simp⟩
  have hNs' : ¬ NewM S { s with c := s.c + 1, ph := .rd 0, d := 0 } := by simp [NewM]
  have hTs' : hT { s with c := s.c + 1, ph := .rd 0, d := 0 } = hT s := by
    simp [hT]; omega
  have htk : ∀ y, tok S { s with c := s.c + 1, ph := .rd 0, d := 0 } y = tok S s y := by
    intro y
    unfold tok
    simp only [hTs', hOs', hNs', hOs, hNs, true_and, false_and, ↓reduceIte,
      Nat.add_sub_cancel]
    ring
  have hus : used S { s with c := s.c + 1, ph := .rd 0, d := 0 } = used S s := by
    simp [used, hTs', hOs, hOs', hNs, hNs']
  have hE : E S { s with c := s.c + 1, ph := .rd 0, d := 0 } = E S s := by
    simp [E, hNs, hNs']
  refine ⟨?_, hE.ge, (by rw [htk]), (fun y _ => by rw [htk]), (fun hc => by simp [Com] at hc),
    (by rw [hus]), Or.inr ?_⟩
  · rw [afterAct_wait'']
    exact agOK_home hb hid (by simp; omega) rfl (by simp) (by simp) (by simp) (by simp)
      (by simp)
  · rw [afterAct_wait'']
    exact mu_lt_count rfl (by simp [rank, hph]) (by omega)

/-! ### Every action -/

/-- **Every action of an agent at a node achieves `StepOK`.** -/
lemma stepOK_act (hb : b ≠ h) {j : Fin 2} {s so : St} {x0 : V} {x : ℕ}
    (hA : AgOK S b j s .here x0 so) {st' : Status D} {x' : V} {s2 : St}
    (hAo : AgOK S b (oth j) so st' x' s2) (hx : x = tok S s x0 + tok S so x0) :
    StepOK S b j s x0 x so (actF S s x).1 (actF S s x).2.1 (actF S s x).2.2 := by
  have hid := hA.hid
  by_cases hdl : s.d < 2 * Ln S s
  · -- on a round trip
    cases ht : tgt s with
    | none => rw [Ln_none S s ht] at hdl; omega
    | some jk =>
      obtain ⟨j', k⟩ := jk
      obtain ⟨hk, -⟩ := tgt_bound hA hAo ht
      have hkm : k < S.seq.length := by have := mm_lt S hb j'; omega
      obtain ⟨p, hp, hval, -⟩ := port_lemma S (i := j') (c := k) hkm (d := s.d)
        (by rw [← Ln_of S s ht]; exact hdl)
      obtain ⟨hx0, -⟩ := hA.hhere rfl
      have hp' : pW S s s.d = some p := by rw [pW_of S s ht]; exact hp
      have hval' : p.val < G.degree x0 := by
        rw [hx0, U_of S s ht, Ln_of S s ht]; exact hval
      by_cases hdL : s.d = Ln S s
      · have hr : actF S s x = (farSt s x, farW s x, .go p) := by
          simp only [actF, hdl, ↓reduceIte, hp']
          rw [ite_eq_left hdL]
        rw [hr]
        cases hph : s.ph with
        | rd k' =>
          cases k' with
          | zero => rw [tgt_rd0 s hph] at ht; cases ht
          | succ k' =>
            have ht' := tgt_rd s k' hph
            rw [ht] at ht'
            simp only [Option.some.injEq, Prod.mk.injEq] at ht'
            obtain ⟨hj', hkk⟩ := ht'
            subst hkk hj'
            have hk1 : k + 1 ≤ E S so := (hA.hrd k hph).1 (by omega)
            have hEo := hAo.E_le
            have hx0' := far_node hA ht hkm hdL
            obtain ⟨hz, hT⟩ := read_tok hb hA hAo hk1
            rw [hid] at hx0'
            rw [← hx0'] at hz hT
            by_cases h1x : 1 ≤ x
            · have : farSt s x = { s with ph := .fd (k + 1), d := s.d + 1 } := by
                simp [farSt, hph, h1x]
              rw [this, show farW s x = x by simp [farW, hph]]
              exact step_read_found hb hA hAo hph hdL hp' hval' hx h1x
            · have : farSt s x = { s with d := s.d + 1 } := by simp [farSt, hph, h1x]
              rw [this, show farW s x = x by simp [farW, hph]]
              refine step_plain hA ht hdl (fun h1 => by rw [hph] at h1; cases h1)
                (fun h1 => by rw [hph] at h1; cases h1) (fun k' hk' _ => ?_) hp' hval'
              rw [hph] at hk'
              simp only [Ph.rd.injEq, add_left_inj] at hk'
              subst hk'
              exact absent_next hk1 (by rw [← hT]; omega)
        | fd k' =>
          have : farSt s x = { s with d := s.d + 1 } := by simp [farSt, hph]
          rw [this, show farW s x = x by simp [farW, hph]]
          exact step_plain hA ht hdl (fun h1 => by rw [hph] at h1; cases h1)
            (fun h1 => by rw [hph] at h1; cases h1) (fun k'' hk'' => by rw [hph] at hk''; cases hk'')
            hp' hval'
        | dec a => rw [tgt_dec s a hph] at ht; cases ht
        | trip =>
          have : farSt s x = { s with d := s.d + 1 } := by simp [farSt, hph]
          rw [this, show farW s x = x + 1 by simp [farW, hph]]
          exact step_tripfar hA hb hph hdL hp' hval'
        | pick =>
          have : farSt s x = { s with d := s.d + 1 } := by simp [farSt, hph]
          rw [this, show farW s x = x - 1 by simp [farW, hph]]
          exact step_pickfar hA hb hph hdL hp' hval' (by omega)
      · have hr : actF S s x = ({ s with d := s.d + 1 }, x, .go p) := by
          simp only [actF, hdl, ↓reduceIte, hp', hdL]
        rw [hr]
        exact step_plain hA ht hdl (fun _ => hdL) (fun _ => hdL) (fun _ _ h1 => absurd h1 hdL)
          hp' hval'
  · -- at home
    have hd2 : s.d = 2 * Ln S s := by have := hA.hd; omega
    have hx0 := home_x0 hA hd2
    subst hx0
    have hxh : x = hT s + hT so := by rw [hx]; exact board_h hb hA hAo
    have hr : actF S s x = endAct S s x := by simp only [actF, hdl, ↓reduceIte]
    rw [hr]
    cases hph : s.ph with
    | rd k' =>
      cases k' with
      | zero =>
        by_cases hy : hasH (oth s.id) x = true
        · have : endAct S s x = ({ s with ph := .rd 1, d := 0 }, x, .wait) := by
            simp [endAct, hph, hy]
          rw [this]; exact step_flag_yes hb hA hAo hph hxh hy
        · have : endAct S s x = ({ s with ph := .dec 0, d := 0 }, x, .wait) := by
            simp [endAct, hph, hy]
          rw [this]; exact step_flag_no hb hA hAo hph hxh hy
      | succ k' =>
        have : endAct S s x = ({ s with ph := .rd (k' + 2), d := 0 }, x, .wait) := by
          simp [endAct, hph]
        rw [this]; exact step_stage hb hA hAo hph hd2
    | fd k' =>
      cases k' with
      | zero => exact absurd hph hA.hfd0
      | succ k' =>
        have : endAct S s x = ({ s with ph := .dec (k' + 1), d := 0 }, x, .wait) := by
          simp [endAct, hph]
        rw [this]; exact step_found_home hb hA hAo hph hd2
    | dec a =>
      by_cases hle : S.seq.length - 1 ≤ s.c + a
      · have : endAct S s x = (s, x, .stop (path S s.id s.c)) := by simp [endAct, hph, hle]
        rw [this]; exact step_stop hb hA hAo hph hle
      · have : endAct S s x = ({ s with ph := .trip, d := 0 }, x, .wait) := by
          simp [endAct, hph, hle]
        rw [this]; exact step_go hb hA hph hle
    | trip =>
      by_cases hc0 : s.c = 0
      · have : endAct S s x = ({ s with c := 1, ph := .rd 0, d := 0 }, x + wt s.id, .wait) := by
          simp [endAct, hph, hc0]
        rw [this]; exact step_flag_drop hb hA hAo hph hd2 hc0
      · have : endAct S s x = ({ s with ph := .pick, d := 0 }, x, .wait) := by
          simp [endAct, hph, hc0]
        rw [this]; exact step_to_pick hb hA hAo hph hd2 hc0
    | pick =>
      have : endAct S s x = ({ s with c := s.c + 1, ph := .rd 0, d := 0 }, x, .wait) := by
        simp [endAct, hph]
      rw [this]; exact step_pick_home hb hA hAo hph hd2

end Steps

/-! ## Every step preserves the invariant -/

section Run

variable {G : PortGraph V D} {h : V} {S : StNumbering G h} {b : V}

lemma good_here (hb : b ≠ h) (c : Cfg V D) (hI : Inv S b c) (j : Fin 2)
    (hs : c.status j = .here) :
    Good S b c (step (net G) b (tokProto S) c (j, true)) j := by
  have hA := hI.1 j
  unfold AgOf at hA
  rw [hs] at hA
  have hAo := hI.1 (oth j)
  unfold AgOf at hAo
  have hK := stepOK_act hb hA hAo (board_split hI j (c.pos j))
  exact good_of_act c j hs _ _ _ rfl hK.hA hK.hE hK.htok hK.htok' hK.hcom hK.hused hK.hmu

lemma good_transit (hb : b ≠ h) (c : Cfg V D) (hI : Inv S b c) (j : Fin 2) (p : Fin D)
    (hs : c.status j = .transit p) :
    Good S b c (step (net G) b (tokProto S) c (j, true)) j := by
  rw [step_transit _ _ _ c j p hs]
  have hA := hI.1 j
  unfold AgOf at hA
  have hAo := hI.1 (oth j)
  unfold AgOf at hAo
  obtain ⟨hd1, hpo, hx⟩ := hA.htr p hs
  generalize hsd : c.state j = s at hA hd1 hpo hx
  have hid := hA.hid
  cases ht : tgt s with
  | none => rw [pW, ht] at hpo; cases hpo
  | some jk =>
    obtain ⟨j', k⟩ := jk
    obtain ⟨hk, hk2⟩ := tgt_bound hA hAo ht
    have hkm : k < S.seq.length := by have := mm_lt S hb j'; omega
    have hdd := hA.hd
    rw [Ln_of S s ht] at hdd
    obtain ⟨q, hq, hval, hnb⟩ := port_lemma S (i := j') (c := k) hkm (d := s.d - 1) (by omega)
    rw [pW_of S s ht] at hpo
    rw [hpo] at hq
    obtain rfl : p = q := Option.some.inj hq
    rw [Nat.sub_add_cancel hd1] at hnb
    rw [U_of S s ht, Ln_of S s ht] at hx
    rw [← hx] at hnb
    have hnb' : (net G).nbr (c.pos j) p = u S j' k (dist (len S j' k) s.d) := hnb
    have hdl := dist_le (len S j' k) s.d
    unfold arriveStep
    rw [hnb']
    by_cases hbd : u S j' k (dist (len S j' k) s.d) = b
    · rw [ite_eq_left hbd]
      obtain ⟨hkm', hdlen⟩ := (u_eq_b_iff S hb hk hdl).1 hbd
      obtain ⟨htp, hj', hkc⟩ := hk2 hkm'
      refine ⟨?_, by simp [hsd], fun y => by simp, fun hc => Or.inl (by simpa [hsd] using hc),
        fun hh => by simp [hs] at hh, Or.inl (Or.inl (by simp))⟩
      simp only [Function.update_self, hsd]
      exact { hA with
        hhere := fun hh => by cases hh
        htr := fun q hh => by cases hh
        hdead := fun _ => ⟨htp, by rw [← hkc, hkm', hj']⟩
        hdone := fun o hh => by cases hh }
    · rw [ite_eq_right hbd]
      refine ⟨?_, by simp [hsd], fun y => by simp, fun hc => Or.inl (by simpa [hsd] using hc),
        fun hh => by simp [hs] at hh, Or.inr ?_⟩
      · simp only [Function.update_self, hsd]
        refine { hA with
          hhere := fun _ => ⟨by rw [U_of S s ht, Ln_of S s ht], fun htp hcm => ?_⟩
          htr := fun q hh => by cases hh
          hdead := fun hh => by cases hh
          hdone := fun o hh => by cases hh }
        have h1 := hA.htrip htp hcm
        rw [tgt_trip s htp] at ht
        simp only [Option.some.injEq, Prod.mk.injEq] at ht
        obtain ⟨hj1, hk1⟩ := ht
        subst hk1
        rw [← hj1, hid] at hbd
        rcases Nat.lt_or_eq_of_le h1 with h2 | h2
        · exact h2
        · exfalso; apply hbd
          rw [h2, show BlackHoleMapTwoAgents.dist (len S j s.c) (len S j s.c) = len S j s.c by
            simp [BlackHoleMapTwoAgents.dist]]
          exact (u_eq_b_iff S hb (by rw [hcm]) le_rfl).2 ⟨hcm, rfl⟩
      · simp only [Function.update_self, mu, tau, hs, hsd]
        omega

lemma inv_init : Inv S b (init (k := 2) (tokProto S) h) := by
  have hst : ∀ i : Fin 2, (init (k := 2) (tokProto S) h).state i = ⟨i, 0, .rd 0, 0⟩ := by
    intro i
    show (⟨⟨i.val % 2, _⟩, 0, .rd 0, 0⟩ : St) = ⟨i, 0, .rd 0, 0⟩
    congr 1
    exact Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have htok : ∀ (i : Fin 2) y, tok S (⟨i, 0, .rd 0, 0⟩ : St) y = 0 := by
    intro i y
    simp [tok, hT, OldM, NewM]
  refine ⟨fun i => ?_, fun y => ?_, ?_⟩
  · unfold AgOf
    rw [hst i, hst (oth i)]
    refine ⟨rfl, Nat.zero_le _, Nat.zero_le _, fun _ => rfl, by simp, by simp, by simp,
      fun _ => ⟨?_, by simp⟩, (fun q hq => by cases hq), (fun hh => by cases hh),
      (fun o hh => by cases hh), (fun k hk => by simp at hk), (fun k hk => by simp at hk),
      (fun a ha => by simp at ha)⟩
    show h = _
    simp [BlackHoleMapTwoAgents.dist, U_zero]
  · rw [hst 0, hst 1, htok, htok]; rfl
  · rintro ⟨h0, -⟩
    rw [hst 0] at h0
    obtain ⟨-, h1 | ⟨a, h1, -⟩ | ⟨k, h1, -⟩⟩ := h0 <;> simp at h1

lemma inv_of_good (c : Cfg V D) (hI : Inv S b c) (j : Fin 2)
    (hG : Good S b c (step (net G) b (tokProto S) c (j, true)) j) :
    Inv S b (step (net G) b (tokProto S) c (j, true)) := by
  obtain ⟨p1, p2, -, p4⟩ := step_other (net G) b (tokProto S) c (j, true) (oth j) (oth_ne j)
  exact inv_glue c _ j hI p4 p2 p1 hG

lemma inv_step (hb : b ≠ h) (c : Cfg V D) (hI : Inv S b c) (e : Fin 2 × Bool) :
    Inv S b (step (net G) b (tokProto S) c e) := by
  obtain ⟨j, x⟩ := e
  cases x with
  | false => simpa using hI
  | true =>
    cases hs : c.status j with
    | here => exact inv_of_good c hI j (good_here hb c hI j hs)
    | transit p => exact inv_of_good c hI j (good_transit hb c hI j p hs)
    | dead => rw [step_dead _ _ _ c j hs]; exact hI
    | done o => rw [step_done _ _ _ c j o hs]; exact hI

lemma inv_run (hb : b ≠ h) (σ : ℕ → Fin 2 × Bool) :
    ∀ t, Inv S b (run (net G) b h (tokProto S) σ t)
  | 0 => inv_init
  | t + 1 => inv_step hb _ (inv_run hb σ t) (σ t)

lemma step_not_mine (c : Cfg V D) (e : Fin 2 × Bool) (i : Fin 2) (he : e ≠ (i, true)) :
    (step (net G) b (tokProto S) c e).state i = c.state i ∧
      (step (net G) b (tokProto S) c e).status i = c.status i := by
  by_cases hi : i = e.1
  · obtain ⟨j, x⟩ := e
    simp only at hi
    subst hi
    cases x with
    | false => simp
    | true => exact absurd rfl he
  · obtain ⟨-, h2, -, h4⟩ := step_other (net G) b (tokProto S) c e i hi
    exact ⟨h4, h2⟩

/-- **Progress**. -/
lemma live (hb : b ≠ h) (σ : ℕ → Fin 2 × Bool) (i : Fin 2) :
    ∀ t, Term ((run (net G) b h (tokProto S) σ t).status i) ∨
      count σ i t ≤ mu S ((run (net G) b h (tokProto S) σ t).state i)
        ((run (net G) b h (tokProto S) σ t).status i) := by
  intro t
  induction t with
  | zero => right; simp [count]
  | succ t ih =>
    have hI := inv_run (S := S) hb σ t
    change Term ((step (net G) b (tokProto S) (run (net G) b h (tokProto S) σ t)
        (σ t)).status i) ∨ count σ i (t + 1) ≤
      mu S ((step (net G) b (tokProto S) (run (net G) b h (tokProto S) σ t) (σ t)).state i)
        ((step (net G) b (tokProto S) (run (net G) b h (tokProto S) σ t) (σ t)).status i)
    rw [count_succ]
    set c := run (net G) b h (tokProto S) σ t
    by_cases he : σ t = (i, true)
    · simp only [he, ↓reduceIte]
      by_cases ht : Term (c.status i)
      · left
        rcases ht with hd | ⟨o, ho⟩
        · exact Or.inl (step_dead_stable _ _ _ c _ i hd)
        · exact Or.inr ⟨o, (step_done_stable _ _ _ c _ i o ho).1⟩
      · have hih := ih.resolve_left ht
        have hG : Good S b c (step (net G) b (tokProto S) c (i, true)) i := by
          cases hs : c.status i with
          | here => exact good_here hb c hI i hs
          | transit p => exact good_transit hb c hI i p hs
          | dead => exact absurd (Or.inl hs) ht
          | done o => exact absurd (Or.inr ⟨o, hs⟩) ht
        rcases hG.2.2.2.2.2 with h1 | h1
        · exact Or.inl h1
        · right; omega
    · simp only [he, ↓reduceIte, add_zero]
      obtain ⟨h1, h2⟩ := step_not_mine c (σ t) i he
      rw [h1, h2]
      exact ih

/-- The measure is bounded. -/
lemma mu_le (hb : b ≠ h) (c : Cfg V D) (hI : Inv S b c) (i : Fin 2) :
    mu S (c.state i) (c.status i) ≤ S.seq.length * ((S.seq.length + 4) * (4 * Lsum S + 4)) +
      (S.seq.length + 3) * (4 * Lsum S + 4) + 4 * Lsum S := by
  have hA := hI.1 i
  have hAo := hI.1 (oth i)
  unfold AgOf at hA hAo
  have hm := mm_lt S hb i
  have hmo := mm_lt S hb (oth i)
  have hEo := hAo.E_le
  have hc : (c.state i).c ≤ S.seq.length := by have := hA.hc; omega
  have hLs := Ln_le hb hA hAo
  have hd := hA.hd
  have hr : rank S.seq.length (c.state i) ≤ S.seq.length + 3 := by
    unfold rank
    split
    · rename_i k hk
      cases k with
      | zero => omega
      | succ k =>
        have h1 := hA.hrd k hk
        by_cases hdl : (c.state i).d ≤ Ln S (c.state i)
        · have := h1.1 hdl; omega
        · have := h1.2 (by omega); omega
    · rename_i k hk
      have := hA.hfd k hk; omega
    · omega
    · omega
    · omega
  have ht : tau (c.state i) (c.status i) ≤ 4 * Lsum S := by
    cases c.status i <;> simp only [tau] <;> omega
  unfold mu
  have h1 : (c.state i).c * ((S.seq.length + 4) * (4 * Lsum S + 4)) ≤
      S.seq.length * ((S.seq.length + 4) * (4 * Lsum S + 4)) := Nat.mul_le_mul_right _ hc
  have h2 : rank S.seq.length (c.state i) * (4 * Lsum S + 4) ≤
      (S.seq.length + 3) * (4 * Lsum S + 4) := Nat.mul_le_mul_right _ hr
  omega

/-- **The main theorem (internal form)**: the two agents with the token protocol locate the
black hole, against every fair schedule. -/
theorem tokProto_solves (hb : b ≠ h) : Solves G h b (tokProto S) 2 := by
  refine ⟨by norm_num, fun σ hσ => ?_⟩
  set K := S.seq.length * ((S.seq.length + 4) * (4 * Lsum S + 4)) +
      (S.seq.length + 3) * (4 * Lsum S + 4) + 4 * Lsum S + 1
  obtain ⟨t₀, h₀⟩ := count_unbounded σ hσ 0 K
  obtain ⟨t₁, h₁⟩ := count_unbounded σ hσ 1 K
  refine ⟨max t₀ t₁, ?_⟩
  set T := max t₀ t₁
  have hc : ∀ i : Fin 2, K ≤ count σ i T := by
    intro i
    fin_cases i
    · exact h₀.trans (count_mono σ 0 (le_max_left _ _))
    · exact h₁.trans (count_mono σ 1 (le_max_right _ _))
  have hI := inv_run (S := S) hb σ T
  have hterm : ∀ i, Term ((run (net G) b h (tokProto S) σ T).status i) := fun i =>
    (live hb σ i T).resolve_right (by
      have := mu_le hb _ hI i; have := hc i; omega)
  have halive : ∃ i, Alive (run (net G) b h (tokProto S) σ T) i := by
    by_contra hcon
    push Not at hcon
    have d0 := (hI.1 0).hdead (not_not.mp (hcon 0))
    have d1 := (hI.1 1).hdead (not_not.mp (hcon 1))
    exact hI.2.2 ⟨⟨d0.2, Or.inl d0.1⟩, ⟨d1.2, Or.inl d1.1⟩⟩
  refine ⟨halive, fun i hi => ?_⟩
  rcases hterm i with hd | ⟨o, ho⟩
  · exact absurd hd hi
  · obtain ⟨hx, hoo, hcm⟩ := (hI.1 i).hdone o ho
    refine ⟨o, ho, ?_⟩
    rw [hx, hoo, hcm]
    exact follow_path S hb i

/-- **The tokens are conserved**: in every reachable configuration, the action of an agent at a
node changes the tokens there by exactly the change of the tokens it has put down
(`used`), which is at most `4`.  So the protocol is played with four tokens per agent
without ever lacking one (`Assemble.BlackHole.tokenize`). -/
theorem tokProto_used (hb : b ≠ h) (σ : ℕ → Fin 2 × Bool) (t : ℕ) (i : Fin 2)
    (hs : (run (net G) b h (tokProto S) σ t).status i = .here) :
    ((tokProto S).act ((run (net G) b h (tokProto S) σ t).state i)
        (viewOf (net G) (run (net G) b h (tokProto S) σ t) i)).2.1 +
      used S ((run (net G) b h (tokProto S) σ t).state i) =
    (run (net G) b h (tokProto S) σ t).board ((run (net G) b h (tokProto S) σ t).pos i) +
      used S ((tokProto S).act ((run (net G) b h (tokProto S) σ t).state i)
        (viewOf (net G) (run (net G) b h (tokProto S) σ t) i)).1 := by
  set c := run (net G) b h (tokProto S) σ t
  have hI := inv_run (S := S) hb σ t
  have hA := hI.1 i
  unfold AgOf at hA
  rw [hs] at hA
  have hAo := hI.1 (oth i)
  unfold AgOf at hAo
  exact (stepOK_act hb hA hAo (board_split hI i (c.pos i))).hused

end Run

/-- The initial states have put down no token. -/
theorem used_init {G : PortGraph V D} {h : V} (S : StNumbering G h) (n : ℕ) :
    used S ((tokProto S).init n) = 0 := by
  simp [tokProto, used, hT, OldM, NewM]

/-! ## The coded protocol -/

/-- The code of a phase. -/
def encPh : Ph → ℕ
  | .rd k => Nat.pair 0 k
  | .fd k => Nat.pair 1 k
  | .dec a => Nat.pair 2 a
  | .trip => Nat.pair 3 0
  | .pick => Nat.pair 4 0

/-- Decoding a phase. -/
def decPh (n : ℕ) : Ph :=
  match (Nat.unpair n).1 with
  | 0 => .rd (Nat.unpair n).2
  | 1 => .fd (Nat.unpair n).2
  | 2 => .dec (Nat.unpair n).2
  | 3 => .trip
  | _ => .pick

lemma decPh_encPh (p : Ph) : decPh (encPh p) = p := by
  cases p <;> simp [encPh, decPh, Nat.unpair_pair]

/-- The code of a state. -/
def encS (s : St) : ℕ := Nat.pair s.id.val (Nat.pair s.c (Nat.pair (encPh s.ph) s.d))

/-- Decoding a state. -/
def decS (n : ℕ) : St :=
  ⟨⟨(Nat.unpair n).1 % 2, Nat.mod_lt _ (by norm_num)⟩, (Nat.unpair (Nat.unpair n).2).1,
    decPh (Nat.unpair (Nat.unpair (Nat.unpair n).2).2).1,
    (Nat.unpair (Nat.unpair (Nat.unpair n).2).2).2⟩

lemma decS_encS (s : St) : decS (encS s) = s := by
  obtain ⟨⟨i, hi⟩, c, p, d⟩ := s
  simp [encS, decS, Nat.unpair_pair, Nat.mod_eq_of_lt hi, decPh_encPh]

/-- **The two-agent token protocol with the map `S`**, states coded by natural numbers; the
whiteboard of a node is its number of tokens. -/
noncomputable def tokProtoCoded {G : PortGraph V D} {h : V} (S : StNumbering G h) :
    Protocol ℕ ℕ D :=
  BlackHoleRingTwoAgents.codeProtocol (tokProto S) encS decS id id

#print axioms tokProto_solves
#print axioms tokProto_used

end MobilityMatters.Papers.BlackHoleTokensMapTwoAgents
