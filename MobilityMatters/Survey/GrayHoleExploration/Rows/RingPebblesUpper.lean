module

public import MobilityMatters.Formalization.Bound.GrayHoleExploration.RingPebbles
public import MobilityMatters.Survey.GrayHoleExploration.RingCoords
public import MobilityMatters.Survey.GrayHoleExploration.RingTour
public import MobilityMatters.Survey.GrayHoleExploration.RingUpperTour
public import Mathlib.Data.Nat.Pairing

@[expose] public section

/-!
# Three agents with two pebbles explore a ring (hub task #6258)

One protocol for three agents at one home with two pebbles explores every oriented ring with a
Byzantine black hole perpetually.

## Table: source → Lean name → status

| Source | Lean name | Status |
|---|---|---|
| [Goswami2025Perpetual] Thm 7 p. 7 (sufficiency) and Thm 8 p. 9: 3 agents with a common home, two pebbles at the home, `O(log n)` bits per agent | `ring_pebbles_upper` | PROVED (the row) |
| the protocol, its correctness, its memory | `proto`, `explores`, `stateBound` | DEFINED, PROVED, PROVED |
| one round of a run, and the tour | `RingUpperTour.step`, `RingUpperTour.tour_io` | PROVED (shared, not in this file; hub task #6478) |
| necessity of three agents (Thm 7, Cor. 4 p. 6) | — | not in this file (hub task #6256) |

## The protocol

All agents know `n`, their identifier and the round number.  The home is node `0`.

1. **Circle.**  Agents 0 and 1 circle clockwise; agent 2 waits at the home.  Every three rounds
   agents 0 and 1 are together on a node `w`, and a pebble (the marker) lies on `w - 1`.  Agent 0 goes
   to `w + 1` and waits there.  Agent 1 fetches the marker, drops it on `w` and joins agent 0.  The
   other pebble stays at the home.
2. **Both are destroyed.**  Then the hole is the node after the marker.  Agent 2 misses them when they
   should pass the home, and walks clockwise to the marker.
3. **Agent 1 misses agent 0, or the marker.**  Then agent 1 stands on the hole, and leaves it.
4. **Agent 0 misses agent 1.**  Then the hole is `w - 1` or `w`.  Agent 0 walks on clockwise to agent 2
   and tells it.  From then on agent 0 visits the nodes up to `w - 1` and agent 2 the nodes from `w`
   on, each from its side, and they meet at the home every `2n` rounds.  If one is missing, the
   other knows the hole.
5. **Tour.**  An agent that knows the hole goes back and forth on the other `n - 1` nodes.

## Declared deviations

* The protocol follows the idea of `PerpExplore-Coloc-Pbl` (Sect. 4.1, App. 9), but is simplified.
  In case 4 agent 0 tells agent 2 the two candidates face to face, a message of `O(log n)` bits;
  in the source it leaves its pebble as a sign.  The model has face-to-face messages.  The second
  pebble never leaves the home; two pebbles there tell agent 2 that the marker is at the home.
* The memory `bits` counts the state of an agent; `2 log2 n + 10` bits suffice.
-/

namespace MobilityMatters.Survey.GrayHoleExploration.Rows.RingPebblesUpper

open MobilityMatters.Formalization MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GrayHole
open MobilityMatters.Survey.GrayHoleExploration.Models
open MobilityMatters.Survey.GrayHoleExploration.RingCoords
open MobilityMatters.Survey.GrayHoleExploration.RingTour
open MobilityMatters.Survey.GrayHoleExploration.RingUpperTour

set_option linter.unusedSectionVars false

/-! ## The protocol -/

/-- The states of the agents. -/
inductive Q where
  | lead (j w : ℕ)
  | fetch (w : ℕ)
  | back (w : ℕ)
  | fwd (w : ℕ)
  | init (b : ℕ)
  | ret (c w : ℕ)
  | wait (c : ℕ)
  | seek
  | dance (b : Bool) (c d : ℕ)
  | tour (m : ℕ)

/-- The state as a number. -/
def enc : Q → ℕ
  | .lead j w => 12 * Nat.pair j w
  | .fetch w => 12 * Nat.pair 0 w + 1
  | .back w => 12 * Nat.pair 0 w + 2
  | .fwd w => 12 * Nat.pair 0 w + 3
  | .init b => 12 * Nat.pair 0 b + 4
  | .ret c w => 12 * Nat.pair c w + 5
  | .wait c => 12 * Nat.pair 0 c + 6
  | .seek => 7
  | .dance true c d => 12 * Nat.pair c d + 8
  | .dance false c d => 12 * Nat.pair c d + 9
  | .tour m => 12 * Nat.pair 0 m + 10

/-- The state of a number. -/
def dec (s : ℕ) : Q :=
  if s % 12 = 0 then .lead (s / 12).unpair.1 (s / 12).unpair.2 else
  if s % 12 = 1 then .fetch (s / 12).unpair.2 else
  if s % 12 = 2 then .back (s / 12).unpair.2 else
  if s % 12 = 3 then .fwd (s / 12).unpair.2 else
  if s % 12 = 4 then .init (s / 12).unpair.2 else
  if s % 12 = 5 then .ret (s / 12).unpair.1 (s / 12).unpair.2 else
  if s % 12 = 6 then .wait (s / 12).unpair.2 else
  if s % 12 = 7 then .seek else
  if s % 12 = 8 then .dance true (s / 12).unpair.1 (s / 12).unpair.2 else
  if s % 12 = 9 then .dance false (s / 12).unpair.1 (s / 12).unpair.2 else
  .tour (s / 12).unpair.2

/-- Decoding an encoded state recovers the state: `dec` is a left inverse of `enc` on `Q`. -/
theorem dec_enc (q : Q) : dec (enc q) = q := by
  have key : ∀ c j : ℕ, j < 12 → (12 * c + j) % 12 = j ∧ (12 * c + j) / 12 = c := by
    intro c j hj
    constructor <;> omega
  rcases q with ⟨j, w⟩ | w | w | w | b | ⟨c, w⟩ | c | _ | ⟨_ | _, c, d⟩ | m
  · have := key (Nat.pair j w) 0 (by omega)
    simp only [Nat.add_zero] at this
    simp [enc, dec, this.1, Nat.unpair_pair]
  · simp [enc, dec, (key (Nat.pair 0 w) 1 (by omega)).1, (key (Nat.pair 0 w) 1 (by omega)).2,
      Nat.unpair_pair]
  · simp [enc, dec, (key (Nat.pair 0 w) 2 (by omega)).1, (key (Nat.pair 0 w) 2 (by omega)).2,
      Nat.unpair_pair]
  · simp [enc, dec, (key (Nat.pair 0 w) 3 (by omega)).1, (key (Nat.pair 0 w) 3 (by omega)).2,
      Nat.unpair_pair]
  · simp [enc, dec, (key (Nat.pair 0 b) 4 (by omega)).1, (key (Nat.pair 0 b) 4 (by omega)).2,
      Nat.unpair_pair]
  · simp [enc, dec, (key (Nat.pair c w) 5 (by omega)).1, (key (Nat.pair c w) 5 (by omega)).2,
      Nat.unpair_pair]
  · simp [enc, dec, (key (Nat.pair 0 c) 6 (by omega)).1, (key (Nat.pair 0 c) 6 (by omega)).2,
      Nat.unpair_pair]
  · simp [enc, dec]
  · simp [enc, dec, (key (Nat.pair c d) 9 (by omega)).1, (key (Nat.pair c d) 9 (by omega)).2,
      Nat.unpair_pair]
  · simp [enc, dec, (key (Nat.pair c d) 8 (by omega)).1, (key (Nat.pair c d) 8 (by omega)).2,
      Nat.unpair_pair]
  · simp [enc, dec, (key (Nat.pair 0 m) 10 (by omega)).1, (key (Nat.pair 0 m) 10 (by omega)).2,
      Nat.unpair_pair]

/-- The node after `w` on the ring `1, …, n`, where `n` is the home. -/
def succW (n w : ℕ) : ℕ := if w = n then 1 else w + 1

/-- The candidate told by a message: agent 0 is back at the home. -/
def told (n : ℕ) (p : ℕ × ℕ) : Option ℕ :=
  match dec p.2 with
  | .ret c w => if w = n then some (min c n) else none
  | _ => none

/-- The candidate told by an agent at the same node. -/
def seen (n : ℕ) (v : View) : Option ℕ := v.mates.findSome? (told n)

/-- The moves of the patrol: agent 0 (`true`) visits `0, …, c`, agent 2 the nodes `n, …, c + 1`. -/
def dmove (n : ℕ) : Bool → ℕ → ℕ → Option ℕ
  | true, c, d => if d < c then some 0 else if d < 2 * c then some 1 else none
  | false, c, d =>
    if d < n - 1 - c then some 1 else if d < 2 * (n - 1 - c) then some 0 else none

/-- The rule of the protocol. -/
def rule (n : ℕ) : Q → View → Q × Action
  | .lead j w, v =>
    if j = 0 then
      if 1 ∈ v.mates.map Prod.fst then (.lead 1 (succW n w), go 0)
      else if w = 1 then (.tour (n - 3), stay) else (.ret (w - 2) w, stay)
    else if j = 1 then (.lead 2 w, stay) else (.lead 0 w, stay)
  | .fetch w, v => if 0 ∈ v.mates.map Prod.fst then (.back w, go 1) else (.tour 0, go 1)
  | .back w, v => if v.pebbles = 0 then (.tour 0, go 1) else (.fwd w, ⟨some 0, none, .pick⟩)
  | .fwd w, _ => (.fetch (succW n w), ⟨some 0, none, .drop⟩)
  | .init b, _ => if b = 0 then (.init 1, stay) else (.fwd n, stay)
  | .ret c w, _ => if w = n then (.dance true c 0, stay) else (.ret c (w + 1), go 0)
  | .wait c, v =>
    match seen n v with
    | some c' => (.dance false c' 0, stay)
    | none =>
      if c = 0 ∧ v.mates = [] then
        if 2 ≤ v.pebbles then (.tour 0, stay) else (.seek, go 0)
      else (.wait ((c + 1) % (3 * n)), stay)
  | .seek, v => if v.pebbles = 0 then (.seek, go 0) else (.tour 0, stay)
  | .dance b c d, v =>
    if d = 0 ∧ v.mates = [] then (.tour (if b = true then c else c - 1), stay)
    else (.dance b c ((d + 1) % (2 * n)), ⟨dmove n b c d, none, .keep⟩)
  | .tour m, _ => (.tour ((m + 1) % (2 * (n - 2))), if m < n - 2 then go 1 else go 0)

/-- **The protocol** for the ring of size `n`.  The message of an agent is its state. -/
def proto (n : ℕ) : Proto where
  init i := enc (if i = 0 then .lead 0 n else if i = 1 then .init 0 else .wait 0)
  say s := s
  act s v := (enc (rule n (dec s) v).1, (rule n (dec s) v).2)

/-! ## Memory -/

/-- The counters of a state are at most `3n`. -/
def Good (n : ℕ) : Q → Prop
  | .lead j w => j ≤ 3 * n ∧ w ≤ n
  | .fetch w => w ≤ n
  | .back w => w ≤ n
  | .fwd w => w ≤ n
  | .init b => b ≤ 3 * n
  | .ret c w => c ≤ 3 * n ∧ w ≤ n
  | .wait c => c ≤ 3 * n
  | .seek => True
  | .dance _ c d => c ≤ 3 * n ∧ d ≤ 3 * n
  | .tour m => m ≤ 3 * n

/-- If `told n p = some c`, then `c ≤ n`: when `dec p.2` is `.ret c' n` the value told is `min c' n`, and in every other case `told` returns `none`. -/
theorem told_le {n c : ℕ} {p : ℕ × ℕ} (h : told n p = some c) : c ≤ n := by
  unfold told at h
  split at h
  · split_ifs at h
    have := Option.some.inj h
    omega
  · exact absurd h (by simp)

/-- The rule preserves `Good` when `3 ≤ n`: for every view `v`, if `Good n q` holds (the walk counters `w` are at most `n` and the other counters at most `3 * n`), then `Good n (rule n q v).1` holds for the next state. -/
theorem good_rule {n : ℕ} (hn : 3 ≤ n) (q : Q) (v : View) (h : Good n q) :
    Good n (rule n q v).1 := by
  have hs : ∀ w, w ≤ n → succW n w ≤ n := by
    intro w hw
    unfold succW
    split_ifs <;> omega
  cases q with
  | lead j w =>
    obtain ⟨h1, h2⟩ : j ≤ 3 * n ∧ w ≤ n := h
    have := hs w h2
    simp only [rule]
    split_ifs <;> simp only [Good] <;> omega
  | fetch w =>
    have h2 : w ≤ n := h
    simp only [rule]
    split_ifs <;> simp only [Good] <;> omega
  | back w =>
    have h2 : w ≤ n := h
    simp only [rule]
    split_ifs <;> (simp only [Good]; omega)
  | fwd w => exact hs w h
  | init b =>
    simp only [rule]
    split_ifs <;> simp only [Good] <;> omega
  | ret c w =>
    obtain ⟨h1, h2⟩ : c ≤ 3 * n ∧ w ≤ n := h
    simp only [rule]
    split_ifs <;> simp only [Good] <;> omega
  | wait c =>
    have := Nat.mod_lt (c + 1) (show 0 < 3 * n by omega)
    simp only [rule]
    split
    · next c' hc' =>
      obtain ⟨p, -, hp⟩ := List.exists_of_findSome?_eq_some hc'
      have := told_le hp
      simp only [Good]
      omega
    · split_ifs <;> simp only [Good] <;> omega
  | seek =>
    simp only [rule]
    split_ifs <;> simp only [Good]
    omega
  | dance b c d =>
    obtain ⟨h1, h2⟩ : c ≤ 3 * n ∧ d ≤ 3 * n := h
    have := Nat.mod_lt (d + 1) (show 0 < 2 * n by omega)
    simp only [rule]
    split_ifs <;> simp only [Good] <;> omega
  | tour m =>
    have := Nat.mod_lt (m + 1) (show 0 < 2 * (n - 2) by omega)
    show (m + 1) % (2 * (n - 2)) ≤ 3 * n
    omega

/-- If `1 ≤ n` and both `a` and `b` are at most `3 * n`, then `Nat.pair a b + 1 ≤ 16 * (n * n)`. This bounds the paired counter used by `enc`. -/
theorem pair_lt {n a b : ℕ} (hn : 1 ≤ n) (ha : a ≤ 3 * n) (hb : b ≤ 3 * n) :
    Nat.pair a b + 1 ≤ 16 * (n * n) := by
  have h1 := Nat.pair_lt_max_add_one_sq a b
  have h2 : max a b + 1 ≤ 4 * n := by omega
  have h3 : (max a b + 1) ^ 2 ≤ (4 * n) ^ 2 := Nat.pow_le_pow_left h2 2
  have h4 : (4 * n) ^ 2 = 16 * (n * n) := by ring
  omega

/-- If `3 ≤ n` and `q` satisfies `Good n q`, then its code satisfies `enc q < 256 * (n * n)`. -/
theorem enc_lt {n : ℕ} (hn : 3 ≤ n) (q : Q) (h : Good n q) : enc q < 256 * (n * n) := by
  have hnn : 1 ≤ n * n := Nat.mul_pos (by omega) (by omega)
  rcases q with ⟨j, w⟩ | w | w | w | b | ⟨c, w⟩ | c | _ | ⟨_ | _, c, d⟩ | m <;>
    simp only [Good, enc] at h ⊢
  · have := pair_lt (n := n) (a := j) (b := w) (by omega) (by omega) (by omega)
    omega
  · have := pair_lt (n := n) (a := 0) (b := w) (by omega) (by omega) (by omega)
    omega
  · have := pair_lt (n := n) (a := 0) (b := w) (by omega) (by omega) (by omega)
    omega
  · have := pair_lt (n := n) (a := 0) (b := w) (by omega) (by omega) (by omega)
    omega
  · have := pair_lt (n := n) (a := 0) (b := b) (by omega) (by omega) (by omega)
    omega
  · have := pair_lt (n := n) (a := c) (b := w) (by omega) (by omega) (by omega)
    omega
  · have := pair_lt (n := n) (a := 0) (b := c) (by omega) (by omega) (by omega)
    omega
  · omega
  · have := pair_lt (n := n) (a := c) (b := d) (by omega) (by omega) (by omega)
    omega
  · have := pair_lt (n := n) (a := c) (b := d) (by omega) (by omega) (by omega)
    omega
  · have := pair_lt (n := n) (a := 0) (b := m) (by omega) (by omega) (by omega)
    omega

/-- The protocol acts by the rule on the coded states. -/
theorem acts (n : ℕ) : Acts enc (rule n) (proto n) := fun q v => by
  simp only [proto, dec_enc]

/-- The states `tour m` of the rule go back and forth on `n - 1` nodes. -/
theorem tour_rule (n : ℕ) : Tours n (rule n) Q.tour := fun _ _ => rfl

/-- `2 log2 n + 10` bits bound every state. -/
theorem stateBound (axes : GHAxes) (w : GHInst) (hn : 3 ≤ w.n) :
    StateBound axes (proto w.n) w (2 * Nat.log2 w.n + 10) := by
  intro ha B adv _ t i _
  obtain ⟨q, hq, hg⟩ := state_run (E := envOf axes w (proto w.n) B adv ha) (acts w.n)
    (c0 := initConfig axes.marking axes.pebbles (proto w.n) w.h w.start)
    (P := Good w.n) (good_rule hn)
    (i := i) ⟨_, rfl, by split_ifs <;> simp only [Good] <;> omega⟩ t
  have h1 := enc_lt hn q hg
  have h2 : w.n < 2 ^ (Nat.log2 w.n + 1) := Nat.lt_log2_self
  have h3 : 2 ^ (2 * Nat.log2 w.n + 10) =
      256 * (2 ^ (Nat.log2 w.n + 1) * 2 ^ (Nat.log2 w.n + 1)) := by
    rw [← pow_add, show 2 * Nat.log2 w.n + 10 =
      8 + (Nat.log2 w.n + 1 + (Nat.log2 w.n + 1)) by omega, pow_add 2 8]
    norm_num
  have h4 := Nat.mul_le_mul h2.le h2.le
  show ((envOf axes w (proto w.n) B adv ha).run _ t).state i < _
  rw [hq, h3]
  omega

/-- The memory is at least one bit when the team has at least two agents. -/
theorem one_le_bits (axes : GHAxes) (w : GHInst) (hn : 3 ≤ w.n) (hk : 1 < w.k) :
    1 ≤ bitsOf axes (proto w.n) w := by
  classical
  have hex : ∃ b, StateBound axes (proto w.n) w b := ⟨_, stateBound axes w hn⟩
  unfold bitsOf
  rw [dite_eq_left hex]
  by_contra hlt
  have h0 : Nat.find hex = 0 := by omega
  have hs := Nat.find_spec hex
  rw [h0] at hs
  have h1 := hs holeIdle ∅ advIdle (by simp) 0 ⟨1, hk⟩ (by simp)
  have h2 : 12 * Nat.pair 0 0 + 4 < 2 ^ 0 := h1
  norm_num at h2

/-! ## Runs of the protocol -/

/-- A run of the protocol from the home `nd H 0` with two pebbles there. -/
structure Ctx {n D : ℕ} [NeZero n] (E : Env n D 3) (c0 : Config n 3) (H : ℕ) : Prop where
  hn : 3 ≤ n
  ring : OrientedRing E.G
  noByz : E.B = ∅
  tok : E.marking = .tokens
  prot : E.P = proto n
  alive0 : ∀ i, c0.alive i = true
  st0 : c0.state 0 = enc (.lead 0 n)
  st1 : c0.state 1 = enc (.init 0)
  st2 : c0.state 2 = enc (.wait 0)
  pos0 : ∀ i, c0.pos i = nd H 0
  safe : (nd H 0 : Fin n) ≠ E.g
  carry0 : c0.carry 1 = 0
  peb0 : ∀ y, c0.pebbles y = if y = nd H 0 then 2 else 0

section Run

variable {n D : ℕ} [NeZero n] {E : Env n D 3} {c0 : Config n 3} {H : ℕ}

/-- A run of the protocol follows the rule. -/
theorem Ctx.prog (C : Ctx E c0 H) : Follows enc (rule n) E :=
  ⟨C.hn, C.ring, C.noByz, by rw [C.prot]; exact acts n⟩

/-- `RingUpperTour.St` for the states of this protocol. -/
abbrev St (E : Env n D 3) (c0 : Config n 3) (H t : ℕ) (i : Fin 3) (q : Q) (z : ℕ) : Prop :=
  RingUpperTour.St enc E c0 H t i q z

/-- `RingUpperTour.At` for the states of this protocol. -/
abbrev At (E : Env n D 3) (c0 : Config n 3) (H t : ℕ) (i : Fin 3) (q : Q) (z : ℕ) : Prop :=
  RingUpperTour.At enc E c0 H t i q z

/-! ### The other agents at a node -/

/-- The view of agent `i` at time `t` lists exactly the other agents that are up and on the same node.
`p ∈ (V E c0 t i).mates` if and only if there is an agent `j` with `j ≠ i`, `Up E c0 t j`,
`(E.run c0 t).pos j = (E.run c0 t).pos i`, and `p = (j.val, (E.run c0 t).state j)`.
The hypothesis `C` is a context of a run of the protocol from the home `nd H 0`. -/
theorem mem_mates_iff (C : Ctx E c0 H) {t : ℕ} {i : Fin 3} {p : ℕ × ℕ} :
    p ∈ (V E c0 t i).mates ↔ ∃ j, j ≠ i ∧ Up E c0 t j ∧
      (E.run c0 t).pos j = (E.run c0 t).pos i ∧ p = (j.val, (E.run c0 t).state j) := by
  have h := mates_iff C.prog (c0 := c0) (t := t) (i := i) (p := p)
  rw [C.prot] at h
  exact h

/-- An agent `j` that is not up at time `t` does not appear among the identifiers in the view
of agent `i` at time `t`: `j.val ∉ (V E c0 t i).mates.map Prod.fst`.
The hypothesis `C` is a context of a run of the protocol from the home `nd H 0`. -/
theorem ids_not (C : Ctx E c0 H) {t : ℕ} {i j : Fin 3} (hu : ¬ Up E c0 t j) :
    j.val ∉ (V E c0 t i).mates.map Prod.fst := by
  intro hm
  obtain ⟨p, hp, hj⟩ := List.mem_map.1 hm
  obtain ⟨j', -, h2, -, rfl⟩ := (mem_mates_iff C).1 hp
  have : j' = j := Fin.ext hj
  exact hu (this ▸ h2)

/-- If no agent `j` distinct from `i` is up at time `t`, then the view of agent `i` at time `t`
has no mates: `(V E c0 t i).mates = []`.
The hypothesis `C` is a context of a run of the protocol from the home `nd H 0`. -/
theorem mates_nil (C : Ctx E c0 H) {t : ℕ} {i : Fin 3} (h : ∀ j, j ≠ i → ¬ Up E c0 t j) :
    (V E c0 t i).mates = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro p hp
  obtain ⟨j, h1, h2, -⟩ := (mem_mates_iff C).1 hp
  exact h j h1 h2

/-- If an agent `j` distinct from `i` is up at time `t` and is on the same node as agent `i`
at time `t`, then the view of agent `i` at time `t` has a mate: `(V E c0 t i).mates ≠ []`.
The hypothesis `C` is a context of a run of the protocol from the home `nd H 0`. -/
theorem mates_ne (C : Ctx E c0 H) {t : ℕ} {i j : Fin 3} (hji : j ≠ i) (hu : Up E c0 t j)
    (hp : (E.run c0 t).pos j = (E.run c0 t).pos i) : (V E c0 t i).mates ≠ [] :=
  List.ne_nil_of_mem ((mem_mates_iff C).2 ⟨j, hji, hu, hp, rfl⟩)

/-- Among the three agents, the only identifiers distinct from `1` are `0` and `2`. -/
theorem ne_one : ∀ j : Fin 3, j ≠ 1 → j = 0 ∨ j = 2 := by decide

/-- Among the three agents, the only identifiers distinct from `2` are `0` and `1`. -/
theorem ne_two : ∀ j : Fin 3, j ≠ 2 → j = 0 ∨ j = 1 := by decide

/-- The only agent with identifier below `1` is agent `0`. -/
theorem lt_one : ∀ j : Fin 3, j < 1 → j = 0 := by decide

/-- The states of agent 1. -/
def Foll : Q → Prop
  | .fetch _ => True
  | .back _ => True
  | .fwd _ => True
  | .init _ => True
  | .tour _ => True
  | _ => False

/-- The states of agents 0 and 2. -/
def NoPeb : Q → Prop
  | .fetch _ => False
  | .back _ => False
  | .fwd _ => False
  | .init _ => False
  | _ => True

/-- The rule preserves the `Foll` states of agent 1: for every ring size `m`, state `q` and view `v`,
if `Foll q` holds (that is, `q` is `.fetch`, `.back`, `.fwd`, `.init` or `.tour`), then
`Foll (rule m q v).1` holds for the next state. -/
theorem foll_rule {m : ℕ} (q : Q) (v : View) (h : Foll q) : Foll (rule m q v).1 := by
  cases q <;> simp only [Foll] at h <;> simp only [rule] <;> (try split_ifs) <;> trivial

/-- The rule preserves the `NoPeb` states and never moves a pebble in them: for every ring size `m`,
state `q` and view `v`, if `NoPeb q` holds (that is, `q` is not `.fetch`, `.back`, `.fwd` or `.init`),
then `NoPeb (rule m q v).1` holds for the next state and `(rule m q v).2.peb = .keep`. -/
theorem noPeb_rule {m : ℕ} (q : Q) (v : View) (h : NoPeb q) :
    NoPeb (rule m q v).1 ∧ (rule m q v).2.peb = .keep := by
  cases q <;> simp only [NoPeb] at h <;> simp only [rule] <;> (try split) <;> (try split_ifs) <;>
    exact ⟨trivial, rfl⟩

/-- At every time `t`, agent 1's state is the encoding of a `Foll` state: there is a `q` with
`Foll q` and `(E.run c0 t).state 1 = enc q`.
The hypothesis `C` is a context of a run of the protocol from the home `nd H 0`. -/
theorem foll_run (C : Ctx E c0 H) (t : ℕ) : ∃ q, (E.run c0 t).state 1 = enc q ∧ Foll q :=
  state_run C.prog.acts (fun q v => foll_rule q v) ⟨_, C.st1, trivial⟩ t

/-- At every time `t`, an agent `i` distinct from `1` (hence agent `0` or agent `2`) is in a
`NoPeb` state: there is a `q` with `NoPeb q` and `(E.run c0 t).state i = enc q`.
The hypothesis `C` is a context of a run of the protocol from the home `nd H 0`. -/
theorem noPeb_run (C : Ctx E c0 H) {i : Fin 3} (hi : i ≠ 1) (t : ℕ) :
    ∃ q, (E.run c0 t).state i = enc q ∧ NoPeb q := by
  refine state_run C.prog.acts (fun q v h => (noPeb_rule q v h).1) ?_ t
  rcases ne_one i hi with rfl | rfl
  · exact ⟨_, C.st0, trivial⟩
  · exact ⟨_, C.st2, trivial⟩

/-- No candidate is told while agent 0 is not back at the home. -/
theorem seen_none (C : Ctx E c0 H) {t : ℕ}
    (h : Up E c0 t 0 → ∃ q, (E.run c0 t).state 0 = enc q ∧ ∀ c, q ≠ .ret c n) :
    seen n (V E c0 t 2) = none := by
  unfold seen
  rw [List.findSome?_eq_none_iff]
  intro p hp
  obtain ⟨j, h1, h2, -, rfl⟩ := (mem_mates_iff C).1 hp
  have key : ∃ q, (E.run c0 t).state j = enc q ∧ ∀ c, q ≠ .ret c n := by
    rcases ne_two j h1 with rfl | rfl
    · exact h h2
    · obtain ⟨q, hq, hf⟩ := foll_run C t
      refine ⟨q, hq, ?_⟩
      rintro c rfl
      exact hf
  obtain ⟨q, hq, hne⟩ := key
  unfold told
  simp only [hq, dec_enc]
  split
  · next c w =>
    rw [ite_eq_right]
    rintro rfl
    exact hne c rfl
  · rfl

/-- Agent 0 is back at the home and tells the candidate `c`. -/
theorem seen_some (C : Ctx E c0 H) {t c : ℕ} (h0 : Up E c0 t 0) (h1 : ¬ Up E c0 t 1)
    (hp : (E.run c0 t).pos 0 = (E.run c0 t).pos 2) (hq : (E.run c0 t).state 0 = enc (.ret c n))
    (hc : c ≤ n) : seen n (V E c0 t 2) = some c := by
  have hm := (mem_mates_iff (i := 2) C).2 ⟨0, by decide, h0, hp, rfl⟩
  have ht : told n ((0 : Fin 3).val, (E.run c0 t).state 0) = some c := by
    unfold told
    simp only [hq, dec_enc]
    rw [ite_eq_left trivial, Nat.min_eq_left hc]
  unfold seen
  cases hs : (V E c0 t 2).mates.findSome? (told n) with
  | none =>
    rw [List.findSome?_eq_none_iff] at hs
    rw [hs _ hm] at ht
    exact absurd ht (by simp)
  | some c' =>
    obtain ⟨p, hp', h⟩ := List.exists_of_findSome?_eq_some hs
    obtain ⟨j, a1, a2, -, rfl⟩ := (mem_mates_iff C).1 hp'
    have : j = 0 := by
      rcases ne_two j a1 with rfl | rfl
      · rfl
      · exact absurd a2 h1
    subst this
    exact h.symm.trans ht

/-! ### The pebbles -/

/-- The pebbles seen by agent `i` at time `t` are the pebbles on its node: if
`(E.run c0 t).pos i = nd H z`, then `(V E c0 t i).pebbles = (E.run c0 t).pebbles (nd H z)`.
The context `C` has marking `.tokens`, so the view reports the pebbles of the current node.
The hypothesis `C` is a context of a run of the protocol from the home `nd H 0`. -/
theorem view_pebbles (C : Ctx E c0 H) {t z : ℕ} {i : Fin 3}
    (h : (E.run c0 t).pos i = nd H z) : (V E c0 t i).pebbles = (E.run c0 t).pebbles (nd H z) := by
  show (if E.marking = .tokens then _ else _) = _
  rw [ite_eq_left C.tok, h]

theorem peb_keep_of_ne (C : Ctx E c0 H) {i : Fin 3} (hi : i ≠ 1) (t : ℕ) :
    (E.res t (E.run c0 t) i).2.peb = .keep := by
  obtain ⟨q, hq, hw⟩ := noPeb_run C hi t
  rw [res_eq C.prog hq]
  exact (noPeb_rule q _ hw).2

/-- Only agent 1 moves pebbles. -/
theorem peb_succ (C : Ctx E c0 H) (t : ℕ) {y : Fin n} (hy : y ≠ E.g) :
    (E.run c0 (t + 1)).pebbles y = (E.run c0 t).pebbles y +
      (if E.drops t (E.run c0 t) 1 = true ∧ (E.run c0 t).pos 1 = y then 1 else 0) -
      (if E.picks t (E.run c0 t) 1 = true ∧ (E.run c0 t).pos 1 = y then 1 else 0) := by
  have hd : ∀ i : Fin 3, i ≠ 1 → E.drops t (E.run c0 t) i = false := by
    intro i hi
    unfold Env.drops
    rw [peb_keep_of_ne C hi t]
    simp
  have hp : ∀ i : Fin 3, i ≠ 1 → E.picks t (E.run c0 t) i = false := by
    intro i hi
    unfold Env.picks Env.wantsPick
    rw [peb_keep_of_ne C hi t]
    simp
  show E.newPebbles t (E.run c0 t) y = _
  unfold Env.newPebbles
  rw [ite_eq_right (fun h => hy h.2), Finset.card_filter, Finset.card_filter,
    Fin.sum_univ_three, Fin.sum_univ_three]
  simp [hd 0 (by decide), hd 2 (by decide), hp 0 (by decide), hp 2 (by decide)]

theorem carry_succ (t : ℕ) : (E.run c0 (t + 1)).carry 1 = (E.run c0 t).carry 1 +
    (if E.picks t (E.run c0 t) 1 = true then 1 else 0) -
    (if E.drops t (E.run c0 t) 1 = true then 1 else 0) := rfl

/-- A round without a pebble operation of agent 1. -/
theorem peb_keep (C : Ctx E c0 H) {t : ℕ}
    (h : Up E c0 t 1 → (E.res t (E.run c0 t) 1).2.peb = .keep) :
    (∀ y, y ≠ E.g → (E.run c0 (t + 1)).pebbles y = (E.run c0 t).pebbles y) ∧
      (E.run c0 (t + 1)).carry 1 = (E.run c0 t).carry 1 := by
  have h1 : E.drops t (E.run c0 t) 1 = false ∧ E.picks t (E.run c0 t) 1 = false := by
    by_cases hu : Up E c0 t 1
    · unfold Env.drops Env.picks Env.wantsPick
      rw [h hu]
      simp
    · have hu' : E.up t (E.run c0 t) 1 = false := by simpa [Up] using hu
      simp [Env.drops, Env.picks, Env.wantsPick, Env.honestUp, hu']
  refine ⟨fun y hy => ?_, ?_⟩
  · rw [peb_succ C t hy, h1.1, h1.2]
    simp
  · rw [carry_succ, h1.1, h1.2]
    simp

/-- Agent 1 drops the pebble it carries, if any. -/
theorem peb_drop (C : Ctx E c0 H) {t : ℕ} (hu : Up E c0 t 1)
    (h : (E.res t (E.run c0 t) 1).2.peb = .drop) (hc : (E.run c0 t).carry 1 ≤ 1) :
    (∀ y, y ≠ E.g → (E.run c0 (t + 1)).pebbles y = (E.run c0 t).pebbles y +
      if y = (E.run c0 t).pos 1 then (E.run c0 t).carry 1 else 0) ∧
      (E.run c0 (t + 1)).carry 1 = 0 := by
  have hu' : E.up t (E.run c0 t) 1 = true := hu
  have h1 : E.picks t (E.run c0 t) 1 = false := by
    unfold Env.picks Env.wantsPick
    rw [h]
    simp
  have h2 : E.drops t (E.run c0 t) 1 = decide (0 < (E.run c0 t).carry 1) := by
    unfold Env.drops
    rw [h]
    simp [C.tok, Env.honestUp, hu', C.noByz]
  refine ⟨fun y hy => ?_, ?_⟩
  · rw [peb_succ C t hy, h1, h2]
    by_cases hy' : y = (E.run c0 t).pos 1
    · subst hy'
      by_cases h0 : 0 < (E.run c0 t).carry 1
      · simp [h0]; omega
      · simp [h0]; omega
    · simp [hy', Ne.symm hy']
  · rw [carry_succ, h1, h2]
    by_cases h0 : 0 < (E.run c0 t).carry 1
    · simp [h0]; omega
    · simp [h0]; omega

/-- Agent 1 picks a pebble. -/
theorem peb_pick (C : Ctx E c0 H) {t : ℕ} (hu : Up E c0 t 1)
    (h : (E.res t (E.run c0 t) 1).2.peb = .pick)
    (hp : 0 < (E.run c0 t).pebbles ((E.run c0 t).pos 1)) :
    (∀ y, y ≠ E.g → (E.run c0 (t + 1)).pebbles y = (E.run c0 t).pebbles y -
      if y = (E.run c0 t).pos 1 then 1 else 0) ∧
      (E.run c0 (t + 1)).carry 1 = (E.run c0 t).carry 1 + 1 := by
  have hu' : E.up t (E.run c0 t) 1 = true := hu
  have h1 : E.drops t (E.run c0 t) 1 = false := by
    unfold Env.drops
    rw [h]
    simp
  have hw : E.wantsPick t (E.run c0 t) 0 = false := by
    unfold Env.wantsPick
    rw [peb_keep_of_ne C (by decide) t]
    simp
  have h2 : E.picks t (E.run c0 t) 1 = true := by
    unfold Env.picks
    have he : (Finset.univ.filter fun j : Fin 3 => j < 1 ∧ E.wantsPick t (E.run c0 t) j = true ∧
        (E.run c0 t).pos j = (E.run c0 t).pos 1) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      rintro j - ⟨a, b, -⟩
      have : j = 0 := lt_one j a
      rw [this, hw] at b
      exact absurd b (by simp)
    rw [he]
    unfold Env.wantsPick
    rw [h]
    simp [C.tok, Env.honestUp, hu', C.noByz, hp]
  refine ⟨fun y hy => ?_, ?_⟩
  · rw [peb_succ C t hy, h1, h2]
    by_cases hy' : y = (E.run c0 t).pos 1
    · simp [hy']
    · simp [hy', Ne.symm hy']
  · rw [carry_succ, h1, h2]
    simp

/-- After the destruction of agent 1 the pebbles on safe nodes stay. -/
theorem peb_frozen (C : Ctx E c0 H) {t : ℕ} (h : ¬ Up E c0 t 1) {y : Fin n} (hy : y ≠ E.g) :
    ∀ s, (E.run c0 (t + s)).pebbles y = (E.run c0 t).pebbles y := by
  intro s
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [← ih]
    exact (peb_keep C (t := t + s) fun hu => absurd hu (not_up_mono h (by omega))).1 y hy

/-! ### The patrol of agents 0 and 2 -/

/-- The coordinate of the patrol in its step `d`. -/
def route (n : ℕ) : Bool → ℕ → ℕ → ℕ
  | true, c, d => if d ≤ c then d else if d ≤ 2 * c then 2 * c - d else 0
  | false, c, d =>
    if d ≤ n - 1 - c then n - d else if d ≤ 2 * (n - 1 - c) then n - (2 * (n - 1 - c) - d) else n

theorem route_move (C : Ctx E c0 H) {c d : ℕ} (hc : c + 1 < n) (b : Bool) (e : Option ℕ) :
    (moveTo E.G (nd H (route n b c d)) e (dmove n b c d)).1 = nd H (route n b c (d + 1)) := by
  have h0 : ∀ z z', z' = z + 1 → (moveTo E.G (nd H z) e (some 0)).1 = nd H z' := by
    rintro z _ rfl
    exact move_fwd C.ring _ _ _
  have h1 : ∀ z z', z = z' + 1 → (moveTo E.G (nd H z) e (some 1)).1 = nd H z' := by
    rintro _ z' rfl
    exact move_bwd C.ring _ _ _
  have h2 : ∀ z z', z = z' → (moveTo E.G (nd H z) e none).1 = nd H z' := by
    rintro _ z' rfl
    rfl
  cases b
  · unfold dmove
    dsimp only
    split_ifs
    · exact h1 _ _ (by unfold route; dsimp only; split_ifs <;> omega)
    · exact h0 _ _ (by unfold route; dsimp only; split_ifs <;> omega)
    · exact h2 _ _ (by unfold route; dsimp only; split_ifs <;> omega)
  · unfold dmove
    dsimp only
    split_ifs
    · exact h0 _ _ (by unfold route; dsimp only; split_ifs <;> omega)
    · exact h1 _ _ (by unfold route; dsimp only; split_ifs <;> omega)
    · exact h2 _ _ (by unfold route; dsimp only; split_ifs <;> omega)

/-- A patrolling agent follows its route as long as it is alive. -/
theorem follow (C : Ctx E c0 H) {t c : ℕ} {i : Fin 3} {b : Bool} (hc : c + 1 < n)
    (h : St E c0 H t i (.dance b c 0) (route n b c 0)) (hm : (V E c0 t i).mates ≠ []) :
    ∀ d, d ≤ 2 * n → (E.run c0 (t + d)).alive i = true →
      St E c0 H (t + d) i (.dance b c (d % (2 * n))) (route n b c d) := by
  intro d
  induction d with
  | zero =>
    intro _ _
    rw [Nat.zero_mod]
    exact h
  | succ d ih =>
    intro hd ha
    have hu : Up E c0 (t + d) i := up_prev ha
    have h1 := ih (by omega) hu.alive
    rw [Nat.mod_eq_of_lt (show d < 2 * n by omega)] at h1
    refine step C.prog hu h1 (a := ⟨dmove n b c d, none, .keep⟩) ?_ (route_move C hc b _)
    simp only [rule]
    rw [ite_eq_right]
    rintro ⟨rfl, h2⟩
    exact hm h2

/-- A patrolling agent whose route avoids the hole stays alive. -/
theorem follow_safe (C : Ctx E c0 H) {t c : ℕ} {i : Fin 3} {b : Bool} (hc : c + 1 < n)
    (h : At E c0 H t i (.dance b c 0) (route n b c 0)) (hm : (V E c0 t i).mates ≠ [])
    (hs : ∀ d, d ≤ 2 * n → (nd H (route n b c d) : Fin n) ≠ E.g) :
    ∀ d, d ≤ 2 * n → At E c0 H (t + d) i (.dance b c (d % (2 * n))) (route n b c d) := by
  intro d hd
  have key : (E.run c0 (t + d)).alive i = true := by
    induction d with
    | zero => exact h.1
    | succ d ih =>
      have ha := ih (by omega)
      have h1 := follow C hc h.2 hm d (by omega) ha
      have hu : Up E c0 (t + d) i := up_of_safe ha (by rw [h1.2]; exact hs d (by omega))
      by_contra hd'
      have h2 : St E c0 H (t + d + 1) i (.dance b c ((d + 1) % (2 * n))) (route n b c (d + 1)) := by
        rw [Nat.mod_eq_of_lt (show d < 2 * n by omega)] at h1
        refine step C.prog hu h1 (a := ⟨dmove n b c d, none, .keep⟩) ?_ (route_move C hc b _)
        simp only [rule]
        rw [ite_eq_right]
        rintro ⟨rfl, h2⟩
        exact hm h2
      exact hs (d + 1) hd (h2.2.symm.trans (dead_succ C.prog hu hd').1)
  exact ⟨key, follow C hc h.2 hm d hd key⟩

/-- Agents 0 and 2 start a patrol at the home; agent 1 is destroyed. -/
structure Pat (E : Env n D 3) (c0 : Config n 3) (H t c : ℕ) : Prop where
  a0 : At E c0 H t 0 (.dance true c 0) 0
  a2 : At E c0 H t 2 (.dance false c 0) n
  d1 : ¬ Up E c0 t 1

theorem fin3 (P : Fin 3 → Prop) {a b c : Fin 3} (h : ∀ j : Fin 3, j ≠ a → j = b ∨ j = c)
    (hb : P b) (hc : P c) : ∀ j, j ≠ a → P j := by
  intro j hj
  rcases h j hj with rfl | rfl
  · exact hb
  · exact hc

theorem pat_step (C : Ctx E c0 H) {t c : ℕ} (hc : c + 1 < n)
    (hg : nd H c = E.g ∨ nd H (c + 1) = E.g) (h : Pat E c0 H t c) :
    Explored E c0 ∨ (Pat E c0 H (t + 2 * n) c ∧
      ∀ y : Fin n, ∃ t', t ≤ t' ∧ ∃ i, (E.run c0 t').alive i = true ∧ (E.run c0 t').pos i = y) := by
  have hn := C.hn
  have hsn : (nd H n : Fin n) ≠ E.g := by rw [nd_n]; exact C.safe
  have u0 := h.a0.up C.safe
  have u2 := h.a2.up hsn
  have hpos : (E.run c0 t).pos 0 = (E.run c0 t).pos 2 := by
    rw [h.a0.2.2, h.a2.2.2, nd_n]
  have m0 : (V E c0 t 0).mates ≠ [] := mates_ne C (j := 2) (by decide) u2 hpos.symm
  have m2 : (V E c0 t 2).mates ≠ [] := mates_ne C (j := 0) (by decide) u0 hpos
  have r0 : route n true c 0 = 0 := by unfold route; dsimp only; split_ifs <;> omega
  have r2 : route n false c 0 = n := by unfold route; dsimp only; split_ifs <;> omega
  have e0 : route n true c (2 * n) = 0 := by unfold route; dsimp only; split_ifs <;> omega
  have e2 : route n false c (2 * n) = n := by unfold route; dsimp only; split_ifs <;> omega
  have s0 : At E c0 H t 0 (.dance true c 0) (route n true c 0) := by rw [r0]; exact h.a0
  have s2 : At E c0 H t 2 (.dance false c 0) (route n false c 0) := by rw [r2]; exact h.a2
  have d1 : ¬ Up E c0 (t + 2 * n) 1 := not_up_mono h.d1 (by omega)
  by_cases a0 : (E.run c0 (t + 2 * n)).alive 0 = true
  · by_cases a2 : (E.run c0 (t + 2 * n)).alive 2 = true
    · right
      have f0 := follow C hc s0.2 m0 (2 * n) le_rfl a0
      have f2 := follow C hc s2.2 m2 (2 * n) le_rfl a2
      rw [Nat.mod_self, e0] at f0
      rw [Nat.mod_self, e2] at f2
      refine ⟨⟨⟨a0, f0⟩, ⟨a2, f2⟩, d1⟩, ?_⟩
      have alv : ∀ i : Fin 3, (E.run c0 (t + 2 * n)).alive i = true → ∀ d, d ≤ 2 * n →
          (E.run c0 (t + d)).alive i = true := by
        intro i hi d hd
        rcases Nat.lt_or_ge d (2 * n) with h' | h'
        · by_contra hx
          exact not_up_mono (t := t + 2 * n) (s := t + d) (fun hu => hx hu.alive) (by omega)
            (up_of_safe hi (by
              intro hh
              have : i = 0 ∨ i = 1 ∨ i = 2 := (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i
              rcases this with rfl | rfl | rfl
              · exact C.safe (f0.2.symm.trans hh)
              · exact h.d1 (up_prev (t := t) (by
                  by_contra hy
                  exact not_up_mono (t := t + 2 * n - 1) (s := t + 1) (fun hu => hy hu.alive)
                    (by omega) (up_prev (by rwa [show t + 2 * n - 1 + 1 = t + 2 * n by omega]))))
              · exact hsn (f2.2.symm.trans hh)))
        · rwa [show d = 2 * n by omega]
      intro y
      obtain ⟨z, -, hz, rfl⟩ := nd_surj H 0 y
      by_cases hzc : z ≤ c
      · refine ⟨t + z, by omega, 0, alv 0 a0 z (by omega), ?_⟩
        rw [(follow C hc s0.2 m0 z (by omega) (alv 0 a0 z (by omega))).2]
        congr 1
        unfold route
        dsimp only
        split_ifs
        omega
      · refine ⟨t + (n - z), by omega, 2, alv 2 a2 _ (by omega), ?_⟩
        rw [(follow C hc s2.2 m2 (n - z) (by omega) (alv 2 a2 _ (by omega))).2]
        congr 1
        unfold route
        dsimp only
        split_ifs <;> omega
    · left
      have hg1 : nd H (c + 1) = E.g := by
        rcases hg with hg | hg
        · exfalso
          refine a2 (follow_safe C hc s2 m2 ?_ (2 * n) le_rfl).1
          intro d _ hh
          have hb : c < route n false c d ∧ route n false c d ≤ n := by
            unfold route; dsimp only; split_ifs <;> omega
          by_cases hcn : route n false c d = n
          · rw [hcn] at hh
            exact hsn hh
          · have := nd_inj (hg.trans hh.symm) (by omega) (by omega)
            omega
        · exact hg
      have f0 := follow C hc s0.2 m0 (2 * n) le_rfl a0
      rw [Nat.mod_self, e0] at f0
      have hm : (V E c0 (t + 2 * n) 0).mates = [] :=
        mates_nil C (fin3 (a := 0) (b := 1) (c := 2) _ (by decide) d1 fun hu => a2 hu.alive)
      have := step_at C.prog (q' := .tour c) (a := stay) ⟨a0, f0⟩ C.safe C.safe
        (by simp [rule, hm]) rfl
      refine tour_io C.prog (tour_rule n) hg1 (by omega) this ?_
      rw [← nd_n]
      congr 1
      unfold tz
      split_ifs <;> omega
  · left
    have hg1 : nd H c = E.g := by
      rcases hg with hg | hg
      · exact hg
      · exfalso
        refine a0 (follow_safe C hc s0 m0 ?_ (2 * n) le_rfl).1
        intro d _ hh
        have hb : route n true c d ≤ c := by
          unfold route; dsimp only; split_ifs <;> omega
        have := nd_inj (hh.trans hg.symm) (by omega) (by omega)
        omega
    have hc0 : 1 ≤ c := by
      rcases Nat.eq_zero_or_pos c with rfl | h'
      · exact absurd hg1 C.safe
      · exact h'
    have f2 := follow_safe C hc s2 m2 (by
      intro d _ hh
      have hb : c < route n false c d ∧ route n false c d ≤ n := by
        unfold route; dsimp only; split_ifs <;> omega
      by_cases hcn : route n false c d = n
      · rw [hcn] at hh
        exact hsn hh
      · have := nd_inj (hg1.trans hh.symm) (by omega) (by omega)
        omega) (2 * n) le_rfl
    rw [Nat.mod_self, e2] at f2
    have hm : (V E c0 (t + 2 * n) 2).mates = [] :=
      mates_nil C (fin3 (a := 2) (b := 0) (c := 1) _ (by decide) (fun hu => a0 hu.alive) d1)
    have := step_at C.prog (q' := .tour (c - 1)) (a := stay) f2 hsn hsn (by simp [rule, hm]) rfl
    refine tour_io C.prog (tour_rule n) hg1 (by omega) this ?_
    congr 1
    unfold tz
    split_ifs <;> omega

theorem pat_io (C : Ctx E c0 H) {t c : ℕ} (hc : c + 1 < n)
    (hg : nd H c = E.g ∨ nd H (c + 1) = E.g) (h : Pat E c0 H t c) : Explored E c0 := by
  by_contra hio
  have hn := C.hn
  have key : ∀ k, Pat E c0 H (t + 2 * n * k) c := by
    intro k
    induction k with
    | zero => exact h
    | succ k ih =>
      have := ((pat_step C hc hg ih).resolve_left hio).1
      rwa [show t + 2 * n * (k + 1) = t + 2 * n * k + 2 * n by ring]
  apply hio
  intro y _ T
  obtain ⟨t', h1, h2⟩ := ((pat_step C hc hg (key T)).resolve_left hio).2 y
  have hT : T ≤ 2 * n * T := Nat.le_mul_of_pos_left T (by omega)
  exact ⟨t', by omega, h2⟩

/-! ### Agent 2 waits -/

theorem wait_step (C : Ctx E c0 H) {t c : ℕ} (h : At E c0 H t 2 (.wait c) 0)
    (h0 : Up E c0 t 0 → ∃ q, (E.run c0 t).state 0 = enc q ∧ ∀ c, q ≠ .ret c n)
    (hc : c = 0 → Up E c0 t 0 ∧ (E.run c0 t).pos 0 = nd H 0) :
    At E c0 H (t + 1) 2 (.wait ((c + 1) % (3 * n))) 0 := by
  refine step_at C.prog (a := stay) h C.safe C.safe ?_ rfl
  simp only [rule, seen_none C h0]
  rw [ite_eq_right]
  rintro ⟨h1, h2⟩
  obtain ⟨h3, h4⟩ := hc h1
  exact mates_ne C (i := 2) (j := 0) (by decide) h3 (h4.trans h.2.2.symm) h2

/-! ### Agent 1 is destroyed -/

/-- The clock of agent 2 when agents 0 and 1 meet on the node `w`. -/
def clk (n w : ℕ) : ℕ := if w = n then 0 else 3 * w

theorem lost_one (C : Ctx E c0 H) {s w : ℕ} (hw1 : 1 ≤ w) (hwn : w ≤ n)
    (h0 : At E c0 H s 0 (.lead 0 w) w) (h1 : ¬ Up E c0 s 1)
    (h2 : At E c0 H s 2 (.wait (clk n w)) 0)
    (hg : (w = 1 ∧ nd H (n - 1) = E.g) ∨
      (2 ≤ w ∧ (nd H (w - 2) = E.g ∨ nd H (w - 1) = E.g))) : Explored E c0 := by
  have hn := C.hn
  have hsn : (nd H n : Fin n) ≠ E.g := by rw [nd_n]; exact C.safe
  have hids : 1 ∉ (V E c0 s 0).mates.map Prod.fst := ids_not (j := 1) C h1
  rcases hg with ⟨rfl, hg⟩ | ⟨hw2, hg⟩
  · have hs1 : (nd H 1 : Fin n) ≠ E.g := by
      intro h
      have := nd_inj (h.trans hg.symm) (by omega) (by omega)
      omega
    have := step_at C.prog (q' := .tour (n - 3)) (a := stay) h0 hs1 hs1 (by simp [rule, hids]) rfl
    refine tour_io C.prog (tour_rule n) hg (by omega) this ?_
    rw [← nd_add_n]
    congr 1
    unfold tz
    split_ifs <;> omega
  · have hsafe : ∀ z, w ≤ z → z ≤ n → (nd H z : Fin n) ≠ E.g := by
      intro z z1 z2 h
      rcases Nat.lt_or_ge z n with hz | hz
      · rcases hg with hg | hg
        · have := nd_inj (hg.trans h.symm) (by omega) (by omega)
          omega
        · have := nd_inj (hg.trans h.symm) (by omega) (by omega)
          omega
      · rw [show z = n by omega] at h
        exact hsn h
    have hsw := hsafe w le_rfl hwn
    have key : ∀ j, j ≤ n - w → At E c0 H (s + 1 + j) 0 (.ret (w - 2) (w + j)) (w + j) ∧
        At E c0 H (s + 1 + j) 2 (.wait (clk n w + 1 + j)) 0 := by
      intro j
      induction j with
      | zero =>
        intro _
        constructor
        · refine step_at C.prog (a := stay) h0 hsw hsw ?_ rfl
          simp only [rule, ite_eq_right hids]
          simp
          omega
        · have := wait_step C h2 (fun _ => ⟨_, h0.2.1, fun c h => by cases h⟩) (by
            intro hc
            have : w = n := by unfold clk at hc; split_ifs at hc <;> omega
            subst this
            exact ⟨h0.up hsn, h0.2.2.trans (nd_n H)⟩)
          rwa [Nat.mod_eq_of_lt (by unfold clk; split_ifs <;> omega)] at this
      | succ j ih =>
        intro hj
        obtain ⟨i0, i2⟩ := ih (by omega)
        have hclk : clk n w = 3 * w := by unfold clk; split_ifs <;> omega
        constructor
        · refine step_at C.prog (a := go 0) i0 (hsafe _ (by omega) (by omega))
            (hsafe _ (by omega) (by omega)) ?_ (move_fwd C.ring _ _ _)
          simp only [rule]
          rw [ite_eq_right (by omega)]
          rfl
        · have := wait_step C i2 (fun _ => ⟨_, i0.2.1, fun c h => by injection h; omega⟩)
            (by omega)
          rwa [Nat.mod_eq_of_lt (by omega)] at this
    obtain ⟨i0, i2⟩ := key (n - w) le_rfl
    rw [show w + (n - w) = n by omega] at i0
    have hu1 : ¬ Up E c0 (s + 1 + (n - w)) 1 := not_up_mono h1 (by omega)
    have g0 := step_at C.prog (q' := .dance true (w - 2) 0) (a := stay) i0 hsn hsn
      (by simp [rule]) rfl
    have hseen := seen_some C (i0.up hsn) hu1 (by rw [i0.2.2, i2.2.2, nd_n]) i0.2.1 (by omega)
    have g2 := step_at C.prog (q' := .dance false (w - 2) 0) (a := stay) i2 C.safe C.safe
      (by simp only [rule, hseen]) rfl
    refine pat_io C (c := w - 2) (by omega) ?_
      ⟨at_congr g0 (nd_n H), at_congr g2 (nd_n H).symm, not_up_mono hu1 (by omega)⟩
    rwa [show w - 2 + 1 = w - 1 by omega]

/-! ### Agents 0 and 1 are destroyed -/

/-- The pebbles on the safe nodes: one at the home, the marker on `m`. -/
def Marked (E : Env n D 3) (c0 : Config n 3) (H t m : ℕ) : Prop :=
  ∀ y, y ≠ E.g → (E.run c0 t).pebbles y =
    (if y = nd H 0 then 1 else 0) + (if y = nd H m then 1 else 0)

theorem lost_two (C : Ctx E c0 H) {s w : ℕ} (hw1 : 1 ≤ w) (hwn : w ≤ n)
    (h0 : ¬ Up E c0 s 0) (h1 : ¬ Up E c0 s 1) (h2 : At E c0 H s 2 (.wait (clk n w)) 0)
    (hg : nd H w = E.g) (hp : Marked E c0 H s (w - 1)) : Explored E c0 := by
  have hn := C.hn
  have hwn' : w < n := by
    rcases Nat.lt_or_ge w n with h | h
    · exact h
    · rw [show w = n by omega, nd_n] at hg
      exact absurd hg C.safe
  have hclk : clk n w = 3 * w := by unfold clk; split_ifs <;> omega
  rw [hclk] at h2
  have hsafe : ∀ z, z < w → (nd H z : Fin n) ≠ E.g := by
    intro z hz h
    have := nd_inj (h.trans hg.symm) (by omega) (by omega)
    omega
  have hw : ∀ j, j ≤ 3 * (n - w) → At E c0 H (s + j) 2 (.wait ((3 * w + j) % (3 * n))) 0 := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
      exact h2
    | succ j ih =>
      intro hj
      have i2 := ih (by omega)
      rw [Nat.mod_eq_of_lt (by omega)] at i2
      have := wait_step C (t := s + j) i2 (fun hu => absurd hu (not_up_mono h0 (by omega)))
        (by omega)
      exact this
  have h3 := hw _ le_rfl
  rw [show 3 * w + 3 * (n - w) = 3 * n by omega, Nat.mod_self] at h3
  generalize ht : s + 3 * (n - w) = t at h3
  have hst : s ≤ t := by omega
  have hpeb : ∀ t', t ≤ t' → ∀ y, y ≠ E.g → (E.run c0 t').pebbles y =
      (if y = nd H 0 then 1 else 0) + (if y = nd H (w - 1) then 1 else 0) := by
    intro t' ht' y hy
    have := peb_frozen C h1 hy (t' - s)
    rw [show s + (t' - s) = t' by omega] at this
    rw [this, hp y hy]
  have hseen : seen n (V E c0 t 2) = none :=
    seen_none C fun hu => absurd hu (not_up_mono h0 hst)
  have hm : (V E c0 t 2).mates = [] :=
    mates_nil C (fin3 (a := 2) (b := 0) (c := 1) _ (by decide) (not_up_mono h0 hst)
      (not_up_mono h1 hst))
  have hv : (V E c0 t 2).pebbles = 1 + if (nd H 0 : Fin n) = nd H (w - 1) then 1 else 0 := by
    rw [view_pebbles C h3.2.2, hpeb t le_rfl _ C.safe, ite_eq_left rfl]
  have hfin : ∀ t', At E c0 H t' 2 (.tour 0) (w - 1) → Explored E c0 := by
    intro t' h
    refine tour_io C.prog (tour_rule n) hg (by omega) h ?_
    rw [← nd_add_n]
    congr 1
    unfold tz
    split_ifs <;> omega
  by_cases hw' : w = 1
  · subst hw'
    refine hfin (t + 1) (step_at C.prog (a := stay) h3 C.safe C.safe ?_ rfl)
    simp only [rule, hseen]
    rw [ite_eq_left ⟨trivial, hm⟩, ite_eq_left (by rw [hv]; simp)]
  · have hne : (nd H 0 : Fin n) ≠ nd H (w - 1) := by
      intro h
      have := nd_inj h (by omega) (by omega)
      omega
    have hsk : ∀ m, m + 1 ≤ w - 1 → At E c0 H (t + 1 + m) 2 .seek (m + 1) := by
      intro m
      induction m with
      | zero =>
        intro _
        refine step_at C.prog (a := go 0) h3 C.safe (hsafe _ (by omega)) ?_ (move_fwd C.ring _ _ _)
        simp only [rule, hseen]
        rw [ite_eq_left ⟨trivial, hm⟩, ite_eq_right (by rw [hv, ite_eq_right hne]; omega)]
      | succ m ih =>
        intro hm'
        have i := ih (by omega)
        refine step_at C.prog (t := t + 1 + m) (a := go 0) i (hsafe _ (by omega))
          (hsafe _ (by omega)) ?_
          (move_fwd C.ring _ _ _)
        have e1 : (nd H (m + 1) : Fin n) ≠ nd H 0 := by
          intro h
          have := nd_inj h.symm (by omega) (by omega)
          omega
        have e2 : (nd H (m + 1) : Fin n) ≠ nd H (w - 1) := by
          intro h
          have := nd_inj h (by omega) (by omega)
          omega
        simp only [rule]
        rw [ite_eq_left]
        rw [view_pebbles C i.2.2, hpeb _ (by omega) _ (hsafe _ (by omega)), ite_eq_right e1,
          ite_eq_right e2]
    have i := hsk (w - 2) (by omega)
    rw [show w - 2 + 1 = w - 1 by omega] at i
    refine hfin _ (step_at C.prog (a := stay) i (hsafe _ (by omega)) (hsafe _ (by omega)) ?_ rfl)
    simp only [rule]
    rw [ite_eq_right]
    rw [view_pebbles C i.2.2, hpeb _ (by omega) _ (hsafe _ (by omega)), ite_eq_right hne.symm,
      ite_eq_left rfl]
    omega

/-! ### Agents 0 and 1 circle -/

/-- Agents 0 and 1 are together on `w`, the marker is on `w - 1`. -/
structure Joint (E : Env n D 3) (c0 : Config n 3) (H t w : ℕ) : Prop where
  a0 : At E c0 H t 0 (.lead 0 w) w
  a1 : At E c0 H t 1 (.fetch w) w
  a2 : At E c0 H t 2 (.wait (clk n w)) 0
  carry : (E.run c0 t).carry 1 = 0
  peb : Marked E c0 H t (w - 1)

theorem succW_facts {w : ℕ} (hw1 : 1 ≤ w) (hwn : w ≤ n) :
    1 ≤ succW n w ∧ succW n w ≤ n ∧ (nd H (w + 1) : Fin n) = nd H (succW n w) ∧
      (nd H w : Fin n) = nd H (succW n w - 1) := by
  unfold succW
  split_ifs with h
  · subst h
    refine ⟨le_rfl, hw1, ?_, nd_n H⟩
    rw [Nat.add_comm]
    exact nd_add_n H 1
  · exact ⟨by omega, by omega, rfl, rfl⟩

/-- Agent 0, waiting, one round later. -/
theorem lead_step (C : Ctx E c0 H) {t j w : ℕ} (hj : j ≠ 0) (h : At E c0 H t 0 (.lead j w) w) :
    (¬ Up E c0 t 0 ∧ nd H w = E.g ∧ E.active t = true) ∨
      (Up E c0 t 0 ∧ St E c0 H (t + 1) 0 (.lead (if j = 1 then 2 else 0) w) w) := by
  by_cases hu : Up E c0 t 0
  · right
    refine ⟨hu, step C.prog hu h.2 (a := stay) ?_ rfl⟩
    simp only [rule, ite_eq_right hj]
    split_ifs <;> rfl
  · left
    obtain ⟨h1, h2⟩ := dead_at C.prog h.1 hu
    exact ⟨hu, h.2.2.symm.trans h1, h2⟩

/-- Agent 0 waits on `w`, or it was destroyed there. -/
def Lead (E : Env n D 3) (c0 : Config n 3) (H t j w : ℕ) : Prop :=
  At E c0 H t 0 (.lead j w) w ∨ (¬ (E.run c0 t).alive 0 = true ∧ nd H w = E.g)

theorem Lead.next (C : Ctx E c0 H) {t j w : ℕ} (hj : j ≠ 0) (h : Lead E c0 H t j w) :
    Lead E c0 H (t + 1) (if j = 1 then 2 else 0) w := by
  rcases h with h | ⟨h, hg⟩
  · rcases lead_step C hj h with ⟨h1, h2, -⟩ | ⟨h1, h2⟩
    · exact .inr ⟨fun ha => h1 (up_prev ha), h2⟩
    · by_cases ha : (E.run c0 (t + 1)).alive 0 = true
      · exact .inl ⟨ha, h2⟩
      · exact .inr ⟨ha, h2.2.symm.trans (dead_succ C.prog h1 ha).1⟩
  · exact .inr ⟨fun ha => h (up_prev ha).alive, hg⟩

theorem Lead.told {t j w : ℕ} (h : Lead E c0 H t j w) (hu : Up E c0 t 0) :
    ∃ q, (E.run c0 t).state 0 = enc q ∧ ∀ c, q ≠ .ret c n := by
  rcases h with h | ⟨h, -⟩
  · exact ⟨_, h.2.1, fun c h => by cases h⟩
  · exact absurd hu.alive h

theorem Lead.at {t j w : ℕ} (h : Lead E c0 H t j w) (hg : nd H w ≠ E.g) : At E c0 H t 0 (.lead j w) w := by
  rcases h with h | ⟨-, h⟩
  · exact h
  · exact absurd h hg

theorem clk_succ {w : ℕ} (hn : 3 ≤ n) (hwn : w ≤ n) :
    (clk n w + 1 + 1 + 1) % (3 * n) = clk n (succW n w) ∧ clk n w + 1 + 1 < 3 * n := by
  unfold clk succW
  split_ifs with h1 h2 h2
  · omega
  · exact ⟨Nat.mod_eq_of_lt (by omega), by omega⟩
  · refine ⟨?_, by omega⟩
    rw [show 3 * w + 1 + 1 + 1 = 3 * n by omega, Nat.mod_self]
  · exact ⟨by rw [Nat.mod_eq_of_lt (by omega)]; omega, by omega⟩

/-- The last round of a step: agent 1 is on `w`, about to drop the marker and to join agent 0. -/
theorem mid_step (C : Ctx E c0 H) {t w : ℕ} (hw1 : 1 ≤ w) (hwn : w ≤ n)
    (h0 : Lead E c0 H t 2 (succW n w)) (h1 : At E c0 H t 1 (.fwd w) w)
    (h2 : At E c0 H t 2 (.wait (clk n w + 1 + 1)) 0) (hc : (E.run c0 t).carry 1 ≤ 1)
    (hp : ∀ y, y ≠ E.g → (E.run c0 t).pebbles y +
      (if y = nd H w then (E.run c0 t).carry 1 else 0) =
      (if y = nd H 0 then 1 else 0) + (if y = nd H w then 1 else 0)) :
    Explored E c0 ∨ Joint E c0 H (t + 1) (succW n w) := by
  have hn := C.hn
  obtain ⟨v1, vn, e1, e2⟩ := succW_facts (H := H) hw1 hwn
  obtain ⟨k1, k2⟩ := clk_succ (w := w) hn hwn
  have g2 := wait_step C h2 h0.told (by omega)
  rw [k1] at g2
  have g0 : Lead E c0 H (t + 1) 0 (succW n w) := h0.next C (by decide)
  by_cases hu : Up E c0 t 1
  · have g1 : St E c0 H (t + 1) 1 (.fetch (succW n w)) (succW n w) :=
      st_congr (step C.prog hu h1.2 (a := ⟨some 0, none, .drop⟩) rfl (move_fwd C.ring _ _ _)) e1
    obtain ⟨p1, p2⟩ := peb_drop C hu (by rw [res_eq C.prog h1.2.1]; rfl) hc
    have hM : Marked E c0 H (t + 1) (succW n w - 1) := by
      intro y hy
      rw [p1 y hy, h1.2.2, hp y hy, e2]
    by_cases a1 : (E.run c0 (t + 1)).alive 1 = true
    · rcases g0 with g0 | ⟨g0, hg⟩
      · exact .inr ⟨g0, ⟨a1, g1⟩, g2, p2, hM⟩
      · left
        have n0 : ¬ Up E c0 (t + 1) 0 := fun h => g0 h.alive
        by_cases hu1 : Up E c0 (t + 1) 1
        · have hs : (nd H w : Fin n) ≠ E.g := by
            intro h
            have := nd_inj (h.trans (hg.symm.trans e1.symm)) (by omega) (by omega)
            omega
          have b1 : St E c0 H (t + 1 + 1) 1 (.tour 0) w := by
            refine step C.prog hu1 (st_congr g1 e1.symm) (a := go 1) ?_ (move_bwd C.ring _ _ _)
            simp only [rule]
            rw [ite_eq_right (show 0 ∉ (V E c0 (t + 1) 1).mates.map Prod.fst from
              ids_not (j := 0) C n0)]
          refine tour_io C.prog (tour_rule n) (δ := w + 1) (e1.trans hg) (by omega)
            ⟨alive_succ C.prog hu1 (by rw [b1.2]; exact hs), b1⟩ ?_
          rw [← nd_add_n]
          congr 1
          unfold tz
          split_ifs <;> omega
        · exact lost_two C v1 vn n0 hu1 g2 hg hM
    · left
      obtain ⟨q1, q2⟩ := dead_succ C.prog hu a1
      have hg : nd H (succW n w) = E.g := g1.2.symm.trans q1
      have n0 : ¬ Up E c0 (t + 1) 0 := by
        intro h
        rcases h0 with h0 | ⟨h0, -⟩
        · exact not_up_active C.prog (h0.2.2.trans hg) q2 (up_prev h.alive)
        · exact h0 (up_prev h.alive).alive
      exact lost_two C v1 vn n0 (fun h => a1 h.alive) g2 hg hM
  · left
    have hg : nd H w = E.g := h1.2.2.symm.trans (dead_at C.prog h1.1 hu).1
    have hne : (nd H (succW n w) : Fin n) ≠ E.g := by
      intro h
      have := nd_inj (hg.trans (h.symm.trans e1.symm)) (by omega) (by omega)
      omega
    have hwn' : w ≠ n := by
      rintro rfl
      exact C.safe ((nd_n H).symm.trans hg)
    have hs : succW n w = w + 1 := by unfold succW; rw [ite_eq_right hwn']
    refine lost_one C v1 vn (g0.at hne) (not_up_mono hu (by omega)) g2 (.inr ⟨by omega, .inr ?_⟩)
    rw [← e2]
    exact hg

/-- **One step of agents 0 and 1**: they meet again on the next node, or the ring is explored
without them. -/
theorem joint_step (C : Ctx E c0 H) {t w : ℕ} (hw1 : 1 ≤ w) (hwn : w ≤ n)
    (h : Joint E c0 H t w) : Explored E c0 ∨ Joint E c0 H (t + 3) (succW n w) := by
  have hn := C.hn
  obtain ⟨v1, vn, e1, e2⟩ := succW_facts (H := H) hw1 hwn
  obtain ⟨k1, k2⟩ := clk_succ (w := w) hn hwn
  by_cases u0 : Up E c0 t 0
  swap
  · left
    obtain ⟨q1, q2⟩ := dead_at C.prog h.a0.1 u0
    have hg : nd H w = E.g := h.a0.2.2.symm.trans q1
    exact lost_two C hw1 hwn u0 (not_up_active C.prog (h.a1.2.2.trans hg) q2) h.a2 hg h.peb
  have u1 : Up E c0 t 1 := by
    by_contra hu
    obtain ⟨q1, q2⟩ := dead_at C.prog h.a1.1 hu
    exact not_up_active C.prog (h.a0.2.2.trans (h.a1.2.2.symm.trans q1)) q2 u0
  have hpp : (E.run c0 t).pos 0 = (E.run c0 t).pos 1 := h.a0.2.2.trans h.a1.2.2.symm
  -- round `t`
  have b0 : Lead E c0 H (t + 1) 1 (succW n w) := by
    have s0 : St E c0 H (t + 1) 0 (.lead 1 (succW n w)) (succW n w) := by
      refine st_congr (step C.prog u0 h.a0.2 (a := go 0) ?_ (move_fwd C.ring _ _ _)) e1
      simp only [rule]
      rw [ite_eq_left trivial, ite_eq_left (show 1 ∈ (V E c0 t 0).mates.map Prod.fst from
        ids_mem (j := 1) C.prog (by decide) u1 hpp.symm)]
    by_cases ha : (E.run c0 (t + 1)).alive 0 = true
    · exact .inl ⟨ha, s0⟩
    · exact .inr ⟨ha, s0.2.symm.trans (dead_succ C.prog u0 ha).1⟩
  have r1 : rule n (.fetch w) (V E c0 t 1) = (.back w, go 1) := by
    simp only [rule]
    rw [ite_eq_left (show 0 ∈ (V E c0 t 1).mates.map Prod.fst from
      ids_mem (j := 0) C.prog (by decide) u0 hpp)]
  have b1 : St E c0 H (t + 1) 1 (.back w) (w - 1) :=
    step C.prog u1 (st_congr h.a1.2 (by rw [show w - 1 + 1 = w by omega])) r1
      (move_bwd C.ring _ _ _)
  have b2 : At E c0 H (t + 1) 2 (.wait (clk n w + 1)) 0 := by
    have := wait_step C h.a2 (fun _ => ⟨_, h.a0.2.1, fun c h => by cases h⟩) (by
      intro hc
      refine ⟨u0, h.a0.2.2.trans ?_⟩
      have : w = n := by unfold clk at hc; split_ifs at hc <;> omega
      rw [this, nd_n])
    rwa [Nat.mod_eq_of_lt (by omega)] at this
  obtain ⟨p1, p2⟩ := peb_keep C (t := t) fun _ => by rw [res_eq C.prog h.a1.2.1, r1]; rfl
  have c0' := b0.next C (by decide)
  rw [ite_eq_left rfl] at c0'
  have c2 := wait_step C b2 b0.told (by omega)
  rw [Nat.mod_eq_of_lt (by omega)] at c2
  have d0 := c0'.next C (by decide)
  have d2 := wait_step C c2 c0'.told (by omega)
  rw [k1] at d2
  -- if agent 1 is destroyed in one of the next rounds
  have hlost : ¬ Up E c0 (t + 3) 1 → (nd H (w - 1) = E.g ∨ nd H w = E.g) → Explored E c0 := by
    intro hu hg
    have hne : (nd H (succW n w) : Fin n) ≠ E.g := by
      intro h'
      have h'' := e1.trans h'
      rcases hg with hg | hg
      · have := nd_inj (hg.trans h''.symm) (by omega) (by omega)
        omega
      · have := nd_inj (hg.trans h''.symm) (by omega) (by omega)
        omega
    refine lost_one C v1 vn (d0.at hne) hu d2 ?_
    by_cases hwn' : w = n
    · left
      refine ⟨by unfold succW; rw [ite_eq_left hwn'], ?_⟩
      rcases hg with hg | hg
      · rw [hwn'] at hg
        exact hg
      · rw [hwn', nd_n] at hg
        exact absurd hg C.safe
    · right
      have hs : succW n w = w + 1 := by unfold succW; rw [ite_eq_right hwn']
      rw [hs]
      exact ⟨by omega, hg⟩
  by_cases u1' : Up E c0 (t + 1) 1
  swap
  · left
    refine hlost (not_up_mono u1' (by omega)) (.inl ?_)
    by_cases ha : (E.run c0 (t + 1)).alive 1 = true
    · exact b1.2.symm.trans (dead_at C.prog ha u1').1
    · exact b1.2.symm.trans (dead_succ C.prog u1 ha).1
  have hv := view_pebbles C b1.2
  by_cases hz : (E.run c0 (t + 1)).pebbles (nd H (w - 1)) = 0
  · -- the marker is missing
    left
    have hg : nd H (w - 1) = E.g := by
      by_contra hne
      rw [p1 _ hne, h.peb _ hne, ite_eq_left (rfl : (nd H (w - 1) : Fin n) = _)] at hz
      omega
    have hw2 : 2 ≤ w := by
      by_contra hlt
      rw [show w - 1 = 0 by omega] at hg
      exact C.safe hg
    have s1 : St E c0 H (t + 1 + 1) 1 (.tour 0) (w - 2) := by
      refine step C.prog u1' (st_congr b1 (by rw [show w - 1 = w - 2 + 1 by omega])) (a := go 1) ?_
        (move_bwd C.ring _ _ _)
      simp only [rule]
      rw [ite_eq_left (hv.trans hz)]
    have hs : (nd H (w - 2) : Fin n) ≠ E.g := by
      intro h'
      have := nd_inj (h'.trans hg.symm) (by omega) (by omega)
      omega
    refine tour_io C.prog (tour_rule n) hg (by omega)
      ⟨alive_succ C.prog u1' (by rw [s1.2]; exact hs), s1⟩ ?_
    rw [← nd_add_n]
    congr 1
    unfold tz
    split_ifs <;> omega
  have r2 : rule n (.back w) (V E c0 (t + 1) 1) = (.fwd w, ⟨some 0, none, .pick⟩) := by
    simp only [rule]
    rw [ite_eq_right (by rw [hv]; exact hz)]
  have s1 : St E c0 H (t + 1 + 1) 1 (.fwd w) w := by
    have := step C.prog u1' b1 r2 (move_fwd C.ring _ _ _)
    rwa [show w - 1 + 1 = w by omega] at this
  obtain ⟨o1, o2⟩ := peb_pick C u1' (by rw [res_eq C.prog b1.1, r2]) (by rw [b1.2]; omega)
  rw [p2, h.carry] at o2
  by_cases a1 : (E.run c0 (t + 1 + 1)).alive 1 = true
  swap
  · left
    exact hlost (not_up_mono (s := t + 1 + 1) (fun hu => a1 hu.alive) (by omega))
      (.inr (s1.2.symm.trans (dead_succ C.prog u1' a1).1))
  refine mid_step C hw1 hwn c0' ⟨a1, s1⟩ c2 (le_of_eq o2) ?_
  intro y hy
  rw [o1 y hy, o2, p1 y hy, h.peb y hy, b1.2]
  split_ifs <;> omega

/-- The first step, from the home. -/
theorem start (C : Ctx E c0 H) : Explored E c0 ∨ Joint E c0 H 3 1 := by
  have hn := C.hn
  have hsn : (nd H n : Fin n) ≠ E.g := by rw [nd_n]; exact C.safe
  have a : ∀ i, ∀ q, c0.state i = enc q → At E c0 H 0 i q 0 := fun i q hq =>
    ⟨C.alive0 i, hq, C.pos0 i⟩
  have a0 := a 0 _ C.st0
  have a1 := a 1 _ C.st1
  have a2 := a 2 _ C.st2
  have u0 := a0.up C.safe
  have u1 := a1.up C.safe
  have hs : succW n n = 1 := by unfold succW; rw [ite_eq_left rfl]
  have b0 : Lead E c0 H (0 + 1) 1 1 := by
    have s0 : St E c0 H (0 + 1) 0 (.lead 1 1) 1 := by
      refine step C.prog u0 a0.2 (a := go 0) ?_ (move_fwd C.ring _ _ _)
      simp only [rule]
      rw [ite_eq_left trivial,
        ite_eq_left (show 1 ∈ (V E c0 0 0).mates.map Prod.fst from
          ids_mem (j := 1) C.prog (by decide) u1 (a1.2.2.trans a0.2.2.symm)), hs]
    by_cases ha : (E.run c0 (0 + 1)).alive 0 = true
    · exact .inl ⟨ha, s0⟩
    · exact .inr ⟨ha, s0.2.symm.trans (dead_succ C.prog u0 ha).1⟩
  have r1 : rule n (.init 0) (V E c0 0 1) = (.init 1, stay) := by simp [rule]
  have b1 : At E c0 H (0 + 1) 1 (.init 1) 0 := step_at C.prog a1 C.safe C.safe r1 rfl
  have b2 : At E c0 H (0 + 1) 2 (.wait 1) 0 := by
    have := wait_step C a2 (fun _ => ⟨_, a0.2.1, fun c h => by cases h⟩)
      (fun _ => ⟨u0, a0.2.2⟩)
    rwa [Nat.mod_eq_of_lt (by omega)] at this
  obtain ⟨p1, p2⟩ := peb_keep C (t := 0) fun _ => by rw [res_eq C.prog a1.2.1, r1]; rfl
  have c0' := b0.next C (by decide)
  rw [ite_eq_left rfl] at c0'
  have r2 : rule n (.init 1) (V E c0 (0 + 1) 1) = (.fwd n, stay) := by simp [rule]
  have c1 : At E c0 H (0 + 1 + 1) 1 (.fwd n) 0 := step_at C.prog b1 C.safe C.safe r2 rfl
  have c2 := wait_step C b2 b0.told (by omega)
  rw [Nat.mod_eq_of_lt (by omega)] at c2
  obtain ⟨o1, o2⟩ := peb_keep C (t := 0 + 1) fun _ => by rw [res_eq C.prog b1.2.1, r2]; rfl
  have hcar : (E.run c0 (0 + 1 + 1)).carry 1 = 0 := by rw [o2, p2]; exact C.carry0
  have hclk : clk n n = 0 := by unfold clk; rw [ite_eq_left rfl]
  have := mid_step C (t := 0 + 1 + 1) (w := n) (by omega) le_rfl (by rw [hs]; exact c0')
    (at_congr c1 (nd_n H).symm) (by rw [hclk]; exact c2) (by omega) (by
      intro y hy
      rw [hcar, o1 y hy, p1 y hy, nd_n]
      show c0.pebbles y + _ = _
      rw [C.peb0]
      split_ifs <;> rfl)
  rwa [hs] at this

/-- **The protocol explores**: every node other than the hole is visited again and again. -/
theorem explores (C : Ctx E c0 H) : Explored E c0 := by
  by_contra hio
  have hn := C.hn
  have key : ∀ k, Joint E c0 H (3 + 3 * k) (k % n + 1) := by
    intro k
    induction k with
    | zero =>
      rw [Nat.zero_mod]
      exact (start C).resolve_left hio
    | succ k ih =>
      have hlt := Nat.mod_lt k (show 0 < n by omega)
      have h := (joint_step C (by omega) (by omega) ih).resolve_left hio
      have hs : succW n (k % n + 1) = (k + 1) % n + 1 := by
        rw [← Nat.mod_add_mod k n 1]
        unfold succW
        split_ifs with h1
        · rw [h1, Nat.mod_self]
        · rw [Nat.mod_eq_of_lt (show k % n + 1 < n by omega)]
      rwa [hs] at h
  apply hio
  intro y _ T
  obtain ⟨z, h1, h2, h3⟩ := nd_surj H 1 y
  have h := key (z - 1 + n * T)
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega), show z - 1 + 1 = z by omega] at h
  have hT : T ≤ n * T := Nat.le_mul_of_pos_left T (by omega)
  exact ⟨_, by omega, 0, h.a0.1, h.a0.2.2.trans h3⟩

end Run

/-! ## The row -/

/-- The protocol solves every instance with three agents at one home and two pebbles there. -/
theorem solves {axes : GHAxes} (hT : axes.topology = .ring) (hf : axes.faults = .none)
    (hm : axes.marking = .tokens) (hi : axes.initial = .rooted)
    (hpb : axes.pebbles = .homeTotal 2) (htg : axes.target = none) (w : GHInst)
    (hw : Fits axes w) (hk : w.k = 3) : SolvesW axes (proto w.n) w := by
  obtain ⟨n, D, G, nl, conn, h, g, hgh, k, f, start, safe⟩ := w
  simp only at hk
  subst hk
  obtain ⟨hfit, hf0, hroot⟩ := hw
  rw [hT] at hfit
  have hring : OrientedRing G := hfit
  have hn : 3 ≤ n := hring.1
  have : NeZero n := ⟨by omega⟩
  have hf0' : f = 0 := hf0 hf
  have hst : ∀ i, start i = h := hroot hi
  intro ha B adv hB
  have hB0 : B = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 (hf0' ▸ hB))
  have h00 : (nd h.val 0 : Fin n) = h :=
    Fin.ext (by show (h.val + 0) % n = _; rw [Nat.add_zero, Nat.mod_eq_of_lt h.isLt])
  have C : Ctx (E := ⟨G, g, axes.hole, axes.marking, proto n, B, adv, ha⟩)
      (c0 := initConfig axes.marking axes.pebbles (proto n) h start) (H := h.val) :=
    { hn := hn
      ring := hring
      noByz := hB0
      tok := hm
      prot := rfl
      alive0 := fun _ => rfl
      st0 := rfl
      st1 := rfl
      st2 := rfl
      pos0 := fun i => (hst i).trans h00.symm
      safe := by rw [h00]; exact Ne.symm hgh
      carry0 := by simp [initConfig, hpb, PebbleSupply.each]
      peb0 := by
        intro y
        rw [h00]
        simp [initConfig, hpb, hm, PebbleSupply.home] }
  show GoalMet axes.target G g h _
  rw [htg]
  intro y hy T
  obtain ⟨t, ht, i, h1, h2⟩ := explores C y (reach_ne hy (Ne.symm hgh)) T
  exact ⟨t, ht, i, by simp [hB0], h1, h2⟩

/-- **[Goswami2025Perpetual] Theorems 7 (p. 7, sufficiency) and 8 (p. 9)**: three agents with a
common home and two pebbles there explore a ring, with `O(log n)` bits of memory. -/
theorem ring_pebbles_upper :
    Claims.gray_hole_exploration.obligation_Goswami2025Perpetual_ring_pebbles_0_at_model := by
  refine ⟨10, fun n hn => ⟨(⟨n, 3, 0, proto n⟩ : GHAlgo), le_rfl, ?_, ?_⟩⟩
  · have : NeZero n := ⟨by omega⟩
    exact ⟨⟨inst n hn, ring_oriented hn, fun _ => rfl, fun _ _ => rfl⟩,
      ⟨rfl, fun _ => rfl, fun h => absurd h (by decide)⟩, rfl⟩
  · rintro ⟨w, hw⟩ hadm hsize
    have hk : w.k = 3 := hadm.1
    have hwn : w.n = n := hsize
    subst hwn
    refine ⟨solves (axes := axes_ring_pebbles) rfl rfl rfl rfl rfl rfl w hw hk,
      one_le_bits axes_ring_pebbles w hn (by omega), ?_⟩
    have h := bitsOf_le axes_ring_pebbles (proto w.n) w _ (stateBound axes_ring_pebbles w hn)
    show bitsOf axes_ring_pebbles (proto w.n) w ≤ 10 * Nat.log2 w.n + 10
    omega

end MobilityMatters.Survey.GrayHoleExploration.Rows.RingPebblesUpper
