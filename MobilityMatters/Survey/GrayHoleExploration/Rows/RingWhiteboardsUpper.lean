module

public import MobilityMatters.Formalization.Bound.GrayHoleExploration.RingWhiteboards
public import MobilityMatters.Formalization.Bound.GrayHoleExploration.RingWhiteboardsScattered
public import MobilityMatters.Survey.GrayHoleExploration.RingCoords
public import MobilityMatters.Survey.GrayHoleExploration.RingUpperTour

@[expose] public section

/-!
# Three agents explore a ring with whiteboards from every start (hub task #6257)

One protocol for three agents explores every oriented ring with a Byzantine black hole and
whiteboards perpetually, from every start on safe nodes.  A common home is a special case, so one
theorem, `explores`, gives both rows.

## Table: source → Lean name → status

| Source | Lean name | Status |
|---|---|---|
| [Goswami2025Perpetual] Thm 10 p. 10, sufficiency: 3 agents with a common home, `O(log n)` bits per agent | `ring_whiteboards_upper` | PROVED (the row; board not bounded, see below) |
| [Goswami2025Perpetual] Thm 13 p. 13 and Thm 14 p. 15, sufficiency: 3 agents, any start | `ring_whiteboards_scattered_upper` | PROVED (the row; board not bounded, see below) |
| the protocol, its correctness, its memory | `proto`, `explores`, `stateBound` | DEFINED, PROVED, PROVED |
| boards of constant size (Thm 10) or of `O(log n)` bits (Thm 13) | — | NOT STATED (the model does not measure the board) |
| necessity of three agents (Cor. 3 p. 6) | — | not in this file (hub task #6256) |

## The protocol

Every agent knows `n` and its identifier, and all agents share the round number.

1. **Walk.**  Agent 0 goes once around the ring clockwise, pauses at its start in the rounds
   `[n, 3n)`, and then circles forever.  In round `t`, except during
   the pause, it writes `t mod 2n` on its node.
2. **Wait.**  Agents 1 and 2 wait at their starts.  During the pause, an agent whose node has no
   entry (agent 0 was destroyed before reaching it) walks clockwise to the first node with an entry,
   the start of agent 0.
3. **Seek.**  From round `3n` on, a waiting agent expects agent 0 exactly `n` rounds after the last
   entry of its node.  If agent 0 is missing and no other agent is present, it walks clockwise.  It
   reaches the other waiting agent exactly when that one misses agent 0, without passing the hole.
4. **Cautious walk.**  Together on a node with entry `e`, agent 1 goes one node ahead while agent 2
   waits.  If the entry there is `e + 1 mod 2n`, agent 1 returns and both move on.  Otherwise the
   node ahead is the hole: agent 1 does not return.
5. **Tour.**  Agent 2 then knows the hole and goes back and forth on the other `n - 1` nodes.

## Declared deviations

* The protocol is not the one of the source (Algorithm 3, App. 11), but it has the same number of
  agents and the same order of memory.  The model fixes no protocol.
* The board of the model is append-only and unbounded, and its size is not measured.  The protocol
  reads only the last entry of a board, a number below `2n`.
* The memory `bits` counts the state of an agent; `log2 n + 7` bits suffice.
-/

namespace MobilityMatters.Survey.GrayHoleExploration.Rows.RingWhiteboardsUpper

open MobilityMatters.Formalization MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GrayHole
open MobilityMatters.Survey.GrayHoleExploration.Models
open MobilityMatters.Survey.GrayHoleExploration.RingCoords

set_option linter.unusedSectionVars false

/-! ## The protocol -/

/-- The states of the agents.  The flag is `true` for agent 2. -/
inductive Q where
  | walk (c : ℕ)
  | wait (two : Bool) (c : ℕ)
  | seek (two : Bool)
  | scout (e : ℕ)
  | back
  | stayA
  | stayB
  | tour (m : ℕ)
  | halt

/-- The state as a number. -/
def enc : Q → ℕ
  | .walk c => 12 * c
  | .wait false c => 12 * c + 1
  | .wait true c => 12 * c + 2
  | .seek false => 3
  | .seek true => 4
  | .scout e => 12 * e + 5
  | .back => 6
  | .stayA => 7
  | .stayB => 8
  | .tour m => 12 * m + 9
  | .halt => 10

/-- The state of a number. -/
def dec (s : ℕ) : Q :=
  if s % 12 = 0 then .walk (s / 12) else
  if s % 12 = 1 then .wait false (s / 12) else
  if s % 12 = 2 then .wait true (s / 12) else
  if s % 12 = 3 then .seek false else
  if s % 12 = 4 then .seek true else
  if s % 12 = 5 then .scout (s / 12) else
  if s % 12 = 6 then .back else
  if s % 12 = 7 then .stayA else
  if s % 12 = 8 then .stayB else
  if s % 12 = 9 then .tour (s / 12) else .halt

/-- Decoding the numerical encoding of a state returns the state itself: `dec` inverts `enc` on
every state `q`. -/
theorem dec_enc (q : Q) : dec (enc q) = q := by
  have key : ∀ c j : ℕ, j < 12 → (12 * c + j) % 12 = j ∧ (12 * c + j) / 12 = c := by
    intro c j hj
    constructor <;> omega
  rcases q with c | ⟨_ | _, c⟩ | ⟨_ | _⟩ | e | _ | _ | _ | m | _
  · have := key c 0 (by omega)
    simp only [Nat.add_zero] at this
    simp [enc, dec, this.1]
  · simp [enc, dec, (key c 1 (by omega)).1, (key c 1 (by omega)).2]
  · simp [enc, dec, (key c 2 (by omega)).1, (key c 2 (by omega)).2]
  · simp [enc, dec]
  · simp [enc, dec]
  · simp [enc, dec, (key e 5 (by omega)).1, (key e 5 (by omega)).2]
  · simp [enc, dec]
  · simp [enc, dec]
  · simp [enc, dec]
  · simp [enc, dec, (key m 9 (by omega)).1, (key m 9 (by omega)).2]
  · simp [enc, dec]

/-- The clock: it counts to `5n - 1` and goes back to `3n`. -/
def nextClk (n c : ℕ) : ℕ := if c + 1 = 5 * n then 3 * n else c + 1

/-- The last entry of a board. -/
def last (b : List (ℕ × ℕ)) : Option ℕ := b.getLast?.map Prod.snd

/-- Stay and write nothing. -/
def stay : Action := ⟨none, none, .keep⟩

/-- Move through the port `p` and write nothing. -/
def go (p : ℕ) : Action := ⟨some p, none, .keep⟩

/-- The first round of a cautious step: agent 1 goes ahead, agent 2 waits. -/
def meet (n : ℕ) (two : Bool) (v : View) : Q × Action :=
  if two = true then (.stayA, stay)
  else (.scout (((last v.board).getD 0 + 1) % (2 * n)), go 0)

/-- Walk clockwise until another agent is present. -/
def seekR (n : ℕ) (two : Bool) (v : View) : Q × Action :=
  if v.mates = [] then (.seek two, go 0) else meet n two v

/-- The rule of the protocol. -/
def rule (n : ℕ) : Q → View → Q × Action
  | .walk c, _ =>
    (.walk (nextClk n c),
      if c < n ∨ 3 * n ≤ c then ⟨some 0, some (c % (2 * n)), .keep⟩ else stay)
  | .wait two c, v =>
    if c < n then (.wait two (c + 1), stay)
    else if c < 3 * n then (.wait two (c + 1), if last v.board = none then go 0 else stay)
    else if ((last v.board).getD 0 + n) % (2 * n) = c % (2 * n) ∧ 0 ∉ v.mates.map Prod.fst then
      seekR n two v
    else (.wait two (nextClk n c), stay)
  | .seek two, v => seekR n two v
  | .scout e, v => if last v.board = some e then (.back, go 1) else (.halt, stay)
  | .back, _ => (.seek false, go 0)
  | .stayA, _ => (.stayB, stay)
  | .stayB, v => if v.mates = [] then (.tour 0, stay) else (.seek true, go 0)
  | .tour m, _ => (.tour ((m + 1) % (2 * (n - 2))), if m < n - 2 then go 1 else go 0)
  | .halt, _ => (.halt, stay)

/-- **The protocol** for the ring of size `n`. -/
def proto (n : ℕ) : Proto where
  init i := enc (if i = 0 then .walk 0 else .wait (decide (i = 2)) 0)
  say _ := 0
  act s v := (enc (rule n (dec s) v).1, (rule n (dec s) v).2)

/-! ## Memory -/

/-- The counters of a state are below `5n`. -/
def Good (n : ℕ) : Q → Prop
  | .walk c => c < 5 * n
  | .wait _ c => c < 5 * n
  | .scout e => e < 5 * n
  | .tour m => m < 5 * n
  | _ => True

/-- The rule preserves `Good`: if `3 ≤ n` and `h : Good n q` (the counter of a `walk`, `wait`,
`scout` or `tour` state is below `5 * n`), then the successor state `(rule n q v).1` is again
`Good n` for every view `v`. -/
theorem good_rule {n : ℕ} (hn : 3 ≤ n) (q : Q) (v : View) (h : Good n q) :
    Good n (rule n q v).1 := by
  have hc : ∀ c, c < 5 * n → nextClk n c < 5 * n := by
    intro c hc
    unfold nextClk
    split_ifs <;> omega
  have hm : ∀ two, Good n (meet n two v).1 := by
    intro two
    unfold meet
    split_ifs
    · trivial
    · have := Nat.mod_lt ((last v.board).getD 0 + 1) (show 0 < 2 * n by omega)
      show _ < 5 * n
      omega
  have hs : ∀ two, Good n (seekR n two v).1 := by
    intro two
    unfold seekR
    split_ifs
    · trivial
    · exact hm two
  cases q with
  | walk c => exact hc c h
  | wait two c =>
    have h' : c < 5 * n := h
    simp only [rule]
    split_ifs
    · show c + 1 < 5 * n
      omega
    · show c + 1 < 5 * n
      omega
    · show c + 1 < 5 * n
      omega
    · exact hs two
    · exact hc c h
  | seek two => exact hs two
  | scout e =>
    simp only [rule]
    split_ifs <;> trivial
  | back => trivial
  | stayA => trivial
  | stayB =>
    simp only [rule]
    split_ifs
    · show 0 < 5 * n
      omega
    · trivial
  | tour m =>
    have := Nat.mod_lt (m + 1) (show 0 < 2 * (n - 2) by omega)
    show (m + 1) % (2 * (n - 2)) < 5 * n
    omega
  | halt => trivial

/-- A good state encodes below `60 * n`: with `3 ≤ n` and `h : Good n q`, the counter of `q` is
below `5 * n`, and `enc` multiplies that counter by `12` (plus a tag below `12`), so
`enc q < 60 * n`. -/
theorem enc_lt {n : ℕ} (hn : 3 ≤ n) (q : Q) (h : Good n q) : enc q < 60 * n := by
  rcases q with c | ⟨_ | _, c⟩ | ⟨_ | _⟩ | e | _ | _ | _ | m | _ <;>
    simp only [Good, enc] at h ⊢ <;> omega

/-- The protocol acts by the rule on the coded states. -/
theorem acts (n : ℕ) : RingUpperTour.Acts enc (rule n) (proto n) := fun q v => by
  simp only [proto, dec_enc]

/-- `log2 n + 7` bits bound every state. -/
theorem stateBound (axes : GHAxes) (w : GHInst) (hn : 3 ≤ w.n) :
    StateBound axes (proto w.n) w (Nat.log2 w.n + 7) := by
  intro ha B adv _ t i _
  obtain ⟨q, hq, hg⟩ := RingUpperTour.state_run (E := envOf axes w (proto w.n) B adv ha)
    (acts w.n) (c0 := initConfig axes.marking axes.pebbles (proto w.n) w.h w.start)
    (P := Good w.n) (good_rule hn) (i := i) ⟨_, rfl, by
      split_ifs
      · show 0 < 5 * w.n
        omega
      · show 0 < 5 * w.n
        omega⟩ t
  have h1 := enc_lt hn q hg
  have h2 : w.n < 2 ^ (Nat.log2 w.n + 1) := Nat.lt_log2_self
  have h3 : 2 ^ (Nat.log2 w.n + 7) = 2 ^ (Nat.log2 w.n + 1) * 64 := by
    rw [show Nat.log2 w.n + 7 = Nat.log2 w.n + 1 + 6 by omega, pow_add]
    norm_num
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
  have h2 : (1 : ℕ) < 2 ^ 0 := h1
  norm_num at h2

/-! ## The clock -/

/-- `c` is the clock in round `t`. -/
def Clk (n t c : ℕ) : Prop := c < 5 * n ∧ ∃ j, t = c + 2 * n * j ∧ (j = 0 ∨ 3 * n ≤ c)

/-- The identity clock: if `h : t < 5 * n`, then `Clk n t t` holds, with `j = 0` in the
definition of `Clk`. -/
theorem clk_self {n t : ℕ} (h : t < 5 * n) : Clk n t t := ⟨h, 0, by simp, .inl rfl⟩

/-- The clock advances with the round: if `3 ≤ n` and `h : Clk n t c`, then
`Clk n (t + 1) (nextClk n c)` holds, where `nextClk` increments `c` unless `c + 1 = 5 * n`, in
which case it wraps back to `3 * n`. -/
theorem clk_succ {n t c : ℕ} (hn : 3 ≤ n) (h : Clk n t c) : Clk n (t + 1) (nextClk n c) := by
  obtain ⟨hc, j, hj, hj'⟩ := h
  unfold nextClk
  split_ifs with h5
  · refine ⟨by omega, j + 1, ?_, .inr le_rfl⟩
    have : 2 * n * (j + 1) = 2 * n * j + 2 * n := by ring
    omega
  · exact ⟨by omega, j, by omega, by omega⟩

/-- A clock agrees with the round modulo `2 * n`: if `h : Clk n t c`, then
`c % (2 * n) = t % (2 * n)`. -/
theorem clk_mod {n t c : ℕ} (h : Clk n t c) : c % (2 * n) = t % (2 * n) := by
  obtain ⟨-, j, hj, -⟩ := h
  rw [hj, Nat.add_mul_mod_self_left]

/-- A clock is in the same phase as the round: if `h : Clk n t c`, then `c < n ↔ t < n` and
`3 * n ≤ c ↔ 3 * n ≤ t`, so the thresholds at `n` and `3 * n` hold for `c` exactly when they hold
for `t`. -/
theorem clk_iff {n t c : ℕ} (h : Clk n t c) : (c < n ↔ t < n) ∧ (3 * n ≤ c ↔ 3 * n ≤ t) := by
  obtain ⟨-, j, hj, rfl | hj'⟩ := h
  · simp at hj
    subst hj
    exact ⟨Iff.rfl, Iff.rfl⟩
  · omega

/-! ## Runs of the protocol -/

/-- The flag of an agent. -/
def tw (i : Fin 3) : Bool := decide (i.val = 2)

/-- A run of the protocol: agent 0 starts at `nd H 0`, agent `i ≠ 0` at `nd H (x i)`. -/
structure Ctx {n D : ℕ} [NeZero n] (E : Env n D 3) (c0 : Config n 3) (H : ℕ) (x : Fin 3 → ℕ) :
    Prop where
  hn : 3 ≤ n
  ring : OrientedRing E.G
  noByz : E.B = ∅
  boards : E.marking = .whiteboards
  prot : E.P = proto n
  alive0 : ∀ i, c0.alive i = true
  st0 : c0.state 0 = enc (.walk 0)
  stw : ∀ i, i ≠ 0 → c0.state i = enc (.wait (tw i) 0)
  pos0 : c0.pos 0 = nd H 0
  posw : ∀ i, i ≠ 0 → c0.pos i = nd H (x i)
  xlt : ∀ i, i ≠ 0 → x i < n
  safe0 : (nd H 0 : Fin n) ≠ E.g
  safew : ∀ i, i ≠ 0 → (nd H (x i) : Fin n) ≠ E.g
  board0 : ∀ y, c0.board y = []

section Run

variable {n D : ℕ} [NeZero n] {E : Env n D 3} {c0 : Config n 3} {H : ℕ} {x : Fin 3 → ℕ}

/-- Agent `i` acts in round `t`. -/
def Up (E : Env n D 3) (c0 : Config n 3) (t : ℕ) (i : Fin 3) : Prop :=
  E.up t (E.run c0 t) i = true

/-- The view of agent `i` in round `t`. -/
def V (E : Env n D 3) (c0 : Config n 3) (t : ℕ) (i : Fin 3) : View := E.view t (E.run c0 t) i

/-- The last entry of the node `y` at the start of round `t`. -/
def L (E : Env n D 3) (c0 : Config n 3) (t : ℕ) (y : Fin n) : Option ℕ :=
  last ((E.run c0 t).board y)

/-- At the start of round `t` agent `i` is alive at `nd H z` in the state `q`. -/
def At (E : Env n D 3) (c0 : Config n 3) (H t : ℕ) (i : Fin 3) (q : Q) (z : ℕ) : Prop :=
  (E.run c0 t).alive i = true ∧ (E.run c0 t).state i = enc q ∧ (E.run c0 t).pos i = nd H z

/-- An acting agent is alive: if `h : Up E c0 t i` (agent `i` acts in round `t` of the run from
`c0` in environment `E`), then `(E.run c0 t).alive i = true`. -/
theorem Up.alive {t : ℕ} {i : Fin 3} (h : Up E c0 t i) : (E.run c0 t).alive i = true := by
  unfold Up Env.up at h
  simp only [Bool.and_eq_true] at h
  exact h.1

/-- An alive agent away from the hole acts: if `ha : (E.run c0 t).alive i = true` and
`hp : (E.run c0 t).pos i ≠ E.g` (agent `i` is alive and not at the hole `E.g` at round `t`), then
`Up E c0 t i`. -/
theorem up_of_safe {t : ℕ} {i : Fin 3} (ha : (E.run c0 t).alive i = true)
    (hp : (E.run c0 t).pos i ≠ E.g) : Up E c0 t i := by
  simp [Up, Env.up, ha, hp]

/-- Survival implies having acted: if `(E.run c0 (t + 1)).alive i = true`, then agent `i` acted
in the previous round, `Up E c0 t i`. -/
theorem up_prev {t : ℕ} {i : Fin 3} (h : (E.run c0 (t + 1)).alive i = true) : Up E c0 t i := by
  have h' : (E.up t (E.run c0 t) i && _) = true := h
  simp only [Bool.and_eq_true] at h'
  exact h'.1

/-- Non-action persists: if `hs : ¬ Up E c0 s i` and `hst : s ≤ t`, then `¬ Up E c0 t i` — once
an agent does not act in round `s`, it does not act in any later round. -/
theorem not_up_mono {s t : ℕ} {i : Fin 3} (hs : ¬ Up E c0 s i) (hst : s ≤ t) :
    ¬ Up E c0 t i := by
  induction hst with
  | refl => exact hs
  | step _ ih => exact fun h => ih (up_prev h.alive)

/-- An acting agent follows the rule. -/
theorem step_up (C : Ctx E c0 H x) {t : ℕ} {i : Fin 3} {q : Q} (hu : Up E c0 t i)
    (hq : (E.run c0 t).state i = enc q) :
    (E.run c0 (t + 1)).state i = enc (rule n q (V E c0 t i)).1 ∧
      (E.run c0 (t + 1)).pos i = (moveTo E.G ((E.run c0 t).pos i) ((E.run c0 t).entry i)
        (rule n q (V E c0 t i)).2.move).1 := by
  have hu' : E.up t (E.run c0 t) i = true := hu
  have hB : i ∉ E.B := by simp [C.noByz]
  have hres : E.res t (E.run c0 t) i =
      (enc (rule n q (V E c0 t i)).1, (rule n q (V E c0 t i)).2) := by
    unfold Env.res
    rw [C.prot, hq]
    simp only [proto, dec_enc, V]
  constructor
  · show (if E.honestUp t (E.run c0 t) i = true then _ else _) = _
    rw [ite_eq_left (by simp [Env.honestUp, hu', hB]), hres]
  · show (if E.up t (E.run c0 t) i = true then _ else _) = _
    rw [ite_eq_left hu']
    unfold Env.dest
    rw [ite_eq_right hB, hres]

/-- An acting agent that ends its round on a safe node stays alive. -/
theorem alive_succ {t : ℕ} {i : Fin 3} (hu : Up E c0 t i)
    (hp : (E.run c0 (t + 1)).pos i ≠ E.g) : (E.run c0 (t + 1)).alive i = true := by
  have hu' : E.up t (E.run c0 t) i = true := hu
  have hp' : (if E.up t (E.run c0 t) i = true then (E.dest t (E.run c0 t) i).1
    else (E.run c0 t).pos i) ≠ E.g := hp
  rw [ite_eq_left hu'] at hp'
  show (E.up t (E.run c0 t) i && _) = true
  simp [hu', hp']

/-- An agent described by `At` on a safe node acts: if `h : At E c0 H t i q z` (agent `i` is
alive at `nd H z` in state `q` at the start of round `t`, so `h` supplies aliveness) and
`hz : (nd H z : Fin n) ≠ E.g` (that node is not the hole), then `Up E c0 t i`. -/
theorem At.up {t : ℕ} {i : Fin 3} {q : Q} {z : ℕ} (h : At E c0 H t i q z)
    (hz : (nd H z : Fin n) ≠ E.g) : Up E c0 t i :=
  up_of_safe h.1 (by rw [h.2.2]; exact hz)

/-- An agent that stays: if `h : At E c0 H t i q z` (agent `i` is alive at `nd H z` in state `q` at the start of round `t`), `hz : (nd H z : Fin n) ≠ E.g` (that node is not the hole), `hr : rule n q (V E c0 t i) = (q', a)` and `ha : a.move = none`, then agent `i` is alive at the same coordinate `z` in state `q'` at the start of round `t + 1`. -/
theorem at_stay (C : Ctx E c0 H x) {t : ℕ} {i : Fin 3} {q q' : Q} {z : ℕ} {a : Action}
    (h : At E c0 H t i q z) (hz : (nd H z : Fin n) ≠ E.g)
    (hr : rule n q (V E c0 t i) = (q', a)) (ha : a.move = none) : At E c0 H (t + 1) i q' z := by
  obtain ⟨h1, h2⟩ := step_up C (h.up hz) h.2.1
  rw [hr] at h1 h2
  rw [ha, h.2.2] at h2
  have h3 : (E.run c0 (t + 1)).pos i = nd H z := h2
  exact ⟨alive_succ (h.up hz) (by rw [h3]; exact hz), h1, h3⟩

/-- An agent that moves forward: if `h : At E c0 H t i q z`, `hz : (nd H z : Fin n) ≠ E.g` and `hz' : (nd H (z + 1) : Fin n) ≠ E.g` (neither the current nor the next node is the hole), `hr : rule n q (V E c0 t i) = (q', a)` and `ha : a.move = some 0`, then agent `i` is alive at coordinate `z + 1` in state `q'` at the start of round `t + 1`. -/
theorem at_fwd (C : Ctx E c0 H x) {t : ℕ} {i : Fin 3} {q q' : Q} {z : ℕ} {a : Action}
    (h : At E c0 H t i q z) (hz : (nd H z : Fin n) ≠ E.g) (hz' : (nd H (z + 1) : Fin n) ≠ E.g)
    (hr : rule n q (V E c0 t i) = (q', a)) (ha : a.move = some 0) :
    At E c0 H (t + 1) i q' (z + 1) := by
  obtain ⟨h1, h2⟩ := step_up C (h.up hz) h.2.1
  rw [hr] at h1 h2
  rw [ha, h.2.2, move_fwd C.ring] at h2
  exact ⟨alive_succ (h.up hz) (by rw [h2]; exact hz'), h1, h2⟩

/-- An agent that moves backward: if `h : At E c0 H t i q (z + 1)`, `hz : (nd H (z + 1) : Fin n) ≠ E.g` and `hz' : (nd H z : Fin n) ≠ E.g` (neither the current nor the previous node is the hole), `hr : rule n q (V E c0 t i) = (q', a)` and `ha : a.move = some 1`, then agent `i` is alive at coordinate `z` in state `q'` at the start of round `t + 1`. -/
theorem at_bwd (C : Ctx E c0 H x) {t : ℕ} {i : Fin 3} {q q' : Q} {z : ℕ} {a : Action}
    (h : At E c0 H t i q (z + 1)) (hz : (nd H (z + 1) : Fin n) ≠ E.g)
    (hz' : (nd H z : Fin n) ≠ E.g)
    (hr : rule n q (V E c0 t i) = (q', a)) (ha : a.move = some 1) :
    At E c0 H (t + 1) i q' z := by
  obtain ⟨h1, h2⟩ := step_up C (h.up hz) h.2.1
  rw [hr] at h1 h2
  rw [ha, h.2.2, move_bwd C.ring] at h2
  exact ⟨alive_succ (h.up hz) (by rw [h2]; exact hz'), h1, h2⟩

/-- The last board entry seen in a view: if `h : (E.run c0 t).pos i = nd H z` (agent `i` is at `nd H z` at round `t`), then, since `C.boards` gives whiteboards, the last entry of `(V E c0 t i).board` is `L E c0 t (nd H z)`, the last entry of the board at that node. -/
theorem view_last (C : Ctx E c0 H x) {t : ℕ} {i : Fin 3} {z : ℕ}
    (h : (E.run c0 t).pos i = nd H z) : last (V E c0 t i).board = L E c0 t (nd H z) := by
  show last (if E.marking = .whiteboards then _ else _) = _
  rw [ite_eq_left C.boards, h]
  rfl

/-! ### The other agents at a node -/

/-- No other acting agent at the same node: if `h` says that every `j ≠ i` with `Up E c0 t j` is at a different position from `i` at round `t`, then `(V E c0 t i).mates = []`. -/
theorem mates_nil {t : ℕ} {i : Fin 3}
    (h : ∀ j, j ≠ i → Up E c0 t j → (E.run c0 t).pos j ≠ (E.run c0 t).pos i) :
    (V E c0 t i).mates = [] := by
  show E.mates t (E.run c0 t) i = []
  unfold Env.mates
  rw [List.filterMap_eq_nil_iff]
  intro j _
  rw [ite_eq_right]
  rintro ⟨h1, h2, h3⟩
  exact h j h1 h2 h3

/-- A distinct acting agent at the same node appears in the mates: if `hji : j ≠ i`, `hu : Up E c0 t j` and `hp : (E.run c0 t).pos j = (E.run c0 t).pos i`, then `(j.val, 0) ∈ (V E c0 t i).mates`. The pair records agent `j`'s index, with the second component `0` coming from the protocol's say-of value under `C.noByz` and `C.prot`. -/
theorem mem_mates (C : Ctx E c0 H x) {t : ℕ} {i j : Fin 3} (hji : j ≠ i) (hu : Up E c0 t j)
    (hp : (E.run c0 t).pos j = (E.run c0 t).pos i) : (j.val, 0) ∈ (V E c0 t i).mates := by
  show _ ∈ E.mates t (E.run c0 t) i
  unfold Env.mates
  rw [List.mem_filterMap]
  refine ⟨j, List.mem_finRange j, ?_⟩
  rw [ite_eq_left ⟨hji, hu, hp⟩]
  simp [Env.sayOf, C.noByz, C.prot, proto]

/-- A distinct acting agent at the same node makes the mates non-empty: if `hji : j ≠ i`, `hu : Up E c0 t j` and `hp : (E.run c0 t).pos j = (E.run c0 t).pos i`, then `(V E c0 t i).mates ≠ []`. -/
theorem mates_ne_nil (C : Ctx E c0 H x) {t : ℕ} {i j : Fin 3} (hji : j ≠ i) (hu : Up E c0 t j)
    (hp : (E.run c0 t).pos j = (E.run c0 t).pos i) : (V E c0 t i).mates ≠ [] :=
  List.ne_nil_of_mem (mem_mates C hji hu hp)

/-- Agent `0` does not appear among the mates when it does not act: if `h : ¬ Up E c0 t 0`, then `0 ∉ (V E c0 t i).mates.map Prod.fst` for any agent `i`. -/
theorem zero_not_mem {t : ℕ} {i : Fin 3} (h : ¬ Up E c0 t 0) :
    0 ∉ (V E c0 t i).mates.map Prod.fst := by
  intro hm
  obtain ⟨⟨a, b⟩, hab, ha⟩ := List.mem_map.1 hm
  have hab' : (a, b) ∈ E.mates t (E.run c0 t) i := hab
  unfold Env.mates at hab'
  obtain ⟨j, -, hj⟩ := List.mem_filterMap.1 hab'
  split_ifs at hj with hc
  obtain ⟨m, -, hm'⟩ := Option.map_eq_some_iff.1 hj
  have h1 : j.val = a := congrArg Prod.fst hm'
  have h2 : a = 0 := ha
  have h3 : j = 0 := Fin.ext (by rw [h1, h2]; rfl)
  subst h3
  exact h hc.2.1

/-! ### The boards -/

/-- The states of agents 1 and 2. -/
def NoWalk : Q → Prop
  | .walk _ => False
  | _ => True

/-- A non-walking state stays non-walking and writes nothing: if `h : NoWalk q` (so `q` is not a `walk` state) and `v` is any view, then `NoWalk (rule m q v).1` and `(rule m q v).2.write = none`. -/
theorem noWalk_rule {m : ℕ} (q : Q) (v : View) (h : NoWalk q) :
    NoWalk (rule m q v).1 ∧ (rule m q v).2.write = none := by
  have hs : ∀ two, NoWalk (seekR m two v).1 ∧ (seekR m two v).2.write = none := by
    intro two
    unfold seekR meet
    split_ifs <;> exact ⟨trivial, rfl⟩
  cases q with
  | walk c => exact h.elim
  | wait two c =>
    simp only [rule]
    split_ifs
    · exact ⟨trivial, rfl⟩
    · exact ⟨trivial, rfl⟩
    · exact ⟨trivial, rfl⟩
    · exact hs two
    · exact ⟨trivial, rfl⟩
  | seek two => exact hs two
  | tour m =>
    simp only [rule]
    split_ifs <;> exact ⟨trivial, rfl⟩
  | back => exact ⟨trivial, rfl⟩
  | stayA => exact ⟨trivial, rfl⟩
  | halt => exact ⟨trivial, rfl⟩
  | scout e =>
    simp only [rule]
    split_ifs <;> exact ⟨trivial, rfl⟩
  | stayB =>
    simp only [rule]
    split_ifs <;> exact ⟨trivial, rfl⟩

/-- Agents other than `0` never enter a `walk` state: for `hi : i ≠ 0`, at every round `t` there is a state `q` with `(E.run c0 t).state i = enc q` and `NoWalk q`. The initial state comes from `C.stw i hi`; acting rounds use `noWalk_rule`, and non-acting rounds keep the state. -/
theorem noWalk_run (C : Ctx E c0 H x) {i : Fin 3} (hi : i ≠ 0) :
    ∀ t, ∃ q, (E.run c0 t).state i = enc q ∧ NoWalk q := by
  intro t
  induction t with
  | zero => exact ⟨_, C.stw i hi, trivial⟩
  | succ t ih =>
    obtain ⟨q, hq, hw⟩ := ih
    by_cases hu : Up E c0 t i
    · exact ⟨_, (step_up C hu hq).1, (noWalk_rule q _ hw).1⟩
    · refine ⟨q, ?_, hw⟩
      have hu' : ¬ E.up t (E.run c0 t) i = true := hu
      show (if E.honestUp t (E.run c0 t) i = true then _ else _) = _
      rw [ite_eq_right (by simp [Env.honestUp, hu']), hq]

/-- Agents other than `0` never write: if `hi : i ≠ 0`, then `E.writeOf t (E.run c0 t) i = none` at every round `t`, because by `noWalk_run` the agent's state is never a `walk` state and `noWalk_rule` gives `write = none`. -/
theorem write_none (C : Ctx E c0 H x) {i : Fin 3} (hi : i ≠ 0) (t : ℕ) :
    E.writeOf t (E.run c0 t) i = none := by
  obtain ⟨q, hq, hw⟩ := noWalk_run C hi t
  unfold Env.writeOf
  rw [ite_eq_right (by simp [C.noByz])]
  unfold Env.res
  rw [C.prot, hq]
  simp only [proto, dec_enc]
  exact (noWalk_rule q _ hw).2

/-- Only agent `0` can add entries: the entries at node `y` in round `t` are `(E.writeOf t (E.run c0 t) 0).map fun m => (0, m)` exactly when agent `0` acts (`E.up t (E.run c0 t) 0 = true`) and is at `y`, and are `none.toList`, i.e. `[]`, otherwise. Agents `1` and `2` contribute nothing by `write_none`. -/
theorem entries_eq (C : Ctx E c0 H x) (t : ℕ) (y : Fin n) :
    E.entries t (E.run c0 t) y = (if E.up t (E.run c0 t) 0 = true ∧ (E.run c0 t).pos 0 = y then
      (E.writeOf t (E.run c0 t) 0).map fun m => (0, m) else none).toList := by
  have hl : List.finRange 3 = [0, 1, 2] := by decide
  have h1 := write_none C (i := 1) (by decide) t
  have h2 := write_none C (i := 2) (by decide) t
  unfold Env.entries
  rw [hl]
  simp only [List.filterMap_cons, List.filterMap_nil, h1, h2, Option.map_none, ite_self]
  by_cases hc : E.up t (E.run c0 t) 0 = true ∧ (E.run c0 t).pos 0 = y
  · simp only [ite_eq_left hc]
    cases E.writeOf t (E.run c0 t) 0 <;> rfl
  · simp only [ite_eq_right hc]
    rfl

/-- Where agent 0 does not write, a board changes only by an erasure at the hole. -/
theorem L_quiet (C : Ctx E c0 H x) {t : ℕ} {y : Fin n}
    (h : ¬ (Up E c0 t 0 ∧ (E.run c0 t).pos 0 = y) ∨ E.writeOf t (E.run c0 t) 0 = none) :
    L E c0 (t + 1) y = L E c0 t y ∨ (y = E.g ∧ L E c0 (t + 1) y = none) := by
  have he : E.entries t (E.run c0 t) y = [] := by
    rw [entries_eq C]
    rcases h with h | h
    · have h' : ¬ (E.up t (E.run c0 t) 0 = true ∧ (E.run c0 t).pos 0 = y) := h
      rw [ite_eq_right h']
      rfl
    · rw [h]
      simp
  have hb : (E.run c0 (t + 1)).board y = if E.erasing t = true ∧ y = E.g then [] else
      (E.run c0 t).board y ++ E.entries t (E.run c0 t) y := by
    show E.newBoard t (E.run c0 t) y = _
    unfold Env.newBoard
    rw [ite_eq_left C.boards]
  unfold L
  rw [hb, he]
  split_ifs with hc
  · exact .inr ⟨hc.2, rfl⟩
  · exact .inl (by rw [List.append_nil])

/-- Where agent 0 writes, its entry is the last one, unless the hole erases it. -/
theorem L_write (C : Ctx E c0 H x) {t m : ℕ} {y : Fin n} (hu : Up E c0 t 0)
    (hp : (E.run c0 t).pos 0 = y) (hw : E.writeOf t (E.run c0 t) 0 = some m) :
    L E c0 (t + 1) y = some m ∨ (y = E.g ∧ L E c0 (t + 1) y = none) := by
  have he : E.entries t (E.run c0 t) y = [(0, m)] := by
    rw [entries_eq C, ite_eq_left ⟨hu, hp⟩, hw]
    rfl
  have hb : (E.run c0 (t + 1)).board y = if E.erasing t = true ∧ y = E.g then [] else
      (E.run c0 t).board y ++ E.entries t (E.run c0 t) y := by
    show E.newBoard t (E.run c0 t) y = _
    unfold Env.newBoard
    rw [ite_eq_left C.boards]
  unfold L
  rw [hb, he]
  split_ifs with hc
  · exact .inr ⟨hc.2, rfl⟩
  · exact .inl (by simp [last])

/-! ### Agent 0 -/

/-- The coordinate of agent 0 in round `t`. -/
def w0 (n t : ℕ) : ℕ := if t < n then t else if t < 3 * n then 3 * n else t

theorem nd_add_2n (H z : ℕ) : (nd H (z + 2 * n) : Fin n) = nd H z := by
  rw [show z + 2 * n = z + n + n by omega, nd_add_n, nd_add_n]

theorem nd_3n (H : ℕ) : (nd H (3 * n) : Fin n) = nd H 0 := by
  rw [show 3 * n = n + 2 * n by omega, nd_add_2n, nd_n]

/-- As long as agent 0 acts, it follows its schedule. -/
theorem walker (C : Ctx E c0 H x) :
    ∀ t, (∀ s, s < t → Up E c0 s 0) →
      (∃ c, (E.run c0 t).state 0 = enc (.walk c) ∧ Clk n t c) ∧
        (E.run c0 t).pos 0 = nd H (w0 n t) := by
  have hn := C.hn
  intro t
  induction t with
  | zero =>
    intro _
    refine ⟨⟨0, C.st0, clk_self (by omega)⟩, ?_⟩
    rw [show w0 n 0 = 0 by unfold w0; split_ifs <;> omega]
    exact C.pos0
  | succ t ih =>
    intro hs
    obtain ⟨⟨c, hc, hclk⟩, hp⟩ := ih fun s h => hs s (by omega)
    obtain ⟨h1, h2⟩ := step_up C (hs t (by omega)) hc
    refine ⟨⟨_, h1, clk_succ hn hclk⟩, ?_⟩
    obtain ⟨i1, i2⟩ := clk_iff hclk
    rw [h2, hp]
    by_cases hw : t < n ∨ 3 * n ≤ t
    · have hr : (rule n (.walk c) (V E c0 t 0)).2.move = some 0 := by
        simp only [rule]
        rw [ite_eq_left (by rw [i1, i2]; exact hw)]
      rw [hr, move_fwd C.ring]
      have hw0 : w0 n t = t := by unfold w0; split_ifs <;> omega
      rw [hw0]
      by_cases h : t + 1 = n
      · rw [show w0 n (t + 1) = 3 * n by unfold w0; split_ifs <;> omega, h, nd_n, nd_3n]
      · rw [show w0 n (t + 1) = t + 1 by unfold w0; split_ifs <;> omega]
    · have hr : (rule n (.walk c) (V E c0 t 0)).2.move = none := by
        simp only [rule]
        rw [ite_eq_right (by rw [i1, i2]; exact hw)]
        rfl
      rw [hr]
      show nd H (w0 n t) = _
      rw [show w0 n t = 3 * n by unfold w0; split_ifs <;> omega,
        show w0 n (t + 1) = 3 * n by unfold w0; split_ifs <;> omega]

/-- The entries of agent 0. -/
theorem walker_write (C : Ctx E c0 H x) {t : ℕ} (hs : ∀ s, s < t → Up E c0 s 0) :
    E.writeOf t (E.run c0 t) 0 = if t < n ∨ 3 * n ≤ t then some (t % (2 * n)) else none := by
  obtain ⟨⟨c, hc, hclk⟩, -⟩ := walker C t hs
  obtain ⟨i1, i2⟩ := clk_iff hclk
  unfold Env.writeOf
  rw [ite_eq_right (by simp [C.noByz])]
  unfold Env.res
  rw [C.prot, hc]
  simp only [proto, dec_enc, rule, i1, i2, clk_mod hclk]
  split_ifs <;> rfl

/-- The node `nd H z` carries the entry of coordinate `z`, or it is the erased hole. -/
def Ent (E : Env n D 3) (c0 : Config n 3) (H t z : ℕ) : Prop :=
  L E c0 t (nd H z) = some (z % (2 * n)) ∨ ((nd H z : Fin n) = E.g ∧ L E c0 t (nd H z) = none)

theorem ent_keep (C : Ctx E c0 H x) {t z : ℕ} (h : Ent E c0 H t z)
    (hq : ¬ (Up E c0 t 0 ∧ (E.run c0 t).pos 0 = nd H z) ∨ E.writeOf t (E.run c0 t) 0 = none) :
    Ent E c0 H (t + 1) z := by
  rcases L_quiet C hq with h1 | h1
  · unfold Ent
    rw [h1]
    exact h
  · exact .inr h1

/-- The boards in the first lap. -/
theorem boards_lap (C : Ctx E c0 H x) :
    ∀ t, t ≤ n → (∀ s, s < t → Up E c0 s 0) →
      (∀ z, z < t → Ent E c0 H t z) ∧ (∀ z, t ≤ z → z < n → L E c0 t (nd H z) = none) := by
  intro t
  induction t with
  | zero =>
    intro _ _
    refine ⟨fun z hz => absurd hz (by omega), fun z _ _ => ?_⟩
    show last (c0.board _) = none
    rw [C.board0]
    rfl
  | succ t ih =>
    intro ht hs
    have hs' : ∀ s, s < t → Up E c0 s 0 := fun s h => hs s (by omega)
    obtain ⟨i1, i2⟩ := ih (by omega) hs'
    have hp := (walker C t hs').2
    rw [show w0 n t = t by unfold w0; split_ifs <;> omega] at hp
    have hw := walker_write C hs'
    rw [ite_eq_left (.inl (by omega))] at hw
    constructor
    · intro z hz
      by_cases hzt : z = t
      · subst hzt
        exact L_write C (hs z (by omega)) hp hw
      · refine ent_keep C (i1 z (by omega)) (.inl fun h => hzt ?_)
        exact nd_inj (h.2.symm.trans hp) (by omega) (by omega)
    · intro z hz hzn
      have hq : ¬ (Up E c0 t 0 ∧ (E.run c0 t).pos 0 = nd H z) := by
        intro h
        have := nd_inj (hp.symm.trans h.2) (by omega) (by omega)
        omega
      rcases L_quiet C (.inl hq) with h1 | h1
      · rw [h1]
        exact i2 z (by omega) hzn
      · exact h1.2

/-- The boards during the pause. -/
theorem boards_pause (C : Ctx E c0 H x) :
    ∀ s, s ≤ 2 * n → (∀ u, u < n + s → Up E c0 u 0) → ∀ z, z < n → Ent E c0 H (n + s) z := by
  intro s
  induction s with
  | zero => exact fun _ hs z hz => (boards_lap C n le_rfl hs).1 z hz
  | succ s ih =>
    intro h2 hs z hz
    have hs' : ∀ u, u < n + s → Up E c0 u 0 := fun u h => hs u (by omega)
    refine ent_keep C (ih (by omega) hs' z hz) (.inr ?_)
    show E.writeOf (n + s) (E.run c0 (n + s)) 0 = none
    rw [walker_write C hs', ite_eq_right (by omega)]

/-- The boards while agent 0 circles. -/
theorem boards_circle (C : Ctx E c0 H x) :
    ∀ s, (∀ u, u < 3 * n + s → Up E c0 u 0) →
      ∀ z, 2 * n + s ≤ z → z < 3 * n + s → Ent E c0 H (3 * n + s) z := by
  intro s
  induction s with
  | zero =>
    intro hs z hz hz'
    have h := boards_pause C (2 * n) le_rfl
      (fun u hu => hs u (by omega)) (z - 2 * n) (by omega)
    rw [show n + 2 * n = 3 * n + 0 by omega] at h
    have h1 : (nd H z : Fin n) = nd H (z - 2 * n) := by
      rw [← nd_add_2n H (z - 2 * n), show z - 2 * n + 2 * n = z by omega]
    have h2 : z % (2 * n) = (z - 2 * n) % (2 * n) := Nat.mod_eq_sub_mod (by omega)
    unfold Ent
    rw [h1, h2]
    exact h
  | succ s ih =>
    intro hs z hz hz'
    have hs' : ∀ u, u < 3 * n + s → Up E c0 u 0 := fun u h => hs u (by omega)
    have hp := (walker C (3 * n + s) hs').2
    rw [show w0 n (3 * n + s) = 3 * n + s by unfold w0; split_ifs <;> omega] at hp
    have hw := walker_write C hs'
    rw [ite_eq_left (.inr (by omega))] at hw
    by_cases hzt : z = 3 * n + s
    · subst hzt
      exact L_write C (hs _ (by omega)) hp hw
    · refine ent_keep C (ih hs' z (by omega) (by omega)) (.inl fun h => hzt ?_)
      exact nd_inj (h.2.symm.trans hp) (by omega) (by omega)

/-! ### Agents 1 and 2 before they miss agent 0 -/

theorem wait_lap (C : Ctx E c0 H x) {i : Fin 3} (hi : i ≠ 0) :
    ∀ t, t ≤ n → At E c0 H t i (.wait (tw i) t) (x i) := by
  intro t
  induction t with
  | zero => exact fun _ => ⟨C.alive0 i, C.stw i hi, C.posw i hi⟩
  | succ t ih =>
    intro ht
    refine at_stay C (ih (by omega)) (C.safew i hi) (a := stay) ?_ rfl
    simp only [rule]
    rw [ite_eq_left (by omega)]

/-- During the pause an agent at a node with an entry stays. -/
theorem wait_park (C : Ctx E c0 H x) {i : Fin 3} {t z : ℕ} (ht : n ≤ t)
    (hz : (nd H z : Fin n) ≠ E.g) (h : At E c0 H t i (.wait (tw i) t) z) :
    ∀ s, t + s ≤ 3 * n → (∀ u, t ≤ u → u < t + s → L E c0 u (nd H z) ≠ none) →
      At E c0 H (t + s) i (.wait (tw i) (t + s)) z := by
  intro s
  induction s with
  | zero => exact fun _ _ => h
  | succ s ih =>
    intro hs hL
    have h1 := ih (by omega) fun u hu hu' => hL u hu (by omega)
    refine at_stay C h1 hz (a := stay) ?_ rfl
    change rule n _ (V E c0 (t + s) i) = _
    simp only [rule]
    rw [ite_eq_right (by omega), ite_eq_left (by omega), view_last C h1.2.2,
      ite_eq_right (hL _ (by omega) (by omega))]
    rfl

/-- During the pause an agent at a node without an entry walks clockwise. -/
theorem wait_move (C : Ctx E c0 H x) {i : Fin 3} {z : ℕ}
    (h : At E c0 H n i (.wait (tw i) n) z) :
    ∀ s, s ≤ 2 * n → (∀ u, u ≤ s → (nd H (z + u) : Fin n) ≠ E.g) →
      (∀ u, u < s → L E c0 (n + u) (nd H (z + u)) = none) →
      At E c0 H (n + s) i (.wait (tw i) (n + s)) (z + s) := by
  have hn := C.hn
  intro s
  induction s with
  | zero => exact fun _ _ _ => h
  | succ s ih =>
    intro hs hg hL
    have h1 := ih (by omega) (fun u hu => hg u (by omega)) fun u hu => hL u (by omega)
    refine at_fwd C h1 (hg s (by omega)) (hg (s + 1) le_rfl) (a := go 0) ?_ rfl
    change rule n _ (V E c0 (n + s) i) = _
    simp only [rule]
    rw [ite_eq_right (by omega), ite_eq_left (by omega), view_last C h1.2.2,
      ite_eq_left (hL s (by omega))]
    rfl

/-- While agent 0 circles, agents 1 and 2 wait. -/
theorem wait_circle (C : Ctx E c0 H x) {i : Fin 3} (hi : i ≠ 0) :
    ∀ s, (∀ u, u < 3 * n + s → Up E c0 u 0) →
      ∃ c, At E c0 H (3 * n + s) i (.wait (tw i) c) (x i) ∧ Clk n (3 * n + s) c := by
  have hn := C.hn
  have hx := C.xlt i hi
  have hg := C.safew i hi
  intro s
  induction s with
  | zero =>
    intro hs
    refine ⟨3 * n, ?_, clk_self (by omega)⟩
    have h := wait_park C le_rfl hg (wait_lap C hi n le_rfl) (2 * n) (by omega) ?_
    · rw [show n + 2 * n = 3 * n + 0 by omega] at h
      exact h
    · intro u hu hu' hL
      have h := boards_pause C (u - n) (by omega) (fun v hv => hs v (by omega)) (x i) hx
      rw [show n + (u - n) = u by omega] at h
      rcases h with h | h
      · rw [hL] at h
        exact absurd h (by simp)
      · exact hg h.1
  | succ s ih =>
    intro hs
    have hs' : ∀ u, u < 3 * n + s → Up E c0 u 0 := fun u h => hs u (by omega)
    obtain ⟨c, hA, hclk⟩ := ih hs'
    refine ⟨nextClk n c, ?_, clk_succ hn hclk⟩
    refine at_stay C hA hg (a := stay) ?_ rfl
    change rule n _ (V E c0 (3 * n + s) i) = _
    obtain ⟨i1, i2⟩ := clk_iff hclk
    obtain ⟨z, hz1, hz2, hz3⟩ := nd_surj (n := n) H (2 * n + s) (nd H (x i))
    have hE := boards_circle C s hs' z hz1 (by omega)
    have hL : L E c0 (3 * n + s) (nd H (x i)) = some (z % (2 * n)) := by
      rcases hE with h | h
      · rw [← hz3]
        exact h
      · exact absurd (hz3.symm.trans h.1) hg
    simp only [rule]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), view_last C hA.2.2, hL, ite_eq_right]
    rintro ⟨h1, h2⟩
    simp only [Option.getD_some] at h1
    rw [Nat.mod_add_mod, clk_mod hclk] at h1
    have h3 : z + n = 3 * n + s := by
      by_contra hne
      have := eq_of_mod h1.symm (by omega) (by omega)
      omega
    have hp := (walker C (3 * n + s) hs').2
    rw [show w0 n (3 * n + s) = z + n by unfold w0; split_ifs <;> omega, nd_add_n, hz3,
      ← hA.2.2] at hp
    exact h2 (List.mem_map.2 ⟨_, mem_mates C (Ne.symm hi) (hs _ (by omega)) hp, rfl⟩)

/-! ### After the destruction of agent 0 -/

/-- From round `T` on agent 0 does not act, the hole is `nd H δ`, the nodes `lo, …, δ - 1` carry the
entries of their coordinates, and the hole does not carry the entry of its coordinate. -/
structure Lost (E : Env n D 3) (c0 : Config n 3) (H T δ lo : ℕ) : Prop where
  dead : ∀ t, T ≤ t → ¬ Up E c0 t 0
  hole : nd H δ = E.g
  le : δ ≤ T
  late : 3 * n ≤ T
  arc : δ < lo + n
  ent : ∀ t, T ≤ t → ∀ z, lo ≤ z → z < δ → L E c0 t (nd H z) = some (z % (2 * n))
  entg : ∀ t, T ≤ t → L E c0 t E.g ≠ some (δ % (2 * n))

theorem Lost.safe {T δ lo z : ℕ} (K : Lost E c0 H T δ lo) (h1 : lo ≤ z) (h2 : z < δ) :
    (nd H z : Fin n) ≠ E.g := by
  intro h
  have := nd_inj (h.trans K.hole.symm) (by omega) (by have := K.arc; omega)
  omega

/-- The boards do not change after the destruction, except that the hole may be erased. -/
theorem frozen (C : Ctx E c0 H x) {T : ℕ} (hd : ∀ t, T ≤ t → ¬ Up E c0 t 0) (y : Fin n) :
    ∀ s, L E c0 (T + s) y = L E c0 T y ∨ (y = E.g ∧ L E c0 (T + s) y = none) := by
  intro s
  induction s with
  | zero => exact .inl rfl
  | succ s ih =>
    rcases L_quiet C (t := T + s) (y := y) (.inl fun h => hd _ (by omega) h.1) with h | h
    · rcases ih with h' | h'
      · exact .inl (h.trans h')
      · exact .inr ⟨h'.1, h.trans h'.2⟩
    · exact .inr h

/-- An agent in the search: it waits at `z` and misses agent 0 in round `z + n`, or it walks. -/
def Loc (E : Env n D 3) (c0 : Config n 3) (H t : ℕ) (i : Fin 3) (z : ℕ) : Prop :=
  (∃ c, At E c0 H t i (.wait (tw i) c) z ∧ Clk n t c ∧ t ≤ z + n) ∨
    (At E c0 H t i (.seek (tw i)) z ∧ t = z + n)

/-- Both survivors are about to make a cautious step at `v`. -/
def Rdy (E : Env n D 3) (c0 : Config n 3) (H t : ℕ) (i : Fin 3) (v : ℕ) : Prop :=
  ∃ q, At E c0 H t i q v ∧ rule n q (V E c0 t i) = meet n (tw i) (V E c0 t i)

theorem Loc.at {t z : ℕ} {i : Fin 3} (h : Loc E c0 H t i z) :
    ∃ q, At E c0 H t i q z := by
  rcases h with ⟨c, h, -⟩ | ⟨h, -⟩
  · exact ⟨_, h⟩
  · exact ⟨_, h⟩

theorem Loc.le {t z : ℕ} {i : Fin 3} (h : Loc E c0 H t i z) : t ≤ z + n := by
  rcases h with ⟨c, -, -, h⟩ | ⟨-, h⟩ <;> omega

/-- Before its round an agent waits. -/
theorem loc_wait (C : Ctx E c0 H x) {T δ lo t z : ℕ} {i : Fin 3} (K : Lost E c0 H T δ lo)
    (ht : T ≤ t) (h : Loc E c0 H t i z) (h1 : lo ≤ z) (h2 : z < δ) (hlt : t < z + n) :
    Loc E c0 H (t + 1) i z := by
  have hn := C.hn
  have hle := K.le
  have hlate := K.late
  rcases h with ⟨c, hA, hclk, -⟩ | ⟨-, h⟩
  · refine .inl ⟨nextClk n c, ?_, clk_succ hn hclk, by omega⟩
    refine at_stay C hA (K.safe h1 h2) (a := stay) ?_ rfl
    obtain ⟨i1, i2⟩ := clk_iff hclk
    simp only [rule]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), view_last C hA.2.2, K.ent t ht z h1 h2,
      ite_eq_right]
    rintro ⟨h3, -⟩
    simp only [Option.getD_some] at h3
    rw [Nat.mod_add_mod, clk_mod hclk] at h3
    have := eq_of_mod h3.symm (by omega) (by omega)
    omega
  · omega

/-- In its round an agent follows `seekR`. -/
theorem loc_seek (C : Ctx E c0 H x) {T δ lo t z : ℕ} {i : Fin 3} (K : Lost E c0 H T δ lo)
    (ht : T ≤ t) (h : Loc E c0 H t i z) (h1 : lo ≤ z) (h2 : z < δ) (heq : t = z + n) :
    ∃ q, At E c0 H t i q z ∧ rule n q (V E c0 t i) = seekR n (tw i) (V E c0 t i) := by
  have hlate := K.late
  rcases h with ⟨c, hA, hclk, -⟩ | ⟨hA, -⟩
  · refine ⟨_, hA, ?_⟩
    obtain ⟨i1, i2⟩ := clk_iff hclk
    simp only [rule]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left]
    refine ⟨?_, zero_not_mem (K.dead t ht)⟩
    rw [view_last C hA.2.2, K.ent t ht z h1 h2, clk_mod hclk]
    simp only [Option.getD_some]
    rw [Nat.mod_add_mod, heq]
  · exact ⟨_, hA, rfl⟩

/-- The first agent that misses agent 0 walks on. -/
theorem loc_go (C : Ctx E c0 H x) {T δ lo t z z' : ℕ} {i j : Fin 3} (K : Lost E c0 H T δ lo)
    (hij : ∀ l, l = 0 ∨ l = i ∨ l = j) (ht : T ≤ t) (h : Loc E c0 H t i z)
    (h' : Loc E c0 H t j z') (h1 : lo ≤ z) (h2 : z' < δ) (heq : t = z + n) (hlt : z < z') :
    Loc E c0 H (t + 1) i (z + 1) := by
  obtain ⟨q, hA, hr⟩ := loc_seek C K ht h h1 (by omega) heq
  obtain ⟨q', hA'⟩ := h'.at
  have harc := K.arc
  refine .inr ⟨?_, by omega⟩
  refine at_fwd C hA (K.safe h1 (by omega)) (K.safe (by omega) (by omega)) (a := go 0) ?_ rfl
  rw [hr]
  unfold seekR
  rw [ite_eq_left]
  refine mates_nil fun l hl hu hp => ?_
  rcases hij l with rfl | rfl | rfl
  · exact K.dead t ht hu
  · exact hl rfl
  · rw [hA.2.2, hA'.2.2] at hp
    have := nd_inj hp.symm (by omega) (by omega)
    omega

/-- **The two survivors meet** on the arc before the hole. -/
theorem meeting (C : Ctx E c0 H x) {T δ lo : ℕ} (K : Lost E c0 H T δ lo) :
    ∀ m t z1 z2, T ≤ t → δ + n = t + m → lo ≤ z1 → z1 < δ → lo ≤ z2 → z2 < δ →
      Loc E c0 H t 1 z1 → Loc E c0 H t 2 z2 →
      ∃ t' v, T ≤ t' ∧ lo ≤ v ∧ v < δ ∧ Rdy E c0 H t' 1 v ∧ Rdy E c0 H t' 2 v := by
  intro m
  induction m with
  | zero =>
    intro t z1 z2 _ hm _ h1 _ _ hl1 _
    have := hl1.le
    omega
  | succ m ih =>
    intro t z1 z2 ht hm a1 b1 a2 b2 hl1 hl2
    have l1 := hl1.le
    have l2 := hl2.le
    by_cases e1 : t = z1 + n
    · by_cases e2 : t = z2 + n
      · have hz : z2 = z1 := by omega
        subst hz
        obtain ⟨q1, hA1, hr1⟩ := loc_seek C K ht hl1 a1 b1 e1
        obtain ⟨q2, hA2, hr2⟩ := loc_seek C K ht hl2 a1 b1 e1
        have hs := K.safe a1 b1
        refine ⟨t, z2, ht, a1, b1, ⟨q1, hA1, ?_⟩, ⟨q2, hA2, ?_⟩⟩
        · rw [hr1]
          unfold seekR
          rw [ite_eq_right (mates_ne_nil C (j := 2) (by decide) (hA2.up hs)
            (hA2.2.2.trans hA1.2.2.symm))]
        · rw [hr2]
          unfold seekR
          rw [ite_eq_right (mates_ne_nil C (j := 1) (by decide) (hA1.up hs)
            (hA1.2.2.trans hA2.2.2.symm))]
      · exact ih (t + 1) (z1 + 1) z2 (by omega) (by omega) (by omega) (by omega) a2 b2
          (loc_go C K (by decide) ht hl1 hl2 a1 b2 e1 (by omega))
          (loc_wait C K ht hl2 a2 b2 (by omega))
    · by_cases e2 : t = z2 + n
      · exact ih (t + 1) z1 (z2 + 1) (by omega) (by omega) a1 b1 (by omega) (by omega)
          (loc_wait C K ht hl1 a1 b1 (by omega))
          (loc_go C K (by decide) ht hl2 hl1 a2 b1 e2 (by omega))
      · exact ih (t + 1) z1 z2 (by omega) (by omega) a1 b1 a2 b2
          (loc_wait C K ht hl1 a1 b1 (by omega)) (loc_wait C K ht hl2 a2 b2 (by omega))

/-- **The cautious walk** ends with agent 2 next to the hole, which it knows. -/
theorem cautious (C : Ctx E c0 H x) {T δ lo : ℕ} (K : Lost E c0 H T δ lo) :
    ∀ m t v, T ≤ t → δ = v + 1 + m → lo ≤ v → Rdy E c0 H t 1 v → Rdy E c0 H t 2 v →
      ∃ t', At E c0 H t' 2 (.tour 0) (δ - 1) := by
  have hn := C.hn
  have harc := K.arc
  intro m
  induction m with
  | zero =>
    intro t v ht hm hv h1 h2
    obtain ⟨q1, hA1, hr1⟩ := h1
    obtain ⟨q2, hA2, hr2⟩ := h2
    have hs := K.safe hv (by omega)
    have hA2' : At E c0 H (t + 1) 2 .stayA v := at_stay C hA2 hs (a := stay) hr2 rfl
    have hA2'' : At E c0 H (t + 2) 2 .stayB v := at_stay C hA2' hs (a := stay) rfl rfl
    obtain ⟨s1, p1⟩ := step_up C (hA1.up hs) hA1.2.1
    have hr1' : rule n q1 (V E c0 t 1) = (.scout ((v + 1) % (2 * n)), go 0) := by
      rw [hr1]
      show (Q.scout (((last (V E c0 t 1).board).getD 0 + 1) % (2 * n)), go 0) = _
      rw [view_last C hA1.2.2, K.ent t ht v hv (by omega)]
      simp only [Option.getD_some, Nat.mod_add_mod]
    rw [hr1'] at s1 p1
    have p1' : (E.run c0 (t + 1)).pos 1 = nd H (v + 1) := by
      rw [p1, hA1.2.2]
      exact move_fwd C.ring H v _
    have hδ : δ = v + 1 := by omega
    refine ⟨t + 3, ?_⟩
    rw [show δ - 1 = v by omega]
    refine at_stay C hA2'' hs (a := stay) ?_ rfl
    simp only [rule]
    rw [ite_eq_left]
    refine mates_nil fun l hl hu hp => ?_
    fin_cases l
    · exact K.dead (t + 2) (by omega) hu
    · have hu1 : Up E c0 (t + 1) 1 := up_prev hu.alive
      obtain ⟨-, p2⟩ := step_up C hu1 s1
      have hr : rule n (.scout ((v + 1) % (2 * n))) (V E c0 (t + 1) 1) = (.halt, stay) := by
        simp only [rule]
        rw [view_last C p1', ← hδ, K.hole, ite_eq_right (K.entg (t + 1) (by omega))]
      rw [hr, p1', ← hδ, K.hole] at p2
      have p3 : (E.run c0 (t + 2)).pos 1 = E.g := p2
      have hp' : (E.run c0 (t + 2)).pos 1 = (E.run c0 (t + 2)).pos 2 := hp
      rw [p3, hA2''.2.2] at hp'
      exact hs hp'.symm
    · exact hl rfl
  | succ m ih =>
    intro t v ht hm hv h1 h2
    obtain ⟨q1, hA1, hr1⟩ := h1
    obtain ⟨q2, hA2, hr2⟩ := h2
    have hs := K.safe hv (by omega)
    have hs' := K.safe (z := v + 1) (by omega) (by omega)
    have hA2' : At E c0 H (t + 1) 2 .stayA v := at_stay C hA2 hs (a := stay) hr2 rfl
    have hA2'' : At E c0 H (t + 2) 2 .stayB v := at_stay C hA2' hs (a := stay) rfl rfl
    have hr1' : rule n q1 (V E c0 t 1) = (.scout ((v + 1) % (2 * n)), go 0) := by
      rw [hr1]
      show (Q.scout (((last (V E c0 t 1).board).getD 0 + 1) % (2 * n)), go 0) = _
      rw [view_last C hA1.2.2, K.ent t ht v hv (by omega)]
      simp only [Option.getD_some, Nat.mod_add_mod]
    have hA1' := at_fwd C hA1 hs hs' hr1' rfl
    have hA1'' : At E c0 H (t + 2) 1 .back v := by
      refine at_bwd C hA1' hs' hs (a := go 1) ?_ rfl
      simp only [rule]
      rw [view_last C hA1'.2.2, K.ent (t + 1) (by omega) (v + 1) (by omega) (by omega),
        ite_eq_left rfl]
    have hB1 : At E c0 H (t + 3) 1 (.seek false) (v + 1) :=
      at_fwd C hA1'' hs hs' (a := go 0) rfl rfl
    have hB2 : At E c0 H (t + 3) 2 (.seek true) (v + 1) := by
      refine at_fwd C hA2'' hs hs' (a := go 0) ?_ rfl
      simp only [rule]
      rw [ite_eq_right (mates_ne_nil C (j := 1) (by decide) (hA1''.up hs)
        (hA1''.2.2.trans hA2''.2.2.symm))]
    refine ih (t + 3) (v + 1) (by omega) (by omega) (by omega) ⟨_, hB1, ?_⟩ ⟨_, hB2, ?_⟩
    · show seekR n false _ = _
      unfold seekR
      rw [ite_eq_right (mates_ne_nil C (j := 2) (by decide) (hB2.up hs')
        (hB2.2.2.trans hB1.2.2.symm))]
      rfl
    · show seekR n true _ = _
      unfold seekR
      rw [ite_eq_right (mates_ne_nil C (j := 1) (by decide) (hB1.up hs')
        (hB1.2.2.trans hB2.2.2.symm))]
      rfl

/-! ### The tour of the last agent -/

/-- The coordinate of the tour in its step `m`. -/
def tz (n δ m : ℕ) : ℕ := if m ≤ n - 2 then δ + 1 + (n - 2 - m) else δ + 1 + (m - (n - 2))

theorem tour_run (C : Ctx E c0 H x) {δ t : ℕ} {i : Fin 3} (hg : nd H δ = E.g)
    (h : At E c0 H t i (.tour 0) (tz n δ 0)) :
    ∀ s, At E c0 H (t + s) i (.tour (s % (2 * (n - 2)))) (tz n δ (s % (2 * (n - 2)))) := by
  have hn := C.hn
  have hsafe : ∀ z, δ < z → z < δ + n → (nd H z : Fin n) ≠ E.g := by
    intro z h1 h2 h3
    have := nd_inj (hg.trans h3.symm) (by omega) (by omega)
    omega
  intro s
  induction s with
  | zero =>
    rw [Nat.zero_mod]
    exact h
  | succ s ih =>
    have hlt := Nat.mod_lt s (show 0 < 2 * (n - 2) by omega)
    have hnext : (s + 1) % (2 * (n - 2)) = (s % (2 * (n - 2)) + 1) % (2 * (n - 2)) :=
      (Nat.mod_add_mod _ _ _).symm
    rw [hnext]
    generalize s % (2 * (n - 2)) = m at ih hlt
    by_cases hm : m < n - 2
    · have h1 : (m + 1) % (2 * (n - 2)) = m + 1 := Nat.mod_eq_of_lt (by omega)
      have hz : tz n δ m = tz n δ (m + 1) + 1 := by unfold tz; split_ifs <;> omega
      have hb : δ < tz n δ (m + 1) ∧ tz n δ (m + 1) + 1 < δ + n := by
        unfold tz; split_ifs <;> omega
      rw [hz] at ih
      have := at_bwd C ih (hsafe _ (by omega) (by omega)) (hsafe _ (by omega) (by omega))
        (q' := .tour ((m + 1) % (2 * (n - 2)))) (a := go 1)
        (by simp only [rule]; rw [ite_eq_left hm]) rfl
      rw [h1] at this ⊢
      exact this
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
      exact at_fwd C ih (hsafe _ (by omega) (by omega)) (hsafe _ (by omega) (by omega))
        (a := go 0) (by simp only [rule]; rw [ite_eq_right hm]) rfl

/-- The tour visits every safe node again and again. -/
theorem tour_visits (C : Ctx E c0 H x) {δ t : ℕ} (hg : nd H δ = E.g) (hδ : 1 ≤ δ)
    (h : At E c0 H t 2 (.tour 0) (δ - 1)) {y : Fin n} (hy : y ≠ E.g) :
    ∀ T, ∃ t', T ≤ t' ∧ ∃ i, (E.run c0 t').alive i = true ∧ (E.run c0 t').pos i = y := by
  have hn := C.hn
  have h0 : At E c0 H t 2 (.tour 0) (tz n δ 0) := by
    refine ⟨h.1, h.2.1, h.2.2.trans ?_⟩
    rw [show tz n δ 0 = δ - 1 + n by unfold tz; split_ifs <;> omega, nd_add_n]
  intro T
  obtain ⟨z, h1, h2, h3⟩ := nd_surj H δ y
  have hz : δ ≠ z := by
    rintro rfl
    exact hy (h3.symm.trans hg)
  have hr := tour_run C hg h0 (δ + n - 1 - z + 2 * (n - 2) * T)
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)] at hr
  have hT : T ≤ 2 * (n - 2) * T := Nat.le_mul_of_pos_left T (by omega)
  refine ⟨_, ?_, 2, hr.1, ?_⟩
  · omega
  · rw [hr.2.2, ← h3]
    congr 1
    unfold tz
    split_ifs <;> omega

/-! ### Correctness -/

/-- After the destruction of agent 0 the two others explore. -/
theorem lost_visits (C : Ctx E c0 H x) {T δ lo z1 z2 : ℕ} (K : Lost E c0 H T δ lo)
    (a1 : lo ≤ z1) (b1 : z1 < δ) (a2 : lo ≤ z2) (b2 : z2 < δ) (h1 : Loc E c0 H T 1 z1)
    (h2 : Loc E c0 H T 2 z2) {y : Fin n} (hy : y ≠ E.g) :
    ∀ T, ∃ t', T ≤ t' ∧ ∃ i, (E.run c0 t').alive i = true ∧ (E.run c0 t').pos i = y := by
  have l1 := h1.le
  obtain ⟨t', v, ht', hv, hv', r1, r2⟩ := meeting C K (δ + n - T) T z1 z2 le_rfl (by omega)
    a1 b1 a2 b2 h1 h2
  obtain ⟨t'', h⟩ := cautious C K (δ - v - 1) t' v ht' (by omega) hv r1 r2
  exact tour_visits C K.hole (by omega) h hy

/-- Agent 0 destroyed in the first lap: in round `3n` agents 1 and 2 are before the hole. -/
theorem lost_first (C : Ctx E c0 H x) {δ : ℕ} (hδ : δ < n) (hs : ∀ s, s < δ → Up E c0 s 0)
    (hd : ¬ Up E c0 δ 0) (hg : nd H δ = E.g) :
    Lost E c0 H (3 * n) (δ + 2 * n) (2 * n) ∧
      ∀ i, i ≠ 0 → ∃ z, 2 * n ≤ z ∧ z < δ + 2 * n ∧ Loc E c0 H (3 * n) i z := by
  have hn := C.hn
  have hdead : ∀ t, δ ≤ t → ¬ Up E c0 t 0 := fun t ht => not_up_mono hd ht
  have hδ0 : 0 < δ := by
    rcases Nat.eq_zero_or_pos δ with h | h
    · subst h
      exact absurd hg C.safe0
    · exact h
  have hne : ∀ z, z < δ + n → z ≠ δ → (nd H z : Fin n) ≠ E.g := by
    intro z h1 h2 h3
    rcases Nat.lt_or_ge z δ with h | h
    · have := nd_inj (h3.trans hg.symm) (by omega) (by omega)
      omega
    · have := nd_inj (hg.trans h3.symm) (by omega) (by omega)
      omega
  obtain ⟨b1, b2⟩ := boards_lap C δ (by omega) hs
  have hfresh : ∀ t, δ ≤ t → ∀ z, z < δ → L E c0 t (nd H z) = some (z % (2 * n)) := by
    intro t ht z hz
    have hz' := hne z (by omega) (by omega)
    have h1 := frozen C hdead (nd H z) (t - δ)
    rw [show δ + (t - δ) = t by omega] at h1
    rcases h1 with h1 | h1
    · rcases b1 z hz with h2 | h2
      · exact h1.trans h2
      · exact absurd h2.1 hz'
    · exact absurd h1.1 hz'
  have hnone : ∀ t, δ ≤ t → ∀ z, δ ≤ z → z < n → L E c0 t (nd H z) = none := by
    intro t ht z hz hzn
    have h1 := frozen C hdead (nd H z) (t - δ)
    rw [show δ + (t - δ) = t by omega] at h1
    rcases h1 with h1 | h1
    · exact h1.trans (b2 z hz hzn)
    · exact h1.2
  constructor
  · refine ⟨fun t ht => hdead t (by omega), (nd_add_2n H δ).trans hg, by omega, le_rfl, by omega,
      ?_, ?_⟩
    · intro t ht z hz1 hz2
      have h := hfresh t (by omega) (z - 2 * n) (by omega)
      rw [← nd_add_2n H (z - 2 * n), show z - 2 * n + 2 * n = z by omega,
        ← Nat.mod_eq_sub_mod (by omega)] at h
      exact h
    · intro t ht h
      rw [← hg, hnone t (by omega) δ le_rfl hδ] at h
      exact absurd h (by simp)
  · intro i hi
    have hx := C.xlt i hi
    have hxg := C.safew i hi
    have hxδ : x i ≠ δ := fun h => hxg (by rw [h]; exact hg)
    have hW := wait_lap C hi n le_rfl
    have key : ∃ z, z < δ ∧ At E c0 H (3 * n) i (.wait (tw i) (3 * n)) z := by
      rcases Nat.lt_or_ge (x i) δ with h | h
      · refine ⟨x i, h, ?_⟩
        have := wait_park C le_rfl hxg hW (2 * n) (by omega) (by
          intro u hu _ hL
          rw [hfresh u (by omega) (x i) h] at hL
          exact absurd hL (by simp))
        rwa [show n + 2 * n = 3 * n by omega] at this
      · refine ⟨0, hδ0, ?_⟩
        have h1 := wait_move C hW (n - x i) (by omega)
          (fun u hu => hne _ (by omega) (by omega))
          (fun u hu => hnone _ (by omega) _ (by omega) (by omega))
        have h2 : At E c0 H (n + (n - x i)) i (.wait (tw i) (n + (n - x i))) 0 := by
          refine ⟨h1.1, h1.2.1, h1.2.2.trans ?_⟩
          rw [show x i + (n - x i) = n by omega, nd_n]
        have h3 := wait_park C (by omega) C.safe0 h2 (n + x i) (by omega) (by
          intro u hu _ hL
          rw [hfresh u (by omega) 0 hδ0] at hL
          exact absurd hL (by simp))
        rwa [show n + (n - x i) + (n + x i) = 3 * n by omega] at h3
    obtain ⟨z, hz, hA⟩ := key
    refine ⟨z + 2 * n, by omega, by omega, .inl ⟨3 * n, ?_, clk_self (by omega), by omega⟩⟩
    exact ⟨hA.1, hA.2.1, hA.2.2.trans (nd_add_2n H z).symm⟩

/-- Agent 0 destroyed while it circles. -/
theorem lost_later (C : Ctx E c0 H x) {δ : ℕ} (hδ : 3 * n ≤ δ) (hs : ∀ s, s < δ → Up E c0 s 0)
    (hd : ¬ Up E c0 δ 0) (hg : nd H δ = E.g) :
    Lost E c0 H δ δ (δ - n + 1) ∧
      ∀ i, i ≠ 0 → ∃ z, δ - n + 1 ≤ z ∧ z < δ ∧ Loc E c0 H δ i z := by
  have hn := C.hn
  have hdead : ∀ t, δ ≤ t → ¬ Up E c0 t 0 := fun t ht => not_up_mono hd ht
  obtain ⟨s, rfl⟩ : ∃ s, δ = 3 * n + s := ⟨δ - 3 * n, by omega⟩
  have hB := boards_circle C s hs
  constructor
  · refine ⟨hdead, hg, le_rfl, hδ, by omega, ?_, ?_⟩
    · intro t ht z hz1 hz2
      have hz' : (nd H z : Fin n) ≠ E.g := by
        intro h
        have := nd_inj (h.trans hg.symm) (by omega) (by omega)
        omega
      have h1 := frozen C hdead (nd H z) (t - (3 * n + s))
      rw [show 3 * n + s + (t - (3 * n + s)) = t by omega] at h1
      rcases h1 with h1 | h1
      · rcases hB z (by omega) hz2 with h2 | h2
        · exact h1.trans h2
        · exact absurd h2.1 hz'
      · exact absurd h1.1 hz'
    · intro t ht h
      have hg' : (nd H (2 * n + s) : Fin n) = E.g := by
        rw [← nd_add_n, show 2 * n + s + n = 3 * n + s by omega, hg]
      have h1 := frozen C hdead E.g (t - (3 * n + s))
      rw [show 3 * n + s + (t - (3 * n + s)) = t by omega] at h1
      have h2 := hB (2 * n + s) le_rfl (by omega)
      unfold Ent at h2
      rw [hg'] at h2
      rcases h1 with h1 | h1
      · rcases h2 with h2 | h2
        · rw [h1, h2] at h
          have := eq_of_mod (Option.some.inj h) (by omega) (by omega)
          omega
        · rw [h1, h2.2] at h
          exact absurd h (by simp)
      · rw [h1.2] at h
        exact absurd h (by simp)
  · intro i hi
    obtain ⟨c, hA, hclk⟩ := wait_circle C hi s hs
    obtain ⟨z, h1, h2, h3⟩ := nd_surj (n := n) H (2 * n + s + 1) (nd H (x i))
    have hz : z ≠ 3 * n + s := by
      rintro rfl
      exact C.safew i hi (h3.symm.trans hg)
    exact ⟨z, by omega, by omega, .inl ⟨c, ⟨hA.1, hA.2.1, hA.2.2.trans h3.symm⟩, hclk, by omega⟩⟩

/-- **The protocol explores**: every node other than the hole is visited again and again. -/
theorem explores (C : Ctx E c0 H x) {y : Fin n} (hy : y ≠ E.g) :
    ∀ T, ∃ t', T ≤ t' ∧ ∃ i, (E.run c0 t').alive i = true ∧ (E.run c0 t').pos i = y := by
  classical
  have hn := C.hn
  by_cases hall : ∀ t, Up E c0 t 0
  · intro T
    obtain ⟨z, h1, h2, h3⟩ := nd_surj H (T + 3 * n) y
    refine ⟨z, by omega, 0, (hall z).alive, ?_⟩
    rw [(walker C z fun s _ => hall s).2, show w0 n z = z by unfold w0; split_ifs <;> omega, h3]
  · have hex : ∃ t, ¬ Up E c0 t 0 := not_forall.1 hall
    obtain ⟨δ, hd, hmin⟩ : ∃ δ, ¬ Up E c0 δ 0 ∧ ∀ s, s < δ → Up E c0 s 0 :=
      ⟨Nat.find hex, Nat.find_spec hex, fun s h => not_not.1 (Nat.find_min hex h)⟩
    have hp := (walker C δ hmin).2
    have hpg : (E.run c0 δ).pos 0 = E.g := by
      by_contra hne
      refine hd (up_of_safe ?_ hne)
      cases δ with
      | zero => exact C.alive0 0
      | succ s => exact alive_succ (hmin s (by omega)) hne
    have hg : nd H (w0 n δ) = E.g := hp.symm.trans hpg
    have hcase : δ < n ∨ 3 * n ≤ δ := by
      by_contra hc
      rw [show w0 n δ = 3 * n by unfold w0; split_ifs <;> omega, nd_3n] at hg
      exact C.safe0 hg
    rw [show w0 n δ = δ by unfold w0; split_ifs <;> omega] at hg
    rcases hcase with h | h
    · obtain ⟨K, hl⟩ := lost_first C h hmin hd hg
      obtain ⟨z1, a1, b1, l1⟩ := hl 1 (by decide)
      obtain ⟨z2, a2, b2, l2⟩ := hl 2 (by decide)
      exact lost_visits C K a1 b1 a2 b2 l1 l2 hy
    · obtain ⟨K, hl⟩ := lost_later C h hmin hd hg
      obtain ⟨z1, a1, b1, l1⟩ := hl 1 (by decide)
      obtain ⟨z2, a2, b2, l2⟩ := hl 2 (by decide)
      exact lost_visits C K a1 b1 a2 b2 l1 l2 hy

end Run

/-! ## The rows -/

/-- The protocol solves every instance with three agents. -/
theorem solves {axes : GHAxes} (hT : axes.topology = .ring) (hf : axes.faults = .none)
    (hm : axes.marking = .whiteboards) (htg : axes.target = none) (w : GHInst)
    (hw : Fits axes w) (hk : w.k = 3) : SolvesW axes (proto w.n) w := by
  obtain ⟨n, D, G, nl, conn, h, g, hgh, k, f, start, safe⟩ := w
  simp only at hk
  subst hk
  obtain ⟨hfit, hf0, -⟩ := hw
  rw [hT] at hfit
  have hring : OrientedRing G := hfit
  have hn : 3 ≤ n := hring.1
  have : NeZero n := ⟨by omega⟩
  have hf0' : f = 0 := hf0 hf
  intro ha B adv hB
  have hB0 : B = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 (hf0' ▸ hB))
  have hch : ∀ i, ∃ z, z < n ∧ (nd (start 0).val z : Fin n) = start i := by
    intro i
    obtain ⟨z, -, h1, h2⟩ := nd_surj (start 0).val 0 (start i)
    exact ⟨z, by omega, h2⟩
  choose x hx1 hx2 using hch
  have h00 : (nd (start 0).val 0 : Fin n) = start 0 :=
    Fin.ext (by show ((start 0).val + 0) % n = _; rw [Nat.add_zero, Nat.mod_eq_of_lt (start 0).isLt])
  have C : Ctx (E := ⟨G, g, axes.hole, axes.marking, proto n, B, adv, ha⟩)
      (c0 := initConfig axes.marking axes.pebbles (proto n) h start) (H := (start 0).val) x :=
    { hn := hn
      ring := hring
      noByz := hB0
      boards := hm
      prot := rfl
      alive0 := fun _ => rfl
      st0 := rfl
      stw := by
        intro i hi
        fin_cases i
        · exact absurd rfl hi
        · rfl
        · rfl
      pos0 := h00.symm
      posw := fun i _ => (hx2 i).symm
      xlt := fun i _ => hx1 i
      safe0 := by rw [h00]; exact safe 0
      safew := fun i _ => by rw [hx2 i]; exact safe i
      board0 := fun _ => rfl }
  show GoalMet axes.target G g h _
  rw [htg]
  intro y hy T
  obtain ⟨t, ht, i, h1, h2⟩ := explores C (reach_ne hy (Ne.symm hgh)) T
  exact ⟨t, ht, i, by simp [hB0], h1, h2⟩

/-- Three agents with `O(log n)` bits explore the ring of size `n`, for every means of starting. -/
theorem three_agents {axes : GHAxes} (hT : axes.topology = .ring) (hf : axes.faults = .none)
    (hm : axes.marking = .whiteboards) (htg : axes.target = none) :
    ∃ C : ℕ, ∀ n : ℕ, 3 ≤ n → ∃ alg : (assemble axes ghGoal).Algo,
      (assemble axes ghGoal).agents alg ≤ 3 ∧
      (∃ w : (assemble axes ghGoal).World, (assemble axes ghGoal).admits alg w ∧
        (assemble axes ghGoal).size w = n) ∧
      ∀ w : (assemble axes ghGoal).World, (assemble axes ghGoal).admits alg w →
        (assemble axes ghGoal).size w = n → (assemble axes ghGoal).Solves alg w ∧
          1 ≤ (assemble axes ghGoal).bits alg w ∧
          (assemble axes ghGoal).bits alg w ≤ C * Nat.log2 ((assemble axes ghGoal).size w) + C := by
  refine ⟨7, fun n hn => ⟨(⟨n, 3, 0, proto n⟩ : GHAlgo), le_rfl, ?_, ?_⟩⟩
  · have : NeZero n := ⟨by omega⟩
    refine ⟨⟨inst n hn, ?_, fun _ => rfl, fun _ _ => rfl⟩, ⟨rfl, fun _ => rfl, ?_⟩, rfl⟩
    · rw [hT]
      exact ring_oriented hn
    · intro h
      rw [hf] at h
      exact absurd h (by decide)
  · rintro ⟨w, hw⟩ hadm hsize
    have hk : w.k = 3 := hadm.1
    have hwn : w.n = n := hsize
    subst hwn
    refine ⟨solves hT hf hm htg w hw hk, one_le_bits axes w hn (by omega), ?_⟩
    have h := bitsOf_le axes (proto w.n) w _ (stateBound axes w hn)
    show bitsOf axes (proto w.n) w ≤ 7 * Nat.log2 w.n + 7
    omega

/-- **[Goswami2025Perpetual] Theorem 10 (p. 10), sufficiency**: three agents with a common home
explore a ring with whiteboards, with `O(log n)` bits of memory. -/
theorem ring_whiteboards_upper :
    Claims.gray_hole_exploration.obligation_Goswami2025Perpetual_ring_whiteboards_0_at_model :=
  three_agents (axes := axes_ring_whiteboards) rfl rfl rfl rfl

/-- **[Goswami2025Perpetual] Theorems 13 (p. 13) and 14 (p. 15), sufficiency**: three agents
explore a ring with whiteboards from every start, with `O(log n)` bits of memory. -/
theorem ring_whiteboards_scattered_upper :
    Claims.gray_hole_exploration.obligation_Goswami2025Perpetual_ring_whiteboards_scattered_0_at_model :=
  three_agents (axes := axes_ring_whiteboards_scattered) rfl rfl rfl rfl

end MobilityMatters.Survey.GrayHoleExploration.Rows.RingWhiteboardsUpper
