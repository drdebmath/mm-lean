module

public import MobilityMatters.Formalization.Bound.GrayHoleExploration.RingWhiteboardsUnknown
public import MobilityMatters.Survey.GrayHoleExploration.RingUnknownFive

@[expose] public section

/-!
# Five agents explore a ring of unknown size with whiteboards (hub task #6268)

One protocol for five agents at one home, with append-only whiteboards and without knowledge of the size,
explores every oriented ring with `n ≥ 3` nodes and an erasing gray hole perpetually.  The agents
communicate through the boards only.

## Table: source → Lean name → status

| Source | Lean name | Status |
|---|---|---|
| [Bhattacharya2026GrayHole] Cor. 1 with `f = 0` (five honest agents, `n` unknown) | `ring_whiteboards_unknown_five` | PROVED (the row; by another protocol than Algorithm 3, see below) |
| boards are the only means of communication (Sect. 1.1 p. 3) | `act_board_only` | PROVED (for this protocol) |
| agents that meet, seen through the boards | `look`, `look_eq`, `ctx` | DEFINED, PROVED |
| the two runs of the protocol and their correctness | `RingUnknownFive.explores` | PROVED (shared with the face-to-face row, `RingUnknownFive.lean`) |
| Algorithm 3 as printed; Cor. 1 with `f ≥ 1` Byzantine agents | none | NOT STATED (the model has no Byzantine agents) |
| necessity of four agents (Thm 2 with `f = 0`) | none | not in this file (hub task #6267) |

## The protocol

Every agent keeps its identifier, the round number and a state of the shared protocol of
`RingUnknownFive.lean`.  A step of that protocol takes two rounds.

1. **Even round `t`.**  The agent stays and writes `(t, state)` on the board of its node.
2. **Odd round `t + 1`.**  The agent reads the board.  The agents with an entry of round `t` are the ones
   that are at the node now (`look_eq`).  It applies the rule of the shared protocol and moves.

An agent that can read the board was not destroyed in round `t`, so the entries of round `t` are still
there.  The first run is a tight chain in clockwise direction with two agents left at the home.  Once an
agent is lost, a second run in the other direction finds the size or the hole.

## Declared deviations

* **Not Algorithm 3.**  The source runs its algorithm for known `n` once in each direction and finds the
  hole by a missing record.  The protocol here also makes one run in each direction, but it finds the hole
  by a missing partner.  The model fixes no protocol.
* **No use of the engine's messages.**  The view of the engine `Assemble/GrayHole.lean` shows the other
  agents at the node and their messages also with whiteboards.  In the source an agent "cannot sense other
  agents, even on its own node" (Sect. 1.1, p. 3).  The protocol sends no information and does not
  read this part of the view (`act_board_only`), so the result does not depend on this difference.
* **The home is not recognised** by the agents of the engine, while the source's agents recognise it
  (Sect. 1.1, p. 3).  The protocol does without it, so the upper bound is not weaker than the source's.
* Boards and memory are not bounded, as in the source; the row asks only for finite bounds.
-/

namespace MobilityMatters.Survey.GrayHoleExploration.Rows.RingWhiteboardsUnknownUpper

open MobilityMatters.Formalization MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GrayHole
open MobilityMatters.Survey.GrayHoleExploration.Models
open MobilityMatters.Survey.GrayHoleExploration.RingCoords
open MobilityMatters.Survey.GrayHoleExploration.RingUnknownFive

set_option linter.unusedSectionVars false

/-! ## The protocol with boards -/

/-- The memory of agent `i` in round `t` with the number `e` of its state. -/
def mem (i t e : ℕ) : ℕ := Nat.pair i (Nat.pair t e)

/-- The state of agent `j`, if it wrote on the board `b` in the round before `t`. -/
def look (i t : ℕ) (b : List (ℕ × ℕ)) (j : ℕ) : Option Q :=
  if j = i then none else
    (b.find? fun p => decide (p.1 = j ∧ p.2.unpair.1 + 1 = t)).map fun p => dec p.2.unpair.2

/-- The action of agent `i` in round `t`: write in even rounds, read and move in odd rounds. -/
def actB (i t e : ℕ) (b : List (ℕ × ℕ)) : ℕ × Action :=
  if t % 2 = 0 then (mem i (t + 1) e, ⟨none, some (Nat.pair t e), .keep⟩)
  else (mem i (t + 1) (enc (rule (dec e) (look i t b)).1),
    ⟨(rule (dec e) (look i t b)).2, none, .keep⟩)

/-- **The protocol**, the same for every size of the ring. -/
def proto : Proto where
  init i := mem i 0 (enc (if i ≤ 2 then .pre i else .wait i))
  say _ := 0
  act s v := actB s.unpair.1 s.unpair.2.unpair.1 s.unpair.2.unpair.2 v.board

/-- **Boards are the only means of communication**: the action depends only on the memory and on the
board of the node, not on the agents that are there. -/
theorem act_board_only (s : ℕ) (v v' : View) (h : v.board = v'.board) :
    proto.act s v = proto.act s v' := by
  show actB _ _ _ v.board = actB _ _ _ v'.board
  rw [h]

section Run

variable {n D : ℕ} [NeZero n] {E : Env n D 5} {c0 : Config n 5} {H : ℕ}

/-- The number of the state of agent `i` before round `t`. -/
def code (E : Env n D 5) (c0 : Config n 5) (t : ℕ) (i : Fin 5) : ℕ :=
  ((E.run c0 t).state i).unpair.2.unpair.2

/-- What the proof uses about the environment and the first configuration. -/
structure Start (E : Env n D 5) (c0 : Config n 5) (H : ℕ) : Prop where
  hn : 3 ≤ n
  ring : OrientedRing E.G
  noByz : E.B = ∅
  prot : E.P = proto
  mark : E.marking = .whiteboards
  alive0 : ∀ i, c0.alive i = true
  st0 : ∀ i, c0.state i = proto.init i.val
  pos0 : ∀ i, c0.pos i = nd H 0
  board0 : ∀ x, c0.board x = []
  safe : (nd H 0 : Fin n) ≠ E.g

/-- An agent that is up in round `t` is alive in the same configuration `(E.run c0 t)`. The hypothesis `C : Start E c0 H` supplies `C.noByz : E.B = ∅`, and `h` is `E.up t (E.run c0 t) i = true`; the conclusion is `(E.run c0 t).alive i = true`. -/
theorem alive_of_up (C : Start E c0 H) {t : ℕ} {i : Fin 5} (h : E.up t (E.run c0 t) i = true) :
    (E.run c0 t).alive i = true := ((up_iff C.noByz).1 h).1

/-- An agent alive in the next configuration `(E.run c0 (t + 1))` was up in round `t` in `(E.run c0 t)`. The hypothesis `C : Start E c0 H` supplies `C.noByz : E.B = ∅`, and `h` is `(E.run c0 (t + 1)).alive i = true`; the conclusion is `E.up t (E.run c0 t) i = true`. -/
theorem up_of_alive (C : Start E c0 H) {t : ℕ} {i : Fin 5}
    (h : (E.run c0 (t + 1)).alive i = true) : E.up t (E.run c0 t) i = true :=
  ((round_alive C.noByz).1 h).1

/-- The result of agent `i` in round `t` of `(E.run c0 t)` is `actB` applied to the identifier and round decoded from its current state, to `code E c0 t i`, and to the board at its current position `(E.run c0 t).pos i`. The hypotheses are `C : Start E c0 H`, with `C.prot : E.P = proto` and `C.mark : E.marking = .whiteboards` used to unfold `Env.res` to the board case of `actB`. -/
theorem res_eq (C : Start E c0 H) (t : ℕ) (i : Fin 5) : E.res t (E.run c0 t) i =
    actB ((E.run c0 t).state i).unpair.1 ((E.run c0 t).state i).unpair.2.unpair.1 (code E c0 t i)
      ((E.run c0 t).board ((E.run c0 t).pos i)) := by
  unfold Env.res
  rw [C.prot]
  show actB _ _ _ (if E.marking = .whiteboards then _ else _) = _
  rw [ite_eq_left C.mark]
  rfl

/-- An alive agent knows its identifier and the round. -/
theorem state_eq (C : Start E c0 H) : ∀ (t : ℕ) (i : Fin 5), (E.run c0 t).alive i = true →
    (E.run c0 t).state i = mem i.val t (code E c0 t i) := by
  intro t
  induction t with
  | zero =>
    intro i _
    have h : (E.run c0 0).state i = proto.init i.val := C.st0 i
    unfold code
    rw [h]
    simp [proto, mem]
  | succ t ih =>
    intro i h
    have hu := up_of_alive C h
    have h1 := ih i (alive_of_up C hu)
    have h2 : (E.run c0 (t + 1)).state i = _ := round_state C.noByz hu
    unfold code
    rw [h2, res_eq C, h1]
    unfold actB
    split_ifs <;> simp [mem]

/-- In an even round `2 * s`, an agent `i` with `hu : E.up (2 * s) (E.run c0 (2 * s)) i = true` has result `(mem i.val (2 * s + 1) (code E c0 (2 * s) i), ⟨none, some (Nat.pair (2 * s) (code E c0 (2 * s) i)), .keep⟩)`: it stays, keeps its state code, and writes the pair of the round `2 * s` and its current code. The hypothesis `C : Start E c0 H` is used through `res_eq` and `state_eq`. -/
theorem res_even (C : Start E c0 H) {s : ℕ} {i : Fin 5}
    (hu : E.up (2 * s) (E.run c0 (2 * s)) i = true) : E.res (2 * s) (E.run c0 (2 * s)) i =
      (mem i.val (2 * s + 1) (code E c0 (2 * s) i),
        ⟨none, some (Nat.pair (2 * s) (code E c0 (2 * s) i)), .keep⟩) := by
  rw [res_eq C, state_eq C _ _ (alive_of_up C hu)]
  simp [mem, actB]

/-- In an odd round `2 * s + 1`, an agent `i` with `hu : E.up (2 * s + 1) (E.run c0 (2 * s + 1)) i = true` has result given directly by `actB i.val (2 * s + 1) (code E c0 (2 * s + 1) i)` on the board at `(E.run c0 (2 * s + 1)).pos i`. The hypothesis `C : Start E c0 H` is used through `res_eq` and `state_eq`. -/
theorem res_odd (C : Start E c0 H) {s : ℕ} {i : Fin 5}
    (hu : E.up (2 * s + 1) (E.run c0 (2 * s + 1)) i = true) :
    E.res (2 * s + 1) (E.run c0 (2 * s + 1)) i =
      actB i.val (2 * s + 1) (code E c0 (2 * s + 1) i)
        ((E.run c0 (2 * s + 1)).board ((E.run c0 (2 * s + 1)).pos i)) := by
  rw [res_eq C, state_eq C _ _ (alive_of_up C hu)]
  simp [mem]

/-- In an even round an agent stays and keeps its state. -/
theorem stand (C : Start E c0 H) {s : ℕ} {i : Fin 5}
    (hu : E.up (2 * s) (E.run c0 (2 * s)) i = true) :
    (E.run c0 (2 * s + 1)).pos i = (E.run c0 (2 * s)).pos i ∧
      code E c0 (2 * s + 1) i = code E c0 (2 * s) i := by
  constructor
  · refine (round_pos_move C.noByz hu).trans ?_
    rw [res_even C hu]
    rfl
  · have h : (E.run c0 (2 * s + 1)).state i = _ := round_state C.noByz hu
    unfold code at *
    rw [h, res_even C hu]
    simp [mem, code]

/-! ### The boards -/

/-- Membership in `E.entries t c x` is characterised exactly: `p ∈ E.entries t c x` if and only if there is an agent `i` with `E.up t c i = true` and `c.pos i = x`, and a value `m` with `E.writeOf t c i = some m` and `p = (i.val, m)`. The variables `t`, `c`, `x` and `p` are implicit, and no `Start` hypothesis is assumed. -/
theorem mem_entries {t : ℕ} {c : Config n 5} {x : Fin n} {p : ℕ × ℕ} :
    p ∈ E.entries t c x ↔ ∃ i, E.up t c i = true ∧ c.pos i = x ∧
      ∃ m, E.writeOf t c i = some m ∧ p = (i.val, m) := by
  unfold Env.entries
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨i, -, h⟩
    split_ifs at h with hc
    obtain ⟨m, h1, h2⟩ := Option.map_eq_some_iff.1 h
    exact ⟨i, hc.1, hc.2, m, h1, h2.symm⟩
  · rintro ⟨i, h1, h2, m, h3, rfl⟩
    exact ⟨i, List.mem_finRange i, by rw [ite_eq_left ⟨h1, h2⟩, h3]; rfl⟩

/-- In an even round `2 * s`, an agent `i` with `hu : E.up (2 * s) (E.run c0 (2 * s)) i = true` writes `some (Nat.pair (2 * s) (code E c0 (2 * s) i))`. The hypothesis `C : Start E c0 H` is used through `res_even` and `C.noByz : E.B = ∅`. -/
theorem write_even (C : Start E c0 H) {s : ℕ} {i : Fin 5}
    (hu : E.up (2 * s) (E.run c0 (2 * s)) i = true) :
    E.writeOf (2 * s) (E.run c0 (2 * s)) i = some (Nat.pair (2 * s) (code E c0 (2 * s) i)) := by
  unfold Env.writeOf
  rw [ite_eq_right (by simp [C.noByz]), res_even C hu]

/-- An entry carries the round in which it was written. -/
theorem write_stamp (C : Start E c0 H) {t m : ℕ} {i : Fin 5}
    (hu : E.up t (E.run c0 t) i = true) (h : E.writeOf t (E.run c0 t) i = some m) :
    m.unpair.1 = t := by
  unfold Env.writeOf at h
  rw [ite_eq_right (by simp [C.noByz]), res_eq C, state_eq C _ _ (alive_of_up C hu)] at h
  unfold actB at h
  split_ifs at h
  simp only [mem, Nat.unpair_pair, Option.some.injEq] at h
  rw [← h, Nat.unpair_pair]

/-- All entries are older than the round. -/
theorem board_old (C : Start E c0 H) : ∀ (t : ℕ) (x : Fin n) (p : ℕ × ℕ),
    p ∈ (E.run c0 t).board x → p.2.unpair.1 < t := by
  intro t
  induction t with
  | zero =>
    intro x p h
    have h' : p ∈ c0.board x := h
    rw [C.board0] at h'
    simp at h'
  | succ t ih =>
    intro x p h
    have h' : p ∈ E.newBoard t (E.run c0 t) x := h
    unfold Env.newBoard at h'
    rw [ite_eq_left C.mark] at h'
    split_ifs at h'
    · simp at h'
    · rcases List.mem_append.1 h' with h1 | h1
      · exact Nat.lt_succ_of_lt (ih x p h1)
      · obtain ⟨i, hu, -, m, hw, rfl⟩ := mem_entries.1 h1
        exact (write_stamp C hu hw).symm ▸ Nat.lt_succ_self _

/-- The board that an acting agent reads in an odd round still has the entries of the round before. -/
theorem board_kept (C : Start E c0 H) {s : ℕ} {i : Fin 5}
    (hu : E.up (2 * s) (E.run c0 (2 * s)) i = true) :
    (E.run c0 (2 * s + 1)).board ((E.run c0 (2 * s)).pos i) =
      (E.run c0 (2 * s)).board ((E.run c0 (2 * s)).pos i) ++
        E.entries (2 * s) (E.run c0 (2 * s)) ((E.run c0 (2 * s)).pos i) := by
  show E.newBoard (2 * s) (E.run c0 (2 * s)) _ = _
  unfold Env.newBoard
  rw [ite_eq_left C.mark, ite_eq_right]
  exact fun h => ((up_iff C.noByz).1 hu).2 ⟨active_of_erasing h.1, h.2⟩

/-! ### The steps -/

/-- The run of the engine; a step is a round of writing and a round of reading and moving. -/
def sys (E : Env n D 5) (c0 : Config n 5) (hB : E.B = ∅) : Sys n where
  g := E.g
  pos s i := (E.run c0 (2 * s)).pos i
  alive s i := (E.run c0 (2 * s)).alive i = true
  st s i := dec (code E c0 (2 * s) i)
  Up s i := E.up (2 * s + 1) (E.run c0 (2 * s + 1)) i = true
  ActE s := E.active (2 * s + 1) = true
  ActS s := E.active (2 * s) = true ∨ E.active (2 * s + 1) = true
  act_mono := .inr
  up_alive h := ((up_iff hB).1 ((round_alive hB).1 ((up_iff hB).1 h).1).1).1
  up_prev h := ((round_alive hB).1 h).1

/-- **Meetings seen through the board**: the agents with an entry of the last round are the acting agents
at the node. -/
theorem look_eq (C : Start E c0 H) {s : ℕ} {i : Fin 5}
    (hu1 : E.up (2 * s + 1) (E.run c0 (2 * s + 1)) i = true) :
    look i.val (2 * s + 1) ((E.run c0 (2 * s + 1)).board ((E.run c0 (2 * s)).pos i)) =
      (sys E c0 C.noByz).see s i := by
  have hu := up_of_alive C (alive_of_up C hu1)
  have hpi := (stand C hu).1
  rw [board_kept C hu]
  -- an entry of the last round belongs to an acting agent at the node
  have hent : ∀ p, p ∈ (E.run c0 (2 * s)).board ((E.run c0 (2 * s)).pos i) ++
      E.entries (2 * s) (E.run c0 (2 * s)) ((E.run c0 (2 * s)).pos i) →
      p.2.unpair.1 + 1 = 2 * s + 1 → ∃ a : Fin 5,
        E.up (2 * s + 1) (E.run c0 (2 * s + 1)) a = true ∧
        (E.run c0 (2 * s)).pos a = (E.run c0 (2 * s)).pos i ∧
        p = (a.val, Nat.pair (2 * s) (code E c0 (2 * s) a)) := by
    intro p hp ht
    rcases List.mem_append.1 hp with h1 | h1
    · have := board_old C _ _ _ h1
      omega
    · obtain ⟨a, ha, hx, m, hw, rfl⟩ := mem_entries.1 h1
      rw [write_even C ha] at hw
      have hpa := (stand C ha).1
      refine ⟨a, ?_, hx, by rw [Option.some.inj hw]⟩
      have e : (E.run c0 (2 * s + 1)).pos a = (E.run c0 (2 * s + 1)).pos i := by
        rw [hpa, hpi, hx]
      have hal : (E.run c0 (2 * s + 1)).alive a = true := by
        refine (round_alive C.noByz).2 ⟨ha, fun hh => ?_⟩
        exact ((round_alive C.noByz).1 (alive_of_up C hu1)).2 ⟨hh.1, e.symm.trans hh.2⟩
      refine (up_iff C.noByz).2 ⟨hal, fun hh => ?_⟩
      exact ((up_iff C.noByz).1 hu1).2 ⟨hh.1, e.symm.trans hh.2⟩
  funext j
  by_cases h : ∃ a : Fin 5, a.val = j ∧ a ≠ i ∧ (sys E c0 C.noByz).Up s a ∧
      (sys E c0 C.noByz).pos s a = (sys E c0 C.noByz).pos s i
  · obtain ⟨a, rfl, h1, h2, h3⟩ := h
    rw [see_some (E := sys E c0 C.noByz) h1 h2 h3]
    unfold look
    rw [ite_eq_right fun hh => h1 (Fin.ext hh)]
    have ha := up_of_alive C (alive_of_up C h2)
    refine find_some ⟨(a.val, Nat.pair (2 * s) (code E c0 (2 * s) a)),
      List.mem_append.2 (.inr (mem_entries.2 ⟨a, ha, h3, _, write_even C ha, rfl⟩)), by simp⟩
      fun p hp hpa => ?_
    have hpa := of_decide_eq_true hpa
    obtain ⟨b, -, -, rfl⟩ := hent p hp hpa.2
    obtain rfl : b = a := Fin.ext hpa.1
    show dec (Nat.pair (2 * s) (code E c0 (2 * s) b)).unpair.2 = dec (code E c0 (2 * s) b)
    rw [Nat.unpair_pair]
  · rw [see_none (E := sys E c0 C.noByz) fun a h1 h2 h3 h4 => h ⟨a, h1, h2, h3, h4⟩]
    unfold look
    split_ifs with hj
    · rfl
    · refine find_none fun p hp hpa => ?_
      have hpa := of_decide_eq_true hpa
      obtain ⟨b, h1, h2, rfl⟩ := hent p hp hpa.2
      exact h ⟨b, hpa.1, fun hh => hj (by rw [← hpa.1, hh]), h1, h2⟩

/-- The state of agent `i` at step `s` in the abstract system `sys E c0 hB` is `dec (code E c0 (2 * s) i)`, where `hB : E.B = ∅`. This is the definition of `sys.st`, so the equality holds definitionally. -/
theorem sys_st (hB : E.B = ∅) (s : ℕ) (i : Fin 5) :
    (sys E c0 hB).st s i = dec (code E c0 (2 * s) i) := rfl

/-- One step of an acting agent. -/
theorem step (C : Start E c0 H) {s : ℕ} {i : Fin 5} {q q' : Q} {a : Option ℕ} {z z' : ℕ}
    (h : At (sys E c0 C.noByz) H s i q z) (hu : (sys E c0 C.noByz).Up s i)
    (hrl : rule q ((sys E c0 C.noByz).see s i) = (q', a)) (hz : Leads a z z') :
    At (sys E c0 C.noByz) H (s + 1) i q' z' ∨ (¬ (sys E c0 C.noByz).Up (s + 1) i ∧
      (sys E c0 C.noByz).ActE s ∧ G (sys E c0 C.noByz) H z') := by
  have h0 := up_of_alive C (alive_of_up C hu)
  obtain ⟨hp, hc⟩ := stand C h0
  have h2 : dec (code E c0 (2 * s) i) = q := h.2.1
  have h3 : (E.run c0 (2 * s)).pos i = nd H z := h.2.2
  have hres : E.res (2 * s + 1) (E.run c0 (2 * s + 1)) i =
      (mem i.val (2 * s + 1 + 1) (enc q'), ⟨a, none, .keep⟩) := by
    rw [res_odd C hu, hp, hc]
    unfold actB
    rw [ite_eq_right (by omega), look_eq C hu, h2, hrl]
  have hp' : (E.run c0 (2 * s + 1 + 1)).pos i = nd H z' := by
    refine (round_pos_move C.noByz hu).trans ?_
    rw [hres, hp, h3]
    exact leads_move C.ring hz _
  have hs : dec (code E c0 (2 * s + 1 + 1) i) = q' := by
    unfold code
    rw [show (E.run c0 (2 * s + 1 + 1)).state i = _ from round_state C.noByz hu, hres]
    simp only [mem, Nat.unpair_pair]
    exact dec_enc q'
  by_cases hal : (E.run c0 (2 * s + 1 + 1)).alive i = true
  · have key : ∀ t, t = 2 * s + 1 + 1 → (E.run c0 t).alive i = true ∧
        dec (code E c0 t i) = q' ∧ (E.run c0 t).pos i = nd H z' := by
      rintro _ rfl
      exact ⟨hal, hs, hp'⟩
    have h4 := key (2 * (s + 1)) (by omega)
    exact .inl ⟨h4.1, (sys_st _ _ _).trans h4.2.1, h4.2.2⟩
  · refine .inr ⟨fun hh => hal ((sys E c0 C.noByz).up_alive hh), ?_⟩
    by_contra hc
    exact hal ((round_alive C.noByz).2 ⟨hu, fun hh => hc ⟨hh.1, hp'.symm.trans hh.2⟩⟩)

/-- The run follows the rule of the shared protocol. -/
theorem ctx (C : Start E c0 H) : Ctx (sys E c0 C.noByz) H where
  hn := C.hn
  start i := by
    refine ⟨C.alive0 i, ?_, C.pos0 i⟩
    show dec (c0.state i).unpair.2.unpair.2 = _
    rw [C.st0 i]
    simp only [proto, mem, Nat.unpair_pair]
    exact dec_enc _
  safe := C.safe
  up_or {s i} h := by
    have h : (E.run c0 (2 * s)).alive i = true := h
    by_cases h1 : E.up (2 * s + 1) (E.run c0 (2 * s + 1)) i = true
    · exact .inl h1
    · refine .inr ⟨h1, ?_⟩
      show (E.active (2 * s) = true ∨ E.active (2 * s + 1) = true) ∧
        (E.run c0 (2 * s)).pos i = E.g
      by_cases h0 : E.up (2 * s) (E.run c0 (2 * s)) i = true
      · have hp := (stand C h0).1
        by_cases ha : (E.run c0 (2 * s + 1)).alive i = true
        · by_contra hc
          exact h1 ((up_iff C.noByz).2 ⟨ha, fun hh => hc ⟨.inr hh.1, hp.symm.trans hh.2⟩⟩)
        · by_contra hc
          exact ha ((round_alive C.noByz).2 ⟨h0, fun hh => hc ⟨.inl hh.1, hp.symm.trans hh.2⟩⟩)
      · by_contra hc
        exact h0 ((up_iff C.noByz).2 ⟨h, fun hh => hc ⟨.inl hh.1, hh.2⟩⟩)
  not_act {s i} h hp ha := by
    have h0 := up_of_alive C (alive_of_up C h)
    rcases ha with ha | ha
    · exact ((up_iff C.noByz).1 h0).2 ⟨ha, hp⟩
    · exact ((up_iff C.noByz).1 h).2 ⟨ha, (stand C h0).1.trans hp⟩
  not_act_prev h hp ha := ((round_alive C.noByz).1 h).2 ⟨ha, hp⟩
  step := step C

end Run

/-! ## The row -/

/-- The protocol solves every instance with five agents at one home. -/
theorem solves {axes : GHAxes} (hT : axes.topology = .ring) (hf : axes.faults = .none)
    (hi : axes.initial = .rooted) (htg : axes.target = none) (hm : axes.marking = .whiteboards)
    (w : GHInst) (hw : Fits axes w) (hk : w.k = 5) : SolvesW axes proto w := by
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
  have C : Start (E := ⟨G, g, axes.hole, axes.marking, proto, B, adv, ha⟩)
      (c0 := initConfig axes.marking axes.pebbles proto h start) (H := h.val) :=
    { hn := hn
      ring := hring
      noByz := hB0
      prot := rfl
      mark := hm
      alive0 := fun _ => rfl
      st0 := fun _ => rfl
      pos0 := fun i => (hst i).trans h00.symm
      board0 := fun _ => rfl
      safe := by rw [h00]; exact Ne.symm hgh }
  show GoalMet axes.target G g h _
  rw [htg]
  intro y hy T
  obtain ⟨t, ht, i, h1, h2⟩ := explores (ctx C) y (reach_ne hy (Ne.symm hgh)) T
  exact ⟨2 * t, by omega, i, by simp [hB0], h1, h2⟩

/-- **[Bhattacharya2026GrayHole] Corollary 1 with `f = 0`**: five agents with whiteboards explore every
ring of unknown size. -/
theorem ring_whiteboards_unknown_five :
    Claims.gray_hole_exploration.obligation_Bhattacharya2026GrayHole_ring_whiteboards_unknown_0_at_model :=
  ⟨(⟨0, 5, 0, proto⟩ : GHAlgo), fun _ => le_rfl, trivial, trivial, trivial,
    ⟨⟨inst5, ring_oriented (n := 3) le_rfl, fun _ => rfl, fun _ _ => rfl⟩,
      ⟨rfl, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩⟩,
    fun w hadm => solves (axes := axes_ring_whiteboards_unknown) rfl rfl rfl rfl rfl w.1 w.2 hadm.1⟩

end MobilityMatters.Survey.GrayHoleExploration.Rows.RingWhiteboardsUnknownUpper
