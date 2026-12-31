module

public import MobilityMatters.Formalization.Bound.GrayHoleExploration.RingF2f
public import MobilityMatters.Survey.GrayHoleExploration.RingCoords
public import MobilityMatters.Survey.GrayHoleExploration.RingTour
public import MobilityMatters.Survey.GrayHoleExploration.RingUpperTour
public import Mathlib.Data.Nat.Pairing

@[expose] public section

/-!
# Three agents that talk only when they meet explore a ring of known size (hub task #6263)

One protocol for three agents at one home, without marks on the nodes, explores every oriented ring
of known size `n ≥ 3` with a Byzantine black hole perpetually, with `O(log n)` bits per agent.

## Table: source → Lean name → status

| Source | Lean name | Status |
|---|---|---|
| [Bhattacharya2026GrayHole] Thm 5 (three agents, `n ≥ 4`) and Prop. 2 (two agents, `n = 3`): three agents for every `n ≥ 3` | `ring_f2f_three` | PROVED (the row) |
| [Bhattacharya2025Perpetual] Remark 9 p. 10: four agents | `ring_f2f_four` | PROVED (the row; by the protocol with three agents) |
| [Goswami2025Perpetual] Thm 9 p. 9: five agents, `O(log n)` bits | `ring_f2f_five` | PROVED (the row; by the protocol with three agents) |
| the protocol, its correctness, its memory | `proto`, `explores`, `stateBound` | DEFINED, PROVED, PROVED |
| one round of a run, and the tour | `RingUpperTour.step`, `RingUpperTour.tour_io` | PROVED (shared, not in this file; hub task #6478) |
| necessity of three agents ([Bhattacharya2026GrayHole] Thm 4) | `RingTwoAgents.ring_f2f_lb_bhattacharya` | not in this file (hub task #6256) |

## The protocol

All agents know `n`, their identifier and the round number.  The home is node `0`.

1. **Small rings.**  If `n ≤ 4`, agent `i` goes back and forth on the nodes other than `i + 1`.  One of
   the three agents avoids the hole.
2. **Chain** (`n ≥ 5`, Figure 5 of the source).  A period `P` has seven steps of `n` rounds; the agents
   move only in the last round of a step.  With `p = P - 2`, agents 0, 1, 2 stand on
   `(p, p, p+2)`, `(p+1, p, p+2)`, `(p+1, p-1, p+2)`, `(p+2, p-1, p+2)`, `(p+2, p, p+2)`, `(p+2, p, p+3)`,
   `(p+1, p, p+3)`, and then the next period starts.  In the first three periods the negative nodes are
   replaced by the home.
3. **Agent 0 misses agent 2.**  Then agent 0 stands on the hole, leaves it and knows it.
4. **Agent 2 misses agent 0.**  Agent 2 walks clockwise to the place of agent 1.  If agent 1 is there,
   the hole is `p + 1`, otherwise it is `p`.
5. **Agent 0 misses agent 1.**  The hole is `p - 2` or `p - 1`.  Agent 0 walks to agent 2, and each of the
   two avoids one candidate.
6. **Agent 1 misses agent 0.**  The hole is `p` or `p + 1`.  Agent 1 walks counterclockwise to the place of
   agent 2.  If agent 2 is there, each of the two avoids one candidate; otherwise the hole is `p + 1`.
7. **Tour.**  An agent that avoids a node goes back and forth on the other `n - 1` nodes.

## Declared deviations

* The schedule is that of Algorithm 4 of [Bhattacharya2026GrayHole], but the start-up is the chain itself
  with negative nodes replaced by the home (the source has four separate steps), and an agent that
  knows the hole starts its tour at once, without a warning walk: one agent with the right tour is enough.
  The agents need no messages, only the identifiers of the agents at their node.
* For `n = 3` the row allows three agents, so the third agent of the small case is not needed there.
* The memory `bits` counts the state of an agent; `4 log2 n + 12` bits suffice.
* The rows with four and five agents bound the number of agents from above; the protocol has three.
-/

namespace MobilityMatters.Survey.GrayHoleExploration.Rows.RingF2fUpper

open MobilityMatters.Formalization MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GrayHole
open MobilityMatters.Survey.GrayHoleExploration.Models
open MobilityMatters.Survey.GrayHoleExploration.RingCoords
open MobilityMatters.Survey.GrayHoleExploration.RingTour
open MobilityMatters.Survey.GrayHoleExploration.RingUpperTour

set_option linter.unusedSectionVars false

/-! ## The protocol -/

/-- The states of the agents: agent `i` in round `r` of step `j` of period `P` of the chain; the walk of
kind `k` with `d` moves left; the tour. -/
inductive Q where
  | quiet (i j P r : ℕ)
  | warn (k P d : ℕ)
  | tour (m : ℕ)

/-- The state as a number. -/
def enc : Q → ℕ
  | .quiet i j P r => 3 * Nat.pair (Nat.pair i j) (Nat.pair P r)
  | .warn k P d => 3 * Nat.pair k (Nat.pair P d) + 1
  | .tour m => 3 * m + 2

/-- The state of a number. -/
def dec (s : ℕ) : Q :=
  if s % 3 = 0 then .quiet (s / 3).unpair.1.unpair.1 (s / 3).unpair.1.unpair.2
    (s / 3).unpair.2.unpair.1 (s / 3).unpair.2.unpair.2 else
  if s % 3 = 1 then .warn (s / 3).unpair.1 (s / 3).unpair.2.unpair.1 (s / 3).unpair.2.unpair.2 else
  .tour (s / 3)

/-- Decoding an encoded state returns the original state: dec is a left inverse of enc for every q : Q. -/
theorem dec_enc (q : Q) : dec (enc q) = q := by
  have key : ∀ c j : ℕ, j < 3 → (3 * c + j) % 3 = j ∧ (3 * c + j) / 3 = c := by
    intro c j hj
    constructor <;> omega
  rcases q with ⟨i, j, P, r⟩ | ⟨k, P, d⟩ | m
  · have := key (Nat.pair (Nat.pair i j) (Nat.pair P r)) 0 (by omega)
    simp only [Nat.add_zero] at this
    simp [enc, dec, this.1, Nat.unpair_pair]
  · have := key (Nat.pair k (Nat.pair P d)) 1 (by omega)
    simp [enc, dec, this.1, this.2, Nat.unpair_pair]
  · have := key m 2 (by omega)
    simp [enc, dec, this.1, this.2]

/-- The node of agent `i` in step `j` of period `P`; negative nodes are replaced by the home `0`. -/
def row (i j P : ℕ) : ℕ :=
  if i = 0 then (if j = 0 then P - 2 else if j ≤ 2 then P - 1 else if j ≤ 5 then P else P - 1)
  else if i = 1 then (if j ≤ 1 then P - 2 else if j ≤ 3 then P - 3 else P - 2)
  else (if j ≤ 4 then P else P + 1)

/-- The node of agent `i` in the step after step `j` of period `P`. -/
def nrow (i j P : ℕ) : ℕ := if j = 6 then row i 0 (P + 1) else row i (j + 1) P

/-- The period after `P`; the periods `P` and `P + n` have the same nodes. -/
def nextP (n P : ℕ) : ℕ := if P = n + 3 then 4 else P + 1

/-- The move from the node `a` to the node `b`, equal or adjacent. -/
def qmove (a b : ℕ) : Option ℕ := if a < b then some 0 else if b < a then some 1 else none

/-- One round of the chain. -/
def adv (n i j P r : ℕ) : Q × Action :=
  if r + 1 < n then (.quiet i j P (r + 1), stay)
  else (if j = 6 then .quiet i 0 (nextP n P) 0 else .quiet i (j + 1) P 0,
    ⟨qmove (row i j P) (nrow i j P), none, .keep⟩)

/-- The identifiers of the other agents at the node. -/
def ids (v : View) : List ℕ := v.mates.map Prod.fst

/-- The rule of the protocol. -/
def rule (n : ℕ) : Q → View → Q × Action
  | .quiet i j P r, v =>
    if i = 0 ∧ j = 0 ∧ r = 0 ∧ 1 ∉ ids v then (.warn 0 P 1, go 0)
    else if i = 1 ∧ j = 0 ∧ r = 0 ∧ 0 ∉ ids v then (.warn 1 P (n - 3), go 1)
    else if i = 0 ∧ j = 3 ∧ r = 0 ∧ 2 ∉ ids v then (.tour (n - 2), go 0)
    else if i = 2 ∧ j = 3 ∧ r = 0 ∧ 0 ∉ ids v then (.warn 2 P (n + (P - 3) - P - 1), go 0)
    else if i = 2 ∧ j = 0 ∧ 1 ≤ P ∧ 0 ∈ ids v then (.tour (n - 4), stay)
    else if i = 2 ∧ j = 0 ∧ 1 ≤ P ∧ 1 ∈ ids v then (.tour (n - 2), stay)
    else adv n i j P r
  | .warn k P d, v =>
    if 0 < d then (.warn k P (d - 1), if k = 1 then go 1 else go 0)
    else if k = 0 then (.tour (n - 5), stay)
    else if k = 1 then (.tour (if 2 ∈ ids v then n - 3 else n - 2), stay)
    else (.tour (if 1 ∈ ids v then P - (P - 3) - 2 else 0), stay)
  | .tour m, _ => (.tour ((m + 1) % (2 * (n - 2))), if m < n - 2 then go 1 else go 0)

/-- **The protocol** for the ring of size `n`.  The agents send no information besides their
identifiers. -/
def proto (n : ℕ) : Proto where
  init i := enc (if n ≤ 4 then .tour i else .quiet i 0 0 0)
  say _ := 0
  act s v := (enc (rule n (dec s) v).1, (rule n (dec s) v).2)

/-! ## Memory -/

/-- The counters of a state are at most `2n`. -/
def Good (n : ℕ) : Q → Prop
  | .quiet i j P r => i ≤ 2 ∧ j ≤ 6 ∧ P ≤ n + 3 ∧ r ≤ n
  | .warn k P d => k ≤ 2 ∧ P ≤ n + 3 ∧ d ≤ n
  | .tour m => m ≤ 2 * n

/-- The rule preserves bounded counters: if 3 <= n and q is Good n, then the next state (rule n q v).1 is Good n, whatever the view v is. -/
theorem good_rule {n : ℕ} (hn : 3 ≤ n) (q : Q) (v : View) (h : Good n q) :
    Good n (rule n q v).1 := by
  cases q with
  | quiet i j P r =>
    obtain ⟨h1, h2, h3, h4⟩ : i ≤ 2 ∧ j ≤ 6 ∧ P ≤ n + 3 ∧ r ≤ n := h
    simp only [rule, adv, nextP]
    split_ifs <;> simp only [Good] <;> omega
  | warn k P d =>
    obtain ⟨h1, h2, h3⟩ : k ≤ 2 ∧ P ≤ n + 3 ∧ d ≤ n := h
    simp only [rule]
    split_ifs <;> simp only [Good] <;> omega
  | tour m =>
    have := Nat.mod_lt (m + 1) (show 0 < 2 * (n - 2) by omega)
    show (m + 1) % (2 * (n - 2)) ≤ 2 * n
    omega

/-- The Cantor pairing of two numbers below s is below s * s. -/
theorem pair_lt_sq {a b s : ℕ} (ha : a < s) (hb : b < s) : Nat.pair a b < s * s := by
  have h1 := Nat.pair_lt_max_add_one_sq a b
  have h3 : (max a b + 1) ^ 2 ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
  rw [← pow_two]
  omega

/-- An encoded bounded state is small: if 3 <= n and q is Good n, then enc q < 256 * ((n * n) * (n * n)). -/
theorem enc_lt {n : ℕ} (hn : 3 ≤ n) (q : Q) (h : Good n q) :
    enc q < 256 * ((n * n) * (n * n)) := by
  have h9 : 3 * n ≤ n * n := Nat.mul_le_mul_right n hn
  have hs : (3 * n) * (3 * n) = 9 * (n * n) := by ring
  have hs' : (9 * (n * n)) * (9 * (n * n)) = 81 * ((n * n) * (n * n)) := by ring
  have h1 : n * n ≤ (n * n) * (n * n) := Nat.le_mul_of_pos_left _ (by omega)
  rcases q with ⟨i, j, P, r⟩ | ⟨k, P, d⟩ | m <;> simp only [Good, enc] at h ⊢
  · have a1 := pair_lt_sq (a := i) (b := j) (s := 3 * n) (by omega) (by omega)
    have a2 := pair_lt_sq (a := P) (b := r) (s := 3 * n) (by omega) (by omega)
    rw [hs] at a1 a2
    have a3 := pair_lt_sq a1 a2
    omega
  · have a2 := pair_lt_sq (a := P) (b := d) (s := 3 * n) (by omega) (by omega)
    rw [hs] at a2
    have a3 := pair_lt_sq (a := k) (s := 9 * (n * n)) (by omega) a2
    omega
  · omega

/-- The protocol acts by the rule on the coded states. -/
theorem acts (n : ℕ) : Acts enc (rule n) (proto n) := fun q v => by
  simp only [proto, dec_enc]

/-- The states `tour m` of the rule go back and forth on `n - 1` nodes. -/
theorem tour_rule (n : ℕ) : Tours n (rule n) Q.tour := fun _ _ => rfl

/-- `4 log2 n + 12` bits bound every state. -/
theorem stateBound (axes : GHAxes) (w : GHInst) (hn : 3 ≤ w.n) (hk : w.k = 3) :
    StateBound axes (proto w.n) w (4 * Nat.log2 w.n + 12) := by
  intro ha B adv _ t i _
  obtain ⟨q, hq, hg⟩ := state_run (E := envOf axes w (proto w.n) B adv ha) (acts w.n)
    (c0 := initConfig axes.marking axes.pebbles (proto w.n) w.h w.start)
    (P := Good w.n) (good_rule hn)
    (i := i) ⟨_, rfl, by
      have := i.isLt
      split_ifs <;> simp only [Good] <;> omega⟩ t
  have h1 := enc_lt hn q hg
  have h2 : w.n < 2 ^ (Nat.log2 w.n + 1) := Nat.lt_log2_self
  have h3 : 2 ^ (4 * Nat.log2 w.n + 12) =
      256 * ((2 ^ (Nat.log2 w.n + 1) * 2 ^ (Nat.log2 w.n + 1)) *
        (2 ^ (Nat.log2 w.n + 1) * 2 ^ (Nat.log2 w.n + 1))) := by
    rw [← pow_add, ← pow_add, show 4 * Nat.log2 w.n + 12 =
      8 + (Nat.log2 w.n + 1 + (Nat.log2 w.n + 1) + (Nat.log2 w.n + 1 + (Nat.log2 w.n + 1)))
      by omega, pow_add 2 8]
    norm_num
  have h4 := Nat.mul_le_mul h2.le h2.le
  have h5 := Nat.mul_le_mul h4 h4
  show ((envOf axes w (proto w.n) B adv ha).run _ t).state i < _
  rw [hq, h3]
  omega

/-- The memory is at least one bit when the team has at least two agents. -/
theorem one_le_bits (axes : GHAxes) (w : GHInst) (hn : 3 ≤ w.n) (hk : w.k = 3) :
    1 ≤ bitsOf axes (proto w.n) w := by
  classical
  have hex : ∃ b, StateBound axes (proto w.n) w b := ⟨_, stateBound axes w hn hk⟩
  unfold bitsOf
  rw [dite_eq_left hex]
  by_contra hlt
  have h0 : Nat.find hex = 0 := by omega
  have hs := Nat.find_spec hex
  rw [h0] at hs
  have h1 := hs holeIdle ∅ advIdle (by simp) 0 ⟨1, by omega⟩ (by simp)
  have h2 : enc (if w.n ≤ 4 then .tour 1 else .quiet 1 0 0 0) < 2 ^ 0 := h1
  split_ifs at h2
  · simp [enc] at h2
  · have h3 : 3 * Nat.pair (Nat.pair 1 0) (Nat.pair 0 0) < 1 := h2
    have h4 : Nat.pair (Nat.pair 1 0) (Nat.pair 0 0) = 6 := by decide
    omega

/-! ## Runs of the protocol -/

/-- A run of the protocol from the home `nd H 0`. -/
structure Ctx {n D : ℕ} [NeZero n] (E : Env n D 3) (c0 : Config n 3) (H : ℕ) : Prop where
  hn : 3 ≤ n
  ring : OrientedRing E.G
  noByz : E.B = ∅
  prot : E.P = proto n
  alive0 : ∀ i, c0.alive i = true
  st0 : ∀ i, c0.state i = enc (if n ≤ 4 then .tour i.val else .quiet i.val 0 0 0)
  pos0 : ∀ i, c0.pos i = nd H 0
  safe : (nd H 0 : Fin n) ≠ E.g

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

/-- For a context `C` and a pair `p`, membership of `p` in the mates of agent `i` at time `t` holds exactly when there is another agent `j`, with `j ≠ i`, that is up at time `t`, is at the same position as `i`, and `p = (j.val, 0)`. -/
theorem mem_mates_iff (C : Ctx E c0 H) {t : ℕ} {i : Fin 3} {p : ℕ × ℕ} :
    p ∈ (V E c0 t i).mates ↔ ∃ j, j ≠ i ∧ Up E c0 t j ∧
      (E.run c0 t).pos j = (E.run c0 t).pos i ∧ p = (j.val, 0) := by
  have h := mates_iff C.prog (c0 := c0) (t := t) (i := i) (p := p)
  rw [C.prot] at h
  exact h

/-- For a context `C`, an agent `j` different from `i` has `j.val` among the identifiers `ids (V E c0 t i)` of agent `i` at time `t` exactly when `j` is up at time `t` and is at the same position as `i`. -/
theorem mem_ids (C : Ctx E c0 H) {t : ℕ} {i : Fin 3} (j : Fin 3) (hji : j ≠ i) :
    j.val ∈ ids (V E c0 t i) ↔ Up E c0 t j ∧ (E.run c0 t).pos j = (E.run c0 t).pos i := by
  constructor
  · intro hm
    obtain ⟨p, hp, hj⟩ := List.mem_map.1 hm
    obtain ⟨j', -, h2, h3, rfl⟩ := (mem_mates_iff C).1 hp
    have : j' = j := Fin.ext hj
    subst this
    exact ⟨h2, h3⟩
  · rintro ⟨h1, h2⟩
    exact ids_mem C.prog hji h1 h2

/-! ### Coordinates -/

/-- If `a ≠ b` and each of `a` and `b` lies within `n` of the other, then the ring nodes `nd H a` and `nd H b` are different. -/
theorem nd_ne {a b : ℕ} (h : a ≠ b) (h1 : a < b + n) (h2 : b < a + n) :
    (nd H a : Fin n) ≠ nd H b := by
  intro he
  rcases Nat.le_total a b with hab | hab
  · exact h (nd_inj he hab h2)
  · exact h (nd_inj he.symm hab h1).symm

/-- If the hole `E.g` is `nd H γ` and `z` differs from `γ` while lying within `n` of `γ` in both directions, then `nd H z` is not the hole. -/
theorem safe_of {γ z : ℕ} (hg : nd H γ = E.g) (h : z ≠ γ) (h1 : z < γ + n) (h2 : γ < z + n) :
    (nd H z : Fin n) ≠ E.g := by
  rw [← hg]
  exact nd_ne h h1 h2

/-- The move between equal or adjacent nodes. -/
theorem qmove_to (C : Ctx E c0 H) {a b : ℕ} (h1 : a ≤ b + 1) (h2 : b ≤ a + 1) (e : Option ℕ) :
    (moveTo E.G (nd H a) e (qmove a b)).1 = nd H b := by
  unfold qmove
  split_ifs with h3 h4
  · obtain rfl : b = a + 1 := by omega
    exact move_fwd C.ring _ _ _
  · obtain rfl : a = b + 1 := by omega
    exact move_bwd C.ring _ _ _
  · obtain rfl : a = b := by omega
    rfl

/-- The scheduled node `row i j P` and the next scheduled node `nrow i j P` differ by at most one: each is at most one more than the other. -/
theorem row_near (i j P : ℕ) : row i j P ≤ nrow i j P + 1 ∧ nrow i j P ≤ row i j P + 1 := by
  unfold nrow row
  constructor <;> split_ifs <;> first | omega | contradiction

/-- One round of the chain keeps an agent on its schedule. -/
theorem adv_move (C : Ctx E c0 H) (i j P r : ℕ) (e : Option ℕ) :
    (moveTo E.G (nd H (row i j P)) e (adv n i j P r).2.move).1 =
      nd H (if r + 1 < n then row i j P else nrow i j P) := by
  unfold adv
  split_ifs
  · rfl
  · exact qmove_to C (row_near i j P).1 (row_near i j P).2 e
  · exact qmove_to C (row_near i j P).1 (row_near i j P).2 e

/-- An agent that waits in its step. -/
theorem hold (C : Ctx E c0 H) {t j P r z : ℕ} {i : Fin 3}
    (h : At E c0 H t i (.quiet i.val j P r) z) (hs : (nd H z : Fin n) ≠ E.g) (hr : r + 1 < n)
    (hru : rule n (.quiet i.val j P r) (V E c0 t i) = adv n i.val j P r) :
    At E c0 H (t + 1) i (.quiet i.val j P (r + 1)) z := by
  refine step_at C.prog h hs hs (a := stay) ?_ rfl
  rw [hru]
  unfold adv
  rw [ite_eq_left hr]

/-! ### Case 5: agent 0 misses agent 1 -/

/-- In a context `C` with `5 ≤ n`, if the hole is `nd H γ` with `1 ≤ γ` and `γ = P - 4` or `γ = P - 3`, agent `0` is up at time `t` in state `quiet 0 0 P 0` at node `P - 2` while agent `1` is not up and agent `2` is at node `P` in state `quiet 2 0 P 0`, then the run explores. -/
theorem miss01 (C : Ctx E c0 H) (h5 : 5 ≤ n) {t P γ : ℕ} (hg : nd H γ = E.g) (hγ : 1 ≤ γ)
    (hc : γ = P - 4 ∨ γ = P - 3) (u0 : Up E c0 t 0) (u1 : ¬ Up E c0 t 1)
    (s0 : St E c0 H t 0 (.quiet 0 0 P 0) (P - 2)) (a2 : At E c0 H t 2 (.quiet 2 0 P 0) P) :
    Explored E c0 := by
  have hP : 4 ≤ P := by omega
  have sP : (nd H P : Fin n) ≠ E.g := safe_of hg (by omega) (by omega) (by omega)
  have sP1 : (nd H (P - 1) : Fin n) ≠ E.g := safe_of hg (by omega) (by omega) (by omega)
  have n1 : ∀ s, t ≤ s → ¬ Up E c0 s 1 := fun s hs => not_up_mono u1 hs
  have m0 : (1 : ℕ) ∉ ids (V E c0 t 0) := fun h => u1 ((mem_ids C 1 (by decide)).1 h).1
  -- first move
  have x1 : At E c0 H (t + 1) 0 (.warn 0 P 1) (P - 1) := by
    have h := step C.prog (q' := .warn 0 P 1) (a := go 0) (z' := P - 1) u0 s0
      (by simp [rule, m0]) (by
      have := move_fwd C.ring H (P - 2) ((E.run c0 t).entry 0)
      rwa [show P - 2 + 1 = P - 1 by omega] at this)
    exact ⟨alive_succ C.prog u0 (by rw [h.2]; exact sP1), h⟩
  have y1 : At E c0 H (t + 1) 2 (.quiet 2 0 P 1) P := by
    refine hold C (i := 2) a2 sP (by omega) ?_
    have k0 : (0 : ℕ) ∉ ids (V E c0 t 2) := fun h => by
      have := ((mem_ids C 0 (by decide)).1 h).2
      rw [s0.2, a2.2.2] at this
      exact nd_ne (by omega) (by omega) (by omega) this
    have k1 : (1 : ℕ) ∉ ids (V E c0 t 2) := fun h => u1 ((mem_ids C 1 (by decide)).1 h).1
    simp [rule, k0, k1]
  have x2 : At E c0 H (t + 1 + 1) 0 (.warn 0 P 0) P :=
    step_at C.prog (a := go 0) x1 sP1 sP (by simp [rule]) (by
      have := move_fwd C.ring H (P - 1) ((E.run c0 (t + 1)).entry 0)
      rwa [show P - 1 + 1 = P by omega] at this)
  have y2 : At E c0 H (t + 1 + 1) 2 (.quiet 2 0 P 2) P := by
    refine hold C (i := 2) y1 sP (by omega) ?_
    have k0 : (0 : ℕ) ∉ ids (V E c0 (t + 1) 2) := fun h => by
      have := ((mem_ids C 0 (by decide)).1 h).2
      rw [x1.2.2, y1.2.2] at this
      exact nd_ne (by omega) (by omega) (by omega) this
    have k1 : (1 : ℕ) ∉ ids (V E c0 (t + 1) 2) := fun h =>
      n1 _ (by omega) ((mem_ids C 1 (by decide)).1 h).1
    simp [rule, k0, k1]
  rcases hc with hc | hc
  · have x3 : At E c0 H (t + 1 + 1 + 1) 0 (.tour (n - 5)) P :=
      step_at C.prog (a := stay) x2 sP sP (by simp [rule]) rfl
    refine tour_io C.prog (tour_rule n) hg (by omega) x3 ?_
    congr 1
    unfold tz
    split_ifs <;> omega
  · have k0 : (0 : ℕ) ∈ ids (V E c0 (t + 1 + 1) 2) :=
      (mem_ids C 0 (by decide)).2 ⟨x2.up sP, by rw [x2.2.2, y2.2.2]⟩
    have y3 : At E c0 H (t + 1 + 1 + 1) 2 (.tour (n - 4)) P :=
      step_at C.prog (a := stay) y2 sP sP (by simp [rule, k0, show 1 ≤ P by omega]) rfl
    refine tour_io C.prog (tour_rule n) hg (by omega) y3 ?_
    congr 1
    unfold tz
    split_ifs <;> omega

/-! ### Case 6: agent 1 misses agent 0 -/

/-- In a context `C` with `5 ≤ n`, if the hole is `nd H γ` with `1 ≤ γ` and `γ = P - 2` or `γ = P - 1`, agent `1` is up at time `t` in state `quiet 1 0 P 0` at node `P - 2` while agent `0` is not up, and agent `2` is either at node `P` in state `quiet 2 0 P 0` or is not up with `γ = P - 1`, then the run explores. -/
theorem miss10 (C : Ctx E c0 H) (h5 : 5 ≤ n) {t P γ : ℕ} (hg : nd H γ = E.g) (hγ : 1 ≤ γ)
    (hc : γ = P - 2 ∨ γ = P - 1) (u1 : Up E c0 t 1) (u0 : ¬ Up E c0 t 0)
    (s1 : St E c0 H t 1 (.quiet 1 0 P 0) (P - 2))
    (a2 : At E c0 H t 2 (.quiet 2 0 P 0) P ∨ (¬ Up E c0 t 2 ∧ γ = P - 1)) :
    Explored E c0 := by
  have hP : 2 ≤ P := by omega
  have sP : (nd H P : Fin n) ≠ E.g := safe_of hg (by omega) (by omega) (by omega)
  have n0 : ∀ s, t ≤ s → ¬ Up E c0 s 0 := fun s hs => not_up_mono u0 hs
  have m1 : (0 : ℕ) ∉ ids (V E c0 t 1) := fun h => u0 ((mem_ids C 0 (by decide)).1 h).1
  have walk : ∀ k, k + 1 ≤ n - 2 →
      At E c0 H (t + (k + 1)) 1 (.warn 1 P (n - 2 - (k + 1))) (P - 2 + n - (k + 1)) ∧
      (At E c0 H (t + (k + 1)) 2 (.quiet 2 0 P (k + 1)) P ∨
        (¬ Up E c0 (t + (k + 1)) 2 ∧ γ = P - 1)) := by
    intro k
    induction k with
    | zero =>
      intro _
      constructor
      · have h := step C.prog (q' := .warn 1 P (n - 3)) (a := go 1) (z' := P - 2 + n - 1) u1
          (st_congr s1 (nd_add_n H (P - 2)).symm) (by simp [rule, m1]) (by
            have := move_bwd C.ring H (P - 2 + n - 1) ((E.run c0 t).entry 1)
            rwa [show P - 2 + n - 1 + 1 = P - 2 + n by omega] at this)
        rw [show n - 2 - (0 + 1) = n - 3 by omega]
        exact ⟨alive_succ C.prog u1 (by
          rw [h.2]; exact safe_of hg (by omega) (by omega) (by omega)), h⟩
      · rcases a2 with a2 | ⟨a2, e⟩
        · refine .inl (hold C (i := 2) a2 sP (by omega) ?_)
          have k1 : (1 : ℕ) ∉ ids (V E c0 t 2) := fun h => by
            have := ((mem_ids C 1 (by decide)).1 h).2
            rw [s1.2, a2.2.2] at this
            exact nd_ne (by omega) (by omega) (by omega) this
          have k0 : (0 : ℕ) ∉ ids (V E c0 t 2) := fun h => u0 ((mem_ids C 0 (by decide)).1 h).1
          simp [rule, k0, k1]
        · exact .inr ⟨not_up_mono a2 (by omega), e⟩
    | succ k ih =>
      intro hk
      obtain ⟨x, y⟩ := ih (by omega)
      have hx : (nd H (P - 2 + n - (k + 1)) : Fin n) ≠ E.g :=
        safe_of hg (by omega) (by omega) (by omega)
      constructor
      · refine step_at C.prog (t := t + (k + 1)) (a := go 1) x hx
          (safe_of hg (by omega) (by omega) (by omega)) ?_ (by
            have := move_bwd C.ring H (P - 2 + n - (k + 1 + 1)) ((E.run c0 (t + (k + 1))).entry 1)
            rwa [show P - 2 + n - (k + 1 + 1) + 1 = P - 2 + n - (k + 1) by omega] at this)
        simp only [rule]
        rw [ite_eq_left (by omega), ite_eq_left trivial,
          show n - 2 - (k + 1) - 1 = n - 2 - (k + 1 + 1) by omega]
      · rcases y with y | ⟨y, e⟩
        · refine .inl (hold C (t := t + (k + 1)) (i := 2) y sP (by omega) ?_)
          have k1 : (1 : ℕ) ∉ ids (V E c0 (t + (k + 1)) 2) := fun h => by
            have := ((mem_ids C 1 (by decide)).1 h).2
            rw [x.2.2, y.2.2] at this
            exact nd_ne (by omega) (by omega) (by omega) this
          have k0 : (0 : ℕ) ∉ ids (V E c0 (t + (k + 1)) 2) := fun h =>
            n0 _ (by omega) ((mem_ids C 0 (by decide)).1 h).1
          simp [rule, k0, k1]
        · exact .inr ⟨not_up_mono y (by omega), e⟩
  obtain ⟨x, y⟩ := walk (n - 3) (by omega)
  rw [show n - 3 + 1 = n - 2 by omega] at x y
  rw [show n - 2 - (n - 2) = 0 by omega, show P - 2 + n - (n - 2) = P by omega] at x
  rcases y with y | ⟨y, e⟩
  · have k2 : (2 : ℕ) ∈ ids (V E c0 (t + (n - 2)) 1) :=
      (mem_ids C 2 (by decide)).2 ⟨y.up sP, by rw [x.2.2, y.2.2]⟩
    have k1 : (1 : ℕ) ∈ ids (V E c0 (t + (n - 2)) 2) :=
      (mem_ids C 1 (by decide)).2 ⟨x.up sP, by rw [x.2.2, y.2.2]⟩
    have k0 : (0 : ℕ) ∉ ids (V E c0 (t + (n - 2)) 2) := fun h =>
      n0 _ (by omega) ((mem_ids C 0 (by decide)).1 h).1
    rcases hc with hc | hc
    · have x3 : At E c0 H (t + (n - 2) + 1) 1 (.tour (n - 3)) P :=
        step_at C.prog (a := stay) x sP sP (by simp [rule, k2]) rfl
      refine tour_io C.prog (tour_rule n) hg (by omega) x3 ?_
      congr 1
      unfold tz
      split_ifs <;> omega
    · have y3 : At E c0 H (t + (n - 2) + 1) 2 (.tour (n - 2)) P :=
        step_at C.prog (a := stay) y sP sP (by simp [rule, k0, k1, show 1 ≤ P by omega]) rfl
      refine tour_io C.prog (tour_rule n) hg (by omega) y3 ?_
      congr 1
      unfold tz
      split_ifs <;> omega
  · have k2 : (2 : ℕ) ∉ ids (V E c0 (t + (n - 2)) 1) := fun h =>
      y ((mem_ids C 2 (by decide)).1 h).1
    have x3 : At E c0 H (t + (n - 2) + 1) 1 (.tour (n - 2)) P :=
      step_at C.prog (a := stay) x sP sP (by simp [rule, k2]) rfl
    refine tour_io C.prog (tour_rule n) hg (by omega) x3 ?_
    congr 1
    unfold tz
    split_ifs <;> omega

/-! ### Case 3: agent 0 misses agent 2 -/

/-- In a context `C` with `5 ≤ n`, if the hole is `nd H P`, agent `0` is up at time `t` in state `quiet 0 3 P 0` at node `P` while agent `2` is not up, then the run explores. -/
theorem miss02 (C : Ctx E c0 H) (h5 : 5 ≤ n) {t P : ℕ} (hg : nd H P = E.g)
    (u0 : Up E c0 t 0) (u2 : ¬ Up E c0 t 2) (s0 : St E c0 H t 0 (.quiet 0 3 P 0) P) :
    Explored E c0 := by
  have m2 : (2 : ℕ) ∉ ids (V E c0 t 0) := fun h => u2 ((mem_ids C 2 (by decide)).1 h).1
  have h := step C.prog (q' := .tour (n - 2)) (a := go 0) (z' := P + 1) u0 s0 (by simp [rule, m2])
    (move_fwd C.ring H P _)
  have h' : At E c0 H (t + 1) 0 (.tour (n - 2)) (P + 1) :=
    ⟨alive_succ C.prog u0 (by rw [h.2]; exact safe_of hg (by omega) (by omega) (by omega)), h⟩
  refine tour_io C.prog (tour_rule n) hg (by omega) h' ?_
  congr 1
  unfold tz
  split_ifs <;> omega

/-! ### Case 4: agent 2 misses agent 0 -/

/-- In a context `C` with `5 ≤ n`, if the hole is `nd H γ` with `1 ≤ γ`, agent `2` is up at time `t` in state `quiet 2 3 P 0` at node `P` while agent `0` is not up, and agent `1` is either at node `P - 3` in state `quiet 1 3 P 0` with `γ = P - 1` or is not up with `γ = P - 2`, then the run explores. -/
theorem miss20 (C : Ctx E c0 H) (h5 : 5 ≤ n) {t P γ : ℕ} (hg : nd H γ = E.g) (hγ : 1 ≤ γ)
    (u2 : Up E c0 t 2) (u0 : ¬ Up E c0 t 0) (s2 : St E c0 H t 2 (.quiet 2 3 P 0) P)
    (a1 : (At E c0 H t 1 (.quiet 1 3 P 0) (P - 3) ∧ γ = P - 1) ∨
      (¬ Up E c0 t 1 ∧ γ = P - 2)) :
    Explored E c0 := by
  have hP : 2 ≤ P := by rcases a1 with ⟨-, h⟩ | ⟨-, h⟩ <;> omega
  have hc : γ = P - 1 ∨ γ = P - 2 := by rcases a1 with ⟨-, h⟩ | ⟨-, h⟩ <;> omega
  have m0 : (0 : ℕ) ∉ ids (V E c0 t 2) := fun h => u0 ((mem_ids C 0 (by decide)).1 h).1
  obtain ⟨d, hd⟩ : ∃ d, n + (P - 3) - P = d := ⟨_, rfl⟩
  have hd2 : P + d = n + (P - 3) ∧ 2 ≤ d ∧ d ≤ n - 2 := by omega
  have sB : γ = P - 1 → (nd H (P - 3) : Fin n) ≠ E.g := fun h =>
    safe_of hg (by omega) (by omega) (by omega)
  have walk : ∀ k, k + 1 ≤ d →
      At E c0 H (t + (k + 1)) 2 (.warn 2 P (d - (k + 1))) (P + (k + 1)) ∧
      ((At E c0 H (t + (k + 1)) 1 (.quiet 1 3 P (k + 1)) (P - 3) ∧ γ = P - 1) ∨
        (¬ Up E c0 (t + (k + 1)) 1 ∧ γ = P - 2)) := by
    intro k
    induction k with
    | zero =>
      intro _
      constructor
      · have h := step C.prog (q' := .warn 2 P (d - 1)) (a := go 0) (z' := P + 1) u2 s2
          (by simp [rule, m0, hd]) (move_fwd C.ring H P _)
        exact ⟨alive_succ C.prog u2 (by
          rw [h.2]; exact safe_of hg (by omega) (by omega) (by omega)), h⟩
      · rcases a1 with ⟨a1, e⟩ | ⟨a1, e⟩
        · exact .inl ⟨hold C (i := 1) a1 (sB e) (by omega) (by simp [rule]), e⟩
        · exact .inr ⟨not_up_mono a1 (by omega), e⟩
    | succ k ih =>
      intro hk
      obtain ⟨x, y⟩ := ih (by omega)
      constructor
      · refine step_at C.prog (t := t + (k + 1)) (a := go 0) x
          (safe_of hg (by omega) (by omega) (by omega))
          (safe_of hg (by omega) (by omega) (by omega)) ?_ (move_fwd C.ring H (P + (k + 1)) _)
        simp only [rule]
        rw [ite_eq_left (by omega), ite_eq_right (by decide),
          show d - (k + 1) - 1 = d - (k + 1 + 1) by omega]
      · rcases y with ⟨y, e⟩ | ⟨y, e⟩
        · exact .inl ⟨hold C (t := t + (k + 1)) (i := 1) y (sB e) (by omega) (by simp [rule]), e⟩
        · exact .inr ⟨not_up_mono y (by omega), e⟩
  obtain ⟨x, y⟩ := walk (d - 1) (by omega)
  rw [show d - 1 + 1 = d by omega] at x y
  rw [Nat.sub_self] at x
  have sx : (nd H (P + d) : Fin n) ≠ E.g := safe_of hg (by omega) (by omega) (by omega)
  have hpos : (nd H (P + d) : Fin n) = nd H (P - 3) := by
    rw [hd2.1, Nat.add_comm, nd_add_n]
  rcases y with ⟨y, e⟩ | ⟨y, e⟩
  · have k1 : (1 : ℕ) ∈ ids (V E c0 (t + d) 2) :=
      (mem_ids C 1 (by decide)).2 ⟨y.up (sB e), by rw [x.2.2, y.2.2, hpos]⟩
    have x3 : At E c0 H (t + d + 1) 2 (.tour (P - (P - 3) - 2)) (P + d) :=
      step_at C.prog (a := stay) x sx sx (by simp [rule, k1]) rfl
    refine tour_io C.prog (tour_rule n) hg (by omega) x3 ?_
    congr 1
    unfold tz
    split_ifs <;> omega
  · have k1 : (1 : ℕ) ∉ ids (V E c0 (t + d) 2) := fun h => y ((mem_ids C 1 (by decide)).1 h).1
    have x3 : At E c0 H (t + d + 1) 2 (.tour 0) (P + d) :=
      step_at C.prog (a := stay) x sx sx (by simp [rule, k1]) rfl
    refine tour_io C.prog (tour_rule n) hg (by omega) x3 ?_
    congr 1
    unfold tz
    split_ifs <;> omega

/-! ### The chain -/

/-- Which agents (`a`, `b`, `c`: agents 0, 1, 2 are alive) can be destroyed without having been missed at
the start of round `r` of step `j` of period `P`, when the hole is `γ`. -/
def Pat (j r P γ : ℕ) (a b c : Prop) : Prop :=
  (a ∧ b ∧ c) ∨
  (¬ a ∧ b ∧ c ∧ ((j = 0 ∧ r = 0 ∧ (γ = P - 2 ∨ γ = P - 1)) ∨ ((j = 1 ∨ j = 2) ∧ γ = P - 1) ∨
    (j = 3 ∧ r = 0 ∧ γ = P - 1) ∨ (j = 5 ∧ γ = P) ∨ (j = 6 ∧ (γ = P ∨ γ = P - 1)))) ∨
  (a ∧ ¬ b ∧ c ∧ ((j = 0 ∧ r = 0 ∧ (γ = P - 4 ∨ γ = P - 3)) ∨ (j = 1 ∧ γ = P - 2) ∨
    (2 ≤ j ∧ (γ = P - 2 ∨ γ = P - 3)))) ∨
  (a ∧ b ∧ ¬ c ∧ (((j ≤ 2 ∨ (j = 3 ∧ r = 0)) ∧ γ = P) ∨ (5 ≤ j ∧ γ = P + 1))) ∨
  (¬ a ∧ ¬ b ∧ c ∧ (j ≤ 2 ∨ (j = 3 ∧ r = 0)) ∧ γ = P - 2) ∨
  (¬ a ∧ b ∧ ¬ c ∧ ((j = 0 ∧ r = 0 ∧ γ = P - 1) ∨ (3 ≤ j ∧ γ = P)))

/-- The first of the nodes used in step `j` of period `P`. -/
def base (j P : ℕ) : ℕ := if j = 0 then P - 4 else P - 3

/-- At step `0`, round `0` of period `P`, with `1 ≤ γ`, a pattern `Pat 0 0 P γ a b c` together with `a` and the exclusion of agent `0` acting at `P - 2 = γ`, and the exclusion of agent `1` being alive without acting at `P - 2 = γ`, forces agent `2` to be alive (`c`) and the hole offset to be `γ = P - 4` or `γ = P - 3`. -/
theorem pat_d01 {P γ : ℕ} {a b c act : Prop} (hγ : 1 ≤ γ) (h : Pat 0 0 P γ a b c)
    (h0 : a ∧ ¬ (act ∧ P - 2 = γ)) (h1 : ¬ (b ∧ ¬ (act ∧ P - 2 = γ))) :
    c ∧ (γ = P - 4 ∨ γ = P - 3) := by
  unfold Pat at h
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> by_cases hx : act <;>
    simp only [ha, hb, hc, hx, true_and, false_and, not_true, not_false_iff, false_or, or_false,
      and_false, not_not] at h h0 h1 ⊢ <;> omega

/-- At step `0`, round `0` of period `P`, with `1 ≤ γ`, a pattern `Pat 0 0 P γ a b c` together with the exclusion of agent `0` being alive without acting at `P - 2 = γ`, and agent `1` alive without acting at `P - 2 = γ`, forces `γ = P - 2` or `γ = P - 1`, and either agent `2` is alive or it is not and `γ = P - 1`. -/
theorem pat_d10 {P γ : ℕ} {a b c act : Prop} (hγ : 1 ≤ γ) (h : Pat 0 0 P γ a b c)
    (h0 : ¬ (a ∧ ¬ (act ∧ P - 2 = γ))) (h1 : b ∧ ¬ (act ∧ P - 2 = γ)) :
    (γ = P - 2 ∨ γ = P - 1) ∧ (c ∨ (¬ c ∧ γ = P - 1)) := by
  unfold Pat at h
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> by_cases hx : act <;>
    simp only [ha, hb, hc, hx, true_and, false_and, not_true, not_false_iff, false_or, or_false,
      and_false, not_not, and_true] at h h0 h1 ⊢ <;> omega

/-- At step `3`, round `0` of period `P`, a pattern `Pat 3 0 P γ a b c` together with agent `0` alive without acting at `P = γ` and the exclusion of agent `2` being alive without acting at `P = γ` forces the hole offset to be `γ = P`. -/
theorem pat_d02 {P γ : ℕ} {a b c act : Prop} (h : Pat 3 0 P γ a b c)
    (h0 : a ∧ ¬ (act ∧ P = γ)) (h2 : ¬ (c ∧ ¬ (act ∧ P = γ))) : γ = P := by
  unfold Pat at h
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> by_cases hx : act <;>
    simp only [ha, hb, hc, hx, true_and, false_and, not_true, not_false_iff, false_or, or_false,
      and_false, not_not] at h h0 h2 ⊢ <;> omega

theorem pat_d20 {P γ : ℕ} {a b c act : Prop} (hγ : 1 ≤ γ) (h : Pat 3 0 P γ a b c)
    (h0 : ¬ (a ∧ ¬ (act ∧ P = γ))) (h2 : c ∧ ¬ (act ∧ P = γ)) :
    (b ∧ γ = P - 1) ∨ (¬ b ∧ γ = P - 2) := by
  unfold Pat at h
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> by_cases hx : act <;>
    simp only [ha, hb, hc, hx, true_and, false_and, not_true, not_false_iff, false_or, or_false,
      and_false, not_not] at h h0 h2 ⊢ <;> omega

/-- The survivors of a round: `z` and `z'` are the nodes of the agent before and after it. -/
def Sv (a act : Prop) (z z' γ : ℕ) : Prop := a ∧ ¬ (act ∧ (z = γ ∨ z' = γ))

set_option maxHeartbeats 1000000 in
/-- A round within a step in which no agent is missed. -/
theorem pat_stay {j r P γ : ℕ} {a b c act : Prop} (hγ : 1 ≤ γ) (hj : j ≤ 6)
    (h : Pat j r P γ a b c)
    (h0 : j = 0 → r = 0 → ((a ∧ ¬ (act ∧ row 0 j P = γ)) ↔ (b ∧ ¬ (act ∧ row 1 j P = γ))))
    (h3 : j = 3 → r = 0 → ((a ∧ ¬ (act ∧ row 0 j P = γ)) ↔ (c ∧ ¬ (act ∧ row 2 j P = γ)))) :
    Pat j (r + 1) P γ (Sv a act (row 0 j P) (row 0 j P) γ) (Sv b act (row 1 j P) (row 1 j P) γ)
      (Sv c act (row 2 j P) (row 2 j P) γ) := by
  unfold Pat Sv at *
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> by_cases hx : act <;>
    simp only [ha, hb, hc, hx, true_and, false_and, not_true, not_false_iff, false_or, or_false,
      and_false, not_not, or_self, and_true] at h h0 h3 ⊢ <;>
    interval_cases j <;> simp [row] at h h0 h3 ⊢ <;> omega

set_option maxHeartbeats 1000000 in
/-- The last round of a step. -/
theorem pat_move {j r P γ : ℕ} {a b c act : Prop} (hγ : 1 ≤ γ) (hj : j ≤ 6) (hr : 1 ≤ r)
    (h : Pat j r P γ a b c) :
    Pat (if j = 6 then 0 else j + 1) 0 (if j = 6 then P + 1 else P) γ
      (Sv a act (row 0 j P) (nrow 0 j P) γ) (Sv b act (row 1 j P) (nrow 1 j P) γ)
      (Sv c act (row 2 j P) (nrow 2 j P) γ) := by
  have hr' : r ≠ 0 := by omega
  unfold Pat Sv at *
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> by_cases hx : act <;>
    simp only [ha, hb, hc, hx, true_and, false_and, not_true, not_false_iff, false_or, or_false,
      and_false, not_not, or_self, and_true] at h ⊢ <;>
    interval_cases j <;> simp [row, nrow, hr'] at h ⊢ <;> omega

/-- The periods `n + 4` and `4` have the same nodes. -/
theorem pat_wrap {γ : ℕ} {a b c : Prop} (hγ : n ≤ γ) (h : Pat 0 0 (n + 4) γ a b c) :
    Pat 0 0 4 (γ - n) a b c := by
  unfold Pat at *
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;>
    simp [ha, hb, hc] at h ⊢ <;> omega

/-- Agent `i` is alive at the start of round `t`. -/
def Al (E : Env n D 3) (c0 : Config n 3) (t : ℕ) (i : Fin 3) : Prop := (E.run c0 t).alive i = true

/-- The chain at the start of round `r` of step `j` of period `P`. -/
structure Inv (E : Env n D 3) (c0 : Config n 3) (H t P j r γ : ℕ) : Prop where
  hP : P ≤ n + 3
  hj : j ≤ 6
  hr : r < n
  hg : (nd H γ : Fin n) = E.g
  lo : base j P ≤ γ
  hi : γ < base j P + n
  st : ∀ i : Fin 3, Al E c0 t i → St E c0 H t i (.quiet i.val j P r) (row i.val j P)
  pat : Pat j r P γ (Al E c0 t 0) (Al E c0 t 1) (Al E c0 t 2)

theorem Inv.pos (C : Ctx E c0 H) {t P j r γ : ℕ} (h : Inv E c0 H t P j r γ) : 1 ≤ γ := by
  by_contra h0
  have : γ = 0 := by omega
  subst this
  exact C.safe h.hg

theorem row_win (h5 : 5 ≤ n) {i j P : ℕ} (hj : j ≤ 6) :
    (base j P ≤ row i j P ∧ row i j P < base j P + n) ∧
      base j P ≤ nrow i j P ∧ nrow i j P < base j P + n := by
  unfold base nrow row
  split_ifs <;> omega

theorem at_hole {lo z γ : ℕ} (hg : (nd H γ : Fin n) = E.g) (h1 : lo ≤ γ) (h2 : γ < lo + n)
    (h3 : lo ≤ z) (h4 : z < lo + n) : (nd H z : Fin n) = E.g ↔ z = γ := by
  constructor
  · intro h
    by_contra hne
    exact safe_of hg hne (by omega) (by omega) h
  · rintro rfl
    exact hg

/-- Who acts in a round of the chain. -/
theorem up_chain (C : Ctx E c0 H) (h5 : 5 ≤ n) {t P j r γ : ℕ} (h : Inv E c0 H t P j r γ)
    (i : Fin 3) : Up E c0 t i ↔ Al E c0 t i ∧ ¬ (E.active t = true ∧ row i.val j P = γ) := by
  obtain ⟨⟨w1, w2⟩, -⟩ := row_win h5 (i := i.val) (P := P) h.hj
  have hw := at_hole h.hg h.lo h.hi w1 w2
  constructor
  · intro hu
    refine ⟨hu.alive, fun ⟨ha, hz⟩ => not_up_active C.prog ?_ ha hu⟩
    rw [(h.st i hu.alive).2]
    exact hw.2 hz
  · rintro ⟨ha, hz⟩
    by_contra hu
    obtain ⟨e1, e2⟩ := dead_at C.prog ha hu
    rw [(h.st i ha).2] at e1
    exact hz ⟨e2, hw.1 e1⟩

/-- Who survives a round of the chain. -/
theorem al_succ (C : Ctx E c0 H) (h5 : 5 ≤ n) {t P j r γ z : ℕ} (h : Inv E c0 H t P j r γ)
    (i : Fin 3) (w1 : base j P ≤ z) (w2 : z < base j P + n)
    (hz : Up E c0 t i → (E.run c0 (t + 1)).pos i = nd H z) :
    Al E c0 (t + 1) i ↔ Sv (Al E c0 t i) (E.active t = true) (row i.val j P) z γ := by
  have hw := at_hole h.hg h.lo h.hi w1 w2
  have hu := up_chain C h5 h i
  unfold Sv
  constructor
  · intro ha
    have h1 := up_prev ha
    obtain ⟨h2, h3⟩ := hu.1 h1
    refine ⟨h2, ?_⟩
    rintro ⟨h4, h6 | h6⟩
    · exact h3 ⟨h4, h6⟩
    · have ha' : (E.up t (E.run c0 t) i &&
        (decide (i ∈ E.B) || !E.active t || decide ((E.dest t (E.run c0 t) i).1 ≠ E.g))) = true := ha
      have hp : (E.run c0 (t + 1)).pos i = (E.dest t (E.run c0 t) i).1 := by
        show (if E.up t (E.run c0 t) i = true then _ else _) = _
        rw [ite_eq_left (show E.up t (E.run c0 t) i = true from h1)]
      rw [← hp, hz h1, hw.2 h6] at ha'
      simp [C.noByz, h4] at ha'
  · rintro ⟨h2, h3⟩
    have h1 : Up E c0 t i := hu.2 ⟨h2, fun h => h3 ⟨h.1, .inl h.2⟩⟩
    by_contra hd
    obtain ⟨e1, e2⟩ := dead_succ C.prog h1 hd
    rw [hz h1] at e1
    exact h3 ⟨e2, .inr (hw.1 e1)⟩

/-- When no agent is missed, every acting agent follows the chain. -/
theorem rule_chain (C : Ctx E c0 H) (h5 : 5 ≤ n) {t P j r γ : ℕ} (h : Inv E c0 H t P j r γ)
    (h0 : j = 0 → r = 0 → (Up E c0 t 0 ↔ Up E c0 t 1))
    (h3 : j = 3 → r = 0 → (Up E c0 t 0 ↔ Up E c0 t 2)) (i : Fin 3) (hu : Up E c0 t i) :
    rule n (.quiet i.val j P r) (V E c0 t i) = adv n i.val j P r := by
  have hs := h.st i hu.alive
  have see : ∀ k : Fin 3, k ≠ i → Up E c0 t k → row k.val j P = row i.val j P →
      k.val ∈ ids (V E c0 t i) := by
    intro k hk hk' he
    refine (mem_ids C k hk).2 ⟨hk', ?_⟩
    rw [(h.st k hk'.alive).2, hs.2, he]
  have far : ∀ k : Fin 3, k ≠ i → row k.val j P ≠ row i.val j P → k.val ∉ ids (V E c0 t i) := by
    intro k hk hne hm
    obtain ⟨a1, a2⟩ := (mem_ids C k hk).1 hm
    rw [(h.st k a1.alive).2, hs.2] at a2
    obtain ⟨⟨w1, w2⟩, -⟩ := row_win h5 (i := i.val) (P := P) h.hj
    obtain ⟨⟨w3, w4⟩, -⟩ := row_win h5 (i := k.val) (P := P) h.hj
    exact nd_ne hne (by omega) (by omega) a2
  have hi : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  rcases hi i with rfl | rfl | rfl
  · have e0 : ¬ (j = 0 ∧ r = 0 ∧ (1 : ℕ) ∉ ids (V E c0 t 0)) := by
      rintro ⟨rfl, rfl, hn⟩
      exact hn (see 1 (by decide) ((h0 rfl rfl).1 hu) rfl)
    have e3 : ¬ (j = 3 ∧ r = 0 ∧ (2 : ℕ) ∉ ids (V E c0 t 0)) := by
      rintro ⟨rfl, rfl, hn⟩
      exact hn (see 2 (by decide) ((h3 rfl rfl).1 hu) rfl)
    show rule n (.quiet 0 j P r) _ = adv n 0 j P r
    simp only [rule, true_and, e0, e3, ite_false]
    simp
  · have e0 : ¬ (j = 0 ∧ r = 0 ∧ (0 : ℕ) ∉ ids (V E c0 t 1)) := by
      rintro ⟨rfl, rfl, hn⟩
      exact hn (see 0 (by decide) ((h0 rfl rfl).2 hu) rfl)
    show rule n (.quiet 1 j P r) _ = adv n 1 j P r
    simp only [rule, true_and, e0, ite_false]
    simp
  · have e3 : ¬ (j = 3 ∧ r = 0 ∧ (0 : ℕ) ∉ ids (V E c0 t 2)) := by
      rintro ⟨rfl, rfl, hn⟩
      exact hn (see 0 (by decide) ((h3 rfl rfl).2 hu) rfl)
    have f0 : ¬ (j = 0 ∧ 1 ≤ P ∧ (0 : ℕ) ∈ ids (V E c0 t 2)) := by
      rintro ⟨rfl, hP, hn⟩
      exact far 0 (by decide) (by show P - 2 ≠ P; omega) hn
    have f1 : ¬ (j = 0 ∧ 1 ≤ P ∧ (1 : ℕ) ∈ ids (V E c0 t 2)) := by
      rintro ⟨rfl, hP, hn⟩
      exact far 1 (by decide) (by show P - 2 ≠ P; omega) hn
    show rule n (.quiet 2 j P r) _ = adv n 2 j P r
    simp only [rule, true_and, e3, f0, f1, ite_false]
    simp

/-- A missed meeting leads to the exploration. -/
theorem missed (C : Ctx E c0 H) (h5 : 5 ≤ n) {t P j r γ : ℕ} (h : Inv E c0 H t P j r γ)
    (hio : ¬ Explored E c0) :
    (j = 0 → r = 0 → (Up E c0 t 0 ↔ Up E c0 t 1)) ∧
      (j = 3 → r = 0 → (Up E c0 t 0 ↔ Up E c0 t 2)) := by
  have hγ := h.pos C
  have p0 := up_chain C h5 h 0
  have p1 := up_chain C h5 h 1
  have p2 := up_chain C h5 h 2
  constructor
  · rintro rfl rfl
    constructor
    · intro u0
      by_contra u1
      obtain ⟨hc, hg⟩ := pat_d01 hγ h.pat (p0.1 u0) (fun hh => u1 (p1.2 hh))
      exact hio (miss01 C h5 h.hg hγ hg u0 u1 (h.st 0 u0.alive) ⟨hc, h.st 2 hc⟩)
    · intro u1
      by_contra u0
      obtain ⟨hg, hc⟩ := pat_d10 hγ h.pat (fun hh => u0 (p0.2 hh)) (p1.1 u1)
      refine hio (miss10 C h5 h.hg hγ hg u1 u0 (h.st 1 u1.alive) ?_)
      rcases hc with hc | ⟨hc, e⟩
      · exact .inl ⟨hc, h.st 2 hc⟩
      · exact .inr ⟨fun hu => hc hu.alive, e⟩
  · rintro rfl rfl
    constructor
    · intro u0
      by_contra u2
      have e := pat_d02 h.pat (p0.1 u0) (fun hh => u2 (p2.2 hh))
      exact hio (miss02 C h5 (e ▸ h.hg) u0 u2 (h.st 0 u0.alive))
    · intro u2
      by_contra u0
      have e := pat_d20 hγ h.pat (fun hh => u0 (p0.2 hh)) (p2.1 u2)
      refine hio (miss20 C h5 h.hg hγ u2 u0 (h.st 2 u2.alive) ?_)
      rcases e with ⟨hb, e⟩ | ⟨hb, e⟩
      · exact .inl ⟨⟨hb, h.st 1 hb⟩, e⟩
      · exact .inr ⟨fun hu => hb hu.alive, e⟩

/-- An acting agent makes one round of the chain. -/
theorem chain_step (C : Ctx E c0 H) (h5 : 5 ≤ n) {t P j r γ : ℕ} (h : Inv E c0 H t P j r γ)
    (hio : ¬ Explored E c0) (i : Fin 3) (hu : Up E c0 t i) :
    St E c0 H (t + 1) i (adv n i.val j P r).1
      (if r + 1 < n then row i.val j P else nrow i.val j P) := by
  obtain ⟨h0, h3⟩ := missed C h5 h hio
  exact step C.prog hu (h.st i hu.alive) (rule_chain C h5 h h0 h3 i hu) (adv_move C _ _ _ _ _)

/-- A round within a step. -/
theorem inv_stay (C : Ctx E c0 H) (h5 : 5 ≤ n) (hio : ¬ Explored E c0) {t P j r γ : ℕ}
    (h : Inv E c0 H t P j r γ) (hr : r + 1 < n) : Inv E c0 H (t + 1) P j (r + 1) γ := by
  have hst : ∀ i : Fin 3, Up E c0 t i →
      St E c0 H (t + 1) i (.quiet i.val j P (r + 1)) (row i.val j P) := by
    intro i hu
    have := chain_step C h5 h hio i hu
    unfold adv at this
    rwa [ite_eq_left hr, ite_eq_left hr] at this
  have hal : ∀ i : Fin 3, Al E c0 (t + 1) i ↔
      Sv (Al E c0 t i) (E.active t = true) (row i.val j P) (row i.val j P) γ := by
    intro i
    obtain ⟨⟨w1, w2⟩, -⟩ := row_win h5 (i := i.val) (P := P) h.hj
    exact al_succ C h5 h i w1 w2 fun hu => (hst i hu).2
  obtain ⟨h0, h3⟩ := missed C h5 h hio
  refine ⟨h.hP, h.hj, hr, h.hg, h.lo, h.hi, fun i ha => hst i (up_prev ha), ?_⟩
  rw [propext (hal 0), propext (hal 1), propext (hal 2)]
  refine pat_stay (h.pos C) h.hj h.pat (fun a b => ?_) (fun a b => ?_)
  · have := h0 a b
    rwa [up_chain C h5 h 0, up_chain C h5 h 1] at this
  · have := h3 a b
    rwa [up_chain C h5 h 0, up_chain C h5 h 2] at this

/-- The last round of a step. -/
theorem inv_move (C : Ctx E c0 H) (h5 : 5 ≤ n) (hio : ¬ Explored E c0) {t P j r γ : ℕ}
    (h : Inv E c0 H t P j r γ) (hr : ¬ r + 1 < n) :
    ∃ γ', Inv E c0 H (t + 1) (if j = 6 then nextP n P else P) (if j = 6 then 0 else j + 1) 0 γ' := by
  have hrn := h.hr
  have hjj := h.hj
  have hPP := h.hP
  have hlo := h.lo
  have hhi := h.hi
  have hst : ∀ i : Fin 3, Up E c0 t i → St E c0 H (t + 1) i
      (if j = 6 then .quiet i.val 0 (nextP n P) 0 else .quiet i.val (j + 1) P 0)
      (nrow i.val j P) := by
    intro i hu
    have := chain_step C h5 h hio i hu
    unfold adv at this
    rwa [ite_eq_right hr, ite_eq_right hr] at this
  have hal : ∀ i : Fin 3, Al E c0 (t + 1) i ↔
      Sv (Al E c0 t i) (E.active t = true) (row i.val j P) (nrow i.val j P) γ := by
    intro i
    obtain ⟨-, w1, w2⟩ := row_win h5 (i := i.val) (P := P) h.hj
    exact al_succ C h5 h i w1 w2 fun hu => (hst i hu).2
  have hpat := pat_move (act := E.active t = true) (h.pos C) h.hj (show 1 ≤ r by omega) h.pat
  have hpat' : Pat (if j = 6 then 0 else j + 1) 0 (if j = 6 then P + 1 else P) γ
      (Al E c0 (t + 1) 0) (Al E c0 (t + 1) 1) (Al E c0 (t + 1) 2) := by
    rw [propext (hal 0), propext (hal 1), propext (hal 2)]
    exact hpat
  clear hpat
  by_cases hj6 : j = 6
  · subst hj6
    simp only [ite_true] at hpat' hst ⊢
    by_cases hw : P = n + 3
    · have e : nextP n P = 4 := ite_eq_left hw
      rw [e] at hst ⊢
      subst hw
      have hb : base 6 (n + 3) = n := by simp [base]
      rw [hb] at hlo hhi
      refine ⟨γ - n, by omega, by omega, by omega, ?_, by simp [base], by simp [base]; omega,
        fun i ha => ?_, pat_wrap hlo hpat'⟩
      · rw [← h.hg]
        conv_rhs => rw [show γ = γ - n + n by omega, nd_add_n]
      · refine st_congr (hst i (up_prev ha)) ?_
        have : nrow i.val 6 (n + 3) = row i.val 0 4 + n := by
          simp only [nrow, row, ite_true]
          split_ifs <;> omega
        rw [this, nd_add_n]
    · have e : nextP n P = P + 1 := ite_eq_right hw
      rw [e] at hst ⊢
      have hb : base 6 P = base 0 (P + 1) := by simp [base]
      rw [hb] at hlo hhi
      exact ⟨γ, by omega, by omega, by omega, h.hg, hlo, hhi, fun i ha => hst i (up_prev ha), hpat'⟩
  · simp only [hj6, ite_false] at hpat' hst ⊢
    have hst' : ∀ i : Fin 3, Al E c0 (t + 1) i →
        St E c0 H (t + 1) i (.quiet i.val (j + 1) P 0) (row i.val (j + 1) P) := by
      intro i ha
      have := hst i (up_prev ha)
      unfold nrow at this
      rwa [ite_eq_right hj6] at this
    by_cases hs : base (j + 1) P ≤ γ
    · refine ⟨γ, hPP, by omega, by omega, h.hg, hs, ?_, hst', hpat'⟩
      have hb : base j P ≤ base (j + 1) P := by
        unfold base
        split_ifs <;> first | omega | contradiction
      omega
    · have hj0 : j = 0 := by
        by_contra hne
        unfold base at hlo hs
        rw [ite_eq_right hne] at hlo
        rw [ite_eq_right (by omega)] at hs
        exact hs hlo
      subst hj0
      have hb0 : base 0 P = P - 4 := rfl
      have hb1 : base (0 + 1) P = P - 3 := rfl
      rw [hb0] at hlo hhi
      rw [hb1] at hs
      refine ⟨γ + n, hPP, by omega, by omega, (nd_add_n _ _).trans h.hg, by omega, by omega, hst', ?_⟩
      have hγ := h.pos C
      unfold Pat at hpat' ⊢
      rcases hpat' with h | ⟨-, -, -, h⟩ | ⟨-, -, -, h⟩ | ⟨-, -, -, h⟩ | ⟨-, -, -, h⟩ | ⟨-, -, -, h⟩
      · exact .inl h
      all_goals omega

theorem inv_in (C : Ctx E c0 H) (h5 : 5 ≤ n) (hio : ¬ Explored E c0) {t P j γ : ℕ}
    (h : Inv E c0 H t P j 0 γ) : ∀ r, r < n → Inv E c0 H (t + r) P j r γ := by
  intro r
  induction r with
  | zero => exact fun _ => h
  | succ r ih => exact fun hr => inv_stay C h5 hio (ih (by omega)) hr

theorem inv_next (C : Ctx E c0 H) (h5 : 5 ≤ n) (hio : ¬ Explored E c0) {t P j γ : ℕ}
    (h : Inv E c0 H t P j 0 γ) :
    ∃ γ', Inv E c0 H (t + n) (if j = 6 then nextP n P else P) (if j = 6 then 0 else j + 1) 0 γ' := by
  have h1 := inv_move C h5 hio (inv_in C h5 hio h (n - 1) (by omega)) (by omega)
  rwa [show t + (n - 1) + 1 = t + n by omega] at h1

theorem inv_steps (C : Ctx E c0 H) (h5 : 5 ≤ n) (hio : ¬ Explored E c0) {t P γ : ℕ}
    (h : Inv E c0 H t P 0 0 γ) : ∀ j, j ≤ 6 → ∃ γ', Inv E c0 H (t + j * n) P j 0 γ' := by
  intro j
  induction j with
  | zero => exact fun _ => ⟨γ, by simpa using h⟩
  | succ j ih =>
    intro hj
    obtain ⟨γ', h'⟩ := ih (by omega)
    have := inv_next C h5 hio h'
    rw [ite_eq_right (by omega), ite_eq_right (by omega)] at this
    rwa [show t + (j + 1) * n = t + j * n + n by ring]

theorem inv_period (C : Ctx E c0 H) (h5 : 5 ≤ n) (hio : ¬ Explored E c0) {t P γ : ℕ}
    (h : Inv E c0 H t P 0 0 γ) : ∃ γ', Inv E c0 H (t + 7 * n) (nextP n P) 0 0 γ' := by
  obtain ⟨γ', h'⟩ := inv_steps C h5 hio h 6 le_rfl
  have := inv_next C h5 hio h'
  rw [ite_eq_left rfl, ite_eq_left rfl] at this
  rwa [show t + 7 * n = t + 6 * n + n by ring]

/-- The number of the period after `k` periods. -/
def per (n k : ℕ) : ℕ := if k < 4 then k else (k - 4) % n + 4

theorem per_succ (h5 : 5 ≤ n) (k : ℕ) : nextP n (per n k) = per n (k + 1) := by
  unfold nextP per
  by_cases h1 : k < 4
  · rw [ite_eq_left h1, ite_eq_right (by omega)]
    split_ifs with h2
    · rfl
    · obtain rfl : k = 3 := by omega
      simp
  · rw [ite_eq_right h1, ite_eq_right (show ¬ k + 1 < 4 by omega),
      show k + 1 - 4 = k - 4 + 1 by omega]
    have hlt := Nat.mod_lt (k - 4) (show 0 < n by omega)
    rw [← Nat.mod_add_mod (k - 4) n 1]
    split_ifs with h2
    · rw [show (k - 4) % n + 1 = n by omega, Nat.mod_self]
    · rw [Nat.mod_eq_of_lt (show (k - 4) % n + 1 < n by omega)]

theorem al_mono {s t : ℕ} {i : Fin 3} (hst : s ≤ t) (h : Al E c0 t i) : Al E c0 s i := by
  rcases Nat.lt_or_ge s t with hlt | hge
  · obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
    by_contra hs
    exact not_up_mono (s := s) (fun hu => hs hu.alive) (by omega) (up_prev h)
  · obtain rfl : s = t := by omega
    exact h

/-- **The protocol explores** the rings with at least five nodes. -/
theorem explores_large (C : Ctx E c0 H) (h5 : 5 ≤ n) : Explored E c0 := by
  by_contra hio
  have key : ∀ k, ∃ γ, Inv E c0 H (k * (7 * n)) (per n k) 0 0 γ := by
    intro k
    induction k with
    | zero =>
      obtain ⟨γ, h1, h2, h3⟩ := nd_surj (n := n) H 0 E.g
      refine ⟨γ, by simp [per], by omega, by omega, h3, by simp [base, per], ?_, ?_, ?_⟩
      · simpa [base, per] using h2
      · intro i _
        rw [Nat.zero_mul]
        constructor
        · show c0.state i = _
          rw [C.st0 i, ite_eq_right (by omega)]
          rfl
        · show c0.pos i = _
          rw [C.pos0 i]
          have : row i.val 0 (per n 0) = 0 := by
            simp [row, per]
          rw [this]
      · rw [Nat.zero_mul]
        exact .inl ⟨C.alive0 0, C.alive0 1, C.alive0 2⟩
    | succ k ih =>
      obtain ⟨γ, h⟩ := ih
      have := inv_period C h5 hio h
      rwa [per_succ h5, show k * (7 * n) + 7 * n = (k + 1) * (7 * n) by ring] at this
  -- agent 2 is alive at the start of every period
  have alive : ∀ k, Al E c0 (k * (7 * n)) 2 := by
    intro k
    by_contra hc
    obtain ⟨γ, h⟩ := key k
    obtain ⟨γ1, h1⟩ := inv_steps C h5 hio h 3 (by omega)
    have h2 := (inv_in C h5 hio h1 1 (by omega)).pat
    have c2 : ¬ Al E c0 (k * (7 * n) + 3 * n + 1) 2 := fun hh => hc (al_mono (by omega) hh)
    have a2 : ¬ Al E c0 (k * (7 * n) + 3 * n + 1) 0 := by
      intro ha
      simp [Pat, c2, ha] at h2
    obtain ⟨γ3, h3⟩ := key (k + 1)
    have h4 := (inv_in C h5 hio h3 1 (by omega)).pat
    have ht : (k + 1) * (7 * n) = k * (7 * n) + 7 * n := by ring
    have c3 : ¬ Al E c0 ((k + 1) * (7 * n) + 1) 2 := fun hh => c2 (al_mono (by omega) hh)
    have a3 : ¬ Al E c0 ((k + 1) * (7 * n) + 1) 0 := fun hh => a2 (al_mono (by omega) hh)
    simp [Pat, c3, a3] at h4
  apply hio
  intro y _ T
  obtain ⟨z, h1, h2, h3⟩ := nd_surj H 4 y
  obtain ⟨γ, h⟩ := key (z + n * T)
  have hp : per n (z + n * T) = z := by
    unfold per
    rw [ite_eq_right (by omega), show z + n * T - 4 = z - 4 + n * T by omega,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    omega
  have hT : T ≤ n * T := Nat.le_mul_of_pos_left T (by omega)
  have hT' : z + n * T ≤ (z + n * T) * (7 * n) := Nat.le_mul_of_pos_right _ (by omega)
  have ha := alive (z + n * T)
  have hs := (h.st 2 ha).2
  rw [hp] at hs
  exact ⟨_, by omega, 2, ha, hs.trans h3⟩

/-- **The protocol explores** the rings with three or four nodes. -/
theorem explores_small (C : Ctx E c0 H) (h4 : n ≤ 4) : Explored E c0 := by
  have hn := C.hn
  obtain ⟨γ, h1, h2, h3⟩ := nd_surj (n := n) H 0 E.g
  have hγ : γ ≠ 0 := by
    rintro rfl
    exact C.safe h3
  have key : ∀ i : Fin 3, i.val = γ - 1 → Explored E c0 := by
    intro i hi
    have h : At E c0 H 0 i (.tour i.val) 0 := by
      refine ⟨C.alive0 i, ?_, C.pos0 i⟩
      show c0.state i = _
      rw [C.st0 i, ite_eq_left h4]
    refine tour_io C.prog (tour_rule n) h3 (by omega) h ?_
    rw [← nd_n (n := n) H]
    congr 1
    unfold tz
    split_ifs <;> omega
  exact key ⟨γ - 1, by omega⟩ rfl

theorem explores (C : Ctx E c0 H) : Explored E c0 := by
  rcases Nat.lt_or_ge 4 n with h | h
  · exact explores_large C h
  · exact explores_small C h

end Run

/-! ## The rows -/

/-- The protocol solves every instance with three agents at one home. -/
theorem solves {axes : GHAxes} (hT : axes.topology = .ring) (hf : axes.faults = .none)
    (hi : axes.initial = .rooted) (htg : axes.target = none) (w : GHInst)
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
      prot := rfl
      alive0 := fun _ => rfl
      st0 := fun _ => rfl
      pos0 := fun i => (hst i).trans h00.symm
      safe := by rw [h00]; exact Ne.symm hgh }
  show GoalMet axes.target G g h _
  rw [htg]
  intro y hy T
  obtain ⟨t, ht, i, h1, h2⟩ := explores C y (reach_ne hy (Ne.symm hgh)) T
  exact ⟨t, ht, i, by simp [hB0], h1, h2⟩

/-- The algorithm for the size `n` admits an instance of this size. -/
theorem admitted {n : ℕ} (hn : 3 ≤ n) :
    ∃ w : model_ring_f2f.World, model_ring_f2f.admits (⟨n, 3, 0, proto n⟩ : GHAlgo) w ∧
      model_ring_f2f.size w = n := by
  have : NeZero n := ⟨by omega⟩
  exact ⟨⟨inst n hn, ring_oriented hn, fun _ => rfl, fun _ _ => rfl⟩,
    ⟨rfl, fun _ => rfl, fun h => absurd h (by decide)⟩, rfl⟩

/-- The algorithm for the size `n` solves every instance it admits. -/
theorem solves_all {n : ℕ} (w : model_ring_f2f.World)
    (hadm : model_ring_f2f.admits (⟨n, 3, 0, proto n⟩ : GHAlgo) w)
    (hsize : model_ring_f2f.size w = n) :
    model_ring_f2f.Solves (⟨n, 3, 0, proto n⟩ : GHAlgo) w := by
  obtain ⟨w, hw⟩ := w
  have hk : w.k = 3 := hadm.1
  have hwn : w.n = n := hsize
  subst hwn
  exact solves (axes := axes_ring_f2f) rfl rfl rfl rfl w hw hk

/-- **[Bhattacharya2026GrayHole] Theorem 5 (`n ≥ 4`) and Proposition 2 (`n = 3`)**, upper bounds: three
agents that talk only when they meet explore every ring of known size. -/
theorem ring_f2f_three :
    Claims.gray_hole_exploration.obligation_Bhattacharya2026GrayHole_ring_f2f_2_at_model :=
  fun n hn => ⟨(⟨n, 3, 0, proto n⟩ : GHAlgo), fun _ => le_rfl, trivial, trivial, trivial,
    admitted hn, solves_all⟩

/-- **[Bhattacharya2025Perpetual] Remark 9 (p. 10)**: at most four agents. -/
theorem ring_f2f_four :
    Claims.gray_hole_exploration.obligation_Bhattacharya2025Perpetual_ring_f2f_1_at_model :=
  fun n hn => ⟨(⟨n, 3, 0, proto n⟩ : GHAlgo), fun _ => show 3 ≤ 4 by omega, trivial, trivial,
    trivial, admitted hn, solves_all⟩

/-- **[Goswami2025Perpetual] Theorem 9 (p. 9)**: at most five agents, with `O(log n)` bits of memory. -/
theorem ring_f2f_five :
    Claims.gray_hole_exploration.obligation_Goswami2025Perpetual_ring_f2f_0_at_model := by
  refine ⟨12, fun n hn => ⟨(⟨n, 3, 0, proto n⟩ : GHAlgo), show 3 ≤ 5 by omega, admitted hn, ?_⟩⟩
  intro w hadm hsize
  refine ⟨solves_all w hadm hsize, ?_⟩
  obtain ⟨w, hw⟩ := w
  have hk : w.k = 3 := hadm.1
  have hwn : w.n = n := hsize
  subst hwn
  refine ⟨one_le_bits axes_ring_f2f w hn hk, ?_⟩
  have h := bitsOf_le axes_ring_f2f (proto w.n) w _ (stateBound axes_ring_f2f w hn hk)
  show bitsOf axes_ring_f2f (proto w.n) w ≤ 12 * Nat.log2 w.n + 12
  omega

end MobilityMatters.Survey.GrayHoleExploration.Rows.RingF2fUpper
