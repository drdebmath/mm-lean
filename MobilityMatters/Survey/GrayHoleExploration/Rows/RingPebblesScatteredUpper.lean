module

public import MobilityMatters.Formalization.Bound.GrayHoleExploration.RingPebblesScattered
public import MobilityMatters.Survey.GrayHoleExploration.RingCoords
public import Mathlib.Data.Nat.Pairing

@[expose] public section

/-!
# Four scattered agents with one pebble each explore a ring (hub task #6261)

One protocol for four agents that carry one pebble each explores every oriented ring with a
Byzantine black hole perpetually, from every choice of safe starts (also with common starts).

## Table: source → Lean name → status

| Source | Lean name | Status |
|---|---|---|
| [Goswami2025Perpetual] Thm 11 p. 10 (sufficiency) and Thm 12 p. 12, Remark 26 (common starts): 4 agents, one pebble each, `O(log n)` bits per agent | `ring_pebbles_scattered_upper` | PROVED (the row) |
| the protocol, its correctness, its memory | `proto`, `explores`, `stateBound` | DEFINED, PROVED, PROVED |
| [Goswami2025Perpetual] Cor. 24 p. 29: exploration while no agent is destroyed | inside `explores` | PROVED for this protocol, not for the protocol of the source |
| necessity of four agents (Thm 11, Thm 5 p. 6, Cor. 6) | — | NOT STATED here (hub tasks #6260, #6262) |

## The protocol

All agents know `n`, their identifier and the round number.  Offsets count clockwise from the start
`H` of agent 0.

1. **Agent 0 walks** (`walk`).  It drops its pebble at `H` and walks `n` steps clockwise and `n` steps
   back, forever.  Agents 1, 2 and 3 wait at their starts (`wait`).
2. **Agent 0 is missed.**  Agent 0 passes a waiting agent once in each half of its walk.  If it is
   missed in a clockwise half, the hole lies between `H` and the waiting agent, which walks clockwise
   to the pebble (`goP`); otherwise it walks counter-clockwise (`goM`).  Both walks are safe.
3. **Circle.**  When agents 1, 2 and 3 are together at `H` (`arr`), agents 1 and 2 circle clockwise and
   agent 3 waits at `H`.  Every three rounds agents 1 and 2 are together on a node and the pebble (the
   marker) lies on the node before it.  Agent 1 goes one node ahead; agent 2 fetches the marker, drops
   it one node further and joins agent 1.
4. **Both are destroyed.**  Then the hole is the node after the marker.  Agent 3 misses agent 1 when it
   should pass `H`, and walks clockwise to the marker (`rd`).
5. **Agent 2 misses agent 1.**  Then agent 2 stands on the hole, and leaves it.
6. **Agent 1 misses agent 2.**  Then the hole is one of two consecutive nodes `e`, `e + 1`.  Agent 1
   walks on clockwise to agent 3 and tells it (`cand`).  Agent 1 then avoids `e` and agent 3 avoids
   `e + 1`: one of them is right.  At the start of a lap one candidate is `H`, which is safe.
7. **Tour** (`fin`).  An agent goes back and forth on the `n - 1` nodes other than its candidate.

## Declared deviations

* The protocol differs from `PerpExplore-Scat-Pbl` (Sect. 5.1, App. 10).  There all four agents
  explore a segment each, and three of them then run `PerpExplore-Coloc-Pbl`; here one agent explores
  until it is lost.  The idea of stage 2 (a pebble one node behind) is that of the source.
* An agent tells its state to the agents at its node, `O(log n)` bits; the model has face-to-face
  messages.
* The memory `bits` counts the state of an agent; `2 log2 n + 10` bits suffice.
-/

namespace MobilityMatters.Survey.GrayHoleExploration.Rows.RingPebblesScatteredUpper

open MobilityMatters.Formalization MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GrayHole
open MobilityMatters.Survey.GrayHoleExploration.Models
open MobilityMatters.Survey.GrayHoleExploration.RingCoords

set_option linter.unusedSectionVars false

/-! ## The protocol -/

/-- The states of the agents. -/
inductive Q where
  | init0
  | walk (c : ℕ)
  | wait (i c : ℕ) (f : Bool)
  | goP (i : ℕ)
  | goM (i : ℕ)
  | arr (i : ℕ)
  | a2 (q : ℕ)
  | b2 (q : ℕ)
  | c2 (q : ℕ)
  | cand (c p : ℕ)
  | rd
  | fin (u : ℕ)
  deriving DecidableEq

/-- The state as a number. -/
def enc : Q → ℕ
  | .init0 => 0
  | .walk c => 16 * Nat.pair 0 c + 1
  | .wait i c false => 16 * Nat.pair i c + 2
  | .wait i c true => 16 * Nat.pair i c + 3
  | .goP i => 16 * Nat.pair 0 i + 4
  | .goM i => 16 * Nat.pair 0 i + 5
  | .arr i => 16 * Nat.pair 0 i + 6
  | .a2 q => 16 * Nat.pair 0 q + 7
  | .b2 q => 16 * Nat.pair 0 q + 8
  | .c2 q => 16 * Nat.pair 0 q + 9
  | .cand c p => 16 * Nat.pair c p + 10
  | .rd => 11
  | .fin u => 16 * Nat.pair 0 u + 12

/-- The state of a number. -/
def dec (s : ℕ) : Q :=
  if s % 16 = 0 then .init0 else
  if s % 16 = 1 then .walk (s / 16).unpair.2 else
  if s % 16 = 2 then .wait (s / 16).unpair.1 (s / 16).unpair.2 false else
  if s % 16 = 3 then .wait (s / 16).unpair.1 (s / 16).unpair.2 true else
  if s % 16 = 4 then .goP (s / 16).unpair.2 else
  if s % 16 = 5 then .goM (s / 16).unpair.2 else
  if s % 16 = 6 then .arr (s / 16).unpair.2 else
  if s % 16 = 7 then .a2 (s / 16).unpair.2 else
  if s % 16 = 8 then .b2 (s / 16).unpair.2 else
  if s % 16 = 9 then .c2 (s / 16).unpair.2 else
  if s % 16 = 10 then .cand (s / 16).unpair.1 (s / 16).unpair.2 else
  if s % 16 = 11 then .rd else .fin (s / 16).unpair.2

/-- `dec` inverts `enc` on states: for every state `q : Q`, decoding its encoding gives `q` back, `dec (enc q) = q`. No hypothesis is needed. -/
theorem dec_enc (q : Q) : dec (enc q) = q := by
  have k1 : ∀ c j : ℕ, j < 16 → (16 * c + j) % 16 = j := by intro c j hj; omega
  have k2 : ∀ c j : ℕ, j < 16 → (16 * c + j) / 16 = c := by intro c j hj; omega
  rcases q with _ | c | ⟨i, c, _ | _⟩ | i | i | i | q | q | q | ⟨c, p⟩ | _ | u <;>
    simp [enc, dec, k1, k2, Nat.unpair_pair]

/-- The state told by the agent `j`, if it is at the same node. -/
def saw (v : View) (j : ℕ) : Option Q := (v.mates.find? fun p => p.1 = j).map fun p => dec p.2

/-- One step of the tour of the `n - 1` nodes after a known hole; `u` is the clock of the tour. -/
def finGo (n u : ℕ) : Q × Option ℕ :=
  (.fin ((u + 1) % (2 * (n - 2))), if u < n - 2 then some 0 else some 1)

/-- The rule of the protocol: the new state and the move. -/
def rule (n : ℕ) : Q → View → Q × Option ℕ
  | .init0, _ => (.walk 1, some 0)
  | .walk c, _ => (.walk ((c + 1) % (2 * n)), if c < n then some 0 else some 1)
  | .wait i c f, v =>
    if 0 < v.pebbles then (.arr i, none)
    else if c = n then (if f = true then (.wait i (n + 1) false, none) else (.goP i, none))
    else if c = 0 then (if f = true then (.wait i 1 false, none) else (.goM i, none))
    else (.wait i ((c + 1) % (2 * n)) (f || (saw v 0).isSome), none)
  | .goP i, v => if 0 < v.pebbles then (.arr i, none) else (.goP i, some 0)
  | .goM i, v => if 0 < v.pebbles then (.arr i, none) else (.goM i, some 1)
  | .arr i, v =>
    if (i = 1 ∨ saw v 1 = some (.arr 1)) ∧ (i = 2 ∨ saw v 2 = some (.arr 2)) ∧
        (i = 3 ∨ saw v 3 = some (.arr 3)) then
      (if i = 1 then (.a2 0, some 0) else if i = 2 then (.b2 0, some 0) else (.c2 0, none))
    else (.arr i, none)
  | .a2 q, v =>
    if q % 3 = 0 then
      (if (saw v 2).isSome = true then (.a2 (q + 1), some 0)
      else if q = 0 then finGo n 1 else (.cand (q / 3 - 1) (q / 3 + 1), none))
    else (.a2 ((q + 1) % (3 * n)), none)
  | .b2 q, v =>
    if q % 3 = 0 then
      (if (saw v 1).isSome = true then (.b2 (q + 1), some 1) else (.fin 0, some 0))
    else (.b2 ((q + 1) % (3 * n)), some 0)
  | .c2 q, v =>
    match saw v 1 with
    | some (.cand c _) => finGo n (n - (c + 1) - 1)
    | some _ => (.c2 ((q + 1) % (3 * n)), none)
    | none => if q = 3 * n - 3 then (.rd, none) else (.c2 ((q + 1) % (3 * n)), none)
  | .cand c p, _ => if p = n then finGo n (n - c - 1) else (.cand c (p + 1), some 0)
  | .rd, v => if 0 < v.pebbles then finGo n (n - 2) else (.rd, some 0)
  | .fin u, _ => finGo n u

/-- The pebble operation depends on the state only. -/
def op : Q → PebOp
  | .init0 => .drop
  | .b2 q => if q % 3 = 1 then .pick else if q % 3 = 2 then .drop else .keep
  | _ => .keep

/-- **The protocol** for the ring of size `n`.  The message of an agent is its state. -/
def proto (n : ℕ) : Proto where
  init i := enc (if i = 0 then .init0 else .wait i 0 true)
  say s := s
  act s v := (enc (rule n (dec s) v).1, ⟨(rule n (dec s) v).2, none, op (dec s)⟩)

/-! ## Memory -/

/-- The counters of a state are at most `3n`. -/
def Small (n : ℕ) : Q → Prop
  | .init0 => True
  | .walk c => c ≤ 3 * n
  | .wait i c _ => i ≤ 3 * n ∧ c ≤ 3 * n
  | .goP i => i ≤ 3 * n
  | .goM i => i ≤ 3 * n
  | .arr i => i ≤ 3 * n
  | .a2 q => q < 3 * n
  | .b2 q => q < 3 * n
  | .c2 q => q < 3 * n
  | .cand c p => c ≤ 3 * n ∧ p ≤ n
  | .rd => True
  | .fin u => u ≤ 3 * n

/-- When `3 ≤ n` (`hn`), the tour state produced by `finGo n u` is small for every clock `u`: `Small n (finGo n u).1` holds, i.e. its `fin` counter is at most `3 * n`. -/
theorem small_finGo {n : ℕ} (hn : 3 ≤ n) (u : ℕ) : Small n (finGo n u).1 := by
  have := Nat.mod_lt (u + 1) (show 0 < 2 * (n - 2) by omega)
  simp only [finGo, Small]
  omega

/-- When `3 ≤ n` (`hn`) and `q` is small (`h : Small n q`), one step of `rule` preserves smallness for every view `v`: `Small n (rule n q v).1` holds for the resulting state. -/
theorem small_rule {n : ℕ} (hn : 3 ≤ n) (q : Q) (v : View) (h : Small n q) :
    Small n (rule n q v).1 := by
  have m3 : ∀ x, x % (3 * n) < 3 * n := fun x => Nat.mod_lt x (by omega)
  have m2 : ∀ x, x % (2 * n) ≤ 3 * n := fun x => by
    have := Nat.mod_lt x (show 0 < 2 * n by omega)
    omega
  have fg := small_finGo hn
  rcases q with _ | c | ⟨i, c, f⟩ | i | i | i | q | q | q | ⟨c, p⟩ | _ | u <;>
    simp only [rule] <;> simp only [Small] at h
  · simp only [Small]; omega
  · exact m2 _
  · split_ifs <;> simp only [Small] <;> first | omega | exact ⟨h.1, m2 _⟩
  · split_ifs <;> simp only [Small] <;> omega
  · split_ifs <;> simp only [Small] <;> omega
  · split_ifs <;> simp only [Small] <;> omega
  · split_ifs
    · simp only [Small]; omega
    · exact fg _
    · simp only [Small]; omega
    · exact m3 _
  · split_ifs
    · simp only [Small]; omega
    · simp only [Small]; omega
    · exact m3 _
  · split
    · exact fg _
    · exact m3 _
    · split_ifs
      · trivial
      · exact m3 _
  · split_ifs
    · exact fg _
    · simp only [Small]; omega
  · split_ifs
    · exact fg _
    · trivial
  · exact fg _

/-- When `1 ≤ n` (`hn`) and `a ≤ 3 * n` (`ha`) and `b ≤ 3 * n` (`hb`), the paired value fits the encoding block: `Nat.pair a b + 1 ≤ 16 * (n * n)`. -/
theorem pair_lt {n a b : ℕ} (hn : 1 ≤ n) (ha : a ≤ 3 * n) (hb : b ≤ 3 * n) :
    Nat.pair a b + 1 ≤ 16 * (n * n) := by
  have h1 := Nat.pair_lt_max_add_one_sq a b
  have h2 : max a b + 1 ≤ 4 * n := by omega
  have h3 : (max a b + 1) ^ 2 ≤ (4 * n) ^ 2 := Nat.pow_le_pow_left h2 2
  have h4 : (4 * n) ^ 2 = 16 * (n * n) := by ring
  omega

/-- When `3 ≤ n` (`hn`) and `q` is small (`h : Small n q`), its encoding is below the memory bound: `enc q < 256 * (n * n)`. -/
theorem enc_lt {n : ℕ} (hn : 3 ≤ n) (q : Q) (h : Small n q) : enc q < 256 * (n * n) := by
  have hnn : 1 ≤ n * n := Nat.mul_pos (by omega) (by omega)
  have key : ∀ a b, a ≤ 3 * n → b ≤ 3 * n → Nat.pair a b + 1 ≤ 16 * (n * n) :=
    fun a b => pair_lt (by omega)
  have k0 : ∀ b, b ≤ 3 * n → Nat.pair 0 b + 1 ≤ 16 * (n * n) := fun b => key 0 b (by omega)
  rcases q with _ | c | ⟨i, c, _ | _⟩ | i | i | i | q | q | q | ⟨c, p⟩ | _ | u <;>
    simp only [Small, enc] at h ⊢
  · omega
  · have := k0 c (by omega); omega
  · have := key i c h.1 (by omega); omega
  · have := key i c h.1 (by omega); omega
  · have := k0 i (by omega); omega
  · have := k0 i (by omega); omega
  · have := k0 i (by omega); omega
  · have := k0 q (by omega); omega
  · have := k0 q (by omega); omega
  · have := k0 q (by omega); omega
  · have := key c p h.1 (by omega); omega
  · omega
  · have := k0 u (by omega); omega

/-- In every run the states have counters at most `3n`. -/
theorem small_run {n m D k : ℕ} (hm : 3 ≤ m) (E : Env n D k) (hP : E.P = proto m)
    (c0 : Config n k) (h0 : ∀ i, ∃ q, c0.state i = enc q ∧ Small m q) :
    ∀ t i, ∃ q, (E.run c0 t).state i = enc q ∧ Small m q := by
  intro t
  induction t with
  | zero => exact h0
  | succ t ih =>
    intro i
    obtain ⟨q, hq, hg⟩ := ih i
    show ∃ q, (if E.honestUp t (E.run c0 t) i = true then (E.res t (E.run c0 t) i).1
      else (E.run c0 t).state i) = enc q ∧ Small m q
    split_ifs
    · refine ⟨_, ?_, small_rule hm q (E.view t (E.run c0 t) i) hg⟩
      unfold Env.res
      rw [hP, hq]
      simp only [proto, dec_enc]
    · exact ⟨q, hq, hg⟩

/-- `2 log2 n + 10` bits bound every state of a team of four. -/
theorem stateBound (axes : GHAxes) (w : GHInst) (hn : 3 ≤ w.n) (hk : w.k = 4) :
    StateBound axes (proto w.n) w (2 * Nat.log2 w.n + 10) := by
  intro ha B adv _ t i _
  obtain ⟨q, hq, hg⟩ := small_run hn (envOf axes w (proto w.n) B adv ha) rfl
    (initConfig axes.marking axes.pebbles (proto w.n) w.h w.start)
    (fun i => ⟨_, rfl, by
      have := i.isLt
      split_ifs <;> simp only [Small]
      omega⟩) t i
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

/-- The memory is at least one bit. -/
theorem one_le_bits (axes : GHAxes) (w : GHInst) (hn : 3 ≤ w.n) (hk : w.k = 4) :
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
  have h2 : 16 * Nat.pair 1 0 + 3 < 2 ^ 0 := h1
  norm_num at h2

/-! ## One round -/

/-- The setting: an oriented ring, no Byzantine agents, pebbles, the hole `z` steps after `nd H 0`. -/
structure Ctx {n D : ℕ} [NeZero n] (E : Env n D 4) (H z : ℕ) : Prop where
  hn : 3 ≤ n
  ring : OrientedRing E.G
  noByz : E.B = ∅
  tok : E.marking = .tokens
  prot : E.P = proto n
  hz1 : 1 ≤ z
  hz : z < n
  hg : E.g = nd H z

section Round

variable {n D : ℕ} [NeZero n] {E : Env n D 4} {H z t : ℕ} {c : Config n 4}

/-- Agent `i` is alive at `nd H p` in the state `s`. -/
def At (H : ℕ) (c : Config n 4) (i : Fin 4) (p : ℕ) (s : Q) : Prop :=
  c.alive i = true ∧ c.pos i = nd H p ∧ c.state i = enc s

/-- For offsets `a` and `b` each within `2 * n` of the other (`h1 : a < b + 2 * n` and `h2 : b < a + 2 * n`), the nodes `nd H a` and `nd H b` coincide exactly when `a = b`, or one offset is the other plus `n`: `a = b + n` or `b = a + n`. -/
theorem nd_eq {a b : ℕ} (h1 : a < b + 2 * n) (h2 : b < a + 2 * n) :
    (nd H a : Fin n) = nd H b ↔ a = b ∨ a = b + n ∨ b = a + n := by
  constructor
  · intro h
    by_cases h3 : b < a + n
    · by_cases h4 : a < b + n
      · by_cases h5 : a ≤ b
        · exact .inl (nd_inj h h5 h3)
        · exact .inl (nd_inj h.symm (by omega) h4).symm
      · refine .inr (.inl (nd_inj (n := n) (H := H) (a := b + n) (b := a) ?_ (by omega) (by omega)).symm)
        rw [nd_add_n]; exact h.symm
    · refine .inr (.inr (nd_inj (n := n) (H := H) (a := a + n) (b := b) ?_ (by omega) (by omega)).symm)
      rw [nd_add_n]; exact h
  · rintro (h | h | h)
    · rw [h]
    · rw [h, nd_add_n]
    · rw [h, nd_add_n]

/-- In the context `C` (with the hole `E.g = nd H z`, `1 ≤ z` and `z < n`), for an offset `p` with `p < 2 * n` (`hp`), `nd H p` is the hole exactly when `p = z` or `p = z + n`, the two representatives of the hole in this range. -/
theorem at_hole (C : Ctx E H z) {p : ℕ} (hp : p < 2 * n) :
    (nd H p : Fin n) = E.g ↔ p = z ∨ p = z + n := by
  have := C.hz1
  have := C.hz
  rw [C.hg, nd_eq (by omega) (by omega)]
  omega

/-- The predicate `At H c i p s` is periodic in the offset with period `n`: if agent `i` is at `nd H (p + n)` in state `s` (`h`), then it is also at `nd H p` in state `s`, since `nd H (p + n) = nd H p`. -/
theorem At.shift {i : Fin 4} {p : ℕ} {s : Q} (h : At H c i (p + n) s) : At H c i p s :=
  ⟨h.1, h.2.1.trans (nd_add_n _ _), h.2.2⟩

/-- In the context `C` (in particular with no Byzantine agents, `C.noByz`), agent `i` is up at round `t` in configuration `c` (`E.up t c i = true`) exactly when `i` is alive (`c.alive i = true`) and not both active and at the hole: `¬ (E.active t = true ∧ c.pos i = E.g)`. -/
theorem up_iff (C : Ctx E H z) {i : Fin 4} :
    E.up t c i = true ↔ c.alive i = true ∧ ¬ (E.active t = true ∧ c.pos i = E.g) := by
  simp only [Env.up, C.noByz, Bool.and_eq_true, Bool.or_eq_true, Finset.notMem_empty,
    decide_false, Bool.false_eq_true, false_or, Bool.not_eq_true', decide_eq_true_eq, not_and]
  refine and_congr_right fun _ => ?_
  cases E.active t <;> simp

/-- In the context `C` (in particular with `E.P = proto n`, `C.prot`), if agent `i`'s stored state is `enc s` (`hs : c.state i = enc s`), then its result at round `t` is the encoding of the state `rule n s (E.view t c i)` produces, together with that rule's move, no message, and the pebble operation `op s`. -/
theorem res_eq (C : Ctx E H z) {i : Fin 4} {s : Q} (hs : c.state i = enc s) :
    E.res t c i = (enc (rule n s (E.view t c i)).1,
      ⟨(rule n s (E.view t c i)).2, none, op s⟩) := by
  unfold Env.res
  rw [C.prot, hs]
  simp only [proto, dec_enc]

/-- In the context `C` (in particular with `E.P = proto n`, `C.prot`), the pebble operation in agent `i`'s result at round `t` depends only on the decoded stored state: `(E.res t c i).2.peb = op (dec (c.state i))`. -/
theorem res_op (C : Ctx E H z) (i : Fin 4) :
    (E.res t c i).2.peb = op (dec (c.state i)) := by
  unfold Env.res
  rw [C.prot]
  rfl

/-- The move `m` leads from the offset `p` to the offset `p'`. -/
def Mv (m : Option ℕ) (p p' : ℕ) : Prop :=
  (m = none ∧ p' = p) ∨ (m = some 0 ∧ p' = p + 1) ∨ (m = some 1 ∧ p = p' + 1)

/-- The move `none` (stay) witnesses `Mv none p p`: the resulting offset `p` is the same offset `p`. -/
theorem mv0 {p : ℕ} : Mv none p p := .inl ⟨rfl, rfl⟩
/-- The forward move `some 0` witnesses `Mv (some 0) p (p + 1)`: the resulting offset is one step ahead of `p`. -/
theorem mvF {p : ℕ} : Mv (some 0) p (p + 1) := .inr (.inl ⟨rfl, rfl⟩)
/-- The backward move `some 1` witnesses `Mv (some 1) (p + 1) p`: the resulting offset `p` is one step behind `p + 1`. -/
theorem mvB {p : ℕ} : Mv (some 1) (p + 1) p := .inr (.inr ⟨rfl, rfl⟩)

/-- In the context `C`, if agent `i` is at `nd H p` in state `s` (`h`), the rule gives `(s', m)` from `s` and `i`'s view (`hr`), and `m` leads from `p` to `p'` (`hm`), then the destination node of `i` in round `t` is `nd H p'`. -/
theorem dest_eq (C : Ctx E H z) {i : Fin 4} {p p' : ℕ} {s s' : Q} {m : Option ℕ}
    (h : At H c i p s) (hr : rule n s (E.view t c i) = (s', m)) (hm : Mv m p p') :
    (E.dest t c i).1 = nd H p' := by
  unfold Env.dest
  rw [ite_eq_right (by simp [C.noByz]), res_eq C h.2.2, hr, h.2.1]
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact move_fwd C.ring _ _ _
  · exact move_bwd C.ring _ _ _

/-- The hole is at one of the two offsets. -/
def Hit (n z p p' : ℕ) : Prop := p = z ∨ p = z + n ∨ p' = z ∨ p' = z + n

/-- An agent that does not meet an active hole follows the rule. -/
theorem live (C : Ctx E H z) {i : Fin 4} {p p' : ℕ} {s s' : Q} {m : Option ℕ}
    (h : At H c i p s) (hr : rule n s (E.view t c i) = (s', m)) (hm : Mv m p p')
    (h1 : p < 2 * n) (h2 : p' < 2 * n) (hh : E.active t = true → ¬ Hit n z p p') :
    At H (E.round t c) i p' s' := by
  have hu : E.up t c i = true := by
    refine (up_iff C).2 ⟨h.1, fun ⟨a, b⟩ => hh a ?_⟩
    rw [h.2.1, at_hole C h1] at b
    unfold Hit; omega
  have hd := dest_eq C h hr hm
  have hB : i ∉ E.B := by simp [C.noByz]
  refine ⟨?_, ?_, ?_⟩
  · have : E.active t = true → (E.dest t c i).1 ≠ E.g := by
      intro a b
      rw [hd, at_hole C h2] at b
      exact hh a (by unfold Hit; omega)
    simp only [Env.round, hu, hB, decide_false, Bool.false_or, Bool.true_and]
    cases ha : E.active t
    · rfl
    · simpa using this ha
  · simp only [Env.round, hu, ite_true]
    exact hd
  · simp only [Env.round, Env.honestUp, hu, hB, not_false_eq_true, decide_true, Bool.and_self,
      ite_true]
    rw [res_eq C h.2.2, hr]

/-- A dead agent stays dead for one round: if `c.alive i = false` (`h`), then `(E.round t c).alive i = false`. -/
theorem dead_next {i : Fin 4} (h : c.alive i = false) : (E.round t c).alive i = false := by
  simp [Env.round, Env.up, h]

/-- An agent at an active hole is destroyed. -/
theorem dieS (C : Ctx E H z) {i : Fin 4} {p : ℕ} {s : Q} (h : At H c i p s)
    (ha : E.active t = true) (hp : p = z ∨ p = z + n) : (E.round t c).alive i = false := by
  have := C.hz
  exact hole_kills (by simp [C.noByz]) ha
    (h.2.1.trans ((at_hole C (by omega)).2 hp))

/-- An agent that enters an active hole is destroyed. -/
theorem dieE (C : Ctx E H z) {i : Fin 4} {p p' : ℕ} {s s' : Q} {m : Option ℕ}
    (h : At H c i p s) (hr : rule n s (E.view t c i) = (s', m)) (hm : Mv m p p')
    (ha : E.active t = true) (hp : p' = z ∨ p' = z + n) : (E.round t c).alive i = false := by
  have := C.hz
  exact hole_kills_entering (by simp [C.noByz]) ha
    ((dest_eq C h hr hm).trans ((at_hole C (by omega)).2 hp))

/-! ### What an agent sees -/

/-- In the context `C`, a pair `x` belongs to `E.mates t c i` exactly when some agent `j` is distinct from `i`, is up at round `t`, is at the same node as `i`, and `x = (j.val, c.state j)`. -/
theorem mem_mates (C : Ctx E H z) {i : Fin 4} {x : ℕ × ℕ} :
    x ∈ E.mates t c i ↔
      ∃ j, j ≠ i ∧ E.up t c j = true ∧ c.pos j = c.pos i ∧ x = (j.val, c.state j) := by
  unfold Env.mates
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨j, -, hj⟩
    split_ifs at hj with h
    refine ⟨j, h.1, h.2.1, h.2.2, ?_⟩
    simp only [Env.sayOf, C.noByz, Finset.notMem_empty, ite_false, C.prot, proto,
      Option.map_some, Option.some.injEq] at hj
    exact hj.symm
  · rintro ⟨j, h1, h2, h3, rfl⟩
    refine ⟨j, List.mem_finRange j, ?_⟩
    rw [ite_eq_left ⟨h1, h2, h3⟩]
    simp [Env.sayOf, C.noByz, C.prot, proto]

/-- In the context `C`, if `i`'s view reports agent `j` in state `s` (`saw (E.view t c i) j.val = some s`), then `j ≠ i`, `j` is up at round `t`, `j` and `i` are at the same node, and `s = dec (c.state j)`. -/
theorem saw_spec (C : Ctx E H z) {i j : Fin 4} {s : Q}
    (h : saw (E.view t c i) j.val = some s) :
    j ≠ i ∧ E.up t c j = true ∧ c.pos j = c.pos i ∧ s = dec (c.state j) := by
  unfold saw at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨x, hx, rfl⟩ := h
  have h1 := List.find?_some hx
  obtain ⟨l, l1, l2, l3, rfl⟩ := (mem_mates C).1 (List.mem_of_find?_eq_some hx)
  have : l = j := Fin.ext (by simpa using h1)
  subst this
  exact ⟨l1, l2, l3, rfl⟩

/-- In the context `C`, if `j ≠ i` (`h1`), `j` is up at round `t` (`h2`), and `j` and `i` are at the same node (`h3`), then `i`'s view reports `j` in the decoded state `dec (c.state j)`. -/
theorem saw_up (C : Ctx E H z) {i j : Fin 4} (h1 : j ≠ i) (h2 : E.up t c j = true)
    (h3 : c.pos j = c.pos i) : saw (E.view t c i) j.val = some (dec (c.state j)) := by
  rcases hs : saw (E.view t c i) j.val with _ | s
  · unfold saw at hs
    rw [Option.map_eq_none_iff, List.find?_eq_none] at hs
    exact absurd (by simp) (hs _ ((mem_mates C).2 ⟨j, h1, h2, h3, rfl⟩))
  · rw [(saw_spec C hs).2.2.2]

/-- A mate at the same node, not at an active hole, is seen with its state. -/
theorem saw_at (C : Ctx E H z) {i j : Fin 4} {p p' : ℕ} {s s' : Q} (hi : At H c i p s)
    (hj : At H c j p' s') (hij : j ≠ i) (hp : p' = p ∨ p' = p + n ∨ p = p' + n) (hb : p' < 2 * n)
    (ha : E.active t = true → p' ≠ z ∧ p' ≠ z + n) :
    saw (E.view t c i) j.val = some s' := by
  rw [saw_up C hij, hj.2.2, dec_enc]
  · refine (up_iff C).2 ⟨hj.1, fun ⟨a, b⟩ => ?_⟩
    rw [hj.2.1, at_hole C hb] at b
    have := ha a
    omega
  · rw [hi.2.1, hj.2.1]
    rcases hp with h | h | h
    · rw [h]
    · rw [h, nd_add_n]
    · rw [h, nd_add_n]

/-- In the context `C`, a dead agent `j` (`c.alive j = false`) is seen by `i` as `none`, whatever their nodes. -/
theorem saw_dead (C : Ctx E H z) {i j : Fin 4} (h : c.alive j = false) :
    saw (E.view t c i) j.val = none := by
  rcases hs : saw (E.view t c i) j.val with _ | s
  · rfl
  · have := ((up_iff C).1 (saw_spec C hs).2.1).1
    rw [h] at this
    exact absurd this (by simp)

/-- In the context `C`, an agent `j` at a different node from `i` (`c.pos j ≠ c.pos i`) is seen by `i` as `none`. -/
theorem saw_far (C : Ctx E H z) {i j : Fin 4} (h : c.pos j ≠ c.pos i) :
    saw (E.view t c i) j.val = none := by
  rcases hs : saw (E.view t c i) j.val with _ | s
  · rfl
  · exact absurd (saw_spec C hs).2.2.1 h

/-- In the context `C`, if agent `j` is at `nd H p` in state `s'` (`hj`) and `i`'s view reports `j` as `s`, then `s = s'`. -/
theorem saw_state (C : Ctx E H z) {i j : Fin 4} {p : ℕ} {s s' : Q} (hj : At H c j p s')
    (h : saw (E.view t c i) j.val = some s) : s = s' := by
  rw [(saw_spec C h).2.2.2, hj.2.2, dec_enc]

/-! ### Pebbles -/

/-- One pebble lies on the ring, on `nd H m`. -/
def Peb (H : ℕ) (c : Config n 4) (m : ℕ) : Prop :=
  ∀ x, c.pebbles x = if x = nd H m then 1 else 0

/-- The agent does not touch the pebbles. -/
def Quiet (c : Config n 4) (i : Fin 4) : Prop :=
  c.alive i = true → op (dec (c.state i)) = .keep

/-- An agent `i` at `nd H p` in state `s` (`h`) whose state prescribes keeping pebbles (`op s = .keep`, `hs`) is quiet: whenever `i` is alive, `op (dec (c.state i)) = .keep`. -/
theorem At.quiet {i : Fin 4} {p : ℕ} {s : Q} (h : At H c i p s) (hs : op s = .keep) :
    Quiet c i := fun _ => by rw [h.2.2, dec_enc]; exact hs

/-- A dead agent `i` (`c.alive i = false`) is quiet vacuously: the premise `c.alive i = true` of `Quiet c i` never holds. -/
theorem quiet_dead {i : Fin 4} (h : c.alive i = false) : Quiet c i :=
  fun h' => absurd (h.symm.trans h') (by simp)

/-- In the context `C`, in particular with no Byzantine agents (`C.noByz`), agent `i` is honestly up at round `t` in configuration `c` (`E.honestUp t c i = true`) exactly when it is up (`E.up t c i = true`). -/
theorem honest_iff (C : Ctx E H z) {i : Fin 4} :
    E.honestUp t c i = true ↔ E.up t c i = true := by
  simp [Env.honestUp, C.noByz]

/-- In the context `C`, agent `i` drops a pebble at round `t` in configuration `c` (`E.drops t c i = true`) exactly when `i` is up, the operation prescribed by its decoded state `op (dec (c.state i))` is `.drop`, and `i` carries a pebble (`0 < c.carry i`). -/
theorem drops_iff (C : Ctx E H z) {i : Fin 4} :
    E.drops t c i = true ↔ E.up t c i = true ∧ op (dec (c.state i)) = .drop ∧ 0 < c.carry i := by
  simp only [Env.drops, C.tok, res_op C, Bool.and_eq_true, honest_iff C, decide_eq_true_eq]
  tauto

/-- In the context `C`, agent `i` wants to pick a pebble at round `t` in configuration `c` (`E.wantsPick t c i = true`) exactly when `i` is up and the operation prescribed by its decoded state `op (dec (c.state i))` is `.pick`. -/
theorem wants_iff (C : Ctx E H z) {i : Fin 4} :
    E.wantsPick t c i = true ↔ E.up t c i = true ∧ op (dec (c.state i)) = .pick := by
  simp only [Env.wantsPick, C.tok, res_op C, Bool.and_eq_true, honest_iff C, decide_eq_true_eq]
  tauto

/-- In the context `C`, if agent `i` is quiet in configuration `c` (`Quiet c i`, i.e. whenever `i` is alive its decoded state prescribes `.keep`), then at round `t` it does not drop, does not want to pick, and does not pick a pebble. -/
theorem quiet_ops (C : Ctx E H z) {i : Fin 4} (h : Quiet c i) :
    ¬ E.drops t c i = true ∧ ¬ E.wantsPick t c i = true ∧ ¬ E.picks t c i = true := by
  have hw : ¬ E.wantsPick t c i = true := by
    rw [wants_iff C]
    rintro ⟨h1, h2⟩
    rw [h ((up_iff C).1 h1).1] at h2
    cases h2
  refine ⟨?_, hw, ?_⟩
  · rw [drops_iff C]
    rintro ⟨h1, h2, -⟩
    rw [h ((up_iff C).1 h1).1] at h2
    cases h2
  · intro h1
    simp only [Env.picks, Bool.and_eq_true] at h1
    exact hw h1.1

/-- At most agent `b` satisfies `q`: if `q i` is false for every `i ≠ b`, then the number of agents in `Fin 4` satisfying `q` is `1` when `q b` holds and `0` otherwise. -/
theorem card_one (b : Fin 4) (q : Fin 4 → Prop) [DecidablePred q] (h : ∀ i, i ≠ b → ¬ q i) :
    (Finset.univ.filter q).card = if q b then 1 else 0 := by
  rw [Finset.card_filter]
  exact Finset.sum_eq_single b (fun i _ hi => ite_eq_right (h i hi))
    (fun hb => absurd (Finset.mem_univ b) hb)

/-- The pebbles after a round in which at most the agent `b` handles pebbles. -/
theorem peb_round (C : Ctx E H z) (b : Fin 4) (ho : ∀ i, i ≠ b → Quiet c i) (x : Fin n) :
    (E.round t c).pebbles x = if E.erasing t = true ∧ x = E.g then 0 else
      c.pebbles x + (if E.drops t c b = true ∧ c.pos b = x then 1 else 0)
        - (if E.picks t c b = true ∧ c.pos b = x then 1 else 0) := by
  show E.newPebbles t c x = _
  unfold Env.newPebbles
  rw [card_one b (fun i => E.drops t c i = true ∧ c.pos i = x)
      (fun i hi h => (quiet_ops C (ho i hi)).1 h.1),
    card_one b (fun i => E.picks t c i = true ∧ c.pos i = x)
      (fun i hi h => (quiet_ops C (ho i hi)).2.2 h.1)]

/-- Erasing at round `t` implies the hole is active at round `t`: `E.erasing t = true` gives `E.active t = true`. -/
theorem erasing_active (h : E.erasing t = true) : E.active t = true := by
  unfold Env.erasing at h
  unfold Env.active
  cases hh : E.hole <;> simp only [hh, Bool.and_eq_true] at h ⊢
  · exact h.1
  · exact h

/-- In the context `C`, if every agent is quiet in configuration `c`, the single pebble lies on `nd H m` (`Peb H c m`), `m < 2 * n`, and an active hole is not at `m` or `m + n`, then the pebble is still on `nd H m` after the round: `Peb H (E.round t c) m`. -/
theorem peb_stay (C : Ctx E H z) {m : ℕ} (hq : ∀ i, Quiet c i) (hP : Peb H c m) (hb : m < 2 * n)
    (hm : E.active t = true → m ≠ z ∧ m ≠ z + n) : Peb H (E.round t c) m := by
  intro x
  have h0 := quiet_ops (t := t) C (hq 0)
  rw [peb_round C 0 (fun i _ => hq i), hP x]
  have e1 : (if E.drops t c 0 = true ∧ c.pos 0 = x then 1 else 0) = 0 :=
    ite_eq_right (fun h => h0.1 h.1)
  have e2 : (if E.picks t c 0 = true ∧ c.pos 0 = x then 1 else 0) = 0 :=
    ite_eq_right (fun h => h0.2.2 h.1)
  rw [e1, e2]
  split_ifs with h1 h2 h2
  · have := hm (erasing_active h1.1)
    rw [h1.2] at h2
    have := (at_hole C hb).1 h2.symm
    omega
  · rfl
  · rfl
  · rfl

/-- In the context `C`, if every agent other than `2` is quiet, agent `2` is at `nd H p` in state `s` (`h`), `op s = .pick`, the single pebble lies on `nd H p`, `p < 2 * n`, and an active hole is not at `p` or `p + n`, then after the round no node carries a pebble and agent `2` carries one (`0 < (E.round t c).carry 2`). -/
theorem peb_pick (C : Ctx E H z) {p : ℕ} {s : Q} (hq : ∀ i, i ≠ 2 → Quiet c i)
    (h : At H c 2 p s) (hs : op s = .pick) (hP : Peb H c p) (hb : p < 2 * n)
    (hp : E.active t = true → p ≠ z ∧ p ≠ z + n) :
    (∀ x, (E.round t c).pebbles x = 0) ∧ 0 < (E.round t c).carry 2 := by
  have hu : E.up t c 2 = true := by
    refine (up_iff C).2 ⟨h.1, fun ⟨a, b⟩ => ?_⟩
    rw [h.2.1, at_hole C hb] at b
    have := hp a
    omega
  have hs' : op (dec (c.state 2)) = .pick := by rw [h.2.2, dec_enc]; exact hs
  have hk : E.picks t c 2 = true := by
    unfold Env.picks
    rw [(wants_iff C).2 ⟨hu, hs'⟩, Bool.true_and, decide_eq_true_eq, h.2.1, hP, ite_eq_left rfl,
      card_one 2 _ (fun i hi h' => (quiet_ops C (hq i hi)).2.1 h'.2.1),
      ite_eq_right (fun h' => absurd h'.1 (lt_irrefl _))]
    exact Nat.one_pos
  have hd : ¬ E.drops t c 2 = true := by
    rw [drops_iff C, hs']
    rintro ⟨-, h', -⟩
    cases h'
  constructor
  · intro x
    rw [peb_round C 2 hq, hP x, h.2.1]
    have e1 : (if E.drops t c 2 = true ∧ nd H p = x then 1 else 0) = 0 :=
      ite_eq_right (fun h => hd h.1)
    rw [e1]
    by_cases hx : x = nd H p
    · have e2 : (if E.picks t c 2 = true ∧ nd H p = x then 1 else 0) = 1 :=
        ite_eq_left ⟨hk, hx.symm⟩
      rw [ite_eq_left hx, e2]
      split_ifs <;> rfl
    · rw [ite_eq_right hx, Nat.zero_add, Nat.zero_sub]
      split_ifs <;> rfl
  · show 0 < c.carry 2 + (if E.picks t c 2 = true then 1 else 0) -
      (if E.drops t c 2 = true then 1 else 0)
    rw [ite_eq_left hk, ite_eq_right hd]
    omega

/-- In the context `C`, if every agent other than `b` is quiet, agent `b` is at `nd H p` in state `s` (`h`), `op s = .drop`, `b` carries a pebble (`0 < c.carry b`), no node carries a pebble before the round, `p < 2 * n`, and an active hole is not at `p` or `p + n`, then after the round the single pebble lies on `nd H p`: `Peb H (E.round t c) p`. -/
theorem peb_drop (C : Ctx E H z) {b : Fin 4} {p : ℕ} {s : Q} (hq : ∀ i, i ≠ b → Quiet c i)
    (h : At H c b p s) (hs : op s = .drop) (hc : 0 < c.carry b) (hP : ∀ x, c.pebbles x = 0)
    (hb : p < 2 * n) (hp : E.active t = true → p ≠ z ∧ p ≠ z + n) : Peb H (E.round t c) p := by
  have hu : E.up t c b = true := by
    refine (up_iff C).2 ⟨h.1, fun ⟨a, b⟩ => ?_⟩
    rw [h.2.1, at_hole C hb] at b
    have := hp a
    omega
  have hs' : op (dec (c.state b)) = .drop := by rw [h.2.2, dec_enc]; exact hs
  have hd : E.drops t c b = true := (drops_iff C).2 ⟨hu, hs', hc⟩
  have hk : ¬ E.picks t c b = true := by
    intro h'
    simp only [Env.picks, Bool.and_eq_true] at h'
    have := ((wants_iff C).1 h'.1).2
    rw [hs'] at this
    cases this
  intro x
  rw [peb_round C b hq, hP x, h.2.1]
  have e1 : (if E.picks t c b = true ∧ nd H p = x then 1 else 0) = 0 :=
    ite_eq_right (fun h => hk h.1)
  rw [e1]
  by_cases hx : x = nd H p
  · have : ¬ (E.erasing t = true ∧ x = E.g) := by
      rintro ⟨h1, h2⟩
      have := hp (erasing_active h1)
      have := (at_hole C hb).1 (hx.symm.trans h2)
      omega
    have e2 : (if E.drops t c b = true ∧ nd H p = x then 1 else 0) = 1 :=
      ite_eq_left ⟨hd, hx.symm⟩
    rw [ite_eq_right this, e2, ite_eq_left hx]
  · have e2 : (if E.drops t c b = true ∧ nd H p = x then 1 else 0) = 0 :=
      ite_eq_right (fun h => hx h.2.symm)
    rw [e2, ite_eq_right hx]
    split_ifs <;> rfl

/-- In the context `C`, if agent `i` is at `nd H p` in state `s` and the single pebble lies on `nd H m`, then `i`'s view at round `t` reports `1` pebble exactly when `nd H p = nd H m`, and `0` otherwise. -/
theorem view_peb (C : Ctx E H z) {i : Fin 4} {p m : ℕ} {s : Q} (h : At H c i p s)
    (hP : Peb H c m) :
    (E.view t c i).pebbles = if (nd H p : Fin n) = nd H m then 1 else 0 := by
  show (if E.marking = .tokens then c.pebbles (c.pos i) else 0) = _
  rw [ite_eq_left C.tok, hP, h.2.1]

/-- If `P` holds for each of the four agents `0`, `1`, `2` and `3`, then `P i` holds for every `i : Fin 4`. -/
theorem all4 {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ i, P i := by
  intro i
  match i with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | 3 => exact h3

/-- Agent 0 walks, or was destroyed while it walked. -/
def W0 (c : Config n 4) : Prop := ∃ k, c.state 0 = enc (.walk k)

/-- If agent `0` is in a walking state (`W0 c`, i.e. its stored state is `enc (.walk k)` for some `k`), then it is quiet in configuration `c`: its decoded state prescribes `.keep`. -/
theorem W0.quiet (h : W0 c) : Quiet c 0 := by
  obtain ⟨k, hk⟩ := h
  intro _
  rw [hk, dec_enc]
  rfl

/-- If agent `0` is in a walking state in `c` (`W0 c`, i.e. its stored state is `enc (.walk k)` for some `k`), then it is still in a walking state after one round: `W0 (E.round t c)`. -/
theorem W0.next (C : Ctx E H z) (h : W0 c) : W0 (E.round t c) := by
  obtain ⟨k, hk⟩ := h
  show ∃ k, (if E.honestUp t c 0 = true then (E.res t c 0).1 else c.state 0) = enc (.walk k)
  split_ifs
  · exact ⟨_, by rw [res_eq C hk]; rfl⟩
  · exact ⟨k, hk⟩

/-! ## The tour of an agent that knows the hole -/

/-- The position at the clock `u` on a path of length `L`, walked back and forth. -/
def tri (L u : ℕ) : ℕ := if u ≤ L then u else 2 * L - u

/-- Agent `i` tours the nodes other than the hole. -/
def Tour (H z : ℕ) (c : Config n 4) (i : Fin 4) (u : ℕ) : Prop :=
  u < 2 * (n - 2) ∧ At H c i (z + 1 + tri (n - 2) u) (.fin u)

/-- In the context `C`, if agent `i` is at `nd H p` in state `s` (`h`), `p` is the tour offset `z + 1 + tri (n - 2) u` up to adding `n` (`hp`), the tour clock satisfies `u < 2 * (n - 2)` (`hu`), and the rule sends `s` to `finGo n u` (`hr`), then in `E.round t c` agent `i` tours at clock `(u + 1) % (2 * (n - 2))`: `Tour H z (E.round t c) i ((u + 1) % (2 * (n - 2)))`. -/
theorem finGo_step (C : Ctx E H z) {i : Fin 4} {p u : ℕ} {s : Q} (h : At H c i p s)
    (hp : p = z + 1 + tri (n - 2) u ∨ p + n = z + 1 + tri (n - 2) u) (hu : u < 2 * (n - 2))
    (hr : rule n s (E.view t c i) = finGo n u) :
    Tour H z (E.round t c) i ((u + 1) % (2 * (n - 2))) := by
  have hn := C.hn
  have hz := C.hz
  have hz1 := C.hz1
  have h' : At H c i (z + 1 + tri (n - 2) u) s := by
    rcases hp with rfl | hp
    · exact h
    · exact ⟨h.1, by rw [← hp, nd_add_n]; exact h.2.1, h.2.2⟩
  have hm : (u + 1 < 2 * (n - 2) ∧ (u + 1) % (2 * (n - 2)) = u + 1) ∨
      (u + 1 = 2 * (n - 2) ∧ (u + 1) % (2 * (n - 2)) = 0) := by
    rcases Nat.lt_or_ge (u + 1) (2 * (n - 2)) with h1 | h1
    · exact .inl ⟨h1, Nat.mod_eq_of_lt h1⟩
    · have : u + 1 = 2 * (n - 2) := by omega
      exact .inr ⟨this, by rw [this, Nat.mod_self]⟩
  refine ⟨Nat.mod_lt _ (by omega), live C h' hr ?_ ?_ ?_ ?_⟩
  · unfold Mv tri
    rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2] <;> split_ifs <;>
      simp only [false_and, false_or, true_and, Option.some.injEq,
        zero_ne_one, one_ne_zero, or_false] <;> omega
  · unfold tri; split_ifs <;> omega
  · unfold tri; rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2] <;> split_ifs <;> omega
  · intro _
    unfold Hit tri
    rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2] <;> split_ifs <;> omega

/-- Some agent tours the nodes other than the hole. -/
def Good (H z : ℕ) (c : Config n 4) : Prop := ∃ i u, Tour H z c i u

/-- In the context `C`, if agent `i` is at `nd H p` in state `s` (`h`), `p` is `z + 1 + u` up to adding `n` (`hp`), `u ≤ n - 2` (`hu`, so the tour offset is on the first leg, where `tri (n - 2) u = u`), and the rule sends `s` to `finGo n u` (`hr`), then some agent tours in `E.round t c`: `Good H z (E.round t c)`. -/
theorem good_of (C : Ctx E H z) {i : Fin 4} {p u : ℕ} {s : Q} (h : At H c i p s)
    (hp : p = z + 1 + u ∨ p + n = z + 1 + u) (hu : u ≤ n - 2)
    (hr : rule n s (E.view t c i) = finGo n u) : Good H z (E.round t c) := by
  have hn := C.hn
  exact ⟨i, _, finGo_step C h (by unfold tri; rw [ite_eq_left hu]; exact hp) (by omega) hr⟩

/-! ## Stage 2: agents 1 and 2 circle with the marker, agent 3 waits -/

/-- Agents 1 and 2 are together, the marker lies one node behind. -/
structure N0 (H : ℕ) (c : Config n 4) (w : ℕ) : Prop where
  hw : w < n
  w0 : W0 c
  a : At H c 1 (w + 1) (.a2 (3 * w))
  b : At H c 2 (w + 1) (.b2 (3 * w))
  d : At H c 3 0 (.c2 (3 * w))
  peb : Peb H c w

/-- Agent 1 is ahead, agent 2 is at the marker. -/
structure N1 (H : ℕ) (c : Config n 4) (w : ℕ) : Prop where
  hw : w < n
  w0 : W0 c
  a : At H c 1 (w + 2) (.a2 (3 * w + 1))
  b : At H c 2 w (.b2 (3 * w + 1))
  d : At H c 3 0 (.c2 (3 * w + 1))
  peb : Peb H c w

/-- Agent 1 is ahead, agent 2 carries the marker. -/
structure N2 (H : ℕ) (c : Config n 4) (w : ℕ) : Prop where
  hw : w < n
  w0 : W0 c
  a : At H c 1 (w + 2) (.a2 (3 * w + 2))
  b : At H c 2 (w + 1) (.b2 (3 * w + 2))
  d : At H c 3 0 (.c2 (3 * w + 2))
  peb : ∀ x, c.pebbles x = 0
  car : 0 < c.carry 2

/-- An agent was destroyed in stage 2; within `m` rounds some agent knows the hole. -/
inductive Doom (H z : ℕ) (c : Config n 4) (m : ℕ) : Prop
  | x1 (w : ℕ) (hw : w < n) (hz : w + 2 = z ∨ w + 2 = z + n) (w0 : W0 c) (a : c.alive 1 = false)
      (b : At H c 2 w (.b2 (3 * w + 1))) (d : At H c 3 0 (.c2 (3 * w + 1))) (peb : Peb H c w)
      (hm : 7 * n + 8 ≤ m)
  | x2 (w : ℕ) (hw : w < n) (hz : w + 2 = z ∨ w + 2 = z + n) (w0 : W0 c) (a : c.alive 1 = false)
      (b : At H c 2 (w + 1) (.b2 (3 * w + 2))) (d : At H c 3 0 (.c2 (3 * w + 2)))
      (peb : ∀ x, c.pebbles x = 0) (car : 0 < c.carry 2) (hm : 7 * n + 7 ≤ m)
  | x0 (w : ℕ) (hz : w + 1 = z) (w0 : W0 c) (a : c.alive 1 = false)
      (b : At H c 2 (w + 1) (.b2 (3 * w))) (d : At H c 3 0 (.c2 (3 * w))) (peb : Peb H c w)
      (hm : 7 * n + 6 ≤ m)
  | y1 (w k : ℕ) (hw : w < n) (hk : k = 1 ∨ k = 2) (hz : z = w ∨ z = w + 1)
      (b : c.alive 2 = false) (a : At H c 1 (w + 2) (.a2 (3 * w + k)))
      (d : At H c 3 0 (.c2 (3 * w + k))) (hm : n + 7 ≤ m + k)
  | y3 (w : ℕ) (hw : w + 1 < n) (hz : z = w ∨ z = w + 1)
      (b : c.alive 2 = false) (a : At H c 1 (w + 2) (.a2 (3 * w + 3)))
      (d : At H c 3 0 (.c2 (3 * w + 3))) (hm : n + 4 ≤ m)
  | y0 (hz : z + 1 = n) (b : c.alive 2 = false) (a : At H c 1 1 (.a2 0)) (hm : 1 ≤ m)
  | yc (e p : ℕ) (hp : e + 2 ≤ p) (hpn : p ≤ n) (hz : z = e ∨ z = e + 1)
      (b : c.alive 2 = false) (a : At H c 1 p (.cand e p))
      (d : At H c 3 0 (.c2 (p + 2 * e + 2))) (hm : n + 1 ≤ m + p)
  | dd (r q : ℕ) (hz : z = r + 1) (hq : q < 3 * n) (w0 : W0 c) (a : c.alive 1 = false)
      (b : c.alive 2 = false) (d : At H c 3 0 (.c2 q)) (peb : Peb H c r)
      (hm : (q ≤ 3 * n - 3 ∧ 4 * n ≤ m + q) ∨ (3 * n - 3 < q ∧ 7 * n ≤ m + q))
  | rd (r p : ℕ) (hz : z = r + 1) (hp : p ≤ r) (w0 : W0 c) (a : c.alive 1 = false)
      (b : c.alive 2 = false) (d : At H c 3 p .rd) (peb : Peb H c r) (hm : r + 1 ≤ m + p)

/-- Agent 3 waits on, unless it is told the hole, or misses agent 1 at the end of a lap. -/
theorem cstep (C : Ctx E H z) {q q' : ℕ} (h : At H c 3 0 (.c2 q)) (hq : q' = (q + 1) % (3 * n))
    (h1 : q = 3 * n - 3 → ∃ x, saw (E.view t c 3) 1 = some x)
    (h2 : ∀ a b, saw (E.view t c 3) 1 ≠ some (.cand a b)) :
    At H (E.round t c) 3 0 (.c2 q') := by
  have hz1 := C.hz1
  have hn := C.hn
  subst hq
  refine live C h ?_ mv0 (by omega) (by omega) (fun _ => by unfold Hit; omega)
  simp only [rule]
  rcases hs : saw (E.view t c 3) 1 with _ | x
  · have : q ≠ 3 * n - 3 := fun h' => by
      obtain ⟨x, hx⟩ := h1 h'
      rw [hs] at hx
      cases hx
    simp [this]
  · cases x <;> first | rfl | exact absurd hs (h2 _ _)

/-- In the context `C`, if agent `3` is at `nd H 0` in state `.c2 q` (`h`), `q'` is the successor of `q` modulo `3 * n` (`hq`), agent `1` is at `nd H p` in state `.a2 r` (`ha`), and at the end of a lap (`q = 3 * n - 3`) agent `1` is at `nd H n` (`hp`, so agent `3` sees it), then agent `3` stays at `nd H 0` in state `.c2 q'` in `E.round t c`. -/
theorem cstep_a (C : Ctx E H z) {q q' p r : ℕ} (h : At H c 3 0 (.c2 q))
    (hq : q' = (q + 1) % (3 * n)) (ha : At H c 1 p (.a2 r)) (hp : q = 3 * n - 3 → p = n) :
    At H (E.round t c) 3 0 (.c2 q') := by
  have hz1 := C.hz1
  have hz := C.hz
  refine cstep C h hq (fun h' => ⟨_, saw_at C (j := 1) h ha (by decide) ?_ ?_ ?_⟩) ?_
  · have := hp h'; omega
  · have := hp h'; omega
  · have := hp h'; omega
  · intro a b hs
    have := saw_state C (j := 1) ha hs
    cases this

/-- In the context `C`, if agent `3` is at `nd H 0` in state `.c2 q` (`h`), `q'` is the successor of `q` modulo `3 * n` (`hq`), agent `1` is dead (`ha : c.alive 1 = false`, so agent `3` sees no `.cand` state from it), and `q` is not the end of a lap (`hp : q ≠ 3 * n - 3`), then agent `3` stays at `nd H 0` in state `.c2 q'` in `E.round t c`. -/
theorem cstep_d (C : Ctx E H z) {q q' : ℕ} (h : At H c 3 0 (.c2 q))
    (hq : q' = (q + 1) % (3 * n)) (ha : c.alive 1 = false) (hp : q ≠ 3 * n - 3) :
    At H (E.round t c) 3 0 (.c2 q') := by
  refine cstep C h hq (fun h' => absurd h' hp) ?_
  intro a b hs
  cases hs.symm.trans (saw_dead C (j := 1) ha)

/-- If `a < N`, then the successor `a + 1` either stays below `N`, in which case `(a + 1) % N = a + 1`, or equals `N`, in which case `(a + 1) % N = 0`. -/
theorem mod_next {a N : ℕ} (h : a < N) :
    (a + 1 < N ∧ (a + 1) % N = a + 1) ∨ (a + 1 = N ∧ (a + 1) % N = 0) := by
  rcases Nat.lt_or_ge (a + 1) N with h1 | h1
  · exact .inl ⟨h1, Nat.mod_eq_of_lt h1⟩
  · have : a + 1 = N := by omega
    exact .inr ⟨this, by rw [this, Nat.mod_self]⟩

/-- Agent `2` in state `.b2 (3 * w)` keeps the pebbles: `op (.b2 (3 * w)) = .keep`, since the counter is divisible by `3`. -/
theorem op_b0 {w : ℕ} : op (.b2 (3 * w)) = .keep := by
  simp only [op]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
/-- Agent `2` in state `.b2 (3 * w + 1)` picks up the pebble: `op (.b2 (3 * w + 1)) = .pick`, since the counter is `1` modulo `3`. -/
theorem op_b1 {w : ℕ} : op (.b2 (3 * w + 1)) = .pick := by
  simp only [op]; rw [ite_eq_left (by omega)]
/-- Agent `2` in state `.b2 (3 * w + 2)` drops the pebble: `op (.b2 (3 * w + 2)) = .drop`, since the counter is `2` modulo `3`. -/
theorem op_b2 {w : ℕ} : op (.b2 (3 * w + 2)) = .drop := by
  simp only [op]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]

/-- For a counter `q` not divisible by `3` (`h`), agent `1` in state `.a2 q` advances the counter modulo `3 * n` and does not move, whatever the view `v`: `rule n (.a2 q) v = (.a2 ((q + 1) % (3 * n)), none)`. -/
theorem rule_a (n : ℕ) {q : ℕ} (v : View) (h : q % 3 ≠ 0) :
    rule n (.a2 q) v = (.a2 ((q + 1) % (3 * n)), none) := by
  simp only [rule]; rw [ite_eq_right h]
/-- For a counter `q` not divisible by `3` (`h`), agent `2` in state `.b2 q` advances the counter modulo `3 * n` and moves one step clockwise (`some 0`), whatever the view `v`: `rule n (.b2 q) v = (.b2 ((q + 1) % (3 * n)), some 0)`. -/
theorem rule_b (n : ℕ) {q : ℕ} (v : View) (h : q % 3 ≠ 0) :
    rule n (.b2 q) v = (.b2 ((q + 1) % (3 * n)), some 0) := by
  simp only [rule]; rw [ite_eq_right h]

/-- In the context `C`, if the configuration is in stage `N0 H c w` (`h`: `w < n`, agent `0` walks, agents `1` and `2` are together at `nd H (w + 1)` in states `.a2 (3 * w)` and `.b2 (3 * w)`, agent `3` is at `nd H 0` in state `.c2 (3 * w)`, and the pebble lies at `nd H w`), then after one round the configuration is either in stage `N1 H (E.round t c) w` or a doom configuration, `Doom H z (E.round t c) (7 * n + 8)`, in which some agent knows the hole within `7 * n + 8` rounds. -/
theorem n0_step (C : Ctx E H z) {w : ℕ} (h : N0 H c w) :
    N1 H (E.round t c) w ∨ Doom H z (E.round t c) (7 * n + 8) := by
  have hz1 := C.hz1
  have hz := C.hz
  have hn := C.hn
  have hw := h.hw
  have h3 : 3 * w % 3 = 0 := by omega
  have qt : ∀ i, Quiet c i := all4 h.w0.quiet (h.a.quiet rfl) (h.b.quiet op_b0) (h.d.quiet rfl)
  have w0' := h.w0.next (t := t) C
  have hd : At H (E.round t c) 3 0 (.c2 (3 * w + 1)) :=
    cstep_a C h.d (Nat.mod_eq_of_lt (by omega)).symm h.a (by omega)
  by_cases hs : E.active t = true ∧ w + 1 = z
  · obtain ⟨ha, hs⟩ := hs
    exact .inr (.dd w (3 * w + 1) hs.symm (by omega) w0' (dieS C h.a ha (.inl hs))
      (dieS C h.b ha (.inl hs)) hd
      (peb_stay C qt h.peb (by omega) (by omega)) (by omega))
  · have hsafe : E.active t = true → w + 1 ≠ z ∧ w + 1 ≠ z + n := fun ha =>
      ⟨fun h' => hs ⟨ha, h'⟩, by omega⟩
    have ra : rule n (.a2 (3 * w)) (E.view t c 1) = (.a2 (3 * w + 1), some 0) := by
      have := saw_at C (j := 2) h.a h.b (by decide) (.inl rfl) (by omega) hsafe
      simp only [rule]
      rw [ite_eq_left h3, show saw (E.view t c 1) 2 = _ from this]
      rfl
    have rb : rule n (.b2 (3 * w)) (E.view t c 2) = (.b2 (3 * w + 1), some 1) := by
      have := saw_at C (j := 1) h.b h.a (by decide) (.inl rfl) (by omega) hsafe
      simp only [rule]
      rw [ite_eq_left h3, show saw (E.view t c 2) 1 = _ from this]
      rfl
    by_cases ha : E.active t = true
    · have hs' := hsafe ha
      by_cases h2 : w + 2 = z ∨ w + 2 = z + n
      · exact .inr (.x1 w hw h2 w0' (dieE C h.a ra mvF ha h2)
          (live C h.b rb mvB (by omega) (by omega) (fun _ => by unfold Hit; omega)) hd
          (peb_stay C qt h.peb (by omega) (by omega)) le_rfl)
      · have a' := live C h.a ra mvF (by omega) (by omega) (fun _ => by unfold Hit; omega)
        by_cases h4 : w = z
        · exact .inr (.y1 w 1 hw (.inl rfl) (.inl h4.symm) (dieE C h.b rb mvB ha (.inl h4))
            a' hd (by omega))
        · exact .inl ⟨hw, w0', a',
            live C h.b rb mvB (by omega) (by omega) (fun _ => by unfold Hit; omega), hd,
            peb_stay C qt h.peb (by omega) (by omega)⟩
    · exact .inl ⟨hw, w0', live C h.a ra mvF (by omega) (by omega) (fun h' => absurd h' ha),
        live C h.b rb mvB (by omega) (by omega) (fun h' => absurd h' ha), hd,
        peb_stay C qt h.peb (by omega) (fun h' => absurd h' ha)⟩

theorem n1_step (C : Ctx E H z) {w : ℕ} (h : N1 H c w) :
    N2 H (E.round t c) w ∨ Doom H z (E.round t c) (7 * n + 8) := by
  have hz1 := C.hz1
  have hz := C.hz
  have hn := C.hn
  have hw := h.hw
  have hmod : (3 * w + 1 + 1) % (3 * n) = 3 * w + 2 := Nat.mod_eq_of_lt (by omega)
  have qt : ∀ i : Fin 4, i ≠ 2 → Quiet c i :=
    all4 (fun _ => h.w0.quiet) (fun _ => h.a.quiet rfl) (fun h' => absurd rfl h')
      (fun _ => h.d.quiet rfl)
  have w0' := h.w0.next (t := t) C
  have hd : At H (E.round t c) 3 0 (.c2 (3 * w + 2)) := cstep_a C h.d hmod.symm h.a (by omega)
  have ra := rule_a n (q := 3 * w + 1) (E.view t c 1) (by omega)
  have rb := rule_b n (q := 3 * w + 1) (E.view t c 2) (by omega)
  rw [hmod] at ra rb
  by_cases ha : E.active t = true
  · by_cases h2 : w + 2 = z ∨ w + 2 = z + n
    · obtain ⟨p1, p2⟩ := peb_pick (t := t) C qt h.b op_b1 h.peb (by omega) (by omega)
      exact .inr (.x2 w hw h2 w0' (dieS C h.a ha h2)
        (live C h.b rb mvF (by omega) (by omega) (fun _ => by unfold Hit; omega)) hd p1 p2
        (by omega))
    · have a' := live C h.a ra mv0 (by omega) (by omega) (fun _ => by unfold Hit; omega)
      by_cases h4 : w = z
      · exact .inr (.y1 w 2 hw (.inr rfl) (.inl h4.symm) (dieS C h.b ha (.inl h4)) a' hd
          (by omega))
      · by_cases h5 : w + 1 = z
        · exact .inr (.y1 w 2 hw (.inr rfl) (.inr h5.symm) (dieE C h.b rb mvF ha (.inl h5)) a' hd
            (by omega))
        · obtain ⟨p1, p2⟩ := peb_pick (t := t) C qt h.b op_b1 h.peb (by omega) (by omega)
          exact .inl ⟨hw, w0', a',
            live C h.b rb mvF (by omega) (by omega) (fun _ => by unfold Hit; omega), hd, p1, p2⟩
  · obtain ⟨p1, p2⟩ := peb_pick (t := t) C qt h.b op_b1 h.peb (by omega)
      (fun h' => absurd h' ha)
    exact .inl ⟨hw, w0', live C h.a ra mv0 (by omega) (by omega) (fun h' => absurd h' ha),
      live C h.b rb mvF (by omega) (by omega) (fun h' => absurd h' ha), hd, p1, p2⟩

theorem Peb.shift {m : ℕ} (h : Peb H c (m + n)) : Peb H c m := by
  intro x
  rw [h x, nd_add_n]

theorem n2_step (C : Ctx E H z) {w : ℕ} (h : N2 H c w) :
    N0 H (E.round t c) ((w + 1) % n) ∨ Doom H z (E.round t c) (7 * n + 8) := by
  have hz1 := C.hz1
  have hz := C.hz
  have hn := C.hn
  have hw := h.hw
  have qt : ∀ i : Fin 4, i ≠ 2 → Quiet c i :=
    all4 (fun _ => h.w0.quiet) (fun _ => h.a.quiet rfl) (fun h' => absurd rfl h')
      (fun _ => h.d.quiet rfl)
  have w0' := h.w0.next (t := t) C
  have hd : At H (E.round t c) 3 0 (.c2 ((3 * w + 2 + 1) % (3 * n))) :=
    cstep_a C h.d rfl h.a (by omega)
  have ra := rule_a n (q := 3 * w + 2) (E.view t c 1) (by omega)
  have rb := rule_b n (q := 3 * w + 2) (E.view t c 2) (by omega)
  have hq := mod_next (show 3 * w + 2 < 3 * n by omega)
  have fin : (E.active t = true → w + 1 ≠ z ∧ w + 2 ≠ z ∧ w + 2 ≠ z + n) →
      N0 H (E.round t c) ((w + 1) % n) := by
    intro hs
    have a' := live C h.a ra mv0 (by omega) (by omega)
      (fun ha => by have := hs ha; unfold Hit; omega)
    have b' := live C h.b rb mvF (by omega) (by omega)
      (fun ha => by have := hs ha; unfold Hit; omega)
    have p' := peb_drop (t := t) C qt h.b op_b2 h.car h.peb (by omega)
      (fun ha => by have := hs ha; omega)
    rcases hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h2] at a' b' hd
      rw [Nat.mod_eq_of_lt (by omega)]
      exact ⟨by omega, w0', a', b', hd, p'⟩
    · rw [h2] at a' b' hd
      have hwn : w + 1 = n := by omega
      rw [hwn, Nat.mod_self]
      have e1 : w + 2 = 1 + n := by omega
      have e2 : w + 1 = 0 + n := by omega
      have e3 : w + 1 + 1 = 1 + n := by omega
      rw [e1] at a'
      rw [e3] at b'
      rw [e2] at p'
      exact ⟨by omega, w0', a'.shift, b'.shift, hd, p'.shift⟩
  by_cases ha : E.active t = true
  · by_cases h2 : w + 2 = z ∨ w + 2 = z + n
    · have p' := peb_drop (t := t) C qt h.b op_b2 h.car h.peb (by omega) (by omega)
      have a' := dieS C h.a ha h2
      have b' := dieE C h.b rb mvF ha h2
      rcases hq with ⟨h1, h4⟩ | ⟨h1, h4⟩
      · exact .inr (.dd (w + 1) _ (by omega) (by omega) w0' a' b' hd p' (by omega))
      · have e2 : w + 1 = 0 + n := by omega
        rw [e2] at p'
        exact .inr (.dd 0 _ (by omega) (by omega) w0' a' b' hd p'.shift (by omega))
    · by_cases h5 : w + 1 = z
      · have a' := live C h.a ra mv0 (by omega) (by omega) (fun _ => by unfold Hit; omega)
        have e : (3 * w + 2 + 1) % (3 * n) = 3 * w + 3 := by omega
        rw [e] at a' hd
        exact .inr (.y3 w (by omega) (.inr h5.symm) (dieS C h.b ha (.inl h5)) a' hd (by omega))
      · exact .inl (fin fun _ => by omega)
  · exact .inl (fin fun h' => absurd h' ha)

theorem doom_step (C : Ctx E H z) {m : ℕ} (h : Doom H z c (m + 1)) :
    Doom H z (E.round t c) m ∨ Good H z (E.round t c) := by
  have hz1 := C.hz1
  have hz' := C.hz
  have hn := C.hn
  rcases h with ⟨w, hw, hz, w0, a, b, d, peb, hm⟩ | ⟨w, hw, hz, w0, a, b, d, peb, car, hm⟩ |
    ⟨w, hz, w0, a, b, d, peb, hm⟩ | ⟨w, k, hw, hk, hz, b, a, d, hm⟩ | ⟨w, hw, hz, b, a, d, hm⟩ |
    ⟨hz, b, a, hm⟩ | ⟨e, p, hp, hpn, hz, b, a, d, hm⟩ | ⟨r, q, hz, hq, w0, a, b, d, peb, hm⟩ |
    ⟨r, p, hz, hp, w0, a, b, d, peb, hm⟩
  · -- agent 2 fetches the marker
    have hmod : (3 * w + 1 + 1) % (3 * n) = 3 * w + 2 := Nat.mod_eq_of_lt (by omega)
    have rb := rule_b n (q := 3 * w + 1) (E.view t c 2) (by omega)
    rw [hmod] at rb
    obtain ⟨p1, p2⟩ := peb_pick (t := t) C
      (all4 (fun _ => w0.quiet) (fun _ => quiet_dead a) (fun h' => absurd rfl h')
        (fun _ => d.quiet rfl)) b op_b1 peb (by omega) (by omega)
    exact .inl (.x2 w hw hz (w0.next C) (dead_next a)
      (live C b rb mvF (by omega) (by omega) (fun _ => by unfold Hit; omega))
      (cstep_d C d hmod.symm a (by omega)) p1 p2 (by omega))
  · -- agent 2 drops it and enters the hole
    have rb := rule_b n (q := 3 * w + 2) (E.view t c 2) (by omega)
    have hd : At H (E.round t c) 3 0 (.c2 ((3 * w + 2 + 1) % (3 * n))) :=
      cstep_d C d rfl a (by omega)
    have p' := peb_drop (t := t) C
      (all4 (fun _ => w0.quiet) (fun _ => quiet_dead a) (fun h' => absurd rfl h')
        (fun _ => d.quiet rfl)) b op_b2 car peb (by omega) (by omega)
    have hq := mod_next (show 3 * w + 2 < 3 * n by omega)
    by_cases ha : E.active t = true
    · have b' := dieE C b rb mvF ha hz
      rcases hq with ⟨h1, h4⟩ | ⟨h1, h4⟩
      · exact .inl (.dd (w + 1) _ (by omega) (by omega) (w0.next C) (dead_next a) b' hd p'
          (by omega))
      · have e2 : w + 1 = 0 + n := by omega
        rw [e2] at p'
        exact .inl (.dd 0 _ (by omega) (by omega) (w0.next C) (dead_next a) b' hd p'.shift
          (by omega))
    · have b' := live C b rb mvF (by omega) (by omega) (fun h' => absurd h' ha)
      rcases hq with ⟨h1, h4⟩ | ⟨h1, h4⟩
      · rw [h4] at b' hd
        exact .inl (.x0 (w + 1) (by omega) (w0.next C) (dead_next a) b' hd p' (by omega))
      · have e2 : w + 1 = 0 + n := by omega
        have e3 : w + 1 + 1 = 0 + 1 + n := by omega
        rw [h4] at b' hd
        rw [e2] at p'
        rw [e3] at b'
        exact .inl (.x0 0 (by omega) (w0.next C) (dead_next a) b'.shift hd p'.shift (by omega))
  · -- agent 2 stands on the hole and misses agent 1
    by_cases ha : E.active t = true
    · refine .inl (.dd w (3 * w + 1) hz.symm (by omega) (w0.next C) (dead_next a)
        (dieS C b ha (.inl hz)) (cstep_d C d (Nat.mod_eq_of_lt (by omega)).symm a (by omega))
        (peb_stay C (all4 w0.quiet (quiet_dead a) (b.quiet op_b0) (d.quiet rfl)) peb (by omega)
          (by omega)) (by omega))
    · have rb : rule n (.b2 (3 * w)) (E.view t c 2) = (.fin 0, some 0) := by
        simp only [rule]
        rw [ite_eq_left (by omega), show saw (E.view t c 2) 1 = none from saw_dead C (j := 1) a]
        rfl
      have := live C b rb mvF (by omega) (by omega) (fun h' => absurd h' ha)
      refine .inr ⟨2, 0, by omega, ?_⟩
      have e : z + 1 + tri (n - 2) 0 = w + 1 + 1 := by unfold tri; rw [ite_eq_left (by omega)]; omega
      rw [e]
      exact this
  · -- agent 1 waits for agent 2
    have ra := rule_a n (q := 3 * w + k) (E.view t c 1) (by omega)
    have a' := live C a ra mv0 (by omega) (by omega) (fun _ => by unfold Hit; omega)
    have d' : At H (E.round t c) 3 0 (.c2 ((3 * w + k + 1) % (3 * n))) :=
      cstep_a C d rfl a (by omega)
    rcases hk with rfl | rfl
    · have e : (3 * w + 1 + 1) % (3 * n) = 3 * w + 2 := Nat.mod_eq_of_lt (by omega)
      rw [e] at a' d'
      exact .inl (.y1 w 2 hw (.inr rfl) hz (dead_next b) a' d' (by omega))
    · rcases mod_next (show 3 * w + 2 < 3 * n by omega) with ⟨h1, h4⟩ | ⟨h1, h4⟩
      · rw [h4] at a' d'
        exact .inl (.y3 w (by omega) hz (dead_next b) a' d' (by omega))
      · rw [h4] at a'
        have e : w + 2 = 1 + n := by omega
        rw [e] at a'
        exact .inl (.y0 (by omega) (dead_next b) a'.shift (by omega))
  · -- agent 1 misses agent 2
    have ra : rule n (.a2 (3 * w + 3)) (E.view t c 1) = (.cand w (w + 2), none) := by
      simp only [rule]
      rw [ite_eq_left (by omega), show saw (E.view t c 1) 2 = none from saw_dead C (j := 2) b,
        ite_eq_right (by simp), ite_eq_right (by omega),
        show (3 * w + 3) / 3 = w + 1 by omega]
      rfl
    have d' : At H (E.round t c) 3 0 (.c2 (w + 2 + 2 * w + 2)) :=
      cstep_a C d (by rw [Nat.mod_eq_of_lt (by omega)]; omega) a (by omega)
    exact .inl (.yc w (w + 2) le_rfl (by omega) hz (dead_next b)
      (live C a ra mv0 (by omega) (by omega) (fun _ => by unfold Hit; omega)) d' (by omega))
  · -- agent 1 misses agent 2 at the start of a lap
    refine .inr (good_of C a (u := 1) (by omega) (by omega) ?_)
    have hs : saw (E.view t c 1) 2 = none := saw_dead C (j := 2) b
    simp [rule, hs]
  · -- agent 1 walks to agent 3 and tells it the two candidates
    by_cases h1 : p = n
    · subst h1
      rcases hz with rfl | rfl
      · refine .inr (good_of C a (u := p - z - 1) (by omega) (by omega) ?_)
        simp only [rule]
        rw [ite_eq_left trivial]
      · have hs := saw_at (t := t) C (j := 1) d a (by decide) (.inr (.inl (by omega)))
          (by omega) (by omega)
        refine .inr (good_of C d (u := p - (e + 1) - 1) (by omega) (by omega) ?_)
        simp only [rule]
        rw [show saw (E.view t c 3) 1 = _ from hs]
    · have ra : rule n (.cand e p) (E.view t c 1) = (.cand e (p + 1), some 0) := by
        simp only [rule]
        rw [ite_eq_right h1]
      have hs : saw (E.view t c 3) 1 = none := by
        refine saw_far C (j := 1) ?_
        rw [a.2.1, d.2.1, Ne, nd_eq (by omega) (by omega)]
        omega
      refine .inl (.yc e (p + 1) (by omega) (by omega) hz (dead_next b)
        (live C a ra mvF (by omega) (by omega) (fun _ => by unfold Hit; omega))
        (cstep C d (by rw [Nat.mod_eq_of_lt (by omega)]; omega) (by omega) ?_) (by omega))
      intro x y
      rw [hs]
      simp
  · -- agent 3 waits for the end of the lap
    have peb' := peb_stay (t := t) C
      (all4 w0.quiet (quiet_dead a) (quiet_dead b) (d.quiet rfl)) peb (by omega) (by omega)
    by_cases h1 : q = 3 * n - 3
    · have rc : rule n (.c2 q) (E.view t c 3) = (.rd, none) := by
        simp only [rule]
        rw [show saw (E.view t c 3) 1 = none from saw_dead C (j := 1) a]
        simp only [h1, ite_true]
      exact .inl (.rd r 0 hz (by omega) (w0.next C) (dead_next a) (dead_next b)
        (live C d rc mv0 (by omega) (by omega) (fun _ => by unfold Hit; omega)) peb' (by omega))
    · have d' : At H (E.round t c) 3 0 (.c2 ((q + 1) % (3 * n))) := cstep_d C d rfl a h1
      have hq' := mod_next hq
      exact .inl (.dd r _ hz (Nat.mod_lt _ (by omega)) (w0.next C) (dead_next a) (dead_next b)
        d' peb' (by omega))
  · -- agent 3 walks to the marker
    have peb' := peb_stay (t := t) C
      (all4 w0.quiet (quiet_dead a) (quiet_dead b) (d.quiet rfl)) peb (by omega) (by omega)
    have hv := view_peb (t := t) C d peb
    by_cases h1 : p = r
    · subst h1
      rw [ite_eq_left rfl] at hv
      refine .inr (good_of C d (u := n - 2) (by omega) le_rfl ?_)
      simp only [rule]
      rw [hv, ite_eq_left Nat.one_pos]
    · rw [ite_eq_right (by rw [nd_eq (by omega) (by omega)]; omega)] at hv
      have rc : rule n .rd (E.view t c 3) = (.rd, some 0) := by
        simp only [rule]
        rw [hv, ite_eq_right (lt_irrefl _)]
      exact .inl (.rd r (p + 1) hz (by omega) (w0.next C) (dead_next a) (dead_next b)
        (live C d rc mvF (by omega) (by omega) (fun _ => by unfold Hit; omega)) peb' (by omega))

theorem not_doom_zero (hn : 3 ≤ n) : ¬ Doom H z c 0 := by
  intro h
  rcases h with ⟨w, hw, hz, w0, a, b, d, peb, hm⟩ | ⟨w, hw, hz, w0, a, b, d, peb, car, hm⟩ |
    ⟨w, hz, w0, a, b, d, peb, hm⟩ | ⟨w, k, hw, hk, hz, b, a, d, hm⟩ | ⟨w, hw, hz, b, a, d, hm⟩ |
    ⟨hz, b, a, hm⟩ | ⟨e, p, hp, hpn, hz, b, a, d, hm⟩ | ⟨r, q, hz, hq, w0, a, b, d, peb, hm⟩ |
    ⟨r, p, hz, hp, w0, a, b, d, peb, hm⟩ <;> omega

/-! ## Stage 1: agent 0 walks, the others wait at their starts -/

/-- The clock `1, …, 2n` of agent 0. -/
def nx (n k : ℕ) : ℕ := if k = 2 * n then 1 else k + 1

/-- Agent 0 has passed the offset `s` in the current half of its walk. -/
def Fl (n k s : ℕ) : Bool := if k ≤ n then decide (s < k) else decide (2 * n < k + s)

/-- The same flag after agent 0 was destroyed at the offset `z`. -/
def Fd (n z k s : ℕ) : Bool := if k ≤ n then decide (s < z) else decide (z < s)

/-- The agents 1, 2 and 3 are together at the start of agent 0. -/
def AllArr (H : ℕ) (c : Config n 4) : Prop := ∀ j : Fin 4, j ≠ 0 → At H c j 0 (.arr j.val)

/-- A waiting agent while agent 0 is alive. -/
def JA (H z : ℕ) (c : Config n 4) (j : Fin 4) (k : ℕ) : Prop :=
  At H c j 0 (.arr j.val) ∨ (∃ q f, At H c j 0 (.wait j.val q f)) ∨
    ∃ s, 1 ≤ s ∧ s < n ∧ s ≠ z ∧ At H c j s (.wait j.val (k % (2 * n)) (Fl n k s))

/-- An agent after agent 0 was destroyed; it is at the start of agent 0 within `m` rounds. -/
def JD (H z : ℕ) (c : Config n 4) (j : Fin 4) (k m : ℕ) : Prop :=
  At H c j 0 (.arr j.val) ∨ (∃ q f, At H c j 0 (.wait j.val q f) ∧ 1 ≤ m) ∨
    (∃ p, z < p ∧ p ≤ n ∧ At H c j p (.goP j.val) ∧ n + 1 ≤ m + p) ∨
    (∃ p, p < z ∧ At H c j p (.goM j.val) ∧ p + 1 ≤ m) ∨
    ∃ s, 1 ≤ s ∧ s < n ∧ s ≠ z ∧ At H c j s (.wait j.val (k % (2 * n)) (Fd n z k s)) ∧
      ((k ≤ n ∧ s < z ∧ 3 * n + 2 ≤ m + k) ∨ (k ≤ n ∧ z < s ∧ 2 * n + 2 ≤ m + k) ∨
        (n < k ∧ z < s ∧ 4 * n + 2 ≤ m + k) ∨ (n < k ∧ s < z ∧ 3 * n + 2 ≤ m + k))

theorem arr_stay (C : Ctx E H z) {j : Fin 4} (h : At H c j 0 (.arr j.val))
    (he : ∀ i, ∃ q, c.state i = enc q) (hr : ¬ AllArr H c) :
    At H (E.round t c) j 0 (.arr j.val) := by
  have hz1 := C.hz1
  have hn := C.hn
  refine live C h ?_ mv0 (by omega) (by omega) (fun _ => by unfold Hit; omega)
  simp only [rule]
  refine ite_eq_right fun hc => hr ?_
  have key : ∀ l : Fin 4, (j.val = l.val ∨ saw (E.view t c j) l.val = some (.arr l.val)) →
      At H c l 0 (.arr l.val) := by
    rintro l (h1 | h1)
    · rw [← Fin.ext h1]
      exact h
    · obtain ⟨-, h2, h3, h4⟩ := saw_spec C h1
      obtain ⟨q, hq⟩ := he l
      rw [hq, dec_enc] at h4
      exact ⟨((up_iff C).1 h2).1, h3.trans h.2.1, by rw [hq, h4]⟩
  exact all4 (fun h' => absurd rfl h') (fun _ => key 1 hc.1) (fun _ => key 2 hc.2.1)
    (fun _ => key 3 hc.2.2)

/-- A waiting agent at the start of agent 0 sees the pebble. -/
theorem wait_home (C : Ctx E H z) (hP : Peb H c 0) {j : Fin 4} {q : ℕ} {f : Bool}
    (h : At H c j 0 (.wait j.val q f)) : At H (E.round t c) j 0 (.arr j.val) := by
  have hz1 := C.hz1
  have hn := C.hn
  refine live C h ?_ mv0 (by omega) (by omega) (fun _ => by unfold Hit; omega)
  simp only [rule]
  rw [view_peb C h hP, ite_eq_left rfl, ite_eq_left Nat.one_pos]

theorem peb_zero (C : Ctx E H z) (hP : Peb H c 0) {j : Fin 4} {s : ℕ} {q : Q}
    (h1 : 1 ≤ s) (h2 : s < n) (h : At H c j s q) : (E.view t c j).pebbles = 0 := by
  rw [view_peb C h hP, ite_eq_right]
  rw [nd_eq (by omega) (by omega)]
  omega

/-- The rule of a waiting agent away from the start of agent 0. -/
theorem wait_rule {k j : ℕ} {f : Bool} {v : View} (hn : 3 ≤ n) (hk1 : 1 ≤ k) (hk : k ≤ 2 * n)
    (hv : v.pebbles = 0) :
    rule n (.wait j (k % (2 * n)) f) v =
      if k = n ∨ k = 2 * n then
        (if f = true then (.wait j (nx n k % (2 * n)) false, none)
          else if k = n then (.goP j, none) else (.goM j, none))
      else (.wait j (nx n k % (2 * n)) (f || (saw v 0).isSome), none) := by
  simp only [rule, nx]
  rw [ite_eq_right (by omega)]
  by_cases h1 : k = n
  · subst h1
    rw [Nat.mod_eq_of_lt (show k < 2 * k by omega), ite_eq_left rfl,
      ite_eq_left (show k = k ∨ k = 2 * k from .inl rfl), ite_eq_left rfl, ite_eq_right (show ¬ k = 2 * k by omega),
      Nat.mod_eq_of_lt (show k + 1 < 2 * k by omega)]
  · by_cases h2 : k = 2 * n
    · subst h2
      rw [Nat.mod_self, ite_eq_right (show ¬ 0 = n by omega), ite_eq_left rfl,
        ite_eq_left (show 2 * n = n ∨ 2 * n = 2 * n from .inr rfl), ite_eq_right h1, ite_eq_left rfl,
        Nat.mod_eq_of_lt (show 1 < 2 * n by omega)]
    · rw [Nat.mod_eq_of_lt (show k < 2 * n by omega), ite_eq_right h1,
        ite_eq_right (show ¬ k = 0 by omega), ite_eq_right (by omega), ite_eq_right h2]

theorem ja_step (C : Ctx E H z) (hP : Peb H c 0) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ 2 * n)
    (h0 : At H c 0 (tri n k) (.walk (k % (2 * n)))) (he : ∀ i, ∃ q, c.state i = enc q)
    (hr : ¬ AllArr H c) {j : Fin 4} (hj : j ≠ 0) (h : JA H z c j k) :
    JA H z (E.round t c) j (nx n k) := by
  have hz1 := C.hz1
  have hz := C.hz
  have hn := C.hn
  rcases h with h | ⟨q, f, h⟩ | ⟨s, h1, h2, h3, h⟩
  · exact .inl (arr_stay C h he hr)
  · exact .inl (wait_home C hP h)
  · refine .inr (.inr ⟨s, h1, h2, h3, ?_⟩)
    refine live C h ?_ mv0 (by omega) (by omega) (fun _ => by unfold Hit; omega)
    rw [wait_rule hn hk1 hk (peb_zero C hP h1 h2 h)]
    by_cases h4 : k = n ∨ k = 2 * n
    · have e1 : Fl n k s = true := by
        unfold Fl
        split_ifs <;> simp only [decide_eq_true_eq] <;> omega
      have e2 : Fl n (nx n k) s = false := by
        unfold Fl nx
        split_ifs <;> simp only [decide_eq_false_iff_not] <;> omega
      rw [ite_eq_left h4, ite_eq_left e1, e2]
    · rw [ite_eq_right h4]
      have e : (Fl n k s || (saw (E.view t c j) 0).isSome) = Fl n (nx n k) s := by
        by_cases h5 : tri n k = s
        · have := saw_at (t := t) C (j := 0) h h0 hj.symm (.inl h5) (by omega) (by omega)
          rw [show saw (E.view t c j) 0 = _ from this]
          unfold tri at h5
          simp only [Option.isSome_some, Bool.or_true]
          symm
          unfold Fl nx
          split_ifs at h5 ⊢ <;> simp only [decide_eq_true_eq] <;> omega
        · have ht : tri n k ≤ n := by unfold tri; split_ifs <;> omega
          have : saw (E.view t c j) 0 = none := by
            refine saw_far C (j := 0) ?_
            rw [h0.2.1, h.2.1, Ne, nd_eq (by omega) (by omega)]
            unfold tri at h5 ⊢
            split_ifs at h5 ⊢ <;> omega
          rw [this]
          unfold tri at h5
          simp only [Option.isSome_none, Bool.or_false]
          unfold Fl nx
          split_ifs at h5 ⊢ <;> simp only [decide_eq_decide] <;> omega
      rw [e]

theorem jd_of_ja (hn : 3 ≤ n) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ 2 * n)
    (hz : z = tri n k ∨ z = tri n (nx n k)) (hz1 : 1 ≤ z) {j : Fin 4}
    (h : JA H z c j (nx n k)) : JD H z c j (nx n k) (4 * n) := by
  rcases h with h | ⟨q, f, h⟩ | ⟨s, h1, h2, h3, h⟩
  · exact .inl h
  · exact .inr (.inl ⟨q, f, h, by omega⟩)
  · refine .inr (.inr (.inr (.inr ⟨s, h1, h2, h3, ?_, ?_⟩)))
    · have : Fl n (nx n k) s = Fd n z (nx n k) s := by
        unfold Fl Fd
        unfold tri nx at *
        split_ifs at hz ⊢ <;> simp only [decide_eq_decide] <;> omega
      rwa [this] at h
    · unfold nx
      split_ifs <;> omega

theorem jd_step (C : Ctx E H z) (hP : Peb H c 0) {k m : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ 2 * n)
    (h0 : c.alive 0 = false) (he : ∀ i, ∃ q, c.state i = enc q)
    (hr : ¬ AllArr H c) {j : Fin 4} (h : JD H z c j k (m + 1)) :
    JD H z (E.round t c) j (nx n k) m := by
  have hz1 := C.hz1
  have hz := C.hz
  have hn := C.hn
  rcases h with h | ⟨q, f, h, -⟩ | ⟨p, h1, h2, h, hm⟩ | ⟨p, h1, h, hm⟩ | ⟨s, h1, h2, h3, h, hm⟩
  · exact .inl (arr_stay C h he hr)
  · exact .inl (wait_home C hP h)
  · by_cases h4 : p = n
    · have hv := view_peb (t := t) C h hP
      rw [ite_eq_left (by rw [h4, nd_n])] at hv
      have := live C (p' := p) (s' := .arr j.val) h
        (by simp only [rule]; rw [hv, ite_eq_left Nat.one_pos]) mv0
        (by omega) (by omega) (fun _ => by unfold Hit; omega)
      rw [show p = 0 + n by omega] at this
      exact .inl this.shift
    · have hv := peb_zero (t := t) C hP (by omega) (by omega) h
      exact .inr (.inr (.inl ⟨p + 1, by omega, by omega,
        live C h (by simp only [rule]; rw [hv, ite_eq_right (lt_irrefl _)]) mvF
          (by omega) (by omega) (fun _ => by unfold Hit; omega), by omega⟩))
  · rcases p with _ | p
    · have hv := view_peb (t := t) C h hP
      rw [ite_eq_left rfl] at hv
      exact .inl (live C h (by simp only [rule]; rw [hv, ite_eq_left Nat.one_pos]) mv0
        (by omega) (by omega) (fun _ => by unfold Hit; omega))
    · have hv := peb_zero (t := t) C hP (by omega) (by omega) h
      exact .inr (.inr (.inr (.inl ⟨p, by omega,
        live C h (by simp only [rule]; rw [hv, ite_eq_right (lt_irrefl _)]) mvB
          (by omega) (by omega) (fun _ => by unfold Hit; omega), by omega⟩)))
  · have hw := wait_rule (j := j.val) (f := Fd n z k s) hn hk1 hk (peb_zero (t := t) C hP h1 h2 h)
    have go : ∀ {s'}, rule n (.wait j.val (k % (2 * n)) (Fd n z k s)) (E.view t c j) =
        (s', none) → At H (E.round t c) j s s' := fun hr' =>
      live C h hr' mv0 (by omega) (by omega) (fun _ => by unfold Hit; omega)
    by_cases h4 : k = n ∨ k = 2 * n
    · rw [ite_eq_left h4] at hw
      by_cases h5 : Fd n z k s = true
      · rw [ite_eq_left h5] at hw
        have e : false = Fd n z (nx n k) s := by
          symm
          unfold Fd nx at *
          split_ifs at h5 ⊢ <;> simp only [decide_eq_true_eq, decide_eq_false_iff_not] at h5 ⊢ <;>
            omega
        rw [e] at hw
        refine .inr (.inr (.inr (.inr ⟨s, h1, h2, h3, go hw, ?_⟩)))
        unfold Fd at h5
        unfold nx
        split_ifs at h5 ⊢ <;> simp only [decide_eq_true_eq] at h5 <;> omega
      · rw [ite_eq_right h5] at hw
        unfold Fd at h5
        by_cases h6 : k = n
        · rw [ite_eq_left h6] at hw
          rw [ite_eq_left (by omega), decide_eq_true_eq] at h5
          exact .inr (.inr (.inl ⟨s, by omega, by omega, go hw, by omega⟩))
        · rw [ite_eq_right h6] at hw
          rw [ite_eq_right (by omega), decide_eq_true_eq] at h5
          exact .inr (.inr (.inr (.inl ⟨s, by omega, go hw, by omega⟩)))
    · rw [ite_eq_right h4, show saw (E.view t c j) 0 = none from saw_dead C (j := 0) h0,
        Option.isSome_none, Bool.or_false] at hw
      have e : Fd n z k s = Fd n z (nx n k) s := by
        unfold Fd nx
        split_ifs <;> first | rfl | omega
      rw [e] at hw
      refine .inr (.inr (.inr (.inr ⟨s, h1, h2, h3, ?_, ?_⟩)))
      · rw [← e] at hw ⊢
        exact go hw
      · unfold nx
        split_ifs <;> omega

/-- Agent 0 walks on, or is destroyed on its way. -/
theorem walk_step (C : Ctx E H z) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ 2 * n)
    (h0 : At H c 0 (tri n k) (.walk (k % (2 * n)))) :
    At H (E.round t c) 0 (tri n (nx n k)) (.walk (nx n k % (2 * n))) ∨
      ((E.round t c).alive 0 = false ∧ (z = tri n k ∨ z = tri n (nx n k))) := by
  have hz1 := C.hz1
  have hz := C.hz
  have hn := C.hn
  have ht : ∀ k, tri n k ≤ n ∨ 2 * n < k := by intro k; unfold tri; split_ifs <;> omega
  have hr : rule n (.walk (k % (2 * n))) (E.view t c 0) =
      (.walk (nx n k % (2 * n)), if k % (2 * n) < n then some 0 else some 1) := by
    have e : (k % (2 * n) + 1) % (2 * n) = nx n k % (2 * n) := by
      unfold nx
      split_ifs with h
      · rw [h, Nat.mod_self]
      · rw [Nat.mod_add_mod]
    simp only [rule]
    rw [e]
  have hk' : k % (2 * n) = if k = 2 * n then 0 else k := by
    split_ifs with h
    · rw [h, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  have hm : Mv (if k % (2 * n) < n then some 0 else some 1) (tri n k) (tri n (nx n k)) := by
    rw [hk']
    unfold Mv tri nx
    by_cases h1 : k = 2 * n
    · subst h1
      rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left (by omega), ite_eq_left (by omega),
        ite_eq_right (by omega)]
      exact .inr (.inl ⟨rfl, by omega⟩)
    · rw [ite_eq_right h1, ite_eq_right h1]
      by_cases h2 : k < n
      · rw [ite_eq_left h2, ite_eq_left (by omega), ite_eq_left (by omega)]
        exact .inr (.inl ⟨rfl, rfl⟩)
      · rw [ite_eq_right h2]
        refine .inr (.inr ⟨rfl, ?_⟩)
        split_ifs <;> omega
  have t1 := ht k
  have t2 : tri n (nx n k) ≤ n := by unfold tri nx; split_ifs <;> omega
  by_cases ha : E.active t = true
  · by_cases h1 : z = tri n k
    · exact .inr ⟨dieS C h0 ha (.inl h1.symm), .inl h1⟩
    · by_cases h2 : z = tri n (nx n k)
      · exact .inr ⟨dieE C h0 hr hm ha (.inl h2.symm), .inr h2⟩
      · exact .inl (live C h0 hr hm (by omega) (by omega) (fun _ => by unfold Hit; omega))
  · exact .inl (live C h0 hr hm (by omega) (by omega) (fun h' => absurd h' ha))

theorem JA.quiet {j : Fin 4} {k : ℕ} (h : JA H z c j k) : Quiet c j := by
  rcases h with h | ⟨q, f, h⟩ | ⟨s, -, -, -, h⟩ <;> exact h.quiet rfl

theorem JD.quiet {j : Fin 4} {k m : ℕ} (h : JD H z c j k m) : Quiet c j := by
  rcases h with h | ⟨q, f, h, -⟩ | ⟨p, -, -, h, -⟩ | ⟨p, -, h, -⟩ | ⟨s, -, -, -, h, -⟩ <;>
    exact h.quiet rfl

/-- The three agents at the start of agent 0 begin stage 2 together. -/
theorem start2 (C : Ctx E H z) (h : AllArr H c) (hP : Peb H c 0) (hw : W0 c) :
    N0 H (E.round t c) 0 ∨ Doom H z (E.round t c) (7 * n + 8) := by
  have hz1 := C.hz1
  have hz := C.hz
  have hn := C.hn
  have h1 : At H c 1 0 (.arr 1) := h 1 (by decide)
  have h2 : At H c 2 0 (.arr 2) := h 2 (by decide)
  have h3 : At H c 3 0 (.arr 3) := h 3 (by decide)
  have sees : ∀ {i j : Fin 4} {s s' : Q}, At H c i 0 s → At H c j 0 s' → j ≠ i →
      saw (E.view t c i) j.val = some s' := fun hi hj hij =>
    saw_at C hi hj hij (.inl rfl) (by omega) (fun _ => by omega)
  have r1 : rule n (.arr 1) (E.view t c 1) = (.a2 0, some 0) := by
    simp only [rule]
    rw [ite_eq_left ⟨.inl trivial, .inr (sees (j := 2) h1 h2 (by decide)),
      .inr (sees (j := 3) h1 h3 (by decide))⟩]
    rfl
  have r2 : rule n (.arr 2) (E.view t c 2) = (.b2 0, some 0) := by
    simp only [rule]
    rw [ite_eq_left ⟨.inr (sees (j := 1) h2 h1 (by decide)), .inl trivial,
      .inr (sees (j := 3) h2 h3 (by decide))⟩]
    rfl
  have r3 : rule n (.arr 3) (E.view t c 3) = (.c2 0, none) := by
    simp only [rule]
    rw [ite_eq_left ⟨.inr (sees (j := 1) h3 h1 (by decide)),
      .inr (sees (j := 2) h3 h2 (by decide)), .inl trivial⟩]
    rfl
  have p' := peb_stay (t := t) C
    (all4 hw.quiet (h1.quiet rfl) (h2.quiet rfl) (h3.quiet rfl)) hP (by omega) (by omega)
  have d' := live (t := t) C h3 r3 mv0 (by omega) (by omega) (fun _ => by unfold Hit; omega)
  by_cases hs : E.active t = true ∧ z = 1
  · obtain ⟨ha, hs⟩ := hs
    exact .inr (.dd 0 0 hs (by omega) (hw.next C) (dieE C h1 r1 mvF ha (.inl hs.symm))
      (dieE C h2 r2 mvF ha (.inl hs.symm)) d' p' (by omega))
  · have hh : E.active t = true → ¬ Hit n z 0 (0 + 1) := fun ha => by
      have : z ≠ 1 := fun h' => hs ⟨ha, h'⟩
      unfold Hit; omega
    exact .inl ⟨by omega, hw.next C, live C h1 r1 mvF (by omega) (by omega) hh,
      live C h2 r2 mvF (by omega) (by omega) hh, d', p'⟩

/-! ## Runs of the protocol -/

/-- The initial configuration, in coordinates. -/
structure Start (H z : ℕ) (c : Config n 4) : Prop where
  a0 : At H c 0 0 .init0
  a : ∀ j : Fin 4, j ≠ 0 → ∃ s, s < n ∧ s ≠ z ∧ At H c j s (.wait j.val 0 true)
  peb : ∀ x, c.pebbles x = 0
  car : 0 < c.carry 0

theorem first_round (C : Ctx E H z) (h : Start H z c) :
    Peb H (E.round t c) 0 ∧ W0 (E.round t c) ∧ (∀ j : Fin 4, j ≠ 0 → JA H z (E.round t c) j 1) ∧
      (At H (E.round t c) 0 1 (.walk 1) ∨ ((E.round t c).alive 0 = false ∧ z = 1)) := by
  have hz1 := C.hz1
  have hz := C.hz
  have hn := C.hn
  have qt : ∀ j : Fin 4, j ≠ 0 → Quiet c j := fun j hj => by
    obtain ⟨s, -, -, h1⟩ := h.a j hj
    exact h1.quiet rfl
  have r0 : rule n .init0 (E.view t c 0) = (.walk 1, some 0) := rfl
  refine ⟨peb_drop C qt h.a0 rfl h.car h.peb (by omega) (by omega), ?_, ?_, ?_⟩
  · have hu : E.up t c 0 = true := by
      refine (up_iff C).2 ⟨h.a0.1, fun ⟨_, b⟩ => ?_⟩
      rw [h.a0.2.1, at_hole C (by omega)] at b
      omega
    refine ⟨1, ?_⟩
    show (if E.honestUp t c 0 = true then (E.res t c 0).1 else c.state 0) = _
    rw [ite_eq_left ((honest_iff C).2 hu), res_eq C h.a0.2.2, r0]
  · intro j hj
    obtain ⟨s, h1, h2, h3⟩ := h.a j hj
    have hv : (E.view t c j).pebbles = 0 := by
      show (if E.marking = .tokens then c.pebbles (c.pos j) else 0) = 0
      rw [h.peb, ite_self]
    have r1 : rule n (.wait j.val 0 true) (E.view t c j) = (.wait j.val 1 false, none) := by
      simp only [rule]
      rw [hv, ite_eq_right (lt_irrefl _), ite_eq_right (show ¬ 0 = n by omega)]
      rfl
    have h4 := live C h3 r1 mv0 (by omega) (by omega) (fun _ => by unfold Hit; omega)
    by_cases h5 : s = 0
    · subst h5
      exact .inr (.inl ⟨_, _, h4⟩)
    · refine .inr (.inr ⟨s, by omega, h1, h2, ?_⟩)
      have e : Fl n 1 s = false := by
        unfold Fl
        rw [ite_eq_left (by omega), decide_eq_false_iff_not]
        omega
      rw [e, Nat.mod_eq_of_lt (show 1 < 2 * n by omega)]
      exact h4
  · by_cases hs : E.active t = true ∧ z = 1
    · exact .inr ⟨dieE C h.a0 r0 mvF hs.1 (.inl hs.2.symm), hs.2⟩
    · refine .inl (live C h.a0 r0 mvF (by omega) (by omega) (fun ha => ?_))
      have : z ≠ 1 := fun h' => hs ⟨ha, h'⟩
      unfold Hit; omega

/-- Every node other than the hole is visited again and again. -/
def Explored (E : Env n D 4) (c0 : Config n 4) : Prop :=
  ∀ y, y ≠ E.g → ∀ T, ∃ t, T ≤ t ∧ ∃ i, (E.run c0 t).alive i = true ∧ (E.run c0 t).pos i = y

variable {c0 : Config n 4}

theorem tour_explored (C : Ctx E H z) (h : Good H z (E.run c0 t)) : Explored E c0 := by
  have hz1 := C.hz1
  have hz := C.hz
  have hn := C.hn
  obtain ⟨i, u, hu⟩ := h
  have key : ∀ k, Tour H z (E.run c0 (t + k)) i ((u + k) % (2 * (n - 2))) := by
    intro k
    induction k with
    | zero =>
      rw [Nat.add_zero, Nat.add_zero, Nat.mod_eq_of_lt hu.1]
      exact hu
    | succ k ih =>
      have := finGo_step (t := t + k) C ih.2 (.inl rfl) ih.1 rfl
      rw [Nat.mod_add_mod] at this
      exact this
  intro y hy T
  obtain ⟨x, h1, h2, h3⟩ := nd_surj H z y
  have hx : x ≠ z := by
    rintro rfl
    exact hy (h3.symm.trans C.hg.symm)
  have hu1 := hu.1
  have hT : T ≤ 2 * (n - 2) * T := Nat.le_mul_of_pos_left T (by omega)
  have h4 := key (x - z - 1 + (2 * (n - 2) - u) + 2 * (n - 2) * T)
  rw [show u + (x - z - 1 + (2 * (n - 2) - u) + 2 * (n - 2) * T) =
      x - z - 1 + 2 * (n - 2) + 2 * (n - 2) * T by omega, Nat.add_mul_mod_self_left,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h4
  refine ⟨_, ?_, i, h4.2.1, h4.2.2.1.trans ?_⟩
  · omega
  · rw [← h3]
    congr 1
    unfold tri
    rw [ite_eq_left (by omega)]
    omega

theorem doom_explored (C : Ctx E H z) : ∀ m t, Doom H z (E.run c0 t) m → Explored E c0
  | 0, _, h => absurd h (not_doom_zero C.hn)
  | m + 1, t, h => (doom_step (t := t) C h).elim (doom_explored C m (t + 1))
      (tour_explored (t := t + 1) C)

theorem circle_explored (C : Ctx E H z) (h : N0 H (E.run c0 t) 0) : Explored E c0 := by
  by_contra hio
  have hn := C.hn
  have key : ∀ k, N0 H (E.run c0 (t + 3 * k)) (k % n) := by
    intro k
    induction k with
    | zero => rw [Nat.zero_mod]; exact h
    | succ k ih =>
      have a1 := (n0_step (t := t + 3 * k) C ih).resolve_right
        fun h' => hio (doom_explored C _ (t + 3 * k + 1) h')
      have a2 := (n1_step (t := t + 3 * k + 1) C a1).resolve_right
        fun h' => hio (doom_explored C _ (t + 3 * k + 1 + 1) h')
      have a3 := (n2_step (t := t + 3 * k + 1 + 1) C a2).resolve_right
        fun h' => hio (doom_explored C _ (t + 3 * k + 1 + 1 + 1) h')
      rw [Nat.mod_add_mod] at a3
      exact a3
  apply hio
  intro y _ T
  obtain ⟨x, h1, h2, h3⟩ := nd_surj H 1 y
  have h4 := key (x - 1 + n * T)
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)] at h4
  have hT : T ≤ n * T := Nat.le_mul_of_pos_left T (by omega)
  refine ⟨_, by omega, 1, h4.a.1, h4.a.2.1.trans ?_⟩
  rw [show x - 1 + 1 = x by omega, h3]

/-- **The protocol explores.** -/
theorem explores (C : Ctx E H z) (h : Start H z c0)
    (he : ∀ t i, ∃ q, (E.run c0 t).state i = enc q) : Explored E c0 := by
  by_contra hio
  have hz1 := C.hz1
  have hz := C.hz
  have hn := C.hn
  have hr : ∀ t, Peb H (E.run c0 t) 0 → W0 (E.run c0 t) → ¬ AllArr H (E.run c0 t) := by
    intro t h1 h2 h3
    rcases start2 (t := t) C h3 h1 h2 with h4 | h4
    · exact hio (circle_explored (t := t + 1) C h4)
    · exact hio (doom_explored C _ (t + 1) h4)
  have nx1 : ∀ k, 1 ≤ nx n k := by intro k; unfold nx; split_ifs <;> omega
  have nx2 : ∀ k, k ≤ 2 * n → nx n k ≤ 2 * n := by intro k hk; unfold nx; split_ifs <;> omega
  -- after the loss of agent 0 the others meet
  have dead : ∀ m t k, 1 ≤ k → k ≤ 2 * n → Peb H (E.run c0 t) 0 → W0 (E.run c0 t) →
      (E.run c0 t).alive 0 = false → (∀ j : Fin 4, j ≠ 0 → JD H z (E.run c0 t) j k m) → False := by
    intro m
    induction m with
    | zero =>
      intro t k _ _ hP hw _ hj
      refine hr t hP hw fun j hj0 => ?_
      rcases hj j hj0 with h1 | ⟨q, f, h1, h2⟩ | ⟨p, h1, h2, h3, h4⟩ | ⟨p, h1, h2, h3⟩ |
        ⟨s, h1, h2, h3, h4, h5⟩
      · exact h1
      all_goals omega
    | succ m ih =>
      intro t k hk1 hk hP hw h0 hj
      refine ih (t + 1) (nx n k) (nx1 k) (nx2 k hk)
        (peb_stay C (all4 hw.quiet (hj 1 (by decide)).quiet (hj 2 (by decide)).quiet
          (hj 3 (by decide)).quiet) hP (by omega) (by omega)) (hw.next C) (dead_next h0) ?_
      exact fun j hj0 => jd_step C hP hk1 hk h0 (he t) (hr t hP hw) (hj j hj0)
  obtain ⟨f1, f2, f3, f4⟩ := first_round (t := 0) C h
  have key : ∀ i, Peb H (E.run c0 (i + 1)) 0 ∧ W0 (E.run c0 (i + 1)) ∧
      (∀ j : Fin 4, j ≠ 0 → JA H z (E.run c0 (i + 1)) j (i % (2 * n) + 1)) ∧
      At H (E.run c0 (i + 1)) 0 (tri n (i % (2 * n) + 1))
        (.walk ((i % (2 * n) + 1) % (2 * n))) := by
    intro i
    induction i with
    | zero =>
      refine ⟨f1, f2, f3, ?_⟩
      have e : tri n 1 = 1 := by unfold tri; rw [ite_eq_left (by omega)]
      rw [Nat.zero_mod, Nat.zero_add, e, Nat.mod_eq_of_lt (show 1 < 2 * n by omega)]
      refine f4.resolve_right fun ⟨h1, h2⟩ => ?_
      have hx : nx n (2 * n) = 1 := by unfold nx; rw [ite_eq_left rfl]
      refine dead (4 * n) 1 1 le_rfl (by omega) f1 f2 h1 fun j hj => ?_
      have := jd_of_ja (k := 2 * n) hn (by omega) le_rfl (.inr (by rw [hx, e]; exact h2)) hz1
        (by rw [hx]; exact f3 j hj)
      rwa [hx] at this
    | succ i ih =>
      obtain ⟨g1, g2, g3, g4⟩ := ih
      have hk : i % (2 * n) + 1 ≤ 2 * n := Nat.mod_lt i (by omega)
      have e : (i + 1) % (2 * n) + 1 = nx n (i % (2 * n) + 1) := by
        rw [← Nat.mod_add_mod]
        unfold nx
        split_ifs with h1
        · rw [h1, Nat.mod_self]
        · rw [Nat.mod_eq_of_lt (show i % (2 * n) + 1 < 2 * n by omega)]
      rw [e]
      have p' := peb_stay (t := i + 1) C (all4 g2.quiet (g3 1 (by decide)).quiet
        (g3 2 (by decide)).quiet (g3 3 (by decide)).quiet) g1 (by omega) (by omega)
      have j' : ∀ j : Fin 4, j ≠ 0 →
          JA H z (E.run c0 (i + 1 + 1)) j (nx n (i % (2 * n) + 1)) := fun j hj =>
        ja_step C g1 (by omega) hk g4 (he _) (hr _ g1 g2) hj (g3 j hj)
      refine ⟨p', g2.next C, j', (walk_step C (by omega) hk g4).resolve_right ?_⟩
      rintro ⟨h1, h2⟩
      exact dead (4 * n) (i + 1 + 1) _ (nx1 _) (nx2 _ hk) p' (g2.next C) h1 fun j hj =>
        jd_of_ja hn (by omega) hk h2 hz1 (j' j hj)
  apply hio
  intro y _ T
  obtain ⟨x, h1, h2, h3⟩ := nd_surj H 1 y
  have hT : T ≤ 2 * n * T := Nat.le_mul_of_pos_left T (by omega)
  have h4 := (key (x - 1 + 2 * n * T)).2.2.2
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega), show x - 1 + 1 = x by omega] at h4
  refine ⟨_, by omega, 0, h4.1, h4.2.1.trans ?_⟩
  unfold tri
  rw [ite_eq_left (by omega), h3]

end Round

/-! ## The row -/

/-- The protocol solves every instance with four agents that carry one pebble each. -/
theorem solves {axes : GHAxes} (hT : axes.topology = .ring) (hf : axes.faults = .none)
    (hm : axes.marking = .tokens) (hpb : axes.pebbles = .perAgent 1) (htg : axes.target = none)
    (w : GHInst) (hw : Fits axes w) (hk : w.k = 4) : SolvesW axes (proto w.n) w := by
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
  have hs0 : (nd (start 0).val 0 : Fin n) = start 0 :=
    Fin.ext (by show ((start 0).val + 0) % n = _; rw [Nat.add_zero, Nat.mod_eq_of_lt (start 0).isLt])
  obtain ⟨z, -, hz, hzg⟩ := nd_surj (start 0).val 0 g
  have hz1 : 1 ≤ z := by
    rcases z with _ | z
    · exact absurd (hs0.symm.trans hzg) (safe 0)
    · omega
  have C : Ctx (E := ⟨G, g, axes.hole, axes.marking, proto n, B, adv, ha⟩)
      (H := (start 0).val) (z := z) :=
    { hn := hn
      ring := hring
      noByz := hB0
      tok := hm
      prot := rfl
      hz1 := hz1
      hz := by omega
      hg := hzg.symm }
  have S : Start (start 0).val z
      (initConfig axes.marking axes.pebbles (proto n) h start : Config n 4) :=
    { a0 := ⟨rfl, hs0.symm, rfl⟩
      a := by
        intro j hj
        obtain ⟨s, -, h1, h2⟩ := nd_surj (start 0).val 0 (start j)
        refine ⟨s, by omega, ?_, rfl, h2.symm, ?_⟩
        · rintro rfl
          exact safe j (h2.symm.trans hzg)
        · show enc (if j.val = 0 then .init0 else .wait j.val 0 true) = _
          rw [ite_eq_right (fun h' : j.val = 0 => hj (Fin.ext h'))]
      peb := by
        intro x
        simp [initConfig, hpb, PebbleSupply.home]
      car := by simp [initConfig, hpb, hm, PebbleSupply.each] }
  have he := small_run hn (⟨G, g, axes.hole, axes.marking, proto n, B, adv, ha⟩ : Env n D 4) rfl
    (initConfig axes.marking axes.pebbles (proto n) h start)
    (fun i => ⟨_, rfl, by
      have := i.isLt
      split_ifs <;> simp only [Small]
      omega⟩)
  show GoalMet axes.target G g h _
  rw [htg]
  intro y hy T
  obtain ⟨t, ht, i, h1, h2⟩ := explores C S
    (fun t i => (he t i).imp fun _ h' => h'.1) y (reach_ne hy (Ne.symm hgh)) T
  exact ⟨t, ht, i, by simp [hB0], h1, h2⟩

/-- An instance of size `n` with four agents, all at the node `0`. -/
def inst4 (n : ℕ) [NeZero n] (hn : 3 ≤ n) : GHInst :=
  { inst n hn with
    k := 4
    start := fun _ => (inst n hn).h
    start_safe := fun _ => (inst n hn).hole_ne_home.symm }

/-- **[Goswami2025Perpetual] Theorems 11 (p. 10, sufficiency) and 12 (p. 12)**: four agents with
one pebble each explore a ring from every start, with `O(log n)` bits of memory. -/
theorem ring_pebbles_scattered_upper :
    Claims.gray_hole_exploration.obligation_Goswami2025Perpetual_ring_pebbles_scattered_0_at_model := by
  refine ⟨10, fun n hn => ⟨(⟨n, 4, 0, proto n⟩ : GHAlgo), le_rfl, ?_, ?_⟩⟩
  · have : NeZero n := ⟨by omega⟩
    exact ⟨⟨inst4 n hn, ring_oriented hn, fun _ => rfl, fun h => absurd h (by decide)⟩,
      ⟨rfl, fun _ => rfl, fun h => absurd h (by decide)⟩, rfl⟩
  · rintro ⟨w, hw⟩ hadm hsize
    have hk : w.k = 4 := hadm.1
    have hwn : w.n = n := hsize
    subst hwn
    refine ⟨solves (axes := axes_ring_pebbles_scattered) rfl rfl rfl rfl rfl w hw hk,
      one_le_bits axes_ring_pebbles_scattered w hn hk, ?_⟩
    have h := bitsOf_le axes_ring_pebbles_scattered (proto w.n) w _
      (stateBound axes_ring_pebbles_scattered w hn hk)
    show bitsOf axes_ring_pebbles_scattered (proto w.n) w ≤ 10 * Nat.log2 w.n + 10
    omega

end MobilityMatters.Survey.GrayHoleExploration.Rows.RingPebblesScatteredUpper
