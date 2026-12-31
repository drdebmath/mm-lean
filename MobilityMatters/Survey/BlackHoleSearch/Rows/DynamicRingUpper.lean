module

public import MobilityMatters.Formalization.Bound.BlackHoleSearch.DynamicRing
public import MobilityMatters.Formalization.TeamFromInstance.Bridges
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Black hole search in dynamic rings: three agents, `O(n^1.5)` rounds

Hub task 6384.  The variant `dynamic_ring` (synchronous agents that know `n`, one pebble each, at
most one edge missing per round, the snapshot connected), model `Models.model_dynamic_ring`, engine
`Assemble/BlackHoleDynamic.lean`; readings D3-D7 of the accepted audit, hub tasks 171 and 340.

| source | Lean name | status |
|---|---|---|
| [DiLuna2025DynamicBHS] Thm 17 (p. 20): three co-located agents with pebbles, `O(n^1.5)` rounds | `three_solve`, `bound_le` | PROVED (for the timer version of the algorithm, below) |
| the row `DiLuna2025DynamicBHS_dynamic_ring_0` of that theorem | `obligation_DiLuna2025DynamicBHS_dynamic_ring_0` | PROVED |
| Lemmas 12, 13, 16 (pp. 16-20): timeouts are right, the Leader survives, its answer is right | `inv_next`, `stop_ok` | PROVED for the timer version |
| Lemmas 14, 15 (pp. 18-19): the Leader terminates in `O(n^1.5)` rounds | `run_ends`, `bound_le` | PROVED for the timer version, as one countdown |
| Thm 17: `O(n^1.5)` moves | | NOT STATED (the row and the model measure rounds) |
| Thm 18 (optimality), Thm 11 (`Omega(n^1.5)`) | | NOT STATED here (other rows of the variant) |

**The unrolled ring.**  The home base is the position `n`, the node of `x` is `h + x`, and the black
hole is at the positions `β` and `β + n` for `β = b - h`.  The edges `x, x + 1` for
`β ≤ x < β + n` are the `n` edges of the ring, so at most one of them is missing in a round
(`edge_one`).

**The algorithm** follows CautiousDoubleOscillation (Algorithms 4-6, pp. 16-17), with sectors of
`s = ⌊√n⌋` nodes.
* The Retroguard explores the sectors counter-clockwise by a cautious walk with its pebble, and
  returns to the Leader after every sector.
* The Avanguard goes to a target node and returns to the Leader.  In the first phase the target is
  the next clockwise node; in the second one it is the next unexplored node of the sector in which
  the Retroguard died.
* The Leader follows the Avanguard clockwise.  It stops when the edge was present and the Avanguard
  did not return.  When the Retroguard fails to report it changes the phase and walks
  counter-clockwise, until it finds the pebble or the Avanguard fails to report.

**Declared deviations from the paper's algorithm.**  The theorem claims that an algorithm
exists, and
the statement does not depend on them.
* The Leader's timeouts are a countdown, reset to `16 n` at every report, instead of
  `7 ((#Meets + 1) √n + Tnodes)` and `3 n`.
* The Leader spends one round on the change of the phase, and the Retroguard takes four rounds per
  new node.

**The proof.**  While an agent that the Leader waits for is alive, the countdown exceeds the moves
this agent still needs plus what the others can still gain (`Ph1`, `Ph2`): in every round either the
agent moves, or the missing edge is its own and the others move.  So a countdown at `0` proves that
the agent is dead.  The number of resets is at most `n / s + s + 1`, which gives the round bound
`bound`.

Import closure: 36 files (budget 60).

[DiLuna2025DynamicBHS]: https://arxiv.org/abs/2005.07453
-/

namespace MobilityMatters.Survey.BlackHoleSearch.Rows.DynamicRingUpper

open MobilityMatters.Formalization
open MobilityMatters.Assemble.BlackHoleDynamic
open MobilityMatters.Papers.BlackHoleModel (Net net follow Action zmod_natCast_ne_zero)
open MobilityMatters.Papers.BlackHoleSyncModel (SStatus SConfig mateIds writers)

/-! ## The protocol -/

/-- The memory of an agent. -/
structure St where
  /-- `0` Leader, `1` Avanguard, `2` Retroguard -/
  role : ℕ
  /-- its unrolled position -/
  x : ℕ
  /-- Leader, Avanguard: the target of the Avanguard; Retroguard: the last node known safe -/
  g : ℕ
  /-- the mode -/
  md : ℕ
  /-- Leader: the countdown -/
  q : ℕ
  /-- the number of reports of the Retroguard -/
  m : ℕ

/-- The code of a memory. -/
def enc (a : St) : ℕ :=
  Nat.pair a.role (Nat.pair a.x (Nat.pair a.g (Nat.pair a.md (Nat.pair a.q a.m))))

/-- The memory of a code. -/
def dec (e : ℕ) : St :=
  ⟨e.unpair.1, e.unpair.2.unpair.1, e.unpair.2.unpair.2.unpair.1,
    e.unpair.2.unpair.2.unpair.2.unpair.1, e.unpair.2.unpair.2.unpair.2.unpair.2.unpair.1,
    e.unpair.2.unpair.2.unpair.2.unpair.2.unpair.2⟩

/-- Decoding a code gives the memory back. -/
theorem dec_enc (a : St) : dec (enc a) = a := by simp [dec, enc]

/-- The next target of the Avanguard when it reports to the Leader `l`. -/
def newG (n s g : ℕ) (l : St) : ℕ :=
  if l.md = 2 then max (g + 1) (2 * n - (s * l.m + s)) else g + 1

/-- The rule of the Avanguard. -/
def ruleA (n s : ℕ) (a : St) (ml : Option St) (up dn : Bool) : St × PebOp × Action 2 :=
  if a.md = 0 then
    if up = true then
      ({ a with x := a.x + 1, md := if a.x + 1 = a.g then 1 else 0 }, .keep, .go 0)
    else (a, .keep, .wait)
  else match ml with
    | some l =>
      if up = true then ({ a with x := a.x + 1, g := newG n s a.g l, md := 0 }, .keep, .go 0)
      else ({ a with g := newG n s a.g l, md := 0 }, .keep, .wait)
    | none =>
      if dn = true then ({ a with x := a.x - 1 }, .keep, .go 1) else (a, .keep, .wait)

/-- The rule of the Retroguard. -/
def ruleR (n s : ℕ) (r : St) (ml : Option St) (up dn : Bool) : St × PebOp × Action 2 :=
  if r.md = 0 then
    if r.x = r.g then
      if r.g + (s * r.m + s) = n then ({ r with md := 2 }, .keep, .wait)
      else if dn = true then ({ r with x := r.x - 1, md := 1 }, .drop, .go 1)
      else (r, .keep, .wait)
    else if dn = true then ({ r with x := r.x - 1 }, .keep, .go 1) else (r, .keep, .wait)
  else if r.md = 1 then
    if r.x = r.g then ({ r with g := r.g - 1, md := 0 }, .pick, .wait)
    else if up = true then ({ r with x := r.x + 1 }, .keep, .go 0) else (r, .keep, .wait)
  else match ml with
    | some _ => ({ r with m := r.m + 1, md := 0 }, .keep, .wait)
    | none => if up = true then ({ r with x := r.x + 1 }, .keep, .go 0) else (r, .keep, .wait)

/-- The mode of a mate (`3` when it is absent). -/
def mdOf : Option St → ℕ
  | some a => a.md
  | none => 3

/-- The move of the Leader in the first phase, with the target `g`; `aw`: the Avanguard is
away. -/
def lead (l : St) (g : ℕ) (aw up : Bool) : St × Action 2 :=
  if l.x + 1 < g then
    if up = true then ({ l with x := l.x + 1, g := g, md := 0 }, .go 0)
    else ({ l with g := g, md := 0 }, .wait)
  else ({ l with g := g, md := if aw = true ∧ up = true then 1 else 0 }, .wait)

/-- The rule of the Leader. -/
def ruleL (n s : ℕ) (l : St) (ma mr : Option St) (bd : ℕ) (up dn : Bool) : St × Action 2 :=
  if l.md = 2 then
    if 0 < bd then (l, .stop [1])
    else if mdOf ma = 1 then
      if dn = true then ({ l with x := l.x - 1, g := newG n s l.g l, q := 16 * n }, .go 1)
      else ({ l with g := newG n s l.g l, q := 16 * n }, .wait)
    else if l.q = 0 then (l, .stop (List.replicate (l.g - l.x) 0))
    else if dn = true then ({ l with x := l.x - 1, q := l.q - 1 }, .go 1)
    else ({ l with q := l.q - 1 }, .wait)
  else if mdOf ma = 3 ∧ l.md = 1 then (l, .stop (List.replicate (l.g - l.x) 0))
  else if mdOf mr = 2 then
    lead { l with q := 16 * n, m := l.m + 1 } (if mdOf ma = 1 then l.g + 1 else l.g)
      (decide (mdOf ma = 3)) up
  else if l.q = 0 then
    ({ l with q := 16 * n, md := 2, g := if mdOf ma = 1 then l.g + 1 else l.g }, .wait)
  else
    lead { l with q := l.q - 1 } (if mdOf ma = 1 then l.g + 1 else l.g)
      (decide (mdOf ma = 3)) up

/-- The mate of a role. -/
def mate (k : ℕ) (ms : List ℕ) : Option St := (ms.map dec).find? fun a => decide (a.role = k)

/-- The rule of an agent, by its role. -/
def rule (n s : ℕ) (a : St) (v : DView ℕ 2) : St × PebOp × Action 2 :=
  if a.role = 0 then
    ((ruleL n s a (mate 1 v.mates) (mate 2 v.mates) v.board (v.avail 0) (v.avail 1)).1, .keep,
      (ruleL n s a (mate 1 v.mates) (mate 2 v.mates) v.board (v.avail 0) (v.avail 1)).2)
  else if a.role = 1 then ruleA n s a (mate 0 v.mates) (v.avail 0) (v.avail 1)
  else ruleR n s a (mate 0 v.mates) (v.avail 0) (v.avail 1)

/-- The initial memory: everybody at `n`, the Avanguard sent to `n + 1`. -/
def st0 (n i : ℕ) : St := ⟨i, n, if i = 2 then n else n + 1, 0, 16 * n, 0⟩

/-- **The protocol** on the ring of `n` nodes, with sectors of `s` nodes. -/
def prot (n s : ℕ) : DProtocol ℕ 2 where
  init i := enc (st0 n i)
  board0 := 0
  act e v := (enc (rule n s (dec e) v).1, 0, (rule n s (dec e) v).2.1, (rule n s (dec e) v).2.2)

/-! ## The unrolled execution -/

/-- An unrolled configuration: the three memories, and whether Avanguard and Retroguard are
dead. -/
structure AC where
  l : St
  a : St
  r : St
  da : Bool
  dr : Bool

/-- `x` when `P`. -/
def seen (P : Prop) [Decidable P] (a : St) : Option St := if P then some a else none

/-- The Leader's result; `av X`: the edge from `X` to `X + 1` is present. -/
def resL (n s : ℕ) (av : ℕ → Bool) (c : AC) : St × Action 2 :=
  ruleL n s c.l (seen (c.da = false ∧ c.a.x = c.l.x) c.a) (seen (c.dr = false ∧ c.r.x = c.l.x) c.r)
    (if c.r.md = 1 ∧ c.l.x = c.r.g then 1 else 0) (av c.l.x) (av (c.l.x - 1))

/-- The Avanguard's result. -/
def resA (n s : ℕ) (av : ℕ → Bool) (c : AC) : St × PebOp × Action 2 :=
  ruleA n s c.a (seen (c.l.x = c.a.x) c.l) (av c.a.x) (av (c.a.x - 1))

/-- The Retroguard's result. -/
def resR (n s : ℕ) (av : ℕ → Bool) (c : AC) : St × PebOp × Action 2 :=
  ruleR n s c.r (seen (c.l.x = c.r.x) c.l) (av c.r.x) (av (c.r.x - 1))

/-- One unrolled round (when the Leader does not stop). -/
def next (β n s : ℕ) (av : ℕ → Bool) (c : AC) : AC where
  l := (resL n s av c).1
  a := if c.da = true then c.a else (resA n s av c).1
  r := if c.dr = true then c.r else (resR n s av c).1
  da := c.da || decide ((resA n s av c).1.x = β ∨ (resA n s av c).1.x = β + n)
  dr := c.dr || decide ((resR n s av c).1.x = β ∨ (resR n s av c).1.x = β + n)

/-! ## The invariant -/

/-- Leader and Avanguard, both phases. -/
def Base (β n : ℕ) (l a : St) (da : Bool) : Prop :=
  β < l.x ∧ l.x < l.g ∧ l.g ≤ β + n ∧ a.g = l.g ∧ a.md ≤ 1 ∧ (da = true → l.g = β + n) ∧
  (da = false → l.x ≤ a.x ∧ a.x ≤ a.g ∧ (a.md = 0 → a.x < a.g) ∧ (a.md = 1 → a.g < β + n))

/-- Leader and Avanguard, first phase. -/
def Duo (n : ℕ) (l a : St) (da : Bool) : Prop :=
  l.md ≤ 1 ∧ n ≤ l.x ∧
  (l.x + 1 = l.g ∨ (l.x + 2 = l.g ∧ da = false ∧ a.x = l.x ∧ a.md = 0)) ∧
  (da = false → l.x + 1 = l.g → (a.x = l.x ∨ (a.md = 1 ∧ a.x = l.g))) ∧
  (l.md = 1 → l.x + 1 = l.g ∧ (da = true ∨ (a.md = 1 ∧ a.x = l.x)))

/-- The place in the cycle of Leader and Avanguard. -/
def phi (l a : St) (da : Bool) : ℕ :=
  if l.x + 1 = l.g then
    (if da = true then (if l.md = 1 then 0 else 1)
     else if a.md = 0 then 2 else if a.x = l.x then 0 else 1)
  else 0

/-- What Leader and Avanguard still owe in the first phase. -/
def pot (β n : ℕ) (l a : St) (da : Bool) : ℕ := 4 * (β + n - l.x) + phi l a da

/-- The Retroguard alive, the Leader at `lx`. -/
def Ret (β n s lx : ℕ) (r : St) : Prop :=
  r.md ≤ 2 ∧ β < r.x ∧ r.x ≤ lx ∧ β < r.g ∧ r.g + s * r.m ≤ n ∧ n ≤ r.g + (s * r.m + s) ∧
  (r.md = 0 → r.g ≤ r.x) ∧
  (r.md = 1 → n < r.g + (s * r.m + s) ∧ ((r.x = r.g ∧ β + 1 < r.g) ∨ r.x + 1 = r.g)) ∧
  (r.md = 2 → r.g ≤ r.x ∧ r.g + (s * r.m + s) = n)

/-- The moves the Retroguard needs to reach the Leader at `lx`. -/
def rem (n s lx : ℕ) (r : St) : ℕ :=
  if r.md = 0 then (r.x - r.g) + 5 * (r.g + (s * r.m + s) - n) + (lx - r.g) + 1
  else if r.md = 1 then
    (if r.x = r.g then 5 * (r.g + (s * r.m + s) - n) + (lx - r.g) - 1
     else 5 * (r.g + (s * r.m + s) - n) + (lx - r.g))
  else lx - r.x

/-- The Retroguard dead, in the sector `m`. -/
def Lost (β n s m : ℕ) (r : St) : Prop :=
  r.md = 1 ∧ r.g = β + 1 ∧ β + 1 + s * m ≤ n ∧ n ≤ β + (s * m + s)

/-- The first phase. -/
def Ph1 (β n s : ℕ) (c : AC) : Prop :=
  Duo n c.l c.a c.da ∧ (c.dr = true → Lost β n s c.l.m c.r) ∧
  (c.dr = false → c.l.m = c.r.m ∧ Ret β n s c.l.x c.r ∧
    rem n s c.l.x c.r + pot β n c.l c.a c.da + 1 ≤ c.l.q)

/-- The second phase. -/
def Ph2 (β n s : ℕ) (c : AC) : Prop :=
  c.l.md = 2 ∧ c.dr = true ∧ Lost β n s c.l.m c.r ∧
  (c.da = false →
    (if c.a.md = 0 then (c.a.g - c.a.x) + (c.a.g - c.l.x) else c.a.x - c.l.x) +
      2 * (c.l.x - β) + 1 ≤ c.l.q)

/-- **The invariant.** -/
def Inv (β n s : ℕ) (c : AC) : Prop :=
  c.l.q ≤ 16 * n ∧ Base β n c.l c.a c.da ∧ (Ph1 β n s c ∨ Ph2 β n s c)

/-- The resets of the countdown still to come. -/
def left (β n s : ℕ) (l : St) : ℕ :=
  if l.md = 2 then β + n - max l.g (2 * n - (s * l.m + s) - 1) else n / s - l.m + s + 1

/-- At most one edge is missing. -/
def One (β n : ℕ) (av : ℕ → Bool) : Prop :=
  ∀ X Y, β ≤ X → X < β + n → β ≤ Y → Y < β + n → av X = false → av Y = false → X = Y

/-! ## The rules, case by case -/

/-- A mate is seen when the condition holds. -/
theorem seen_pos {P : Prop} [Decidable P] {a : St} (h : P) : seen P a = some a := ite_eq_left h

/-- No mate is seen when the condition fails. -/
theorem seen_neg {P : Prop} [Decidable P] {a : St} (h : ¬ P) : seen P a = none := ite_eq_right h

/-- The mode of a mate that is seen, and `3` otherwise. -/
theorem mdOf_seen (P : Prop) [Decidable P] (a : St) :
    (P ∧ mdOf (seen P a) = a.md) ∨ (¬ P ∧ mdOf (seen P a) = 3) := by
  by_cases h : P
  · exact Or.inl ⟨h, by rw [seen_pos h]; rfl⟩
  · exact Or.inr ⟨h, by rw [seen_neg h]; rfl⟩

/-- The ten cases of the Retroguard's rule. -/
theorem ruleR_cases (n s : ℕ) (r l : St) (P : Prop) [Decidable P] (up dn : Bool) :
    (r.md = 0 ∧ r.x = r.g ∧ r.g + (s * r.m + s) = n ∧
      ruleR n s r (seen P l) up dn = ({ r with md := 2 }, .keep, .wait)) ∨
    (r.md = 0 ∧ r.x = r.g ∧ r.g + (s * r.m + s) ≠ n ∧ dn = true ∧
      ruleR n s r (seen P l) up dn = ({ r with x := r.x - 1, md := 1 }, .drop, .go 1)) ∨
    (r.md = 0 ∧ r.x ≠ r.g ∧ dn = true ∧
      ruleR n s r (seen P l) up dn = ({ r with x := r.x - 1 }, .keep, .go 1)) ∨
    (r.md = 0 ∧ dn = false ∧ ruleR n s r (seen P l) up dn = (r, .keep, .wait)) ∨
    (r.md = 1 ∧ r.x = r.g ∧
      ruleR n s r (seen P l) up dn = ({ r with g := r.g - 1, md := 0 }, .pick, .wait)) ∨
    (r.md = 1 ∧ r.x ≠ r.g ∧ up = true ∧
      ruleR n s r (seen P l) up dn = ({ r with x := r.x + 1 }, .keep, .go 0)) ∨
    (r.md = 1 ∧ r.x ≠ r.g ∧ up = false ∧ ruleR n s r (seen P l) up dn = (r, .keep, .wait)) ∨
    (r.md ≠ 0 ∧ r.md ≠ 1 ∧ P ∧
      ruleR n s r (seen P l) up dn = ({ r with m := r.m + 1, md := 0 }, .keep, .wait)) ∨
    (r.md ≠ 0 ∧ r.md ≠ 1 ∧ ¬ P ∧ up = true ∧
      ruleR n s r (seen P l) up dn = ({ r with x := r.x + 1 }, .keep, .go 0)) ∨
    (r.md ≠ 0 ∧ r.md ≠ 1 ∧ ¬ P ∧ up = false ∧
      ruleR n s r (seen P l) up dn = (r, .keep, .wait)) := by
  by_cases h0 : r.md = 0
  · by_cases h1 : r.x = r.g <;> by_cases h2 : r.g + (s * r.m + s) = n <;> cases dn <;>
      simp [ruleR, h0, h1, h2]
  · by_cases h3 : r.md = 1
    · by_cases h1 : r.x = r.g <;> cases up <;> simp [ruleR, h3, h1]
    · by_cases h1 : P <;> cases up <;> simp [ruleR, h0, h3, h1, seen]

/-- The seven cases of the Avanguard's rule. -/
theorem ruleA_cases (n s : ℕ) (a l : St) (P : Prop) [Decidable P] (up dn : Bool) :
    (a.md = 0 ∧ up = true ∧ a.x + 1 = a.g ∧
      ruleA n s a (seen P l) up dn = ({ a with x := a.x + 1, md := 1 }, .keep, .go 0)) ∨
    (a.md = 0 ∧ up = true ∧ a.x + 1 ≠ a.g ∧
      ruleA n s a (seen P l) up dn = ({ a with x := a.x + 1, md := 0 }, .keep, .go 0)) ∨
    (a.md = 0 ∧ up = false ∧ ruleA n s a (seen P l) up dn = (a, .keep, .wait)) ∨
    (a.md ≠ 0 ∧ P ∧ up = true ∧ ruleA n s a (seen P l) up dn =
      ({ a with x := a.x + 1, g := newG n s a.g l, md := 0 }, .keep, .go 0)) ∨
    (a.md ≠ 0 ∧ P ∧ up = false ∧ ruleA n s a (seen P l) up dn =
      ({ a with g := newG n s a.g l, md := 0 }, .keep, .wait)) ∨
    (a.md ≠ 0 ∧ ¬ P ∧ dn = true ∧
      ruleA n s a (seen P l) up dn = ({ a with x := a.x - 1 }, .keep, .go 1)) ∨
    (a.md ≠ 0 ∧ ¬ P ∧ dn = false ∧ ruleA n s a (seen P l) up dn = (a, .keep, .wait)) := by
  by_cases h0 : a.md = 0
  · by_cases h1 : a.x + 1 = a.g <;> cases up <;> simp [ruleA, h0, h1]
  · by_cases h1 : P <;> cases up <;> cases dn <;> simp [ruleA, h0, h1, seen]

/-- The target after the Leader has seen the Avanguard's mode `k`, first phase. -/
def tgt (g k : ℕ) : ℕ := if k = 1 then g + 1 else g

/-- The cases of the Leader's rule: second phase, stop, change of the phase, first phase. -/
theorem ruleL_cases (n s : ℕ) (l : St) (ma mr : Option St) (bd : ℕ) (up dn : Bool) :
    (l.md = 2 ∧ 0 < bd ∧ ruleL n s l ma mr bd up dn = (l, .stop [1])) ∨
    (l.md = 2 ∧ bd = 0 ∧ mdOf ma = 1 ∧ dn = true ∧ ruleL n s l ma mr bd up dn =
      ({ l with x := l.x - 1, g := newG n s l.g l, q := 16 * n }, .go 1)) ∨
    (l.md = 2 ∧ bd = 0 ∧ mdOf ma = 1 ∧ dn = false ∧ ruleL n s l ma mr bd up dn =
      ({ l with g := newG n s l.g l, q := 16 * n }, .wait)) ∨
    (l.md = 2 ∧ bd = 0 ∧ mdOf ma ≠ 1 ∧ l.q = 0 ∧
      ruleL n s l ma mr bd up dn = (l, .stop (List.replicate (l.g - l.x) 0))) ∨
    (l.md = 2 ∧ bd = 0 ∧ mdOf ma ≠ 1 ∧ l.q ≠ 0 ∧ dn = true ∧ ruleL n s l ma mr bd up dn =
      ({ l with x := l.x - 1, q := l.q - 1 }, .go 1)) ∨
    (l.md = 2 ∧ bd = 0 ∧ mdOf ma ≠ 1 ∧ l.q ≠ 0 ∧ dn = false ∧
      ruleL n s l ma mr bd up dn = ({ l with q := l.q - 1 }, .wait)) ∨
    (l.md ≠ 2 ∧ mdOf ma = 3 ∧ l.md = 1 ∧
      ruleL n s l ma mr bd up dn = (l, .stop (List.replicate (l.g - l.x) 0))) ∨
    (l.md ≠ 2 ∧ ¬ (mdOf ma = 3 ∧ l.md = 1) ∧ mdOf mr ≠ 2 ∧ l.q = 0 ∧
      ruleL n s l ma mr bd up dn =
        ({ l with q := 16 * n, md := 2, g := tgt l.g (mdOf ma) }, .wait)) ∨
    (l.md ≠ 2 ∧ ¬ (mdOf ma = 3 ∧ l.md = 1) ∧ ∃ q' m' x' k,
      ((mdOf mr = 2 ∧ q' = 16 * n ∧ m' = l.m + 1) ∨
        (mdOf mr ≠ 2 ∧ l.q ≠ 0 ∧ q' = l.q - 1 ∧ m' = l.m)) ∧
      (ruleL n s l ma mr bd up dn).1 = ⟨l.role, x', tgt l.g (mdOf ma), k, q', m'⟩ ∧
      ((l.x + 1 < tgt l.g (mdOf ma) ∧ up = true ∧ x' = l.x + 1 ∧ k = 0 ∧
          (ruleL n s l ma mr bd up dn).2 = .go 0) ∨
        (l.x + 1 < tgt l.g (mdOf ma) ∧ up = false ∧ x' = l.x ∧ k = 0 ∧
          (ruleL n s l ma mr bd up dn).2 = .wait) ∨
        (¬ l.x + 1 < tgt l.g (mdOf ma) ∧ x' = l.x ∧
          ((mdOf ma = 3 ∧ up = true ∧ k = 1) ∨ (¬ (mdOf ma = 3 ∧ up = true) ∧ k = 0)) ∧
          (ruleL n s l ma mr bd up dn).2 = .wait))) := by
  by_cases h0 : l.md = 2
  · by_cases h1 : 0 < bd
    · simp [ruleL, h0, h1]
    · have h1' : bd = 0 := by omega
      by_cases h2 : mdOf ma = 1 <;> by_cases h3 : l.q = 0 <;> cases dn <;>
        simp [ruleL, h0, h1', h2, h3]
  · by_cases h1 : mdOf ma = 3 ∧ l.md = 1
    · simp [ruleL, h1]
    · iterate 7 right
      by_cases h2 : mdOf mr = 2
      · right
        refine ⟨h0, h1, ?_⟩
        have e : ruleL n s l ma mr bd up dn = lead { l with q := 16 * n, m := l.m + 1 }
            (tgt l.g (mdOf ma)) (decide (mdOf ma = 3)) up := by
          simp only [ruleL, ite_eq_right h0, ite_eq_right h1, ite_eq_left h2, tgt]
        rw [e]
        generalize tgt l.g (mdOf ma) = G
        by_cases h4 : l.x + 1 < G <;> by_cases h5 : mdOf ma = 3 <;> cases up <;>
          simp [lead, h4, h5, h2]
      · by_cases h3 : l.q = 0
        · left
          refine ⟨h0, h1, h2, h3, ?_⟩
          simp only [ruleL, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3, tgt]
        · right
          refine ⟨h0, h1, ?_⟩
          have e : ruleL n s l ma mr bd up dn = lead { l with q := l.q - 1 }
              (tgt l.g (mdOf ma)) (decide (mdOf ma = 3)) up := by
            simp only [ruleL, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right
              h3, tgt]
          rw [e]
          generalize tgt l.g (mdOf ma) = G
          by_cases h4 : l.x + 1 < G <;> by_cases h5 : mdOf ma = 3 <;>
            cases up <;> simp [lead, h4, h5, h2, h3]

/-! ## One round keeps the invariant -/

/-- The Retroguard's round, the Leader going from `lx` to `lx'`. -/
theorem ret_step {β n s : ℕ} {av : ℕ → Bool} {c : AC} {lx' : ℕ}
    (hx : c.l.x < β + n) (hb : 1 ≤ β) (hl : n ≤ c.l.x) (h1 : c.l.x ≤ lx') (h2 : lx' ≤ c.l.x + 1)
    (hr : Ret β n s c.l.x c.r) (hq : ¬ (c.r.md = 2 ∧ c.r.x = c.l.x)) :
    (resR n s av c).1.m = c.r.m ∧ (resR n s av c).1.x < β + n ∧
    ((resR n s av c).1.x = β → Lost β n s c.r.m (resR n s av c).1) ∧
    ((resR n s av c).1.x ≠ β → Ret β n s lx' (resR n s av c).1 ∧
      rem n s lx' (resR n s av c).1 ≤ rem n s c.l.x c.r + (lx' - c.l.x) ∧
      ((∀ X, β ≤ X → X < c.l.x → av X = true) →
        rem n s lx' (resR n s av c).1 + 1 ≤ rem n s c.l.x c.r + (lx' - c.l.x))) := by
  obtain ⟨h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hr
  have hup : (∀ X, β ≤ X → X < c.l.x → av X = true) → c.r.x < c.l.x → av c.r.x = true :=
    fun h hh => h _ (by omega) hh
  have hdn : (∀ X, β ≤ X → X < c.l.x → av X = true) → av (c.r.x - 1) = true :=
    fun h => h _ (by omega) (by omega)
  have key := ruleR_cases n s c.r c.l (c.l.x = c.r.x) (av c.r.x) (av (c.r.x - 1))
  change _ ∨ _ at key
  unfold resR
  generalize ruleR n s c.r (seen (c.l.x = c.r.x) c.l) (av c.r.x) (av (c.r.x - 1)) = R at key ⊢
  rcases key with ⟨k1, k2, k3, rfl⟩ | ⟨k1, k2, k3, k4, rfl⟩ | ⟨k1, k2, k3, rfl⟩ | ⟨k1, k2, rfl⟩ |
    ⟨k1, k2, rfl⟩ | ⟨k1, k2, k3, rfl⟩ | ⟨k1, k2, k3, rfl⟩ | ⟨k1, k2, k3, rfl⟩ |
    ⟨k1, k2, k3, k4, rfl⟩ | ⟨k1, k2, k3, k4, rfl⟩
  all_goals
    refine ⟨?_, ?_, fun hb => ?_, fun hb => ⟨?_, ?_, fun hP => ?_⟩⟩
  all_goals try (have hup := hup hP)
  all_goals try (have hdn := hdn hP)
  all_goals simp only [Ret, rem, Lost] at *
  all_goals first
    | omega
    | (simp only [true_and]; omega)
    | (split_ifs <;> first | omega | (simp_all; done) | (exfalso; simp_all; omega))

/-- The round of Leader and Avanguard in the first phase, the Leader neither stopping nor
changing the phase. -/
theorem duo_step {β n s : ℕ} {av : ℕ → Bool} {c : AC} {x' k q' m' : ℕ} (hb : 1 ≤ β)
    (hB : Base β n c.l c.a c.da) (hD : Duo n c.l c.a c.da) {u : ℕ}
    (hu : (( c.da = false ∧ c.a.x = c.l.x) ∧ u = c.a.md) ∨
      (¬ (c.da = false ∧ c.a.x = c.l.x) ∧ u = 3))
    (hf : ¬ (u = 3 ∧ c.l.md = 1))
    (hk : (c.l.x + 1 < tgt c.l.g u ∧ av c.l.x = true ∧ x' = c.l.x + 1 ∧ k = 0) ∨
      (c.l.x + 1 < tgt c.l.g u ∧ av c.l.x = false ∧ x' = c.l.x ∧ k = 0) ∨
      (¬ c.l.x + 1 < tgt c.l.g u ∧ x' = c.l.x ∧
        ((u = 3 ∧ av c.l.x = true ∧ k = 1) ∨ (¬ (u = 3 ∧ av c.l.x = true) ∧ k = 0)))) :
    let l' : St := ⟨c.l.role, x', tgt c.l.g u, k, q', m'⟩
    let a' := (next β n s av c).a
    let d' := (next β n s av c).da
    Base β n l' a' d' ∧ Duo n l' a' d' ∧ c.l.x ≤ x' ∧ x' ≤ c.l.x + 1 ∧
      pot β n l' a' d' + (x' - c.l.x) ≤ pot β n c.l c.a c.da ∧
      (av c.l.x = true → pot β n l' a' d' + (x' - c.l.x) + 1 ≤ pot β n c.l c.a c.da) := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hB
  obtain ⟨d1, d2, d3, d4, d5⟩ := hD
  have key := ruleA_cases n s c.a c.l (c.l.x = c.a.x) (av c.a.x) (av (c.a.x - 1))
  intro l' a' d'
  have hng : newG n s c.a.g c.l = c.a.g + 1 := by unfold newG; rw [ite_eq_right (by omega)]
  rw [hng] at key
  cases hda : c.da with
  | true =>
    have ha' : a' = c.a := by simp [a', next, hda]
    have hd' : d' = true := by simp [d', next, hda]
    rw [ha', hd']
    simp only [hda, Bool.true_eq_false, false_and, not_false_eq_true, true_and, false_or,
      forall_true_left, false_imp_iff, or_false, and_false, and_true, true_or] at *
    subst hu
    simp only [tgt, l', Base, Duo, pot, phi] at *
    cases hav : av c.l.x <;> simp only [hav, Bool.true_eq_false, Bool.false_eq_true,
      false_and, and_false, true_and, and_true, not_false_eq_true, not_true, false_or, or_false,
      ite_true, forall_true_left, false_imp_iff] at * <;>
      norm_num at * <;> split_ifs at * <;> omega
  | false =>
    have ha' : a' = (resA n s av c).1 := by simp [a', next, hda]
    have hd' : d' = decide ((resA n s av c).1.x = β ∨ (resA n s av c).1.x = β + n) := by
      simp [d', next, hda]
    obtain ⟨b7, b8, b9, b10⟩ := b7 hda
    have d4 := d4 hda
    have hd1 : ∀ R : St, ((decide (R.x = β ∨ R.x = β + n)) = true ↔ (R.x = β ∨ R.x = β + n)) :=
      fun R => decide_eq_true_iff
    have hd2 : ∀ R : St, ((decide (R.x = β ∨ R.x = β + n)) = false ↔ ¬ (R.x = β ∨ R.x = β + n)) :=
      fun R => decide_eq_false_iff_not
    simp only [hda, true_and, Bool.false_eq_true, false_or] at hu d3 d5
    have sc : (c.l.x + 2 = c.l.g ∧ c.a.x = c.l.x ∧ c.a.md = 0 ∧ u = 0) ∨
        (c.l.x + 1 = c.l.g ∧ c.a.x = c.l.x ∧ c.a.md = 0 ∧ u = 0) ∨
        (c.l.x + 1 = c.l.g ∧ c.a.x = c.l.x ∧ c.a.md = 1 ∧ u = 1) ∨
        (c.l.x + 1 = c.l.g ∧ c.a.x = c.l.x + 1 ∧ c.a.md = 1 ∧ u = 3) := by omega
    have e1 : c.a.x = c.l.x → av c.a.x = av c.l.x := fun h => by rw [h]
    have e2 : c.a.x = c.l.x + 1 → av (c.a.x - 1) = av c.l.x := fun h => by rw [h]; rfl
    rw [ha', hd']
    unfold resA
    generalize ruleA n s c.a (seen (c.l.x = c.a.x) c.l) (av c.a.x) (av (c.a.x - 1)) = R at key ⊢
    generalize av c.a.x = v1 at *
    generalize av (c.a.x - 1) = v2 at *
    generalize av c.l.x = v3 at *
    clear ha' hd' a' d' hng
    simp only [l', Base, Duo, pot, phi, hd1, hd2]
    clear hd1 hd2
    have h12 : c.a.x = c.l.x → v1 = v3 := e1
    have h22 : c.a.x = c.l.x + 1 → v2 = v3 := e2
    clear e1 e2 hu hf
    rcases sc with ⟨s1, s2, s3, rfl⟩ | ⟨s1, s2, s3, rfl⟩ | ⟨s1, s2, s3, rfl⟩ | ⟨s1, s2, s3, rfl⟩
    iterate 3
      have hv := h12 s2
      subst hv
      clear h12 h22
      rotate_left 1
    have hv := h22 s2
    subst hv
    clear h12 h22
    all_goals
      rcases key with ⟨k1, k2, k3, rfl⟩ | ⟨k1, k2, k3, rfl⟩ | ⟨k1, k2, rfl⟩ | ⟨k1, k2, k3, rfl⟩ |
        ⟨k1, k2, k3, rfl⟩ | ⟨k1, k2, k3, rfl⟩ | ⟨k1, k2, k3, rfl⟩ <;>
      first
      | (exfalso; omega)
      | skip
    all_goals
      first
      | subst k2
      | subst k3
    all_goals
      simp [tgt] at hk
    all_goals
      rcases hk with ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ <;>
      first
      | (exfalso; omega)
      | skip
    all_goals
      simp only [tgt, s3, forall_true_left, true_and, Bool.false_eq_true, false_imp_iff, and_true]
      norm_num
      by_cases hz : c.a.x + 1 = β + n <;>
      (try split_ifs) <;> omega

/-- The Avanguard's part of a second-phase round, with the Leader at `x'`. -/
theorem search_step {β n s : ℕ} {av : ℕ → Bool} {c : AC} {x' g' q' : ℕ} (hb : 1 ≤ β) (hbn : β < n)
    (h1 : One β n av) (hq : 16 * n ≥ q') (hB : Base β n c.l c.a c.da) (hP : Ph2 β n s c)
    (hx : (av (c.l.x - 1) = true ∧ x' + 1 = c.l.x ∧ β < x') ∨ (av (c.l.x - 1) = false ∧ x' = c.l.x))
    (hg : ((c.da = false ∧ c.a.x = c.l.x) ∧ c.a.md = 1 ∧ g' = newG n s c.l.g c.l ∧ q' = 16 * n) ∨
      (¬ ((c.da = false ∧ c.a.x = c.l.x) ∧ c.a.md = 1) ∧ g' = c.l.g ∧ q' + 1 = c.l.q)) :
    let c' := next β n s av c
    c'.l = ⟨c.l.role, x', g', 2, q', c.l.m⟩ → Inv β n s c' := by
  intro c' hl'
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hB
  obtain ⟨p1, p2, p3, p4⟩ := hP
  obtain ⟨p5, p6, p7, p8⟩ := p3
  have hng : newG n s c.l.g c.l = max (c.l.g + 1) (2 * n - (s * c.l.m + s)) := by
    unfold newG; rw [ite_eq_left p1]
  have hng' : newG n s c.a.g c.l = max (c.l.g + 1) (2 * n - (s * c.l.m + s)) := by
    rw [b4]; exact hng
  have hr' : c'.r = c.r := by simp [c', next, p2]
  have hdr' : c'.dr = true := by simp [c', next, p2]
  have main : c.da = false → Base β n c'.l c'.a c'.da ∧ (c'.da = false →
      (if c'.a.md = 0 then (c'.a.g - c'.a.x) + (c'.a.g - c'.l.x) else c'.a.x - c'.l.x) +
      2 * (c'.l.x - β) + 1 ≤ c'.l.q) := by
    intro hda
    have ha' : c'.a = (resA n s av c).1 := by simp [c', next, hda]
    have hd' : c'.da = decide ((resA n s av c).1.x = β ∨ (resA n s av c).1.x = β + n) := by
      simp [c', next, hda]
    obtain ⟨b7, b8, b9, b10⟩ := b7 hda
    have p4 := p4 hda
    have key := ruleA_cases n s c.a c.l (c.l.x = c.a.x) (av c.a.x) (av (c.a.x - 1))
    rw [hng'] at key
    rw [hng] at hg
    have o1 : av (c.l.x - 1) = false → c.a.x < β + n → av c.a.x = true := by
      intro e1 e2
      by_contra e3
      have := h1 (c.l.x - 1) c.a.x (by omega) (by omega) (by omega) e2 e1 (by simpa using e3)
      omega
    have o2 : av (c.l.x - 1) = false → c.l.x < c.a.x → av (c.a.x - 1) = true := by
      intro e1 e2
      by_contra e3
      have := h1 (c.l.x - 1) (c.a.x - 1) (by omega) (by omega) (by omega) (by omega) e1
        (by simpa using e3)
      omega
    rw [ha', hd', hl']
    unfold resA
    generalize ruleA n s c.a (seen (c.l.x = c.a.x) c.l) (av c.a.x) (av (c.a.x - 1)) = R at key ⊢
    have hd1 : ∀ R : St, ((decide (R.x = β ∨ R.x = β + n)) = true ↔ (R.x = β ∨ R.x = β + n)) :=
      fun R => decide_eq_true_iff
    have hd2 : ∀ R : St, ((decide (R.x = β ∨ R.x = β + n)) = false ↔ ¬ (R.x = β ∨ R.x = β + n)) :=
      fun R => decide_eq_false_iff_not
    simp only [hda, true_and] at hg
    simp only [Base, hd1, hd2]
    generalize av c.a.x = v1 at *
    generalize av (c.a.x - 1) = v2 at *
    generalize av (c.l.x - 1) = v3 at *
    clear ha' hd' hl' hng hng' hd1 hd2 hr' hdr' c' h1
    generalize s * c.l.m = P at *
    rcases key with ⟨k1, k2, k3, rfl⟩ | ⟨k1, k2, k3, rfl⟩ | ⟨k1, k2, rfl⟩ | ⟨k1, k2, k3, rfl⟩ |
        ⟨k1, k2, k3, rfl⟩ | ⟨k1, k2, k3, rfl⟩ | ⟨k1, k2, k3, rfl⟩
    all_goals
      rcases hx with ⟨hx1, hx2, hx3⟩ | ⟨hx1, rfl⟩ <;>
      rcases hg with ⟨g1, g2, g3, g4⟩ | ⟨g1, g3, g4⟩ <;>
      first
      | (exfalso; omega)
      | exact absurd ((o1 hx1 (by omega)).symm.trans k2) (by decide)
      | exact absurd ((o1 hx1 (by omega)).symm.trans k3) (by decide)
      | exact absurd ((o2 hx1 (by omega)).symm.trans k3) (by decide)
      | skip
    all_goals
      dsimp only
      try simp only [k1, ite_true, forall_true_left] at p4 ⊢
      try simp only [ite_false, false_imp_iff, true_and] at p4 ⊢
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> (try split_ifs) <;> omega
  refine ⟨by rw [hl']; exact hq, ?_, Or.inr ⟨by rw [hl'], hdr', ?_, ?_⟩⟩
  · cases hda : c.da with
    | true =>
      have ha' : c'.a = c.a := by simp [c', next, hda]
      have hd' : c'.da = true := by simp [c', next, hda]
      rw [ha', hd', hl']
      simp only [hda, Bool.true_eq_false, false_and, not_false_eq_true, true_and, false_or] at hg
      have := b6 hda
      refine ⟨?_, ?_, ?_, ?_, b5, fun _ => ?_, fun e => by simp at e⟩ <;> dsimp only <;> omega
    | false => exact (main hda).1
  · rw [hl', hr']; exact ⟨p5, p6, p7, p8⟩
  · intro hd'
    cases hda : c.da with
    | true => simp [c', next, hda] at hd'
    | false => exact (main hda).2 hd'

/-- The round in which the Leader changes the phase. -/
theorem switch_step {β n s : ℕ} {av : ℕ → Bool} {c : AC} {u : ℕ} (hb : 1 ≤ β) (hbn : β < n)
    (hB : Base β n c.l c.a c.da) (hD : Duo n c.l c.a c.da) (hdr : c.dr = true)
    (hL : Lost β n s c.l.m c.r)
    (hu : (( c.da = false ∧ c.a.x = c.l.x) ∧ u = c.a.md) ∨
      (¬ (c.da = false ∧ c.a.x = c.l.x) ∧ u = 3)) :
    let c' := next β n s av c
    c'.l = ⟨c.l.role, c.l.x, tgt c.l.g u, 2, 16 * n, c.l.m⟩ → Inv β n s c' := by
  intro c' hl'
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hB
  obtain ⟨d1, d2, d3, d4, d5⟩ := hD
  have hng : newG n s c.a.g c.l = c.a.g + 1 := by unfold newG; rw [ite_eq_right (by omega)]
  have hr' : c'.r = c.r := by simp [c', next, hdr]
  have hdr' : c'.dr = true := by simp [c', next, hdr]
  suffices h : Base β n c'.l c'.a c'.da ∧ (c'.da = false →
      (if c'.a.md = 0 then (c'.a.g - c'.a.x) + (c'.a.g - c'.l.x) else c'.a.x - c'.l.x) +
      2 * (c'.l.x - β) + 1 ≤ c'.l.q) by
    refine ⟨by rw [hl'], h.1, Or.inr ⟨by rw [hl'], hdr', ?_, h.2⟩⟩
    rw [hl', hr']; exact hL
  have key := ruleA_cases n s c.a c.l (c.l.x = c.a.x) (av c.a.x) (av (c.a.x - 1))
  rw [hng] at key
  cases hda : c.da with
  | true =>
    have ha' : c'.a = c.a := by simp [c', next, hda]
    have hd' : c'.da = true := by simp [c', next, hda]
    rw [ha', hd', hl']
    simp only [hda, Bool.true_eq_false, false_and, not_false_eq_true, true_and, false_or] at hu
    subst hu
    have := b6 hda
    simp [Base, tgt]
    omega
  | false =>
    have ha' : c'.a = (resA n s av c).1 := by simp [c', next, hda]
    have hd' : c'.da = decide ((resA n s av c).1.x = β ∨ (resA n s av c).1.x = β + n) := by
      simp [c', next, hda]
    obtain ⟨b7, b8, b9, b10⟩ := b7 hda
    have d4 := d4 hda
    simp only [hda, true_and, Bool.false_eq_true, false_or] at hu d3 d5
    rw [ha', hd', hl']
    unfold resA
    generalize ruleA n s c.a (seen (c.l.x = c.a.x) c.l) (av c.a.x) (av (c.a.x - 1)) = R at key ⊢
    have hd1 : ∀ R : St, ((decide (R.x = β ∨ R.x = β + n)) = true ↔ (R.x = β ∨ R.x = β + n)) :=
      fun R => decide_eq_true_iff
    have hd2 : ∀ R : St, ((decide (R.x = β ∨ R.x = β + n)) = false ↔ ¬ (R.x = β ∨ R.x = β + n)) :=
      fun R => decide_eq_false_iff_not
    simp only [Base, hd1, hd2, tgt]
    clear ha' hd' hl' hng hd1 hd2 hr' hdr' c' hL
    rcases key with ⟨k1, k2, k3, rfl⟩ | ⟨k1, k2, k3, rfl⟩ | ⟨k1, k2, rfl⟩ | ⟨k1, k2, k3, rfl⟩ |
        ⟨k1, k2, k3, rfl⟩ | ⟨k1, k2, k3, rfl⟩ | ⟨k1, k2, k3, rfl⟩ <;>
    dsimp only <;>
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> (try split_ifs) <;> omega

/-- What Leader and Avanguard still owe is at most `4 n + 2`. -/
theorem pot_le {β n : ℕ} (l a : St) (da : Bool) (h : n ≤ l.x) (hb : β < n) :
    pot β n l a da ≤ 4 * n + 2 := by
  unfold pot phi; split_ifs <;> omega

/-- **One round keeps the invariant**, and the countdown falls or a reset is used. -/
theorem inv_next {β n s : ℕ} {av : ℕ → Bool} {c : AC} (hb : 1 ≤ β) (hbn : β < n) (hs : 1 ≤ s)
    (hsn : s ≤ n) (h1 : One β n av) (hI : Inv β n s c)
    (hstop : ∀ o, (resL n s av c).2 ≠ .stop o) :
    Inv β n s (next β n s av c) ∧
      ((left β n s (next β n s av c).l ≤ left β n s c.l ∧ (next β n s av c).l.q + 1 ≤ c.l.q) ∨
       (left β n s (next β n s av c).l + 1 ≤ left β n s c.l ∧
          (next β n s av c).l.q ≤ 16 * n)) := by
  obtain ⟨hq, hB, hP⟩ := hI
  have hl : (next β n s av c).l = (resL n s av c).1 := rfl
  have key := ruleL_cases n s c.l (seen (c.da = false ∧ c.a.x = c.l.x) c.a)
    (seen (c.dr = false ∧ c.r.x = c.l.x) c.r)
    (if c.r.md = 1 ∧ c.l.x = c.r.g then 1 else 0) (av c.l.x) (av (c.l.x - 1))
  have hu := mdOf_seen (c.da = false ∧ c.a.x = c.l.x) c.a
  have hw := mdOf_seen (c.dr = false ∧ c.r.x = c.l.x) c.r
  generalize mdOf (seen (c.da = false ∧ c.a.x = c.l.x) c.a) = u at key hu
  generalize mdOf (seen (c.dr = false ∧ c.r.x = c.l.x) c.r) = w at key hw
  change _ ∨ _ at key
  have hres : resL n s av c = ruleL n s c.l (seen (c.da = false ∧ c.a.x = c.l.x) c.a)
    (seen (c.dr = false ∧ c.r.x = c.l.x) c.r)
    (if c.r.md = 1 ∧ c.l.x = c.r.g then 1 else 0) (av c.l.x) (av (c.l.x - 1)) := rfl
  rw [← hres] at key
  have hB' := hB
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hB'
  rcases hP with hP | hP
  · obtain ⟨hD, hL, hR⟩ := hP
    have hD' := hD
    obtain ⟨d1, d2, d3, d4, d5⟩ := hD'
    have hmd : c.l.md ≠ 2 := by omega
    rcases key with ⟨k, -⟩ | ⟨k, -⟩ | ⟨k, -⟩ | ⟨k, -⟩ | ⟨k, -⟩ | ⟨k, -⟩ | ⟨-, -, -, k⟩ |
      ⟨-, k1, k2, k3, k⟩ | ⟨-, k1, q', m', x', k, k2, k3, k4⟩
    iterate 6 exact absurd k hmd
    · exact absurd (by rw [k]) (hstop _)
    · -- the change of phase
      have hdr : c.dr = true := by
        by_contra hdr
        have := (hR (by simpa using hdr)).2.2
        omega
      have hL := hL hdr
      have hl' : (next β n s av c).l = ⟨c.l.role, c.l.x, tgt c.l.g u, 2, 16 * n, c.l.m⟩ := by
        rw [hl, k]
      refine ⟨switch_step hb hbn hB hD hdr hL (by tauto) hl', Or.inr ⟨?_, by rw [hl']⟩⟩
      rw [hl']
      obtain ⟨e1, e2, e3, e4⟩ := hL
      unfold left
      rw [ite_eq_left rfl, ite_eq_right hmd]
      dsimp only
      omega
    · have hl' : (next β n s av c).l = ⟨c.l.role, x', tgt c.l.g u, k, q', m'⟩ := by rw [hl, k3]
      have hduo := duo_step (s := s) (av := av) (q' := q') (m' := m') (k := k) (x' := x')
        hb hB hD (u := u) (by tauto) k1 (by
          rcases k4 with ⟨e1, e2, e3, e4, -⟩ | ⟨e1, e2, e3, e4, -⟩ | ⟨e1, e2, e3, -⟩
          · exact Or.inl ⟨e1, e2, e3, e4⟩
          · exact Or.inr (Or.inl ⟨e1, e2, e3, e4⟩)
          · exact Or.inr (Or.inr ⟨e1, e2, e3⟩))
      dsimp only at hduo
      rw [← hl'] at hduo
      obtain ⟨D1, D2, D3, D4, D5, D6⟩ := hduo
      have hk : k ≠ 2 := by have := D2.1; rw [hl'] at this; dsimp only at this; omega
      have hx' : n ≤ x' := by omega
      have hpot := pot_le (next β n s av c).l (next β n s av c).a (next β n s av c).da
        D2.2.1 hbn
      have hlx : (next β n s av c).l.x = x' := by rw [hl']
      have hlq : (next β n s av c).l.q = q' := by rw [hl']
      have hlm : (next β n s av c).l.m = m' := by rw [hl']
      cases hdr : c.dr with
      | true =>
        have hL := hL hdr
        simp only [hdr, Bool.true_eq_false, false_and, not_false_eq_true, true_and, false_or] at hw
        subst hw
        have hr' : (next β n s av c).r = c.r := by simp [next, hdr]
        have hdr' : (next β n s av c).dr = true := by simp [next, hdr]
        have hm : q' + 1 = c.l.q ∧ m' = c.l.m := by omega
        refine ⟨⟨by omega, D1, Or.inl ⟨D2, fun _ => ?_, fun e => by rw [hdr'] at e; simp at e⟩⟩,
          Or.inl ⟨?_, by omega⟩⟩
        · rw [hr', hlm, hm.2]; exact hL
        · unfold left; rw [hl']; dsimp only
          rw [ite_eq_right hk, ite_eq_right hmd, hm.2]
      | false =>
        obtain ⟨hm, hRet, hrem⟩ := hR hdr
        have hr' : (next β n s av c).r = (resR n s av c).1 := by simp [next, hdr]
        have hdr' : (next β n s av c).dr =
            decide ((resR n s av c).1.x = β ∨ (resR n s av c).1.x = β + n) := by
          simp [next, hdr]
        simp only [hdr, true_and] at hw
        have hRet' := hRet
        obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ := hRet'
        by_cases hmeet : c.r.md = 2 ∧ c.r.x = c.l.x
        · -- the Retroguard reports
          obtain ⟨m1, m2⟩ := hmeet
          have hw2 : w = 2 := by omega
          have hq' : q' = 16 * n ∧ m' = c.l.m + 1 := by omega
          have hR1 : (resR n s av c).1 = { c.r with m := c.r.m + 1, md := 0 } := by
            simp [resR, ruleR, m1, m2, seen]
          obtain ⟨r10, r11⟩ := r9 m1
          have hmul : s * (c.r.m + 1) = s * c.r.m + s := Nat.mul_succ _ _
          have hlt : c.r.m + 1 ≤ n / s := by
            rw [Nat.le_div_iff_mul_le (by omega), Nat.mul_comm]; omega
          have hdf : (next β n s av c).dr = false := by
            rw [hdr', hR1]; simp only [decide_eq_false_iff_not]; omega
          refine ⟨⟨by omega, D1, Or.inl ⟨D2, fun e => by rw [hdf] at e; simp at e, fun _ => ?_⟩⟩,
            Or.inr ⟨?_, by omega⟩⟩
          · rw [hr', hR1, hlm, hlx, hlq]
            refine ⟨by dsimp only; omega, ?_, ?_⟩
            · unfold Ret; dsimp only; rw [hmul]; omega
            · unfold rem; dsimp only; rw [hmul, ite_eq_left rfl]; omega
          · unfold left; rw [hl']; dsimp only
            rw [ite_eq_right hk, ite_eq_right hmd]; omega
        · have hw2 : w ≠ 2 := by omega
          have hq' : q' + 1 = c.l.q ∧ m' = c.l.m := by omega
          obtain ⟨R1, R2, R3, R4⟩ := ret_step (s := s) (av := av) (c := c) (lx' := x')
            (by omega) hb d2 D3 D4 hRet hmeet
          refine ⟨⟨by omega, D1, Or.inl ⟨D2, fun e => ?_, fun e => ?_⟩⟩, Or.inl ⟨?_, by omega⟩⟩
          · rw [hdr', decide_eq_true_iff] at e
            rw [hr', hlm, hq'.2, hm]
            exact R3 (by omega)
          · rw [hdr', decide_eq_false_iff_not] at e
            obtain ⟨R5, R6, R7⟩ := R4 (by omega)
            rw [hr', hlm, hlx, hlq]
            refine ⟨by omega, R5, ?_⟩
            cases hav : av c.l.x with
            | true => have := D6 hav; omega
            | false =>
              have := R7 fun X hX1 hX2 => by
                by_contra hX
                have := h1 X c.l.x hX1 (by omega) (by omega) (by omega) (by simpa using hX) hav
                omega
              omega
          · unfold left; rw [hl']; dsimp only
            rw [ite_eq_right hk, ite_eq_right hmd, hq'.2]
  · have hP' := hP
    obtain ⟨p1, p2, ⟨p5, p6, p7, p8⟩, p4⟩ := hP'
    have hng : newG n s c.l.g c.l = max (c.l.g + 1) (2 * n - (s * c.l.m + s)) := by
      unfold newG; rw [ite_eq_left p1]
    have fin : ∀ x' g' q', (next β n s av c).l = ⟨c.l.role, x', g', 2, q', c.l.m⟩ →
        ((av (c.l.x - 1) = true ∧ x' + 1 = c.l.x ∧ β < x') ∨
          (av (c.l.x - 1) = false ∧ x' = c.l.x)) →
        ((u = 1 ∧ g' = newG n s c.l.g c.l ∧ q' = 16 * n) ∨
          (u ≠ 1 ∧ g' = c.l.g ∧ q' + 1 = c.l.q)) →
        Inv β n s (next β n s av c) ∧
      ((left β n s (next β n s av c).l ≤ left β n s c.l ∧ (next β n s av c).l.q + 1 ≤ c.l.q) ∨
       (left β n s (next β n s av c).l + 1 ≤ left β n s c.l ∧
          (next β n s av c).l.q ≤ 16 * n)) := by
      intro x' g' q' hl' hx hg
      refine ⟨search_step hb hbn h1 (by omega) hB hP hx ?_ hl', ?_⟩
      · rcases hg with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
        · rcases hu with ⟨hu, hu'⟩ | ⟨hu, hu'⟩
          · exact Or.inl ⟨hu, by omega, e2, e3⟩
          · omega
        · refine Or.inr ⟨fun h => ?_, e2, e3⟩
          rcases hu with ⟨hu, hu'⟩ | ⟨hu, hu'⟩
          · omega
          · exact hu h.1
      · rw [hl']; unfold left; dsimp only
        rw [ite_eq_left rfl, ite_eq_left p1]
        rcases hg with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
        · right
          have e4 : c.l.g < β + n := by
            rcases hu with ⟨hu, hu'⟩ | ⟨hu, hu'⟩
            · exact (b7 hu.1).2.2.2 (by omega) |> fun h => by omega
            · omega
          rw [e2, hng]; omega
        · left; rw [e2]; omega
    have hpeb : (if c.r.md = 1 ∧ c.l.x = c.r.g then 1 else 0) = 0 → c.l.x ≠ β + 1 := by
      intro e e'
      rw [ite_eq_left ⟨p5, by omega⟩] at e
      omega
    rcases key with ⟨-, -, k⟩ | ⟨-, k1, k2, k3, k⟩ | ⟨-, k1, k2, k3, k⟩ | ⟨-, -, -, -, k⟩ |
      ⟨-, k1, k2, k3, k4, k⟩ | ⟨-, k1, k2, k3, k4, k⟩ | ⟨k, -⟩ | ⟨k, -⟩ | ⟨k, -⟩
    · exact absurd (by rw [k]) (hstop _)
    · have := hpeb k1
      exact fin (c.l.x - 1) _ (16 * n) (by rw [hl, k, p1]) (Or.inl ⟨k3, by omega, by omega⟩)
        (Or.inl ⟨k2, rfl, rfl⟩)
    · exact fin c.l.x _ (16 * n) (by rw [hl, k, p1]) (Or.inr ⟨k3, rfl⟩) (Or.inl ⟨k2, rfl, rfl⟩)
    · exact absurd (by rw [k]) (hstop _)
    · have := hpeb k1
      exact fin (c.l.x - 1) _ (c.l.q - 1) (by rw [hl, k, p1]) (Or.inl ⟨k4, by omega, by omega⟩)
        (Or.inr ⟨k2, rfl, by omega⟩)
    · exact fin c.l.x _ (c.l.q - 1) (by rw [hl, k, p1]) (Or.inr ⟨k4, rfl⟩)
        (Or.inr ⟨k2, rfl, by omega⟩)
    · exact absurd p1 k
    · exact absurd p1 k
    · exact absurd p1 k

/-- **When the Leader stops, it knows the black hole.** -/
theorem stop_ok {β n s : ℕ} {av : ℕ → Bool} {c : AC} (hI : Inv β n s c) {o : List (Fin 2)}
    (ho : (resL n s av c).2 = .stop o) :
    (o = [1] ∧ c.l.x = β + 1) ∨
      (o = List.replicate (c.l.g - c.l.x) 0 ∧ c.l.x < c.l.g ∧ c.l.g = β + n) := by
  obtain ⟨hq, hB, hP⟩ := hI
  have key := ruleL_cases n s c.l (seen (c.da = false ∧ c.a.x = c.l.x) c.a)
    (seen (c.dr = false ∧ c.r.x = c.l.x) c.r)
    (if c.r.md = 1 ∧ c.l.x = c.r.g then 1 else 0) (av c.l.x) (av (c.l.x - 1))
  have hu := mdOf_seen (c.da = false ∧ c.a.x = c.l.x) c.a
  generalize mdOf (seen (c.da = false ∧ c.a.x = c.l.x) c.a) = u at key hu
  have hres : resL n s av c = ruleL n s c.l (seen (c.da = false ∧ c.a.x = c.l.x) c.a)
    (seen (c.dr = false ∧ c.r.x = c.l.x) c.r)
    (if c.r.md = 1 ∧ c.l.x = c.r.g then 1 else 0) (av c.l.x) (av (c.l.x - 1)) := rfl
  rw [← hres] at key
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hB
  have hA2 : c.l.md = 2 → c.l.q = 0 → c.l.g = β + n := by
    intro h2 h0
    rcases hP with hP | ⟨-, -, -, p4⟩
    · have := hP.1.1; omega
    · cases hda : c.da with
      | true => exact b6 hda
      | false => have := p4 hda; omega
  have hA1 : c.l.md = 1 → u = 3 → c.l.g = β + n := by
    intro h2 h0
    rcases hP with ⟨⟨-, -, -, -, d5⟩, -⟩ | hP
    · cases hda : c.da with
      | true => exact b6 hda
      | false =>
        have := (d5 h2).2
        simp only [hda, Bool.false_eq_true, false_or, true_and] at this hu
        omega
    · have := hP.1; omega
  rcases key with ⟨k1, k2, k⟩ | ⟨-, k1, k2, k3, k⟩ | ⟨-, k1, k2, k3, k⟩ | ⟨k1, -, -, k2, k⟩ |
      ⟨-, k1, k2, k3, k4, k⟩ | ⟨-, k1, k2, k3, k4, k⟩ | ⟨-, k1, k2, k⟩ | ⟨-, k1, k2, k3, k⟩ |
      ⟨-, k1, q', m', x', k, k2, k3, k4⟩
  · left
    rw [k] at ho
    have h3 : c.r.md = 1 ∧ c.l.x = c.r.g := by
      by_contra h; rw [ite_eq_right h] at k2; omega
    rcases hP with hP | ⟨-, -, ⟨-, p6, -⟩, -⟩
    · have := hP.1.1; omega
    · exact ⟨(Action.stop.inj ho).symm, by omega⟩
  · rw [k] at ho; cases ho
  · rw [k] at ho; cases ho
  · right; rw [k] at ho; exact ⟨(Action.stop.inj ho).symm, b2, hA2 k1 k2⟩
  · rw [k] at ho; cases ho
  · rw [k] at ho; cases ho
  · right; rw [k] at ho; exact ⟨(Action.stop.inj ho).symm, b2, hA1 k2 k1⟩
  · rw [k] at ho; cases ho
  · rcases k4 with ⟨-, -, -, -, k4⟩ | ⟨-, -, -, -, k4⟩ | ⟨-, -, -, k4⟩ <;>
      rw [k4] at ho <;> cases ho

/-! ## The ring, unrolled -/

/-- The node of the unrolled position `x`. -/
def nd {n : ℕ} (h : ZMod n) (x : ℕ) : ZMod n := h + (x : ZMod n)

/-- The next position is the clockwise neighbour. -/
theorem nd_succ {n : ℕ} (h : ZMod n) (x : ℕ) : nd h (x + 1) = nd h x + 1 := by
  unfold nd; push_cast; ring

/-- The previous position is the counter-clockwise neighbour. -/
theorem nd_pred {n : ℕ} (h : ZMod n) {x : ℕ} (hx : 1 ≤ x) : nd h (x - 1) = nd h x - 1 := by
  obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
  rw [nd_succ]; simp

/-- Positions `n` apart are the same node. -/
theorem nd_add_n {n : ℕ} (h : ZMod n) (x : ℕ) : nd h (x + n) = nd h x := by
  unfold nd; push_cast; simp

/-- Positions less than `n` apart are different nodes (ordered form). -/
theorem nd_inj_le {n : ℕ} (h : ZMod n) {x y : ℕ} (hxy : x ≤ y) (hy : y < x + n)
    (he : nd h x = nd h y) : x = y := by
  have h1 : ((y - x : ℕ) : ZMod n) = 0 := by
    rw [Nat.cast_sub hxy]
    have : (x : ZMod n) = y := add_left_cancel he
    rw [this, sub_self]
  rw [ZMod.natCast_eq_zero_iff] at h1
  have := Nat.eq_zero_of_dvd_of_lt h1 (by omega)
  omega

/-- Positions in a range of length `n` are the same node only when they are equal. -/
theorem nd_inj {n β : ℕ} (h : ZMod n) {x y : ℕ} (h1 : β ≤ x) (h2 : x < β + n) (h3 : β ≤ y)
    (h4 : y < β + n) : nd h x = nd h y ↔ x = y := by
  refine ⟨fun he => ?_, fun he => by rw [he]⟩
  rcases le_total x y with hle | hle
  · exact nd_inj_le h hle (by omega) he
  · exact (nd_inj_le h hle (by omega) he.symm).symm

/-- The unrolled positions of the black hole `nd h β` in the range. -/
theorem nd_bh {n β : ℕ} (h : ZMod n) {x : ℕ} (h1 : β ≤ x) (h2 : x ≤ β + n) :
    nd h x = nd h β ↔ (x = β ∨ x = β + n) := by
  constructor
  · intro he
    by_cases h3 : x = β + n
    · exact Or.inr h3
    · exact Or.inl ((nd_inj h h1 (by omega) le_rfl (by omega)).1 he)
  · rintro (rfl | rfl)
    · rfl
    · exact nd_add_n h β

/-- Port `0` leads clockwise. -/
theorem oring_nbr0 {n : ℕ} (hn : 3 ≤ n) (x : ZMod n) : (oring n hn).nbr x 0 = x + 1 := by
  simp [oring, Papers.BlackHoleRingTwoAgents.ringL]

/-- Port `1` leads counter-clockwise. -/
theorem oring_nbr1 {n : ℕ} (hn : 3 ≤ n) (x : ZMod n) : (oring n hn).nbr x 1 = x - 1 := by
  simp [oring, Papers.BlackHoleRingTwoAgents.ringL]

/-- Every node has two ports. -/
theorem oring_deg {n : ℕ} (hn : 3 ≤ n) (x : ZMod n) : (oring n hn).degree x = 2 := rfl

/-- The edge from `X` to `X + 1` is present. -/
def edge {n : ℕ} (h : ZMod n) (m : ZMod n → Fin 2 → Bool) (X : ℕ) : Bool := !(m (nd h X) 0)

/-- The two ends of an edge are missing together. -/
theorem miss_one {n : ℕ} {hn : 3 ≤ n} {miss : ℕ → ZMod n → Fin 2 → Bool}
    (hm : Admissible 1 (oring n hn) miss) (t : ℕ) (x : ZMod n) :
    miss t (x + 1) 1 = miss t x 0 := by
  have := hm.symm t x 0 (by rw [oring_deg]; norm_num)
  rw [oring_nbr0] at this
  rw [← this]
  congr 1

/-- Port `1` at the position `x` is the edge from `x - 1` to `x`. -/
theorem edge_dn {n : ℕ} {hn : 3 ≤ n} {miss : ℕ → ZMod n → Fin 2 → Bool}
    (hm : Admissible 1 (oring n hn) miss) (t : ℕ) (h : ZMod n) {x : ℕ} (hx : 1 ≤ x) :
    (!(miss t (nd h x) 1)) = edge h (miss t) (x - 1) := by
  unfold edge
  rw [← miss_one hm t (nd h (x - 1)), nd_pred h hx]
  simp

/-- At most one edge of the unrolled ring is missing in a round. -/
theorem edge_one {n β : ℕ} {hn : 3 ≤ n} {miss : ℕ → ZMod n → Fin 2 → Bool}
    (hm : Admissible 1 (oring n hn) miss) (t : ℕ) (h : ZMod n) : One β n (edge h (miss t)) := by
  intro X Y h1 h2 h3 h4 hX hY
  by_contra hne
  have hne' : nd h X ≠ nd h Y := fun e => hne ((nd_inj h h1 h2 h3 h4).1 e)
  have mX : miss t (nd h X) 0 = true := by simpa [edge] using hX
  have mY : miss t (nd h Y) 0 = true := by simpa [edge] using hY
  have hs : (({(nd h X, 0), (nd h Y, 0), (nd h X + 1, 1)} : Finset (ZMod n × Fin 2)) :
      Set (ZMod n × Fin 2)) ⊆ missingEnds (oring n hn) (miss t) := by
    intro p hp
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨by rw [oring_deg]; norm_num, mX⟩
    · exact ⟨by rw [oring_deg]; norm_num, mY⟩
    · exact ⟨by rw [oring_deg]; norm_num, by rw [miss_one hm]; exact mX⟩
  have : NeZero n := ⟨by omega⟩
  have h5 := Set.ncard_le_ncard hs (Set.toFinite _)
  rw [Set.ncard_coe_finset] at h5
  have h6 : ({(nd h X, 0), (nd h Y, 0), (nd h X + 1, 1)} : Finset (ZMod n × Fin 2)).card = 3 := by
    rw [Finset.card_eq_three]
    exact ⟨_, _, _, by simp [hne'], by simp, by simp, rfl⟩
  have h7 := hm.count t
  omega

/-- Following `k` times port `0` leads `k` positions clockwise. -/
theorem follow_up {n : ℕ} (hn : 3 ≤ n) (h : ZMod n) : ∀ k x : ℕ,
    follow (net (oring n hn)) (nd h x) (List.replicate k 0) = some (nd h (x + k)) := by
  intro k
  induction k with
  | zero => intro x; rfl
  | succ k ih =>
    intro x
    rw [List.replicate_succ]
    have e : (net (oring n hn)).nbr (nd h x) 0 = nd h (x + 1) := by
      rw [nd_succ]; exact oring_nbr0 hn _
    show (if (0 : Fin 2).val < 2 then _ else _) = _
    rw [ite_eq_left (by norm_num), e, ih]
    congr 2; omega

/-- Following port `1` leads one position counter-clockwise. -/
theorem follow_dn {n : ℕ} (hn : 3 ≤ n) (h : ZMod n) (x : ℕ) :
    follow (net (oring n hn)) (nd h (x + 1)) [1] = some (nd h x) := by
  have e : (net (oring n hn)).nbr (nd h (x + 1)) 1 = nd h x := by
    rw [nd_succ]; exact (oring_nbr1 hn _).trans (by ring)
  show (if (1 : Fin 2).val < 2 then _ else _) = _
  rw [ite_eq_left (by norm_num), e]; rfl

/-! ## The engine's run follows the unrolled execution -/

/-- The engine's configuration `c` is the unrolled one `A`. -/
structure Rep {n : ℕ} (h : ZMod n) (c : DConfig (ZMod n) ℕ 2 3) (A : AC) : Prop where
  s0 : c.base.state 0 = enc A.l
  s1 : c.base.state 1 = enc A.a
  s2 : c.base.state 2 = enc A.r
  r0 : A.l.role = 0
  r1 : A.a.role = 1
  r2 : A.r.role = 2
  t0 : c.base.status 0 = .here
  t1 : c.base.status 1 = if A.da = true then .dead else .here
  t2 : c.base.status 2 = if A.dr = true then .dead else .here
  p0 : c.base.pos 0 = nd h A.l.x
  p1 : A.da = false → c.base.pos 1 = nd h A.a.x
  p2 : A.dr = false → c.base.pos 2 = nd h A.r.x
  bd : ∀ y, c.base.board y = if A.r.md = 1 ∧ y = nd h A.r.g then 1 else 0
  hd : A.dr = false → c.held 2 = if A.r.md = 1 then 0 else 1

/-- The positions of the living agents, and the pebble, are strictly between the two copies of the
black hole. -/
structure Rng (β n : ℕ) (A : AC) : Prop where
  l1 : β < A.l.x
  l2 : A.l.x < β + n
  a1 : A.da = false → β < A.a.x ∧ A.a.x < β + n
  r1 : A.dr = false → β < A.r.x ∧ A.r.x < β + n
  g1 : β < A.r.g ∧ A.r.g < β + n

/-- The three agents in identifier order. -/
theorem finRange3 : List.finRange 3 = [0, 1, 2] := by decide

/-- The Leader sees the Avanguard exactly when it is alive at the same position. -/
theorem mate_l1 {n β : ℕ} {h : ZMod n} {c : DConfig (ZMod n) ℕ 2 3} {A : AC} (R : Rep h c A)
    (G : Rng β n A) : mate 1 ((mateIds c.base 0).map c.base.state) =
      seen (A.da = false ∧ A.a.x = A.l.x) A.a := by
  have e2 : c.base.state 2 = enc A.r := R.s2
  cases hd : A.da with
  | true =>
    have := R.t1; rw [ite_eq_left hd] at this
    unfold mate mateIds
    rw [finRange3]
    by_cases h2 : c.base.status 2 = .here ∧ c.base.pos 2 = c.base.pos 0 <;>
      simp [this, h2, R.s2, dec_enc, R.r2, seen]
  | false =>
    have := R.t1; rw [ite_eq_right (by simp [hd])] at this
    have hp : c.base.pos 1 = c.base.pos 0 ↔ A.a.x = A.l.x := by
      rw [R.p1 hd, R.p0]
      have := G.a1 hd; have := G.l1; have := G.l2
      exact nd_inj h (β := β) (by omega) (by omega) (by omega) (by omega)
    unfold mate mateIds
    rw [finRange3]
    by_cases h1 : A.a.x = A.l.x <;>
    by_cases h2 : c.base.status 2 = .here ∧ c.base.pos 2 = c.base.pos 0 <;>
      simp [this, hp, h1, h2, R.s1, R.s2, dec_enc, R.r1, R.r2, seen]

/-- The Leader sees the Retroguard exactly when it is alive at the same position. -/
theorem mate_l2 {n β : ℕ} {h : ZMod n} {c : DConfig (ZMod n) ℕ 2 3} {A : AC} (R : Rep h c A)
    (G : Rng β n A) : mate 2 ((mateIds c.base 0).map c.base.state) =
      seen (A.dr = false ∧ A.r.x = A.l.x) A.r := by
  cases hd : A.dr with
  | true =>
    have := R.t2; rw [ite_eq_left hd] at this
    unfold mate mateIds
    rw [finRange3]
    by_cases h2 : c.base.status 1 = .here ∧ c.base.pos 1 = c.base.pos 0 <;>
      simp [this, h2, R.s1, dec_enc, R.r1, seen]
  | false =>
    have := R.t2; rw [ite_eq_right (by simp [hd])] at this
    have hp : c.base.pos 2 = c.base.pos 0 ↔ A.r.x = A.l.x := by
      rw [R.p2 hd, R.p0]
      have := G.r1 hd; have := G.l1; have := G.l2
      exact nd_inj h (β := β) (by omega) (by omega) (by omega) (by omega)
    unfold mate mateIds
    rw [finRange3]
    by_cases h1 : A.r.x = A.l.x <;>
    by_cases h2 : c.base.status 1 = .here ∧ c.base.pos 1 = c.base.pos 0 <;>
      simp [this, hp, h1, h2, R.s1, R.s2, dec_enc, R.r1, R.r2, seen]

/-- The Avanguard sees the Leader exactly when they are at the same position. -/
theorem mate_a {n β : ℕ} {h : ZMod n} {c : DConfig (ZMod n) ℕ 2 3} {A : AC} (R : Rep h c A)
    (G : Rng β n A) (hd : A.da = false) : mate 0 ((mateIds c.base 1).map c.base.state) =
      seen (A.l.x = A.a.x) A.l := by
  have hp : c.base.pos 0 = c.base.pos 1 ↔ A.l.x = A.a.x := by
    rw [R.p1 hd, R.p0]
    have := G.a1 hd; have := G.l1; have := G.l2
    exact nd_inj h (β := β) (by omega) (by omega) (by omega) (by omega)
  unfold mate mateIds
  rw [finRange3]
  by_cases h1 : A.l.x = A.a.x <;>
  by_cases h2 : c.base.status 2 = .here ∧ c.base.pos 2 = c.base.pos 1 <;>
    simp [R.t0, hp, h1, h2, R.s0, R.s2, dec_enc, R.r0, R.r2, seen]

/-- The Retroguard sees the Leader exactly when they are at the same position. -/
theorem mate_r {n β : ℕ} {h : ZMod n} {c : DConfig (ZMod n) ℕ 2 3} {A : AC} (R : Rep h c A)
    (G : Rng β n A) (hd : A.dr = false) : mate 0 ((mateIds c.base 2).map c.base.state) =
      seen (A.l.x = A.r.x) A.l := by
  have hp : c.base.pos 0 = c.base.pos 2 ↔ A.l.x = A.r.x := by
    rw [R.p2 hd, R.p0]
    have := G.r1 hd; have := G.l1; have := G.l2
    exact nd_inj h (β := β) (by omega) (by omega) (by omega) (by omega)
  unfold mate mateIds
  rw [finRange3]
  by_cases h1 : A.l.x = A.r.x <;>
  by_cases h2 : c.base.status 1 = .here ∧ c.base.pos 1 = c.base.pos 2 <;>
    simp [R.t0, hp, h1, h2, R.s0, R.s1, dec_enc, R.r0, R.r1, seen]

/-- The agents' results are the unrolled ones. -/
theorem res_eq {n β s : ℕ} (hn : 3 ≤ n) {h : ZMod n} {c : DConfig (ZMod n) ℕ 2 3} {A : AC}
    {miss : ℕ → ZMod n → Fin 2 → Bool} (hm : Admissible 1 (oring n hn) miss) (t : ℕ)
    (R : Rep h c A) (G : Rng β n A) :
    dres (oring n hn) (miss t) .seeing (prot n s) c 0 =
        (enc (resL n s (edge h (miss t)) A).1, 0, .keep, (resL n s (edge h (miss t)) A).2) ∧
    (A.da = false → dres (oring n hn) (miss t) .seeing (prot n s) c 1 =
        (enc (resA n s (edge h (miss t)) A).1, 0, (resA n s (edge h (miss t)) A).2.1,
          (resA n s (edge h (miss t)) A).2.2)) ∧
    (A.dr = false → dres (oring n hn) (miss t) .seeing (prot n s) c 2 =
        (enc (resR n s (edge h (miss t)) A).1, 0, (resR n s (edge h (miss t)) A).2.1,
          (resR n s (edge h (miss t)) A).2.2)) := by
  have hl1 := G.l1
  refine ⟨?_, fun hd => ?_, fun hd => ?_⟩
  · have hb : c.base.board (c.base.pos 0) = if A.r.md = 1 ∧ A.l.x = A.r.g then 1 else 0 := by
      rw [R.bd, R.p0]
      have := G.g1; have := G.l2
      have e := nd_inj h (β := β) (x := A.l.x) (y := A.r.g) (by omega) (by omega) (by omega)
        (by omega)
      simp only [e]
    have hv0 : (dview (oring n hn) (miss t) .seeing c 0).avail 0 = edge h (miss t) A.l.x := by
      show (!(miss t (c.base.pos 0) 0)) = _
      rw [R.p0]; rfl
    have hv1 : (dview (oring n hn) (miss t) .seeing c 0).avail 1 =
        edge h (miss t) (A.l.x - 1) := by
      show (!(miss t (c.base.pos 0) 1)) = _
      rw [R.p0]; exact edge_dn hm t h (by omega)
    have e1 := mate_l1 R G
    have e2 := mate_l2 R G
    unfold dres prot
    simp only [R.s0, dec_enc]
    unfold rule
    rw [ite_eq_left R.r0, hv0, hv1]
    show (_, _, _, _) = _
    simp only [dview, e1, e2, hb]
    rfl
  · have h2 := (G.a1 hd).1
    have hv0 : (dview (oring n hn) (miss t) .seeing c 1).avail 0 = edge h (miss t) A.a.x := by
      show (!(miss t (c.base.pos 1) 0)) = _
      rw [R.p1 hd]; rfl
    have hv1 : (dview (oring n hn) (miss t) .seeing c 1).avail 1 =
        edge h (miss t) (A.a.x - 1) := by
      show (!(miss t (c.base.pos 1) 1)) = _
      rw [R.p1 hd]; exact edge_dn hm t h (by omega)
    have e1 := mate_a R G hd
    unfold dres prot
    simp only [R.s1, dec_enc]
    unfold rule
    rw [ite_eq_right (by rw [R.r1]; norm_num), ite_eq_left R.r1, hv0, hv1]
    simp only [dview, e1]
    rfl
  · have h2 := (G.r1 hd).1
    have hv0 : (dview (oring n hn) (miss t) .seeing c 2).avail 0 = edge h (miss t) A.r.x := by
      show (!(miss t (c.base.pos 2) 0)) = _
      rw [R.p2 hd]; rfl
    have hv1 : (dview (oring n hn) (miss t) .seeing c 2).avail 1 =
        edge h (miss t) (A.r.x - 1) := by
      show (!(miss t (c.base.pos 2) 1)) = _
      rw [R.p2 hd]; exact edge_dn hm t h (by omega)
    have e1 := mate_r R G hd
    unfold dres prot
    simp only [R.s2, dec_enc]
    unfold rule
    rw [ite_eq_right (by rw [R.r2]; norm_num), ite_eq_right (by rw [R.r2]; norm_num), hv0, hv1]
    simp only [dview, e1]
    rfl

/-- What an action does to the unrolled position. -/
def Goes (av : ℕ → Bool) (x x' : ℕ) (a : Action 2) : Prop :=
  (a = .go 0 ∧ av x = true ∧ x' = x + 1) ∨ (a = .go 1 ∧ av (x - 1) = true ∧ x' = x - 1) ∨
    (a = .wait ∧ x' = x)

/-- The Avanguard's action moves it to its new position; it never uses its pebble. -/
theorem goes_A (n s : ℕ) (av : ℕ → Bool) (A : AC) :
    Goes av A.a.x (resA n s av A).1.x (resA n s av A).2.2 ∧ (resA n s av A).2.1 = .keep ∧
      (resA n s av A).1.role = A.a.role := by
  have key := ruleA_cases n s A.a A.l (A.l.x = A.a.x) (av A.a.x) (av (A.a.x - 1))
  unfold Goes resA
  rcases key with ⟨k1, k2, k3, k⟩ | ⟨k1, k2, k3, k⟩ | ⟨k1, k2, k⟩ | ⟨k1, k2, k3, k⟩ |
    ⟨k1, k2, k3, k⟩ | ⟨k1, k2, k3, k⟩ | ⟨k1, k2, k3, k⟩ <;> rw [k] <;> simp [*]

/-- The Retroguard's action moves it to its new position; its pebble lies on the node `g` exactly
in the mode `1`. -/
theorem goes_R (n s : ℕ) (av : ℕ → Bool) (A : AC) :
    Goes av A.r.x (resR n s av A).1.x (resR n s av A).2.2 ∧
      (resR n s av A).1.role = A.r.role ∧
      (((resR n s av A).2.1 = .keep ∧ ((resR n s av A).1.md = 1 ↔ A.r.md = 1) ∧
          (resR n s av A).1.g = A.r.g) ∨
        ((resR n s av A).2.1 = .drop ∧ A.r.md ≠ 1 ∧ (resR n s av A).1.md = 1 ∧
          (resR n s av A).1.g = A.r.g ∧ A.r.x = A.r.g) ∨
        ((resR n s av A).2.1 = .pick ∧ A.r.md = 1 ∧ (resR n s av A).1.md ≠ 1 ∧
          A.r.x = A.r.g)) := by
  have key := ruleR_cases n s A.r A.l (A.l.x = A.r.x) (av A.r.x) (av (A.r.x - 1))
  unfold Goes resR
  rcases key with ⟨k1, k2, k3, k⟩ | ⟨k1, k2, k3, k4, k⟩ | ⟨k1, k2, k3, k⟩ | ⟨k1, k2, k⟩ |
    ⟨k1, k2, k⟩ | ⟨k1, k2, k3, k⟩ | ⟨k1, k2, k3, k⟩ | ⟨k1, k2, k3, k⟩ |
    ⟨k1, k2, k3, k4, k⟩ | ⟨k1, k2, k3, k4, k⟩ <;> rw [k] <;> simp [*]
  rw [← k2]; exact k4

/-- The Leader stops, or its action moves it to its new position. -/
theorem goes_L (n s : ℕ) (av : ℕ → Bool) (A : AC) :
    (∃ o, (resL n s av A).2 = .stop o) ∨
      (Goes av A.l.x (resL n s av A).1.x (resL n s av A).2 ∧
        (resL n s av A).1.role = A.l.role) := by
  have key := ruleL_cases n s A.l (seen (A.da = false ∧ A.a.x = A.l.x) A.a)
    (seen (A.dr = false ∧ A.r.x = A.l.x) A.r)
    (if A.r.md = 1 ∧ A.l.x = A.r.g then 1 else 0) (av A.l.x) (av (A.l.x - 1))
  have hres : resL n s av A = ruleL n s A.l (seen (A.da = false ∧ A.a.x = A.l.x) A.a)
    (seen (A.dr = false ∧ A.r.x = A.l.x) A.r)
    (if A.r.md = 1 ∧ A.l.x = A.r.g then 1 else 0) (av A.l.x) (av (A.l.x - 1)) := rfl
  rw [← hres] at key
  unfold Goes
  rcases key with ⟨k1, k2, k⟩ | ⟨-, k1, k2, k3, k⟩ | ⟨-, k1, k2, k3, k⟩ | ⟨k1, -, -, k2, k⟩ |
      ⟨-, k1, k2, k3, k4, k⟩ | ⟨-, k1, k2, k3, k4, k⟩ | ⟨-, k1, k2, k⟩ | ⟨-, k1, k2, k3, k⟩ |
      ⟨-, k1, q', m', x', k, k2, k3, k4⟩
  · exact Or.inl ⟨_, by rw [k]⟩
  · right; rw [k]; simp [k3]
  · right; rw [k]; simp
  · exact Or.inl ⟨_, by rw [k]⟩
  · right; rw [k]; simp [k4]
  · right; rw [k]; simp
  · exact Or.inl ⟨_, by rw [k]⟩
  · right; rw [k]; simp
  · right
    rw [k3]
    rcases k4 with ⟨-, e1, e2, -, k4⟩ | ⟨-, -, e2, -, k4⟩ | ⟨-, e2, -, k4⟩ <;>
      rw [k4] <;> simp [*]

/-- An unrolled move is the engine's move. -/
theorem dafter_goes {n β : ℕ} (hn : 3 ≤ n) {h : ZMod n} {miss : ℕ → ZMod n → Fin 2 → Bool}
    (hm : Admissible 1 (oring n hn) miss) (t : ℕ) {x x' : ℕ} {a : Action 2}
    (h1 : β < x) (h2 : x < β + n) (hg : Goes (edge h (miss t)) x x' a) (e : Option (Fin 2)) :
    (dafter (oring n hn) (nd h β) (nd h x) e (miss t (nd h x)) a).1 = nd h x' ∧
    (dafter (oring n hn) (nd h β) (nd h x) e (miss t (nd h x)) a).2.2.1 =
      if x' = β ∨ x' = β + n then .dead else .here := by
  rcases hg with ⟨rfl, h3, rfl⟩ | ⟨rfl, h3, rfl⟩ | ⟨rfl, rfl⟩
  · have h4 : miss t (nd h x) 0 = false := by simpa [edge] using h3
    have h5 := nd_bh h (β := β) (x := x + 1) (by omega) (by omega)
    unfold dafter
    simp only [oring_deg, h4, oring_nbr0, ← nd_succ, h5]
    simp
  · have h4 : miss t (nd h x) 1 = false := by
      rw [← edge_dn hm t h (by omega)] at h3; simpa using h3
    have h5 := nd_bh h (β := β) (x := x - 1) (by omega) (by omega)
    unfold dafter
    simp only [oring_deg, h4, oring_nbr1, ← nd_pred h (show 1 ≤ x by omega), h5]
    simp
  · unfold dafter
    exact ⟨rfl, (ite_eq_right (by omega)).symm⟩

/-- The pebble operations at a node, when only the Retroguard has one. -/
theorem peb_fold {n : ℕ} (c : DConfig (ZMod n) ℕ 2 3) (ops : Fin 3 → PebOp) (cnt : ℕ)
    (h0 : ops 0 = .keep) (h1 : c.base.status 1 = .here → ops 1 = .keep) (x : ZMod n) :
    pebFold ops c.held cnt (writers c.base x) =
        (if c.base.status 2 = .here ∧ c.base.pos 2 = x then (pebStep (c.held 2) cnt (ops 2)).2
          else cnt) ∧
      pebFold ops c.held cnt ((writers c.base x).filter fun j => decide (j < 2)) = cnt := by
  unfold pebFold writers
  rw [finRange3]
  by_cases a0 : c.base.status 0 = .here ∧ c.base.pos 0 = x <;>
  by_cases a1 : c.base.status 1 = .here ∧ c.base.pos 1 = x <;>
  by_cases a2 : c.base.status 2 = .here ∧ c.base.pos 2 = x
  all_goals
    first
    | (have h1 := h1 a1.1
       constructor <;> simp [a0, a1, a2, h0, h1, pebStep])
    | (constructor <;> simp [a0, a1, a2, h0, pebStep])

/-- **One engine round is one unrolled round.** -/
theorem rep_step {n β s : ℕ} (hn : 3 ≤ n) {h : ZMod n} {c : DConfig (ZMod n) ℕ 2 3} {A : AC}
    {miss : ℕ → ZMod n → Fin 2 → Bool} (hm : Admissible 1 (oring n hn) miss) (t : ℕ)
    (R : Rep h c A) (G : Rng β n A)
    (hstop : ∀ o, (resL n s (edge h (miss t)) A).2 ≠ .stop o)
    (hx : β < (resL n s (edge h (miss t)) A).1.x ∧ (resL n s (edge h (miss t)) A).1.x < β + n) :
    Rep h (dround (oring n hn) (nd h β) (miss t) .tokens .seeing (prot n s) c)
      (next β n s (edge h (miss t)) A) := by
  obtain ⟨E0, E1, E2⟩ := res_eq (s := s) hn hm t R G
  rcases goes_L n s (edge h (miss t)) A with ⟨o, ho⟩ | ⟨L1, L2⟩
  · exact absurd ho (hstop o)
  obtain ⟨A1, A2, A3⟩ := goes_A n s (edge h (miss t)) A
  obtain ⟨R1, R2, R3⟩ := goes_R n s (edge h (miss t)) A
  generalize hav : edge h (miss t) = av at *
  have M0 := dafter_goes hn hm t G.l1 G.l2 (x' := (resL n s av A).1.x) (a := (resL n s av A).2)
        (by rw [hav]; exact L1) (c.base.entry 0)
  have st0' : dmoveOf (oring n hn) (nd h β) (miss t) .seeing (prot n s) c 0 =
      dafter (oring n hn) (nd h β) (nd h A.l.x) (c.base.entry 0) (miss t (nd h A.l.x))
        (resL n s av A).2 := by
    unfold dmoveOf; rw [ite_eq_left R.t0, E0, R.p0]
  have hop0 : (dres (oring n hn) (miss t) .seeing (prot n s) c 0).2.2.1 = .keep := by rw [E0]
  have hop1 : c.base.status 1 = .here →
      (dres (oring n hn) (miss t) .seeing (prot n s) c 1).2.2.1 = .keep := by
    intro h1
    have hd : A.da = false := by
      cases hd : A.da with
      | false => rfl
      | true => rw [R.t1, ite_eq_left hd] at h1; cases h1
    rw [E1 hd]; exact A2
  have PF := fun x => peb_fold c
    (fun j => (dres (oring n hn) (miss t) .seeing (prot n s) c j).2.2.1) (c.base.board x)
    hop0 hop1 x
  -- the Avanguard
  have HA : (dround (oring n hn) (nd h β) (miss t) .tokens .seeing (prot n s) c).base.state 1 =
        enc (next β n s av A).a ∧
      (dround (oring n hn) (nd h β) (miss t) .tokens .seeing (prot n s) c).base.status 1 =
        (if (next β n s av A).da = true then .dead else .here) ∧
      ((next β n s av A).da = false →
        (dround (oring n hn) (nd h β) (miss t) .tokens .seeing (prot n s) c).base.pos 1 =
          nd h (next β n s av A).a.x) ∧ (next β n s av A).a.role = 1 := by
    cases hd : A.da with
    | true =>
      have h1 := R.t1; rw [ite_eq_left hd] at h1
      simp [dround, dmoveOf, h1, next, hd, R.s1, R.r1]
    | false =>
      have h1 := R.t1; rw [ite_eq_right (by simp [hd])] at h1
      have M := dafter_goes hn hm t (G.a1 hd).1 (G.a1 hd).2 (x' := (resA n s av A).1.x) (a :=
        (resA n s av A).2.2)
        (by rw [hav]; exact A1) (c.base.entry 1)
      have st : dmoveOf (oring n hn) (nd h β) (miss t) .seeing (prot n s) c 1 =
          dafter (oring n hn) (nd h β) (nd h A.a.x) (c.base.entry 1) (miss t (nd h A.a.x))
            (resA n s av A).2.2 := by
        unfold dmoveOf; rw [ite_eq_left h1, E1 hd, R.p1 hd]
      refine ⟨?_, ?_, fun _ => ?_, ?_⟩
      · simp only [dround, h1, ite_true, E1 hd]; simp [next, hd]
      · simp only [dround, st, M.2]; simp [next, hd]
      · simp only [dround, st, M.1]; simp [next, hd]
      · simp [next, hd, A3, R.r1]
  have HR : (dround (oring n hn) (nd h β) (miss t) .tokens .seeing (prot n s) c).base.state 2 =
        enc (next β n s av A).r ∧
      (dround (oring n hn) (nd h β) (miss t) .tokens .seeing (prot n s) c).base.status 2 =
        (if (next β n s av A).dr = true then .dead else .here) ∧
      ((next β n s av A).dr = false →
        (dround (oring n hn) (nd h β) (miss t) .tokens .seeing (prot n s) c).base.pos 2 =
          nd h (next β n s av A).r.x) ∧ (next β n s av A).r.role = 2 ∧
      (∀ y, (dround (oring n hn) (nd h β) (miss t) .tokens .seeing (prot n s) c).base.board y =
        if (next β n s av A).r.md = 1 ∧ y = nd h (next β n s av A).r.g then 1 else 0) ∧
      ((next β n s av A).dr = false →
        (dround (oring n hn) (nd h β) (miss t) .tokens .seeing (prot n s) c).held 2 =
          if (next β n s av A).r.md = 1 then 0 else 1) := by
    have hbd : ∀ y, (dround (oring n hn) (nd h β) (miss t) .tokens .seeing (prot n s) c).base.board
        y = (if c.base.status 2 = .here ∧ c.base.pos 2 = y then
          (pebStep (c.held 2) (c.base.board y)
            (dres (oring n hn) (miss t) .seeing (prot n s) c 2).2.2.1).2
          else c.base.board y) := fun y => (PF y).1
    cases hd : A.dr with
    | true =>
      have h1 := R.t2; rw [ite_eq_left hd] at h1
      have hr : (next β n s av A).r = A.r := by simp [next, hd]
      have hdr : (next β n s av A).dr = true := by simp [next, hd]
      rw [hr, hdr]
      refine ⟨?_, ?_, fun e => by simp at e, R.r2, fun y => ?_, fun e => by simp at e⟩
      · simp [dround, h1, R.s2]
      · simp [dround, dmoveOf, h1]
      · rw [hbd, ite_eq_right (by simp [h1])]; exact R.bd y
    | false =>
      have h1 := R.t2; rw [ite_eq_right (by simp [hd])] at h1
      have M := dafter_goes hn hm t (G.r1 hd).1 (G.r1 hd).2 (x' := (resR n s av A).1.x) (a :=
        (resR n s av A).2.2)
        (by rw [hav]; exact R1) (c.base.entry 2)
      have st : dmoveOf (oring n hn) (nd h β) (miss t) .seeing (prot n s) c 2 =
          dafter (oring n hn) (nd h β) (nd h A.r.x) (c.base.entry 2) (miss t (nd h A.r.x))
            (resR n s av A).2.2 := by
        unfold dmoveOf; rw [ite_eq_left h1, E2 hd, R.p2 hd]
      have hr : (next β n s av A).r = (resR n s av A).1 := by simp [next, hd]
      have hhd : (dround (oring n hn) (nd h β) (miss t) .tokens .seeing (prot n s) c).held 2 =
          (pebStep (c.held 2) (c.base.board (c.base.pos 2))
            (dres (oring n hn) (miss t) .seeing (prot n s) c 2).2.2.1).1 := by
        show newHeld .tokens c _ 2 = _
        unfold newHeld
        simp only [h1, ite_true]
        rw [(PF (c.base.pos 2)).2]
      have hop : (dres (oring n hn) (miss t) .seeing (prot n s) c 2).2.2.1 =
        (resR n s av A).2.1 := by rw [E2 hd]
      have hB := R.bd
      have hH := R.hd hd
      have hP := R.p2 hd
      refine ⟨?_, ?_, fun _ => ?_, by rw [hr, R2, R.r2], fun y => ?_, fun _ => ?_⟩
      · simp only [dround, h1, ite_true, E2 hd]; rw [hr]
      · simp only [dround, st, M.2]; simp [next, hd]
      · simp only [dround, st, M.1]; rw [hr]
      · rw [hbd, hop, hr, hP, hB y, hH]
        rcases R3 with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3, e4, e5⟩ | ⟨e1, e2, e3, e5⟩
        · rw [e1, e3]; simp only [e2]; simp [pebStep]
        · rw [e1, e4, e5]
          by_cases hy : nd h A.r.g = y
          · simp [h1, hy, e2, e3, pebStep]
          · have hy' : ¬ y = nd h A.r.g := fun e => hy e.symm
            simp [hy, hy', e2]
        · rw [e1, e5]
          by_cases hy : nd h A.r.g = y
          · simp [h1, hy, e2, e3, pebStep]
          · have hy' : ¬ y = nd h A.r.g := fun e => hy e.symm
            simp [hy, hy', e3]
      · rw [hhd, hop, hr, hP, hB, hH]
        rcases R3 with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3, e4, e5⟩ | ⟨e1, e2, e3, e5⟩
        · rw [e1]; simp only [e2]; simp [pebStep]
        · rw [e1]; simp [e2, e3, pebStep]
        · rw [e1, e5]; simp [e2, e3, pebStep]
  obtain ⟨a1, a2, a3, a4⟩ := HA
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := HR
  refine ⟨?_, a1, b1, ?_, a4, b4, ?_, a2, b2, ?_, a3, b3, b5, b6⟩
  · simp only [dround, R.t0, ite_true, E0]; rfl
  · show (resL n s av A).1.role = 0
    rw [L2, R.r0]
  · simp only [dround, st0', M0.2]
    exact ite_eq_right (by omega)
  · simp only [dround, st0', M0.1]; rfl

/-! ## Agents that stopped, and agents that never stop -/

/-- An agent that has terminated keeps its status and its node. -/
theorem done_step {n : ℕ} (hn : 3 ≤ n) (b : ZMod n) (m : ZMod n → Fin 2 → Bool)
    (P : DProtocol ℕ 2) (c : DConfig (ZMod n) ℕ 2 3) (i : Fin 3) {o : List (Fin 2)}
    (hi : c.base.status i = .done o) :
    (dround (oring n hn) b m .tokens .seeing P c).base.status i = .done o ∧
      (dround (oring n hn) b m .tokens .seeing P c).base.pos i = c.base.pos i := by
  simp [dround, dmoveOf, hi]

/-- Every optional mate has the form `seen P l`. -/
theorem seen_surj (ml : Option St) : ∃ (P : Prop) (_ : Decidable P) (l : St), ml = seen P l := by
  cases ml with
  | none => exact ⟨False, inferInstance, ⟨0, 0, 0, 0, 0, 0⟩, rfl⟩
  | some l => exact ⟨True, inferInstance, l, rfl⟩

/-- The rules of Avanguard and Retroguard keep the role and never stop. -/
theorem rule_never (n s : ℕ) (a : St) (v : DView ℕ 2) (ha : a.role ≠ 0) :
    (rule n s a v).1.role = a.role ∧ ∀ o, (rule n s a v).2.2 ≠ .stop o := by
  obtain ⟨P, _, l, hl⟩ := seen_surj (mate 0 v.mates)
  unfold rule
  rw [ite_eq_right ha, hl]
  by_cases h1 : a.role = 1
  · rw [ite_eq_left h1]
    rcases ruleA_cases n s a l P (v.avail 0) (v.avail 1) with ⟨k1, k2, k3, k⟩ | ⟨k1, k2, k3, k⟩ |
      ⟨k1, k2, k⟩ | ⟨k1, k2, k3, k⟩ | ⟨k1, k2, k3, k⟩ | ⟨k1, k2, k3, k⟩ | ⟨k1, k2, k3, k⟩ <;>
      rw [k] <;> simp
  · rw [ite_eq_right h1]
    rcases ruleR_cases n s a l P (v.avail 0) (v.avail 1) with ⟨k1, k2, k3, k⟩ |
      ⟨k1, k2, k3, k4, k⟩ | ⟨k1, k2, k3, k⟩ | ⟨k1, k2, k⟩ | ⟨k1, k2, k⟩ | ⟨k1, k2, k3, k⟩ |
      ⟨k1, k2, k3, k⟩ | ⟨k1, k2, k3, k⟩ | ⟨k1, k2, k3, k4, k⟩ | ⟨k1, k2, k3, k4, k⟩ <;>
      rw [k] <;> simp

/-- An action other than `stop` does not terminate the agent. -/
theorem dafter_not_done {n : ℕ} (hn : 3 ≤ n) (b x : ZMod n) (e : Option (Fin 2))
    (bl : Fin 2 → Bool) {a : Action 2} (ha : ∀ o, a ≠ .stop o) (o : List (Fin 2)) :
    (dafter (oring n hn) b x e bl a).2.2.1 ≠ .done o := by
  cases a with
  | wait => simp [dafter]
  | go p => unfold dafter; dsimp only; split_ifs <;> simp
  | stop o' => exact absurd rfl (ha o')

/-- Avanguard and Retroguard never terminate. -/
theorem never_done {n : ℕ} (hn : 3 ≤ n) (s : ℕ) (b h : ZMod n) (miss : ℕ → ZMod n → Fin 2 → Bool)
    (i : Fin 3) (hi : i ≠ 0) (t : ℕ) :
    (dec ((drun (k := 3) (oring n hn) b h miss .tokens 1 .seeing (prot n s) t).base.state i)).role
        = i.val ∧
      ∀ o, (drun (k := 3) (oring n hn) b h miss .tokens 1 .seeing (prot n s) t).base.status i ≠
        .done o := by
  have hi' : i.val ≠ 0 := fun e => hi (Fin.ext e)
  induction t with
  | zero =>
    refine ⟨?_, fun o => by simp [drun, dinit]⟩
    show (dec (enc (st0 n i.val))).role = _
    rw [dec_enc]; rfl
  | succ t ih =>
    obtain ⟨h1, h2⟩ := ih
    simp only [drun]
    generalize drun (k := 3) (oring n hn) b h miss .tokens 1 .seeing (prot n s) t = c at *
    by_cases hc : c.base.status i = .here
    · obtain ⟨r1, r2⟩ := rule_never n s (dec (c.base.state i))
        (dview (oring n hn) (miss t) .seeing c i) (by rw [h1]; exact hi')
      constructor
      · simp only [dround, hc, ite_true]
        show (dec (enc _)).role = _
        rw [dec_enc, r1, h1]
      · intro o
        simp only [dround, dmoveOf, hc, ite_true]
        exact dafter_not_done hn _ _ _ _ r2 o
    · constructor
      · simp only [dround, hc, ite_false]; exact h1
      · intro o
        simp only [dround, dmoveOf, hc, ite_false]; exact h2 o

/-! ## The run -/

/-- The rounds still to come. -/
def wait (β n s : ℕ) (c : AC) : ℕ := c.l.q + (16 * n + 1) * left β n s c.l

/-- The invariant keeps the living agents and the pebble off the black hole. -/
theorem rng_of_inv {β n s : ℕ} {c : AC} (hb : 1 ≤ β) (hI : Inv β n s c) :
    Rng β n c := by
  obtain ⟨-, ⟨b1, b2, b3, b4, b5, b6, b7⟩, hP⟩ := hI
  have ha : c.da = false → β < c.a.x ∧ c.a.x < β + n := by
    intro h; have := b7 h; omega
  rcases hP with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, -⟩
  · cases hd : c.dr with
    | true =>
      have := h2 hd; unfold Lost at this
      exact ⟨b1, by omega, ha, fun e => by simp [hd] at e, by omega⟩
    | false =>
      have := (h3 hd).2.1; unfold Ret at this
      exact ⟨b1, by omega, ha, fun _ => by omega, by omega⟩
  · unfold Lost at h3
    exact ⟨b1, by omega, ha, fun e => by simp [h2] at e, by omega⟩

/-- The initial unrolled configuration. -/
def start (n : ℕ) : AC := ⟨st0 n 0, st0 n 1, st0 n 2, false, false⟩

/-- The invariant holds at the start. -/
theorem start_inv {β n s : ℕ} (hb : 1 ≤ β) (hbn : β < n) (hsn : s ≤ n) :
    Inv β n s (start n) := by
  refine ⟨?_, ?_, Or.inl ⟨?_, fun e => by simp [start] at e, fun _ => ⟨rfl, ?_, ?_⟩⟩⟩
  · simp [start, st0]
  · simp [start, st0, Base]; omega
  · simp [start, st0, Duo]
  · simp [start, st0, Ret]; omega
  · simp [start, st0, rem, pot, phi]; omega

/-- The engine's initial configuration is the unrolled start. -/
theorem start_rep {n : ℕ} (s : ℕ) (h : ZMod n) :
    Rep h (dinit (k := 3) (prot n s) h .tokens 1) (start n) := by
  have e : h = nd h n := by simp [nd]
  constructor <;> first | rfl | (intros; exact e) | (intros; simp [start, st0, dinit, board0Of])

/-- **The run ends**: from a round `t` with the invariant, the Leader stops within `wait` more
rounds, with a path to the black hole, and is active until then. -/
theorem run_ends {n β s : ℕ} (hn : 3 ≤ n) (h : ZMod n) (hb : 1 ≤ β) (hbn : β < n) (hs : 1 ≤ s)
    (hsn : s ≤ n) {miss : ℕ → ZMod n → Fin 2 → Bool} (hm : Admissible 1 (oring n hn) miss) :
    ∀ (N t : ℕ) (A : AC),
      Rep h (drun (k := 3) (oring n hn) (nd h β) h miss .tokens 1 .seeing (prot n s) t) A →
      Inv β n s A → wait β n s A ≤ N →
      ∃ T o, t < T ∧ T ≤ t + N + 1 ∧
        (drun (k := 3) (oring n hn) (nd h β) h miss .tokens 1 .seeing (prot n s) T).base.status 0
          = .done o ∧
        follow (net (oring n hn)) ((drun (k := 3) (oring n hn) (nd h β) h miss .tokens 1 .seeing
          (prot n s) T).base.pos 0) o = some (nd h β) ∧
        ∀ t', t ≤ t' → t' < T → (drun (k := 3) (oring n hn) (nd h β) h miss .tokens 1 .seeing
          (prot n s) t').base.status 0 = .here := by
  intro N
  induction N with
  | zero | succ N ih =>
    intro t A hR hI hN
    have G := rng_of_inv hb hI
    by_cases hst : ∃ o, (resL n s (edge h (miss t)) A).2 = .stop o
    · obtain ⟨o, ho⟩ := hst
      refine ⟨t + 1, o, by omega, by omega, ?_⟩
      have E0 := (res_eq (s := s) hn hm t hR G).1
      have hmv : dmoveOf (oring n hn) (nd h β) (miss t) .seeing (prot n s)
          (drun (k := 3) (oring n hn) (nd h β) h miss .tokens 1 .seeing (prot n s) t) 0 =
          (nd h A.l.x, (drun (k := 3) (oring n hn) (nd h β) h miss .tokens 1 .seeing
            (prot n s) t).base.entry 0, .done o, false) := by
        unfold dmoveOf; rw [ite_eq_left hR.t0, E0, ho, hR.p0]; rfl
      refine ⟨by simp only [drun, dround, hmv], ?_, fun t' h1 h2 => ?_⟩
      · simp only [drun, dround, hmv]
        rcases stop_ok hI ho with ⟨rfl, hx⟩ | ⟨rfl, hx, hg⟩
        · rw [hx]; exact follow_dn hn h β
        · rw [follow_up, show A.l.x + (A.l.g - A.l.x) = β + n by omega, nd_add_n]
      · obtain rfl : t' = t := by omega
        exact hR.t0
    · have hst' : ∀ o, (resL n s (edge h (miss t)) A).2 ≠ .stop o := fun o ho => hst ⟨o, ho⟩
      obtain ⟨hI', hdec⟩ := inv_next hb hbn hs hsn (edge_one hm t h) hI hst'
      have G' := rng_of_inv hb hI'
      have hR' := rep_step (s := s) hn hm t hR G hst' ⟨G'.l1, G'.l2⟩
      have hW : wait β n s (next β n s (edge h (miss t)) A) + 1 ≤ wait β n s A := by
        unfold wait
        rcases hdec with ⟨d1, d2⟩ | ⟨d1, d2⟩
        · have := Nat.mul_le_mul_left (16 * n + 1) d1
          omega
        · have := Nat.mul_le_mul_left (16 * n + 1) d1
          rw [Nat.mul_add, Nat.mul_one] at this
          omega
      first
      | (exfalso; omega)
      | (obtain ⟨T, o, h1, h2, h3, h4, h5⟩ := ih (t + 1) _ hR' hI' (by omega)
         refine ⟨T, o, by omega, by omega, h3, h4, fun t' h6 h7 => ?_⟩
         rcases Nat.eq_or_lt_of_le h6 with rfl | h8
         · exact hR.t0
         · exact h5 t' h8 h7)

/-- Once the Leader has terminated it stays so, at the same node. -/
theorem done_stays {n : ℕ} (hn : 3 ≤ n) (b h : ZMod n) (miss : ℕ → ZMod n → Fin 2 → Bool)
    (P : DProtocol ℕ 2) {T : ℕ} {o : List (Fin 2)}
    (hT : (drun (k := 3) (oring n hn) b h miss .tokens 1 .seeing P T).base.status 0 = .done o)
    (d : ℕ) :
    (drun (k := 3) (oring n hn) b h miss .tokens 1 .seeing P (T + d)).base.status 0 = .done o ∧
      (drun (k := 3) (oring n hn) b h miss .tokens 1 .seeing P (T + d)).base.pos 0 =
        (drun (k := 3) (oring n hn) b h miss .tokens 1 .seeing P T).base.pos 0 := by
  induction d with
  | zero => exact ⟨hT, rfl⟩
  | succ d ih =>
    obtain ⟨h1, h2⟩ := done_step hn b (miss (T + d)) P _ 0 ih.1
    exact ⟨h1, h2.trans ih.2⟩

/-- The round bound for the sectors of `s` nodes. -/
def bound (n s : ℕ) : ℕ := 16 * n + (16 * n + 1) * (n / s + s + 1) + 1

/-- **[DiLuna2025DynamicBHS] Theorem 17, for one ring**: the team of three agents solves it within
`bound n s` rounds. -/
theorem three_solve (n s : ℕ) (hn : 3 ≤ n) (hs : 1 ≤ s) (hsn : s ≤ n) (h : ZMod n) :
    RoundBound 1 (oring n hn) h .tokens 1 .seeing (prot n s) 3 (bound n s) := by
  intro b hbh miss hm
  have : NeZero n := ⟨by omega⟩
  have hb0 : (b - h).val ≠ 0 := by
    rw [Ne, ZMod.val_eq_zero, sub_eq_zero]; exact hbh
  have hbn : (b - h).val < n := ZMod.val_lt _
  have hb : nd h (b - h).val = b := by unfold nd; rw [ZMod.natCast_zmod_val]; ring
  generalize (b - h).val = β at hb0 hbn hb
  subst hb
  obtain ⟨T, o, h1, h2, h3, h4, h5⟩ := run_ends (s := s) hn h (by omega) hbn hs hsn hm
    (wait β n s (start n)) 0 (start n) (start_rep s h) (start_inv (by omega) hbn hsn) le_rfl
  refine ⟨T, ?_, ⟨0, o, h3, h4⟩, ?_⟩
  · have e : wait β n s (start n) = 16 * n + (16 * n + 1) * (n / s + s + 1) := by
      simp [wait, left, start, st0]
    unfold bound; omega
  · intro t i out hd
    by_cases hi : i = 0
    · subst hi
      rcases Nat.lt_or_ge t T with ht | ht
      · rw [h5 t (by omega) ht] at hd; cases hd
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
        obtain ⟨e1, e2⟩ := done_stays hn _ h miss (prot n s) h3 d
        rw [e1] at hd
        rw [e2, ← SStatus.done.inj hd]; exact h4
    · exact absurd hd ((never_done hn s _ h miss i hi t).2 out)

/-- With sectors of `⌊√n⌋` nodes the bound is `O(n^1.5)`. -/
theorem bound_le (n : ℕ) (hn : 3 ≤ n) : bound n (Nat.sqrt n) ≤ 103 * Nat.sqrt (n ^ 3) := by
  have h1 : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
  have h2 : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
  have h3 : 1 ≤ Nat.sqrt n := Nat.sqrt_pos.2 (by omega)
  generalize Nat.sqrt n = r at *
  have h4 : n / r ≤ r + 2 := by
    rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
    nlinarith
  have h5 : n * r ≤ Nat.sqrt (n ^ 3) := by
    rw [Nat.le_sqrt]
    calc n * r * (n * r) = n * n * (r * r) := by ring
      _ ≤ n * n * n := Nat.mul_le_mul_left _ h1
      _ = n ^ 3 := by ring
  have h6 : (16 * n + 1) * (n / r + r + 1) ≤ (17 * n) * (5 * r) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h7 : n ≤ n * r := Nat.le_mul_of_pos_right n h3
  have h8 : 17 * n * (5 * r) = 85 * (n * r) := by ring
  unfold bound
  omega

/-! ## The row -/

/-- **The algorithm**: three agents, sectors of `⌊√n⌋` nodes (with a port bound other than `2`,
which no ring has, the agents wait). -/
def algo : SizeAlgo where
  P n D := match D with
    | 2 => prot n (Nat.sqrt n)
    | _ => ⟨fun _ => 0, 0, fun e _ => (e, 0, .keep, .wait)⟩
  k := 3

/-- The axes of the variant's model. -/
abbrev ringAxes : DynAxes where
  knowledge := .size
  marking := .tokens
  sensing := .seeing
  topology := .ring
  missing := 1
  budget := 1

/-- The algorithm needs at most `103 √(n³)` rounds on every ring. -/
theorem algo_cost (w : DRingInst) :
    CostBound ringAxes algo w (103 * Nat.sqrt (w.n ^ 3)) := by
  intro b hb miss hm
  have hn := w.hn
  obtain ⟨T, h1, h2⟩ := three_solve w.n (Nat.sqrt w.n) w.hn (Nat.sqrt_pos.2 (by omega))
    (Nat.sqrt_le_self _) w.h b hb miss hm
  exact ⟨T, h1.trans (bound_le w.n w.hn), h2⟩

/-- **[DiLuna2025DynamicBHS] Theorem 17 (p. 20)**: on the dynamic ring, three co-located agents
with one pebble each locate the black hole in `O(n^1.5)` rounds. -/
theorem obligation_DiLuna2025DynamicBHS_dynamic_ring_0 :
    Claims.black_hole_search.obligation_DiLuna2025DynamicBHS_dynamic_ring_0_at_model := by
  refine ⟨algo, 0, ⟨(⟨3, le_rfl, 0⟩ : DRingInst), ring_footprint_connected 3 le_rfl, le_rfl⟩,
    trivial, trivial, ⟨⟨103, fun w _ => ?_⟩, fun w _ => ⟨_, algo_cost w⟩⟩, fun w _ => ?_⟩
  · exact (cost_le ringAxes algo w _ (algo_cost w)).trans (Nat.le_add_right _ _)
  · intro b hb miss hm
    obtain ⟨T, -, h⟩ := algo_cost w b hb miss hm
    exact ⟨T, h⟩

end MobilityMatters.Survey.BlackHoleSearch.Rows.DynamicRingUpper
