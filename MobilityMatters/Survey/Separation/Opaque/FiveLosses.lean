module

public import MobilityMatters.Survey.Separation.Opaque.FiveLifts

@[expose] public section

/-!
# Separation of opaque robots in SSYNC, fifth revision: what a complete false semicircle costs before the ends are level

Hub task #7098, on **our** revised program (fifth revision, `Opaque/RevisedFive.lean`, #7046), never the algorithm as printed,
for [Pyati2026Separation], Theorem 1 (arXiv version 2510.22434, pp. 17-23).  The task is to prove or refute
`∃ k, FiveLifts.Losses5 k`, or to prove a weaker statement that still gives `∃ c, Lifts5 c`.
**`Lifts5` and `Losses5` stay OPEN: neither proved nor refuted.**  What is proved: long moves of robots between the ends cost
nothing, and an end that goes inside costs nothing as long as the other end never does.  Left is one named statement,
`Relays5`: the two ends go inside **by turns**.  It gives `Lifts5`, and it follows from `Losses5`, so it asks for less.

| source | Lean name | status |
|---|---|---|
| Lemma 1, p. 16, the bound before level ends | `RevisedFive.Lifts5` | OPEN: neither proved nor refuted |
| the same bound, from `Relays5 k` | `lifts5_of_relays` | PROVED (CONDITIONAL: `Relays5 k`), gives `Lifts5 (k + 3)` |
| what is left: the weight of a relay is at most `k n` | `Relays5` | STATED ONLY; not refuted either |
| the statement of #7090 | `FiveLifts.Losses5` | OPEN; `relays5_of_losses`: `Losses5 k` gives `Relays5 (2 k + 4)`, PROVED |
| one end never goes inside: at most `2 n + 2` epochs before level ends | `one_sided` | PROVED, hypotheses: `Chooser χ`, a run, no level ends, from the second epoch on the end of one side does not go inside |
| the epochs are paid by a relay | `epochs5_relay` | PROVED, hypotheses: `Chooser χ`, a run, no level ends, at least one epoch |
| the potential of #7090 loses only when an end goes inside | `loss5_zero` | PROVED, hypotheses: `Chooser χ`, a run, not in one column, ends not level, no end goes inside in this round |
| a robot with a complete view of a semicircle: nobody is above it in its columns | `free_row`, from `chord_free` | PROVED, hypotheses: distinct robots; the robot is on the semicircle over two level robots and sees only these two and robots of it |
| when an end goes inside, nobody is inside its disc | `departs_empty` | PROVED, hypothesis: distinct robots |
| the rounds of rule 5 have the form `Sharp` | `sharp5`, `run_sharp` | PROVED, hypotheses: `Chooser χ`, distinct robots, signs `1` or `-1` |
| the same counts for every step rule with such rounds | `front_mono` | PROVED, hypotheses: `Round σ p q`, `Sharp p q`, `Broad p`, `o = 1 ∨ o = -1`, `Outer o p e`, `Over p e` |
| the same counts for every step rule with such rounds | `front_grows` | PROVED, hypotheses: `Round σ p q`, `Sharp p q`, `Broad p`, `o = 1 ∨ o = -1`, `Outer o p e`, `e ∈ σ`, `Over p e` |
| the same counts for every step rule with such rounds | `loss_zero` | PROVED, hypotheses: `Round σ p q`, `Sharp p q`, `Function.Injective p`, `Broad p`, `¬ Level p`, `¬ Departure p q` |
| the same counts for every step rule with such rounds | `epochs_relay` | PROVED, hypotheses: `Function.Injective (p r)` for every round `r`, `Round` and `Sharp` in every round, at least two robots (`∃ i j, i ≠ j`), `0 < N`, the epochs are consecutive `RoundEpoch`s, `¬ Level (p r)` for `t 0 ≤ r < t N`, `o = 1 ∨ o = -1` |
| the same counts for every step rule with such rounds | `relay_losses` | PROVED, hypotheses: `Relay σ p T o x w`, `Rounds5 σ p x T` (in particular `Round` and `Sharp` in every round, `Broad` on `[x, T]` and `¬ Level (p r)` for `x ≤ r < T`), `x ≤ T`, `o = 1 ∨ o = -1` |
| Theorem 1, p. 23 | `OpaqueModel.Theorem1` | STATED ONLY |

No survey row is booked.

## The idea

The **front** of an end is the set of the robots further out than everybody above this end (`FiveLifts.front`).  #7090 left two causes
of losses.
* **A long move.**  The robot sees a complete semicircle over two level robots `a b`.  A robot higher than `a b` in the columns from
  `a` to `b`, these two included, would be in sight, since the way to it crosses the diameter inside the disc (`free_row`).  So the
  long move passes nobody who is higher than `a b`.  If the robot is in the front, `a b` are not above the end, so everybody above the
  end is higher than `a b`, and the robot stays in the front (`keeps_out`).
* **An end that goes inside** empties its own front, but not that of the other end, if somebody is above the other end
  (`front_mono`).

An end at the top stays there until it goes inside (`top_stays`), and before level ends only one of the two is at the top.  So cut the
time where an end comes to the top: first one end climbs to the top, then the other one, then the first one again, and so on.  Each piece has
at most as many epochs as climbs of its end (`inside_le_rise`).  From the third piece on the end of this side was at the top and is not any more,
so it went inside; these rounds belong to the two sides by turns.  This is a **relay** (`Relay`).  Its weight is one for each of its
rounds, and the climbs of the new end up to the top (`rise`, at most `n` by `rise_le`).

## What is left, and what was tried

`Relays5` does not count how often one end goes inside while the other one is low; `Losses5` does, by up to order `n` each time.
Three ways to `Relays5` were tried BY HAND, none closes:
1. **A new robot for each turn.**  Let the left end go inside over a partner `c`.  The robot in the next column to the left of `c` sees somebody
   on the other side of `c`, so it waits while `c` is at the top.  A later disc over `c` contains it, and by `departs_empty` that disc must be
   empty.  So a robot from below the first disc has to come between.  This gives at most `n` turns with one partner; it breaks when
   the partner changes and comes back.
2. **The partners.**  A partner is on the top level and is no end, and while the top level stays no robot joins these.  But when the end goes
   inside and all others of the level sink in the same round, the top level goes down and the count starts again.
3. **The rise after a turn.**  A new end that is on the semicircle sees the partner and comes to the top in one move.  But the new end may be a robot
   from below the disc, and other robots may come between before it is active.

## Tests (scratch program of #7046, 1500 bits, equality to 250 digits; **not exact arithmetic**)

`ownscratch/lane6/t7098`, `relay.py` and `relay2.py`: starts with one to three complete semicircles, nested or side by side, with robots
on heir, grid and code places, and low robots hidden behind them; 8 to 26 robots.  About 320000 runs, about 7000 rounds in which an end goes
inside: **never two of them in one run**, so never a second turn; also not if the other end and its level partners are never active.  No front
lost a robot while somebody was above its end.  One such round emptied up to 62 percent of a front.  Control: the same check on the
fourth revision, where the ends go down, fails (29427 times in 2789 runs with 8 robots).  The starts are random, and a second turn needs several exact
coincidences, so this is weak evidence for `Relays5` and `Losses5`.
-/

namespace MobilityMatters.Survey.Separation.Opaque.FiveLosses

open MobilityMatters.Plane
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.Separation
open MobilityMatters.Survey.Separation.Opaque.Program
open MobilityMatters.Survey.Separation.Opaque.Revised
open MobilityMatters.Survey.Separation.Opaque.Stages
open MobilityMatters.Survey.Separation.Opaque.RevisedTwo
open MobilityMatters.Survey.Separation.Opaque.RevisedThree
open MobilityMatters.Survey.Separation.Opaque.ThreeDistinct
open MobilityMatters.Survey.Separation.Opaque.FourLevel (Choice Chooser)
open MobilityMatters.Survey.Separation.Opaque.RevisedFive
open MobilityMatters.Survey.Separation.Opaque.FiveLifts

noncomputable section

open Classical

/-! ## What a round costs, for every step rule -/

section Rounds

variable {n : ℕ} {p q : Config n} {σ : Set (Fin n)} {o L : ℝ} {e f i j c : Fin n} {x : P}

/-- A move by less than a third of the way to every other column. -/
def Near (p : Config n) (i : Fin n) (x : P) : Prop :=
  ∀ r, p r 0 ≠ p i 0 → |x 0 - p i 0| < |p r 0 - p i 0| / 3

/-- **A move under a free row**: `i` and the place `x` are strictly between the columns of two level robots, `x` is below them, and
no robot of these columns, the two outer ones included, is above their level. -/
def Gap (p : Config n) (i : Fin n) (x : P) : Prop :=
  ∃ a b : Fin n, p a 1 = p b 1 ∧ p a 0 < p i 0 ∧ p i 0 < p b 0 ∧ p a 0 < x 0 ∧ x 0 < p b 0 ∧ x 1 < p a 1 ∧
    ∀ u, p a 0 ≤ p u 0 → p u 0 ≤ p b 0 → p u 1 ≤ p a 1

/-- **What is used of a round besides `FiveLifts.Round`**: a robot that is no end moves near its column or under a free row, and an
end with nobody above it does not go up. -/
structure Sharp (p q : Config n) : Prop where
  move : ∀ i, ¬ Outer 1 p i → ¬ Outer (-1) p i → Near p i (q i) ∨ Gap p i (q i)
  down : ∀ o e, o = 1 ∨ o = -1 → Outer o p e → ¬ Over p e → q e 1 ≤ p e 1

theorem near_self (p : Config n) (i : Fin n) : Near p i (p i) := fun r hr => by
  rw [sub_self, abs_zero]
  have := abs_pos.2 (sub_ne_zero.2 hr)
  linarith

theorem neg_side (ho : o = 1 ∨ o = -1) : -o = 1 ∨ -o = -1 := by rcases ho with rfl | rfl <;> norm_num

/-- An end with somebody above it does not go inwards or down. -/
theorem over_up (R : Round σ p q) (hb : Broad p) (ho : o = 1 ∨ o = -1) (he : Outer o p e) (hov : Over p e) :
    o * p e 0 ≤ o * q e 0 ∧ p e 1 ≤ q e 1 ∧ (q e = p e ∨ o * p e 0 < o * q e 0) := by
  by_cases h : e ∈ σ
  · obtain ⟨h1, ⟨c, h2, h3⟩, -⟩ := R.climb o e ho hb he h hov
    exact ⟨h1.le, by rw [h3]; exact h2.le, Or.inr h1⟩
  · rw [R.idle e h]; exact ⟨le_rfl, le_rfl, Or.inl rfl⟩

/-- **Where a robot can be that is higher than `L` after the round**: further in than a robot that was higher than `L` before; or it
was itself not further out than such a robot, and moved near its column. -/
theorem from_above (R : Round σ p q) (S : Sharp p q) (hb : Broad p) (ho : o = 1 ∨ o = -1) (he : Outer o p e)
    (hj : j ≠ e) (hL : L < q j 1) :
    ∃ c, L < p c 1 ∧ (o * q j 0 < o * p c 0 ∨ (o * p j 0 ≤ o * p c 0 ∧ Near p j (q j))) := by
  rcases kinds ho he hj with h | ⟨h1, h2⟩
  · by_cases hov : Over p j
    · by_cases hs : j ∈ σ
      · obtain ⟨h1, ⟨c, -, h3⟩, -⟩ := R.climb (-o) j (neg_side ho) hb h hs hov
        exact ⟨c, by linarith, Or.inl (by linarith [h.le c])⟩
      · have := R.idle j hs
        exact ⟨j, by rw [← this]; exact hL, Or.inr ⟨le_rfl, by rw [this]; exact near_self p j⟩⟩
    · have hd := S.down (-o) j (neg_side ho) h hov
      rcases R.top (-o) j (neg_side ho) hb h hov with h1 | ⟨h1, -⟩ | ⟨-, c, -, h2, h3, -⟩
      · exact ⟨j, by linarith, Or.inr ⟨le_rfl, by rw [h1]; exact near_self p j⟩⟩
      · exact ⟨j, by linarith, Or.inl (by linarith)⟩
      · exact ⟨c, by linarith, Or.inl (by linarith)⟩
  · cases R.mid j h1 h2 with
    | stay h => exact ⟨j, by rw [← h]; exact hL, Or.inr ⟨le_rfl, by rw [h]; exact near_self p j⟩⟩
    | short h3 h4 _ =>
      rcases h4 with h4 | h4
      · exact ⟨j, by linarith, Or.inr ⟨le_rfl, h3⟩⟩
      · obtain ⟨c, h5, h6⟩ := h4 o ho
        exact ⟨c, by linarith, Or.inr ⟨h5.le, h3⟩⟩
    | long a b hl ha hb' xa xb h _ =>
      rcases ho with rfl | rfl
      · exact ⟨b, by linarith, Or.inl (by linarith)⟩
      · exact ⟨a, by linarith, Or.inl (by linarith)⟩

/-- A near move towards a further column ends before it. -/
theorem Near.lt (h : Near p j x) (ho : o = 1 ∨ o = -1) (hc : o * p j 0 < o * p c 0) :
    3 * (o * x 0 - o * p j 0) < o * p c 0 - o * p j 0 := tame_of_near h o ho c hc

/-- **Who is further out than all robots higher than `L` stays so**: `i` is further out than every robot higher than `L`, and `L` is
not below the end `e` of this side, which has somebody above it.  A long move of `i` is under a free row, so it does not pass
a robot that is higher. -/
theorem keeps_out (R : Round σ p q) (S : Sharp p q) (hb : Broad p) (ho : o = 1 ∨ o = -1) (he : Outer o p e) (hov : Over p e)
    (hi : ∀ c, L < p c 1 → o * p c 0 < o * p i 0) (hj : j ≠ e) (hL : L < q j 1) : o * q j 0 < o * q i 0 := by
  obtain ⟨c, hc, hcase⟩ := from_above R S hb ho he hj hL
  have hci := hi c hc
  by_cases hie : i = e
  · subst hie
    have hup := (over_up R hb ho he hov).1
    rcases hcase with h | ⟨h, h'⟩
    · linarith
    · linarith [h'.lt ho (h.trans_lt hci)]
  rcases kinds ho he hie with h | ⟨h1, h2⟩
  · linarith [h.le c]
  rcases S.move i h1 h2 with hN | ⟨a, b, hl, ha, hb', xa, xb, -, hfree⟩
  · have ti := tame_of_near hN
    rcases hcase with h | ⟨h, h'⟩
    · exact h.trans (ti.above ho hci)
    · exact (tame_of_near h').order ti ho (h.trans_lt hci)
  · -- the inner one of the two level robots is still further out than `c`
    rcases ho with rfl | rfl
    · have h3 : p a 1 ≤ L := by rw [hl]; exact not_lt.1 fun h => by linarith [hi b h]
      have h4 : p c 0 < p a 0 := by
        by_contra h
        linarith [hfree c (not_lt.1 h) (by linarith)]
      rcases hcase with h | ⟨h, h'⟩
      · linarith
      · linarith [h'.lt (o := 1) (c := a) (Or.inl rfl) (by linarith)]
    · have h3 : p a 1 ≤ L := not_lt.1 fun h => by linarith [hi a h]
      have h4 : p b 0 < p c 0 := by
        by_contra h
        linarith [hfree c (by linarith) (not_lt.1 h)]
      rcases hcase with h | ⟨h, h'⟩
      · linarith
      · linarith [h'.lt (o := -1) (c := b) (Or.inr rfl) (by linarith)]

/-- **An end with somebody above it stays the end**, also if the other end goes inside in this round. -/
theorem over_outer (R : Round σ p q) (hb : Broad p) (ho : o = 1 ∨ o = -1) (he : Outer o p e) (hov : Over p e) :
    Outer o q e := by
  obtain ⟨hup, -, hmv⟩ := over_up R hb ho he hov
  intro j hj
  rcases he j hj with h | ⟨h, h1⟩
  · left
    refine lt_of_lt_of_le ?_ hup
    rcases kinds ho he hj with h' | ⟨h1, h2⟩
    · by_cases hs : j ∈ σ
      · by_cases hovj : Over p j
        · linarith [(R.climb (-o) j (neg_side ho) hb h' hs hovj).1]
        · rcases R.top (-o) j (neg_side ho) hb h' hovj with h1 | ⟨h1, -⟩ | ⟨-, c, -, h2, -, -⟩
          · rw [h1]; exact h
          · linarith
          · linarith [he.le c]
      · rw [R.idle j hs]; exact h
    · cases R.mid j h1 h2 with
      | stay h' => rw [h']; exact h
      | short h3 _ _ => linarith [Near.lt h3 ho h]
      | long a b _ _ _ xa xb _ _ =>
        rcases ho with rfl | rfl
        · linarith [he.le b]
        · linarith [he.le a]
  · rcases R.column hb ho he hj h with h3 | h3
    · rcases hmv with h4 | h4
      · rw [h3, h4]; exact Or.inr ⟨h, h1⟩
      · rw [h3, h]; exact Or.inl h4
    · left; rw [h] at h3; exact h3.trans_le hup

/-- **The front loses nobody** while its end has somebody above it: neither by a long move nor when the other end goes inside. -/
theorem front_mono (R : Round σ p q) (S : Sharp p q) (hb : Broad p) (ho : o = 1 ∨ o = -1) (he : Outer o p e) (hov : Over p e) :
    front o p ⊆ front o q := by
  intro i hi
  rw [mem_front he] at hi
  refine (mem_front (over_outer R hb ho he hov)).2 fun j hj => ?_
  have hje : j ≠ e := fun h => by rw [h] at hj; exact lt_irrefl _ hj
  exact keeps_out R S hb ho he hov hi hje ((over_up R hb ho he hov).2.1.trans_lt hj)

/-- **A climb brings a new robot into the front**, whatever the others do. -/
theorem front_grows (R : Round σ p q) (S : Sharp p q) (hb : Broad p) (ho : o = 1 ∨ o = -1) (he : Outer o p e) (hs : e ∈ σ)
    (hov : Over p e) : (front o p).card + 1 ≤ (front o q).card := by
  have hq := over_outer R hb ho he hov
  have hup := (over_up R hb ho he hov).2.1
  obtain ⟨h1, -, h3⟩ := R.climb o e ho hb he hs hov
  obtain ⟨j0, hj0⟩ := id hov
  obtain ⟨l, hl, hm⟩ := (Finset.univ.filter fun j => p e 1 < p j 1).exists_max_image (fun j => o * p j 0)
    ⟨j0, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj0⟩⟩
  replace hl := (Finset.mem_filter.1 hl).2
  replace hm : ∀ k, p e 1 < p k 1 → o * p k 0 ≤ o * p l 0 := fun k hk =>
    hm k (Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩)
  obtain ⟨l', h4, h5⟩ : ∃ l', l' ∉ front o p ∧ l' ∈ front o q := by
    by_cases hc : p l 0 = p e 0
    · refine ⟨e, fun h => ?_, (mem_front hq).2 fun j hj => ?_⟩
      · have := (mem_front he).1 h l hl
        rw [hc] at this; exact lt_irrefl _ this
      · have hje : j ≠ e := fun h => by rw [h] at hj; exact lt_irrefl _ hj
        rcases hq j hje with h | ⟨h, -⟩
        · exact h
        · -- a robot in the new column of `e` cannot be: `e` went out of its column
          rcases he j hje with h' | ⟨h', -⟩
          · obtain ⟨c, hc1, h6 | ⟨h6, h7⟩⟩ := from_above R S hb ho he hje hj
            · linarith [he.le c]
            · linarith [h7.lt ho h']
          · rcases R.column hb ho he hje h' with h6 | h6
            · rw [h6, h']; exact h1
            · rw [h'] at h6; linarith
    · refine ⟨l, fun h => lt_irrefl _ ((mem_front he).1 h l hl), (mem_front hq).2 fun j hj => ?_⟩
      have hje : j ≠ e := fun h => by rw [h] at hj; exact lt_irrefl _ hj
      refine keeps_out (L := q e 1) R S hb ho he hov (fun c hc' => ?_) hje hj
      have h4 : p e 1 < p c 1 := by linarith
      refine lt_of_le_of_ne (hm c h4) fun h5 => ?_
      have h6 : p c 0 = p l 0 := by rcases ho with rfl | rfl <;> linarith
      exact absurd (h3 c h4 (by rw [h6]; exact hc) fun k hk => by rw [h5]; exact hm k hk) (not_le.2 hc')
  have h6 := Finset.card_le_card (Finset.insert_subset h5 (front_mono R S hb ho he hov))
  rwa [Finset.card_insert_of_notMem h4] at h6

/-- The end of the side `o` goes inwards in this round. -/
def DepartsAt (o : ℝ) (p q : Config n) : Prop := ∃ e, Outer o p e ∧ o * q e 0 < o * p e 0

/-- The end of the side `o` has somebody above it. -/
def Low (o : ℝ) (p : Config n) : Prop := ∃ e, Outer o p e ∧ Over p e

/-- The end of the side `o` is active and has somebody above it. -/
def ClimbAt (o : ℝ) (σ : Set (Fin n)) (p : Config n) : Prop := ∃ e, Outer o p e ∧ e ∈ σ ∧ Over p e

theorem not_low (he : Outer o p e) (h : ¬ Low o p) : ¬ Over p e := fun h' => h ⟨e, he, h'⟩

theorem low_or (hp : Function.Injective p) (hb : Broad p) (hL : ¬ Level p) (ho : o = 1 ∨ o = -1) (h : ¬ Low o p) :
    Low (-o) p := by
  obtain ⟨i0, -, -⟩ := id hb
  obtain ⟨b, hB⟩ := exists_outer hp i0 (o := 1) (Or.inl rfl)
  obtain ⟨a, hA⟩ := exists_outer hp i0 (o := -1) (Or.inr rfl)
  by_contra h'
  rcases ho with rfl | rfl
  · exact hL (level_of_top hb hA hB (not_low hA h') (not_low hB h))
  · rw [neg_neg] at h'
    exact hL (level_of_top hb hA hB (not_low hA h) (not_low hB h'))

/-- **An end at the top stays there until it goes inside**, before the ends are level. -/
theorem top_stays (R : Round σ p q) (hp : Function.Injective p) (hb : Broad p) (hL : ¬ Level p) (ho : o = 1 ∨ o = -1)
    (h : ¬ Low o p) (hd : ¬ DepartsAt o p q) : ¬ Low o q := by
  obtain ⟨i0, -, -⟩ := id hb
  obtain ⟨e, he⟩ := exists_outer hp i0 ho
  have hov := not_low he h
  have hD : ¬ Departure p q := by
    rintro ⟨o', e', ho', he', h1⟩
    by_cases hoo : o' = o
    · exact hd ⟨e', hoo ▸ he', hoo ▸ h1⟩
    · have hoo : o' = -o := by rcases ho with rfl | rfl <;> rcases ho' with rfl | rfl <;> first | exact absurd rfl hoo | norm_num
      obtain ⟨e2, h2, h3⟩ := low_or hp hb hL ho h
      rw [← hoo] at h2
      rw [outer_unique he' h2] at h1
      linarith [(over_up R hb ho' h2 h3).1]
  rintro ⟨e', he', j, hj⟩
  rw [outer_unique he' (R.outer hb hD ho he)] at hj
  have hje : j ≠ e := fun h => by rw [h] at hj; exact lt_irrefl _ hj
  have hup := (R.end_up hb hD ho he).2.1
  rcases R.lift hb hD ho he hje with h5 | ⟨c, -, h5⟩
  · exact hov ⟨j, by linarith⟩
  · exact hov ⟨c, by linarith⟩

/-- **Without an end that goes inside a round costs nothing**: the potential of `FiveLifts` loses nothing, however many robots make a
long move. -/
theorem loss_zero (R : Round σ p q) (S : Sharp p q) (hp : Function.Injective p) (hb : Broad p) (hL : ¬ Level p)
    (hd : ¬ Departure p q) : loss σ p q = 0 := by
  have key : ∀ o : ℝ, o = 1 ∨ o = -1 →
      (front o p).card ≤ (front o q).card ∧ (ClimbAt o σ p → (front o p).card + 1 ≤ (front o q).card) := fun o ho => by
    obtain ⟨i0, -, -⟩ := id hb
    obtain ⟨e, he⟩ := exists_outer hp i0 ho
    by_cases hov : Over p e
    · refine ⟨Finset.card_le_card (front_mono R S hb ho he hov), fun ⟨e', he', hs, _⟩ => ?_⟩
      rw [outer_unique he' he] at hs
      exact front_grows R S hb ho he hs hov
    · have h1 : ¬ Low o p := fun ⟨e', he', h⟩ => hov (outer_unique he' he ▸ h)
      have h2 := top_stays R hp hb hL ho h1 (fun h => by obtain ⟨e', he', h⟩ := h; exact hd ⟨o, e', ho, he', h⟩)
      refine ⟨Finset.card_le_card fun i _ => (mem_front (R.outer hb hd ho he)).2 fun j hj => ?_,
        fun h => by obtain ⟨e', he', _, h⟩ := h; exact absurd ⟨e', he', h⟩ h1⟩
      exact absurd ⟨e, R.outer hb hd ho he, j, hj⟩ h2
  have h1 := key 1 (Or.inl rfl)
  have h2 := key (-1) (Or.inr rfl)
  unfold loss pot
  split_ifs with h
  · obtain ⟨o, e, rfl | rfl, he, hs, hov⟩ := h
    · have := h1.2 ⟨e, he, hs, hov⟩; omega
    · have := h2.2 ⟨e, he, hs, hov⟩; omega
  · omega

end Rounds

/-! ## Runs, for every step rule -/

section Runs

variable {n : ℕ} {p : ℕ → Config n} {σ : RoundSchedule (Fin n)} {o : ℝ} {x y z T w : ℕ}

/-- **The rise of the side `o` from round `x` on**: the number of rounds before round `T` in which the end of this side climbs, up to the
first round in which nobody is above it. -/
def rise (o : ℝ) (σ : RoundSchedule (Fin n)) (p : ℕ → Config n) (T x : ℕ) : ℕ :=
  ((Finset.Ico x T).filter fun r => ClimbAt o (σ r) (p r) ∧ ∀ r', x ≤ r' → r' ≤ r → Low o (p r')).card

/-- **A relay**: from round `x` on and before round `T`, the end of the side `o` goes inside, later the end of the other side, and so on
by turns.  Its weight is one for each of these rounds, and the rise of the side after it. -/
inductive Relay (σ : RoundSchedule (Fin n)) (p : ℕ → Config n) (T : ℕ) : ℝ → ℕ → ℕ → Prop
  | nil (o : ℝ) (x : ℕ) : Relay σ p T o x 0
  | cons (o : ℝ) (x r w : ℕ) (hx : x ≤ r) (hr : r < T) (h : DepartsAt o (p r) (p (r + 1)))
      (next : Relay σ p T (-o) (r + 1) w) : Relay σ p T o x (w + 1 + rise o σ p T (r + 1))

theorem Relay.mono (h : Relay σ p T o y w) (hxy : x ≤ y) : Relay σ p T o x w := by
  cases h with
  | nil => exact .nil _ _
  | cons _ _ r w hx hr h next => exact .cons _ _ r w (hxy.trans hx) hr h next

/-- What is assumed of the rounds from `x` to `T - 1`. -/
structure Rounds5 (σ : RoundSchedule (Fin n)) (p : ℕ → Config n) (x T : ℕ) : Prop where
  inj : ∀ r, Function.Injective (p r)
  round : ∀ r, Round (σ r) (p r) (p (r + 1))
  sharp : ∀ r, Sharp (p r) (p (r + 1))
  broad : ∀ r, x ≤ r → r ≤ T → Broad (p r)
  level : ∀ r, x ≤ r → r < T → ¬ Level (p r)

theorem Rounds5.mono (H : Rounds5 σ p x T) (h : x ≤ y) : Rounds5 σ p y T :=
  ⟨H.inj, H.round, H.sharp, fun r h1 => H.broad r (h.trans h1), fun r h1 => H.level r (h.trans h1)⟩

/-- While somebody is above the end of a side, it is the same robot. -/
theorem same_end (H : Rounds5 σ p x T) (ho : o = 1 ∨ o = -1) {e : Fin n} (he : Outer o (p x) e) (hy : y ≤ T)
    (hl : ∀ r, x ≤ r → r < y → Low o (p r)) : ∀ r, x ≤ r → r ≤ y → Outer o (p r) e := by
  intro r h
  induction r, h using Nat.le_induction with
  | base => exact fun _ => he
  | succ r h ih =>
    intro h'
    have h1 := ih (by omega)
    obtain ⟨e', h2, h3⟩ := hl r h (by omega)
    rw [outer_unique h2 h1] at h3
    exact over_outer (H.round r) (H.broad r h (by omega)) ho h1 h3

/-- **The front pays for the climbs**, while somebody is above the end of the side. -/
theorem climbs_front (H : Rounds5 σ p x T) (ho : o = 1 ∨ o = -1) (hxy : x ≤ y) (hy : y ≤ T)
    (hl : ∀ r, x ≤ r → r < y → Low o (p r)) :
    ((Finset.Ico x y).filter fun r => ClimbAt o (σ r) (p r)).card + (front o (p x)).card ≤ (front o (p y)).card := by
  induction y, hxy using Nat.le_induction with
  | base => simp
  | succ y h ih =>
    have ih := ih (by omega) fun r h1 h2 => hl r h1 (by omega)
    obtain ⟨e, he, hov⟩ := hl y h (by omega)
    have hb := H.broad y h (by omega)
    rw [← Finset.insert_Ico_right_eq_Ico_add_one h, Finset.filter_insert]
    split_ifs with hc
    · rw [Finset.card_insert_of_notMem (by simp)]
      obtain ⟨e', he', hs, -⟩ := hc
      rw [outer_unique he' he] at hs
      have := front_grows (H.round y) (H.sharp y) hb ho he hs hov
      omega
    · have := Finset.card_le_card (front_mono (H.round y) (H.sharp y) hb ho he hov)
      omega

/-- The first round in which nobody is above the end of the side, or `T`. -/
theorem first_top (o : ℝ) (p : ℕ → Config n) (hx : x ≤ T) :
    ∃ y, x ≤ y ∧ y ≤ T ∧ (∀ r, x ≤ r → r < y → Low o (p r)) ∧ (y = T ∨ ¬ Low o (p y)) := by
  induction T, hx using Nat.le_induction with
  | base => exact ⟨x, le_rfl, le_rfl, fun r h1 h2 => by omega, Or.inl rfl⟩
  | succ T hT ih =>
    obtain ⟨y, h1, h2, h3, h4⟩ := ih
    by_cases h : ¬ Low o (p y)
    · exact ⟨y, h1, by omega, h3, Or.inr h⟩
    · have hyT := h4.resolve_right h
      subst hyT
      refine ⟨y + 1, by omega, le_rfl, fun r h5 h6 => ?_, Or.inl rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 h6 with h7 | rfl
      · exact h3 r h5 h7
      · exact not_not.1 h

/-- **A rise is at most `n`.** -/
theorem rise_le (H : Rounds5 σ p x T) (ho : o = 1 ∨ o = -1) (hx : x ≤ T) : rise o σ p T x ≤ n := by
  obtain ⟨y, h1, h2, h3, h4⟩ := first_top o p hx
  have h5 := climbs_front H ho h1 h2 h3
  have h6 := (front o (p y)).card_le_univ
  rw [Fintype.card_fin] at h6
  refine le_trans (Finset.card_le_card fun r hr => ?_) (by omega : ((Finset.Ico x y).filter fun r => ClimbAt o (σ r) (p r)).card ≤ n)
  obtain ⟨h7, h8, h9⟩ := Finset.mem_filter.1 hr
  obtain ⟨h7, h7'⟩ := Finset.mem_Ico.1 h7
  refine Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨h7, ?_⟩, h8⟩
  by_contra h
  rcases h4 with h4 | h4
  · omega
  · exact h4 (h9 y h1 (by omega))

/-- A rise that goes on contains the rest of it. -/
theorem rise_tail (hxy : x ≤ y) (hl : ∀ r, x ≤ r → r < y → Low o (p r)) : rise o σ p T y ≤ rise o σ p T x := by
  refine Finset.card_le_card fun r hr => ?_
  obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hr
  obtain ⟨h1, h1'⟩ := Finset.mem_Ico.1 h1
  refine Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by omega, h1'⟩, h2, fun r' h4 h5 => ?_⟩
  by_cases h : r' < y
  · exact hl r' h4 h
  · exact h3 r' (by omega) h5

/-- **If the end of a side was at the top and is not any more, it went inside**, and since the last time it did so somebody is above
the end of this side. -/
theorem last_departure (H : Rounds5 σ p x T) (ho : o = 1 ∨ o = -1) (h0 : ¬ Low o (p x)) (hxy : x ≤ y) (hy : y ≤ T)
    (h1 : Low o (p y)) : ∃ r, x ≤ r ∧ r < y ∧ DepartsAt o (p r) (p (r + 1)) ∧ ∀ r', r + 1 ≤ r' → r' ≤ y → Low o (p r') := by
  induction y, hxy using Nat.le_induction with
  | base => exact absurd h1 h0
  | succ y h ih =>
    by_cases hl : Low o (p y)
    · obtain ⟨r, h2, h3, h4, h5⟩ := ih (by omega) hl
      refine ⟨r, h2, by omega, h4, fun r' h6 h7 => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le h7) with h8 | rfl
      · exact h5 r' h6 (by omega)
      · exact h1
    · refine ⟨y, h, by omega, ?_, fun r' h6 h7 => by rw [show r' = y + 1 by omega]; exact h1⟩
      by_contra hd
      exact top_stays (H.round y) (H.inj y) (H.broad y h (by omega)) (H.level y h (by omega)) ho hl hd h1

variable {N : ℕ} {t s : ℕ → ℕ}

/-- The number of the epochs `[t i, s i)`, `i < N`, that lie in `[x, y)`. -/
def inside (N : ℕ) (t s : ℕ → ℕ) (x y : ℕ) : ℕ := ((Finset.range N).filter fun i => x ≤ t i ∧ s i ≤ y).card

/-- The epochs are in order. -/
theorem in_order (hE : ∀ i, i < N → RoundEpoch σ (t i) (s i) ∧ s i ≤ t (i + 1)) {i j : ℕ} (hij : i < j) (hj : j ≤ N) :
    s i ≤ t j := by
  induction j, hij using Nat.le_induction with
  | base => exact (hE i (by omega)).2
  | succ j h ih => exact (ih (by omega)).trans ((hE j (by omega)).1.1.trans (hE j (by omega)).2)

/-- A cut loses at most one epoch. -/
theorem inside_cut (hE : ∀ i, i < N → RoundEpoch σ (t i) (s i) ∧ s i ≤ t (i + 1)) (y : ℕ) :
    inside N t s x z ≤ inside N t s x y + inside N t s y z + 1 := by
  have h1 : ((Finset.range N).filter fun i => t i < y ∧ y < s i).card ≤ 1 := by
    refine Finset.card_le_one.2 fun i hi j hj => ?_
    obtain ⟨hi, h1, h2⟩ := Finset.mem_filter.1 hi
    obtain ⟨hj, h3, h4⟩ := Finset.mem_filter.1 hj
    rw [Finset.mem_range] at hi hj
    rcases lt_trichotomy i j with h | h | h
    · have := in_order hE h hj.le; omega
    · exact h
    · have := in_order hE h hi.le; omega
  have h2 : ((Finset.range N).filter fun i => x ≤ t i ∧ s i ≤ z) ⊆
      (((Finset.range N).filter fun i => x ≤ t i ∧ s i ≤ y) ∪ ((Finset.range N).filter fun i => y ≤ t i ∧ s i ≤ z)) ∪
        (Finset.range N).filter fun i => t i < y ∧ y < s i := by
    intro i hi
    simp only [Finset.mem_union, Finset.mem_filter] at hi ⊢
    obtain ⟨h1, h2, h3⟩ := hi
    by_cases h4 : s i ≤ y
    · exact Or.inl (Or.inl ⟨h1, h2, h4⟩)
    by_cases h5 : y ≤ t i
    · exact Or.inl (Or.inr ⟨h1, h5, h3⟩)
    · exact Or.inr ⟨h1, by omega, by omega⟩
  have h3 := Finset.card_le_card h2
  have h4 := Finset.card_union_le (((Finset.range N).filter fun i => x ≤ t i ∧ s i ≤ y) ∪
    ((Finset.range N).filter fun i => y ≤ t i ∧ s i ≤ z)) ((Finset.range N).filter fun i => t i < y ∧ y < s i)
  have h5 := Finset.card_union_le ((Finset.range N).filter fun i => x ≤ t i ∧ s i ≤ y)
    ((Finset.range N).filter fun i => y ≤ t i ∧ s i ≤ z)
  unfold inside
  omega

/-- **In every epoch the end of a side climbs**, while somebody is above it. -/
theorem inside_le_rise (hE : ∀ i, i < N → RoundEpoch σ (t i) (s i) ∧ s i ≤ t (i + 1)) (H : Rounds5 σ p x T)
    (ho : o = 1 ∨ o = -1) (hxy : x ≤ y) (hy : y ≤ T) (hl : ∀ r, x ≤ r → r < y → Low o (p r)) :
    inside N t s x y ≤ rise o σ p T x := by
  have key : ∀ i, i < N ∧ x ≤ t i ∧ s i ≤ y → ∃ r, t i ≤ r ∧ r < s i ∧ ClimbAt o (σ r) (p r) := by
    rintro i ⟨hi, h1, h2⟩
    have hE1 := (hE i hi).1
    obtain ⟨i0, -, -⟩ := H.broad x le_rfl (hxy.trans hy)
    obtain ⟨e, he⟩ := exists_outer (H.inj x) i0 ho
    obtain ⟨r, h3, h4, h5⟩ := hE1.2 e
    have h6 := same_end H ho he hy hl r (h1.trans h3) (by omega)
    obtain ⟨e', h7, h8⟩ := hl r (h1.trans h3) (by omega)
    rw [outer_unique h7 h6] at h8
    exact ⟨r, h3, h4, e, h6, h5, h8⟩
  choose! g hg using key
  refine Finset.card_le_card_of_injOn g (fun i hi => ?_) fun i hi j hj hij => ?_
  · obtain ⟨hi, h1, h2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hi)
    obtain ⟨h3, h4, h5⟩ := hg i ⟨Finset.mem_range.1 hi, h1, h2⟩
    exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by omega, by omega⟩, h5, fun r' h6 h7 => hl r' h6 (by omega)⟩)
  · obtain ⟨hi, h1, h2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hi)
    obtain ⟨hj, h1', h2'⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hj)
    rw [Finset.mem_range] at hi hj
    obtain ⟨h3, h4, -⟩ := hg i ⟨hi, h1, h2⟩
    obtain ⟨h3', h4', -⟩ := hg j ⟨hj, h1', h2'⟩
    rcases lt_trichotomy i j with h | h | h
    · have := in_order hE h hj.le; omega
    · exact h
    · have := in_order hE h hi.le; omega

/-- **From a round in which the other end is at the top**: the epochs are paid by one rise and a relay. -/
theorem inside_relay (hE : ∀ i, i < N → RoundEpoch σ (t i) (s i) ∧ s i ≤ t (i + 1)) :
    ∀ d x (o : ℝ), T - x = d → Rounds5 σ p x T → (o = 1 ∨ o = -1) → x < T → ¬ Low (-o) (p x) →
      ∃ w, Relay σ p T (-o) x w ∧ inside N t s x T ≤ rise o σ p T x + w := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro x o hd H ho hx htop
    have hlow : Low o (p x) := by
      have := low_or (H.inj x) (H.broad x le_rfl hx.le) (H.level x le_rfl hx) (neg_side ho) htop
      rwa [neg_neg] at this
    obtain ⟨y, h1, h2, h3, h4⟩ := first_top o p hx.le
    have h5 := inside_le_rise hE H ho h1 h2 h3
    rcases Nat.lt_or_ge y T with hyT | hyT
    · have h6 : ¬ Low o (p y) := h4.resolve_left (by omega)
      have hxy : x < y := lt_of_le_of_ne h1 fun h => h6 (h ▸ hlow)
      have h7 := low_or (H.inj y) (H.broad y h1 h2) (H.level y h1 hyT) ho h6
      obtain ⟨r, h8, h9, h10, h11⟩ := last_departure H (neg_side ho) htop h1 h2 h7
      obtain ⟨w, h12, h13⟩ := ih (T - y) (by omega) y (-o) rfl (H.mono h1) (neg_side ho) hyT (by rwa [neg_neg])
      have h14 := rise_tail (σ := σ) (T := T) (show r + 1 ≤ y by omega) fun r' h h' => h11 r' h h'.le
      have h15 := inside_cut (x := x) (z := T) hE y
      exact ⟨_, .cons _ _ r w h8 (by omega) h10 (h12.mono (by omega)), by omega⟩
    · have : y = T := by omega
      subst this
      exact ⟨0, .nil _ _, by omega⟩

/-- **The epochs before level ends**: two rises and a relay. -/
theorem inside_le (hE : ∀ i, i < N → RoundEpoch σ (t i) (s i) ∧ s i ≤ t (i + 1)) (H : Rounds5 σ p x T) (hx : x ≤ T) (ho : o = 1 ∨ o = -1) :
    ∃ w, Relay σ p T o x w ∧ inside N t s x T ≤ 2 * n + 1 + w := by
  obtain ⟨y, h1, h2, h3, h4⟩ := first_top o p hx
  have h5 := inside_le_rise hE H ho h1 h2 h3
  have h6 := rise_le H ho hx
  rcases Nat.lt_or_ge y T with hyT | hyT
  · obtain ⟨w, h7, h8⟩ := inside_relay hE (T - y) y (-o) rfl (H.mono h1) (neg_side ho) hyT
      (by rw [neg_neg]; exact h4.resolve_left (by omega))
    rw [neg_neg] at h7
    have h9 := rise_le (H.mono h1) (neg_side ho) h2
    have h10 := inside_cut (x := x) (z := T) hE y
    exact ⟨w, h7.mono h1, by omega⟩
  · have : y = T := by omega
    subst this
    exact ⟨0, .nil _ _, by omega⟩

/-- **The number of epochs before level ends, for every step rule with such rounds**: `2 n + 2` and the weight of a relay. -/
theorem epochs_relay (hp : ∀ r, Function.Injective (p r)) (hR : ∀ r, Round (σ r) (p r) (p (r + 1)))
    (hS : ∀ r, Sharp (p r) (p (r + 1))) (h2 : ∃ i j : Fin n, i ≠ j) (hN : 0 < N)
    (hE : ∀ i, i < N → RoundEpoch σ (t i) (s i) ∧ s i ≤ t (i + 1)) (hL : ∀ r, t 0 ≤ r → r < t N → ¬ Level (p r))
    (ho : o = 1 ∨ o = -1) : ∃ w, Relay σ p (t N) o (t 1) w ∧ N ≤ 2 * n + 2 + w := by
  have h0 := hE 0 hN
  have h01 : s 0 ≤ t 1 := h0.2
  have h1N : t 1 ≤ t N := by
    rcases Nat.lt_or_ge 1 N with h | h
    · exact (hE 1 h).1.1.trans (in_order hE h le_rfl)
    · rw [show N = 1 by omega]
  have hb0 := broad_of_epoch hp hR h0.1 h2 fun r h h' => hL r h (by omega)
  have hb := broad_from hp hR hb0 (u := t N) fun r h h' => hL r (h0.1.1.trans h) h'
  have H : Rounds5 σ p (t 1) (t N) := ⟨hp, hR, hS, fun r h h' => hb r (h01.trans h) h',
    fun r h h' => hL r (h0.1.1.trans (h01.trans h)) h'⟩
  obtain ⟨w, h3, h4⟩ := inside_le hE H h1N ho
  refine ⟨w, h3, ?_⟩
  have h5 : (Finset.Ico 1 N).card ≤ inside N t s (t 1) (t N) := by
    refine Finset.card_le_card fun i hi => ?_
    obtain ⟨h6, h7⟩ := Finset.mem_Ico.1 hi
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 h7, ?_, in_order hE h7 le_rfl⟩
    rcases Nat.lt_or_ge 1 i with h | h
    · exact (hE 1 (by omega)).1.1.trans (in_order hE h h7.le)
    · rw [show i = 1 by omega]
  rw [Nat.card_Ico] at h5
  omega

/-! ### The bound of `FiveLifts` is stronger -/

/-- The rounds in which the end of the side climbs, after it was at the top at least once. -/
def late (o : ℝ) (σ : RoundSchedule (Fin n)) (p : ℕ → Config n) (T x : ℕ) : ℕ :=
  ((Finset.Ico x T).filter fun r => ClimbAt o (σ r) (p r) ∧ ∃ r', x ≤ r' ∧ r' ≤ r ∧ ¬ Low o (p r')).card

/-- An end that goes inside has nobody above it. -/
theorem departs_top (H : Rounds5 σ p x T) (ho : o = 1 ∨ o = -1) {r : ℕ} (hx : x ≤ r) (hr : r < T)
    (h : DepartsAt o (p r) (p (r + 1))) : ¬ Low o (p r) := by
  rintro ⟨e, he, hov⟩
  obtain ⟨e', he', h'⟩ := h
  rw [outer_unique he' he] at h'
  linarith [(over_up (H.round r) (H.broad r hx hr.le) ho he hov).1]

/-- **The weight of a relay** is at most the number of departures and of the climbs of both ends. -/
theorem relay_le (h : Relay σ p T o x w) : Rounds5 σ p x T → (o = 1 ∨ o = -1) →
    w ≤ (departures p x T).card + late o σ p T x + late (-o) σ p T x := by
  induction h with
  | nil => exact fun _ _ => Nat.zero_le _
  | cons o x r w hx hr hd _ ih =>
    intro H ho
    have h1 := ih (H.mono (by omega)) (neg_side ho)
    rw [neg_neg] at h1
    have htop := departs_top H ho hx hr hd
    have h2 : (departures p (r + 1) T).card + 1 ≤ (departures p x T).card := by
      have h3 : r ∉ departures p (r + 1) T := fun h => by
        have := (Finset.mem_Ico.1 (Finset.mem_filter.1 h).1).1; omega
      rw [← Finset.card_insert_of_notMem h3]
      refine Finset.card_le_card fun k hk => ?_
      rcases Finset.mem_insert.1 hk with rfl | hk
      · obtain ⟨e, he, h⟩ := hd
        exact Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨hx, hr⟩, o, e, ho, he, h⟩
      · obtain ⟨h4, h5⟩ := Finset.mem_filter.1 hk
        obtain ⟨h4, h6⟩ := Finset.mem_Ico.1 h4
        exact Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by omega, h6⟩, h5⟩
    have h3 : late (-o) σ p T (r + 1) ≤ late (-o) σ p T x := by
      refine Finset.card_le_card fun k hk => ?_
      obtain ⟨h4, h5, r', h6, h7, h8⟩ := Finset.mem_filter.1 hk
      obtain ⟨h4, h9⟩ := Finset.mem_Ico.1 h4
      exact Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by omega, h9⟩, h5, r', by omega, h7, h8⟩
    have h4 : late o σ p T (r + 1) + rise o σ p T (r + 1) ≤ late o σ p T x := by
      unfold late rise
      rw [← Finset.card_union_of_disjoint]
      · refine Finset.card_le_card fun k hk => ?_
        have hk' : k ∈ Finset.Ico (r + 1) T ∧ ClimbAt o (σ k) (p k) := by
          rcases Finset.mem_union.1 hk with h | h
          · exact ⟨(Finset.mem_filter.1 h).1, (Finset.mem_filter.1 h).2.1⟩
          · exact ⟨(Finset.mem_filter.1 h).1, (Finset.mem_filter.1 h).2.1⟩
        obtain ⟨h5, h6⟩ := hk'
        obtain ⟨h5, h7⟩ := Finset.mem_Ico.1 h5
        exact Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by omega, h7⟩, h6, r, hx, by omega, htop⟩
      · refine Finset.disjoint_left.2 fun k h5 h6 => ?_
        obtain ⟨-, -, r', h7, h8, h9⟩ := Finset.mem_filter.1 h5
        exact h9 ((Finset.mem_filter.1 h6).2.2 r' h7 h8)
    omega

/-- **The weight of a relay by the losses** of `FiveLifts`. -/
theorem relay_losses (h : Relay σ p T o x w) (H : Rounds5 σ p x T) (hx : x ≤ T) (ho : o = 1 ∨ o = -1) :
    w ≤ (departures p x T).card + 2 * (2 * n + losses σ p x T) := by
  have h1 := relay_le h H ho
  have h2 : ∀ o : ℝ, o = 1 ∨ o = -1 → late o σ p T x ≤ ((Finset.Ico x T).filter fun r => ClimbRound (σ r) (p r)).card :=
    fun o ho => Finset.card_le_card fun k hk => by
      obtain ⟨h4, ⟨e, h5⟩, -⟩ := Finset.mem_filter.1 hk
      exact Finset.mem_filter.2 ⟨h4, o, e, ho, h5⟩
  have h3 := h2 o ho
  have h4 := h2 (-o) (neg_side ho)
  have h5 := climbs_le (σ := σ) (p := p) hx
  have h6 := pot_le (p T)
  omega

end Runs

/-! ## The moves of the fifth revision -/

section Moves

variable {n m : ℕ} {q p : Config n} {col : Fin n → Fin m} {i : Fin n} {χ : Choice}

/-- **From the semicircle one sees out of the disc between the ends**: the way from a robot `z` of the semicircle over `a b` to a place
`u` in the columns of `a b`, the outer ones included, and above their level, meets neither `a` nor `b` nor another place of the
semicircle. -/
theorem chord_free {a b z u y : P} (hab : a 0 < b 0) (hl : a 1 = b 1) (hC : OnCirc a b z) (hz : z 1 < a 1) (hu : a 0 ≤ u 0)
    (hu' : u 0 ≤ b 0) (hup : a 1 < u 1) {t : ℝ} (t0 : 0 < t) (t1 : t ≤ 1) (e0 : y 0 - z 0 = t * (u 0 - z 0))
    (e1 : y 1 - z 1 = t * (u 1 - z 1)) (hy : y = a ∨ y = b ∨ (OnCirc a b y ∧ y 1 < a 1)) : False := by
  obtain ⟨z0, z0'⟩ := circ_between hab hC hz
  rcases hy with rfl | rfl | ⟨hy, hlt⟩
  · have h1 : (1 - t) * (z 0 - y 0) ≤ 0 := by nlinarith
    have h2 : t = 1 := by
      by_contra h
      have : 0 < (1 - t) * (z 0 - y 0) := mul_pos (sub_pos.2 (lt_of_le_of_ne t1 h)) (by linarith)
      linarith
    rw [h2] at e1; linarith
  · have h1 : (1 - t) * (y 0 - z 0) ≤ 0 := by nlinarith
    have h2 : t = 1 := by
      by_contra h
      have : 0 < (1 - t) * (y 0 - z 0) := mul_pos (sub_pos.2 (lt_of_le_of_ne t1 h)) (by linarith)
      linarith
    rw [h2] at e1; linarith
  · have hr : radius a b = (b 0 - a 0) / 2 := by unfold radius; rw [abs_of_pos (by linarith)]
    unfold OnCirc at hC hy
    have hm : midX a b = (a 0 + b 0) / 2 := rfl
    have y0 : y 0 = z 0 + t * (u 0 - z 0) := by linarith
    have y1 : y 1 = z 1 + t * (u 1 - z 1) := by linarith
    have hd : 0 < u 1 - z 1 := by linarith
    -- `s` is the part of the way up to the level of the ends
    obtain ⟨s, hs⟩ : ∃ s, s * (u 1 - z 1) = a 1 - z 1 := ⟨(a 1 - z 1) / (u 1 - z 1), div_mul_cancel₀ _ hd.ne'⟩
    have hts : t < s := by
      by_contra h
      have := mul_le_mul_of_nonneg_right (not_lt.1 h) hd.le
      linarith
    have hs1 : s < 1 := by
      by_contra h
      have := mul_le_mul_of_nonneg_right (not_lt.1 h) hd.le
      linarith
    have hs0 : 0 < s := t0.trans hts
    set X := z 0 - midX a b with hX
    set D := u 0 - z 0 with hD
    set Y := z 1 - a 1 with hY
    set E := u 1 - z 1 with hE
    have k1 : 2 * (X * D + Y * E) + t * (D ^ 2 + E ^ 2) = 0 := by
      have h : t * (2 * (X * D + Y * E) + t * (D ^ 2 + E ^ 2)) = 0 := by
        rw [y0, y1] at hy
        have h1 : z 0 + t * D - midX a b = X + t * D := by rw [hX]; ring
        have h2 : z 1 + t * E - a 1 = Y + t * E := by rw [hY]; ring
        rw [h1, h2] at hy
        linear_combination hy - hC
      exact (mul_eq_zero.1 h).resolve_left t0.ne'
    have k2 : (X + s * D) ^ 2 = radius a b ^ 2 + s * (s - t) * (D ^ 2 + E ^ 2) := by
      have h : Y + s * E = 0 := by rw [hY]; linarith
      linear_combination hC + s * k1 - (Y + s * E) * h
    have k3 : 0 < s * (s - t) * (D ^ 2 + E ^ 2) := by
      have := mul_pos hs0 (sub_pos.2 hts)
      have := sq_nonneg D
      positivity
    have w1 : X + s * D ≤ radius a b := by
      have : s * D ≤ s * (b 0 - z 0) := mul_le_mul_of_nonneg_left (by rw [hD]; linarith) hs0.le
      have : 0 ≤ (1 - s) * (b 0 - z 0) := mul_nonneg (by linarith) (by linarith)
      rw [hr, hX, hm]; linarith
    have w2 : -radius a b ≤ X + s * D := by
      have : s * (a 0 - z 0) ≤ s * D := mul_le_mul_of_nonneg_left (by rw [hD]; linarith) hs0.le
      have : 0 ≤ (1 - s) * (z 0 - a 0) := mul_nonneg (by linarith) (by linarith)
      rw [hr, hX, hm]; linarith
    nlinarith [sq_nonneg (X + s * D)]

/-- **A robot with a complete view of a semicircle knows that nobody is above its level** in the columns of its two ends: everybody
there would be in sight. -/
theorem free_row (hq : Function.Injective q) {a b : Fin n} (hl : q a 1 = q b 1) (hab : q a 0 < q b 0)
    (hC : OnCirc (q a) (q b) (q i)) (hlt : q i 1 < q a 1) (hall : AllCirc (q a) (q b) ((globalView col q i).image Prod.fst))
    (u : Fin n) (h1 : q a 0 ≤ q u 0) (h2 : q u 0 ≤ q b 0) : q u 1 ≤ q a 1 := by
  by_contra h
  obtain ⟨y, hy, t, t0, t1, e0, e1⟩ := ray_vis (col := col) hq (i := i) (r := u) fun h' => by rw [h'] at h; linarith
  exact chord_free hab hl hC hlt h1 h2 (not_le.1 h) t0 t1 e0 e1 (hall y hy)

/-- **The long move of a robot between two level robots in sight is under a free row.** -/
theorem go_gap (hm : 0 < m) (hq : Function.Injective q) {a b : Fin n} (hl : q a 1 = q b 1) (hab : q a 0 < q b 0)
    (ia : i ≠ a) (ib : i ≠ b) (hC : OnCirc (q a) (q b) (q i)) (hlt : q i 1 < q a 1)
    (hall : AllCirc (q a) (q b) ((globalView col q i).image Prod.fst)) {u : ℝ × ℝ}
    (hu : act3 (chart (viewAt (q a) (q b) (q i) (globalView col q i))) (Apart3 (viewAt (q a) (q b) (q i) (globalView col q i))) =
      .go u) :
    Near q i (perform3 (viewAt (q a) (q b) (q i) (globalView col q i)) (q a) (q b) (q i)
        ((globalView col q i).image Prod.fst) (.go u)) ∨
      Gap q i (perform3 (viewAt (q a) (q b) (q i) (globalView col q i)) (q a) (q b) (q i)
        ((globalView col q i).image Prod.fst) (.go u)) := by
  obtain ⟨ca, cb⟩ := circ_ends (q := q) hl
  have hi : i ∈ Bod q a b := mem_bod.2 ⟨ia, ib, hC⟩
  have si : ∀ j, j ≠ i → SeesOpaque q i j → OnCirc (q a) (q b) (q j) := fun j h1 h2 => by
    rcases hall _ (mem_vis.2 ⟨j, h1, h2, rfl⟩) with h | h | h
    · rw [h]; exact ca
    · rw [h]; exact cb
    · exact h.1
  have hlow : ∀ j ∈ Bod q a b, q j 1 < q a 1 := fun j hj => by
    by_cases e : j = i
    · rw [e]; exact hlt
    obtain ⟨j1, j2, j3⟩ := mem_bod.1 hj
    rcases hall _ (mem_vis.2 ⟨j, e, long_sees_circ hq hC si j3 e, rfl⟩) with h | h | h
    · exact absurd (hq h) j1
    · exact absurd (hq h) j2
    · exact h.2
  have hN : (cv q col a b i).n = (Num q m a b).n := (chart_n hm).trans (view_num hm hq hl hab hC si)
  obtain ⟨h1, h2⟩ := circ_between hab hC hlt
  rcases (reads_cv (col := col) hm hq hl hab hi si hlow).act_prot hm
    (fun j hj => (cp_low hm hab (mem_bod.1 hj).2.2 (hlow j hj)).2)
    (bod_lt hm (hN.trans (num_n hm))) hu with h | ⟨hT, -, -⟩
  · left
    replace h : u = cp (Num q m a b) (q a) (q b) (q i) := h
    rw [← cp_num (view_num (col := col) hm hq hl hab hC si)] at h
    have hR := (radius_pos' hab).ne'
    have h3 : bend (warp (viewAt (q a) (q b) (q i) (globalView col q i))) u = Program.unit (q a) (q b) (q i) := by
      rw [h]; exact bend_back hm _
    have h4 : Program.perform (q a) (q b) (q i) ((globalView col q i).image Prod.fst)
        (.go (bend (warp (viewAt (q a) (q b) (q i) (globalView col q i))) u)) = q i := by
      rw [h3]
      refine P_ext ?_ ?_
      · simp only [Program.perform, Program.unit]; simp; field_simp; ring
      · simp only [Program.perform, Program.unit]; simp; field_simp; ring
    show Near q i (Program.perform (q a) (q b) (q i) ((globalView col q i).image Prod.fst)
        (.go (bend (warp (viewAt (q a) (q b) (q i) (globalView col q i))) u)))
    rw [h4]; exact near_self q i
  · obtain ⟨g1, g2, -, -⟩ := go_spec (D := viewAt (q a) (q b) (q i) (globalView col q i)) hm (z := q i)
      ((globalView col q i).image Prod.fst) hab hT
    obtain ⟨x1, x2⟩ := circ_between hab g1 g2
    exact Or.inr ⟨a, b, hl, h1, h2, x1, x2, g2, free_row hq hl hab hC hlt hall⟩

/-- The short move down stays near the column. -/
theorem sink_near (hq : Function.Injective q) (hχ : Chooser χ) (a b : P)
    (hc : ∃ y ∈ (globalView col q i).image Prod.fst, y 0 ≠ q i 0) :
    Near q i (sinkBy χ a b (q i) ((globalView col q i).image Prod.fst)) := by
  have hh := horiz_pos hc
  refine near_all (col := col) hq ?_
  set S := (globalView col q i).image Prod.fst
  obtain ⟨w, hw, e⟩ : ∃ w : ℝ, (0 < w ∧ w < 1) ∧
      sinkBy χ a b (q i) S 0 - q i 0 = w * (inward a b (q i) * (horiz (q i) S / 3)) := by
    unfold sinkBy
    obtain ⟨w, hw, e⟩ := aim5_param (S := S) (z := q i) hχ fun w => !₂[q i 0 + w.1 * (inward a b (q i) * (horiz (q i) S / 3)),
      q i 1 - w.2 * (min (near (q i) S) (horiz (q i) S) / 3)]
    refine ⟨w.1, hw.1, ?_⟩
    rw [e]; simp
  have hpos : 0 < w * (horiz (q i) S / 3) := mul_pos hw.1 (by positivity)
  have hlt : w * (horiz (q i) S / 3) < horiz (q i) S / 3 := by nlinarith [hw.2]
  rw [e]
  rcases inward_cases a b (q i) with h | h <;> rw [h]
  · rw [one_mul, abs_of_pos hpos]; exact hlt
  · rw [neg_one_mul, mul_neg, abs_neg, abs_of_pos hpos]; exact hlt

/-- **The moves of a robot that is no end, in its frame**: near its column, or under a free row. -/
theorem mid_sharp (hm : 0 < m) (hq : Function.Injective q) (hχ : Chooser χ)
    (hT : ¬ (LeftTerm (q i) ((globalView col q i).image Prod.fst) ∨ RightTerm (q i) ((globalView col q i).image Prod.fst))) :
    Near q i (midRule5By χ (leftEnd ((globalView col q i).image Prod.fst)) (rightEnd ((globalView col q i).image Prod.fst))
        (q i) (globalView col q i) ((globalView col q i).image Prod.fst)) ∨
      Gap q i (midRule5By χ (leftEnd ((globalView col q i).image Prod.fst)) (rightEnd ((globalView col q i).image Prod.fst))
        (q i) (globalView col q i) ((globalView col q i).image Prod.fst)) := by
  have hown := own_not (col := col) (i := i) hq
  obtain ⟨hL, hR⟩ := not_or.1 hT
  unfold LeftTerm at hL
  unfold RightTerm at hR
  push Not at hL hR
  obtain ⟨y, hy, y0, y1⟩ := hL
  obtain ⟨y', hy', y0', y1'⟩ := hR
  obtain ⟨haS, haL⟩ := left_mem ⟨y, hy⟩
  obtain ⟨hbS, hbL⟩ := right_mem ⟨y, hy⟩
  have hal := fun y hy => left_low (S := (globalView col q i).image Prod.fst) (y := y) hy
  have hbl := fun y hy => right_low (S := (globalView col q i).image Prod.fst) (y := y) hy
  obtain ⟨a, -, -, ha⟩ := mem_vis.1 haS
  obtain ⟨b, -, -, hb⟩ := mem_vis.1 hbS
  rw [← ha] at haS haL hal ⊢
  rw [← hb] at hbS hbL hbl ⊢
  have ia : i ≠ a := fun e => hown (by rw [e] at haS ⊢; exact haS)
  have ib : i ≠ b := fun e => hown (by rw [e] at hbS ⊢; exact hbS)
  have stay : Near q i (q i) ∨ Gap q i (q i) := Or.inl (near_self q i)
  have sink := fun hc => (Or.inl (sink_near (col := col) (i := i) hq hχ (q a) (q b) hc) :
    Near q i (sinkBy χ (q a) (q b) (q i) ((globalView col q i).image Prod.fst)) ∨
      Gap q i (sinkBy χ (q a) (q b) (q i) ((globalView col q i).image Prod.fst)))
  have hcol : q a 0 < q b 0 → ∃ y ∈ (globalView col q i).image Prod.fst, y 0 ≠ q i 0 := fun hab => by
    by_cases h : q a 0 = q i 0
    · exact ⟨q b, hbS, fun h' => by linarith⟩
    · exact ⟨q a, haS, h⟩
  unfold midRule5By
  by_cases c1 : ¬ (q a 1 = q b 1 ∧ q a 0 < q b 0)
  · rw [ite_eq_left c1]
    split_ifs with c2
    · refine sink ?_
      by_contra hno
      push Not at hno
      have h1 := y1 (hno y hy)
      have h2 := y1' (hno y' hy')
      have h3 := hal y hy (by rw [hno y hy, hno _ haS])
      have h4 := hbl y' hy' (by rw [hno y' hy', hno _ hbS])
      rcases c2.1 with h | h <;> linarith
    · exact stay
  rw [ite_eq_right c1]
  obtain ⟨hl, hab⟩ := not_not.1 c1
  by_cases c3 : q i 1 = q a 1
  · rw [ite_eq_left c3]; exact sink (hcol hab)
  rw [ite_eq_right c3]
  by_cases c4 : q a 1 < q i 1 ∨ ∃ x, Above (q a) (q b) ((globalView col q i).image Prod.fst) x
  · rw [ite_eq_left c4]; exact stay
  rw [ite_eq_right c4]
  obtain ⟨c4, c6⟩ := not_or.1 c4
  have hlt : q i 1 < q a 1 := lt_of_le_of_ne (not_lt.1 c4) c3
  by_cases c5 : OnCirc (q a) (q b) (q i)
  · rw [ite_eq_left c5]
    have hS : Near q i (slide5By χ (q a) (q b) (q i) ((globalView col q i).image Prod.fst)) :=
      near_all hq (slide5_near hχ hab haS hown c5 hlt)
    unfold circleRule5By
    split_ifs with d1 d2 d3 d4
    · cases h : act3 (chart (viewAt (q a) (q b) (q i) (globalView col q i)))
          (Apart3 (viewAt (q a) (q b) (q i) (globalView col q i))) with
      | stay => exact stay
      | project => exact Or.inl (near_all hq (slide_short hab haS hbS hown c5 hlt).2.2.1)
      | jump r =>
        exact Or.inl (near_all hq (dive_short hm hab (globalView col q i) haS hbS (not_exists.1 c6) c5 hlt h).2.2.1)
      | go u => exact go_gap hm hq hl hab ia ib c5 hlt (long_circ _ hab (not_exists.1 c6) d1 h) h
    · exact Or.inl hS
    · exact stay
    · exact Or.inl hS
    · exact stay
  · rw [ite_eq_right c5]
    unfold looseRule5By
    by_cases d1 : InDisc (q a) (q b) (q i)
    · rw [ite_eq_right (not_not.2 d1)]
      split_ifs
      · exact stay
      · exact sink (hcol hab)
      · exact Or.inl (near_all hq (down5_near hχ (hcol hab) hab d1 c5))
    · rw [ite_eq_left d1]; exact stay

/-- **An end with nobody above it does not go up**, in its frame. -/
theorem end_down (hm : 0 < m) {e : Fin n}
    (hT : LeftTerm (q e) ((globalView col q e).image Prod.fst) ∨ RightTerm (q e) ((globalView col q e).image Prod.fst))
    (hS : ((globalView col q e).image Prod.fst).Nonempty) (hov : ¬ Over q e) :
    endRule5 (q e) (globalView col q e) ((globalView col q e).image Prod.fst) 1 ≤ q e 1 := by
  have hle : ∀ y ∈ (globalView col q e).image Prod.fst, y 1 ≤ q e 1 := fun y hy => by
    obtain ⟨j, -, -, rfl⟩ := mem_vis.1 hy
    exact not_lt.1 fun h => hov ⟨j, h⟩
  have hh : highOf (insert (q e) ((globalView col q e).image Prod.fst)) (fun y => y 1) ≤ q e 1 := by
    obtain ⟨y, hy, hy1⟩ := highOf_mem ⟨_, Finset.mem_insert_self (q e) ((globalView col q e).image Prod.fst)⟩ fun y => y 1
    rw [← hy1]
    rcases Finset.mem_insert.1 hy with h | h
    · rw [h]
    · exact hle y h
  have goes : ∀ (a b : P) (o : ℝ), a 0 < b 0 → a 1 = q e 1 → (o = 1 ∨ o = -1) →
      endDest3 a b (q e) (globalView col q e) ((globalView col q e).image Prod.fst) o 1 ≤ q e 1 := fun a b o hab ha ho => by
    unfold endDest3
    split_ifs with d
    · obtain ⟨f1, f2, -⟩ := freeIdx_spec (E := chart (viewAt a b (q e) (globalView col q e))) hm o
      obtain ⟨-, g2, -, -⟩ := go_spec (D := viewAt a b (q e) (globalView col q e)) hm (z := q e)
        ((globalView col q e).image Prod.fst) hab (target_grid hm ho f1 f2.le)
      rw [← ha]; exact g2.le
    · exact le_rfl
  unfold endRule5
  by_cases hc : (∀ y ∈ (globalView col q e).image Prod.fst, y 0 ≠ q e 0) ∧
      ∀ y ∈ (globalView col q e).image Prod.fst, y 1 ≤ q e 1
  · rw [ite_eq_left hc]
    by_cases h : LeftTerm (q e) ((globalView col q e).image Prod.fst)
    · rw [ite_eq_left h]
      split_ifs
      · exact hh
      · obtain ⟨hbS, -⟩ := right_mem hS
        refine goes _ _ _ ?_ rfl (Or.inr rfl)
        rcases h _ hbS with h | ⟨h, -⟩
        · exact h
        · exact absurd h (hc.1 _ hbS)
    · rw [ite_eq_right h]
      split_ifs
      · exact hh
      · obtain ⟨haS, -⟩ := left_mem hS
        by_cases d : Leaves3 (leftEnd ((globalView col q e).image Prod.fst)) (q e) (q e) (globalView col q e)
            ((globalView col q e).image Prod.fst) 1
        · refine goes _ _ _ ?_ d.1 (Or.inl rfl)
          rcases (hT.resolve_left h) _ haS with h | ⟨h, -⟩
          · exact h
          · exact absurd h (hc.1 _ haS)
        · unfold endDest3; rw [ite_eq_right d]
  · rw [ite_eq_right hc]
    split_ifs
    · exact hh
    · exact hh

/-! ### Back to the plane -/

theorem near_back {s : ℝ} (hs : s = 1 ∨ s = -1) {x : P} (h : Near (fl s p) i x) : Near p i (Program.flip s x) := by
  intro r hr
  have h1 := h r fun h => hr (by simp only [flip_zero'] at h; rcases hs with rfl | rfl <;> linarith)
  simp only [flip_zero'] at h1 ⊢
  have ab : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have ss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  rw [show x 0 - s * p i 0 = s * (s * x 0 - p i 0) by linear_combination (-x 0) * ss,
    show s * p r 0 - s * p i 0 = s * (p r 0 - p i 0) by ring, abs_mul, abs_mul, ab, one_mul, one_mul] at h1
  exact h1

theorem gap_back {s : ℝ} (hs : s = 1 ∨ s = -1) {x : P} (h : Gap (fl s p) i x) : Gap p i (Program.flip s x) := by
  obtain ⟨a, b, hl, h1, h2, h3, h4, h5, h6⟩ := h
  simp only [flip_zero', flip_one'] at hl h1 h2 h3 h4 h5 h6
  unfold Gap
  simp only [flip_zero', flip_one']
  rcases hs with rfl | rfl
  · exact ⟨a, b, hl, by linarith, by linarith, by linarith, by linarith, h5, fun u h7 h8 => h6 u (by linarith) (by linarith)⟩
  · exact ⟨b, a, hl.symm, by linarith, by linarith, by linarith, by linarith, by linarith,
      fun u h7 h8 => by linarith [h6 u (by linarith) (by linarith)]⟩

/-- **A round of the fifth revision is sharp**, for every choice, whoever is hidden. -/
theorem sharp5 (hχ : Chooser χ) (hp : Function.Injective p) {σ : Set (Fin n)} {s : Fin n → ℝ}
    (hs : ∀ i, s i = 1 ∨ s i = -1) : Sharp p (step5 χ n m col σ s p) := by
  have st : ∀ i, i ∈ σ → step5 χ n m col σ s p i =
      Program.flip (s i) (rule5By χ (fl (s i) p i) (globalView col (fl (s i) p) i)) := fun i h => by
    rw [← dest5 (hs i)]; exact ite_eq_left h
  have id' : ∀ i, i ∉ σ → step5 χ n m col σ s p i = p i := fun i h => ite_eq_right h
  have hq := fun i => fl_inj (hs i) hp
  have back : ∀ {o i}, Outer o (fl (s i) p) i → Outer (o * s i) p i := fun {o i} h => by
    have := outer_fl (hs i) h
    have e : fl (s i) (fl (s i) p) = p := by funext j; exact Program.flip_flip (hs i) _
    rwa [e] at this
  constructor
  · intro i h1 h2
    by_cases h : i ∈ σ
    · rw [st i h]
      have hT : ¬ (LeftTerm (fl (s i) p i) ((globalView col (fl (s i) p) i).image Prod.fst) ∨
          RightTerm (fl (s i) p i) ((globalView col (fl (s i) p) i).image Prod.fst)) := by
        rw [(term_iff (hq i)).1, (term_iff (hq i)).2]
        rintro (h | h) <;> have := back h <;> rcases hs i with e | e <;> rw [e] at this
        · exact h2 (by simpa using this)
        · exact h1 (by simpa using this)
        · exact h1 (by simpa using this)
        · exact h2 (by simpa using this)
      unfold rule5By
      rw [ite_eq_right hT]
      exact (mid_sharp (col i).pos (hq i) hχ hT).imp (near_back (hs i)) (gap_back (hs i))
    · rw [id' i h]; exact Or.inl (near_self p i)
  · intro o e ho he hov
    by_cases h : e ∈ σ
    · rw [st e h, flip_one']
      have hT : LeftTerm (fl (s e) p e) ((globalView col (fl (s e) p) e).image Prod.fst) ∨
          RightTerm (fl (s e) p e) ((globalView col (fl (s e) p) e).image Prod.fst) := by
        have h1 := outer_fl (hs e) he
        rcases (sg_mul (hs e) ho).1 with h2 | h2 <;> rw [h2] at h1
        · exact Or.inr ((term_iff (hq e)).2.2 h1)
        · exact Or.inl ((term_iff (hq e)).1.2 h1)
      have hov' : ¬ Over (fl (s e) p) e := fun ⟨j, hj⟩ => hov ⟨j, by simpa only [flip_one'] using hj⟩
      unfold rule5By
      rw [ite_eq_left hT]
      rcases Finset.eq_empty_or_nonempty ((globalView col (fl (s e) p) e).image Prod.fst) with hS | hS
      · have hV : globalView col (fl (s e) p) e = ∅ := Finset.image_eq_empty.1 hS
        have h3 := rule5_empty (m := m) χ (fl (s e) p e)
        unfold rule5By at h3
        have h4 : LeftTerm (fl (s e) p e) ∅ := fun q hq => by simp at hq
        rw [Finset.image_empty, ite_eq_left (Or.inl h4)] at h3
        rw [hV, Finset.image_empty, h3, flip_one']
      · have := end_down (col e).pos hT hS hov'
        rwa [flip_one' _ (p e)] at this
    · rw [id' e h]

/-- **When an end goes inside, nobody is inside the disc** over it and its partner: everybody there would be in sight, or somebody
in front of him. -/
theorem departs_empty (hp : Function.Injective p) {o : ℝ} {e : Fin n} {x : P} (h : Departs o p e x) :
    ∃ c, c ≠ e ∧ o * p c 0 < o * x 0 ∧ p c 1 = p e 1 ∧
      ∀ u, radius (p e) (p c) ^ 2 ≤ (p u 0 - midX (p e) (p c)) ^ 2 + (p u 1 - p e 1) ^ 2 := by
  obtain ⟨-, c, hc, h1, h2, hC, h3⟩ := h
  refine ⟨c, hc, h1, h2, fun u => ?_⟩
  unfold OnCirc at hC h3
  by_cases hu : u = e
  · rw [hu]; exact hC.ge
  obtain ⟨k, hk, hv, t, t0, t1, e0, e1⟩ := Distinct.exists_sees hp hu
  have h4 := h3 k hk hv
  set X := p e 0 - midX (p e) (p c) with hX
  set D := p u 0 - p e 0 with hD
  set E := p u 1 - p e 1 with hE
  have h5 : p k 0 - midX (p e) (p c) = X + t * D := by linarith
  have h6 : p k 1 - p e 1 = t * E := by linarith
  rw [h5, h6] at h4
  have h7 : 2 * (X * D) + t * (D ^ 2 + E ^ 2) = 0 := by
    have : t * (2 * (X * D) + t * (D ^ 2 + E ^ 2)) = 0 := by linear_combination h4 - hC
    exact (mul_eq_zero.1 this).resolve_left t0.ne'
  have h8 : 0 ≤ (1 - t) * (D ^ 2 + E ^ 2) := mul_nonneg (by linarith) (by positivity)
  have h9 : p u 0 - midX (p e) (p c) = X + D := by linarith
  rw [h9]
  nlinarith

end Moves

/-! ## Runs of the fifth revision -/

section Fifth

variable {n m : ℕ} {col : Fin n → Fin m} {σ : RoundSchedule (Fin n)} {p : ℕ → Config n} {χ : Choice}

theorem run_sharp (hχ : Chooser χ) (hr : Run (step5 χ) col σ p) (t : ℕ) : Sharp (p t) (p (t + 1)) := by
  obtain ⟨s, hs, e⟩ := hr.step t
  rw [e]; exact sharp5 hχ (hr.inj t) hs

/-- **The potential of `FiveLifts` loses only when an end goes inside.** -/
theorem loss5_zero (hχ : Chooser χ) (hr : Run (step5 χ) col σ p) (t : ℕ) (hb : Broad (p t)) (hL : ¬ Level (p t))
    (hd : ¬ Departure (p t) (p (t + 1))) : loss (σ t) (p t) (p (t + 1)) = 0 :=
  loss_zero (run_rounds hχ hr t) (run_sharp hχ hr t) (hr.inj t) hb hL hd

/-- **The number of epochs before level ends**, for every choice: at most `2 n + 2` and the weight of a relay, which may start with the
side that one likes. -/
theorem epochs5_relay (hχ : Chooser χ) (hr : Run (step5 χ) col σ p) (e : Fin n) {N : ℕ} (hN : 0 < N) {t s : ℕ → ℕ}
    (hE : ∀ i, i < N → RoundEpoch σ (t i) (s i) ∧ s i ≤ t (i + 1)) (hL : ∀ r, t 0 ≤ r → r < t N → ¬ Level (p r))
    {o : ℝ} (ho : o = 1 ∨ o = -1) : ∃ w, Relay σ p (t N) o (t 1) w ∧ N ≤ 2 * n + 2 + w :=
  epochs_relay hr.inj (run_rounds hχ hr) (run_sharp hχ hr) (two_robots hr e) hN hE hL ho

/-- **If one of the two ends never goes inside, there are at most `2 n + 2` epochs before level ends**, however often the other end goes
inside and however many robots make long moves. -/
theorem one_sided (hχ : Chooser χ) (hr : Run (step5 χ) col σ p) (e : Fin n) {N : ℕ} {t s : ℕ → ℕ}
    (hE : ∀ i, i < N → RoundEpoch σ (t i) (s i) ∧ s i ≤ t (i + 1)) (hL : ∀ r, t 0 ≤ r → r < t N → ¬ Level (p r))
    {o : ℝ} (ho : o = 1 ∨ o = -1) (hd : ∀ r, t 1 ≤ r → r < t N → ¬ DepartsAt o (p r) (p (r + 1))) : N ≤ 2 * n + 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact Nat.zero_le _
  obtain ⟨w, h1, h2⟩ := epochs5_relay hχ hr e hN hE hL ho
  cases h1 with
  | nil => exact h2
  | cons _ _ r w hx hr' h _ => exact absurd h (hd r hx hr')

end Fifth

/-! ## What is left of `Lifts5` -/

section Left

/-- **What is left**: before level ends a relay has a weight of at most `k n`.  In a relay the two ends go inside by turns; it counts
these rounds, and after each of them the climbs of the new end of this side up to the top.  It does not count how often one end goes
inside while the other one is not at the top.  NOT PROVED, and not refuted. -/
def Relays5 (k : ℕ) : Prop := ∀ χ, Chooser χ → ∀ (n m : ℕ) (col : Fin n → Fin m) (σ : RoundSchedule (Fin n))
  (p : ℕ → Config n), Run (step5 χ) col σ p → ∀ x T, x ≤ T → Broad (p x) → (∀ r, x ≤ r → r < T → ¬ Level (p r)) →
    ∀ (o : ℝ) (w : ℕ), (o = 1 ∨ o = -1) → Relay σ p T o x w → w ≤ k * n

/-- **The reduction**: a linear bound on the weight of relays gives the linear bound on the epochs, `Lifts5`. -/
theorem lifts5_of_relays {k : ℕ} (h : Relays5 k) : Lifts5 (k + 3) := by
  intro χ hχ n m col σ p hr N t s _ hE hL
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact Nat.zero_le _
  obtain ⟨-, -, r, -, -, e, -⟩ := hE 0 hN
  have hE' : ∀ i, i < N → RoundEpoch σ (t i) (s i) ∧ s i ≤ t (i + 1) := fun i hi => ⟨(hE i hi).1, (hE i hi).2.1⟩
  have h0 := hE' 0 hN
  have h01 : s 0 ≤ t 1 := h0.2
  have h1N : t 1 ≤ t N := by
    rcases Nat.lt_or_ge 1 N with h | h
    · exact (hE' 1 h).1.1.trans (in_order hE' h le_rfl)
    · rw [show N = 1 by omega]
  have hR := run_rounds hχ hr
  have h2 := two_robots hr e
  have hb := broad_from hr.inj hR (broad_of_epoch hr.inj hR h0.1 h2 fun r h h' => hL r h (by omega)) (u := t N)
    (fun r h h' => hL r (h0.1.1.trans h) h') (t 1) h01 h1N
  obtain ⟨w, h3, h4⟩ := epochs5_relay hχ hr e hN hE' hL (o := 1) (Or.inl rfl)
  have h5 := h χ hχ n m col σ p hr (t 1) (t N) h1N hb (fun r h => hL r ((h0.1.1.trans h01).trans h)) 1 w (Or.inl rfl) h3
  have h6 : 2 ≤ n := by
    obtain ⟨i, j, hij⟩ := h2
    have := i.isLt; have := j.isLt
    by_contra h
    exact hij (Fin.ext (by omega))
  rw [add_mul]; omega

/-- **`Relays5` asks for less than `Losses5`** of `FiveLifts`. -/
theorem relays5_of_losses {k : ℕ} (h : Losses5 k) : Relays5 (2 * k + 4) := by
  intro χ hχ n m col σ p hr x T hx hb hL o w ho hw
  have H : Rounds5 σ p x T := ⟨hr.inj, run_rounds hχ hr, run_sharp hχ hr, broad_from hr.inj (run_rounds hχ hr) hb hL, hL⟩
  have h1 := relay_losses hw H hx ho
  have h2 := h χ hχ n m col σ p hr x T hx hL
  rw [add_mul, mul_assoc]; omega

end Left

end

end MobilityMatters.Survey.Separation.Opaque.FiveLosses
