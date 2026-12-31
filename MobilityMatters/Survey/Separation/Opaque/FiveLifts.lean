module

public import MobilityMatters.Survey.Separation.Opaque.RevisedFive

@[expose] public section

/-!
# Separation of opaque robots in SSYNC, fifth revision: how long the ends climb before they are level

Hub task #7090, on **our** revised program (fifth revision, `Opaque/RevisedFive.lean`, #7046), never the algorithm as printed,
for [Pyati2026Separation], Theorem 1 (arXiv version 2510.22434, pp. 17-23).  The task is to prove or refute `∃ c, Lifts5 c`.
**`Lifts5` is OPEN: neither proved nor refuted.**  What is proved is that the lifts are not the difficulty: moves that keep the
order of the columns cost at most `2 n + 1` epochs in all.  Left are the rounds in which a robot sees a complete false
semicircle, and for these there is a reduction, `lifts5_of_losses`, to one named statement, `Losses5`.

| source | Lean name | status |
|---|---|---|
| Lemma 1, p. 16, the bound before level ends | `RevisedFive.Lifts5` | OPEN: neither proved nor refuted |
| the same bound, from `Losses5 k` | `lifts5_of_losses` | PROVED (CONDITIONAL: `Losses5 k`), gives `Lifts5 (k + 3)` |
| what is left: potential losses and departures are at most `k n` | `Losses5` | STATED ONLY; not refuted either |
| no long move and no end inside: at most `2 n + 1` epochs before level ends | `quiet_epochs` | PROVED, hypotheses: `Chooser χ`, a run, no level ends, no long move of a robot between the ends, no end goes inside |
| the epochs, the losses and the departures | `epochs5_le` | PROVED, hypotheses: `Chooser χ`, a run, no level ends, at least one epoch |
| a round without a departure loses at most two per long move | `Round.loss_le` | PROVED, hypotheses: distinct robots, not in one column |
| who makes a long move sees a complete false semicircle | `long_sees` | PROVED, hypothesis: the ends are not level |
| so does an end that goes inside, and nobody is above it | `departure_sees` | PROVED, hypotheses: the ends are not level, not in one column |
| the rounds of rule 5 have the form `Round` | `mid5`, `end5`, `round5` | PROVED, hypotheses: `Chooser χ`, distinct robots, signs `1` or `-1` |
| the count for every step rule with such rounds | `epochs_le`, `epoch_climbs`, `broad_of_epoch` | PROVED, hypotheses: distinct robots, at least two, `Round` in every round |
| Theorem 1, p. 23 | `OpaqueModel.Theorem1` | STATED ONLY |

No survey row is booked.

## The idea

Take the left end `a`.  Its **front** is the set of the robots in a column strictly left of every robot that is higher than `a`.
* A robot `z` can come from below `a` to above it only below a robot `x` in its view that is further left and at least as high as
  the new place (`Round.lift`).  So `x` was above `a` before, and `z` was not in the front.  **A lift does not touch the front.**
* Short moves go less than a third of the way to the next column, seen or hidden, so they keep the order of the columns.  So
  only a robot with a long move leaves the front (`Round.front_sub`).
* If `a` is active and somebody is above it, `a` passes the leftmost robots above it, and one of them enters the front
  (`Round.front_new`).
So a climb makes the front larger, and it has at most `n` robots.  The right end is the mirror image.  In every epoch before level
ends an end climbs, or one goes inside (`epoch_climbs`).  The potential `pot` is the size of both fronts.

## What is left

`loss` is what the potential loses in one round, if it should grow by one with a climb.  There are two causes.
* A robot between the ends makes a long move past a robot that is above an end and hidden from it.
* An end on the highest level sees only robots of the circle over itself and an inner robot of its level, and goes inside.  The
  new end is low and starts again.
As long as only one of the two ends goes inside, the front of the other one is not touched by this; so trouble needs both ends to
do it by turns, or many long moves.

BY HAND, not proved, and with a gap: let the left end go inside over a circle of radius `R`, later the right end, later the left
end again.  An end that waits hides behind a robot of the circle, which is higher than it.  If all robots of the circle are on
grid or code places, they are deeper than `R / √2`; then the third radius is less than `2 R`, but the new left end has gone out so
far that it is at least `5 / 2 R`.  The gap: a robot of the circle may shift up (`slide5By`) whenever it hides an outside robot,
so it need not be on such a place.  No bound for the number of these shifts is known.

## Tests (scratch program of #7046, 1500 bits, equality to 250 digits; **not exact arithmetic**)

`ownscratch/lane5/t7090`, `kchk.py` and `kdep.py`; 5 to 14 robots, half of the starts, or all, are complete false semicircles with both true ends
low and hidden.  The front lemma was checked in every round: about 830000 runs, no failure.  At most 3 epochs before level ends and at
most one departure in a run; no loss by a robot between the ends was seen.  The same check on the fourth revision, where the ends go down, fails at once.
These are few runs for 10 robots and more, so the search is weak evidence for `Losses5`.
-/

namespace MobilityMatters.Survey.Separation.Opaque.FiveLifts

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

noncomputable section

open Classical

/-! ## Rounds, for every step rule -/

section Rounds

variable {n : ℕ} {p q : Config n} {σ : Set (Fin n)} {o : ℝ} {e i j : Fin n} {x : P}

/-- `e` is the outermost robot on the side `o` (`1` right, `-1` left), and the lowest one of its column. -/
def Outer (o : ℝ) (p : Config n) (e : Fin n) : Prop :=
  ∀ j, j ≠ e → o * p j 0 < o * p e 0 ∨ (p j 0 = p e 0 ∧ p e 1 < p j 1)

/-- Not all robots are in one column. -/
def Broad (p : Config n) : Prop := ∃ i j, p i 0 < p j 0

/-- Somebody is higher than `e`. -/
def Over (p : Config n) (e : Fin n) : Prop := ∃ j, p e 1 < p j 1

/-- Robot `i` and all robots that it sees are on the circle over `a` and `b`. -/
def AllOn (p : Config n) (i a b : Fin n) : Prop :=
  OnCirc (p a) (p b) (p i) ∧ ∀ j, j ≠ i → SeesOpaque p i j → OnCirc (p a) (p b) (p j)

/-- **The moves of a robot that is no end**, as far as they matter for the ends. -/
inductive MidMove (p : Config n) (i : Fin n) (x : P) : Prop
  | stay (h : x = p i)
  | short (h1 : ∀ r, p r 0 ≠ p i 0 → |x 0 - p i 0| < |p r 0 - p i 0| / 3)
      (h2 : x 1 ≤ p i 1 ∨ ∀ o : ℝ, o = 1 ∨ o = -1 → ∃ c, o * p i 0 < o * p c 0 ∧ x 1 ≤ p c 1)
      (h3 : ∀ o : ℝ, o = 1 ∨ o = -1 → (∀ r, o * p r 0 ≤ o * p i 0) → o * x 0 < o * p i 0)
  | long (a b : Fin n) (hl : p a 1 = p b 1) (ha : p a 0 < p i 0) (hb : p i 0 < p b 0) (xa : p a 0 < x 0)
      (xb : x 0 < p b 0) (h : x 1 < p a 1) (hA : AllOn p i a b)

/-- **An end climbs**: outwards, to the level of a robot, and at least as high as the robots of the outermost column of those
above it. -/
def Climbs (o : ℝ) (p : Config n) (e : Fin n) (x : P) : Prop :=
  o * p e 0 < o * x 0 ∧ (∃ j, p e 1 < p j 1 ∧ x 1 = p j 1) ∧
    ∀ j, p e 1 < p j 1 → p j 0 ≠ p e 0 → (∀ k, p e 1 < p k 1 → o * p k 0 ≤ o * p j 0) → p j 1 ≤ x 1

/-- **An end goes inside**: `c` is on its level, and the end sees only robots of the circle over the two. -/
def Departs (o : ℝ) (p : Config n) (e : Fin n) (x : P) : Prop :=
  o * x 0 < o * p e 0 ∧ ∃ c, c ≠ e ∧ o * p c 0 < o * x 0 ∧ p c 1 = p e 1 ∧ AllOn p e e c

/-- **What the argument needs of a round** from `p` to `q` in which the robots of `σ` are active. -/
structure Round (σ : Set (Fin n)) (p q : Config n) : Prop where
  idle : ∀ i, i ∉ σ → q i = p i
  mid : ∀ i, ¬ Outer 1 p i → ¬ Outer (-1) p i → MidMove p i (q i)
  climb : ∀ o e, o = 1 ∨ o = -1 → Broad p → Outer o p e → e ∈ σ → Over p e → Climbs o p e (q e)
  top : ∀ o e, o = 1 ∨ o = -1 → Broad p → Outer o p e → ¬ Over p e →
    q e = p e ∨ (o * p e 0 < o * q e 0 ∧ q e 1 = p e 1) ∨ Departs o p e (q e)
  thin : ¬ Broad p → (∀ i, ¬ Outer 1 p i → q i = p i) ∧ ∀ e, Outer 1 p e → e ∈ σ → Over p e → q e 0 ≠ p e 0

/-- An end goes inwards in this round. -/
def Departure (p q : Config n) : Prop := ∃ o e, (o = 1 ∨ o = -1) ∧ Outer o p e ∧ o * q e 0 < o * p e 0

/-- An active end has somebody above it. -/
def ClimbRound (σ : Set (Fin n)) (p : Config n) : Prop :=
  ∃ o e, (o = 1 ∨ o = -1) ∧ Outer o p e ∧ e ∈ σ ∧ Over p e

/-- **The long moves of the robots that are no ends**: by at least a third of the way to some other column. -/
def longs (p q : Config n) : Finset (Fin n) := Finset.univ.filter fun i =>
  ¬ Outer 1 p i ∧ ¬ Outer (-1) p i ∧ ∃ r, p r 0 ≠ p i 0 ∧ |p r 0 - p i 0| / 3 ≤ |q i 0 - p i 0|

/-- **The front of the side `o`**: the robots that are further out than every robot above the end of this side. -/
def front (o : ℝ) (p : Config n) : Finset (Fin n) := Finset.univ.filter fun i =>
  ∀ e, Outer o p e → ∀ j, p e 1 < p j 1 → o * p j 0 < o * p i 0

/-- **The potential**: the sizes of the two fronts together. -/
def pot (p : Config n) : ℕ := (front 1 p).card + (front (-1) p).card

theorem pot_le (p : Config n) : pot p ≤ 2 * n := by
  have h1 := (front 1 p).card_le_univ
  have h2 := (front (-1) p).card_le_univ
  rw [Fintype.card_fin] at h1 h2
  unfold pot; omega

theorem outer_unique {e' : Fin n} (h : Outer o p e) (h' : Outer o p e') : e = e' := by
  by_contra hne
  rcases h e' (Ne.symm hne) with a | ⟨a, a'⟩ <;> rcases h' e hne with b | ⟨b, b'⟩
  · linarith
  · rw [b] at a; linarith
  · rw [a] at b; linarith
  · linarith

theorem Outer.le (h : Outer o p e) (j : Fin n) : o * p j 0 ≤ o * p e 0 := by
  by_cases hj : j = e
  · rw [hj]
  · rcases h j hj with h | ⟨h, -⟩
    · exact h.le
    · rw [h]

theorem exists_outer (hp : Function.Injective p) (i0 : Fin n) (ho : o = 1 ∨ o = -1) : ∃ e, Outer o p e := by
  obtain ⟨a, -, ha⟩ := Finset.univ.exists_max_image (fun i => o * p i 0) ⟨i0, Finset.mem_univ _⟩
  obtain ⟨e, he, hm⟩ := (Finset.univ.filter fun i => p i 0 = p a 0).exists_min_image (fun i => p i 1)
    ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
  have he0 := (Finset.mem_filter.1 he).2
  refine ⟨e, fun j hj => ?_⟩
  have h1 := ha j (Finset.mem_univ _)
  by_cases h : p j 0 = p a 0
  · refine Or.inr ⟨h.trans he0.symm, lt_of_le_of_ne (hm j (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)) fun h2 => ?_⟩
    exact hj (hp (P_ext (h.trans he0.symm) h2.symm))
  · refine Or.inl (lt_of_le_of_ne (by rw [he0]; exact h1) fun h2 => h ?_)
    rw [he0] at h2
    rcases ho with rfl | rfl <;> linarith

theorem front_eq (h : Outer o p e) :
    front o p = Finset.univ.filter fun i => ∀ j, p e 1 < p j 1 → o * p j 0 < o * p i 0 := by
  unfold front
  refine Finset.filter_congr fun i _ => ⟨fun h' => h' e h, fun h' e' he' => ?_⟩
  rw [← outer_unique h he']; exact h'

theorem mem_front (h : Outer o p e) : i ∈ front o p ↔ ∀ j, p e 1 < p j 1 → o * p j 0 < o * p i 0 := by
  rw [front_eq h]; simp

/-- A move that comes nowhere near the next column on the side to which it goes. -/
def Tame (p : Config n) (i : Fin n) (x : P) : Prop :=
  ∀ o : ℝ, o = 1 ∨ o = -1 → ∀ r, o * p i 0 < o * p r 0 → 3 * (o * x 0 - o * p i 0) < o * p r 0 - o * p i 0

theorem tame_of_near (h : ∀ r, p r 0 ≠ p i 0 → |x 0 - p i 0| < |p r 0 - p i 0| / 3) : Tame p i x := by
  intro o ho r hr
  have h1 := h r fun e => by rw [e] at hr; exact lt_irrefl _ hr
  have h2 := le_abs_self (x 0 - p i 0)
  have h3 := neg_abs_le (x 0 - p i 0)
  rcases ho with rfl | rfl
  · rw [abs_of_pos (a := p r 0 - p i 0) (by linarith)] at h1; linarith
  · rw [abs_of_neg (a := p r 0 - p i 0) (by linarith)] at h1; linarith

/-- **Tame moves keep the order of the columns.** -/
theorem Tame.order (hi : Tame p i (q i)) (hj : Tame p j (q j)) (ho : o = 1 ∨ o = -1) (h : o * p i 0 < o * p j 0) :
    o * q i 0 < o * q j 0 := by
  have h1 := hi o ho j h
  have h2 := hj (-o) (by rcases ho with rfl | rfl <;> norm_num) i (by linarith)
  linarith

/-- A tame robot does not come to a column further in. -/
theorem Tame.above (hi : Tame p i (q i)) (ho : o = 1 ∨ o = -1) (h : o * p j 0 < o * p i 0) : o * p j 0 < o * q i 0 := by
  have h2 := hi (-o) (by rcases ho with rfl | rfl <;> norm_num) j (by linarith)
  linarith

theorem not_departs (hd : ¬ Departure p q) (ho : o = 1 ∨ o = -1) (he : Outer o p e) : o * p e 0 ≤ o * q e 0 :=
  not_lt.1 fun h => hd ⟨o, e, ho, he, h⟩

/-- An end that does not go inside stays, or goes outwards and not down. -/
theorem Round.end_up (R : Round σ p q) (hb : Broad p) (hd : ¬ Departure p q) (ho : o = 1 ∨ o = -1) (he : Outer o p e) :
    (q e = p e ∨ o * p e 0 < o * q e 0) ∧ p e 1 ≤ q e 1 ∧ (q e 1 ≤ p e 1 ∨ ∃ c, q e 1 ≤ p c 1) := by
  by_cases h : e ∈ σ
  · by_cases h' : Over p e
    · obtain ⟨h1, ⟨c, h2, h3⟩, -⟩ := R.climb o e ho hb he h h'
      exact ⟨Or.inr h1, by rw [h3]; exact h2.le, Or.inr ⟨c, h3.le⟩⟩
    · rcases R.top o e ho hb he h' with h1 | ⟨h1, h2⟩ | h1
      · rw [h1]; exact ⟨Or.inl rfl, le_rfl, Or.inl le_rfl⟩
      · exact ⟨Or.inr h1, h2.ge, Or.inl h2.le⟩
      · exact absurd h1.1 (not_lt.2 (not_departs hd ho he))
  · rw [R.idle e h]; exact ⟨Or.inl rfl, le_rfl, Or.inl le_rfl⟩

theorem Round.end_tame (_R : Round σ p q) (hd : ¬ Departure p q) (ho : o = 1 ∨ o = -1) (he : Outer o p e) :
    Tame p e (q e) := by
  intro o' ho' r hr
  have h1 := he.le r
  have h2 := not_departs hd ho he
  rcases ho with rfl | rfl <;> rcases ho' with rfl | rfl <;> linarith

/-- The two ends of a configuration that is not in one column are in two columns. -/
theorem Broad.ends_ne {a b : Fin n} (hb : Broad p) (ha : Outer (-1) p a) (hb' : Outer 1 p b) : p a 0 < p b 0 := by
  obtain ⟨i, j, h⟩ := hb
  linarith [ha.le i, hb'.le j]

theorem outer_opp (hb : Broad p) (ho : o = 1 ∨ o = -1) (he : Outer o p e) (hj : Outer (-o) p j) :
    o * p j 0 < o * p e 0 := by
  rcases ho with rfl | rfl
  · linarith [hb.ends_ne hj he]
  · rw [neg_neg] at hj; linarith [hb.ends_ne he hj]

/-- Every robot is the end `e`, the other end, or no end. -/
theorem kinds (ho : o = 1 ∨ o = -1) (he : Outer o p e) (hj : j ≠ e) :
    Outer (-o) p j ∨ (¬ Outer 1 p j ∧ ¬ Outer (-1) p j) := by
  have h : ¬ Outer o p j := fun h => hj (outer_unique h he)
  by_cases h' : Outer (-o) p j
  · exact Or.inl h'
  · right
    rcases ho with rfl | rfl
    · exact ⟨h, h'⟩
    · rw [neg_neg] at h'; exact ⟨h', h⟩

/-- **A robot comes higher only below a robot that was at least as far out.** -/
theorem Round.lift (R : Round σ p q) (hb : Broad p) (hd : ¬ Departure p q) (ho : o = 1 ∨ o = -1) (he : Outer o p e)
    (hj : j ≠ e) : q j 1 ≤ p j 1 ∨ ∃ c, o * p j 0 ≤ o * p c 0 ∧ q j 1 ≤ p c 1 := by
  rcases kinds ho he hj with h | ⟨h1, h2⟩
  · have ho' : -o = 1 ∨ -o = -1 := by rcases ho with rfl | rfl <;> norm_num
    rcases (R.end_up hb hd ho' h).2.2 with h1 | ⟨c, h1⟩
    · exact Or.inl h1
    · exact Or.inr ⟨c, by linarith [h.le c], h1⟩
  · cases R.mid j h1 h2 with
    | stay h => rw [h]; exact Or.inl le_rfl
    | short _ h _ =>
      refine h.imp id fun h => ?_
      obtain ⟨c, h1, h2⟩ := h o ho
      exact ⟨c, h1.le, h2⟩
    | long a b hl ha hb _ _ h _ =>
      right
      rcases ho with rfl | rfl
      · exact ⟨b, by linarith, by rw [← hl]; exact h.le⟩
      · exact ⟨a, by linarith, h.le⟩

/-- A robot that is not in `longs` moves tamely. -/
theorem Round.tame (R : Round σ p q) (_hb : Broad p) (hd : ¬ Departure p q) (hj : j ∉ longs p q) : Tame p j (q j) := by
  by_cases h1 : Outer 1 p j
  · exact R.end_tame hd (Or.inl rfl) h1
  by_cases h2 : Outer (-1) p j
  · exact R.end_tame hd (Or.inr rfl) h2
  · refine tame_of_near fun r hr => ?_
    by_contra h
    exact hj (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2, r, hr, not_lt.1 h⟩)

/-- A long move ends below a robot that was further out, and further in than this one. -/
theorem Round.long (R : Round σ p q) (ho : o = 1 ∨ o = -1) (hj : j ∈ longs p q) :
    ∃ c, o * p j 0 < o * p c 0 ∧ q j 1 < p c 1 ∧ o * q j 0 < o * p c 0 := by
  obtain ⟨-, h1, h2, r, hr, h3⟩ := Finset.mem_filter.1 hj
  cases R.mid j h1 h2 with
  | stay h =>
    rw [h, sub_self, abs_zero] at h3
    linarith [abs_pos.2 (sub_ne_zero.2 hr)]
  | short h _ _ => exact absurd (h r hr) (not_lt.2 h3)
  | long a b hl ha hb xa xb h _ =>
    rcases ho with rfl | rfl
    · exact ⟨b, by linarith, by rw [← hl]; exact h, by linarith⟩
    · exact ⟨a, by linarith, h, by linarith⟩

/-- A robot in the column of the end `e`, above it, stays or goes inwards. -/
theorem Round.column (R : Round σ p q) (hb : Broad p) (ho : o = 1 ∨ o = -1) (he : Outer o p e) (hj : j ≠ e)
    (h : p j 0 = p e 0) : q j = p j ∨ o * q j 0 < o * p j 0 := by
  have hm : ∀ r, o * p r 0 ≤ o * p j 0 := fun r => by rw [h]; exact he.le r
  rcases kinds ho he hj with h' | ⟨h1, h2⟩
  · have := outer_opp hb ho he h'; rw [h] at this; exact absurd this (lt_irrefl _)
  · cases R.mid j h1 h2 with
    | stay h => exact Or.inl h
    | short _ _ h => exact Or.inr (h o ho hm)
    | long a b _ ha hb _ _ _ _ =>
      rcases ho with rfl | rfl
      · linarith [hm b]
      · linarith [hm a]

/-- After the round every other robot is further in than `e`, or as before in its column. -/
theorem Round.inner (R : Round σ p q) (hb : Broad p) (hd : ¬ Departure p q) (ho : o = 1 ∨ o = -1) (he : Outer o p e)
    (hj : j ≠ e) : o * q j 0 < o * q e 0 ∨ (p j 0 = p e 0 ∧ p e 1 < p j 1 ∧ q j = p j) := by
  have h2 := not_departs hd ho he
  rcases he j hj with h | ⟨h, h1⟩
  · left
    by_cases hl : j ∈ longs p q
    · obtain ⟨c, -, -, h3⟩ := R.long ho hl
      linarith [he.le c]
    · exact (R.tame hb hd hl).order (R.end_tame hd ho he) ho h
  · rcases R.column hb ho he hj h with h3 | h3
    · exact Or.inr ⟨h, h1, h3⟩
    · rw [h] at h3; exact Or.inl (h3.trans_le h2)

/-- **The end stays the end**, unless it goes inside. -/
theorem Round.outer (R : Round σ p q) (hb : Broad p) (hd : ¬ Departure p q) (ho : o = 1 ∨ o = -1) (he : Outer o p e) :
    Outer o q e := by
  intro j hj
  rcases R.inner hb hd ho he hj with h | ⟨h, h1, h2⟩
  · exact Or.inl h
  · rcases (R.end_up hb hd ho he).1 with h3 | h3
    · rw [h2, h3]; exact Or.inr ⟨h, h1⟩
    · rw [h2, h]; exact Or.inl h3

/-- **Only a robot with a long move leaves the front.** -/
theorem Round.front_sub (R : Round σ p q) (hb : Broad p) (hd : ¬ Departure p q) (ho : o = 1 ∨ o = -1) (he : Outer o p e) :
    front o p \ longs p q ⊆ front o q := by
  intro i hi
  obtain ⟨hi, hl⟩ := Finset.mem_sdiff.1 hi
  rw [mem_front he] at hi
  refine (mem_front (R.outer hb hd ho he)).2 fun j hj => ?_
  have hje : j ≠ e := fun h => by rw [h] at hj; exact lt_irrefl _ hj
  have hup := (R.end_up hb hd ho he).2.1
  have ti := R.tame hb hd hl
  by_cases hlj : j ∈ longs p q
  · obtain ⟨c, -, h1, h2⟩ := R.long ho hlj
    exact h2.trans (ti.above ho (hi c (by linarith)))
  · refine (R.tame hb hd hlj).order ti ho ?_
    rcases R.lift hb hd ho he hje with h | ⟨c, h1, h2⟩
    · exact hi j (by linarith)
    · exact h1.trans_lt (hi c (by linarith))

/-- **An active end with somebody above it brings a new robot into its front**, or this robot makes a long move. -/
theorem Round.front_new (R : Round σ p q) (hb : Broad p) (hd : ¬ Departure p q) (ho : o = 1 ∨ o = -1) (he : Outer o p e)
    (hs : e ∈ σ) (hov : Over p e) : ∃ l, l ∉ front o p ∧ (l ∈ front o q ∨ l ∈ longs p q) := by
  obtain ⟨h1, -, h3⟩ := R.climb o e ho hb he hs hov
  have hq := R.outer hb hd ho he
  obtain ⟨j0, hj0⟩ := hov
  obtain ⟨l, hl, hm⟩ := (Finset.univ.filter fun j => p e 1 < p j 1).exists_max_image (fun j => o * p j 0)
    ⟨j0, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj0⟩⟩
  have hl := (Finset.mem_filter.1 hl).2
  replace hm : ∀ k, p e 1 < p k 1 → o * p k 0 ≤ o * p l 0 := fun k hk =>
    hm k (Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩)
  by_cases hc : p l 0 = p e 0
  · refine ⟨e, fun h => ?_, Or.inl ((mem_front hq).2 fun j hj => ?_)⟩
    · have := (mem_front he).1 h l hl
      rw [hc] at this; exact lt_irrefl _ this
    · have hje : j ≠ e := fun h => by rw [h] at hj; exact lt_irrefl _ hj
      rcases R.inner hb hd ho he hje with h | ⟨h, -, h2⟩
      · exact h
      · rw [h2, h]; exact h1
  · refine ⟨l, fun h => lt_irrefl _ ((mem_front he).1 h l hl), ?_⟩
    by_cases hll : l ∈ longs p q
    · exact Or.inr hll
    refine Or.inl ((mem_front hq).2 fun j hj => ?_)
    have hje : j ≠ e := fun h => by rw [h] at hj; exact lt_irrefl _ hj
    have hup := (R.end_up hb hd ho he).2.1
    have tl := R.tame hb hd hll
    -- a robot that was higher than the new place of `e` is strictly further in than `l`
    have key : ∀ c, q e 1 < p c 1 → o * p c 0 < o * p l 0 := fun c hc' => by
      have h4 : p e 1 < p c 1 := by linarith
      refine lt_of_le_of_ne (hm c h4) fun h5 => ?_
      have h6 : p c 0 = p l 0 := by rcases ho with rfl | rfl <;> linarith
      exact absurd (h3 c h4 (by rw [h6]; exact hc) fun k hk => by rw [h5]; exact hm k hk) (not_le.2 hc')
    by_cases hlj : j ∈ longs p q
    · obtain ⟨c, -, h4, h5⟩ := R.long ho hlj
      exact h5.trans (tl.above ho (key c (by linarith)))
    · refine (R.tame hb hd hlj).order tl ho ?_
      rcases R.lift hb hd ho he hje with h | ⟨c, h4, h5⟩
      · exact key j (by linarith)
      · exact h4.trans_lt (key c (by linarith))

theorem Round.front_card (R : Round σ p q) (hb : Broad p) (hd : ¬ Departure p q) (ho : o = 1 ∨ o = -1) (he : Outer o p e) :
    (front o p).card ≤ (front o q).card + (longs p q).card :=
  Finset.card_le_card_sdiff_add_card.trans (Nat.add_le_add_right (Finset.card_le_card (R.front_sub hb hd ho he)) _)

theorem Round.front_card_lt (R : Round σ p q) (hb : Broad p) (hd : ¬ Departure p q) (ho : o = 1 ∨ o = -1)
    (he : Outer o p e) (hs : e ∈ σ) (hov : Over p e) :
    (front o p).card + 1 ≤ (front o q).card + (longs p q).card := by
  obtain ⟨l, h1, h2⟩ := R.front_new hb hd ho he hs hov
  have h3 := R.front_sub hb hd ho he
  have h4 : insert l (front o p) ⊆ front o q ∪ longs p q := by
    intro i hi
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact Finset.mem_union.2 h2
    · by_cases h : i ∈ longs p q
      · exact Finset.mem_union_right _ h
      · exact Finset.mem_union_left _ (h3 (Finset.mem_sdiff.2 ⟨hi, h⟩))
  have h5 := (Finset.card_le_card h4).trans (Finset.card_union_le _ _)
  rwa [Finset.card_insert_of_notMem h1] at h5

/-- What the potential loses in a round, if it should grow by one with a climb. -/
def loss (σ : Set (Fin n)) (p q : Config n) : ℕ := pot p + (if ClimbRound σ p then 1 else 0) - pot q

/-- **In a round in which no end goes inside the potential loses at most two for each long move**, and without a long move it
grows with every climb. -/
theorem Round.loss_le (R : Round σ p q) (hp : Function.Injective p) (hb : Broad p) (hd : ¬ Departure p q) :
    loss σ p q ≤ 2 * (longs p q).card := by
  obtain ⟨i0, -, -⟩ := id hb
  obtain ⟨b, hB⟩ := exists_outer hp i0 (o := 1) (Or.inl rfl)
  obtain ⟨a, hA⟩ := exists_outer hp i0 (o := -1) (Or.inr rfl)
  have h1 := R.front_card hb hd (Or.inl rfl) hB
  have h2 := R.front_card hb hd (Or.inr rfl) hA
  unfold loss pot
  split_ifs with h
  · obtain ⟨o, e, rfl | rfl, he, hs, hov⟩ := h
    · have := R.front_card_lt hb hd (Or.inl rfl) he hs hov; omega
    · have := R.front_card_lt hb hd (Or.inr rfl) he hs hov; omega
  · omega

theorem loss_le_all (σ : Set (Fin n)) (p q : Config n) : loss σ p q ≤ 2 * n + 1 := by
  have := pot_le p
  unfold loss; split_ifs <;> omega

/-- Nobody is above two ends: they are level. -/
theorem level_of_top {a b : Fin n} (hb : Broad p) (hA : Outer (-1) p a) (hB : Outer 1 p b) (h1 : ¬ Over p a)
    (h2 : ¬ Over p b) : Level p := by
  have h3 := hb.ends_ne hA hB
  refine ⟨a, b, ⟨h3, fun i ia ib => ⟨?_, ?_⟩⟩,
    le_antisymm (not_lt.1 fun h => h2 ⟨a, h⟩) (not_lt.1 fun h => h1 ⟨b, h⟩)⟩
  · rcases hA i ia with h | ⟨-, h⟩
    · linarith
    · exact absurd ⟨i, h⟩ h1
  · rcases hB i ib with h | ⟨-, h⟩
    · linarith
    · exact absurd ⟨i, h⟩ h2

/-- **Before the ends are level the robots do not come into one column**, also if an end goes inside. -/
theorem Round.broad (R : Round σ p q) (hp : Function.Injective p) (hb : Broad p) (hL : ¬ Level p) : Broad q := by
  obtain ⟨i0, -, -⟩ := id hb
  obtain ⟨b, hB⟩ := exists_outer hp i0 (o := 1) (Or.inl rfl)
  obtain ⟨a, hA⟩ := exists_outer hp i0 (o := -1) (Or.inr rfl)
  have hab := hb.ends_ne hA hB
  have ovr : ∀ {o e}, (o = 1 ∨ o = -1) → Outer o p e → Over p e → o * p e 0 ≤ o * q e 0 := fun {o e} ho he hov => by
    by_cases h : e ∈ σ
    · exact (R.climb o e ho hb he h hov).1.le
    · rw [R.idle e h]
  have top : ∀ {o e}, (o = 1 ∨ o = -1) → Outer o p e → ¬ Over p e →
      o * p e 0 ≤ o * q e 0 ∨ ∃ c, o * p c 0 < o * q e 0 := fun {o e} ho he hov => by
    rcases R.top o e ho hb he hov with h | ⟨h, -⟩ | ⟨-, c, -, h, -⟩
    · rw [h]; exact Or.inl le_rfl
    · exact Or.inl h.le
    · exact Or.inr ⟨c, h⟩
  refine ⟨a, b, ?_⟩
  by_cases h1 : Over p a <;> by_cases h2 : Over p b
  · linarith [ovr (Or.inr rfl) hA h1, ovr (Or.inl rfl) hB h2]
  · rcases top (Or.inl rfl) hB h2 with h | ⟨c, h⟩
    · linarith [ovr (Or.inr rfl) hA h1]
    · linarith [ovr (Or.inr rfl) hA h1, hA.le c]
  · rcases top (Or.inr rfl) hA h1 with h | ⟨c, h⟩
    · linarith [ovr (Or.inl rfl) hB h2]
    · linarith [ovr (Or.inl rfl) hB h2, hB.le c]
  · exact absurd (level_of_top hb hA hB h1 h2) hL

end Rounds

/-! ## Runs, for every step rule -/

section Runs

variable {n : ℕ} {p : ℕ → Config n} {σ : RoundSchedule (Fin n)} {s u T : ℕ}

theorem broad_from (hp : ∀ t, Function.Injective (p t)) (hR : ∀ t, Round (σ t) (p t) (p (t + 1))) (hb : Broad (p s))
    (hL : ∀ r, s ≤ r → r < u → ¬ Level (p r)) : ∀ r, s ≤ r → r ≤ u → Broad (p r) := by
  intro r h
  induction r, h using Nat.le_induction with
  | base => exact fun _ => hb
  | succ r h ih => exact fun h' => (hR r).broad (hp r) (ih (by omega)) (hL r h (by omega))

/-- **After an epoch the robots are not in one column.** -/
theorem broad_of_epoch (hp : ∀ t, Function.Injective (p t)) (hR : ∀ t, Round (σ t) (p t) (p (t + 1)))
    (hσ : RoundEpoch σ s u) (h2 : ∃ i j : Fin n, i ≠ j) (hL : ∀ r, s ≤ r → r < u → ¬ Level (p r)) : Broad (p u) := by
  suffices h : ∃ r, s ≤ r ∧ r ≤ u ∧ Broad (p r) by
    obtain ⟨r, h1, h3, h4⟩ := h
    exact broad_from hp hR h4 (fun r' h h' => hL r' (h1.trans h) h') u h3 le_rfl
  by_contra hno
  push Not at hno
  obtain ⟨i0, j0, hij⟩ := h2
  obtain ⟨e, he⟩ := exists_outer (hp s) i0 (o := 1) (Or.inl rfl)
  obtain ⟨r1, hs, hu, hr⟩ := hσ.2 e
  obtain ⟨r, ⟨hsr, hr'⟩, hmin⟩ : ∃ r, (s ≤ r ∧ e ∈ σ r) ∧ ∀ k, k < r → ¬ (s ≤ k ∧ e ∈ σ k) :=
    have hex : ∃ r, s ≤ r ∧ e ∈ σ r := ⟨r1, hs, hr⟩
    ⟨Nat.find hex, Nat.find_spec hex, fun k hk => Nat.find_min hex hk⟩
  have hru : r < u := by
    by_contra h; exact hmin r1 (by omega) ⟨hs, hr⟩
  have same : ∀ k, s ≤ k → k ≤ r → p k = p s := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact fun _ => rfl
    | succ k hk ih =>
      intro hkr
      have ih := ih (by omega)
      rw [← ih]
      funext i
      by_cases h : Outer 1 (p k) i
      · have : i = e := outer_unique h (by rw [ih]; exact he)
        exact (hR k).idle i fun h' => hmin k (by omega) ⟨hk, this ▸ h'⟩
      · exact ((hR k).thin (hno k hk (by omega))).1 i h
  have hpr := same r hsr le_rfl
  have hb := hno r hsr hru.le
  obtain ⟨j, hj⟩ : ∃ j, j ≠ e := by
    by_cases h : i0 = e
    · exact ⟨j0, fun h' => hij (h.trans h'.symm)⟩
    · exact ⟨i0, h⟩
  have he' : Outer 1 (p r) e := by rw [hpr]; exact he
  have hcol : p r j 0 = p r e 0 := le_antisymm (not_lt.1 fun h => hb ⟨_, _, h⟩) (not_lt.1 fun h => hb ⟨_, _, h⟩)
  have hov : Over (p r) e := by
    rcases he' j hj with h | ⟨-, h⟩
    · rw [hcol] at h; exact absurd h (lt_irrefl _)
    · exact ⟨j, h⟩
  have h1 := ((hR r).thin hb).2 e he' hr' hov
  have h3 := ((hR r).thin hb).1 j fun h => hj (outer_unique h he')
  refine hno (r + 1) (by omega) hru ?_
  rcases lt_or_gt_of_ne h1 with h | h
  · exact ⟨e, j, by rw [h3, hcol]; exact h⟩
  · exact ⟨j, e, by rw [h3, hcol]; exact h⟩

/-- **In an epoch before level ends an end climbs or an end goes inside.** -/
theorem epoch_climbs (hp : ∀ t, Function.Injective (p t)) (hR : ∀ t, Round (σ t) (p t) (p (t + 1)))
    (hσ : RoundEpoch σ s u) (hb : Broad (p s)) (hL : ∀ r, s ≤ r → r < u → ¬ Level (p r)) :
    ∃ r, s ≤ r ∧ r < u ∧ (ClimbRound (σ r) (p r) ∨ Departure (p r) (p (r + 1))) := by
  by_contra hno
  push Not at hno
  obtain ⟨i0, -, -⟩ := id hb
  obtain ⟨b, hB⟩ := exists_outer (hp s) i0 (o := 1) (Or.inl rfl)
  obtain ⟨a, hA⟩ := exists_outer (hp s) i0 (o := -1) (Or.inr rfl)
  have hbr := broad_from hp hR hb hL
  have stay : ∀ {o e}, (o = 1 ∨ o = -1) → Outer o (p s) e → ∀ r, s ≤ r → r ≤ u → Outer o (p r) e := by
    intro o e ho he r h
    induction r, h using Nat.le_induction with
    | base => exact fun _ => he
    | succ r h ih =>
      exact fun h' => (hR r).outer (hbr r h (by omega)) (hno r h (by omega)).2 ho (ih (by omega))
  have top : ∀ {o e}, (o = 1 ∨ o = -1) → Outer o (p s) e → ∃ r, s ≤ r ∧ r < u ∧ ∀ k, r ≤ k → k ≤ u → ¬ Over (p k) e := by
    intro o e ho he
    obtain ⟨r, h1, h2, h3⟩ := hσ.2 e
    refine ⟨r, h1, h2, fun k h => ?_⟩
    induction k, h using Nat.le_induction with
    | base => exact fun _ hov => (hno r h1 h2).1 ⟨o, e, ho, stay ho he r h1 h2.le, h3, hov⟩
    | succ k h ih =>
      rintro h' ⟨j, hj⟩
      have ih := ih (by omega)
      have hk := stay ho he k (h1.trans h) (by omega)
      have hbk := hbr k (h1.trans h) (by omega)
      have hdk := (hno k (h1.trans h) (by omega)).2
      have h4 := ((hR k).end_up hbk hdk ho hk).2.1
      have hje : j ≠ e := fun h => by rw [h] at hj; exact lt_irrefl _ hj
      rcases (hR k).lift hbk hdk ho hk hje with h5 | ⟨c, -, h5⟩
      · exact ih ⟨j, by linarith⟩
      · exact ih ⟨c, by linarith⟩
  obtain ⟨r1, h1, h2, h3⟩ := top (Or.inr rfl) hA
  obtain ⟨r2, h4, h5, h6⟩ := top (Or.inl rfl) hB
  have hm : max r1 r2 < u := max_lt h2 h5
  have hsm : s ≤ max r1 r2 := h1.trans (le_max_left _ _)
  exact hL _ hsm hm (level_of_top (hbr _ hsm hm.le) (stay (Or.inr rfl) hA _ hsm hm.le) (stay (Or.inl rfl) hB _ hsm hm.le)
    (h3 _ (le_max_left _ _) hm.le) (h6 _ (le_max_right _ _) hm.le))

/-- The rounds from `s` to `T - 1` in which an end goes inside. -/
def departures (p : ℕ → Config n) (s T : ℕ) : Finset ℕ := (Finset.Ico s T).filter fun r => Departure (p r) (p (r + 1))

/-- All losses of the potential from round `s` to round `T - 1`. -/
def losses (σ : RoundSchedule (Fin n)) (p : ℕ → Config n) (s T : ℕ) : ℕ :=
  ∑ r ∈ Finset.Ico s T, loss (σ r) (p r) (p (r + 1))

/-- The climbs are paid by the potential and by its losses. -/
theorem climbs_le (hT : s ≤ T) :
    ((Finset.Ico s T).filter fun r => ClimbRound (σ r) (p r)).card + pot (p s) ≤ pot (p T) + losses σ p s T := by
  rw [Finset.card_filter]
  unfold losses
  induction T, hT using Nat.le_induction with
  | base => simp
  | succ T hT ih =>
    rw [Finset.sum_Ico_succ_top hT, Finset.sum_Ico_succ_top hT]
    have : pot (p T) + (if ClimbRound (σ T) (p T) then 1 else 0) ≤ pot (p (T + 1)) + loss (σ T) (p T) (p (T + 1)) := by
      unfold loss; omega
    omega

/-- **The number of epochs before level ends**: `2 n + 1`, the losses of the potential, and the rounds in which an end goes
inside, both counted from the second epoch on. -/
theorem epochs_le (hp : ∀ t, Function.Injective (p t)) (hR : ∀ t, Round (σ t) (p t) (p (t + 1)))
    (h2 : ∃ i j : Fin n, i ≠ j) {N : ℕ} (hN0 : 0 < N) {t s : ℕ → ℕ} (hE : ∀ i, i < N → RoundEpoch σ (t i) (s i) ∧ s i ≤ t (i + 1))
    (hL : ∀ r, t 0 ≤ r → r < t N → ¬ Level (p r)) :
    N ≤ 2 * n + 1 + losses σ p (t 1) (t N) + (departures p (t 1) (t N)).card := by
  have mono : ∀ i j, i ≤ j → j ≤ N → t i ≤ t j := by
    intro i j h
    induction j, h using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j _ ih => exact fun h' => (ih (by omega)).trans ((hE j (by omega)).1.1.trans (hE j (by omega)).2)
  have key : ∀ i, 1 ≤ i → i < N → ∃ r, t i ≤ r ∧ r < t (i + 1) ∧
      (ClimbRound (σ r) (p r) ∨ Departure (p r) (p (r + 1))) := fun i h1 hi => by
    have hN := mono (i + 1) N hi le_rfl
    have h0 := mono 0 i (by omega) hi.le
    have hs0 := (hE 0 (by omega)).2.trans (mono 1 i h1 hi.le)
    have hsN := mono i N hi.le le_rfl
    have hb0 := broad_of_epoch hp hR (hE 0 (by omega)).1 h2 fun r h h' => hL r h (by omega)
    have hb := broad_from hp hR hb0 (u := t i) (fun r h h' => hL r ((hE 0 (by omega)).1.1.trans h) (by omega)) (t i) hs0 le_rfl
    obtain ⟨r, h3, h4, h5⟩ := epoch_climbs hp hR (hE i hi).1 hb fun r h h' => hL r (h0.trans h) (by
      have := (hE i hi).2; omega)
    exact ⟨r, h3, h4.trans_le (hE i hi).2, h5⟩
  choose! f hf using key
  have hcard : (Finset.Ico 1 N).card ≤ (((Finset.Ico (t 1) (t N)).filter fun r => ClimbRound (σ r) (p r)) ∪
      departures p (t 1) (t N)).card := by
    refine Finset.card_le_card_of_injOn f (fun i hi => ?_) fun i hi j hj hij => ?_
    · obtain ⟨h1, h3⟩ := Finset.mem_Ico.1 hi
      obtain ⟨h4, h5, h6⟩ := hf i h1 h3
      have hm : f i ∈ Finset.Ico (t 1) (t N) :=
        Finset.mem_Ico.2 ⟨(mono 1 i h1 h3.le).trans h4, h5.trans_le (mono (i + 1) N h3 le_rfl)⟩
      exact Finset.mem_coe.2 (Finset.mem_union.2 (h6.imp (fun h => Finset.mem_filter.2 ⟨hm, h⟩) fun h =>
        Finset.mem_filter.2 ⟨hm, h⟩))
    · obtain ⟨h1, h3⟩ := Finset.mem_Ico.1 hi
      obtain ⟨h4, h5⟩ := Finset.mem_Ico.1 hj
      obtain ⟨a1, a2, -⟩ := hf i h1 h3
      obtain ⟨b1, b2, -⟩ := hf j h4 h5
      rcases lt_trichotomy i j with h | h | h
      · have := mono (i + 1) j h h5.le; omega
      · exact h
      · have := mono (j + 1) i h h3.le; omega
  have h3 := hcard.trans (Finset.card_union_le _ _)
  have h4 := climbs_le (σ := σ) (p := p) (mono 1 N hN0 le_rfl)
  have h5 := pot_le (p (t N))
  rw [Nat.card_Ico] at h3
  omega

end Runs

/-! ## The moves of the fifth revision -/

section Moves

variable {n m : ℕ} {q p : Config n} {col : Fin n → Fin m} {i : Fin n} {χ : Choice} {a b z : P} {S : Finset P}

theorem left_low {y : P} (hy : y ∈ S) (h : y 0 = leftEnd S 0) : leftEnd S 1 ≤ y 1 :=
  Distinct.lowOf_le (Finset.mem_filter.2 ⟨hy, h⟩) fun y : P => y 1

theorem right_low {y : P} (hy : y ∈ S) (h : y 0 = rightEnd S 0) : rightEnd S 1 ≤ y 1 :=
  Distinct.lowOf_le (Finset.mem_filter.2 ⟨hy, h⟩) fun y : P => y 1

theorem lower_le (a b : P) (x : ℝ) : lower a b x 1 ≤ a 1 := by
  show a 1 - √(radius a b ^ 2 - (x - midX a b) ^ 2) ≤ a 1
  linarith [Real.sqrt_nonneg (radius a b ^ 2 - (x - midX a b) ^ 2)]

/-- Inside the disc and below the level of the ends a robot is between them. -/
theorem disc_between (hab : a 0 < b 0) (hD : InDisc a b z) (hlt : z 1 < a 1) : a 0 < z 0 ∧ z 0 < b 0 := by
  have hr : radius a b = (b 0 - a 0) / 2 := by unfold radius; rw [abs_of_pos (by linarith)]
  have hsq : 0 < (z 1 - a 1) ^ 2 := by
    have : z 1 - a 1 ≠ 0 := sub_ne_zero.2 hlt.ne
    positivity
  unfold InDisc midX at hD
  rw [hr] at hD
  constructor <;> by_contra h <;> nlinarith [not_lt.1 h]

/-- The way to the next column in sight is not longer than that to the next column. -/
theorem horiz_all (hq : Function.Injective q) (r : Fin n) (hr : q r 0 ≠ q i 0) :
    horiz (q i) ((globalView col q i).image Prod.fst) ≤ |q r 0 - q i 0| := by
  obtain ⟨y, hy, t, t0, t1, e0, -⟩ := ray_vis (col := col) hq (fun e : r = i => hr (by rw [e]))
  have hy0 : y 0 ≠ q i 0 := fun e => by
    rw [e, sub_self] at e0
    exact (mul_ne_zero t0.ne' (sub_ne_zero.2 hr)) e0.symm
  have h3 : horiz (q i) ((globalView col q i).image Prod.fst) ≤ |y 0 - q i 0| := horiz_le hy hy0
  rw [e0, abs_mul, abs_of_pos t0] at h3
  have h4 : t * |q r 0 - q i 0| ≤ 1 * |q r 0 - q i 0| := mul_le_mul_of_nonneg_right t1 (abs_nonneg _)
  linarith

theorem near_all (hq : Function.Injective q) {x : P}
    (hx : |x 0 - q i 0| < horiz (q i) ((globalView col q i).image Prod.fst) / 3) (r : Fin n) (hr : q r 0 ≠ q i 0) :
    |x 0 - q i 0| < |q r 0 - q i 0| / 3 := by
  linarith [horiz_all (col := col) hq r hr]

/-- A short move of a robot strictly between two level robots, to a place not above them. -/
theorem mid_between (hq : Function.Injective q) {a b : Fin n} {x : P} (hl : q a 1 = q b 1) (ha : q a 0 < q i 0)
    (hb : q i 0 < q b 0) (hx : |x 0 - q i 0| < horiz (q i) ((globalView col q i).image Prod.fst) / 3)
    (h1 : x 1 ≤ q a 1) : MidMove q i x := by
  refine .short (near_all hq hx) (Or.inr fun o ho => ?_) fun o ho h => ?_
  · rcases ho with rfl | rfl
    · exact ⟨b, by linarith, by rw [← hl]; exact h1⟩
    · exact ⟨a, by linarith, h1⟩
  · rcases ho with rfl | rfl
    · linarith [h b]
    · linarith [h a]

/-- What the choice takes, by its two numbers. -/
theorem aim5_param (hχ : Chooser χ) (f : ℝ × ℝ → P) : ∃ w, Unit2 w ∧ aim5 χ S z f = f w := ⟨_, hχ.unit _, rfl⟩

/-- **The short move down.** -/
theorem mid_sink (hq : Function.Injective q) (hχ : Chooser χ) {a b : Fin n}
    (hc : ∃ y ∈ (globalView col q i).image Prod.fst, y 0 ≠ q i 0) (ha : q a 0 ≤ q i 0) (hb : q i 0 ≤ q b 0)
    (hlo : ∀ y ∈ (globalView col q i).image Prod.fst, q a 0 ≤ y 0 ∧ y 0 ≤ q b 0) :
    MidMove q i (sinkBy χ (q a) (q b) (q i) ((globalView col q i).image Prod.fst)) := by
  have hown := own_not (col := col) (i := i) hq
  have h1 := (sink_low (a := q a) (b := q b) hχ hc hown).1
  have hh := horiz_pos hc
  set S := (globalView col q i).image Prod.fst
  obtain ⟨w, hw, e⟩ : ∃ w : ℝ, (0 < w ∧ w < 1) ∧
      sinkBy χ (q a) (q b) (q i) S 0 - q i 0 = w * (inward (q a) (q b) (q i) * (horiz (q i) S / 3)) := by
    unfold sinkBy
    obtain ⟨w, hw, e⟩ := aim5_param (S := S) (z := q i) hχ fun w => !₂[q i 0 + w.1 * (inward (q a) (q b) (q i) * (horiz (q i) S / 3)),
      q i 1 - w.2 * (min (near (q i) S) (horiz (q i) S) / 3)]
    refine ⟨w.1, hw.1, ?_⟩
    rw [e]; simp
  have hpos : 0 < w * (horiz (q i) S / 3) := mul_pos hw.1 (by positivity)
  have hlt : w * (horiz (q i) S / 3) < horiz (q i) S / 3 := by nlinarith [hw.2]
  obtain ⟨y, hy, hy0⟩ := hc
  obtain ⟨y1, y2⟩ := hlo y hy
  refine .short (near_all (col := col) hq ?_) (Or.inl h1.le) fun o ho h => ?_
  · rw [e]
    rcases inward_cases (q a) (q b) (q i) with h | h <;> rw [h]
    · rw [one_mul, abs_of_pos hpos]; exact hlt
    · rw [neg_one_mul, mul_neg, abs_neg, abs_of_pos hpos]; exact hlt
  · rcases ho with rfl | rfl
    · have h3 : q b 0 = q i 0 := by linarith [h b]
      have h4 : q a 0 < q i 0 := lt_of_le_of_ne ha fun h5 => hy0 (by linarith)
      have h6 : inward (q a) (q b) (q i) = -1 := by
        unfold inward midX; exact ite_eq_left (by linarith)
      rw [h6] at e; linarith
    · have h3 : q a 0 = q i 0 := by linarith [h a]
      have h4 : q i 0 < q b 0 := lt_of_le_of_ne hb fun h5 => hy0 (by linarith)
      have h6 : inward (q a) (q b) (q i) = 1 := by
        unfold inward midX; exact ite_eq_right (by linarith)
      rw [h6] at e; linarith

/-- The shift of the fifth revision is short. -/
theorem slide5_near (hχ : Chooser χ) (hab : a 0 < b 0) (ha : a ∈ S) (hz : z ∉ S) (hC : OnCirc a b z) (hlt : z 1 < a 1) :
    |slide5By χ a b z S 0 - z 0| < horiz z S / 3 := by
  have h4 := slideStep_pos hab ha hz (circ_between hab hC hlt).1 hlt
  have h5 : slideStep a b z S ≤ horiz z S / 3 := min_le_left _ _
  obtain ⟨w, hw, e⟩ : ∃ w : ℝ, (0 < w ∧ w < 1) ∧ slide5By χ a b z S 0 - z 0 = away a b z * (w * slideStep a b z S) := by
    unfold slide5By
    obtain ⟨w, hw, e⟩ := aim5_param (S := S) (z := z) hχ fun w => lower a b (z 0 + away a b z * w.1 * slideStep a b z S)
    refine ⟨w.1, hw.1, ?_⟩
    rw [e]; simp [lower]; ring
  have hp : 0 < w * slideStep a b z S := mul_pos hw.1 h4
  have hs : |away a b z| = 1 := by rcases away_pm a b z with h | h <;> rw [h] <;> norm_num
  rw [e, abs_mul, hs, one_mul, abs_of_pos hp]
  nlinarith [hw.2]

/-- The way down onto the semicircle is short. -/
theorem down5_near (hχ : Chooser χ) (h : ∃ q ∈ S, q 0 ≠ z 0) (hab : a 0 < b 0) (hD : InDisc a b z) (hC : ¬ OnCirc a b z) :
    |downBy χ a b z S 0 - z 0| < horiz z S / 3 := by
  have h1 := horiz_pos h
  have h2 := gap_pos hab hD hC
  have h3 : 0 < min (horiz z S / 3) (gap a b z) := lt_min (by positivity) h2
  have h4 : min (horiz z S / 3) (gap a b z) ≤ horiz z S / 3 := min_le_left _ _
  obtain ⟨w, hw, e⟩ : ∃ w : ℝ, (0 < w ∧ w < 1) ∧
      downBy χ a b z S 0 - z 0 = inward a b z * (w * min (horiz z S / 3) (gap a b z)) := by
    unfold downBy
    obtain ⟨w, hw, e⟩ := aim5_param (S := S) (z := z) hχ fun w =>
      lower a b (z 0 + w.1 * (inward a b z * min (horiz z S / 3) (gap a b z)))
    refine ⟨w.1, hw.1, ?_⟩
    rw [e]; simp [lower]; ring
  have hs : |inward a b z| = 1 := by rcases inward_cases a b z with h | h <;> rw [h] <;> norm_num
  rw [e, abs_mul, hs, one_mul, abs_of_pos (mul_pos hw.1 h3)]
  nlinarith [hw.2]

/-- **The long move of a robot between two level robots in sight.**  The robot sees only robots of the circle over the two. -/
theorem mid_go (hm : 0 < m) (hq : Function.Injective q) {a b : Fin n} (hl : q a 1 = q b 1) (hab : q a 0 < q b 0)
    (ia : i ≠ a) (ib : i ≠ b) (hC : OnCirc (q a) (q b) (q i)) (hlt : q i 1 < q a 1)
    (hall : AllCirc (q a) (q b) ((globalView col q i).image Prod.fst)) {u : ℝ × ℝ}
    (hu : act3 (chart (viewAt (q a) (q b) (q i) (globalView col q i))) (Apart3 (viewAt (q a) (q b) (q i) (globalView col q i))) =
      .go u) :
    MidMove q i (perform3 (viewAt (q a) (q b) (q i) (globalView col q i)) (q a) (q b) (q i)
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
  · refine .stay ?_
    replace h : u = cp (Num q m a b) (q a) (q b) (q i) := h
    rw [← cp_num (view_num (col := col) hm hq hl hab hC si)] at h
    have hR := (radius_pos' hab).ne'
    have h3 : bend (warp (viewAt (q a) (q b) (q i) (globalView col q i))) u = Program.unit (q a) (q b) (q i) := by
      rw [h]; exact bend_back hm _
    show Program.perform (q a) (q b) (q i) ((globalView col q i).image Prod.fst)
      (.go (bend (warp (viewAt (q a) (q b) (q i) (globalView col q i))) u)) = q i
    rw [h3]
    refine P_ext ?_ ?_
    · simp only [Program.perform, Program.unit]; simp; field_simp; ring
    · simp only [Program.perform, Program.unit]; simp; field_simp; ring
  · obtain ⟨g1, g2, -, -⟩ := go_spec (D := viewAt (q a) (q b) (q i) (globalView col q i)) hm (z := q i)
      ((globalView col q i).image Prod.fst) hab hT
    obtain ⟨x1, x2⟩ := circ_between hab g1 g2
    exact .long a b hl h1 h2 x1 x2 g2 ⟨hC, si⟩

/-- **The moves of a robot that is no end, in its frame.** -/
theorem mid5 (hm : 0 < m) (hq : Function.Injective q) (hχ : Chooser χ)
    (hT : ¬ (LeftTerm (q i) ((globalView col q i).image Prod.fst) ∨ RightTerm (q i) ((globalView col q i).image Prod.fst))) :
    MidMove q i (midRule5By χ (leftEnd ((globalView col q i).image Prod.fst)) (rightEnd ((globalView col q i).image Prod.fst))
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
  have ha0 : q a 0 ≤ q i 0 := (haL y hy).trans y0
  have hb0 : q i 0 ≤ q b 0 := y0'.trans (hbL y' hy')
  have hlo : ∀ y ∈ (globalView col q i).image Prod.fst, q a 0 ≤ y 0 ∧ y 0 ≤ q b 0 := fun y hy => ⟨haL y hy, hbL y hy⟩
  have sink := fun hc => mid_sink (col := col) (i := i) (a := a) (b := b) hq hχ hc ha0 hb0 hlo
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
    · exact .stay rfl
  rw [ite_eq_right c1]
  obtain ⟨hl, hab⟩ := not_not.1 c1
  by_cases c3 : q i 1 = q a 1
  · rw [ite_eq_left c3]; exact sink (hcol hab)
  rw [ite_eq_right c3]
  by_cases c4 : q a 1 < q i 1 ∨ ∃ x, Above (q a) (q b) ((globalView col q i).image Prod.fst) x
  · rw [ite_eq_left c4]; exact .stay rfl
  rw [ite_eq_right c4]
  obtain ⟨c4, c6⟩ := not_or.1 c4
  have hlt : q i 1 < q a 1 := lt_of_le_of_ne (not_lt.1 c4) c3
  by_cases c5 : OnCirc (q a) (q b) (q i)
  · rw [ite_eq_left c5]
    obtain ⟨h1, h2⟩ := circ_between hab c5 hlt
    have hS : MidMove q i (slide5By χ (q a) (q b) (q i) ((globalView col q i).image Prod.fst)) :=
      mid_between hq hl h1 h2 (slide5_near hχ hab haS hown c5 hlt) (lower_le _ _ _)
    unfold circleRule5By
    split_ifs with d1 d2 d3 d4
    · cases h : act3 (chart (viewAt (q a) (q b) (q i) (globalView col q i)))
          (Apart3 (viewAt (q a) (q b) (q i) (globalView col q i))) with
      | stay => exact .stay rfl
      | project =>
        exact mid_between hq hl h1 h2 (slide_short hab haS hbS hown c5 hlt).2.2.1 (lower_le _ _ _)
      | jump r =>
        exact mid_between hq hl h1 h2 (dive_short hm hab (globalView col q i) haS hbS (not_exists.1 c6) c5 hlt h).2.2.1
          (lower_le _ _ _)
      | go u => exact mid_go hm hq hl hab ia ib c5 hlt (long_circ _ hab (not_exists.1 c6) d1 h) h
    · exact hS
    · exact .stay rfl
    · exact hS
    · exact .stay rfl
  · rw [ite_eq_right c5]
    unfold looseRule5By
    by_cases d1 : InDisc (q a) (q b) (q i)
    · rw [ite_eq_right (not_not.2 d1)]
      obtain ⟨h1, h2⟩ := disc_between hab d1 hlt
      split_ifs
      · exact .stay rfl
      · exact sink (hcol hab)
      · exact mid_between hq hl h1 h2 (down5_near hχ (hcol hab) hab d1 c5) (lower_le _ _ _)
    · rw [ite_eq_left d1]; exact .stay rfl

/-! ### The ends -/

/-- The way out of an end is positive if it sees anybody. -/
theorem span_pos (hz : z ∉ S) (hS : S.Nonempty) : 0 < ((insert z S).card : ℝ) * span (insert z S) := by
  obtain ⟨y, hy⟩ := hS
  have h1 := Finset.mem_insert_self z S
  have h2 := Finset.mem_insert_of_mem (b := z) hy
  have hc : 0 < ((insert z S).card : ℝ) := by exact_mod_cast Finset.card_pos.2 ⟨z, h1⟩
  refine mul_pos hc ?_
  have a1 := Distinct.lowOf_le h1 fun q : P => q 0
  have a2 := Distinct.lowOf_le h2 fun q : P => q 0
  have a3 := Distinct.le_highOf h1 fun q : P => q 0
  have a4 := Distinct.le_highOf h2 fun q : P => q 0
  have b1 := Distinct.lowOf_le h1 fun q : P => q 1
  have b2 := Distinct.lowOf_le h2 fun q : P => q 1
  have b3 := Distinct.le_highOf h1 fun q : P => q 1
  have b4 := Distinct.le_highOf h2 fun q : P => q 1
  unfold span
  simp only at a1 a2 a3 a4 b1 b2 b3 b4
  by_contra h
  exact hz ((P_ext (by linarith) (by linarith) : z = y) ▸ hy)

theorem highOf_mem {A : Finset P} (hA : A.Nonempty) (f : P → ℝ) : ∃ y ∈ A, f y = highOf A f := by
  obtain ⟨y, hy, e⟩ := lowOf_mem hA fun y => -f y
  exact ⟨y, hy, by unfold highOf; rw [← e, neg_neg]⟩

/-- The place `x` of an end that goes out, as `farL` and `farR` give it. -/
theorem climbs_of (hq : Function.Injective q) {o : ℝ} {e : Fin n} (he : Outer o q e) {x : P}
    (hov : Over q e) (h0 : o * q e 0 < o * x 0)
    (h1 : x 1 = highOf (insert (q e) ((globalView col q e).image Prod.fst)) fun y => y 1) : Climbs o q e x := by
  have hv : ∀ y ∈ (globalView col q e).image Prod.fst, y 1 ≤ x 1 := fun y hy => by
    rw [h1]; exact Distinct.le_highOf (Finset.mem_insert_of_mem hy) fun y : P => y 1
  have hup : q e 1 < x 1 := by
    obtain ⟨j, hj⟩ := hov
    obtain ⟨y, hy, t, t0, -, -, e1⟩ := ray_vis (col := col) hq (i := e) (r := j) fun h => by rw [h] at hj; exact lt_irrefl _ hj
    have := mul_pos t0 (sub_pos.2 hj)
    linarith [hv y hy]
  refine ⟨h0, ?_, fun j hj hne hout => ?_⟩
  · obtain ⟨y, hy, hy1⟩ := highOf_mem ⟨_, Finset.mem_insert_self (q e) ((globalView col q e).image Prod.fst)⟩ fun y => y 1
    rcases Finset.mem_insert.1 hy with h | h
    · rw [h1, ← hy1, h] at hup; exact absurd hup (lt_irrefl _)
    · obtain ⟨j, -, -, rfl⟩ := mem_vis.1 h
      exact ⟨j, by rw [hy1, ← h1]; exact hup, by rw [h1, ← hy1]⟩
  · have hje : j ≠ e := fun h => by rw [h] at hj; exact lt_irrefl _ hj
    obtain ⟨y, hy, t, t0, t1, e0, e1⟩ := ray_vis (col := col) hq (i := e) hje
    obtain ⟨k, -, -, rfl⟩ := mem_vis.1 hy
    have h2 := hout k (by have := mul_pos t0 (sub_pos.2 hj); linarith)
    have h3 : o * q j 0 < o * q e 0 := (he j hje).resolve_right fun h => hne h.1
    have h4 : o * q k 0 - o * q e 0 = t * (o * q j 0 - o * q e 0) := by linear_combination o * e0
    have h5 : t = 1 := le_antisymm t1 (by nlinarith)
    rw [h5, one_mul] at e1
    linarith [hv _ hy]

/-- **An end that goes inside sees only robots of the circle over itself and the end in sight.** -/
theorem end_go (hm : 0 < m) {o : ℝ} {e a b c : Fin n}
    (hs : (o = -1 ∧ e = a ∧ c = b) ∨ (o = 1 ∧ e = b ∧ c = a)) (hab : q a 0 < q b 0)
    (hL : Leaves3 (q a) (q b) (q e) (globalView col q e) ((globalView col q e).image Prod.fst) o) :
    Departs o q e (perform3 (viewAt (q a) (q b) (q e) (globalView col q e)) (q a) (q b) (q e)
      ((globalView col q e).image Prod.fst) (.go ((chart (viewAt (q a) (q b) (q e) (globalView col q e))).grid o
        (freeIdx (chart (viewAt (q a) (q b) (q e) (globalView col q e))) o)))) := by
  obtain ⟨hl, hC, -, -⟩ := hL
  have ho : o = 1 ∨ o = -1 := hs.symm.imp (fun h => h.1) fun h => h.1
  obtain ⟨ca, cb⟩ := circ_ends (q := q) hl
  obtain ⟨f1, f2, -⟩ := freeIdx_spec (E := chart (viewAt (q a) (q b) (q e) (globalView col q e))) hm o
  obtain ⟨g1, g2, -, -⟩ := go_spec (D := viewAt (q a) (q b) (q e) (globalView col q e)) hm (z := q e)
    ((globalView col q e).image Prod.fst) hab (target_grid hm ho f1 f2.le)
  obtain ⟨x1, x2⟩ := circ_between hab g1 g2
  have si : ∀ j, j ≠ e → SeesOpaque q e j → OnCirc (q a) (q b) (q j) := fun j h1 h2 => by
    by_cases ha : q j = q a
    · rw [ha]; exact ca
    by_cases hb : q j = q b
    · rw [hb]; exact cb
    exact (hC _ (mem_vis.2 ⟨j, h1, h2, rfl⟩) ha hb).2
  have sw : ∀ y : P, OnCirc (q a) (q b) y → OnCirc (q b) (q a) y := fun y h => by
    unfold OnCirc midX radius at h ⊢
    rw [abs_sub_comm, ← hl]; linear_combination h
  have hne : a ≠ b := fun h => by rw [h] at hab; exact lt_irrefl _ hab
  rcases hs with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact ⟨by linarith, c, hne.symm, by linarith, hl.symm, ca, si⟩
  · exact ⟨by linarith, c, hne, by linarith, hl, sw _ cb, fun j h1 h2 => sw _ (si j h1 h2)⟩

/-- **The moves of an end, in its frame.** -/
theorem end5 (hm : 0 < m) (hq : Function.Injective q) {o : ℝ} {e : Fin n}
    (hT : (o = -1 ∧ LeftTerm (q e) ((globalView col q e).image Prod.fst)) ∨
      (o = 1 ∧ RightTerm (q e) ((globalView col q e).image Prod.fst) ∧ ¬ LeftTerm (q e) ((globalView col q e).image Prod.fst)))
    (hS : ((globalView col q e).image Prod.fst).Nonempty) (he : Outer o q e) :
    (Over q e → Climbs o q e (endRule5 (q e) (globalView col q e) ((globalView col q e).image Prod.fst))) ∧
      (¬ Over q e → endRule5 (q e) (globalView col q e) ((globalView col q e).image Prod.fst) = q e ∨
        (o * q e 0 < o * endRule5 (q e) (globalView col q e) ((globalView col q e).image Prod.fst) 0 ∧
          endRule5 (q e) (globalView col q e) ((globalView col q e).image Prod.fst) 1 = q e 1) ∨
        Departs o q e (endRule5 (q e) (globalView col q e) ((globalView col q e).image Prod.fst))) := by
  have hown := own_not (col := col) (i := e) hq
  have hsp := span_pos hown hS
  have hz := Finset.mem_insert_self (q e) ((globalView col q e).image Prod.fst)
  have hL0 : farL (insert (q e) ((globalView col q e).image Prod.fst)) 0 < q e 0 := by
    have := Distinct.lowOf_le hz fun y : P => y 0
    show lowOf _ _ - _ * _ < _
    simp only at this; linarith
  have hR0 : q e 0 < farR (insert (q e) ((globalView col q e).image Prod.fst)) 0 := by
    have := Distinct.le_highOf hz fun y : P => y 0
    show _ < highOf _ _ + _ * _
    simp only at this; linarith
  constructor
  · intro hov
    have hc : ¬ ((∀ y ∈ (globalView col q e).image Prod.fst, y 0 ≠ q e 0) ∧
        ∀ y ∈ (globalView col q e).image Prod.fst, y 1 ≤ q e 1) := by
      rintro ⟨-, h⟩
      obtain ⟨j, hj⟩ := hov
      obtain ⟨y, hy, t, t0, -, -, e1⟩ := ray_vis (col := col) hq (i := e) (r := j) fun h => by
        rw [h] at hj; exact lt_irrefl _ hj
      have := mul_pos t0 (sub_pos.2 hj)
      linarith [h y hy]
    unfold endRule5
    rw [ite_eq_right hc]
    rcases hT with ⟨rfl, h⟩ | ⟨rfl, -, h⟩
    · rw [ite_eq_left h]; exact climbs_of hq he hov (by linarith) rfl
    · rw [ite_eq_right h]; exact climbs_of hq he hov (by linarith) rfl
  · intro hov
    have hle : ∀ y ∈ (globalView col q e).image Prod.fst, y 1 ≤ q e 1 := fun y hy => by
      obtain ⟨j, -, -, rfl⟩ := mem_vis.1 hy
      exact not_lt.1 fun h => hov ⟨j, h⟩
    have hc : (∀ y ∈ (globalView col q e).image Prod.fst, y 0 ≠ q e 0) ∧
        ∀ y ∈ (globalView col q e).image Prod.fst, y 1 ≤ q e 1 := by
      refine ⟨fun y hy h => ?_, hle⟩
      obtain ⟨j, hj, -, rfl⟩ := mem_vis.1 hy
      rcases he j hj with h' | ⟨-, h'⟩
      · rw [h] at h'; exact lt_irrefl _ h'
      · exact hov ⟨j, h'⟩
    have hh : highOf (insert (q e) ((globalView col q e).image Prod.fst)) (fun y => y 1) = q e 1 := by
      obtain ⟨y, hy, hy1⟩ := highOf_mem ⟨_, hz⟩ fun y => y 1
      refine le_antisymm ?_ (Distinct.le_highOf hz fun y : P => y 1)
      rw [← hy1]
      rcases Finset.mem_insert.1 hy with h | h
      · rw [h]
      · exact hle y h
    unfold endRule5
    rw [ite_eq_left hc]
    rcases hT with ⟨rfl, h⟩ | ⟨rfl, hr, h⟩
    · rw [ite_eq_left h]
      by_cases hW : Wide5 (q e) (rightEnd ((globalView col q e).image Prod.fst)) ((globalView col q e).image Prod.fst)
      · rw [ite_eq_left hW]; exact Or.inr (Or.inl ⟨by linarith, hh⟩)
      rw [ite_eq_right hW]
      unfold endDest3
      split_ifs with d
      · obtain ⟨hbS, -⟩ := right_mem hS
        obtain ⟨b, -, -, hb⟩ := mem_vis.1 hbS
        have hab : q e 0 < q b 0 := by
          rw [hb]; rcases h _ hbS with h | ⟨h, -⟩
          · exact h
          · exact absurd h (hc.1 _ hbS)
        rw [← hb] at d ⊢
        exact Or.inr (Or.inr (end_go hm (Or.inl ⟨rfl, rfl, rfl⟩) hab d))
      · exact Or.inl rfl
    · rw [ite_eq_right h]
      by_cases hW : Wide5 (leftEnd ((globalView col q e).image Prod.fst)) (q e) ((globalView col q e).image Prod.fst)
      · rw [ite_eq_left hW]; exact Or.inr (Or.inl ⟨by linarith, hh⟩)
      rw [ite_eq_right hW]
      unfold endDest3
      split_ifs with d
      · obtain ⟨haS, -⟩ := left_mem hS
        obtain ⟨a, -, -, ha⟩ := mem_vis.1 haS
        have hab : q a 0 < q e 0 := by
          rw [ha]; rcases hr _ haS with h | ⟨h, -⟩
          · exact h
          · exact absurd h (hc.1 _ haS)
        rw [← ha] at d ⊢
        exact Or.inr (Or.inr (end_go hm (Or.inr ⟨rfl, rfl, rfl⟩) hab d))
      · exact Or.inl rfl

/-! ### Back to the plane -/

/-- The configuration in the frame with the sign `s`. -/
abbrev fl (s : ℝ) (p : Config n) : Config n := fun j => Program.flip s (p j)

theorem fl_inj {s : ℝ} (hs : s = 1 ∨ s = -1) (hp : Function.Injective p) : Function.Injective (fl s p) :=
  (Distinct.flip_injective hs).comp hp

theorem sg_mul {s o : ℝ} (hs : s = 1 ∨ s = -1) (ho : o = 1 ∨ o = -1) : (o * s = 1 ∨ o * s = -1) ∧ o * s * s = o := by
  rcases hs with rfl | rfl <;> rcases ho with rfl | rfl <;> norm_num

theorem flip_zero' (s : ℝ) (x : P) : Program.flip s x 0 = s * x 0 := Distinct.flip_zero s x

theorem flip_one' (s : ℝ) (x : P) : Program.flip s x 1 = x 1 := by simp [Program.flip]

theorem allOn_flip {i a b : Fin n} (hl : p a 1 = p b 1) (h : AllOn (fl (-1) p) i a b) : AllOn p i b a := by
  refine ⟨(ThreeDistinct.circ_flip hl).1 h.1, fun j h1 h2 => (ThreeDistinct.circ_flip hl).1 (h.2 j h1 ?_)⟩
  exact (sees_flip (Or.inr rfl) p i j).2 h2

theorem fl_one : fl 1 p = p := by
  funext j; exact P_ext (by rw [flip_zero', one_mul]) (flip_one' _ _)

theorem flip_one_eq (x : P) : Program.flip 1 x = x := P_ext (by rw [flip_zero', one_mul]) (flip_one' _ _)

theorem outer_fl {s o : ℝ} (hs : s = 1 ∨ s = -1) {e : Fin n} (h : Outer o p e) : Outer (o * s) (fl s p) e := by
  intro j hj
  have e2 : ∀ x : ℝ, o * s * (s * x) = o * x := fun x => by rcases hs with rfl | rfl <;> ring
  simp only [flip_zero', flip_one', e2]
  exact (h j hj).imp id fun h => ⟨by rw [h.1], h.2⟩

theorem midMove_back {s : ℝ} (hs : s = 1 ∨ s = -1) {x : P} (h : MidMove (fl s p) i x) : MidMove p i (Program.flip s x) := by
  rcases hs with rfl | rfl
  · rw [fl_one] at h; rw [flip_one_eq]; exact h
  cases h with
  | stay h => rw [h]; exact .stay (Program.flip_flip (Or.inr rfl) _)
  | short h1 h2 h3 =>
    simp only [flip_zero', flip_one'] at h1 h2 h3
    refine .short (fun r hr => ?_) ?_ fun o ho h => ?_
    · have := h1 r fun h => hr (by linarith)
      rw [flip_zero']
      rw [show x 0 - -1 * p i 0 = -(-1 * x 0 - p i 0) by ring, abs_neg,
        show -1 * p r 0 - -1 * p i 0 = -(p r 0 - p i 0) by ring, abs_neg] at this
      exact this
    · rw [flip_one']
      refine h2.imp id fun h2 o ho => ?_
      obtain ⟨c, c1, c2⟩ := h2 (-o) (by rcases ho with rfl | rfl <;> norm_num)
      exact ⟨c, by linarith, c2⟩
    · have := h3 (-o) (by rcases ho with rfl | rfl <;> norm_num) fun r => by linarith [h r]
      rw [flip_zero']; linarith
  | long a b hl ha hb xa xb h hA =>
    simp only [flip_zero', flip_one'] at hl ha hb xa xb h
    exact .long b a hl.symm (by linarith) (by linarith) (by rw [flip_zero']; linarith) (by rw [flip_zero']; linarith)
      (by rw [flip_one', ← hl]; exact h) (allOn_flip hl hA)

theorem climbs_back {s o : ℝ} (hs : s = 1 ∨ s = -1) {e : Fin n} {x : P} (h : Climbs (o * s) (fl s p) e x) :
    Climbs o p e (Program.flip s x) := by
  have e2 : ∀ x : ℝ, o * s * (s * x) = o * x := fun x => by rcases hs with rfl | rfl <;> ring
  obtain ⟨h1, h2, h3⟩ := h
  simp only [flip_zero', flip_one', e2] at h1 h2 h3
  refine ⟨by rw [flip_zero', ← mul_assoc]; exact h1, by rw [flip_one']; exact h2, fun j hj hne hk => ?_⟩
  rw [flip_one']
  exact h3 j hj (fun h => hne (by rcases hs with rfl | rfl <;> linarith)) hk

theorem departs_back {s o : ℝ} (hs : s = 1 ∨ s = -1) {e : Fin n} {x : P} (h : Departs (o * s) (fl s p) e x) :
    Departs o p e (Program.flip s x) := by
  rcases hs with rfl | rfl
  · rw [fl_one, mul_one] at h; rw [flip_one_eq]; exact h
  obtain ⟨h1, c, hc, h2, h3, h4⟩ := h
  simp only [flip_zero', flip_one'] at h1 h2 h3
  refine ⟨by rw [flip_zero']; linarith, c, hc, by rw [flip_zero']; linarith, h3, ?_⟩
  have sw : ∀ y : P, OnCirc (p c) (p e) y → OnCirc (p e) (p c) y := fun y h => by
    unfold OnCirc midX radius at h ⊢
    rw [abs_sub_comm, ← h3]; linear_combination h
  have := allOn_flip h3.symm h4
  exact ⟨sw _ this.1, fun j h1 h2 => sw _ (this.2 j h1 h2)⟩

/-- The destination, by the view in the frame with the sign `s`. -/
theorem dest5 {s : ℝ} (hs : s = 1 ∨ s = -1) (i : Fin n) :
    destOf (revisedFive χ) col s p i = Program.flip s (rule5By χ (fl s p i) (globalView col (fl s p) i)) := by
  unfold destOf revisedFive
  rw [view_flip hs]

theorem term_iff (hq : Function.Injective q) {e : Fin n} :
    (LeftTerm (q e) ((globalView col q e).image Prod.fst) ↔ Outer (-1) q e) ∧
      (RightTerm (q e) ((globalView col q e).image Prod.fst) ↔ Outer 1 q e) := by
  have hsi := sight (col := col) (i := e) hq
  refine ⟨⟨fun h j hj => ?_, fun h y hy => ?_⟩, ⟨fun h j hj => ?_, fun h y hy => ?_⟩⟩
  · rcases Distinct.leftTerm_all hsi h _ ⟨j, hj, rfl⟩ with h | ⟨h, h'⟩
    · exact Or.inl (by linarith)
    · exact Or.inr ⟨h, lt_of_le_of_ne h' fun h2 => hj (hq (P_ext h h2.symm))⟩
  · obtain ⟨j, hj, -, rfl⟩ := mem_vis.1 hy
    exact (h j hj).imp (fun h => by linarith) fun h => ⟨h.1, h.2.le⟩
  · rcases Distinct.rightTerm_all hsi h _ ⟨j, hj, rfl⟩ with h | ⟨h, h'⟩
    · exact Or.inl (by linarith)
    · exact Or.inr ⟨h, lt_of_le_of_ne h' fun h2 => hj (hq (P_ext h h2.symm))⟩
  · obtain ⟨j, hj, -, rfl⟩ := mem_vis.1 hy
    exact (h j hj).imp (fun h => by linarith) fun h => ⟨h.1, h.2.le⟩

/-- **A round of the fifth revision is a `Round`**, for every choice, whoever is hidden. -/
theorem round5 (hχ : Chooser χ) (hp : Function.Injective p) {σ : Set (Fin n)} {s : Fin n → ℝ}
    (hs : ∀ i, s i = 1 ∨ s i = -1) : Round σ p (step5 χ n m col σ s p) := by
  have st : ∀ i, i ∈ σ → step5 χ n m col σ s p i =
      Program.flip (s i) (rule5By χ (fl (s i) p i) (globalView col (fl (s i) p) i)) := fun i h => by
    rw [← dest5 (hs i)]; exact ite_eq_left h
  have id' : ∀ i, i ∉ σ → step5 χ n m col σ s p i = p i := fun i h => ite_eq_right h
  have hq := fun i => fl_inj (hs i) hp
  have back : ∀ {o i}, Outer o (fl (s i) p) i → Outer (o * s i) p i := fun {o i} h => by
    have := outer_fl (hs i) h
    have e : fl (s i) (fl (s i) p) = p := by funext j; exact Program.flip_flip (hs i) _
    rwa [e] at this
  have mid : ∀ i, ¬ Outer 1 p i → ¬ Outer (-1) p i → MidMove p i (step5 χ n m col σ s p i) := fun i h1 h2 => by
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
      exact midMove_back (hs i) (mid5 (col i).pos (hq i) hχ hT)
    · exact .stay (id' i h)
  -- the end `e` of the side `o`, as its frame shows it
  have view : ∀ {o e}, (o = 1 ∨ o = -1) → Broad p → Outer o p e →
      ((o * s e = -1 ∧ LeftTerm (fl (s e) p e) ((globalView col (fl (s e) p) e).image Prod.fst)) ∨
        (o * s e = 1 ∧ RightTerm (fl (s e) p e) ((globalView col (fl (s e) p) e).image Prod.fst) ∧
          ¬ LeftTerm (fl (s e) p e) ((globalView col (fl (s e) p) e).image Prod.fst))) := fun {o e} ho hb he => by
    have h := outer_fl (hs e) he
    rcases (sg_mul (hs e) ho).1 with h1 | h1
    · rw [h1] at h
      refine Or.inr ⟨h1, (term_iff (hq e)).2.2 h, fun h' => ?_⟩
      have h2 := (term_iff (hq e)).1.1 h'
      obtain ⟨i, j, hij⟩ := hb
      have a1 := h.le i; have a2 := h.le j; have a3 := h2.le i; have a4 := h2.le j
      simp only [flip_zero'] at a1 a2 a3 a4
      rcases hs e with e' | e' <;> rw [e'] at a1 a2 a3 a4 <;> linarith
    · rw [h1] at h
      exact Or.inl ⟨h1, (term_iff (hq e)).1.2 h⟩
  have ne : ∀ {e : Fin n}, (∃ j, j ≠ e) → ((globalView col (fl (s e) p) e).image Prod.fst).Nonempty := fun {e} h => by
    obtain ⟨j, hj⟩ := h
    obtain ⟨y, hy, -⟩ := ray_vis (col := col) (hq e) hj
    exact ⟨y, hy⟩
  have other : Broad p → ∀ e : Fin n, ∃ j, j ≠ e := fun ⟨i, j, h⟩ e => by
    by_cases h' : i = e
    · exact ⟨j, fun h2 => by rw [h', h2] at h; exact lt_irrefl _ h⟩
    · exact ⟨i, h'⟩
  have ovr : ∀ {e : Fin n}, Over (fl (s e) p) e ↔ Over p e := fun {e} => by unfold Over; simp only [flip_one']
  have rl : ∀ {o e}, ((o * s e = -1 ∧ LeftTerm (fl (s e) p e) ((globalView col (fl (s e) p) e).image Prod.fst)) ∨
        (o * s e = 1 ∧ RightTerm (fl (s e) p e) ((globalView col (fl (s e) p) e).image Prod.fst) ∧
          ¬ LeftTerm (fl (s e) p e) ((globalView col (fl (s e) p) e).image Prod.fst))) →
      rule5By χ (fl (s e) p e) (globalView col (fl (s e) p) e) =
        endRule5 (fl (s e) p e) (globalView col (fl (s e) p) e) ((globalView col (fl (s e) p) e).image Prod.fst) :=
    fun {o e} h => by
      unfold rule5By
      exact ite_eq_left (h.imp (fun h => h.2) fun h => h.2.1)
  refine ⟨id', mid, fun o e ho hb he hσ hov => ?_, fun o e ho hb he hov => ?_, fun hb => ⟨fun i hi => ?_, fun e he hσ hov => ?_⟩⟩
  · have hv := view ho hb he
    rw [st e hσ, rl hv]
    exact climbs_back (hs e) ((end5 (col e).pos (hq e) hv (ne (other hb e)) (outer_fl (hs e) he)).1 (ovr.2 hov))
  · by_cases hσ : e ∈ σ
    · have hv := view ho hb he
      rw [st e hσ, rl hv]
      rcases (end5 (col e).pos (hq e) hv (ne (other hb e)) (outer_fl (hs e) he)).2 fun h => hov (ovr.1 h) with
        h | ⟨h, h'⟩ | h
      · left; rw [h]; exact Program.flip_flip (hs e) _
      · right; left
        rw [flip_zero', flip_one', h', flip_one']
        refine ⟨?_, rfl⟩
        rw [flip_zero', ← mul_assoc, (sg_mul (hs e) ho).2] at h
        rw [← mul_assoc]; exact h
      · exact Or.inr (Or.inr (departs_back (hs e) h))
    · exact Or.inl (id' e hσ)
  · -- in one column nobody but the lowest robot moves
    have hcol : ∀ j k, p j 0 = p k 0 := fun j k =>
      le_antisymm (not_lt.1 fun h => hb ⟨_, _, h⟩) (not_lt.1 fun h => hb ⟨_, _, h⟩)
    have hi' : ¬ Outer (-1) p i := fun h => hi fun j hj => (h j hj).imp (fun h => by rw [hcol j i] at h; exact absurd h (lt_irrefl _)) id
    cases mid i hi hi' with
    | stay h => exact h
    | short _ _ h =>
      have h1 := h 1 (Or.inl rfl) fun r => by rw [hcol r i]
      have h2 := h (-1) (Or.inr rfl) fun r => by rw [hcol r i]
      linarith
    | long a b _ ha _ _ _ _ _ => rw [hcol a i] at ha; exact absurd ha (lt_irrefl _)
  · have hcol : ∀ j k, p j 0 = p k 0 := fun j k =>
      le_antisymm (not_lt.1 fun h => hb ⟨_, _, h⟩) (not_lt.1 fun h => hb ⟨_, _, h⟩)
    have he' : Outer (-s e) p e := fun j hj => Or.inr ((he j hj).resolve_left fun h => by
      rw [hcol j e] at h; exact lt_irrefl _ h)
    have e1 : -s e * s e = -1 := by rcases hs e with h | h <;> rw [h] <;> norm_num
    have h := outer_fl (hs e) he'
    have hv : (-s e * s e = -1 ∧ LeftTerm (fl (s e) p e) ((globalView col (fl (s e) p) e).image Prod.fst)) ∨
        (-s e * s e = 1 ∧ RightTerm (fl (s e) p e) ((globalView col (fl (s e) p) e).image Prod.fst) ∧
          ¬ LeftTerm (fl (s e) p e) ((globalView col (fl (s e) p) e).image Prod.fst)) :=
      Or.inl ⟨e1, (term_iff (hq e)).1.2 (by rw [e1] at h; exact h)⟩
    have hne : ∃ j, j ≠ e := by
      obtain ⟨j, hj⟩ := hov
      exact ⟨j, fun h => by rw [h] at hj; exact lt_irrefl _ hj⟩
    have hc := climbs_back (hs e) ((end5 (col e).pos (hq e) hv (ne hne) h).1 (ovr.2 hov))
    rw [st e hσ, rl hv]
    intro h'
    have := hc.1
    rw [h'] at this; exact lt_irrefl _ this

end Moves

/-! ## Runs of the fifth revision -/

section Fifth

variable {n m : ℕ} {col : Fin n → Fin m} {σ : RoundSchedule (Fin n)} {p : ℕ → Config n} {χ : Choice}

/-- Every round of a run of the fifth revision is a `Round`. -/
theorem run_rounds (hχ : Chooser χ) (hr : Run (step5 χ) col σ p) (t : ℕ) : Round (σ t) (p t) (p (t + 1)) := by
  obtain ⟨s, hs, e⟩ := hr.step t
  rw [e]; exact round5 hχ (hr.inj t) hs

/-- **Who makes a long move sees a complete false semicircle**: it is strictly between two robots of one level, and all that it
sees is on the circle over them.  Before level ends the two are not the two ends. -/
theorem long_sees {q q' : Config n} {τ : Set (Fin n)} (R : Round τ q q') {i : Fin n} (hi : i ∈ longs q q') (hL : ¬ Level q) :
    ∃ a b, q a 1 = q b 1 ∧ q a 0 < q i 0 ∧ q i 0 < q b 0 ∧ AllOn q i a b ∧ ¬ Ends q a b := by
  obtain ⟨-, h1, h2, r, hr, h3⟩ := Finset.mem_filter.1 hi
  cases R.mid i h1 h2 with
  | stay h => rw [h, sub_self, abs_zero] at h3; linarith [abs_pos.2 (sub_ne_zero.2 hr)]
  | short h _ _ => exact absurd (h r hr) (not_lt.2 h3)
  | long a b hl ha hb _ _ _ hA => exact ⟨a, b, hl, ha, hb, hA, fun h => hL ⟨a, b, h, hl⟩⟩

/-- **An end that goes inside is on the highest level and sees a complete false semicircle.** -/
theorem departure_sees {q q' : Config n} {τ : Set (Fin n)} (R : Round τ q q') (hb : Broad q) (h : Departure q q')
    (hL : ¬ Level q) : ∃ e c, c ≠ e ∧ ¬ Over q e ∧ q c 1 = q e 1 ∧ AllOn q e e c ∧ ¬ Ends q e c ∧ ¬ Ends q c e := by
  obtain ⟨o, e, ho, he, h1⟩ := h
  have hs : e ∈ τ := by by_contra h; rw [R.idle e h] at h1; exact lt_irrefl _ h1
  have hov : ¬ Over q e := fun h => lt_asymm h1 (R.climb o e ho hb he hs h).1
  rcases R.top o e ho hb he hov with h | ⟨h, -⟩ | ⟨-, c, hc, -, h3, h4⟩
  · rw [h] at h1; exact absurd h1 (lt_irrefl _)
  · exact absurd h1 (lt_asymm h)
  · exact ⟨e, c, hc, hov, h3, h4, fun h => hL ⟨e, c, h, h3.symm⟩, fun h => hL ⟨c, e, h, h3⟩⟩

theorem two_robots (hr : Run (step5 χ) col σ p) (e : Fin n) : ∃ i j : Fin n, i ≠ j := by
  obtain ⟨j, hj, -⟩ := hr.twice e
  exact ⟨j, e, hj⟩

/-- **The number of epochs before level ends**, for every choice: at most `2 n + 1`, the losses of the potential, and the
rounds in which an end goes inside.  Every epoch counts, also one in which no end moves. -/
theorem epochs5_le (hχ : Chooser χ) (hr : Run (step5 χ) col σ p) (e : Fin n) {N : ℕ} (hN : 0 < N) {t s : ℕ → ℕ}
    (hE : ∀ i, i < N → RoundEpoch σ (t i) (s i) ∧ s i ≤ t (i + 1)) (hL : ∀ r, t 0 ≤ r → r < t N → ¬ Level (p r)) :
    N ≤ 2 * n + 1 + losses σ p (t 1) (t N) + (departures p (t 1) (t N)).card :=
  epochs_le hr.inj (run_rounds hχ hr) (two_robots hr e) hN hE hL

/-- **Without a complete false semicircle the ends are level after `2 n + 1` epochs**: if no robot makes a long move and no end
goes inside, there are at most `2 n + 1` epochs before level ends.  So the lifts by short moves cost nothing. -/
theorem quiet_epochs (hχ : Chooser χ) (hr : Run (step5 χ) col σ p) (e : Fin n) {N : ℕ} {t s : ℕ → ℕ}
    (hE : ∀ i, i < N → RoundEpoch σ (t i) (s i) ∧ s i ≤ t (i + 1)) (hL : ∀ r, t 0 ≤ r → r < t N → ¬ Level (p r))
    (hl : ∀ r, t 0 ≤ r → r < t N → longs (p r) (p (r + 1)) = ∅) (hd : ∀ r, t 0 ≤ r → r < t N → ¬ Departure (p r) (p (r + 1))) :
    N ≤ 2 * n + 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact Nat.zero_le _
  have hR := run_rounds hχ hr
  have h1N : t 1 ≤ t N := by
    have : ∀ j, 1 ≤ j → j ≤ N → t 1 ≤ t j := by
      intro j h
      induction j, h using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ j _ ih => exact fun h' => (ih (by omega)).trans ((hE j (by omega)).1.1.trans (hE j (by omega)).2)
    exact this N hN le_rfl
  obtain ⟨hE0, hs0⟩ : RoundEpoch σ (t 0) (s 0) ∧ s 0 ≤ t 1 := hE 0 hN
  have h01 := hE0.1.trans hs0
  have hb0 := broad_of_epoch hr.inj hR hE0 (two_robots hr e) fun r h h' => hL r h (by omega)
  have hb := broad_from hr.inj hR hb0 (u := t N) fun r h h' => hL r (hE0.1.trans h) h'
  have hloss : losses σ p (t 1) (t N) = 0 := Finset.sum_eq_zero fun r h => by
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 h
    have := (hR r).loss_le (hr.inj r) (hb r (hs0.trans h1) h2.le) (hd r (h01.trans h1) h2)
    rw [hl r (h01.trans h1) h2] at this
    simpa using this
  have hdep : departures p (t 1) (t N) = ∅ := Finset.filter_eq_empty_iff.2 fun r h => by
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 h
    exact hd r (h01.trans h1) h2
  have := epochs5_le hχ hr e hN hE hL
  rw [hloss, hdep, Finset.card_empty] at this
  exact this

end Fifth

/-! ## What is left of `Lifts5` -/

section Left

/-- **What is left**: before level ends the losses of the potential and the rounds in which an end goes inside are together at
most `k n`.  By `Round.loss_le`, `long_sees` and `departure_sees` only robots that see a complete false semicircle cause
them.  NOT PROVED, and not refuted. -/
def Losses5 (k : ℕ) : Prop := ∀ χ, Chooser χ → ∀ (n m : ℕ) (col : Fin n → Fin m) (σ : RoundSchedule (Fin n))
  (p : ℕ → Config n), Run (step5 χ) col σ p → ∀ t T, t ≤ T → (∀ r, t ≤ r → r < T → ¬ Level (p r)) →
    losses σ p t T + (departures p t T).card ≤ k * n

/-- **The reduction**: a linear bound on the losses gives the linear bound on the epochs, `Lifts5`. -/
theorem lifts5_of_losses {k : ℕ} (h : Losses5 k) : Lifts5 (k + 3) := by
  intro χ hχ n m col σ p hr N t s _ hE hL
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact Nat.zero_le _
  obtain ⟨-, -, r, -, -, e, -⟩ := hE 0 hN
  have mono : ∀ j, 1 ≤ j → j ≤ N → t 1 ≤ t j := by
    intro j h
    induction j, h using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j _ ih => exact fun h' => (ih (by omega)).trans ((hE j (by omega)).1.1.trans (hE j (by omega)).2.1)
  have h01 : t 0 ≤ t 1 := (hE 0 hN).1.1.trans (hE 0 hN).2.1
  have h1 := epochs5_le hχ hr e hN (fun i hi => ⟨(hE i hi).1, (hE i hi).2.1⟩) hL
  have h2 := h χ hχ n m col σ p hr (t 1) (t N) (mono N hN le_rfl) fun r h => hL r (h01.trans h)
  have h3 : 0 < n := e.pos
  rw [add_mul]; omega

end Left

end

end MobilityMatters.Survey.Separation.Opaque.FiveLifts
