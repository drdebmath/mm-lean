module

public import MobilityMatters.Survey.Separation.Async.SevenOddFresh

/-!
# Seventh revision, odd teams, two colours: a wrong call together with last signals, harmless pending moves, and what is left of `LooseLeft`

`SevenOddFresh.loose_iff` leaves for two colours the statement `LooseLeft`: runs after an entry that are never in the state `Called`.  This file ends such runs from more states, among them states with **two or more
pending robots**, and reduces `LooseLeft` to the runs that never reach one of them (`LooseTwo`).  `LooseLeft` itself stays open.

**Results.**

* `mates`: the leader has the first rank and is on the middle column above its row; the followers of the last rank rest on the lowest row.  **Any number** of followers of the first rank can be pending, each with any
  target from `v - 11/4` up to its place: wrong calls, last signals, or both, also **several** targets more than `1/4` below (`MateCalls`).  Over or at rest within `8 + 6 (n (⌊5 / (4 ρ)⌋ + 4) + 1)` epochs, `ρ = δ / α`.
* `signals`: the leader has the last rank and is at home or answers a complete last signal; **one** follower `a` of the first rank has any target between the lowest row and its place, and **any nearest followers of the
  leader's colour** are pending by last signals, at most `1/4` below their row (`CallSignals`).  Over or at rest within `SevenOddEqual.time n ρ` epochs.  All teams: `n ≥ 7`, `n = 5`, one or more followers of the leader's colour.
* `calm`, `leader_rests`, `right_call`, `leader_alone`: at a place of a service the harmless pending moves end within **six** epochs, for any number of colours.
* `two_or_rest`: in every epoch there is a time at which all robots rest or two robots are pending.  So a kind of `Left` with one pending robot does not last for an epoch.
* `left_iff`: `LooseLeft` holds if and only if `LooseTwo` does.

Sources: [Flocchini2025Separation], Theorem 2, pp. 186-189, for the claim that all robots separate; pp. 187-188 for the signals and the final phase.  The program is our seventh revision (`RevisedSeven`), not the program of the
paper.  The states and the numbers of epochs are ours and are not in the paper.

## Why

The invariants of the earlier files allow more pending moves than their first theorems use.  Here they are started directly from places and targets, without a service before.

* Leader of the first rank: if some target is more than `1/4` below its row, the state is `SevenOddExact.Ws` for this follower, whatever the others do; else it is `SevenOddFresh.Sh` (`MateCalls.start`).
* Leader of the last rank: the followers that signal are the nearest ones of its colour, and these are just those that `SevenOddMate.St0` does not fix.  For a single follower of its colour the state is `SevenOddShort.Ep`, for five robots
  with two such followers equally far out `SevenOddEqual.Ma` (`CallSignals.st0`, `ep`, `ma`).  `duo_run` is the second half of the proof of `SevenOddEqual.pending`, stated from any time; that theorem starts from a service, so it could not be used.
* Harmless moves: the state `SevenOddHeld.In`, which was used only from a dropped row, also holds at a place of a service (`in_of_srv`, `in_of_ray`).

**Two wrong calls under a leader of the last rank are not covered, and cannot be without the entry**: `SevenOddLast.endless` is an endless sequence of literal events from such a planted
state (not an admitted run).  For a leader of the first rank `mates` covers them, once the followers of the last rank rest on the lowest row.

## Status

`Run` is: `0 < δ`, admitted run, odd `n ≥ 5`, two colours or more, a frame at `s`, `l` leads.  `Fix` is: odd `n ≥ 5`, two colours or more, no colour occurs once, a frame, `l` leads.

| statement | status | hypotheses |
|---|---|---|
| `MateCalls.ws` | PROVED | `MateCalls`; other targets `y'` with the same leader and last rank, first rank between `v - 11/4` and `v - 3/2`, `d` of the first rank with its target below `v - 7/4` |
| `MateCalls.start` | PROVED | `MateCalls`, `Fix` |
| `CallSignals.ht`, `.fixed`, `.l0`, `.lead`, `.st0`, `.ep`, `.ma` | PROVED | `CallSignals`; `Fix` for the last four; the abscissae `u` for `fixed`, `st0`, `ep`, `ma`; `Crew0` and `One` for `ep`; `Duo` for `ma` |
| `in_of_srv` | PROVED | `Fix`, the places of a service under `v`, the leader rests, every follower rests, or has a target between `v - 1/10` and its place, or a target between its row and its place with the leader on its right signal point; `A`: followers that rest or are of the last kind |
| `in_of_ray` | PROVED | `Fix`, every follower rests on `v` or on its row; place and target of the leader on one ray of `v`, to the signal point of `q`; if it is on this point, it stays or `q` is on its row; if it is on the middle column, a follower is on `v` |
| `going_of` | PROVED | `Run`, at least three followers `A` not all of one colour, not over or at rest near `v` up to `T` |
| `calm` | PROVED | `Run`, `A` as before, the state `In`, six epochs |
| `leader_rests` | PROVED | `Run`, `A` as before, those of `in_of_srv`, six epochs |
| `right_call` | PROVED | `Run`, the places of a service, only `a ≠ l` pending, the leader on the signal point for the right rank of `a`, target of `a` between its row and its place, six epochs |
| `leader_alone` | PROVED | `Run`, those of `in_of_ray`, six epochs |
| `two_or_rest` | PROVED | `0 < δ`, admitted run, `n ≥ 5`, two colours or more, a frame at `s`, one epoch |
| `mates` | PROVED | `Run`, `MateCalls` (exactly two colours), `8 + 6 (n cap + 1)` epochs |
| `duo_run` | PROVED | `Going`, `Duo`, `Ma`, `P1` with a first target at least `v - 5/2`, not over or at rest near any height up to `T`, `2 (24 Nn + 1)` epochs |
| `signals` | PROVED | `Run`, `CallSignals` (exactly two colours), `SevenOddEqual.time n (δ / α)` epochs |
| `closed` | PROVED | `Run`, exactly two colours, `Closed`, `SevenOddEqual.time n (δ / α)` epochs |
| `left_iff` | PROVED | none |
| `any_of_two_at` | PROVED (CONDITIONAL: `LooseTwoAt` for the one team; hub task 7612) | `0 < δ`, odd `n ≥ 5`, exactly two colours |
| `separates_of_two` | PROVED (CONDITIONAL: `LooseTwo`, `SevenOddFresh.LooseMany`) | |
| `LooseTwo` | STATED ONLY | |
| `SevenOddFresh.LooseLeft`, `SevenOddExact.LooseAny`, `SevenOddHeld.LooseEnds` | OPEN | |

## What is left

`LooseTwo` speaks of runs after an entry that are never `Closed`.  States that are not `Closed` in general, by hand:

* the leader of the last rank, and two followers of the first rank with old targets (the kind of `SevenOddLast.endless`);
* the leader at no place of a service, except as in `MateCalls`, `CallSignals` and `In`; nothing here bounds how long this kind lasts;
* two pending robots before all followers have come to their rows, one of them with a wrong call;
* one pending follower with a target above its place, or between its row and `v - 1/10` while the leader is not on its signal point;
* only the leader pending, with a target that is not on the ray of its service and not as in `In`;
* all robots at rest, but not near one height.  After an entry this is not excluded here, since no bound on the heights is proved for such runs.

Limits.  "All robots rest" is said of one moment.  Nothing here says that a run after an entry reaches `MateCalls` or `CallSignals`.  Two colours only, except where the table says otherwise.  Even teams are not treated.
There was no new search: the tables in `SevenOddFresh` are the evidence for which states occur.

Import closure: 128 library modules.
-/
@[expose] public section

namespace MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven

open MobilityMatters.Common
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Separation
open MobilityMatters.Assemble.Plane.SeparationAsync
open MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.Separation.AsyncModel

noncomputable section

open scoped Classical

namespace SevenOddLeft

open SevenSpan (Look plc tgt)
open SevenSpanOdd (Out Srv)
open SevenSpanMid (rr row_eq rr_one Gd Mv)
open SevenOddHeld (Fix Dn Cu Three3 In)
open SevenOddExact (Go Ws)
open SevenOddMate (Fd Crew Crew0 St0)
open SevenOddSingle (One Tp Ray)
open SevenOddShort (Ep Ok cap)
open SevenOddEqual (Duo Ma P1 Nn Wt)
open SevenOddFresh (Sh tilt tilt_ne tilt_self Bp two_or cast_two)

/-! ## The two states with signalling followers -/

section states

variable {n m : ℕ} {x y y' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i j l a c d h q : Fin n} {u : Fin n → ℝ} {v t t' : ℝ}
  {A : Fin n → Prop}

/-- **The leader has the first rank, and any followers of the first rank are pending**, each with any target not above its place and not more than `1/4` below the lowest row: wrong
calls, last signals, or both.  The followers of the last rank rest on the lowest row.  The leader is on the middle column above its row, with a target between its row and its height. -/
structure MateCalls (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (v : ℝ) : Prop where
  k2 : (palette col).card = 2
  rl : rr col l = 1
  lo : ∀ j, j ≠ l → rr col j = 2 → y j = x j ∧ (x j).2 = v - 5 / 2
  hi : ∀ j, j ≠ l → rr col j = 1 → v - 11 / 4 ≤ (y j).2 ∧ (y j).2 ≤ (x j).2 ∧ (x j).2 ≤ v - 3 / 2
  l0 : (x l).1 = 0
  lx : v - 3 / 2 < (x l).2 ∧ (x l).2 ≤ v
  ly : v - 3 / 2 ≤ (y l).2 ∧ (y l).2 ≤ (x l).2

/-- **The leader has the last rank, one follower `a` of the first rank can have a wrong call, and any nearest followers of the leader's colour signal.**  The target of `a` is anywhere
between the lowest row and its place; a signalling follower is at most `1/4` below its row, and so is its target.  All others rest on their rows.  The leader is at home, with a target at the
same height or on a ray on the side of `a`; or it answers a complete last signal, on the middle column. -/
structure CallSignals (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (v : ℝ) (a : Fin n) : Prop where
  k2 : (palette col).card = 2
  al : a ≠ l
  ra : rr col a = 1
  rl : rr col l = 2
  ya : v - 5 / 2 ≤ (y a).2 ∧ (y a).2 ≤ (x a).2 ∧ (x a).2 ≤ v - 3 / 2
  fo : ∀ j, j ≠ l → j ≠ a → (y j = x j ∧ (x j).2 = v - rr col j - 1 / 2) ∨
    (rr col j = 2 ∧ (∀ i, i ≠ l → rr col i = 2 → |(x j).1| ≤ |(x i).1|) ∧ v - 11 / 4 ≤ (y j).2 ∧ (y j).2 ≤ (x j).2 ∧ (x j).2 ≤ v - 5 / 2)
  ld : (x l = (0, v) ∧ ((y l).2 = v ∨ ∃ q, q ≠ l ∧ 0 ≤ (signalFor col x 0 v q).1 * (x a).1 ∧ ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ y l = onWay 0 v (signalFor col x 0 v q) t)) ∨
    ((x l).1 = 0 ∧ (y l).1 = 0 ∧ v - 5 / 2 ≤ (y l).2 ∧ (y l).2 ≤ (x l).2 ∧ (x l).2 ≤ v ∧ ∃ h, h ≠ l ∧ rr col h = 2 ∧ (x h).2 = v - 11 / 4 ∧ y h = x h)

namespace MateCalls

variable (I : MateCalls col x y l v)
include I

/-- The state `Ws` for a follower `d` of the first rank with a target more than `1/4` below its row, also with other targets of the first rank. -/
theorem ws (hl : y' l = y l) (h2 : ∀ j, j ≠ l → rr col j = 2 → y' j = y j)
    (h1 : ∀ j, j ≠ l → rr col j = 1 → v - 11 / 4 ≤ (y' j).2 ∧ (y' j).2 ≤ v - 3 / 2) (hd : d ≠ l) (rd : rr col d = 1) (h : (y' d).2 < v - 7 / 4) :
    Ws col x y' l v d := by
  have hk := cast_two I.k2
  obtain ⟨x1, x2⟩ := I.lx
  obtain ⟨y1, y2⟩ := I.ly
  refine ⟨hd, by rw [rd, I.k2], by rw [I.rl, I.k2]; norm_num, fun j j1 j2 => ?_, fun j hj => ?_, fun j hj => ?_, by rw [hk]; linarith, by rw [hk]; constructor <;> linarith,
    by rw [hk, hl]; constructor <;> linarith, fun _ => .inl (by rw [hk, hl]; constructor <;> linarith), .inl (.inr ⟨I.l0, .inr (by rw [hl]; exact y2)⟩)⟩
  · rw [I.k2] at j2
    obtain ⟨g1, g2⟩ := I.lo j j1 j2
    rw [h2 j j1 j2, hk]; exact ⟨g1, by linarith⟩
  · rw [hk]
    rcases two_or I.k2 j with g | g
    · obtain ⟨g1, g2, g3⟩ := I.hi j hj g
      rw [g]; push_cast; constructor <;> linarith
    · rw [(I.lo j hj g).2, g]; push_cast; constructor <;> linarith
  · rw [hk]
    rcases two_or I.k2 j with g | g
    · obtain ⟨g1, g2⟩ := h1 j hj g
      rw [g]; push_cast; constructor <;> linarith
    · obtain ⟨g1, g2⟩ := I.lo j hj g
      rw [h2 j hj g, g1, g2, g]; push_cast; constructor <;> linarith

/-- **The invariants of `SevenOddExact` or `SevenOddFresh` hold.** -/
theorem start (C : Fix col x y e l) : (∃ d, Ws col x y l v d) ∨ ∃ a, Sh col x y l v a ∧ ¬ Bp x l v := by
  by_cases hd : ∃ d, d ≠ l ∧ rr col d = 1 ∧ (y d).2 < v - 7 / 4
  · obtain ⟨d, h1, h2, h3⟩ := hd
    exact .inl ⟨d, I.ws rfl (fun _ _ _ => rfl) (fun j j1 j2 => ⟨(I.hi j j1 j2).1, (I.hi j j1 j2).2.1.trans (I.hi j j1 j2).2.2⟩) h1 h2 h3⟩
  push Not at hd
  obtain ⟨a, al, ha⟩ : ∃ a, a ≠ l ∧ rr col a = 1 := by
    obtain ⟨a, a1, a2⟩ := C.tw l
    exact ⟨a, a1, by rw [← I.rl]; unfold rr; rw [a2]⟩
  refine .inr ⟨a, ⟨I.k2, I.ws (tilt_ne al.symm) (fun j _ j2 => tilt_ne fun h => by rw [h, ha] at j2; omega) (fun j j1 j2 => ?_) al ha ?_, fun j j1 j2 => ?_⟩, fun h => ?_⟩
  · by_cases h : j = a
    · rw [h, tilt_self]; simp only; constructor <;> linarith
    · rw [tilt_ne h]; exact ⟨(I.hi j j1 j2).1, (I.hi j j1 j2).2.1.trans (I.hi j j1 j2).2.2⟩
  · rw [tilt_self]; simp only; linarith
  · obtain ⟨g1, g2, g3⟩ := I.hi j j1 j2
    have := hd j j1 j2
    exact ⟨⟨by linarith, g3⟩, this, by linarith⟩
  · have := I.lx.1
    rw [h] at this; exact lt_irrefl _ this

end MateCalls

namespace CallSignals

variable (I : CallSignals col x y l v a) (C : Fix col x y e l)
include I

/-- The heights of the followers. -/
theorem ht (hj : j ≠ l) : v - 11 / 4 ≤ (y j).2 ∧ (y j).2 ≤ (x j).2 ∧ (x j).2 ≤ v - rr col j - 1 / 2 := by
  by_cases h : j = a
  · obtain ⟨h1, h2, h3⟩ := I.ya
    rw [h, I.ra]; push_cast; exact ⟨by linarith, h2, by linarith⟩
  rcases I.fo j hj h with ⟨h1, h2⟩ | ⟨h1, -, h2, h3, h4⟩
  · rw [h1, h2]
    rcases two_or I.k2 j with g | g <;> rw [g] <;> push_cast <;> refine ⟨by linarith, le_rfl, le_rfl⟩
  · rw [h1]; push_cast; exact ⟨h2, h3, by linarith⟩

/-- A fixed follower rests on its row. -/
theorem fixed (hu : ∀ j, j ≠ l → (x j).1 = u j) (hj : Fd col u l a j) : y j = x j ∧ (x j).2 = v - rr col j - 1 / 2 := by
  obtain ⟨j1, j2, h⟩ := hj
  refine (I.fo j j1 j2).resolve_right fun ⟨g1, g2, _⟩ => ?_
  rcases h with h | ⟨i, i1, i2, i3⟩
  · omega
  · have := g2 i i1 i2
    rw [hu j j1, hu i i1] at this
    exact absurd i3 (not_lt.2 this)

theorem l0 : (x l).1 = 0 := by
  rcases I.ld with ⟨h, -⟩ | ⟨h, -⟩
  · rw [h]
  · exact h

include C

/-- Where the leader is. -/
theorem lead : (v - 5 / 2 ≤ (y l).2 ∧ (y l).2 ≤ (x l).2 ∧ (x l).2 ≤ v) ∧
    ((y l).1 = 0 ∨ (v - 1 / 3 ≤ (x l).2 ∧ v - 1 / 3 ≤ (y l).2)) := by
  rcases I.ld with ⟨h, h' | ⟨q, hq, -, t, t0, t1, ht⟩⟩ | ⟨-, h1, h2, h3, h4, -⟩
  · rw [h, h']; simp only; exact ⟨⟨by linarith, le_rfl, le_rfl⟩, .inr ⟨by linarith, by linarith⟩⟩
  · obtain ⟨-, r1, r2, -⟩ := C.ray hq t0 t1 ht
    rw [h]; simp only; exact ⟨⟨by linarith, r2, le_rfl⟩, .inr ⟨by linarith, r1⟩⟩
  · exact ⟨⟨h2, h3, h4⟩, .inl h1⟩

theorem st0 (hu : ∀ j, j ≠ l → (x j).1 = u j) : St0 col x y u l v a a := by
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := I.lead C
  have h0 := I.l0
  refine ⟨hu, fun j hj _ => I.fixed hu hj, fun j hj => ⟨(I.ht hj).1.trans (I.ht hj).2.1, (I.ht hj).2.2⟩, fun j hj => ⟨(I.ht hj).1, (I.ht hj).2.1.trans (I.ht hj).2.2⟩,
    ⟨by linarith, h3⟩, ⟨by linarith, by linarith⟩, fun h _ => ?_, fun _ => .inl h2, fun j hj h => absurd (I.ht hj).2.1 (not_le.2 h), .inl ⟨rfl, .inl (.inr ⟨h0, .inr h2⟩)⟩⟩
  exact .inl (h4.resolve_left fun h' => h.elim (fun g => g h0) fun g => g h')

/-- **A single follower `h` of the leader's colour.** -/
theorem ep (K : Crew0 col u l a) (O : One col l h) (hu : ∀ j, j ≠ l → (x j).1 = u j) : Ep col x y u l v a h := by
  obtain ⟨⟨-, -, -⟩, h4⟩ := I.lead C
  refine ⟨.inl fun p hp => ?_, .inr (.inr ⟨I.ya.2.1, ?_⟩), ?_⟩
  · obtain ⟨g1, g2⟩ := I.fixed hu hp
    rw [(O.fd K hp).1] at g2
    exact ⟨g1, by linarith⟩
  · rcases I.ld with ⟨h1, h' | ⟨q, hq, -, t, t0, t1, ht⟩⟩ | ⟨h0, h1, -, -, -, h', g1, g2, g3, g4⟩
    · exact .inr (.inr (.inl ⟨by rw [h1], h'⟩))
    · exact .inl ⟨q, hq, 0, t, le_rfl, zero_le_one, t0, t1, by rw [h1]; unfold onWay; simp, ht⟩
    · obtain rfl := O.one h' g1 g2
      exact .inr (.inr (.inr (.inr (.inr (.inr ⟨h0, h1, g3, g4⟩)))))
  · rcases I.ld with ⟨h1, h' | ⟨q, hq, -, t, t0, t1, ht⟩⟩ | ⟨h0, h1, -, -, -, h', g1, g2, g3, g4⟩
    · exact .inl (by rw [h1, h']; simp only; constructor <;> linarith)
    · have := (C.ray hq t0 t1 ht).2.1
      exact .inl (by rw [h1]; simp only; constructor <;> linarith)
    · obtain rfl := O.one h' g1 g2
      exact .inr (.inr (.inr (.inl ⟨h0, h1, ⟨g3, g4⟩, I.ya.2.1⟩)))

/-- **Five robots, the two followers of the leader's colour equally far out.** -/
theorem ma (D : Duo col u l a c) (hu : ∀ j, j ≠ l → (x j).1 = u j) : Ma col x y u l v a c ∧ P1 col x y u l v a (y a).2 := by
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := I.lead C
  have h0 := I.l0
  obtain ⟨a1, a2, a3⟩ := I.ya
  obtain ⟨c1, c2⟩ := I.fixed hu (j := c) ⟨D.cl, D.ca, .inl D.rc⟩
  rw [D.rc] at c2; push_cast at c2
  refine ⟨⟨⟨hu, fun j hj => ?_, fun j hj => ?_, fun j hj j2 => ?_, ⟨by linarith, h3⟩, ⟨by linarith, by linarith⟩, fun h _ => ?_, fun _ => .inl h2,
    fun j hj h => absurd (I.ht hj).2.1 (not_le.2 h), .inl (.inr ⟨h0, .inr h2⟩)⟩, by linarith, c1, .inr (.inl ⟨a3, a2.trans a3⟩)⟩,
    ⟨a3, a2.trans a3⟩, .inl le_rfl, fun _ _ => ?_⟩
  · obtain ⟨g1, g2, g3⟩ := I.ht hj
    have := rr_one col j
    constructor <;> linarith
  · obtain ⟨g1, g2, g3⟩ := I.ht hj
    have := rr_one col j
    constructor <;> linarith
  · obtain ⟨g1, g2, g3⟩ := I.ht hj
    rw [j2] at g3; push_cast at g3
    constructor <;> linarith
  · exact .inl (h4.resolve_left fun h' => h.elim (fun g => g h0) fun g => g h')
  · rcases I.ld with ⟨k1, k2⟩ | ⟨-, -, -, -, -, h, g1, g2, g3, -⟩
    swap
    · exact .inl ⟨h, g1, g2, g3⟩
    have k3 : (x l).2 = v := by rw [k1]
    refine .inr (.inr ?_)
    rcases k2 with k2 | ⟨q, hq, hs, t, t0, t1, ht⟩
    · exact ⟨⟨by linarith, by linarith⟩, .inr (.inl ⟨k3, k2⟩)⟩
    refine ⟨⟨by linarith, (C.ray hq t0 t1 ht).2.1⟩, .inr (.inr ⟨⟨by rw [h0, mul_zero], fun _ => k3⟩, ?_, fun h => ?_⟩)⟩
    · have k4 : 0 < SevenOddEqual.ax n u a * (x a).1 := by
        unfold SevenOddEqual.ax
        rw [← hu a I.al]
        exact SevenSpanMid.sig_side C.ho (C.onc I.al) (C.fol I.al) le_rfl one_le_two 0
      have e1 : (y l).1 = t * (signalFor col x 0 v q).1 := by rw [ht]; unfold onWay; simp only; ring
      have k5 : 0 ≤ SevenOddEqual.ax n u a * (signalFor col x 0 v q).1 := by
        by_contra hlt
        have k6 : (x a).1 ≠ 0 := fun h => by rw [h, mul_zero] at k4; exact lt_irrefl _ k4
        have k7 := mul_neg_of_neg_of_pos (not_le.1 hlt) (sq_pos_of_ne_zero k6)
        have k8 := mul_nonneg k4.le hs
        nlinarith
      rw [e1]; have := mul_nonneg t0 k5; linarith
    · obtain ⟨-, -, -, c4, -⟩ := C.facts (p := signalFor col x 0 v q) (Ξ := v) hq (rk_pos (mem_palette col q)) (rk_le _ _) rfl
      have e1 : (y l).1 = t * (signalFor col x 0 v q).1 := by rw [ht]; unfold onWay; simp only; ring
      rw [h] at e1
      rw [ht, (mul_eq_zero.1 e1.symm).resolve_right c4]; unfold onWay; simp

end CallSignals

/-! ## The states with harmless pending moves -/

/-- **The leader rests at a place of a service under `v`**, and each follower rests, or has a target at most `1/10` below `v` (rule W), or obeys the call that the leader shows for its right
rank.  `A` is a set of followers of the first or third kind.  This is the state `In` of `SevenOddHeld`. -/
theorem in_of_srv (C : Fix col x y e l) (hS : Srv col x l v) (hyl : y l = x l)
    (hF : ∀ j, j ≠ l → y j = x j ∨ (v - 1 / 10 ≤ (y j).2 ∧ (y j).2 ≤ (x j).2) ∨
      (x l = signalFor col x 0 v j ∧ rowOf col v j ≤ (y j).2 ∧ (y j).2 ≤ (x j).2))
    (hA : ∀ a, A a → a ≠ l ∧ (y a = x a ∨ (x l = signalFor col x 0 v a ∧ rowOf col v a ≤ (y a).2))) : In col x y l v A := by
  obtain ⟨q, hq, ⟨t, t0, t1, ht⟩, -, hall⟩ := hS
  obtain ⟨-, r1, r2, r3⟩ := C.ray hq t0 t1 ht
  have hle : ∀ j, (rr col j : ℝ) ≤ (palette col).card := fun j => by exact_mod_cast rk_le _ _
  have k0 : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
  have rng : ∀ j, j ≠ l → rowOf col v j ≤ (x j).2 ∧ (x j).2 ≤ v := fun j hj => by
    have hrw := row_eq col v j
    have := rr_one col j
    rcases hall j hj with h | h | ⟨h, h', -⟩
    · rw [h]; exact ⟨by linarith, le_rfl⟩
    · rw [h]; exact ⟨le_rfl, by linarith⟩
    · exact ⟨h.le, h'.le⟩
  have cu : ∀ {j}, x l = signalFor col x 0 v j → rowOf col v j ≤ (y j).2 → Cu col x y l v j := fun {j} h h' =>
    ⟨hyl, _, rk_pos (mem_palette col j), rk_le _ _, h, h'⟩
  refine ⟨⟨fun j hj => ?_, ⟨by linarith, r2⟩, by rw [hyl]; exact ⟨by linarith, r2⟩, by rw [hyl]; exact mul_self_nonneg _, by rw [hyl]; exact id,
    fun _ => .inl (by rw [hyl]; linarith)⟩, fun j hj => ?_, fun j hj => ?_, fun _ _ => by rw [hyl]; exact ⟨r1, r1⟩, ?_, fun _ => .inl hyl⟩
  · obtain ⟨g1, g2⟩ := rng j hj
    have hrw := row_eq col v j
    rcases hF j hj with h | ⟨h, h'⟩ | ⟨-, h, h'⟩
    · rw [h]; exact ⟨by linarith [hle j], le_rfl, g2⟩
    · exact ⟨by linarith, h', g2⟩
    · exact ⟨by linarith [hle j], h', g2⟩
  · rcases hF j hj with h | ⟨h, -⟩ | ⟨h, h', -⟩
    · rcases hall j hj with g | g | ⟨g, -, g'⟩
      · left; rw [h, g]; linarith
      · exact .inr (.inl ⟨h, g⟩)
      · exact .inr (.inr (cu g' (by rw [h]; exact g.le)))
    · exact .inl h
    · exact .inr (.inr (cu h h'))
  · obtain ⟨j1, h | ⟨h, h'⟩⟩ := hA j hj
    · rcases hall j j1 with g | g | ⟨g, -, g'⟩
      · exact .inl ⟨h, .inl g⟩
      · exact .inl ⟨h, .inr g⟩
      · exact .inr (cu g' (by rw [h]; exact g.le))
    · exact .inr (cu h h')
  · by_cases h0 : (x l).1 = 0
    · exact .inr (.inr ⟨h0, .inr (by rw [hyl])⟩)
    · exact .inl ⟨h0, by rw [hyl]; exact Out.self h0⟩

/-- **Only the leader is pending, on the ray of its service**: all followers rest on `v` or on their rows, the leader is on the ray from `(0, v)` to the signal point of `q` with a target on this
ray, it does not leave the signal point before `q` is on its row, and it is not at home with all followers on their rows. -/
theorem in_of_ray (C : Fix col x y e l) (hF : ∀ j, j ≠ l → y j = x j ∧ Gd col x v j) (hq : q ≠ l) (t0 : 0 ≤ t) (t1 : t ≤ 1) (t0' : 0 ≤ t') (t1' : t' ≤ 1)
    (hx : x l = onWay 0 v (signalFor col x 0 v q) t) (hy : y l = onWay 0 v (signalFor col x 0 v q) t') (h1 : t = 1 → t' = 1 ∨ (x q).2 = rowOf col v q)
    (h0 : (x l).1 = 0 → ∃ f, f ≠ l ∧ (x f).2 = v) : In col x y l v fun j => j ≠ l := by
  obtain ⟨-, r1, r2, r3⟩ := C.ray hq t0 t1 hx
  obtain ⟨-, s1, s2, s3⟩ := C.ray hq t0' t1' hy
  have hle : ∀ j, (rr col j : ℝ) ≤ (palette col).card := fun j => by exact_mod_cast rk_le _ _
  have k0 : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
  have e1 : (x l).1 = t * (signalFor col x 0 v q).1 := by rw [hx]; unfold onWay; simp only; ring
  have e2 : (y l).1 = t' * (signalFor col x 0 v q).1 := by rw [hy]; unfold onWay; simp only; ring
  refine ⟨⟨fun j hj => ?_, ⟨by linarith, r2⟩, ⟨by linarith, s2⟩, ?_, fun h => by linarith, fun _ => .inl (by linarith)⟩, fun j hj => ?_, fun j hj => .inl (hF j hj),
    fun _ _ => ⟨r1, s1⟩, .inr (.inl ⟨q, hq, t, t', t0, t1, t0', t1', hx, hy, fun h => (h1 h).imp_right fun h => ⟨(hF q hq).1, h⟩⟩), fun h => .inr ?_⟩
  · obtain ⟨g1, g2⟩ := hF j hj
    have hrw := row_eq col v j
    have := rr_one col j
    rw [g1]
    rcases g2 with g | g <;> rw [g]
    · exact ⟨by linarith, le_rfl, le_rfl⟩
    · exact ⟨by linarith [hle j], le_rfl, by linarith⟩
  · rw [e1, e2]
    have := mul_nonneg (mul_nonneg t0 t0') (sq_nonneg (signalFor col x 0 v q).1)
    nlinarith
  · obtain ⟨g1, g | g⟩ := hF j hj
    · left; rw [g1, g]; linarith
    · exact .inr (.inl ⟨g1, g⟩)
  · obtain ⟨f, f1, f2⟩ := h0 h
    exact ⟨f, f1, by rw [(hF f f1).1, f2]; linarith⟩

end states

/-! ## Runs -/

section runs

open SevenQuiet (looks_in)
open SevenReturns (Stay)
open SevenOddHeld (event look_turn Going InAt)
open SevenOddEnter (Soon NearRow Held Entry Rests rests_of_units near_of_close)
open SevenOddPending (crew_all)
open SevenOddExact (WsAt ws_short)
open SevenOddShort (St0At done ep_run)
open SevenOddFresh (ShAt goes_of sh_short called called_or_left LooseLeft LooseMany)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c ρ v : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {u : Fin w.1.n → ℝ}
  {l i j a b : Fin w.1.n} {s T t t₁ : ℕ} {A : Fin w.1.n → Prop}

/-- A run that is not over and never at rest near the level `v`. -/
theorem going_of (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (hl : Leads (plc r α c s) 0 l) (hA : Three3 w.1.col l A) (hno : ¬ Soon r α c (v * α) s T) :
    ∃ e, Going r α c v e l A s T := by
  obtain ⟨hα, e, he⟩ := id hFr
  have hst : Stay r α c e s := ⟨hα, he⟩
  have st : ∀ t ≥ s, Stay r α c e t := SevenReturns.stay_run hr hn h2 hst
  refine ⟨e, hδ, hr, hn, ho, h2, st, hl, hA, fun t t1 t2 B => ?_⟩
  have hN : NearRow r α (v * α) t := near_of_close hα B.close
  refine ⟨fun h => hno ⟨t, t1, t2, .inr (rests_of_units (c := c) ho hα h), hN⟩, fun h => hno ⟨t, t1, t2, .inl (.inr (.inl ?_)), hN⟩⟩
  exact B.settled ⟨ho, hn, h2, w.2.2.2, fun j => ((st t t1).2 j).1, fun j => ((st t t1).2 j).2, SevenReturns.lead_same hn hst (st t t1) hl⟩ h

/-- **From a state `In`, any number of colours, the start is over or all robots rest within six epochs.** -/
theorem calm (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (hl : Leads (plc r α c s) 0 l) (hA : Three3 w.1.col l A) (I : InAt r α c v l A s)
    (hE : r.EpochsBetween 6 s T) : Soon r α c (v * α) s T := by
  by_contra hno
  obtain ⟨e, G⟩ := going_of hδ hr ho hn h2 hFr hl hA hno
  exact G.short I hE

/-- **The leader rests at a place of a service, and every pending follower has a target of rule W or obeys the right call**: over or at rest within six epochs, any number of colours.  `A` is a
set of at least three followers, not all of one colour, that rest or obey. -/
theorem leader_rests (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (hl : Leads (plc r α c s) 0 l) (hS : Srv w.1.col (plc r α c s) l v) (hyl : tgt r α c s l = plc r α c s l)
    (hF : ∀ j, j ≠ l → tgt r α c s j = plc r α c s j ∨ (v - 1 / 10 ≤ (tgt r α c s j).2 ∧ (tgt r α c s j).2 ≤ (plc r α c s j).2) ∨
      (plc r α c s l = signalFor w.1.col (plc r α c s) 0 v j ∧ rowOf w.1.col v j ≤ (tgt r α c s j).2 ∧ (tgt r α c s j).2 ≤ (plc r α c s j).2))
    (hA : Three3 w.1.col l A)
    (hA' : ∀ a, A a → tgt r α c s a = plc r α c s a ∨ (plc r α c s l = signalFor w.1.col (plc r α c s) 0 v a ∧ rowOf w.1.col v a ≤ (tgt r α c s a).2))
    (hE : r.EpochsBetween 6 s T) : Soon r α c (v * α) s T := by
  obtain ⟨-, e, he⟩ := id hFr
  exact calm hδ hr ho hn h2 hFr hl hA (in_of_srv ⟨ho, hn, h2, w.2.2.2, fun j => (he j).1, fun j => (he j).2, hl⟩ hS hyl hF fun a ha => ⟨hA.foll a ha, hA' a ha⟩) hE

/-- **One pending follower that obeys the right call**: over or at rest within six epochs. -/
theorem right_call (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (hl : Leads (plc r α c s) 0 l) (hS : Srv w.1.col (plc r α c s) l v) (hal : a ≠ l)
    (hrest : ∀ j, j ≠ a → tgt r α c s j = plc r α c s j) (hs : plc r α c s l = signalFor w.1.col (plc r α c s) 0 v a)
    (hw : rowOf w.1.col v a ≤ (tgt r α c s a).2 ∧ (tgt r α c s a).2 ≤ (plc r α c s a).2) (hE : r.EpochsBetween 6 s T) : Soon r α c (v * α) s T := by
  refine leader_rests hδ hr ho hn h2 hFr hl hS (hrest l hal.symm) (fun j _ => ?_) (crew_all hn h2 w.2.2.2 l) (fun j _ => ?_) hE
  · by_cases h : j = a
    · rw [h]; exact .inr (.inr ⟨hs, hw⟩)
    · exact .inl (hrest j h)
  · by_cases h : j = a
    · rw [h]; exact .inr ⟨hs, hw.1⟩
    · exact .inl (hrest j h)

/-- **Only the leader is pending, on the ray of its service**, see `in_of_ray`: over or at rest within six epochs, any number of colours. -/
theorem leader_alone {q : Fin w.1.n} {p p' : ℝ} (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (hl : Leads (plc r α c s) 0 l) (hF : ∀ j, j ≠ l → tgt r α c s j = plc r α c s j ∧ Gd w.1.col (plc r α c s) v j)
    (hq : q ≠ l) (p0 : 0 ≤ p) (p1 : p ≤ 1) (p0' : 0 ≤ p') (p1' : p' ≤ 1) (hx : plc r α c s l = onWay 0 v (signalFor w.1.col (plc r α c s) 0 v q) p)
    (hy : tgt r α c s l = onWay 0 v (signalFor w.1.col (plc r α c s) 0 v q) p') (h1 : p = 1 → p' = 1 ∨ (plc r α c s q).2 = rowOf w.1.col v q)
    (h0 : (plc r α c s l).1 = 0 → ∃ f, f ≠ l ∧ (plc r α c s f).2 = v) (hE : r.EpochsBetween 6 s T) : Soon r α c (v * α) s T := by
  obtain ⟨-, e, he⟩ := id hFr
  exact calm hδ hr ho hn h2 hFr hl (crew_all hn h2 w.2.2.2 l)
    (in_of_ray ⟨ho, hn, h2, w.2.2.2, fun j => (he j).1, fun j => (he j).2, hl⟩ hF hq p0 p1 p0' p1' hx hy h1 h0) hE

/-- **In every epoch all robots rest at one time, or two robots are pending at one time.**  So no kind of `Left` with one pending robot lasts for an epoch. -/
theorem two_or_rest (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (hE : r.EpochsBetween 1 s T) :
    ∃ t, s ≤ t ∧ t ≤ T ∧ (tgt r α c t = plc r α c t ∨ ∃ i j, i ≠ j ∧ tgt r α c t i ≠ plc r α c t i ∧ tgt r α c t j ≠ plc r α c t j) := by
  by_contra hno
  push Not at hno
  have hsT := epochs_le hE
  obtain ⟨hα, e, he⟩ := id hFr
  have st : ∀ t ≥ s, Stay r α c e t := SevenReturns.stay_run hr hn h2 ⟨hα, he⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (hno s le_rfl hsT).1
  have key : ∀ t, s ≤ t → t ≤ T → tgt r α c t i ≠ plc r α c t i := fun t t1 => by
    induction t, t1 using Nat.le_induction with
    | base => exact fun _ => hi
    | succ t t1 ih =>
      intro t2 hrest
      have hp := ih (by omega)
      have oth : ∀ j, j ≠ i → tgt r α c t j = plc r α c t j := fun j hj => (hno t t1 (by omega)).2 i j hj.symm hp
      rcases event hδ hr hn h2 (st t t1) with ⟨h1, h3⟩ | ⟨j, h1, h3, h4, -⟩
      · refine (hno (t + 1) (by omega) t2).1 (funext fun j => ?_)
        by_cases hj : j = i
        · rw [hj]; exact hrest
        · rw [h1, h3.fix (oth j hj), oth j hj]
      · have hji : i ≠ j := fun h => hp (by rw [h]; exact h1)
        rw [h3, h4 i hji] at hrest
        exact hp hrest
  obtain ⟨t, t1, t2, h⟩ := looks_in hE i
  exact key t t1 t2.le (look_turn hδ hr hn h2 (st t t1) h).1

/-- **Any number of pending followers of the leader's colour, two colours, the leader of the first rank** (`MateCalls`): over or at rest within `8 + 6 (n cap + 1)` epochs. -/
theorem mates (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (hl : Leads (plc r α c s) 0 l) (I : MateCalls w.1.col (plc r α c s) (tgt r α c s) l v)
    (hE : r.EpochsBetween (8 + 6 * (w.1.n * cap (δ / α) + 1)) s T) : Soon r α c (v * α) s T := by
  by_contra hno
  obtain ⟨e, G⟩ := going_of hδ hr ho hn h2 hFr hl (crew_all hn h2 w.2.2.2 l) hno
  have hα := hFr.1
  have hk := cast_two I.k2
  have hv : v ≤ v ∧ v ≤ v + 1 / 4 := ⟨le_rfl, by linarith⟩
  have goW : ∀ p, s ≤ p → p ≤ T → ∀ d, WsAt r α c v l d p →
      tgt r α c p ≠ plc r α c p ∧ ¬ ∃ h, WaitAt w.1.n (Finset.univ.image (plc r α c p)) h := fun p p1 p2 d W => by
    refine goes_of ho hα I.k2 hv hno p1 p2 (fun i => ?_) (W.settled (G.fix p1))
    by_cases hi : i = l
    · have h1 := W.xl
      have h3 := W.yl
      rw [hk] at h1 h3
      rw [hi]; exact ⟨⟨by linarith [h1.1], h1.2⟩, by linarith [h3.1], h3.2⟩
    · have h1 := W.fx i hi
      have h3 := W.fy i hi
      have := rr_one w.1.col i
      rw [hk] at h1 h3
      exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, by linarith [h3.1], by linarith [h3.2]⟩
  rcases I.start (G.fix le_rfl) with ⟨d, W⟩ | ⟨a, S, hB⟩
  · exact ws_short G (fun p p1 p2 W => goW p p1 p2 d W) W (epochs_fewer hE (by omega))
  · refine sh_short G (fun p p1 p2 h => ?_) S hB hE
    rcases h with S | ⟨d, W⟩
    · refine goes_of ho hα I.k2 hv hno p1 p2 (fun i => ?_) (S.settled (G.fix p1))
      by_cases hi : i = l
      · rw [hi]; exact ⟨S.lx, S.ly⟩
      · obtain ⟨⟨h1, h3⟩, h4, h5⟩ := S.ht hi
        exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · exact goW p p1 p2 d W

/-- **From the main state of `SevenOddEqual`** (five robots, the two followers of the leader's colour equally far out) no run goes on for `2 (24 Nn + 1)` epochs.  This is the second half of
`SevenOddEqual.pending`, from any time at which this state holds. -/
theorem duo_run (G : Going r α c v e l (fun j => j ≠ l) s T) (D : Duo w.1.col u l a b) {B : ℝ} (hB : v - 5 / 2 ≤ B)
    (M : Ma w.1.col (plc r α c s) (tgt r α c s) u l v a b) (P : P1 w.1.col (plc r α c s) (tgt r α c s) u l v a B)
    (hno : ∀ Y, ¬ Soon r α c Y s T) (hE : r.EpochsBetween (2 * (24 * Nn w.1.n (δ / α) + 1)) s T) : False := by
  have hα := (G.stay s le_rfl).1
  have hρ : 0 < δ / α := div_pos G.pos hα
  let W : ℕ → ℕ → Prop := fun N p => Wt w.1.n (δ / α) w.1.col u l a b v B N (plc r α c p) (tgt r α c p)
  have goes : ∀ N p, s ≤ p → p ≤ T → W N p → tgt r α c p ≠ plc r α c p ∧ ¬ ∃ h, WaitAt w.1.n (Finset.univ.image (plc r α c p)) h := fun N p p1 p2 hW => by
    obtain ⟨z, -, -, S⟩ := Wt.bs hW
    have hN : NearRow r α (z * α) p := near_of_close (c := c) hα fun i => by
      change |(plc r α c p i).2 - z| ≤ 3 * ((palette w.1.col).card : ℝ) + 3 ∧ |(tgt r α c p i).2 - z| ≤ 3 * ((palette w.1.col).card : ℝ) + 3
      rw [D.kc]
      have key : ∀ {y : ℝ}, z - 35 / 4 ≤ y → y ≤ z → |y - z| ≤ 3 * 2 + 3 := fun h1 h3 => abs_le.2 ⟨by linarith, by linarith⟩
      by_cases hi : i = l
      · rw [hi]; exact ⟨key S.xl.1 S.xl.2, key S.yl.1 S.yl.2⟩
      · exact ⟨key (by linarith [(S.fx i hi).1]) (by linarith [(S.fx i hi).2]), key (by linarith [(S.fy i hi).1]) (by linarith [(S.fy i hi).2])⟩
    exact ⟨fun h => hno _ ⟨p, p1, p2, .inr (rests_of_units (c := c) G.odd hα h), hN⟩,
      fun h => hno _ ⟨p, p1, p2, .inl (.inr (.inl (S.settled D (G.fix p1) h))), hN⟩⟩
  have start : W (24 * Nn w.1.n (δ / α)) s := by
    refine ⟨v, le_rfl, .inl ⟨4, by norm_num, le_rfl, by norm_num; linarith, M, P, ?_⟩⟩
    have := SevenOddEqual.po_lt M.bs hρ
    omega
  have one : ∀ p N, s ≤ p → p < T → W N p →
      W N (p + 1) ∧ ∀ i, i ≠ l → tgt r α c (p + 1) i ≠ tgt r α c p i → ∃ N', N' < N ∧ W N' (p + 1) := fun p N p1 p2 hW => by
    have hWt := (goes N p p1 p2.le hW).2
    have C := G.fix p1
    have C' := G.fix (t := p + 1) (by omega)
    rcases event G.pos G.adm G.n5 G.two (G.stay p p1) with ⟨g1, g3⟩ | ⟨i, g1, g3, g4, hT⟩
    · refine ⟨?_, fun i _ h => absurd (by rw [g1]) h⟩
      show Wt _ _ _ _ _ _ _ _ _ _ (plc r α c (p + 1)) (tgt r α c (p + 1))
      rw [g1] at C' ⊢
      exact Wt.move hW D C hρ g3 C'
    · have e : ∀ N', W N' (p + 1) = Wt w.1.n (δ / α) w.1.col u l a b v B N' (plc r α c p) (tgt r α c (p + 1)) := fun N' => by
        show Wt _ _ _ _ _ _ _ _ _ _ (plc r α c (p + 1)) _ = _
        rw [g3]
      by_cases hi : i = l
      · subst hi
        exact ⟨by rw [e]; exact Wt.lead hW D C hρ hWt g4 g1 hT, fun j hj h => absurd (g4 j hj) h⟩
      by_cases hz : tgt r α c (p + 1) i = plc r α c p i
      · have h : tgt r α c (p + 1) = tgt r α c p := funext fun j => by
          by_cases hj : j = i
          · rw [hj, hz, g1]
          · exact g4 j hj
        exact ⟨by rw [e, h]; exact hW, fun j _ h' => absurd (by rw [h]) h'⟩
      · obtain ⟨N', n1, n2⟩ := Wt.foll hW D C hρ hWt hi g1 g4 hT hz
        have n3 : W N' (p + 1) := by rw [e]; exact n2
        exact ⟨Wt.mono n3 n1.le, fun _ _ _ => ⟨N', n1, n3⟩⟩
  have all : ∀ p, s ≤ p → p ≤ T → W (24 * Nn w.1.n (δ / α)) p := fun p p1 => by
    induction p, p1 using Nat.le_induction with
    | base => exact fun _ => start
    | succ p p1 ih => exact fun p2 => (one p _ p1 p2 (ih (by omega))).1
  exact SevenOddEqual.count G (fun p p1 p2 => (goes _ p p1 p2 (all p p1 p2)).1) W (fun p N p1 p2 hW => (one p N p1 p2 hW).1)
    (fun p N p1 p2 hW => (one p N p1 p2 hW).2) _ s le_rfl start hE

/-- **One wrong call of `a` together with any last signals of the nearest followers of the leader's colour, two colours, the leader of the last rank** (`CallSignals`), any odd `n ≥ 5`: over or
at rest within `SevenOddEqual.time n (δ / α)` epochs. -/
theorem signals (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (hl : Leads (plc r α c s) 0 l) (I : CallSignals w.1.col (plc r α c s) (tgt r α c s) l v a)
    (hE : r.EpochsBetween (SevenOddEqual.time w.1.n (δ / α)) s T) : ∃ Y, Soon r α c Y s T := by
  by_contra hno
  push Not at hno
  obtain ⟨e, G⟩ := going_of (v := v) hδ hr ho hn h2 hFr hl (crew_all hn h2 w.2.2.2 l) (hno _)
  have hρ : 0 < δ / α := div_pos hδ hFr.1
  have hv : v ≤ v ∧ v ≤ v + 1 / 4 := ⟨le_rfl, by linarith⟩
  have C := G.fix le_rfl
  have hE' := epochs_fewer hE (SevenOddEqual.time_mono _ hρ)
  have by_lev : ∀ K : Crew0 w.1.col (fun j => (plc r α c s j).1) l a,
      (Crew w.1.col (fun j => (plc r α c s j).1) l a ∨ ∃ h, One w.1.col l h) → False := fun K hK => by
    have S := I.st0 C (u := fun j => (plc r α c s j).1) fun _ _ => rfl
    have hg := fun (q : ℕ) (b : Fin w.1.n) (q1 : s ≤ q) (q2 : q ≤ T) (S : St0 w.1.col (plc r α c q) (tgt r α c q) _ l v a b) =>
      SevenOddMate.st0_goes G K hv le_rfl (hno _) q1 q2 S
    refine done G K (fun q q1 q2 ⟨b, S'⟩ => ⟨(hg q b q1 q2 S').1, (hg q b q1 q2 S').2, ?_⟩) S I.ya.2.1 (epochs_fewer hE' (by unfold SevenOddShort.time; omega))
    rcases hK with hK | ⟨h, O⟩
    · exact fun b S => S.lev hK
    · exact fun b S' => (ep_run G K O hg ⟨a, S⟩ (I.ep C K O fun _ _ => rfl) q1 q2).2.lev S' K O
  by_cases hone : ∀ f g, f ≠ l → g ≠ l → rr w.1.col f = 2 → rr w.1.col g = 2 → f = g
  · obtain ⟨f, f1, f2⟩ := w.2.2.2 l
    have rf : rr w.1.col f = 2 := by rw [← I.rl]; unfold rr; rw [f2]
    have O : One w.1.col l f := ⟨f1, rf, fun j hj hj2 => hone j f hj f1 hj2 rf⟩
    exact by_lev (SevenOddSingle.crew_of C O I.k2 I.al I.ra I.rl) (.inr ⟨f, O⟩)
  push Not at hone
  obtain ⟨f, g, hf, hg, rf, rg, hfg⟩ := hone
  by_cases h7 : 7 ≤ w.1.n
  · have K := SevenOddMate.crew_seven C h7 I.k2 I.al I.ra I.rl hf hg hfg rf rg
    exact by_lev K.toCrew0 (.inl K)
  have h5 : w.1.n = 5 := by obtain ⟨k, hk⟩ := ho; omega
  rcases lt_trichotomy |(plc r α c s f).1| |(plc r α c s g).1| with h | h | h
  · have K := SevenOddMate.crew_five C h5 I.k2 I.al I.ra I.rl hf hg rf rg h
    exact by_lev K.toCrew0 (.inl K)
  · obtain ⟨b, D⟩ := SevenOddEqual.duo_of C h5 I.k2 I.al I.ra I.rl hf hg hfg rf rg h
    obtain ⟨M, P⟩ := I.ma C D fun _ _ => rfl
    exact duo_run G D I.ya.1 M P hno (epochs_fewer hE (by unfold SevenOddEqual.time; omega))
  · have K := SevenOddMate.crew_five C h5 I.k2 I.al I.ra I.rl hg hf rg rf h
    exact by_lev K.toCrew0 (.inl K)

/-! ## What is left of `LooseLeft` -/

/-- **The states from which the start is over or at rest in time**: `Called`; `In` for some level and at least three followers, not all of one colour; `MateCalls`; `CallSignals`. -/
def Closed (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l : Fin w.1.n) (t : ℕ) : Prop :=
  SevenOddFresh.Called r α c l t ∨ (∃ v A, Three3 w.1.col l A ∧ InAt r α c v l A t) ∨ (∃ v, MateCalls w.1.col (plc r α c t) (tgt r α c t) l v) ∨
    ∃ v a, CallSignals w.1.col (plc r α c t) (tgt r α c t) l v a

/-- **From a state `Closed`, two colours, the start is over or all robots rest** within `SevenOddEqual.time n (δ / α)` epochs. -/
theorem closed (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hκ : (palette w.1.col).card = 2) (hFr : Framed α c (r.posAt s) (aimAt r s)) (hl : Leads (plc r α c s) 0 l) (H : Closed r α c l s)
    (hE : r.EpochsBetween (SevenOddEqual.time w.1.n (δ / α)) s T) : ∃ Y, Soon r α c Y s T := by
  have ht := SevenOddFresh.time_mono w.1.n (div_pos hδ hFr.1)
  unfold SevenOddFresh.time at ht
  rcases H with H | ⟨v, A, hA, I⟩ | ⟨v, I⟩ | ⟨v, a, I⟩
  · exact called hδ hr ho hn h2 hκ hFr hl H hE
  · exact ⟨_, calm hδ hr ho hn h2 hFr hl hA I (epochs_fewer hE (by omega))⟩
  · exact ⟨_, mates hδ hr ho hn h2 hFr hl I (epochs_fewer hE (by omega))⟩
  · exact signals hδ hr ho hn h2 hFr hl I hE

/-- **`LooseLeft` for the runs that are left** (STATED ONLY).  From `t₁` to `T` no state is `Closed`, no state is at rest near any height, and in every epoch there is a time at which two robots are
pending, or all rest but not near one height. -/
def LooseTwo : Prop := ∃ K : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n → Odd w.1.n → (∃ i j, w.1.col i ≠ w.1.col j) → (palette w.1.col).card = 2 →
  ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r → ∀ α c ρ s t₁ l, Entry r α c s →
  (∀ i, r.posAt s i 1 / α = ρ) → s ≤ t₁ → Held r α c ρ s t₁ l →
  (∀ t₀, s ≤ t₀ → t₀ ≤ t₁ → SevenRowRest.Dropped r α c ρ t₀ → ¬ SevenOddHeld.Crowd r α c ρ t₀) → ∀ T, r.EpochsBetween (K * epochs δ w.1) t₁ T →
  (∀ t, t₁ ≤ t → t ≤ T → ¬ Closed r α c l t) →
  (∀ t, t₁ ≤ t → t ≤ T → tgt r α c t = plc r α c t → ∀ Y, ¬ NearRow r α Y t) →
  (∀ p q, t₁ ≤ p → q ≤ T → r.EpochsBetween 1 p q → ∃ t, p ≤ t ∧ t ≤ q ∧
    ((tgt r α c t = plc r α c t ∧ ∀ Y, ¬ NearRow r α Y t) ∨ ∃ i j, i ≠ j ∧ tgt r α c t i ≠ plc r α c t i ∧ tgt r α c t j ≠ plc r α c t j)) →
  ∃ Y, Soon r α c Y s T

/-- **`LooseTwo` for one team `w` and one `δ`**, with the constant `K` (STATED ONLY, as a hypothesis for one team). -/
def LooseTwoAt (K : ℕ) (δ : ℝ) (w : SepWorld) : Prop :=
  ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r → ∀ α c ρ s t₁ l, Entry r α c s →
  (∀ i, r.posAt s i 1 / α = ρ) → s ≤ t₁ → Held r α c ρ s t₁ l →
  (∀ t₀, s ≤ t₀ → t₀ ≤ t₁ → SevenRowRest.Dropped r α c ρ t₀ → ¬ SevenOddHeld.Crowd r α c ρ t₀) → ∀ T, r.EpochsBetween (K * epochs δ w.1) t₁ T →
  (∀ t, t₁ ≤ t → t ≤ T → ¬ Closed r α c l t) →
  (∀ t, t₁ ≤ t → t ≤ T → tgt r α c t = plc r α c t → ∀ Y, ¬ NearRow r α Y t) →
  (∀ p q, t₁ ≤ p → q ≤ T → r.EpochsBetween 1 p q → ∃ t, p ≤ t ∧ t ≤ q ∧
    ((tgt r α c t = plc r α c t ∧ ∀ Y, ¬ NearRow r α Y t) ∨ ∃ i j, i ≠ j ∧ tgt r α c t i ≠ plc r α c t i ∧ tgt r α c t j ≠ plc r α c t j)) →
  ∃ Y, Soon r α c Y s T

/-- **One team of two colours**: `LooseTwoAt` gives `SevenOddExact.LooseAnyAt`, with `K + 252` for `K`. -/
theorem any_of_two_at (hδ : 0 < δ) (hn : 5 ≤ w.1.n) (ho : Odd w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hκ : (palette w.1.col).card = 2) {K : ℕ} (h : LooseTwoAt K δ w) :
    SevenOddExact.LooseAnyAt (K + 252) δ w := by
  intro r hr α c ρ s t₁ l hE hρ hs hH hC T hT
  rw [add_mul] at hT
  obtain ⟨u, e1, e2⟩ := epochs_add _ hT
  have l2 := epochs_le e2
  have fr : ∀ t ≥ s, Framed α c (r.posAt t) (aimAt r t) := p2_frame δ hδ w r hr hn h2 α c s hE.framed
  by_cases hx : ∃ t, t₁ ≤ t ∧ t ≤ u ∧ Closed r α c l t
  · obtain ⟨t, t1, t2, hc⟩ := hx
    have hst : s ≤ t := hs.trans t1
    obtain ⟨e, hce⟩ := SevenRowRest.cells_run hδ hr hn h2 hE.framed
    have hl : Leads (plc r α c t) 0 l := Settle.same_lead hn (hce s le_rfl) (hce t hst) hH.lead
    obtain ⟨Y, q, q1, q2, h⟩ := closed hδ hr ho hn h2 hκ (fr t hst) hl hc
      (epochs_earlier t2 (epochs_fewer e2 (SevenOddEqual.time_le hδ hE.framed.1 hn hE.size)))
    exact ⟨Y, q, hst.trans q1, q2, h⟩
  by_cases hy : ∃ t, t₁ ≤ t ∧ t ≤ u ∧ tgt r α c t = plc r α c t ∧ ∃ Y, NearRow r α Y t
  · obtain ⟨t, t1, t2, h1, Y, h3⟩ := hy
    exact ⟨Y, t, hs.trans t1, t2.trans l2, .inr (rests_of_units (c := c) ho hE.framed.1 h1), h3⟩
  push Not at hx hy
  obtain ⟨Y, q, q1, q2, h⟩ := h r hr α c ρ s t₁ l hE hρ hs hH hC u e1 hx hy fun p q p1 q1 hpq => by
    obtain ⟨t, a1, a2, a3⟩ := two_or_rest hδ hr hn h2 (fr p (hs.trans p1)) hpq
    exact ⟨t, a1, a2, a3.imp_left fun h => ⟨h, hy t (p1.trans a1) (a2.trans q1) h⟩⟩
  exact ⟨Y, q, q1, q2.trans l2, h⟩

/-- **The reduction**: `LooseLeft` holds if and only if `LooseTwo` does. -/
theorem left_iff : LooseLeft ↔ LooseTwo := by
  constructor
  · rintro ⟨K, h⟩
    exact ⟨K, fun δ hδ w hn ho h2 hκ r hr α c ρ s t₁ l hE hρ hs hH hC T hT hc _ _ => h δ hδ w hn ho h2 hκ r hr α c ρ s t₁ l hE hρ hs hH hC T hT
      fun t t1 t2 => (called_or_left r α c l t).resolve_left fun h => hc t t1 t2 (.inl h)⟩
  rintro ⟨K, h⟩
  exact ⟨K + 252, fun δ hδ w hn ho h2 hκ r hr α c ρ s t₁ l hE hρ hs hH hC T hT _ =>
    any_of_two_at hδ hn ho h2 hκ (h δ hδ w hn ho h2 hκ) r hr α c ρ s t₁ l hE hρ hs hH hC T hT⟩

/-- **Every odd team separates under our program, if `LooseTwo` and `LooseMany` hold.** -/
theorem separates_of_two (h : LooseTwo) (h' : LooseMany) : ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ w : SepWorld, Odd w.1.n →
    (modelAt δ).Solves program w ∧ ETimeBound (axesAt δ) asyncGoal program w.1 w.junk (C * epochs δ w.1) :=
  SevenOddFresh.separates_of_left (left_iff.2 h) h'

end runs

end SevenOddLeft

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
