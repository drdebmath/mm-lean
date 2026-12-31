module

public import MobilityMatters.Survey.Separation.Async.SevenInsideReturns
public import MobilityMatters.Survey.Separation.Async.SevenEvenClimb

@[expose] public section

/-!
# Seventh revision for `separation/async`: after a complete break there is no return at all

Hub task 7212.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots", Theorem 2
with its algorithm and proof, pp. 186-189.  **The program is our own seventh revision** (`Async/RevisedSeven.lean`, task
7113), never the printed one: nothing here says that the paper is right or wrong.  No survey row is booked.

**The answer to the question of the task is zero**: in a run whose start is a frame, no break is complete before the start is
over.  So after a complete break no good view belongs to a return, slow or not, and `SevenInsideReturns.last_good` and `touch`
hold without their hypothesis on complete breaks.  `SpacedReturns` and `SlowReturns` stay open.

| source | Lean | status |
|---|---|---|
| ours: a complete break in the state `Rest` is settled | `SevenBreakReturns.rest_settled` | PROVED, any `n` |
| ours: at a complete break the start is over, then or before | `SevenBreakReturns.break_over` | PROVED, all `n ≥ 5`, no hypothesis on colours |
| ours: before the start is over no break is complete | `SevenBreakReturns.no_break` | PROVED, the same |
| ours: the good view of every return is before the first complete break; so no return after it | `SevenBreakReturns.return_before` | PROVED, the same |
| ours: from the end of the start at a complete break to a clean state | `SevenBreakReturns.break_clean` | PROVED, the same |
| ours: `last_good` of task 7205 without its hypothesis on complete breaks | `SevenBreakReturns.last_good` | PROVED; even `n`, `HalfHues` for both bases, the start not over |
| ours: `touch` of task 7205 without that hypothesis | `SevenBreakReturns.touch` | PROVED; even `n`, `HalfHues` for both bases |
| ours: a return after four epochs with a leader outside is the last slow one | `SevenBreakReturns.far_last` | PROVED, the same |
| ours, S3 repaired, on pp. 187-189 | `SevenSlowReturns.SpacedReturns`, `SevenSlowReturns.SlowReturns` | STATED ONLY, **OPEN** |

**Hypotheses.**  All theorems on runs ask for `0 < δ`, an admitted run, `5 ≤ n`, two colours and the frame of the start
(`IsFrame`).  No open and no refuted statement is used; what is used is `SevenEvenClimb.trueBreaks` and `overClean`, both proved
for all `n`.

**For which `n` this has content.**  `break_over`, `no_break`, `return_before` and `break_clean`: all `n ≥ 5`, odd and even, also
`n = 6`.  `last_good`, `touch` and `far_last` need `SevenInsideReturns.HalfHues`, which never holds for `n = 6`; for `n = 8` the
three followers of a half need three colours; with two colours in a half, `n ≥ 10`.

## Why

By `trueBreaks` the first complete break, if no state up to it is clean, is not transient: the leaders wait `2/5` outside,
their targets are on their columns, and no follower has a place or a target more than `1/10` below the lowest leader.  The break is
complete, so all leaders are on one height, and this is `Settled`: the start is over.  If a state before was clean, the start was
over already.  For odd `n` this is `SevenQuiet.noWait_of`; here it is for all `n`.

So the case 'a complete break after the good view, before the next return', item 1 of the list of `SevenInsideReturns.lean`,
does not occur: a `Returns` asks that the start is not over up to its last good view.

**No search was run for this file**: the proof covers every run, with the coincidences (offset exactly `2/5`, equal heights) and
with every old target that a run from a frame can make.  The run of task 7160 (`SevenPhi.bad_run`) is no exception: it is a
transient homecoming, not a complete break.

## What is left (a flat list)

1. Even `n`: both leaders inside or on their bases again and again.  By `touch` all slow returns but the last are of this kind,
   now without an exception for complete breaks.
2. A half whose followers have one colour, or all but one: `HalfHues` fails.
3. Odd `n`, except that no break is complete.
4. Runs that enter the frame by a level row: there `trueBreaks` does not speak, and nothing is claimed.
-/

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

namespace SevenBreakReturns

open SevenOver (WaitX)
open SevenSpacedReturns (Far)
open SevenInsideReturns (HalfHues)

/-- **A complete break that no pending move spoils is settled**: all leaders are on one height, so what holds below the lowest
leader holds below each. -/
theorem rest_settled {n : ℕ} {x y : Fin n → ℝ × ℝ} {V h : ℝ} (hR : SevenSpan.Rest V x y) (hW : WaitX x h) : Settled x y := by
  intro b l hl
  obtain ⟨b', l', hl', h3⟩ := hR.low
  have e1 := (hW.1 b l hl).2
  have e2 := (hW.1 b' l' hl').2
  obtain ⟨k1, k2, -, -⟩ := hR.lead b l hl
  refine ⟨⟨k1, by rw [k2]; exact k1⟩, fun f hf => ?_⟩
  obtain ⟨k3, k4, -⟩ := hR.foll f hf
  constructor <;> linarith

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ}

/-- **At a complete break the start is over**, at that time or before.  All `n`. -/
theorem break_over (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) {t : ℕ} (hW : ∃ h, WaitX (placesAt r α c t) h) :
    ∃ s ≤ t, Over r α c s := by
  have hW' : SevenSpan.Complete r α c t := SevenMixed.wait_x.2 hW
  have hex : ∃ t, SevenSpan.Complete r α c t := ⟨t, hW'⟩
  have h1 : Nat.find hex ≤ t := Nat.find_min' hex hW'
  by_cases hC : ∃ s ≤ Nat.find hex, Clean α c (r.posAt s) (aimAt r s) w.1.col
  · obtain ⟨s, hs, hC⟩ := hC
    exact ⟨s, hs.trans h1, .inl hC⟩
  · obtain ⟨V, hV⟩ := SevenEvenClimb.trueBreaks δ hδ w hn h2 r hr α c hF (Nat.find hex) (fun s hs h => hC ⟨s, hs, h⟩)
      (fun s hs => Nat.find_min hex hs) (Nat.find_spec hex)
    obtain ⟨h, hh⟩ := SevenMixed.wait_x.1 (Nat.find_spec hex)
    exact ⟨_, h1, .inr (.inl (rest_settled hV hh))⟩

/-- **Before the start is over no break is complete.**  All `n`. -/
theorem no_break (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) {T : ℕ} (hO : ∀ s ≤ T, ¬ Over r α c s) {t : ℕ} (ht : t ≤ T) :
    ¬ ∃ h, WaitX (placesAt r α c t) h := fun hW => by
  obtain ⟨s, hs, h⟩ := break_over hδ hr hn h2 hF hW
  exact hO s (hs.trans ht) h

/-- **No return after a complete break**: the good view of every return is before every complete break.  All `n`, any pause
between the *Looks*. -/
theorem return_before (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) {t : ℕ} (hW : ∃ h, WaitX (placesAt r α c t) h) {l : Fin w.1.n}
    {k : ℕ} {a b : ℕ → ℕ} (hR : Returns r α c l k a b) {i : ℕ} (hi : i < k) : b i < t := by
  by_contra hno
  obtain ⟨-, -, -, -, hO⟩ := hR.1 i hi
  exact no_break hδ hr hn h2 hF hO (not_lt.1 hno) hW

/-- **From a complete break to a clean state.**  There is a time `s`, not after the break, at which the start is over, and from
`s` a clean state comes in a number of epochs that depends on the spread `E` of places and targets at `s` only. -/
theorem break_clean : ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n → (∃ i j, w.1.col i ≠ w.1.col j) →
    ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r → ∀ α c,
    IsFrame w.1.n α c (Finset.univ.image w.1.start) → ∀ t, (∃ h, WaitX (placesAt r α c t) h) →
    ∃ s ≤ t, Over r α c s ∧
      ∀ E : ℕ, (∀ i j, (|aimAt r s i 1 - aimAt r s j 1| + |r.posAt s i 1 - r.posAt s j 1| + α) / δ ≤ E) →
      ∀ T, r.EpochsBetween (C * (E + 1)) s T → ∃ u, s ≤ u ∧ u ≤ T ∧ Clean α c (r.posAt u) (aimAt r u) w.1.col := by
  obtain ⟨C, hC⟩ := SevenEvenClimb.overClean
  refine ⟨C, fun δ hδ w hn h2 r hr α c hF t hW => ?_⟩
  obtain ⟨s, hs, hO⟩ := break_over hδ hr hn h2 hF hW
  have hFr := p2_frame δ hδ w r hr hn h2 α c 0 (p2_enter δ hδ w r hr hn h2 α c 0 (by rw [start_at hr]; exact hF)) s
    (Nat.zero_le s)
  exact ⟨s, hs, hO, hC δ hδ w hn h2 r hr α c s hFr hO⟩

/-- **The last good view**, `SevenInsideReturns.last_good` without its hypothesis on complete breaks.  Even `n`, two hues remain in
each half; some leader is outside at every time from `s` to `u`; at `u`, four epochs after `s`, a view is good; `v` is one epoch
later.  Then from `v` on no view is good until the start is over. -/
theorem last_good (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hodd : ¬ Odd w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start))
    (hh : ∀ b, Base w.1.n b → HalfHues (placesAt r α c 0) w.1.col b) {s u v : ℕ}
    (hfar : ∀ t, s ≤ t → t ≤ u → Far (placesAt r α c t)) (E : r.EpochsBetween 4 s u) (su : s ≤ u)
    {i : Fin w.1.n} (hu : Sees r α c u i) (E' : r.EpochsBetween 1 u v) {t : ℕ} (hvt : v ≤ t)
    (hO : ∀ t' ≤ t, ¬ Over r α c t') (i' : Fin w.1.n) : ¬ Sees r α c t i' :=
  SevenInsideReturns.last_good hδ hr hn h2 hodd hF hh hfar E su
    (fun t' ht' => hO t' (ht'.trans ((epochs_le E').trans hvt))) hu E' hvt
    (fun _ _ ht' => no_break hδ hr hn h2 hF hO ht') i'

/-- **Every slow return but the last one comes from the inside**, `SevenInsideReturns.touch` without its hypothesis on complete
breaks: in any four epochs that end at the good view of the return `i`, not the last one, there is a time at which no leader is
outside its base. -/
theorem touch (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hodd : ¬ Odd w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start))
    (hh : ∀ b, Base w.1.n b → HalfHues (placesAt r α c 0) w.1.col b) {l : Fin w.1.n} {E N : ℕ} (hE : 1 ≤ E) {a b : ℕ → ℕ}
    (hR : SevenSlowReturns.Slow r α c l E N a b) {i : ℕ} (hi : i + 1 < N) {s : ℕ} (hs : s ≤ b i)
    (E4 : r.EpochsBetween 4 s (b i)) :
    ∃ t, s ≤ t ∧ t ≤ b i ∧ ∀ β k, Leads (placesAt r α c t) β k → ¬ Outside β (placesAt r α c t k).1 := by
  obtain ⟨-, -, -, -, hO⟩ := hR.1.1 (i + 1) hi
  exact SevenInsideReturns.touch hδ hr hn h2 hodd hF hh hE hR hi (fun _ _ ht => no_break hδ hr hn h2 hF hO ht) hs E4

/-- **A slow return whose good view comes after four epochs with some leader outside is the last one** of its sequence: a
`Slow` sequence, which belongs to one leader, has at most one such return. -/
theorem far_last (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hodd : ¬ Odd w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start))
    (hh : ∀ b, Base w.1.n b → HalfHues (placesAt r α c 0) w.1.col b) {l : Fin w.1.n} {E N : ℕ} (hE : 1 ≤ E) {a b : ℕ → ℕ}
    (hR : SevenSlowReturns.Slow r α c l E N a b) {i : ℕ} (hi : i < N) {s : ℕ} (hs : s ≤ b i)
    (E4 : r.EpochsBetween 4 s (b i)) (hfar : ∀ t, s ≤ t → t ≤ b i → Far (placesAt r α c t)) : i + 1 = N := by
  by_contra hne
  obtain ⟨t, h1, h3, h4⟩ := touch hδ hr hn h2 hodd hF hh hE hR (i := i) (by omega) hs E4
  obtain ⟨β, k, hk, ho⟩ := hfar t h1 h3
  exact h4 β k hk ho

end runs

end SevenBreakReturns

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
