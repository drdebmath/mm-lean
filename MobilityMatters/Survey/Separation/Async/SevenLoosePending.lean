module

public import MobilityMatters.Survey.Separation.Async.SevenLooseHalves

@[expose] public section

/-!
# Loose even teams: from a time with pending moves, up to the first good return of a leader

Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH).
Nothing here says that the paper is right or wrong, and no survey row is booked.  All theorems are for **every even team of at least six robots with at least two colours**.

`SevenLooseHalves` proves that no half is fully called twice, but only from a time at which **all robots rest**, and says nothing after a leader is on its base column or outside.

## Results

* **An invariant with pending moves** (`PendingOrder`, about places and targets of one moment).  It holds at every rest with both leaders inside (`pendingOrder_of_rest`), so in the frame, and it is
  kept as long as both leaders are inside, up to `T₁`, if the run is still open `N + 3` epochs after `T₁` (`pendingOrder_on`, `start_pendingOrder_on`).  It also holds in states that are no rest: `half_of_shallow` gives it for a half with a pending call that ends at least `1`
  above the right row.
* **The bound from such a time** (`over_or_out_pending`): `PendingOrder` takes the place of the rest `h0` in `SevenLooseHalves.over_or_out`.
* **A leader that goes outside does not come back** (`exits_step`, `out_end`).  A leader reaches its base column from inside only high above some follower (`Hangs`).  From there it breaks level
  and outwards, never down, and no homecoming is possible.  So the start is over in a fixed number of epochs, unless there is a **good return** (`GoodReturn`): a leader exactly on its base
  column has a good view at a *Look*, or both leaders are on their base columns at once.
* Together (`over_or_return`, `start_over_or_return`): from a frame with both leaders inside, within `boundReturn` epochs the start is over or there is a good return.
* Up to the first good return there is no dive on a base column (`no_plumb`, for `SevenLooseBreak.Plumb`).

## What this says about the state with pending moves of `SevenLooseHalves`

There, a scripted simulation shows six robots of which both halves come down in turn.  In that descent the near follower of a half is called again after the far one.  By `near_not_after` this
does not happen in a run from a frame with both leaders inside, up to a time `T₁` up to which the leaders are inside and after which the run stays open for `N + 3` more epochs.  By `exits_step` a leader
that is on its base column or outside does not come inside before the first good return, while `N + 3` epochs of an open run are left.  **Three times are not covered here**: the last
`N + 3` epochs before the start is over; the time after a leader first left the inside, without a good return, for which only `Tracked` is proved here (the order of calls in it is
`SevenLooseReturn.order_before_return`); and the time after a good return, for which the question is OPEN.

## Why

1. `Fit` and `Kept` of `SevenLooseHalves` speak of one moment only, apart from the columns, which do not change.  One event keeps them: if another follower than the nearest one is called, `Fit` turns
   into `Kept` (`kept_of_call`), else `fit_step` applies.
2. A leader inside gets a target on the base column or outside only by a level break, above a follower more than `3/4` lower, or by the way back in a good view, above a follower on its row,
   which is at least `3/2` below the reading.
3. Followers only go down before a good return (`sink_step`): a last signal needs all leaders on their base columns.  So that follower stays low.
4. A leader at most `2/5` outside and above such a follower breaks only level (`out_only`).  At exactly `2/5` it would go down to the other leader if that waited there low, but the other one
   hangs above a follower too.  More than `2/5` outside it stays more than `2/5` outside, or it is `2 κ + 2` below all, and then the start is over soon (`finished_end`).

## The search

Before the proof, a program outside the library (evidence, no proof): random adversarial walks from idle frames, six robots, two and three colours, leaders inside, equations modulo a prime and
inequalities in floating point.  About 1.1e8 steps, then control runs of 7e7 steps each with counters.  Before a good return: no homecoming, and no call of a near follower after the far one of
its half (about 1500 calls of far followers in each control run).  Four dives on a base column were seen; the two traced ones were of a leader already `2 κ + 2` below all followers.
In the last control run 66305 runs were still open at a good return, some for up to 10 epochs, and no follower was called after it; random walks rarely build rare states, so this excludes nothing.

## Status

`O : Opn` is an open run up to `T` from a frame (`Duo`: admitted, even `n ≥ 5`, two colours, the two leaders).  *Sizes* are `hB0`, `hR` (the heights) and `hN` (the size of `N`); *late* is
`hE`, that `N + 3` epochs are left.

| Statement (with its hypotheses) | Status |
|---|---|
| `out_only` (`5 ≤ n`, `hl : Leads`, `hb`, `hρ`, `hT : Turn`, `hP` at most `2/5` outside, `hH`, `hWt`, `hS` no homecoming, complete break or good view, `hg`, `hlow` the low follower, `ho` the same for leaders exactly `2/5` outside) | PROVED here |
| `sink_step` (`O`, `t ≤ T`, `hH` no homecoming, `hB` no good return at `t`, `F : AllSink`) | PROVED here |
| `exits_step`, `tracked_on` (`O`, `6 ≤ n`, sizes, late, `S : Tracked`, `hB` no good return) | PROVED here |
| `out_end` (as `tracked_on`, and `h0` the leader is on its base column or outside, `E` the epochs) | PROVED here |
| Item 4 before a good return, `no_plumb` (as `exits_step`, and `hl` the leader looks) | PROVED here |
| `half_of_shallow` (`V : Nearest`, `hl` the leader rests, `hw` the other followers of the half rest, `hX`, `h1`, `h2` the heights, `h3` the shallow target) | PROVED here |
| Item 1, the invariant: `pendingOrder_on` (`O`, `6 ≤ n`, sizes, late, `W : Within`, `K : PendingOrder` at `s`), `start_pendingOrder_on` (`D : Duo`, `6 ≤ n`, `hF : IsFrame`, `hH : Low`, `hN`, `hO` open, `W : Within` from time 0, late) | PROVED here, up to `T₁`: both leaders are inside up to `T₁`, and the run is open up to `T`, `N + 3` epochs later |
| Item 1, `near_not_after` (as `pendingOrder_on`, and `s ≤ T₁`): the nearest follower of a half is not called after another one | PROVED here |
| Item 2, `over_or_out_pending` (`D`, `6 ≤ n`, `hF`, `hH`, `hN`, `K : PendingOrder` at `s`, `hE` the epochs) | PROVED here |
| Items 2 and 3, `over_or_return` (the same with more epochs), `start_over_or_return` (`W : Within` at time 0 in place of `K`) | PROVED here |
| Item 1: the call order after a leader first left the inside, without a good return | PROVED in `SevenLooseReturn` (`order_before_return`), not here |
| Item 1: the call order in the last `N + 3` epochs before the start is over | OPEN |
| Item 1 after a good return: is a state with the descent reached from a frame? | OPEN |
| Item 3 after a good return: is the leader back inside in bounded time with `PendingOrder` true? | OPEN |
| Item 4 after a good return (`Plumb`); starts with a leader on its base column or outside | OPEN |
| Odd teams | NOT TREATED here |
| Theorem 2 of the paper | NOT STATED here |

A size `N` exists by `SevenLooseBreak.count_exists`.  The second alternative of `over_or_return` is no contradiction.

## Source

* [Flocchini2025Separation] P. Flocchini, N. Santoro, Y. Sudo, K. Wada, pp. 186-189 (Theorem 2 and its program), of which this is a revision.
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

namespace SevenLoosePending

open Settle (Cells le_mix mix_le)
open SevenSpan (plc tgt)
open SevenReturns (offs_mix offs_end offs_half sign_sq)
open SevenOver (HomeX WaitX)
open SevenMixed (Turn Snd Duo out_not_snd rule_foll)
open SevenRowGroups (ne_zero)
open SevenSeenService (halfOf sigA sigD below far mem_half same_half)
open SevenLooseBreak (Opn Low Rel Finished Least Plumb)
open SevenLooseCut (inA fan_of ride_of Within calls span over_or_all_called)
open SevenLooseHalves (Beside beside_of_within Lie Fit Kept Nearest nearest_ex folls mem_folls FitAt KeptAt half_at down far_call kept_no_call nums kept_step kept_on fit_step bound lt_mix mix_lt break_in)

/-! ## The break of a leader above a low follower -/

section grid

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {b ρ : ℝ} {i g : Fin n} {z : ℝ × ℝ}

/-- **A leader at most `2/5` outside, more than `3/4` above some follower, breaks only level and outwards**, in a view that is not good: to `1/2` outside, or at least `ρ` far.  In
particular it does not dive.  `ho`: a leader exactly `2/5` outside is more than `3/4` above some follower too, so nobody waits at `2/5` for the other one.  (`SevenLooseHalves.break_in` is about
leaders strictly inside.) -/
theorem out_only (hn : 5 ≤ n) (hl : Leads x b i) (hb : b ≠ 0) (hρ : 0 < ρ) (hT : Turn col x i ρ z) (hP : offs b (x i).1 ≤ 2 / 5) (hH : ¬ ∃ H, HomeX x H)
    (hWt : ¬ ∃ h, WaitX x h) (hS : ¬ Snd col x i) (hg : Inner n (x g).1) (hlow : (x g).2 + 3 / 4 < (x i).2)
    (ho : ∀ β p, Leads x β p → offs β (x p).1 = 2 / 5 → ∃ g', Inner n (x g').1 ∧ (x g').2 + 3 / 4 < (x p).2) :
    z.2 = (x i).2 ∧ (offs b z.1 = 1 / 2 ∨ offs b (x i).1 + ρ ≤ offs b z.1) := by
  obtain ⟨Q, σ, β, t, hσ, hQ, hs, b0, b1, hz, hd⟩ := hT
  have hA := SevenSpan.pts_iff hQ
  rcases hs with ⟨-, H, hH', -⟩ | ⟨-, ⟨-, h, hW', -⟩ | ⟨-, ⟨hu, -⟩ | ⟨-, b', hb', hw', hs⟩⟩⟩
  · exact absurd ⟨_, (SevenOver.homeAt_iff hA).1 hH'⟩ hH
  · exact absurd ⟨_, (SevenOver.waitAt_iff hA).1 hW'⟩ hWt
  · exact absurd hl.2 (hu b hl.1)
  obtain rfl := wide_unique hn hb' hl.1 hw' hl.2
  have back : ∀ S : GridView m, Length.down (-(x i).2) (Length.down (x i).2 S) = S := fun S => by
    unfold Length.down
    rw [Finset.image_image]
    refine (Finset.image_congr fun q _ => ?_).trans Finset.image_id
    show (((q.1.1, q.1.2 - (x i).2 - -(x i).2), q.2) : (ℝ × ℝ) × Fin m) = q
    rw [sub_neg_eq_add, sub_add_cancel]
  rcases hs with ⟨⟨c, hcK, hS'⟩, -⟩ | ⟨-, w, ⟨-, hlow'⟩, hB⟩
  · refine absurd ⟨c, hcK, ?_⟩ hS
    rw [Length.sight_insert _ hQ rfl] at hS'
    have h := Length.sound_down (-(x i).2) hS'
    rwa [back] at h
  have hw : ∀ g, Inner n (x g).1 → w ≤ (x g).2 - (x i).2 := fun g hg => by
    have hgi : g ≠ i := fun h => hg b' hb' (h ▸ hw')
    exact hlow' _ (inner_tidy (hQ.mem hgi) hg) hg.foll
  have h1 := hw g hg
  have half : offs b' (b' + outward σ b' (x i).1 / 2) = 1 / 2 := offs_half hb
  -- the level leg
  have key : t = (b' + outward σ b' (x i).1 / 2, 0) → z.2 = (x i).2 ∧ (offs b' z.1 = 1 / 2 ∨ offs b' (x i).1 + ρ ≤ offs b' z.1) := by
    rintro rfl
    have e2 : z.2 = (x i).2 := by rw [hz]; unfold partWay; simp
    have e1 : offs b' z.1 = offs b' (x i).1 + β * (1 / 2 - offs b' (x i).1) := by
      rw [hz]; unfold partWay; simp only; rw [offs_mix hb, half]
    refine ⟨e2, ?_⟩
    rcases hd with rfl | hd
    · left; rw [e1]; ring
    · right
      have e3 : Service.sqDist (x i) z = (offs b' z.1 - offs b' (x i).1) ^ 2 := by
        unfold Service.sqDist
        rw [e2, offs_end hb, offs_end hb]
        linear_combination (-(z.1 - (x i).1) ^ 2) * sign_sq hb
      rw [e3] at hd
      have := SevenCalledBack.root hρ (by rw [e1]; nlinarith) hd
      linarith
  rcases hB with ⟨h, ⟨-, q, hq, ⟨b'', hb'', hne, hw'', ho', h3, h4⟩, -⟩ | ⟨-, ⟨h5, -⟩ | ⟨h5, h6⟩⟩⟩ | ⟨h, ⟨h5, -⟩ | ⟨h5, ⟨-, h7⟩ | ⟨h6, -⟩⟩⟩
  · obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
    obtain ⟨g', hg', h7⟩ := ho b'' j ⟨hb'', hw''⟩ ho'
    have h8 := hw g' hg'
    change (x j).2 - (x i).2 ≤ w + 1 / 10 at h4
    linarith
  · linarith
  · exact key h6
  · have : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
    linarith
  · exact key h7
  · exact absurd ⟨lt_of_le_of_ne hP h, by linarith⟩ h6

end grid

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g q ν : Fin w.1.n}
  {s t u T T₁ N : ℕ} {a B H : ℝ}

/-! ## The way of a leader outwards -/

/-- Some follower is more than `3/4` below the leader `p`, place and target. -/
def Hangs (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (p : Fin w.1.n) (t : ℕ) : Prop :=
  ∃ g, Inner w.1.n (plc r α c t g).1 ∧ (plc r α c t g).2 + 3 / 4 < (plc r α c t p).2 ∧ (plc r α c t g).2 + 3 / 4 < (tgt r α c t p).2

/-- **What is known of a leader `p` with base `b`, inside or outside.**  Inside: if its target is on the base column or outside, it `Hangs`.  On the base column or outside: it does not come back, and
it `Hangs`; or place and target are more than `2/5` outside. -/
def Exits (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (p : Fin w.1.n) (t : ℕ) : Prop :=
  (offs b (plc r α c t p).1 < 0 ∧ (0 ≤ offs b (tgt r α c t p).1 → Hangs r α c p t)) ∨
    (0 ≤ offs b (plc r α c t p).1 ∧ offs b (plc r α c t p).1 ≤ offs b (tgt r α c t p).1 ∧ Hangs r α c p t) ∨
      (2 / 5 < offs b (plc r α c t p).1 ∧ 2 / 5 < offs b (tgt r α c t p).1)

/-- No follower has a target above its place. -/
def AllSink (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (t : ℕ) : Prop :=
  ∀ g, Inner w.1.n (plc r α c t g).1 → (tgt r α c t g).2 ≤ (plc r α c t g).2

/-- **A good return at `t`**: a leader exactly on its base column looks and has a good view; or all leaders are on their base columns at once. -/
def GoodReturn (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (t : ℕ) : Prop :=
  (∃ β p, Leads (plc r α c t) β p ∧ (plc r α c t p).1 = β ∧ r.Looks t p ∧ Snd w.1.col (plc r α c t) p) ∨ ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β

/-- The three facts together: they hold for a run from a rest inside up to the first good return (`tracked_on`). -/
structure Tracked (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop where
  sink : AllSink r α c t
  way : Exits r α c b l t
  way' : Exits r α c b' l' t

theorem Tracked.symm (h : Tracked r α c b b' l l' t) : Tracked r α c b' b l' l t := ⟨h.sink, h.way', h.way⟩

/-- **No homecoming** while one leader keeps `Exits`. -/
theorem Exits.no_home (D : Duo r α c e b b' l l') (J : Exits r α c b' l' t) : ¬ ∃ H, HomeX (plc r α c t) H := by
  rintro ⟨H, h1, h2, -⟩
  obtain ⟨⟨k1, k2⟩, k3⟩ := h2 b' l' (D.lead' t)
  rcases J with ⟨j, -⟩ | ⟨-, -, g, hg, j, -⟩ | ⟨j, -⟩
  · linarith
  · linarith [h1 g hg]
  · linarith

theorem Exits.low (J : Exits r α c b' l' t) (h : offs b' (plc r α c t l').1 = 2 / 5) :
    ∃ g, Inner w.1.n (plc r α c t g).1 ∧ (plc r α c t g).2 + 3 / 4 < (plc r α c t l').2 := by
  rcases J with ⟨j, -⟩ | ⟨-, -, g, hg, j, -⟩ | ⟨j, -⟩
  · linarith
  · exact ⟨g, hg, j⟩
  · linarith

theorem team_le (D : Duo r α c e b b' l l') (hin : ∀ β p, Leads (plc r α c t) β p → offs β (plc r α c t p).1 ≤ 0) : Team (plc r α c t) w.1.col e :=
  team_of (p := r.posAt t) D.n5 D.two w.2.2.2 (fun i => ((D.stay t).2 i).1) fun β q hq => by
    have h3 := hin β q hq
    have h4 := (SevenCalledBack.lead_offs hq (ne_zero D.n5 D.even hq.1)).1
    show Near (plc r α c t q).1 β
    unfold Near
    rw [← SevenOver.offs_abs]
    exact abs_lt.2 ⟨h4, by linarith⟩

/-- A follower that sinks. -/
theorem AllSink.fall (F : AllSink r α c t) (D : Duo r α c e b b' l l') (hg : Inner w.1.n (plc r α c t g).1) :
    (plc r α c (t + 1) g).2 ≤ (plc r α c t g).2 ∧ (tgt r α c t g).2 ≤ (plc r α c (t + 1) g).2 := by
  have h := F g hg
  rcases D.one t g with ⟨β, b0, b1, e1, -⟩ | ⟨-, -, e1, -⟩
  · have e3 : (plc r α c (t + 1) g).2 = (plc r α c t g).2 + β * ((tgt r α c t g).2 - (plc r α c t g).2) := by rw [e1]; rfl
    rw [e3]
    exact ⟨mix_le b0 b1 le_rfl h, le_mix b0 b1 h le_rfl⟩
  · rw [e1]; exact ⟨le_rfl, h⟩

/-- **Followers only go down**, up to the first good return, also when a leader is outside. -/
theorem sink_step (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hH : ¬ ∃ H, HomeX (plc r α c t) H) (hB : ¬ GoodReturn r α c t) (F : AllSink r α c t) : AllSink r α c (t + 1) := by
  have D := O.duo
  intro g hg'
  have hg := D.inner t hg'
  rcases D.one t g with ⟨-, -, -, -, e2⟩ | ⟨hl, -, e2, hT⟩
  · rw [e2]; exact (F.fall D hg).2
  rw [e2]
  by_cases hout : ∃ β p, Leads (plc r α c t) β p ∧ 0 < offs β (plc r α c t p).1
  · obtain ⟨β, p, hp, ho⟩ := hout
    have hβ := ne_zero D.n5 D.even hp.1
    rcases rule_foll D.n5 (D.cells t) hg hT with ⟨-, h⟩ | ⟨h, h', -⟩ | ⟨-, h | h⟩
    · rw [h]
    · exact absurd ⟨h, h'⟩ (O.no_wait ht)
    · rw [h]
    · refine absurd ?_ (h.1 β p hp).1
      unfold Outside
      rw [ite_eq_right hβ, ← offs_end hβ]; exact ho
  · have hin : ∀ β p, Leads (plc r α c t) β p → offs β (plc r α c t p).1 ≤ 0 := fun β p hp => not_lt.1 fun h => hout ⟨β, p, hp, h⟩
    rcases SevenSeenService.foll_look (team_le D hin) (O.no_wait ht) hH hg.foll hT with h | h | ⟨-, -, -, -, -, -, -, -, -, -, -, -, m3⟩
    · rw [h]
    · exact absurd (.inr h) hB
    · exact m3

/-- **One event for a leader**, up to the first good return and while `N + 3` epochs of an open run are left: `Exits` lasts; a leader on its base column or outside does not come back inside, and
from its next *Look* on its target is strictly outside. -/
theorem exits_step (O : Opn r α c e b b' l l' T) (hn : 6 ≤ w.1.n) (hB0 : 0 ≤ B) (hR : ∀ t ≤ T, Rel r α c B l t ∧ Rel r α c B l' t)
    (hN : B + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α)) (hE : r.EpochsBetween (N + 2 + 1) (t + 1) T) (S : Tracked r α c b b' l l' t)
    (hB : ¬ GoodReturn r α c t) : Exits r α c b' l' (t + 1) ∧ (0 ≤ offs b' (plc r α c t l').1 → 0 ≤ offs b' (plc r α c (t + 1) l').1 ∧
      (0 < offs b' (tgt r α c t l').1 ∨ r.Looks t l' → 0 < offs b' (tgt r α c (t + 1) l').1)) := by
  have D := O.duo
  have hT' := epochs_le hE
  have hρ := D.step_pos
  obtain ⟨F, J₀, J⟩ := S
  have hH := J.no_home D
  by_cases hl : r.Looks t l'
  · -- a *Look*
    obtain ⟨e1, e2, hT⟩ := D.look hl
    have hW := O.no_wait (t := t) (by omega)
    unfold Exits Hangs
    rw [e2]
    by_cases hS : Snd w.1.col (plc r α c t) l'
    · have hin : ∀ β p, Leads (plc r α c t) β p → offs β (plc r α c t p).1 ≤ 0 := fun β p hp =>
        not_lt.1 fun h => out_not_snd hp h (ne_zero D.n5 D.even hp.1) l' hS
      have ret : 0 ≤ offs b' (plc r α c t l').1 → False := fun h =>
        hB (.inl ⟨b', l', D.lead' t, SevenOver.offs_zero (le_antisymm (hin b' l' (D.lead' t)) h), hl, hS⟩)
      refine ⟨?_, fun h => (ret h).elim⟩
      rcases J with ⟨j1, -⟩ | ⟨j1, -⟩ | ⟨j1, -⟩
      · refine .inl ⟨j1, fun h0 => ?_⟩
        by_cases hz : tgt r α c (t + 1) l' = plc r α c t l'
        · rw [hz] at h0; linarith
        have Tm := team_le D hin
        have FF := fan_of Tm D.even hn (D.lead' t).1 D.b0'
        obtain ⟨X, q, hq, σ, σ', s0, s1, s0', s1', h1, h2, -, -, hgo⟩ :=
          ride_of Tm Tm D.even (D.lead' t) D.b0' hρ hT hS hin j1 hz (y := fun g => (plc r α c t g).2) fun _ _ => rfl
        obtain ⟨p1, p2⟩ := FF.pos q hq
        have p3 := FF.norm q hq
        have p4 := FF.row q hq
        have k1 : -offs b' (tgt r α c (t + 1) l').1 = σ' * inA w.1.col (plc r α c t) b' q := h2.1
        have k2 : (plc r α c t l').2 = X - σ * sigD w.1.col (plc r α c t) b' q := h1.2
        have k3 : (tgt r α c (t + 1) l').2 = X - σ' * sigD w.1.col (plc r α c t) b' q := h2.2
        have k4 : σ' = 0 := le_antisymm (by by_contra h; nlinarith [mul_pos (not_le.1 h) p1]) s0'
        have k5 : sigD w.1.col (plc r α c t) b' q ≤ 1 / 3 := by nlinarith
        have k6 : σ * sigD w.1.col (plc r α c t) b' q ≤ 1 / 3 := by nlinarith
        rcases hgo with ⟨h, -⟩ | ⟨-, h, -⟩
        · linarith
        · have hf := (mem_half.1 hq).1
          simp only at h
          rw [k4] at k3
          exact ⟨q, fun β hβ hw => Tm.not_foll ⟨hβ, hw⟩ hf, by linarith, by linarith⟩
      · exact (ret j1).elim
      · exact (ret (by linarith)).elim
    · have lost : ∀ W, ((∃ g, Inner w.1.n (plc r α c t g).1 ∧ (plc r α c t g).2 = W) ∧ ∀ g, Inner w.1.n (plc r α c t g).1 → W ≤ (plc r α c t g).2) →
          (plc r α c t l').2 ≤ W - 2 * (palette w.1.col).card - 2 → False := fun W hW1 h =>
        O.finished_end hB0 hR hl hH hS (.inr ⟨W, hW1, .inl h⟩) hN hE
      -- more than `2/5` outside
      have far5 : 2 / 5 < offs b' (plc r α c t l').1 → offs b' (tgt r α c (t + 1) l').1 = offs b' (plc r α c t l').1 := fun h5 => by
        obtain ⟨W, hW1, hW2, o₁, h₁, β, -, -, hA, e3, -, -⟩ := O.bad_look (by omega) hl hH hS
        rcases hA with ⟨k, -⟩ | ⟨k, -⟩ | ⟨k, -⟩ | ⟨-, -, k, -⟩
        · linarith
        · linarith
        · exact (lost W ⟨hW1, hW2⟩ k).elim
        · rw [e3, k]; ring
      rcases J with ⟨j1, -⟩ | ⟨j1, -, g, hg, g1, -⟩ | ⟨j1, -⟩
      · refine ⟨.inl ⟨j1, fun h0 => ?_⟩, fun h => absurd j1 (not_lt.2 h)⟩
        obtain ⟨W, ⟨⟨g, hg, hgW⟩, hW'⟩, c1 | ⟨c1, -, c3⟩ | ⟨c1, -⟩⟩ := break_in D.n5 (D.lead' t) D.b0' hT (by linarith) hH hW hS
        · exact (lost W ⟨⟨g, hg, hgW⟩, hW'⟩ c1).elim
        · exact ⟨g, hg, by linarith, by linarith⟩
        · rw [c1] at h0; linarith
      · rcases le_or_gt (offs b' (plc r α c t l').1) (2 / 5) with h5 | h5
        · obtain ⟨k1, k2⟩ := out_only D.n5 (D.lead' t) D.b0' hρ hT h5 hH hW hS hg g1 fun β p hp h => by
            rcases D.third hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [h1, h2] at h; rw [h2]; exact J₀.low h
            · rw [h1, h2] at h; exact ⟨g, hg, by rw [h2]; exact g1⟩
          have k3 : offs b' (plc r α c t l').1 ≤ offs b' (tgt r α c (t + 1) l').1 ∧ 0 < offs b' (tgt r α c (t + 1) l').1 := by
            rcases k2 with k2 | k2 <;> constructor <;> linarith
          exact ⟨.inr (.inl ⟨j1, k3.1, g, hg, g1, by rw [k1]; exact g1⟩), fun _ => ⟨j1, fun _ => k3.2⟩⟩
        · have := far5 h5
          exact ⟨.inr (.inr ⟨h5, by rw [this]; exact h5⟩), fun _ => ⟨j1, fun _ => by rw [this]; linarith⟩⟩
      · have := far5 j1
        exact ⟨.inr (.inr ⟨j1, by rw [this]; exact j1⟩), fun h => ⟨h, fun _ => by rw [this]; linarith⟩⟩
  · -- a move
    rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨h, -⟩
    swap
    · exact absurd h hl
    have o1 : offs b' (plc r α c (t + 1) l').1 = offs b' (plc r α c t l').1 + β * (offs b' (tgt r α c t l').1 - offs b' (plc r α c t l').1) := by
      rw [e1]; exact offs_mix D.b0' _ _ _
    have v1 : (plc r α c (t + 1) l').2 = (plc r α c t l').2 + β * ((tgt r α c t l').2 - (plc r α c t l').2) := by rw [e1]; rfl
    have hang : Hangs r α c l' t → Hangs r α c l' (t + 1) := fun ⟨g, hg, g1, g2⟩ => by
      have h := (F.fall D hg).1
      have := lt_mix b0 b1 g1 g2
      exact ⟨g, D.inner (t + 1) hg, by rw [v1]; linarith, by rw [e2]; linarith⟩
    unfold Exits
    rw [o1, e2]
    rcases J with ⟨j1, j2⟩ | ⟨j1, j2, j3⟩ | ⟨j1, j2⟩
    · refine ⟨?_, fun h => absurd j1 (not_lt.2 h)⟩
      by_cases h : offs b' (plc r α c t l').1 + β * (offs b' (tgt r α c t l').1 - offs b' (plc r α c t l').1) < 0
      · exact .inl ⟨h, fun h' => hang (j2 h')⟩
      · have h0 : 0 ≤ offs b' (tgt r α c t l').1 := not_lt.1 fun h' => h (mix_lt b0 b1 j1 h')
        exact .inr (.inl ⟨not_lt.1 h, mix_le b0 b1 (by linarith) le_rfl, hang (j2 h0)⟩)
    · exact ⟨.inr (.inl ⟨le_mix b0 b1 j1 (j1.trans j2), mix_le b0 b1 j2 le_rfl, hang j3⟩), fun _ =>
        ⟨le_mix b0 b1 j1 (j1.trans j2), fun h => h.resolve_right hl⟩⟩
    · exact ⟨.inr (.inr ⟨lt_mix b0 b1 j1 j2, j2⟩), fun _ => ⟨le_mix b0 b1 (by linarith) (by linarith), fun _ => by linarith⟩⟩

/-- **`Tracked` lasts up to the first good return**, while `N + 3` epochs of an open run are left. -/
theorem tracked_on (O : Opn r α c e b b' l l' T) (hn : 6 ≤ w.1.n) (hB0 : 0 ≤ B) (hR : ∀ t ≤ T, Rel r α c B l t ∧ Rel r α c B l' t)
    (hN : B + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α)) (hE : r.EpochsBetween (N + 2 + 1) T₁ T) (S : Tracked r α c b b' l l' s)
    (hB : ∀ t, s ≤ t → t < T₁ → ¬ GoodReturn r α c t) : ∀ t, s ≤ t → t ≤ T₁ → Tracked r α c b b' l l' t := by
  have hT := epochs_le hE
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact fun _ => S
  | succ t ht ih =>
    intro h
    have K := ih (by omega)
    have hE' := epochs_earlier (show t + 1 ≤ T₁ by omega) hE
    exact ⟨sink_step O (by omega) (K.way'.no_home O.duo) (hB t ht (by omega)) K.sink,
      (exits_step O.symm hn hB0 (fun t ht => (hR t ht).symm) hN hE' K.symm (hB t ht (by omega))).1, (exits_step O hn hB0 hR hN hE' K (hB t ht (by omega))).1⟩

/-- **A leader on its base column or outside, without a good return, ends the start**: an open run has less than `N + 4` more epochs before its last `N + 3`. -/
theorem out_end (O : Opn r α c e b b' l l' T) (hn : 6 ≤ w.1.n) (hB0 : 0 ≤ B) (hR : ∀ t ≤ T, Rel r α c B l t ∧ Rel r α c B l' t)
    (hN : B + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α)) (hE : r.EpochsBetween (N + 2 + 1) T₁ T) (S : Tracked r α c b b' l l' s)
    (hB : ∀ t, s ≤ t → t < T₁ → ¬ GoodReturn r α c t) (h0 : 0 ≤ offs b' (plc r α c s l').1) (E : r.EpochsBetween (N + 2 + 1 + 1) s T₁) : False := by
  have D := O.duo
  have hT := epochs_le hE
  obtain ⟨u, E₁, u', E₂, E₃⟩ := E
  have g3 := epochs_le E₃
  have g1 : s ≤ u := epochs_le (a := 1) ⟨u, E₁, le_rfl⟩
  have g2 : u ≤ u' := epochs_le (a := 1) ⟨u', E₂, le_rfl⟩
  have K := tracked_on O hn hB0 hR hN hE S hB
  have step := fun t (h1 : s ≤ t) (h2 : t < T₁) => (exits_step O hn hB0 hR hN (epochs_earlier (show t + 1 ≤ T₁ by omega) hE) (K t h1 h2.le) (hB t h1 h2)).2
  have pos : ∀ t, s ≤ t → t ≤ T₁ → 0 ≤ offs b' (plc r α c t l').1 := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => h0
    | succ t ht ih => exact fun h => (step t ht (by omega) (ih (by omega))).1
  have a1 : 0 < offs b' (tgt r α c u l').1 := SevenCalledBack.after (P := fun t => 0 < offs b' (tgt r α c t l').1) E₁ l' fun t h1 h2 h =>
    (step t h1 (by omega) (pos t h1 (by omega))).2 h
  have a2 : ∀ t, u ≤ t → t ≤ T₁ → 0 < offs b' (tgt r α c t l').1 := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => a1
    | succ t ht ih => exact fun h => (step t (by omega) (by omega) (pos t (by omega) (by omega))).2 (.inl (ih (by omega)))
  have a3 : 0 < offs b' (plc r α c u' l').1 := SevenCalledBack.after (P := fun t => 0 < offs b' (plc r α c t l').1) E₂ l' fun t h1 h2 h => by
    have h3 := a2 t h1 (by omega)
    rcases D.one t l' with ⟨β, b0, b1, e1, -⟩ | ⟨-, e1, e2, -⟩
    · rcases h with h | h
      · have o1 : offs b' (plc r α c (t + 1) l').1 = offs b' (plc r α c t l').1 + β * (offs b' (tgt r α c t l').1 - offs b' (plc r α c t l').1) := by
          rw [e1]; exact offs_mix D.b0' _ _ _
        rw [o1]; exact lt_mix b0 b1 h h3
      · obtain ⟨e1, e2, -⟩ := D.look h
        rw [e2, ← e1]; exact h3
    · rw [e2, ← e1]; exact h3
  exact (O.mono hT).outside_end hB0 (fun t ht => hR t (ht.trans hT)) ⟨a3, a2 u' g2 g3⟩ (fun t h1 h2 => (K t (by omega) h2).way'.no_home D) hN E₃

/-- **Item 4 up to the first good return: no dive on the base column** (`SevenLooseBreak.Plumb`). -/
theorem no_plumb (O : Opn r α c e b b' l l' T) (hn : 6 ≤ w.1.n) (hB0 : 0 ≤ B) (hR : ∀ t ≤ T, Rel r α c B l t ∧ Rel r α c B l' t)
    (hN : B + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α)) (hE : r.EpochsBetween (N + 2 + 1) (t + 1) T) (S : Tracked r α c b b' l l' t)
    (hB : ¬ GoodReturn r α c t) (hl : r.Looks t l') : ¬ Plumb r α c b' l' t := by
  rintro ⟨h1, h2, -⟩
  have h3 := ((exits_step O hn hB0 hR hN hE S hB).2 h1.ge).2 (.inr hl)
  rw [h2, h1] at h3
  exact h3.false

/-! ## The invariant of a half, with pending moves -/

/-- **What a half keeps**, places and targets of one moment: for its nearest follower `ν`, `Fit` while the others rest, or `Kept`. -/
def HalfKept (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' : ℝ) (l' : Fin w.1.n) (t : ℕ) : Prop :=
  ∃ ν a, Nearest (plc r α c t) w.1.col b' ν a ∧
    ((FitAt r α c b' l' t ν a t ∧ ∀ g ∈ halfOf (plc r α c t) b', g ≠ ν → tgt r α c t g = plc r α c t g) ∨ KeptAt r α c b' l' ν a t)

theorem halfOf_eq (D : Duo r α c e b b' l l') (W : Beside r α c b b' l l' s T) (h1 : s ≤ t) (h2 : t ≤ T) : halfOf (plc r α c t) b' = halfOf (plc r α c s) b' := by
  ext g
  rw [same_half (W.team D le_rfl (h1.trans h2)) (W.team D h1 h2), mem_half]

theorem folls_eq (D : Duo r α c e b b' l l') : folls (plc r α c t) = folls (plc r α c s) := by
  ext g
  rw [mem_folls, mem_folls]
  exact ⟨D.inner s, D.inner t⟩

theorem sigNum_eq {n m : ℕ} {x x' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {g₀ : Fin n} (h : (x' g₀).1 = (x g₀).1) :
    sigD col x' b g₀ = sigD col x b g₀ ∧ inA col x' b g₀ = inA col x b g₀ := by
  unfold inA sigA sigD signalFor
  rw [h]; exact ⟨rfl, rfl⟩

theorem nearest_eq (D : Duo r α c e b b' l l') (W : Beside r α c b b' l l' s T) (h1 : s ≤ t) (h2 : t ≤ T) (V : Nearest (plc r α c s) w.1.col b' ν a) :
    Nearest (plc r α c t) w.1.col b' ν a := by
  have hh := halfOf_eq D W h1 h2
  have hc : ∀ g ∈ halfOf (plc r α c s) b', (plc r α c t g).1 = (plc r α c s g).1 := fun g hg => (half_at D W h1 h2 hg).2.2.2
  refine ⟨by rw [hh]; exact V.mem, fun g hg hne => ?_, ?_, fun g hg hne => ?_⟩
  · rw [hh] at hg
    have := V.min g hg hne
    unfold far at this ⊢
    rwa [hc ν V.mem, hc g hg]
  · rw [(sigNum_eq (hc ν V.mem)).1, (sigNum_eq (hc ν V.mem)).2, hc ν V.mem]; exact V.own
  · rw [hh] at hg
    rw [hc g hg]; exact V.oth g hg hne

theorem other_ex (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (W : Beside r α c b b' l l' s s) (ν : Fin w.1.n) : ∃ q ∈ halfOf (plc r α c s) b', q ≠ ν := by
  obtain ⟨ν₁, a₁, V₁, q₁, hq₁, hne⟩ := nearest_ex (W.team D le_rfl le_rfl) (D.cells s) hn D.even (D.lead' s).1
  by_cases h : q₁ = ν
  · exact ⟨ν₁, V₁.mem, fun h' => hne (h.trans h'.symm)⟩
  · exact ⟨q₁, hq₁, h⟩

/-- A call of another follower than the nearest one, in a half that is `HalfKept`: now it is `Kept`. -/
theorem kept_of_call (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (W : Beside r α c b b' l l' s T) (hs : s ≤ T) (V : Nearest (plc r α c s) w.1.col b' ν a)
    (hg : g ∈ halfOf (plc r α c s) b') (hne : g ≠ ν) (hC : SevenLooseCut.Called r α c s g) (K : FitAt r α c b' l' s ν a s ∨ KeptAt r α c b' l' ν a s) :
    KeptAt r α c b' l' ν a s := by
  rcases K with K | K
  · obtain ⟨k1, k2⟩ := far_call D hn W V le_rfl hs hg hne hC
    obtain ⟨-, k3, k4⟩ := K.mark k2 k1
    exact ⟨k1, k3, k2, k4 k2⟩
  · exact K

/-- **`HalfKept` lasts** while its leader is inside and the other leader is inside or on its base column. -/
theorem halfKept_step (O : Opn r α c e b b' l l' T) (hn : 6 ≤ w.1.n) (hB0 : 0 ≤ B) (hR : ∀ t ≤ T, Rel r α c B l t ∧ Rel r α c B l' t) (W : Beside r α c b b' l l' s T₁)
    (hN : B + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α)) (hE : r.EpochsBetween (N + 2 + 1) T₁ T) (hs : s < T₁) (F : AllSink r α c s)
    (K : HalfKept r α c b' l' s) : HalfKept r α c b' l' (s + 1) := by
  have D := O.duo
  have hT := epochs_le hE
  obtain ⟨ν, a, V, K⟩ := K
  have hν := half_at D W le_rfl (by omega) V.mem
  have hh := halfOf_eq D W (t := s + 1) (by omega) (by omega)
  have key : (FitAt r α c b' l' s ν a (s + 1) ∧ ∀ g ∈ halfOf (plc r α c s) b', g ≠ ν → tgt r α c (s + 1) g = plc r α c (s + 1) g) ∨ KeptAt r α c b' l' ν a (s + 1) := by
    by_cases hc : ∃ g ∈ halfOf (plc r α c s) b', g ≠ ν ∧ SevenLooseCut.Called r α c s g
    · obtain ⟨g, hg, hne, hC⟩ := hc
      exact .inr (kept_step O hn hB0 hR W hN hE V le_rfl hs (F ν hν.1) (kept_of_call D hn W (by omega) V hg hne hC (K.imp_left And.left)))
    rcases K with ⟨K, hw⟩ | K
    · obtain ⟨q, hq⟩ := other_ex D hn (W.mono le_rfl (by omega)) ν
      exact .inl (fit_step O hn hB0 hR W hN hE V hq le_rfl hs F hw (fun g hg hne h => hc ⟨g, hg, hne, h⟩) K)
    · exact .inr (kept_step O hn hB0 hR W hN hE V le_rfl hs (F ν hν.1) K)
  refine ⟨ν, a, nearest_eq D W (by omega) (by omega) V, key.imp_left fun ⟨K, hw⟩ => ⟨?_, by rw [hh]; exact hw⟩⟩
  have hc : (plc r α c (s + 1) ν).1 = (plc r α c s ν).1 := D.column (s + 1) hν.1
  unfold FitAt at K ⊢
  rw [hh, folls_eq D (t := s + 1) (s := s), (sigNum_eq hc).1, (sigNum_eq hc).2]
  exact K

/-- **A half with a shallow pending call is `HalfKept`**: the leader and the other followers rest, these are at a height `X` or low on their rows, and the target of the nearest one is at least
`1` above its row under `X`. -/
theorem half_of_shallow {X : ℝ} (V : Nearest (plc r α c s) w.1.col b' ν a) (hl : tgt r α c s l' = plc r α c s l')
    (hw : ∀ g ∈ halfOf (plc r α c s) b', g ≠ ν → tgt r α c s g = plc r α c s g)
    (hX : ∀ q ∈ halfOf (plc r α c s) b', q ≠ ν → (plc r α c s q).2 = X ∨ ((plc r α c s q).2 = X - below w.1.col q ∧ (plc r α c s q).2 + 3 / 4 < (plc r α c s l').2))
    (h1 : (plc r α c s ν).2 ≤ X) (h2 : (plc r α c s l').2 ≤ X) (h3 : X - below w.1.col ν + 1 ≤ (tgt r α c s ν).2) : HalfKept r α c b' l' s := by
  refine ⟨ν, a, V, .inl ⟨?_, hw⟩⟩
  unfold FitAt
  rw [hl]
  exact ⟨.inr ⟨le_rfl, le_rfl, fun h => absurd h (lt_irrefl _)⟩, fun _ h => ⟨h, h, id⟩, fun _ _ _ h => h, fun _ => .inr ⟨X, hX, h1, h2, .inl h3⟩⟩

theorem half_of_rest (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (W : Within r α c b b' l l' s s) (h0 : tgt r α c s = plc r α c s) : HalfKept r α c b' l' s := by
  obtain ⟨ν, a, V, -⟩ := nearest_ex (W.team D le_rfl le_rfl) (D.cells s) hn D.even (D.lead' s).1
  refine ⟨ν, a, V, .inl ⟨?_, fun g _ _ => by rw [h0]⟩⟩
  unfold FitAt
  rw [h0]
  exact ⟨.inr ⟨le_rfl, le_rfl, fun h => absurd h (lt_irrefl _)⟩, fun _ h => ⟨h, h, id⟩, fun _ _ _ h => h, fun h => absurd h (lt_irrefl _)⟩

/-- **The invariant**, about places and targets of one moment only, with pending moves allowed: `Tracked`, and `HalfKept` for both halves. -/
structure PendingOrder (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop where
  track : Tracked r α c b b' l l' t
  half : HalfKept r α c b l t
  half' : HalfKept r α c b' l' t

theorem PendingOrder.symm (h : PendingOrder r α c b b' l l' t) : PendingOrder r α c b' b l' l t := ⟨h.track.symm, h.half', h.half⟩

/-- A rest with both leaders inside is `PendingOrder`. -/
theorem pendingOrder_of_rest (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (W : Within r α c b b' l l' s s) (h0 : tgt r α c s = plc r α c s) : PendingOrder r α c b b' l l' s := by
  obtain ⟨w1, w2⟩ := W s le_rfl le_rfl
  exact ⟨⟨fun g _ => by rw [h0], .inl ⟨w1, fun h => by rw [h0] at h; linarith⟩, .inl ⟨w2, fun h => by rw [h0] at h; linarith⟩⟩,
    half_of_rest D.symm hn W.symm h0, half_of_rest D hn W h0⟩

theorem Within.no_return (D : Duo r α c e b b' l l') (W : Within r α c b b' l l' s T) (h1 : s ≤ t) (h2 : t ≤ T) : ¬ GoodReturn r α c t := by
  have key : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β → False := fun β p hp h => by
    have := SevenLooseCut.Within.all D W h1 h2 β p hp
    rw [h, SevenOver.offs_self] at this
    exact this.false
  rintro (⟨β, p, hp, h, -⟩ | h)
  · exact key β p hp h
  · exact key b' l' (D.lead' t) (h b' l' (D.lead' t))

/-- **`PendingOrder` lasts while both leaders are inside**, while `N + 3` epochs of an open run are left. -/
theorem pendingOrder_on (O : Opn r α c e b b' l l' T) (hn : 6 ≤ w.1.n) (hB0 : 0 ≤ B) (hR : ∀ t ≤ T, Rel r α c B l t ∧ Rel r α c B l' t) (W : Within r α c b b' l l' s T₁)
    (hN : B + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α)) (hE : r.EpochsBetween (N + 2 + 1) T₁ T) (K : PendingOrder r α c b b' l l' s) :
    ∀ t, s ≤ t → t ≤ T₁ → PendingOrder r α c b b' l l' t := by
  have hT := epochs_le hE
  have S := tracked_on O hn hB0 hR hN hE K.track fun t h1 h2 => Within.no_return O.duo W h1 (by omega)
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact fun _ => K
  | succ t ht ih =>
    intro h
    have K := ih (by omega)
    have W' := W.mono ht le_rfl
    exact ⟨S _ (by omega) h, halfKept_step O.symm hn hB0 (fun t ht => (hR t ht).symm) (beside_of_within W'.symm) hN hE (by omega) K.track.sink K.half,
      halfKept_step O hn hB0 hR (beside_of_within W') hN hE (by omega) K.track.sink K.half'⟩

/-- **The nearest follower of a half is not called after another one before `T₁`**, if both leaders are inside up to `T₁` and the run stays open up to `T`, `N + 3` epochs after `T₁`; from any time at which the places and targets are `PendingOrder` (`near_first` asks for a rest).  The follower `ν` is the
nearest one of its half, and there is another one. -/
theorem near_not_after (O : Opn r α c e b b' l l' T) (hn : 6 ≤ w.1.n) (hB0 : 0 ≤ B) (hR : ∀ t ≤ T, Rel r α c B l t ∧ Rel r α c B l' t) (W : Within r α c b b' l l' s T₁)
    (hN : B + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α)) (hE : r.EpochsBetween (N + 2 + 1) T₁ T) (K : PendingOrder r α c b b' l l' s) (hs : s ≤ T₁) :
    ∃ ν ∈ halfOf (plc r α c s) b', (∀ g ∈ halfOf (plc r α c s) b', g ≠ ν → far (plc r α c s) b' ν < far (plc r α c s) b' g) ∧ (∃ q ∈ halfOf (plc r α c s) b', q ≠ ν) ∧
      ∀ u g t, s ≤ u → g ∈ halfOf (plc r α c s) b' → g ≠ ν → SevenLooseCut.Called r α c u g → u ≤ t → t < T₁ → ¬ SevenLooseCut.Called r α c t ν := by
  have D := O.duo
  have hT := epochs_le hE
  have WB := beside_of_within W
  obtain ⟨ν, a, V, -⟩ := K.half'
  refine ⟨ν, V.mem, V.min, other_ex D hn (WB.mono le_rfl (by omega)) ν, fun u g t h1 hg hne hC h2 h3 => ?_⟩
  have Ku := pendingOrder_on O hn hB0 hR W hN hE K u h1 (by omega)
  obtain ⟨ν', a', V', K'⟩ := Ku.half'
  have hh := halfOf_eq D WB h1 (by omega : u ≤ T₁)
  have V₂ := nearest_eq D WB h1 (by omega) V
  obtain rfl : ν' = ν := by
    by_contra h
    exact lt_asymm (V'.min ν V₂.mem (Ne.symm h)) (V₂.min ν' V'.mem h)
  have W' := WB.mono h1 (le_refl T₁)
  have C := kept_of_call D hn W' (by omega) V' (by rw [hh]; exact hg) hne hC (K'.imp_left And.left)
  exact kept_no_call D W' V' h2 (by omega) (kept_on O hn hB0 hR W' hN hE V' le_rfl (Ku.track.sink ν' (half_at D W' le_rfl (by omega) V'.mem).1) C t h2 h3)

/-- **Item 2, the bound from a time with pending moves.**  Every even team of at least six robots, from any time `s` at which places and targets are `PendingOrder`: within `bound` epochs the start is
over, or a leader is on its base column or outside.  (`SevenLooseHalves.over_or_out` is the case of a rest.) -/
theorem over_or_out_pending (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (K : PendingOrder r α c b b' l l' s)
    (hE : r.EpochsBetween (bound w.1.n (palette w.1.col).card (δ / α) H N) s T) :
    (∃ u ≤ T, Over r α c u) ∨ ∃ t, s ≤ t ∧ t ≤ T ∧ (0 ≤ offs b (plc r α c t l).1 ∨ 0 ≤ offs b' (plc r α c t l').1) := by
  by_contra hno
  obtain ⟨hO, hx⟩ := not_or.1 hno
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun t ht h => hO ⟨t, ht, h⟩⟩
  obtain ⟨hB0, hR⟩ := O.rels hH
  have W : Within r α c b b' l l' s T := fun t h1 h2 => ⟨not_le.1 fun h => hx ⟨t, h1, h2, .inl h⟩, not_le.1 fun h => hx ⟨t, h1, h2, .inr h⟩⟩
  have hN' : H + 4 * (palette w.1.col).card + 5 + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α) := by linarith
  unfold bound at hE
  obtain ⟨T₁, E₁, E₂⟩ := epochs_add _ hE
  generalize hM : (calls w.1.n (palette w.1.col).card (δ / α) + 1) * span w.1.n (palette w.1.col).card (δ / α) H N + 1 = M at E₁
  rw [show 3 * M = M + (M + M) by ring] at E₁
  obtain ⟨u₁, F₁, E₁⟩ := epochs_add _ E₁
  obtain ⟨u₂, F₂, F₃⟩ := epochs_add _ E₁
  have g1 := epochs_le F₁
  have g2 := epochs_le F₂
  have g3 := epochs_le F₃
  have g4 := epochs_le E₂
  have W₁ := W.mono (le_refl s) g4
  -- in each block one half is fully called
  have block : ∀ a z, s ≤ a → a ≤ z → z ≤ T₁ → r.EpochsBetween M a z → ∃ β, (β = b ∨ β = b') ∧ ∀ g ∈ halfOf (plc r α c s) β, ∃ t, a ≤ t ∧ t < z ∧ SevenLooseCut.Called r α c t g := by
    intro a z h1 h2 h3 hE'
    rw [← hM] at hE'
    rcases over_or_all_called D hn hF hH hN hE' with ⟨t, h4, h5⟩ | ⟨t, h4, h5, h6⟩ | ⟨β, hβ, h⟩
    · exact absurd ⟨t, by omega, h5⟩ hO
    · exact absurd ⟨t, by omega, by omega, h6⟩ hx
    · refine ⟨β, hβ, fun g hg => ?_⟩
      rcases hβ with rfl | rfl
      · obtain ⟨i1, i2, -⟩ := half_at D.symm (beside_of_within W.symm) h1 (by omega) hg
        exact h g i1 i2
      · obtain ⟨i1, i2, -⟩ := half_at D (beside_of_within W) h1 (by omega) hg
        exact h g i1 i2
  -- the same half cannot be fully called twice
  have one : ∀ β, (β = b ∨ β = b') → ∀ a z a' z', s ≤ a → z ≤ a' → z' ≤ T₁ → (∀ g ∈ halfOf (plc r α c s) β, ∃ t, a ≤ t ∧ t < z ∧ SevenLooseCut.Called r α c t g) →
      (∀ g ∈ halfOf (plc r α c s) β, ∃ t, a' ≤ t ∧ t < z' ∧ SevenLooseCut.Called r α c t g) → False := by
    intro β hβ a z a' z' h1 h2 h3 h4 h5
    obtain ⟨ν, hν, ⟨q, hq, hne⟩, hk⟩ : ∃ ν ∈ halfOf (plc r α c s) β, (∃ q ∈ halfOf (plc r α c s) β, q ≠ ν) ∧
        ∀ u g t, s ≤ u → g ∈ halfOf (plc r α c s) β → g ≠ ν → SevenLooseCut.Called r α c u g → u ≤ t → t < T₁ → ¬ SevenLooseCut.Called r α c t ν := by
      rcases hβ with rfl | rfl
      · obtain ⟨ν, hν, -, h⟩ := near_not_after O.symm hn hB0 (fun t ht => (hR t ht).symm) W₁.symm hN' E₂ K.symm (by omega)
        exact ⟨ν, hν, h⟩
      · obtain ⟨ν, hν, -, h⟩ := near_not_after O hn hB0 hR W₁ hN' E₂ K (by omega)
        exact ⟨ν, hν, h⟩
    obtain ⟨t, t1, t2, t3⟩ := h4 q hq
    obtain ⟨t', t1', t2', t3'⟩ := h5 ν hν
    exact hk t q t' (by omega) hq hne t3 (by omega) (by omega) t3'
  obtain ⟨β₁, k1, c1⟩ := block s u₁ le_rfl g1 (by omega) F₁
  obtain ⟨β₂, k2, c2⟩ := block u₁ u₂ g1 g2 (by omega) F₂
  obtain ⟨β₃, k3, c3⟩ := block u₂ T₁ (by omega) g3 le_rfl F₃
  by_cases h12 : β₁ = β₂
  · subst h12; exact one β₁ k1 _ _ _ _ le_rfl le_rfl (by omega) c1 c2
  by_cases h23 : β₂ = β₃
  · subst h23; exact one β₂ k2 _ _ _ _ g1 le_rfl le_rfl c2 c3
  have h13 : β₁ = β₃ := by
    rcases k1 with rfl | rfl <;> rcases k2 with rfl | rfl <;> rcases k3 with rfl | rfl <;> first
      | rfl
      | exact absurd rfl h12
      | exact absurd rfl h23
  subst h13
  exact one β₁ k1 _ _ _ _ le_rfl g2 le_rfl c1 c3

/-- The number of epochs until the start is over or a good return is seen. -/
def boundReturn (n κ : ℕ) (ρ H : ℝ) (N : ℕ) : ℕ := bound n κ ρ H N + (N + 2 + 1 + 1) + (N + 2 + 1)

/-- **Items 2 and 3: what follows when a leader is on its base column or outside.**  Every even team of at least six robots, from any `PendingOrder` time `s`: within `boundReturn` epochs the start is
over, or there is a good return.  A leader that only passes its base column, or goes outside, does not come back. -/
theorem over_or_return (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (K : PendingOrder r α c b b' l l' s)
    (hE : r.EpochsBetween (boundReturn w.1.n (palette w.1.col).card (δ / α) H N) s T) :
    (∃ u ≤ T, Over r α c u) ∨ ∃ t, s ≤ t ∧ t < T ∧ GoodReturn r α c t := by
  by_contra hno
  obtain ⟨hO, hx⟩ := not_or.1 hno
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun t ht h => hO ⟨t, ht, h⟩⟩
  obtain ⟨hB0, hR⟩ := O.rels hH
  have hN' : H + 4 * (palette w.1.col).card + 5 + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α) := by linarith
  unfold boundReturn at hE
  obtain ⟨T₁, E₁, E₂⟩ := epochs_add _ hE
  obtain ⟨T₀, E₀, E₁⟩ := epochs_add _ E₁
  have g1 := epochs_le E₀
  have g2 := epochs_le E₁
  have g3 := epochs_le E₂
  have hB : ∀ t, s ≤ t → t < T₁ → ¬ GoodReturn r α c t := fun t h1 h2 h => hx ⟨t, h1, by omega, h⟩
  have S := tracked_on O hn hB0 hR hN' E₂ K.track hB
  rcases over_or_out_pending D hn hF hH hN K E₀ with ⟨u, h1, h2⟩ | ⟨t, h1, h2, h3 | h3⟩
  · exact hO ⟨u, by omega, h2⟩
  · exact out_end O.symm hn hB0 (fun t ht => (hR t ht).symm) hN' E₂ (S t h1 (by omega)).symm (fun t' h4 h5 => hB t' (by omega) h5) h3 (epochs_earlier h2 E₁)
  · exact out_end O hn hB0 hR hN' E₂ (S t h1 (by omega)) (fun t' h4 h5 => hB t' (by omega) h5) h3 (epochs_earlier h2 E₁)

/-! ## From the start of a run -/

theorem start_pendingOrder (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (W : Within r α c b b' l l' 0 0) :
    PendingOrder r α c b b' l l' 0 :=
  pendingOrder_of_rest D hn W (by unfold tgt plc; rw [(SevenFirstTargets.start_framed D.adm D.n5 hF).2])

/-- **The invariant holds in every run from a frame with both leaders inside**, as long as they stay inside, up to the last `N + 3` epochs of an open run. -/
theorem start_pendingOrder_on (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hO : ∀ u ≤ T, ¬ Over r α c u) (W : Within r α c b b' l l' 0 T₁)
    (hE : r.EpochsBetween (N + 2 + 1) T₁ T) : ∀ t ≤ T₁, PendingOrder r α c b b' l l' t := by
  have O : Opn r α c e b b' l l' T := ⟨D, hF, hO⟩
  obtain ⟨hB0, hR⟩ := O.rels hH
  exact fun t ht => pendingOrder_on O hn hB0 hR W (by linarith) hE (start_pendingOrder D hn hF (W.mono le_rfl (Nat.zero_le _))) t (Nat.zero_le _) ht

/-- **From the start of a run with both leaders inside**: within `boundReturn` epochs the start is over or there is a good return. -/
theorem start_over_or_return (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (W : Within r α c b b' l l' 0 0)
    (hE : r.EpochsBetween (boundReturn w.1.n (palette w.1.col).card (δ / α) H N) 0 T) : (∃ u ≤ T, Over r α c u) ∨ ∃ t < T, GoodReturn r α c t :=
  (over_or_return D hn hF hH hN (start_pendingOrder D hn hF W) hE).imp_right fun ⟨t, _, h1, h2⟩ => ⟨t, h1, h2⟩

end runs

end SevenLoosePending

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
