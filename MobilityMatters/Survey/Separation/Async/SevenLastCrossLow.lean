module

public import MobilityMatters.Survey.Separation.Async.SevenLastCross

@[expose] public section

/-!
# Even teams, a last step with one follower pending: the foreign colour

Hub task 7704, after 7698 (`SevenLastCross.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without
memory in the asynchronous scheduler (ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **This is a partial result: case D of
`SevenLastPending.over_or_left` gets smaller, but it does not disappear.**  Even teams with `n ≥ 8`; `n = 6` is not treated.

In case D a follower `g` is called at the first last step `t`, all leaders are on their base columns with their targets, and all followers beside `f` rest.  `g` reads the level `X` and takes the
colour `a` for its own; all followers beside `f` and `g` have the colour `a`, and `R` is the row of `a` under `X`.

## Results

1. **All followers rest and only a leader has an old target: closed in full.**  This was the second alternative of case D; it always has a foreign reading.  The start is over in time.
2. **Foreign reading (`a` is not the colour of `g`), `f` pending: closed if `f` has no old target at `s`, or looks between `s` and `t`.**  No condition on the ranks or on the colours of the leaders
   (`Present`) is needed any more, and it does not matter whether the way of `f` comes to `R` or to its own row under `R`.
3. **From `LooseOrder` with no old target of a follower** (`over_or_left_low_of_still`), for example from a rest with no leader outside: in case D `g` reads its true colour, and what
   `SevenLastCross.true_narrow` says holds.
4. **From every `LooseOrder`** (`over_or_left_low`): case D is a true reading, or a foreign reading with one more special state (D2): `f` has the colour `a`, it had its old target at `s` and did not
   look since, and the leader of its half is exactly at `R`.

## Why

* **A leader high or low** (`over_of_foreign_shun`).  Suppose that a leader, place and target, is more than `3/4` above `R`, or under `R`.  A service or a homecoming needs this leader at `R`, or on the
  home line to `R`, since some follower that calls nobody is exactly at `R`.  While there is none, the leader stays away (`Shun`): from above it goes only level outwards (`level_or_waits`), or it waits at `2/5`
  with the other leader at `2/5` too, which would be over; from more than `2/5` outside it comes back only under `R`; and from under `R` it does not go up.  `g` is far off its row, so no final view is good
  (`no_good_off`).  So no view is ever good, and `SevenLastMono.blind_end` ends the start.  The way of `f` plays no part.
* **All followers rest.**  `HalfKept` says that the leader of each half is high, or its target is not above its place (`high_or_sink`).  In the second case, for both leaders, the proof for a start at
  rest works with these old targets (`over_of_one_row`), if the others are on one row with one colour; if not, `SevenLastMono.over_of_foreign_open` applies.
* **`f` pending.**  By `HalfKept` the leader of the half of `f` is high, low, or exactly at `R` (`high_low_or_flat`).  The third case needs an old call: go back to the last *Look* of `f`.  The leader was then
  strictly under a level `X₀`, and a follower `k` of the half that is at `R` at `t` was at `X₀` or on its row under `X₀`.  So the leader was under `R`, or more than `3/4` above it, and this lasts to `t`
  (`lead_not_flat`).

## Status

`D : Duo` is an admitted run of an even team with its two leaders; `O : Opn` is `D` with a frame and no `Over` up to `T`.  *Bounds* are `hF : IsFrame`, `hH : Low`, `hN`, `hJ` (lower bounds for `N`, `J`).
*Home* is `hb`: all leaders are on their base columns at `t`, with their targets there, which may be old.  *Order* is `JK` (`Indoors` and `LooseOrder` at all times from `s` to `t`) and `first` (no last step
from `s` to `t`, `t` not counted).  *Foreign* is `V : Views` (what `g` reads) and `ha` (`a` is not the colour of `g`).  *Others* is `rest` (all followers beside `f` rest) and `one` (those beside `f` and `g` have the
colour `a`).  Every time bound is a number of epochs `hE`.

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_or_left_low`** | `D`, `8 ≤ n`, Bounds, `K : LooseOrder` at `s`, `hE` (`leftEpochs` epochs up to `T`): over, or one of the cases A, B, C, or D1 (true reading, `f` pending), or D2 | PROVED here, over time |
| **`over_or_left_low_of_still`** | the same, and `still` (no follower has an old target at `s`): over, or A, B, C, or a true reading with `f` of rank 1, the others of rank 2, and the target of `f` above its row under `R` and at most at `R + 1/4` | PROVED here, over time |
| **`over_of_foreign_cross`** | `D`, `8 ≤ n`, Bounds, `s ≤ t`, Order, Home, `hc` (`g` is called at `t`), `hf`, `hfg` (`f` is another follower), `rest`, Foreign, `C : Crosses`, `hE`: over, or D2 | PROVED here, over time |
| **`over_of_foreign_shun`** | `D`, `8 ≤ n`, Bounds, Home, `hf`, `hg`, `hfg`, `hl` (`g` looks at `t`), Others, `sink` (the target of `f` is not above its place), Foreign, `hR` (`R` is the row of `a` under `X`), `Z` (the leader `l'`, place and target, is over `R + 3/4`, or under `R`), `hE` | PROVED here, over time |
| **`over_of_one_row`** | `D`, `8 ≤ n`, Bounds, `rest` (all followers), `hb` (leaders on their base columns), `hs` (their targets are there and not above their places), `hg`, `hl`, Foreign, `one` and `lev` (the followers beside `g` have the colour `a` and one height), `hE` | PROVED here, over time |
| `over_or_begins_of_old` | as `over_of_one_row`, fewer epochs: over, or a service begins while the target of `g` is off the row | PROVED here, over time |
| `foreign_half` | as `over_of_foreign_cross` with `one` for `C`, `hO` (never over up to `T`), `f` in the half of `l'`, `pend` (its target is under its place): the state D2 | PROVED here, over time |
| `lead_not_flat` | `O`, `s₀ < t ≤ T`; from `s₀` to `t`: `Indoors`, `AllSink`, `HalfKept` for `l'`; `nl` (no last step at `s₀`), `hl`, `quiet` (`f` looks at `s₀` and not again before `t`), `V`, `hf` (`f` in the half of `l'`), `pend`, `hR`, and `hk`, `kf`, `k0` (another follower `k` of the half is at `R` at `t`) | PROVED here, over time |
| `high_low_or_flat` | `D`, `8 ≤ n`, `Indoors` and `HalfKept` for `l'` at `t`, `l'` on its base column, Foreign, `one`, `f` in the half of `l'`, `hfg`, `pend`, `hR` | PROVED here, one state |
| `high_or_sink` | `HalfKept` for `l'` at `t`, `V`, `hR` | PROVED here, one state |
| `reach_views`; `beside_not_above`, `half_steady` | `V`, a follower; a team, even, `8 ≤ n`, `V`, `one` | PROVED here, one view |
| `blur_next`, `shun_next`, `edge_next`, `far_next` | one event, the views before it are `Quiet` (for the last two: no homecoming, and no good view of `l'`), and the state itself; `O` or `D`; for `shun_next` a follower at most at `R` | PROVED here, one event |
| `shun_quiet` | `O`, `Crowd`, `Blur`, `Shun`, `g` at least `3/4` off its row, a follower `k` that is on its row, at `R` | PROVED here, one state |
| `level_or_waits`, `no_good_off` | one view; the hypotheses are in the statements | PROVED here, one view |
| `falls_from`, `row_stays_from` | as `SevenLastMono.falls_on`, `SevenLastHeld.stays_on_row`, without a full rest | PROVED here, over time |
| `blur_home`, `mix_gt`, `mix_under`, `mix_from`, `leftEpochs_eq`, `more_le` | small helpers | PROVED here |
| Cases A, B, C of `SevenLastPending.over_or_left` | | OPEN, not treated here |
| Case D1 (true reading) | | OPEN |
| Case D2 (foreign reading, `f` not called since `s`, leader at `R`) | | OPEN; does not occur if no follower has an old target at `s` |

`over_or_left_low` and `over_or_left_low_of_still` keep the conjunct of `over_or_left` that `Indoors` and `LooseOrder` hold from `s` to `t` if no leader has its target outside at `t`
(`SevenLastCross.over_or_left_of_still` dropped it).  `Blur` and `Shun` are used only inside the proofs; no result is stated with them except the steps above.  All of this is proof; no simulation and no
search was run for this file.

**Not covered here.**

* **A, B, C** as in `SevenLastPending.lean`: a last step of the second kind only; a leader with an old target off its base column; two or more followers with old targets.
* **D1, true colour.**  `f` has an old target and `g` reads its true colour.  From `still` there are two colours, `f` alone has rank 1 among the followers, and its target is above its row under `R` and at most
  at `R + 1/4`.  This is what `SevenLastCross.true_narrow` left, and nothing is added here: what is missing is why both leaders are not at `R` when `f` is there.  Without `still` only `Crosses` is known.
* **D2.**  `g` reads the foreign colour `a`, and `f` has the colour `a`; `f` had an old target at `s` already and did not look before `t`; the place of `f` is at most at `R`, and its target is at least `1`
  above its row under `R`; the leader of its half is exactly at `R`, with a target not above `R`.  So the assumption `still` is not dropped in full.  Whether a run from a start comes to such a state is not decided.
* `n = 6` (`SevenLastSixAway.over_or_left6` has the same cases): with six robots there are only two followers beside `f` and `g`, and the proofs use three.
* Odd teams; a start with a leader outside; the correctness of the whole program and the headline row.

No run that is never over is excluded in the open cases, and none is given.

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

namespace SevenLastCrossLow

open Settle (Cells)
open SevenSpan (plc tgt)
open SevenReturns (offs_mix offs_end offs_half sign_sq)
open SevenOver (HomeX WaitX)
open SevenMixed (Duo Turn Snd)
open SevenRowGroups (ne_zero offs_base)
open SevenSeenInside (seenBy final_near)
open SevenSeenOver (lev_gap)
open SevenLooseBreak (Low Opn)
open SevenLoosePending (team_le AllSink HalfKept)
open SevenLooseInner (LastStep Indoors LooseOrder)
open SevenLooseHalt (inner_of ne_of)
open SevenLastFalls (Views Lost gap_eq look_read rk_close)
open SevenHaltSix (Rim at_home rim_base foll_ne)
open SevenLastPending (Crosses Present Tame First tame_look wild_look final_zero tame_views depth crowd_eight)
open SevenSeenService (halfOf mem_half below)
open SevenLooseHalves (Nearest FitAt KeptAt Lie)
open SevenLastMono (Drift drift_home stay_or_home rim_quiet blind_end service_good service_home lost_close foreign_far views_row others_frozen service_of_good over_of_restGood
  rest_or_under Under Below over_of_quiet sunkEpochs home_in team_in)
open SevenLastHeld (row_read Base8 NextToBase Begins OnRow under_ends begins_of_onRow)
open SevenLastCross (half_other tgt_quiet sinks)

/-! ## One view -/

section grid

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {M : Finset (Fin n)} {b β β' ρ Ξ : ℝ} {i g k p q : Fin n} {z : ℝ × ℝ}

/-- **A leader at most `2/5` outside, more than `3/4` above some follower, breaks level, or it is exactly `2/5` outside and so is another leader**, in a view that is not good.
`SevenLoosePending.out_only` has a hypothesis on the other leader instead. -/
theorem level_or_waits (hn : 5 ≤ n) (hl : Leads x b i) (hb : b ≠ 0) (hT : Turn col x i ρ z) (hP : offs b (x i).1 ≤ 2 / 5) (hH : ¬ ∃ H, HomeX x H)
    (hWt : ¬ ∃ h, WaitX x h) (hS : ¬ Snd col x i) (hg : Inner n (x g).1) (hlow : (x g).2 + 3 / 4 < (x i).2) :
    z.2 = (x i).2 ∨ offs b (x i).1 = 2 / 5 ∧ ∃ β j, Leads x β j ∧ β ≠ b ∧ offs β (x j).1 = 2 / 5 := by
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
  have h1 : w ≤ (x g).2 - (x i).2 := by
    have hgi : g ≠ i := fun h => hg b' hb' (h ▸ hw')
    exact hlow' _ (inner_tidy (hQ.mem hgi) hg) hg.foll
  have key : t = (b' + outward σ b' (x i).1 / 2, 0) → z.2 = (x i).2 := by
    rintro rfl
    rw [hz]; unfold partWay; simp
  rcases hB with ⟨h, ⟨-, q, hq, ⟨b'', hb'', hne, hw'', ho', -, -⟩, -⟩ | ⟨-, ⟨h5, -⟩ | ⟨h5, h6⟩⟩⟩ | ⟨h, ⟨h5, -⟩ | ⟨h5, ⟨-, h7⟩ | ⟨h6, -⟩⟩⟩
  · obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
    exact .inr ⟨h, b'', j, ⟨hb'', hw''⟩, hne, ho'⟩
  · linarith
  · exact .inl (key h6)
  · have : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
    linarith
  · exact .inl (key h7)
  · exact absurd ⟨lt_of_le_of_ne hP h, by linarith⟩ h6

/-- **No leader has a good view while some leader is not on the row of a follower `k` that is exactly on its row**, all leaders on their base columns: the followers outside `M` are near their
rows, and one follower `g` of `M` is far off its row and more than `1/4` below `Ξ`. -/
theorem no_good_off (h : Team x col e) (ho : ¬ Odd n) (home : ∀ b l, Leads x b l → (x l).1 = b) (C : SevenLastPending.Crowd M x)
    (near : ∀ j, j ∉ M → Foll n (x j).1 → |gap col x Ξ j| ≤ 1 / 4) (hk : Foll n (x k).1) (k0 : gap col x Ξ k = 0) (hg : Foll n (x g).1) (far : 3 / 4 ≤ |gap col x Ξ g|)
    (low : (x g).2 < Ξ - 1 / 4) (hq : Leads x β' q) (off : (x q).2 ≠ (x k).2) (hp : Leads x β p) : ¬ Snd col x p := by
  rintro ⟨a, ha, -, X, hX | hX⟩
  · have good : ∀ k, Foll n (x k).1 → (x k).2 = X ∨ gap col x X k = 0 := fun k hk => service_good h hp hX hk fun b q hq _ => home b q hq
    have e1 : (x q).2 = X := congrArg Prod.snd (service_home h hp hX hq (home β' q hq))
    rcases good k hk with h1 | h1
    · exact off (e1.trans h1.symm)
    · obtain rfl : X = Ξ := by rw [gap_eq] at h1 k0; linarith
      rcases good g hg with h2 | h2
      · linarith
      · rw [h2, abs_zero] at far; norm_num at far
  · obtain ⟨j, hjf, hj, j0⟩ := final_zero h ho C hp hX
    have j1 := abs_le.1 (near j hjf hj)
    have f1 := final_near hX (inner_of h hg) (ne_of h hg hp)
    rw [lev_gap, SevenHaltSix.gap_shift (Ξ := Ξ)] at f1
    obtain ⟨f1, f2⟩ := abs_le.1 f1
    rw [SevenHaltSix.gap_shift (Ξ := Ξ)] at j0
    have : |gap col x Ξ g| ≤ 1 / 2 := abs_le.2 ⟨by linarith [j1.1], by linarith [j1.2]⟩
    linarith

end grid

/-! ## A leader that is never on the row of the others at the right moment -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' H X R Ξ D₀ : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f g k : Fin w.1.n} {a : Fin w.1.m}
  {s s₀ t T J N : ℕ} {M : Finset (Fin w.1.n)} {d : Fin w.1.n → ℝ} {x₀ : Fin w.1.n → ℝ × ℝ}

/-- **What lasts while the views are `Quiet`**: `SevenLastPending.Scatter` without `Barred`, with a floor for the places of `M`, and `g` has landed. -/
structure Blur (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' g : Fin w.1.n) (M : Finset (Fin w.1.n)) (Ξ D₀ : ℝ) (d : Fin w.1.n → ℝ)
    (x₀ : Fin w.1.n → ℝ × ℝ) (t : ℕ) : Prop where
  tame : ∀ i, i ∉ M → Inner w.1.n (plc r α c t i).1 → Tame M w.1.col x₀ i (gap w.1.col (plc r α c t) Ξ i) ∧ Tame M w.1.col x₀ i ((tgt r α c t i).2 - rowOf w.1.col Ξ i)
  lost : ∀ f ∈ M, Lost w.1.col f (d f) ((tgt r α c t f).2 - rowOf w.1.col Ξ f)
  land : Lost w.1.col g (d g) (gap w.1.col (plc r α c t) Ξ g)
  low : ∀ f ∈ M, (plc r α c t f).2 < Ξ - 1 / 4 ∧ (tgt r α c t f).2 < Ξ - 1 / 4
  floor : ∀ f ∈ M, -D₀ - 1 / 2 ≤ gap w.1.col (plc r α c t) Ξ f
  rim : Rim r α c b l t
  rim' : Rim r α c b' l' t

/-- What the places look like while both leaders are exactly on their base columns. -/
theorem blur_home (D : Duo r α c e b b' l l') (tm₀ : Team x₀ w.1.col e) (S : Blur r α c b b' l l' g M Ξ D₀ d x₀ t) (h1 : offs b (plc r α c t l).1 = 0)
    (h2 : offs b' (plc r α c t l').1 = 0) : Team (plc r α c t) w.1.col e ∧ (∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) ∧
      ∀ j, j ∉ M → Foll w.1.n (plc r α c t j).1 → Tame M w.1.col (plc r α c t) j (gap w.1.col (plc r α c t) Ξ j) := by
  have K := at_home (Ξ := Ξ) (K := fun _ _ => True) D (fun _ _ => ⟨trivial, trivial⟩) h1 h2
  exact ⟨K.team, K.home, fun j hjf hj => (S.tame j hjf (inner_of K.team hj)).1.same tm₀ K.team ((tm₀.same_foll K.team).1 hj)⟩

/-- **One event keeps `Blur`** while the views are `Quiet`. -/
theorem blur_next (O : Opn r α c e b b' l l' T) (tm₀ : Team x₀ w.1.col e) (C : ∀ t, SevenLastPending.Crowd M (plc r α c t)) (hM : ∀ f ∈ M, Inner w.1.n (plc r α c 0 f).1)
    (hd : ∀ f ∈ M, -D₀ ≤ d f) (hg : g ∈ M) (ht : t ≤ T) (S : Blur r α c b b' l l' g M Ξ D₀ d x₀ t) (Q : SevenLastMono.Quiet r α c l l' t) :
    Blur r α c b b' l l' g M Ξ D₀ d x₀ (t + 1) := by
  have D := O.duo
  have stay : ∀ {i}, Inner w.1.n (plc r α c t i).1 → Turn w.1.col (plc r α c t) i (δ / α) (tgt r α c (t + 1) i) →
      tgt r α c (t + 1) i = plc r α c t i ∨ offs b (plc r α c t l).1 = 0 ∧ offs b' (plc r α c t l').1 = 0 := stay_or_home O ht S.rim S.rim'
  have shift : ∀ {β i}, plc r α c (t + 1) i = partWay (plc r α c t i) (tgt r α c t i) β → gap w.1.col (plc r α c (t + 1)) Ξ i =
      gap w.1.col (plc r α c t) Ξ i + β * ((tgt r α c t i).2 - rowOf w.1.col Ξ i - gap w.1.col (plc r α c t) Ξ i) := fun e1 => by
    unfold gap; rw [e1]; show _ + _ * (_ - _) - _ = _; ring
  have lostf : ∀ f ∈ M, Lost w.1.col f (d f) ((tgt r α c (t + 1) f).2 - rowOf w.1.col Ξ f) ∧ ((plc r α c (t + 1) f).2 < Ξ - 1 / 4 ∧ (tgt r α c (t + 1) f).2 < Ξ - 1 / 4) ∧
      -D₀ - 1 / 2 ≤ gap w.1.col (plc r α c (t + 1)) Ξ f := by
    intro f hfM
    have low := S.low f hfM
    have fl := S.floor f hfM
    rcases D.one t f with ⟨β, b0, b1, e1, e2⟩ | ⟨-, e0, e2, hT⟩
    · have h1 := (S.lost f hfM).close
      have h2 := hd f hfM
      rw [e2, shift e1]
      refine ⟨S.lost f hfM, ⟨?_, low.2⟩, ?_⟩
      · rw [e1]
        show (plc r α c t f).2 + β * ((tgt r α c t f).2 - (plc r α c t f).2) < _
        rcases b1.eq_or_lt with rfl | b1
        · linarith [low.2]
        · nlinarith [mul_nonneg b0 (sub_nonneg.2 low.2.le), mul_pos (sub_pos.2 b1) (sub_pos.2 low.1)]
      · have h3 : -D₀ - 1 / 2 ≤ (tgt r α c t f).2 - rowOf w.1.col Ξ f := by linarith
        nlinarith [mul_nonneg b0 (sub_nonneg.2 h3), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 fl)]
    · rw [e2]
      have hf := D.inner t (hM f hfM)
      rcases stay hf hT with h | ⟨z1, z2⟩
      · rw [h]
        exact ⟨by rw [← e0]; exact S.lost f hfM, ⟨low.1, low.1⟩, fl⟩
      · obtain ⟨tm, home, hK⟩ := blur_home D tm₀ S z1 z2
        have := wild_look tm D.even (C t) hf.foll hfM hT home hK (d := d f) (by have := S.lost f hfM; rw [e0] at this; exact this) low.1
        exact ⟨this.1, ⟨low.1, this.2⟩, fl⟩
  refine ⟨fun i hif hi' => ?_, fun f hf => (lostf f hf).1, ?_, fun f hf => (lostf f hf).2.1, fun f hf => (lostf f hf).2.2, rim_quiet D.symm S.rim ⟨Q.1, Q.2.1⟩,
    rim_quiet D S.rim' ⟨Q.1, Q.2.2⟩⟩
  · have hi := D.inner t hi'
    obtain ⟨k1, k2⟩ := S.tame i hif hi
    rcases D.one t i with ⟨β, b0, b1, e1, e2⟩ | ⟨-, -, e2, hT⟩
    · rw [e2, shift e1]
      exact ⟨k1.mix k2 b0 b1, k2⟩
    · rw [e2]
      refine ⟨k1, ?_⟩
      rcases stay hi hT with h | ⟨z1, z2⟩
      · rw [h]; exact k1
      · obtain ⟨tm, home, hK⟩ := blur_home D tm₀ S z1 z2
        exact (tame_look tm D.even (C t) hi.foll hif hT home hK).same tm tm₀ hi.foll
  · rcases D.one t g with ⟨β, b0, b1, e1, -⟩ | ⟨-, -, e2, -⟩
    · rw [shift e1]; exact S.land.mix (S.lost g hg) b0 b1
    · rw [e2]; exact S.land

/-- **A leader that is not at home on the height `R` when the others are**, place and target: higher than `R + 3/4`; or more than `2/5` outside; or at least `2/5` outside, and the other
leader too; or lower than `R`. -/
def Shun (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (R : ℝ) (t : ℕ) : Prop :=
  (R + 3 / 4 < (plc r α c t l').2 ∧ R + 3 / 4 < (tgt r α c t l').2) ∨ (2 / 5 < offs b' (plc r α c t l').1 ∧ 2 / 5 < offs b' (tgt r α c t l').1) ∨
    ((2 / 5 ≤ offs b' (plc r α c t l').1 ∧ 2 / 5 ≤ offs b' (tgt r α c t l').1) ∧ 2 / 5 ≤ offs b (plc r α c t l).1 ∧ 2 / 5 ≤ offs b (tgt r α c t l).1) ∨
    ((plc r α c t l').2 < R ∧ (tgt r α c t l').2 < R)

theorem mix_gt {y v v' β : ℝ} (h : y < v) (h' : y < v') (b0 : 0 ≤ β) (b1 : β ≤ 1) : y < v + β * (v' - v) := by
  rcases b1.eq_or_lt with rfl | b1
  · linarith
  · nlinarith [mul_nonneg b0 (sub_nonneg.2 h'.le), mul_pos (sub_pos.2 b1) (sub_pos.2 h)]

theorem mix_under {y v v' β : ℝ} (h : v < y) (h' : v' < y) (b0 : 0 ≤ β) (b1 : β ≤ 1) : v + β * (v' - v) < y := by
  have := mix_gt (y := -y) (v := -v) (v' := -v') (by linarith) (by linarith) b0 b1
  linarith

theorem mix_from {y v v' β : ℝ} (h : y ≤ v) (h' : y ≤ v') (b0 : 0 ≤ β) (b1 : β ≤ 1) : y ≤ v + β * (v' - v) := by
  nlinarith [mul_nonneg b0 (sub_nonneg.2 h'), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h)]

/-- **A leader at least `2/5` outside has its target there**, for ever while it has no good view and nobody is called home. -/
theorem edge_next (D : Duo r α c e b b' l l') (h : 2 / 5 ≤ offs b' (plc r α c t l').1 → 2 / 5 ≤ offs b' (tgt r α c t l').1)
    (hB : (¬ ∃ H, HomeX (plc r α c t) H) ∧ ¬ Snd w.1.col (plc r α c t) l') :
    2 / 5 ≤ offs b' (plc r α c (t + 1) l').1 → 2 / 5 ≤ offs b' (tgt r α c (t + 1) l').1 := by
  rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e2, -⟩
  · have e3 : offs b' (plc r α c (t + 1) l').1 = offs b' (plc r α c t l').1 + β * (offs b' (tgt r α c t l').1 - offs b' (plc r α c t l').1) := by
      rw [e1]; exact offs_mix D.b0' _ _ _
    rw [e2, e3]
    intro h1
    by_contra h2
    have h3 := not_le.1 fun h4 => h2 (h h4)
    exact absurd (mix_under h3 (not_le.1 h2) b0 b1) (not_lt.2 h1)
  · rw [e2]
    intro h1
    have := (D.bad_mono hl hB).1
    rwa [min_eq_left h1] at this

theorem far_next (D : Duo r α c e b b' l l') (h : 2 / 5 ≤ offs b' (plc r α c t l').1 ∧ 2 / 5 ≤ offs b' (tgt r α c t l').1)
    (hB : (¬ ∃ H, HomeX (plc r α c t) H) ∧ ¬ Snd w.1.col (plc r α c t) l') :
    2 / 5 ≤ offs b' (plc r α c (t + 1) l').1 ∧ 2 / 5 ≤ offs b' (tgt r α c (t + 1) l').1 := by
  have h1 : 2 / 5 ≤ offs b' (plc r α c (t + 1) l').1 := by
    rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e2, -⟩
    · rw [e1]
      show _ ≤ offs b' (_ + β * (_ - _))
      rw [offs_mix D.b0']; exact mix_from h.1 h.2 b0 b1
    · rw [e2]; exact h.1
  exact ⟨h1, edge_next D (fun _ => h.2) hB h1⟩

/-- **One event keeps `Shun`** while the views are `Quiet` and some follower is at most at `R`. -/
theorem shun_next (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (Q : SevenLastMono.Quiet r α c l l' t) (hk : Inner w.1.n (plc r α c t k).1) (kR : (plc r α c t k).2 ≤ R)
    (E : 2 / 5 ≤ offs b (plc r α c t l).1 → 2 / 5 ≤ offs b (tgt r α c t l).1) (S : Shun r α c b b' l l' R t) : Shun r α c b b' l l' R (t + 1) := by
  have D := O.duo
  have hB := And.intro Q.1 Q.2.2
  rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e0, e2, hT⟩
  · have e3 : offs b' (plc r α c (t + 1) l').1 = offs b' (plc r α c t l').1 + β * (offs b' (tgt r α c t l').1 - offs b' (plc r α c t l').1) := by
      rw [e1]; exact offs_mix D.b0' _ _ _
    have e4 : (plc r α c (t + 1) l').2 = (plc r α c t l').2 + β * ((tgt r α c t l').2 - (plc r α c t l').2) := by rw [e1]; rfl
    rcases S with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact .inl ⟨by rw [e4]; exact mix_gt h1 h2 b0 b1, by rw [e2]; exact h2⟩
    · exact .inr (.inl ⟨by rw [e3]; exact mix_gt h1 h2 b0 b1, by rw [e2]; exact h2⟩)
    · exact .inr (.inr (.inl ⟨far_next D h1 hB, far_next D.symm h2 ⟨Q.1, Q.2.1⟩⟩))
    · exact .inr (.inr (.inr ⟨by rw [e4]; exact mix_under h1 h2 b0 b1, by rw [e2]; exact h2⟩))
  -- a leader more than `2/5` outside goes level to `2/5`, under `R`, or down on its column
  have beyond : 2 / 5 < offs b' (plc r α c t l').1 → Shun r α c b b' l l' R (t + 1) := by
    intro h1
    obtain ⟨g', hg', hmin⟩ := (SevenLooseHalves.folls (plc r α c t)).exists_min_image (fun i => (plc r α c t i).2) ⟨k, SevenLooseHalves.mem_folls.2 hk⟩
    have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
    have hW := hmin k (SevenLooseHalves.mem_folls.2 hk)
    obtain ⟨o₁, h₁, β, b0, b1, hA, z1, z2, -⟩ := SevenCalledBack.rule_break D.n5 (D.lead' t) D.b0' hT Q.1 (O.no_wait ht) Q.2.2
      ⟨g', SevenLooseHalves.mem_folls.1 hg', rfl⟩ fun i hi => hmin i (SevenLooseHalves.mem_folls.2 hi)
    rcases hA with ⟨h2, -⟩ | ⟨h2, -⟩ | ⟨h2, -, rfl⟩ | ⟨-, -, rfl, -⟩
    · linarith
    · linarith
    · refine .inr (.inr (.inr ⟨by rw [e2]; linarith, ?_⟩))
      rw [z2, sub_self, mul_zero, add_zero]; linarith
    · refine .inr (.inl ⟨by rw [e2]; exact h1, ?_⟩)
      rw [z1, sub_self, mul_zero, add_zero]; exact h1
  rcases S with ⟨h1, h2⟩ | ⟨h1, -⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases le_or_gt (offs b' (plc r α c t l').1) (2 / 5) with h3 | h3
    swap
    · exact beyond h3
    rcases level_or_waits D.n5 (D.lead' t) D.b0' hT h3 Q.1 (O.no_wait ht) Q.2.2 hk (by linarith) with h4 | ⟨h4, β, j, hj, hne, h5⟩
    · exact .inl ⟨by rw [e2]; exact h1, by rw [h4]; exact h1⟩
    · rcases D.third hj with ⟨rfl, rfl⟩ | ⟨rfl, -⟩
      · exact .inr (.inr (.inl ⟨far_next D ⟨h4.ge, by rw [e0]; exact h4.ge⟩ hB, far_next D.symm ⟨h5.ge, E h5.ge⟩ ⟨Q.1, Q.2.1⟩⟩))
      · exact absurd rfl hne
  · exact beyond h1
  · exact .inr (.inr (.inl ⟨far_next D h1 hB, far_next D.symm h2 ⟨Q.1, Q.2.1⟩⟩))
  · exact .inr (.inr (.inr ⟨by rw [e2]; exact h1, (D.bad_mono hl hB).2.trans_lt h1⟩))

/-- **While `Blur` and `Shun` hold the views are `Quiet`.** -/
theorem shun_quiet (O : Opn r α c e b b' l l' T) (tm₀ : Team x₀ w.1.col e) (C : SevenLastPending.Crowd M (plc r α c t)) (hg : g ∈ M) (hgi : Inner w.1.n (plc r α c t g).1) (far : 3 / 4 ≤ |d g|) (ht : t ≤ T)
    (S : Blur r α c b b' l l' g M Ξ D₀ d x₀ t) (hk : Inner w.1.n (plc r α c t k).1) (k0 : gap w.1.col (plc r α c t) Ξ k = 0) (kR : (plc r α c t k).2 = R)
    (Z : Shun r α c b b' l l' R t) : SevenLastMono.Quiet r α c l l' t := by
  have D := O.duo
  have good : ∀ p β, Leads (plc r α c t) β p → ¬ Snd w.1.col (plc r α c t) p := by
    intro p β hp hS
    have z1 : offs b (plc r α c t l).1 = 0 := le_antisymm (not_lt.1 fun h => SevenMixed.out_not_snd (D.lead t) h D.b0 p hS) S.rim.1
    have z2 : offs b' (plc r α c t l').1 = 0 := le_antisymm (not_lt.1 fun h => SevenMixed.out_not_snd (D.lead' t) h D.b0' p hS) S.rim'.1
    obtain ⟨tm, home, hK⟩ := blur_home D tm₀ S z1 z2
    refine no_good_off tm D.even home C (fun j h1 h2 => (hK j h1 h2).1) hk.foll k0 hgi.foll (S.land.far far) (S.low g hg).1 (D.lead' t) ?_ hp hS
    rw [kR]
    rcases Z with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨⟨h1, -⟩, -⟩ | ⟨h1, -⟩
    · exact fun h => by linarith
    · rw [z2] at h1; norm_num at h1
    · rw [z2] at h1; norm_num at h1
    · exact h1.ne
  refine ⟨?_, good l b (D.lead t), good l' b' (D.lead' t)⟩
  rintro ⟨H, h1, h2, -⟩
  obtain rfl : H = R := (h1 k hk).symm.trans kR
  obtain ⟨⟨a1, a2⟩, a3⟩ := h2 b' l' (D.lead' t)
  obtain ⟨⟨c1, c2⟩, c3⟩ := h2 b l (D.lead t)
  rcases Z with ⟨h3, -⟩ | ⟨h3, -⟩ | ⟨⟨h3, -⟩, h4, -⟩ | ⟨h3, -⟩
  · linarith
  · linarith
  · refine O.no_wait ht ⟨H + 1 / 10, fun β p hp => ?_, fun i hi => by rw [h1 i hi]; linarith⟩
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨by linarith, by rw [c3]; linarith⟩
    · exact ⟨by linarith, by rw [a3]; linarith⟩
  · linarith

/-- **A foreign colour read, and one leader high or low: the start is over in time**, even `n ≥ 8`, wherever the way of `f` goes.  All leaders are on their base columns with their targets, `g`
looks and takes the colour `a` for its own, which is not its colour; `f` may have an old target, not above its place; the other followers rest and have the colour `a`; `R` is their row under
`X`.  The leader `l'`, place and target, is more than `3/4` above `R`, or under `R`. -/
theorem over_of_foreign_shun (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hb : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) (hf : Inner w.1.n (plc r α c t f).1) (hg : Inner w.1.n (plc r α c t g).1)
    (hfg : f ≠ g) (hl : r.Looks t g) (rest : ∀ i, i ≠ f → Inner w.1.n (plc r α c t i).1 → tgt r α c t i = plc r α c t i) (sink : (tgt r α c t f).2 ≤ (plc r α c t f).2)
    (V : Views w.1.col (plc r α c t) g a X) (ha : a ≠ w.1.col g) (one : ∀ i, i ≠ f → i ≠ g → Inner w.1.n (plc r α c t i).1 → w.1.col i = a)
    (hR : R = row X (rk (palette w.1.col) a))
    (Z : (R + 3 / 4 < (plc r α c t l').2 ∧ R + 3 / 4 < (tgt r α c t l').2) ∨ ((plc r α c t l').2 < R ∧ (tgt r α c t l').2 < R))
    (hE : r.EpochsBetween (J + N + 4) t T) : ∃ u ≤ T, Over r α c u := by
  by_contra hO
  push Not at hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, hO⟩
  have hT := epochs_le hE
  have tm := team_le D fun β p hp => (by rw [(hb β p hp).1, offs_base (ne_zero D.n5 D.even hp.1)] : offs β (plc r α c t p).1 ≤ 0)
  obtain ⟨hB, hrel⟩ := O.rels hH
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have rkle : ∀ i, (rk (palette w.1.col) (w.1.col i) : ℝ) ≤ (palette w.1.col).card := fun i => by exact_mod_cast rk_le _ _
  have rkge : ∀ i, (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col i) := fun i => by exact_mod_cast rk_pos (mem_palette w.1.col i)
  have ra : (1 : ℝ) ≤ rk (palette w.1.col) a := by exact_mod_cast rk_pos V.mem
  have C := fun u => crowd_eight (t := u) D n8 f g
  have nM : ∀ {j}, j ∉ ({f, g} : Finset (Fin w.1.n)) ↔ j ≠ f ∧ j ≠ g := fun {j} => by simp [not_or]
  have eM : ∀ {j}, j ∈ ({f, g} : Finset (Fin w.1.n)) → j = f ∨ j = g := fun {j} h => by simpa using h
  have gM : g ∈ ({f, g} : Finset (Fin w.1.n)) := by simp
  have hMi : ∀ j ∈ ({f, g} : Finset (Fin w.1.n)), Inner w.1.n (plc r α c 0 j).1 := fun j hj => by
    rcases eM hj with rfl | rfl
    exacts [D.inner 0 hf, D.inner 0 hg]
  obtain ⟨k, hkM, hk, hkN⟩ := (C t).free tm D.even
  obtain ⟨kf, kg⟩ := nM.1 hkM
  have hki := inner_of tm hk
  have ck := one k kf kg hki
  have f1 := abs_le.1 (V.others f hfg hf.foll).1
  have g1 := abs_le.1 V.own.1
  have g0 : tgt r α c t g = plc r α c t g := (D.look hl).1
  have gfar := foreign_far V ha
  have g2 := abs_le.1 (lost_close V (.inl rfl))
  have fdep := depth O (D.inner 0 hf) t hT
  have k1 := rkle g
  have k2 := rkge g
  have k3 := rkge f
  have k4 : (rk (palette w.1.col) a : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast rk_le _ _
  have gl : (plc r α c t g).2 < X - 1 / 4 := by have := g1.2; unfold row at this; linarith
  have fl : (plc r α c t f).2 < X - 1 / 4 := by have := f1.2; rw [gap_eq] at this; linarith
  have B : Blur r α c b b' l l' g {f, g} X ((palette w.1.col).card + 1) (fun i => (tgt r α c t i).2 - rowOf w.1.col X i) (plc r α c t) t := by
    refine ⟨fun i hi hi' => ?_, fun i hi => .inl rfl, ?_, fun i hi => ?_, fun i hi => ?_, rim_base D.b0 (hb _ _ (D.lead t)).1 (hb _ _ (D.lead t)).2,
      rim_base D.b0' (hb _ _ (D.lead' t)).1 (hb _ _ (D.lead' t)).2⟩
    · have h1 := tame_views V gM hi hi'.foll
      rw [rest i (nM.1 hi).1 hi']; exact ⟨h1, h1⟩
    · exact .inl (by rw [g0]; rfl)
    · rcases eM hi with rfl | rfl
      · exact ⟨fl, sink.trans_lt fl⟩
      · rw [g0]; exact ⟨gl, gl⟩
    · rcases eM hi with rfl | rfl
      · linarith [f1.1]
      · linarith [g2.1]
  have hd : ∀ i ∈ ({f, g} : Finset (Fin w.1.n)), -(((palette w.1.col).card : ℝ) + 1) ≤ (tgt r α c t i).2 - rowOf w.1.col X i := fun i hi => by
    rcases eM hi with rfl | rfl
    · have h1 := f1.1
      have h2 : gap w.1.col (plc r α c t) X i = (plc r α c t i).2 - rowOf w.1.col X i := rfl
      linarith
    · rw [g0]
      have h2 : gap w.1.col (plc r α c t) X i = (plc r α c t i).2 - rowOf w.1.col X i := rfl
      linarith [g2.1]
  have base : ∀ {b l}, b ≠ 0 → (plc r α c t l).1 = b → 2 / 5 ≤ offs b (plc r α c t l).1 → 2 / 5 ≤ offs b (tgt r α c t l).1 := fun h0 h1 h2 => by
    rw [h1, offs_base h0] at h2; norm_num at h2
  have kk : ∀ {u}, Blur r α c b b' l l' g {f, g} X ((palette w.1.col).card + 1) (fun i => (tgt r α c t i).2 - rowOf w.1.col X i) (plc r α c t) u →
      gap w.1.col (plc r α c u) X k = 0 ∧ (plc r α c u k).2 = R := fun {u} S => by
    have h1 := (S.tame k hkM (D.inner u hki)).1.free hkN
    refine ⟨h1, ?_⟩
    rw [gap_eq, ck] at h1; rw [hR]; unfold row; linarith
  have key : ∀ τ, t ≤ τ → τ ≤ T → Blur r α c b b' l l' g {f, g} X ((palette w.1.col).card + 1) (fun i => (tgt r α c t i).2 - rowOf w.1.col X i) (plc r α c t) τ ∧
      Shun r α c b b' l l' R τ ∧ (2 / 5 ≤ offs b (plc r α c τ l).1 → 2 / 5 ≤ offs b (tgt r α c τ l).1) ∧ SevenLastMono.Quiet r α c l l' τ := by
    have quiet : ∀ {τ}, τ ≤ T → Blur r α c b b' l l' g {f, g} X ((palette w.1.col).card + 1) (fun i => (tgt r α c t i).2 - rowOf w.1.col X i) (plc r α c t) τ →
        Shun r α c b b' l l' R τ → SevenLastMono.Quiet r α c l l' τ := fun {τ} h1 S Z =>
      shun_quiet O tm (C τ) gM (D.inner τ hg) (by show 3 / 4 ≤ |(tgt r α c t g).2 - _|; rw [g0]; exact gfar) h1 S (D.inner τ hki) (kk S).1 (kk S).2 Z
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base =>
      intro _
      have Z' : Shun r α c b b' l l' R t := Z.imp id fun h => .inr (.inr h)
      exact ⟨B, Z', base D.b0 (hb _ _ (D.lead t)).1, quiet hT B Z'⟩
    | succ τ hτ ih =>
      intro h
      obtain ⟨S, Z, E, Q⟩ := ih (by omega)
      have S' := blur_next O tm C hMi hd gM (by omega) S Q
      have Z' := shun_next O (by omega) Q (D.inner τ hki) (kk S).2.le E Z
      exact ⟨S', Z', edge_next D.symm E ⟨Q.1, Q.2.1⟩, quiet h S' Z'⟩
  refine blind_end O hB hrel (N := N) (by linarith) (D.inner 0 hki) (F := X - 2 * (palette w.1.col).card - 2) (y := rowOf w.1.col X k) J t B.rim'
    (fun τ h1 h2 => ⟨(key τ h1 h2).2.2.2.1, (key τ h1 h2).2.2.2.2.2⟩) (fun τ h1 h2 i hi => ?_) (fun τ h1 h2 => ?_) ?_ (epochs_fewer hE (by omega))
  · have S := (key τ h1 h2).1
    have h3 := rkle i
    by_cases hiM : i ∈ ({f, g} : Finset (Fin w.1.n))
    · have h4 := S.floor i hiM
      rw [gap_eq] at h4; linarith
    · have h4 := (abs_le.1 (S.tame i hiM hi).1.1).1
      rw [gap_eq] at h4; linarith
  · have S := (key τ h1 h2).1.tame k hkM (D.inner τ hki)
    exact ⟨S.1.1, S.2.1⟩
  · have h1 := ((hrel t hT).2 k hki).2.1
    have h2 := (kk B).2
    rw [hR] at h2
    unfold row at h2
    linarith

/-! ## One row, with old targets of the leaders -/

/-- **A leader whose target is not above its place, and not inside, stays so** while the views are `Quiet`.  `SevenLastMono.falls_on` starts from a rest. -/
theorem falls_from (D : Duo r α c e b b' l l') 
    (h : (tgt r α c t l').2 ≤ (plc r α c t l').2 ∧ min (2 / 5) (offs b' (plc r α c t l').1) ≤ offs b' (tgt r α c t l').1) :
    ∀ τ, t ≤ τ → (∀ σ, t ≤ σ → σ < τ → SevenLastMono.Quiet r α c l l' σ) →
      (tgt r α c τ l').2 ≤ (plc r α c τ l').2 ∧ min (2 / 5) (offs b' (plc r α c τ l').1) ≤ offs b' (tgt r α c τ l').1 := by
  intro τ hτ
  induction τ, hτ using Nat.le_induction with
  | base => exact fun _ => h
  | succ τ hτ ih =>
    intro Q
    obtain ⟨i1, i2⟩ := ih fun σ h1 h2 => Q σ h1 (by omega)
    rcases D.one τ l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e2, -⟩
    · have e3 : offs b' (plc r α c (τ + 1) l').1 = offs b' (plc r α c τ l').1 + β * (offs b' (tgt r α c τ l').1 - offs b' (plc r α c τ l').1) := by
        rw [e1]; exact offs_mix D.b0' _ _ _
      have e4 : (plc r α c (τ + 1) l').2 = (plc r α c τ l').2 + β * ((tgt r α c τ l').2 - (plc r α c τ l').2) := by rw [e1]; rfl
      rw [e2, e3, e4]
      refine ⟨by nlinarith, ?_⟩
      rcases min_le_iff.1 i2 with h | h
      · exact (min_le_left _ _).trans h
      · exact (min_le_right _ _).trans (by nlinarith)
    · rw [e2]
      have q := Q τ hτ (Nat.lt_succ_self τ)
      exact ⟨(D.bad_mono hl ⟨q.1, q.2.2⟩).2, (D.bad_mono hl ⟨q.1, q.2.2⟩).1⟩

/-- `SevenLastHeld.stays_on_row` with only `g` at rest. -/
theorem row_stays_from {X : ℝ} {τ : ℕ} (O : Opn r α c e b b' l l' T) (hn : 6 ≤ w.1.n) (hg : Inner w.1.n (plc r α c t g).1)
    (V : Views w.1.col (plc r α c t) g a X) (one : ∀ i, i ≠ g → Inner w.1.n (plc r α c t i).1 → w.1.col i = a) (hR : row X (rk (palette w.1.col) a) = R)
    (h0 : tgt r α c t g = plc r α c t g) (hC : ¬ NextToBase (plc r α c t) g) (hτ : τ ≤ T)
    (rims : ∀ σ, t ≤ σ → σ ≤ τ → Rim r α c b l σ ∧ Rim r α c b' l' σ)
    (froz : ∀ σ, t ≤ σ → σ ≤ τ → ∀ i, i ≠ g → Inner w.1.n (plc r α c t i).1 → (plc r α c σ i).2 = R) :
    ∀ σ, t ≤ σ → σ ≤ τ → (plc r α c σ g).2 = R ∧ (tgt r α c σ g).2 = R := by
  have D := O.duo
  intro σ hσ
  induction σ, hσ using Nat.le_induction with
  | base =>
    intro _
    have h1 : (plc r α c t g).2 = R := by
      by_contra hne
      rw [← hR] at hne
      obtain ⟨β, p, hp, -, -, h4⟩ := V.own.2 (sub_ne_zero.2 hne)
      exact hC ⟨β, hp.1, fun k hk hk' => h4 k hk hk'.foll (one k hk hk')⟩
    exact ⟨h1, by rw [h0]; exact h1⟩
  | succ σ hσ ih =>
    intro h
    obtain ⟨i1, i2⟩ := ih (by omega)
    rcases D.one σ g with ⟨β, -, -, e1, e2⟩ | ⟨-, -, e2, hT⟩
    · refine ⟨?_, by rw [e2]; exact i2⟩
      rw [e1]
      show (plc r α c σ g).2 + β * ((tgt r α c σ g).2 - (plc r α c σ g).2) = R
      rw [i1, i2]; ring
    · refine ⟨by rw [e2]; exact i1, ?_⟩
      obtain ⟨R₁, R₂⟩ := rims σ hσ (by omega)
      have hi := D.inner σ hg
      rcases stay_or_home O (by omega) R₁ R₂ hi hT with h1 | ⟨z1, z2⟩
      · rw [h1]; exact i1
      have tm' := team_in D z1.le z2.le
      rcases look_read tm' D.even hi.foll hT (home_in D z1 z2) with h1 | ⟨a', X', V', β, s, -, -, hz, -, hs⟩
      · rw [h1]; exact i1
      have hR' := row_read V' tm' hn D.even (fun j hj hj' => one j hj (D.inner t (inner_of tm' hj')))
        (fun j hj hj' => froz σ hσ (by omega) j hj (D.inner t (inner_of tm' hj')))
      have v := abs_le.1 V'.own.1
      obtain rfl : a' = a := by
        refine rk_close V'.mem V.mem (abs_lt.2 ?_)
        unfold row at v hR'
        constructor <;> linarith [v.1, v.2]
      have hs0 : s = 0 := by
        by_contra hne
        obtain ⟨β', p, hp, -, h4⟩ := hs hne
        refine hC ⟨β', hp.1, fun k hk hk' => ?_⟩
        have := h4 k hk (D.inner σ hk').foll (one k hk hk')
        rwa [D.column σ hg, D.column σ hk'] at this
      rw [hz, hs0, ← hR', i1]; ring

/-- **`SevenLastHeld.over_or_begins` from a state in which the leaders may have old targets**, on their base columns and not above their places; all followers rest.  The proof is the one
there; a rest of the leaders is used only for what `falls_from` says. -/
theorem over_or_begins_of_old {a : Fin w.1.m} {X : ℝ} (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start))
    (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 8 ≤ J * (δ / α))
    (rest : ∀ i, Inner w.1.n (plc r α c t i).1 → tgt r α c t i = plc r α c t i)
    (hb : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) (hs : ∀ β p, Leads (plc r α c t) β p → (tgt r α c t p).1 = β ∧ (tgt r α c t p).2 ≤ (plc r α c t p).2) (hg : Inner w.1.n (plc r α c t g).1) (hl : r.Looks t g)
    (V : Views w.1.col (plc r α c t) g a X) (ha : a ≠ w.1.col g) (one : ∀ i, i ≠ g → Inner w.1.n (plc r α c t i).1 → w.1.col i = a)
    (lev : ∀ i j, i ≠ g → j ≠ g → Inner w.1.n (plc r α c t i).1 → Inner w.1.n (plc r α c t j).1 → (plc r α c t i).2 = (plc r α c t j).2)
    (hE : r.EpochsBetween (J + N + 4 + (3 + sunkEpochs J N (SevenStartEnds.size δ w.1))) t T) :
    (∃ u ≤ T, Over r α c u) ∨ (Base8 r α c e b b' l l' g a H N J (plc r α c t) T ∧ NextToBase (plc r α c t) g ∧ ∃ τ, t ≤ τ ∧ τ ≤ T ∧
      Begins r α c g (row X (rk (palette w.1.col) a)) τ ∧ r.EpochsBetween (sunkEpochs J N (SevenStartEnds.size δ w.1)) τ T) := by
  have hn : 6 ≤ w.1.n := by omega
  by_contra hno
  rw [not_or] at hno
  obtain ⟨hO, hB⟩ := hno
  push Not at hB
  obtain ⟨T₀, E₁, E₂⟩ := epochs_add _ hE
  have hT₀ := epochs_le E₂
  have tm := team_le D fun β p hp => (by rw [hb β p hp, offs_base (ne_zero D.n5 D.even hp.1)] : offs β (plc r α c t p).1 ≤ 0)
  have row0 : ∀ i, i ≠ g → Inner w.1.n (plc r α c t i).1 → (plc r α c t i).2 = row X (rk (palette w.1.col) a) := fun i hi hi' =>
    views_row V tm hn D.even (fun j hj hj' => one j hj (inner_of tm hj')) (fun j k hj hk hj' hk' => lev j k hj hk (inner_of tm hj') (inner_of tm hk')) hi hi'.foll
  generalize hRow : row X (rk (palette w.1.col) a) = R at row0 hB
  -- the followers have the colours of both leaders
  have hP : ∀ p, p = l ∨ p = l' → ∃ f, Inner w.1.n (plc r α c 0 f).1 ∧ w.1.col f = w.1.col p := by
    have two : ∀ {i j k : Fin w.1.n}, (∃ β, Leads (plc r α c t) β i) → (∃ β, Leads (plc r α c t) β j) → (∃ β, Leads (plc r α c t) β k) → j ≠ i → k = i ∨ k = j := by
      rintro i j k ⟨β₁, h1⟩ ⟨β₂, h2⟩ ⟨β₃, h3⟩ hne
      rcases D.third h1 with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rcases D.third h2 with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rcases D.third h3 with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp_all
    intro p hp
    have hp' : ∃ β, Leads (plc r α c t) β p := by
      rcases hp with rfl | rfl
      · exact ⟨b, D.lead t⟩
      · exact ⟨b', D.lead' t⟩
    obtain ⟨j, j1, j2⟩ := tm.twice p
    rcases tm.foll_or j with hj | hj
    · exact ⟨j, D.inner 0 (inner_of tm hj), j2⟩
    obtain ⟨k, k1, k2⟩ := tm.twice g
    have hk : ∃ β, Leads (plc r α c t) β k := (tm.foll_or k).resolve_left fun h => ha ((one k k1 (inner_of tm h)).symm.trans k2)
    refine ⟨g, D.inner 0 hg, k2.symm.trans ?_⟩
    rcases two hp' hj hk j1 with rfl | rfl
    · rfl
    · exact j2
  have far : 3 / 4 ≤ |gap w.1.col (plc r α c t) X g| := foreign_far V ha
  have rk1 : (1 : ℝ) ≤ rk (palette w.1.col) a := by exact_mod_cast rk_pos V.mem
  have rk2 : (rk (palette w.1.col) a : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast rk_le _ _
  have rk3 : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col g) := by exact_mod_cast rk_pos (mem_palette w.1.col g)
  have rk4 : (rk (palette w.1.col) (w.1.col g) : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast rk_le _ _
  have c0 := abs_le.1 (lost_close V (.inl rfl))
  have hc0 := c0
  rw [gap_eq] at hc0
  refine hO ?_
  suffices h : ∃ u ≤ T₀, Over r α c u by
    obtain ⟨u, h1, h2⟩ := h
    exact ⟨u, h1.trans hT₀, h2⟩
  refine over_of_quiet (D₀ := (palette w.1.col).card) (Ξ := X) D hn hF hH hN (by linarith) (fun β p hp => ⟨hb β p hp, (hs β p hp).1⟩) hg
    (fun i hi hi' => ⟨V.calm hi hi'.foll, by rw [rest i hi']; exact V.calm hi hi'.foll⟩) (D.look hl).1 far (abs_le.2 ⟨by linarith [c0.1], by linarith [c0.2]⟩) (by linarith [hc0.2])
    ?_ E₁
  intro O τ h1 h2 S Q
  by_contra hQ
  have Sτ := S τ h1 le_rfl
  have frozen := others_frozen O hn tm hg V ha one (fun i _ h => rest i h) h2 S τ h1 le_rfl
  have back : ∀ {k}, Inner w.1.n (plc r α c τ k).1 → Inner w.1.n (plc r α c t k).1 := fun h => D.inner t h
  have rowτ : ∀ i, i ≠ g → Inner w.1.n (plc r α c τ i).1 → (plc r α c τ i).2 = R ∧ tgt r α c τ i = plc r α c τ i := fun i hi hi' => by
    obtain ⟨k1, k2⟩ := frozen i hi (back hi')
    rw [k2, k1]; exact ⟨row0 i hi (back hi'), rfl⟩
  have near := abs_le.1 (lost_close V Sτ.2)
  rw [gap_eq] at near
  -- the first time that is not quiet: all are on the home line
  have line : (plc r α c τ g).2 = R ∧ (∀ β p, Leads (plc r α c τ) β p →
      (0 ≤ offs β (plc r α c τ p).1 ∧ offs β (plc r α c τ p).1 ≤ 2 / 5) ∧ (plc r α c τ p).2 = R + offs β (plc r α c τ p).1 / 4) ∧
      (tgt r α c τ = plc r α c τ → Over r α c τ) := by
    by_cases hH' : ∃ H, HomeX (plc r α c τ) H
    · obtain ⟨H', hH'⟩ := hH'
      obtain ⟨k, -, kg, -, hk⟩ := SevenHaltSix.foll_ne tm hn D.even g g g
      obtain rfl : R = H' := (rowτ k kg (D.inner τ (inner_of tm hk))).1.symm.trans (hH'.1 k (D.inner τ (inner_of tm hk)))
      refine ⟨hH'.1 g (D.inner τ hg), hH'.2.1, fun h => ?_⟩
      exact D.homing_over hH' (fun i hi => by rw [h]; exact hH'.1 i hi) ⟨by rw [h]; exact hH'.2.1 b l (D.lead τ), by rw [h]⟩ (by rw [h])
    · obtain ⟨p, ⟨β, hp⟩, hS⟩ : ∃ p, (∃ β, Leads (plc r α c τ) β p) ∧ Snd w.1.col (plc r α c τ) p := by
        by_contra hno
        push Not at hno
        exact hQ ⟨hH', hno l ⟨b, D.lead τ⟩, hno l' ⟨b', D.lead' τ⟩⟩
      have z1 : offs b (plc r α c τ l).1 = 0 := le_antisymm (not_lt.1 fun h => SevenMixed.out_not_snd (D.lead τ) h D.b0 p hS) Sτ.1.rim.1
      have z2 : offs b' (plc r α c τ l').1 = 0 := le_antisymm (not_lt.1 fun h => SevenMixed.out_not_snd (D.lead' τ) h D.b0' p hS) Sτ.1.rim'.1
      obtain ⟨tm', home, hgf, hK⟩ := drift_home D tm (D.inner 0 hg) Sτ.1 z1 z2
      obtain ⟨-, -, -, k2, k3⟩ := service_of_good tm' hn D.even home hK hgf (Sτ.2.far far) Sτ.1.low.1 (fun j hj hj' => one j hj (back (inner_of tm' hj'))) hp hS
      rw [hRow] at k2 k3
      refine ⟨k2.resolve_right fun k => ?_, fun β p hp => ?_, fun h => over_of_restGood D hn h home hK hgf (Sτ.2.far far) hp hS⟩
      · rw [gap_eq, ← hRow] at k
        unfold row at k
        linarith [near.1]
      · rw [k3 β p hp]
        show (0 ≤ offs β β ∧ offs β β ≤ 2 / 5) ∧ R = R + offs β β / 4
        rw [offs_base (ne_zero D.n5 D.even hp.1)]; norm_num
  obtain ⟨gR, line, atRest⟩ := line
  have O' : Opn r α c e b b' l l' T := ⟨D, hF, fun u h1 h2 => hO ⟨u, h1, h2⟩⟩
  have K : Base8 r α c e b b' l l' g a H N J (plc r α c t) T := ⟨O', n8, hH, hN, hJ, hP, tm, D.cells t, D.inner 0 hg, V.mem, ha,
    fun i hi hi' => one i hi (D.inner t hi')⟩
  have E₃ := epochs_earlier h2 E₂
  have E₄ := epochs_fewer E₃ (Nat.le_add_left _ _)
  have low : ∀ β p, Leads (plc r α c τ) β p → Below β R (plc r α c τ p) := fun β p hp => by
    unfold Below; rw [min_eq_left (line β p hp).1.2, (line β p hp).2]
  have start : ∀ {β : ℝ} {p : Fin w.1.n}, β ≠ 0 → (plc r α c t p).1 = β → ((tgt r α c t p).1 = β ∧ (tgt r α c t p).2 ≤ (plc r α c t p).2) →
      (tgt r α c t p).2 ≤ (plc r α c t p).2 ∧ min (2 / 5) (offs β (plc r α c t p).1) ≤ offs β (tgt r α c t p).1 := fun h1 h2 h3 =>
    ⟨h3.2, by rw [h2, h3.1]; exact min_le_right _ _⟩
  have k' := line b' l' (D.lead' τ)
  have k := line b l (D.lead τ)
  have u' := (rest_or_under D.b0' k'.1.2 k'.2 (falls_from D (start D.b0' (hb _ _ (D.lead' t)) (hs _ _ (D.lead' t))) τ h1 Q)).resolve_right fun h =>
    under_ends K rowτ Sτ.1.rim.1 Sτ.1.rim.2.1 Sτ.1.rim' (low _ _ (D.lead' τ)) h E₄
  have u := (rest_or_under D.b0 k.1.2 k.2 (falls_from D.symm (start D.b0 (hb _ _ (D.lead t)) (hs _ _ (D.lead t))) τ h1 fun σ h3 h4 => ⟨(Q σ h3 h4).1, (Q σ h3 h4).2.2, (Q σ h3 h4).2.1⟩)).resolve_right fun h =>
    under_ends K.symm rowτ Sτ.1.rim'.1 Sτ.1.rim'.2.1 Sτ.1.rim (low _ _ (D.lead τ)) h E₄
  have near' := abs_le.1 (lost_close V Sτ.1.lost)
  have hrow : rowOf w.1.col X g = X - (rk (palette w.1.col) (w.1.col g) + 1 / 2) := rfl
  have hR' : R = X - (rk (palette w.1.col) a + 1 / 2) := hRow.symm
  have gt : |(tgt r α c τ g).2 - R| ≤ 1 / 4 := abs_le.2 ⟨by linarith [near'.1], by linarith [near'.2]⟩
  have hgr : (tgt r α c τ g).2 ≠ R := fun h => hO ⟨τ, h2.trans hT₀, atRest (funext fun i => by
    by_cases hi : Inner w.1.n (plc r α c τ i).1
    · by_cases hig : i = g
      · rw [hig]
        have hc' : Settle.Cells (tgt r α c τ) e := fun j => ((D.stay τ).2 j).2
        refine Prod.ext ?_ (h.trans gR.symm)
        rw [Settle.inner_at D.n5 hc' (Settle.same_inner D.n5 (D.cells τ) hc' (D.inner τ hg)), Settle.inner_at D.n5 (D.cells τ) (D.inner τ hg)]
      · exact (rowτ i hig hi).2
    · unfold Inner at hi
      push Not at hi
      obtain ⟨β, h3, h4⟩ := hi
      rcases D.third ⟨h3, h4⟩ with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact u
      · exact u')⟩
  obtain ⟨τ', h3, h4, h5, h6⟩ := begins_of_onRow K (s := τ) (R := R) ⟨rowτ, by rw [gR, sub_self, abs_zero]; norm_num, gt, k, by rw [u]; exact k, by rw [u],
    k', by rw [u']; exact k', by rw [u']⟩ hgr E₃
  have close : NextToBase (plc r α c t) g := by
    by_contra hC
    refine hgr (row_stays_from O' hn hg V one hRow (rest g hg) hC (h2.trans hT₀) (fun σ h7 h8 => ⟨(S σ h7 h8).1.rim, (S σ h7 h8).1.rim'⟩)
      (fun σ h7 h8 i hi hi' => ?_) τ h1 le_rfl).2
    rw [(others_frozen O hn tm hg V ha one (fun i _ h => rest i h) h2 S σ h7 h8 i hi hi').1]; exact row0 i hi hi'
  exact hB K close τ' (h1.trans h3) h4 h5 h6

/-- **One row beside a foreign reading, the leaders with old targets: the start is over in time**, even `n ≥ 8`.  All followers rest, those beside `g` have the colour `a` and one height; the leaders are on
their base columns, with targets there that are not above their places. -/
theorem over_of_one_row (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start))
    (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 8 ≤ J * (δ / α))
    (rest : ∀ i, Inner w.1.n (plc r α c t i).1 → tgt r α c t i = plc r α c t i) (hb : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β)
    (hs : ∀ β p, Leads (plc r α c t) β p → (tgt r α c t p).1 = β ∧ (tgt r α c t p).2 ≤ (plc r α c t p).2) (hg : Inner w.1.n (plc r α c t g).1) (hl : r.Looks t g)
    (V : Views w.1.col (plc r α c t) g a X) (ha : a ≠ w.1.col g) (one : ∀ i, i ≠ g → Inner w.1.n (plc r α c t i).1 → w.1.col i = a)
    (lev : ∀ i j, i ≠ g → j ≠ g → Inner w.1.n (plc r α c t i).1 → Inner w.1.n (plc r α c t j).1 → (plc r α c t i).2 = (plc r α c t j).2)
    (hE : r.EpochsBetween (J + N + 4 + (3 + sunkEpochs J N (SevenStartEnds.size δ w.1)) +
      SevenLastStart.startEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) t T) : ∃ u ≤ T, Over r α c u := by
  obtain ⟨T₁, E₁, E₂⟩ := epochs_add _ hE
  have h1 := epochs_le E₂
  rcases over_or_begins_of_old D n8 hF hH hN hJ rest hb hs hg hl V ha one lev E₁ with ⟨u, h2, h3⟩ | ⟨K, C, τ, -, h2, B, -⟩
  · exact ⟨u, h2.trans h1, h3⟩
  · by_contra hO
    exact SevenLastStart.begins_ends ⟨⟨D, hF, fun u h3 h4 => hO ⟨u, h3, h4⟩⟩, K.n8, K.low, K.hN, K.hJ, K.hP, K.tm, K.cells, K.hg, K.mem, K.ne, K.one⟩ C B (epochs_earlier h2 E₂)

/-! ## What the half of a leader says at the last step -/

/-- **No follower beside `f` and `g` is above the row `R`** that `g` reads for the colour `a` of all of them: it would call the leader of the other half, where a follower is closer. -/
theorem beside_not_above {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {f g k : Fin n} {a : Fin m} {X : ℝ} (h : Team x col e) (ho : ¬ Odd n) (hn : 8 ≤ n)
    (V : Views col x g a X) (one : ∀ i, i ≠ f → i ≠ g → Foll n (x i).1 → col i = a) (hk : Foll n (x k).1) (kf : k ≠ f) (kg : k ≠ g) : (x k).2 ≤ row X (rk (palette col) a) := by
  by_contra hc
  have h1 : 0 < gap col x X k := by rw [gap_eq, one k kf kg hk]; unfold row at hc; linarith
  obtain ⟨β, p', hp', -, ht, hcl, -⟩ := (V.others k kg hk).2 h1.ne'
  rcases ht with ⟨h2, -⟩ | ⟨-, h2⟩
  · linarith
  obtain ⟨j, hj, jf, jg⟩ := half_other h ho hn hp'.1 f g
  obtain ⟨j1, j2⟩ := mem_half.1 hj
  exact absurd (hcl j jg j1 ((one j jf jg j1).trans (one k kf kg hk).symm)) (not_le.2 (SevenOwnRank.own_closer h ho hp'.1 j1 hk j2 h2))

/-- **In each half some follower beside `f` and `g` is exactly at `R`, or `g` is in this half**: two callers have two bases. -/
theorem half_steady {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {f g : Fin n} {a : Fin m} {X b : ℝ} (h : Team x col e) (ho : ¬ Odd n) (hn : 8 ≤ n)
    (hb : Base n b) (V : Views col x g a X) (one : ∀ i, i ≠ f → i ≠ g → Foll n (x i).1 → col i = a) :
    (∃ k ∈ halfOf x b, k ≠ f ∧ k ≠ g ∧ (x k).2 = row X (rk (palette col) a)) ∨ g ∈ halfOf x b := by
  by_contra hno
  push Not at hno
  obtain ⟨h1, hg⟩ := hno
  -- a follower of the half that is off the row calls the leader of the half, and is the closest one
  have call : ∀ k ∈ halfOf x b, k ≠ f → ∀ i ∈ halfOf x b, i ≠ f → |(x k).1 - b| ≤ |(x i).1 - b| := by
    intro k hk kf i hi hif
    have kg : k ≠ g := fun h => hg (h ▸ hk)
    have ig : i ≠ g := fun h => hg (h ▸ hi)
    obtain ⟨k1, k2⟩ := mem_half.1 hk
    obtain ⟨i1, i2⟩ := mem_half.1 hi
    have h2 := lt_of_le_of_ne (beside_not_above h ho hn V one k1 kf kg) (h1 k hk kf kg)
    have h3 : gap col x X k < 0 := by rw [gap_eq, one k kf kg k1]; unfold row at h2; linarith
    obtain ⟨β, p, hp, -, ht, hcl, -⟩ := (V.others k kg k1).2 h3.ne
    rcases ht with ⟨-, h4⟩ | ⟨h4, -⟩
    · obtain rfl := own_unique hp.1 hb (h.onCol k1) h4 k2
      exact hcl i ig i1 ((one i hif ig i1).trans (one k kf kg k1).symm)
    · linarith
  obtain ⟨k, hk, kf, -⟩ := half_other h ho hn hb f g
  obtain ⟨i, hi, hif, hik⟩ := half_other h ho hn hb f k
  exact hik (SevenHaltSix.only_one h ho hb (mem_half.1 hi).1 (mem_half.1 hk).1 (call i hi hif k hk kf) (call k hk kf i hi hif))

/-- **Every follower of a team that `g` reads with a foreign colour `a` for its own is high enough for the leader above it**: the row of `a` is at least `11/12 + 1/3` under the level for which
the follower is on its row. -/
theorem reach_views {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {g ν : Fin n} {a : Fin m} {X : ℝ} (V : Views col x g a X) (hν : Foll n (x ν).1) :
    row X (rk (palette col) a) + 5 / 4 ≤ (x ν).2 + below col ν := by
  have ra : (1 : ℝ) ≤ rk (palette col) a := by exact_mod_cast rk_pos V.mem
  have rn : (1 : ℝ) ≤ rk (palette col) (col ν) := by exact_mod_cast rk_pos (mem_palette col ν)
  by_cases h : ν = g
  · subst h
    have := (abs_le.1 V.own.1).1
    unfold below; linarith
  · have := (abs_le.1 (V.others ν h hν).1).1
    rw [gap_eq] at this
    unfold below row; linarith

/-- **The leader of a half with all followers at rest is high, or its target is not above its place** (`HalfKept`). -/
theorem high_or_sink (K : HalfKept r α c b' l' t)
    (V : Views w.1.col (plc r α c t) g a X) (hR : R = row X (rk (palette w.1.col) a)) :
    (R + 3 / 4 < (plc r α c t l').2 ∧ R + 3 / 4 < (tgt r α c t l').2) ∨ (tgt r α c t l').2 ≤ (plc r α c t l').2 := by
  obtain ⟨ν, d, hN, h⟩ := K
  have h1 := reach_views V (mem_half.1 hN.mem).1
  rw [← hR] at h1
  rcases h with ⟨F, -⟩ | ⟨h2, h3, -⟩
  · rcases F.leg with ⟨h2, h3, -⟩ | ⟨h2, -⟩
    · exact .inl ⟨by linarith, by linarith⟩
    · exact .inr h2
  · exact .inl ⟨by linarith, by linarith⟩

/-- **The leader of the half of a pending follower `f` is high, low, or exactly at `R`** (`HalfKept`), when `g` reads the foreign colour `a` of all followers beside `f` and `g`.  In the last case the
target of the leader is not above `R`, and `f` is at most at `R` and was called for a rank less than its own. -/
theorem high_low_or_flat (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (J : Indoors r α c b b' l l' t) (K : HalfKept r α c b' l' t) (h1 : (plc r α c t l').1 = b')
    (V : Views w.1.col (plc r α c t) g a X) (ha : a ≠ w.1.col g) (one : ∀ i, i ≠ f → i ≠ g → Inner w.1.n (plc r α c t i).1 → w.1.col i = a)
    (hf : f ∈ halfOf (plc r α c t) b') (hfg : f ≠ g) (pend : (tgt r α c t f).2 < (plc r α c t f).2) (hR : R = row X (rk (palette w.1.col) a)) :
    ((R + 3 / 4 < (plc r α c t l').2 ∧ R + 3 / 4 < (tgt r α c t l').2) ∨ ((plc r α c t l').2 < R ∧ (tgt r α c t l').2 < R)) ∨
      ((plc r α c t l').2 = R ∧ (tgt r α c t l').2 ≤ R ∧ (plc r α c t f).2 ≤ R ∧ rowOf w.1.col R f + 1 ≤ (tgt r α c t f).2 ∧
        ∃ k ∈ halfOf (plc r α c t) b', k ≠ f ∧ k ≠ g ∧ (plc r α c t k).2 = R) := by
  have hn : 6 ≤ w.1.n := by omega
  have tm := team_le D (J.all D)
  have one' : ∀ i, i ≠ f → i ≠ g → Foll w.1.n (plc r α c t i).1 → w.1.col i = a := fun i h1 h2 h3 => one i h1 h2 (inner_of tm h3)
  have ra : (1 : ℝ) ≤ rk (palette w.1.col) a := by exact_mod_cast rk_pos V.mem
  obtain ⟨ν, d, hN, h⟩ := K
  have r1 := reach_views V (mem_half.1 hN.mem).1
  rw [← hR] at r1
  rcases h with ⟨F, rest⟩ | ⟨h2, h3, -⟩
  swap
  · exact .inl (.inl ⟨by linarith, by linarith⟩)
  obtain rfl : f = ν := by_contra fun h => by rw [rest f hf h] at pend; exact lt_irrefl _ pend
  have high : Lie (below w.1.col f) d (-offs b' (plc r α c t l').1) (plc r α c t l').2 (-offs b' (tgt r α c t l').1) (tgt r α c t l').2 (plc r α c t f).2 →
      (R + 3 / 4 < (plc r α c t l').2 ∧ R + 3 / 4 < (tgt r α c t l').2) := fun ⟨h2, h3, _⟩ => ⟨by linarith, by linarith⟩
  rcases F.leg with h | ⟨leg, -⟩
  · exact .inl (.inl (high h))
  rcases F.pend pend with h | ⟨X', x1, x2, x3, x4⟩
  · exact .inl (.inl (high h))
  obtain ⟨Fa, -, hd, -⟩ := SevenLooseInner.nums_at D hn J hN
  have x4 : rowOf w.1.col X' f + 1 ≤ (tgt r α c t f).2 ∨ (plc r α c t l').2 < X' := by
    rcases x4 with h | ⟨-, h⟩
    rotate_left
    · obtain ⟨k, hk, kf, -⟩ := half_other tm D.even n8 (D.lead' t).1 f g
      have d0 : 0 < d := (Fa.pos k hk).1.trans (hd k hk kf)
      have h2 := (h (by rw [h1, offs_base D.b0', neg_zero]; exact d0)).2.1
      rw [h1, offs_base D.b0'] at h2
      exact .inr (by linarith)
    · have : rowOf w.1.col X' f = X' - below w.1.col f := rfl
      exact .inl (by rw [this]; exact h)
  have ek : ∀ k, k ≠ f → k ≠ g → Foll w.1.n (plc r α c t k).1 → below w.1.col k = rk (palette w.1.col) a + 1 / 2 := fun k h1 h2 h3 => by unfold below; rw [one' k h1 h2 h3]
  rcases half_steady tm D.even n8 (D.lead' t).1 V one' with ⟨k, hk, kf, kg, k0⟩ | hgh
  · rw [← hR] at k0
    rcases x1 k hk kf with h | ⟨-, h⟩
    swap
    · have h2 := F.others k hk kf h
      exact .inl (.inl ⟨by linarith, by linarith⟩)
    have h : (plc r α c t k).2 = X' := h
    obtain rfl : X' = R := h.symm.trans k0
    rcases x3.lt_or_eq with h2 | h2
    · exact .inl (.inr ⟨h2, by linarith⟩)
    · exact .inr ⟨h2, by linarith, x2, x4.resolve_right fun h3 => by linarith, k, hk, kf, kg, k0⟩
  · obtain ⟨k, hk, kf, kg⟩ := half_other tm D.even n8 (D.lead' t).1 f g
    have k1 := (mem_half.1 hk).1
    have k2 := beside_not_above tm D.even n8 V one' k1 kf kg
    rw [← hR] at k2
    have k3 := (abs_le.1 (V.others k kg k1).1).1
    rw [gap_eq, one' k kf kg k1] at k3
    have hR' : R = X - (rk (palette w.1.col) a + 1 / 2) := hR
    rcases x1 k hk kf with h | ⟨h, -⟩
    · have h : (plc r α c t k).2 = X' := h
      rcases k2.lt_or_eq with k4 | k4
      · exact .inl (.inr ⟨by linarith, by linarith⟩)
      · obtain rfl : X' = R := h.symm.trans k4
        rcases x3.lt_or_eq with h2 | h2
        · exact .inl (.inr ⟨h2, by linarith⟩)
        · exact .inr ⟨h2, by linarith, x2, x4.resolve_right fun h3 => by linarith, k, hk, kf, kg, k4⟩
    · -- `g` and `k` are on their rows under one level, and near one height, so they have one colour
      exfalso
      have h : (plc r α c t k).2 = X' - below w.1.col k := h
      rw [ek k kf kg k1] at h
      obtain ⟨g1, g2⟩ := abs_le.1 V.own.1
      rw [← hR] at g1 g2
      rcases x1 g hgh hfg.symm with h4 | ⟨h4, -⟩
      · have h4 : (plc r α c t g).2 = X' := h4
        linarith
      · have h4 : (plc r α c t g).2 = X' - (rk (palette w.1.col) (w.1.col g) + 1 / 2) := h4
        exact ha (rk_close V.mem (mem_palette _ _) (abs_lt.2 ⟨by linarith, by linarith⟩))

/-- **The leader of the half of `f` is not at `R` if `f` looked after `LooseOrder`.**  `f` looks at `s₀`, no last step, and not again before `t`; from `s₀` to `t` the state is as after
`LooseOrder`.  At `t` the follower `k` of this half is at `R`, and `g` reads the level `X`.  Then the leader is under `R` or more than `3/4` above it. -/
theorem lead_not_flat (O : Opn r α c e b b' l l' T) (st : s₀ < t) (tT : t ≤ T) (J : ∀ u, s₀ ≤ u → u ≤ t → Indoors r α c b b' l l' u)
    (hS : ∀ u, s₀ ≤ u → u ≤ t → AllSink r α c u) (K : ∀ u, s₀ ≤ u → u ≤ t → HalfKept r α c b' l' u) (nl : ¬ LastStep r α c s₀) (hl : r.Looks s₀ f)
    (quiet : ∀ u, s₀ < u → u < t → ¬ r.Looks u f) (V : Views w.1.col (plc r α c t) g a X) (hf : f ∈ halfOf (plc r α c t) b') (pend : (tgt r α c t f).2 < (plc r α c t f).2)
    (hR : R = row X (rk (palette w.1.col) a)) (hk : k ∈ halfOf (plc r α c t) b') (kf : k ≠ f) (k0 : (plc r α c t k).2 = R) :
    (plc r α c t l').2 < R ∨ R + 3 / 4 < (plc r α c t l').2 := by
  have D := O.duo
  have tm : ∀ u, s₀ ≤ u → u ≤ t → Team (plc r α c u) w.1.col e := fun u h1 h2 => team_le D ((J u h1 h2).all D)
  have tmt := tm t st.le le_rfl
  have half : ∀ u, s₀ ≤ u → u ≤ t → ∀ i, i ∈ halfOf (plc r α c u) b' ↔ i ∈ halfOf (plc r α c t) b' := fun u h1 h2 i => by
    rw [mem_half, mem_half]
    constructor
    · rintro ⟨h3, h4⟩
      have h5 := inner_of (tm u h1 h2) h3
      exact ⟨(D.inner t h5).foll, by rw [D.column t h5]; exact h4⟩
    · rintro ⟨h3, h4⟩
      have h5 := inner_of tmt h3
      exact ⟨(D.inner u h5).foll, by rw [D.column u h5]; exact h4⟩
  have inn : ∀ {i}, i ∈ halfOf (plc r α c t) b' → Inner w.1.n (plc r α c t i).1 := fun hi => inner_of tmt (mem_half.1 hi).1
  have hfi := inn hf
  have dn : ∀ u, s₀ ≤ u → u ≤ t → ∀ {i}, Inner w.1.n (plc r α c t i).1 → (plc r α c t i).2 ≤ (plc r α c u i).2 := fun u h1 h2 _ hi =>
    sinks D h2 (fun v h3 h4 => hS v (by omega) h4) hi
  have hT : ∀ u, s₀ < u → u ≤ t → tgt r α c u f = tgt r α c t f := fun u h1 h2 => (tgt_quiet D h2 fun v h3 h4 => quiet v (by omega) h4).symm
  have wait : ∀ u, s₀ < u → u ≤ t → (tgt r α c u f).2 < (plc r α c u f).2 := fun u h1 h2 => by rw [hT u h1 h2]; exact pend.trans_le (dn u h1.le h2 hfi)
  have reach : ∀ u, s₀ < u → u ≤ t → ∀ ν, ν ∈ halfOf (plc r α c u) b' → R + 5 / 4 ≤ (plc r α c u ν).2 + below w.1.col ν := fun u h1 h2 ν hν => by
    have h3 := (half u h1.le h2 ν).1 hν
    have h4 := reach_views V (mem_half.1 h3).1
    have h5 := dn u h1.le h2 (inn h3)
    rw [← hR] at h4; linarith
  suffices key : ∀ u, s₀ < u → u ≤ t → (plc r α c u k).2 = R → (plc r α c u l').2 < R ∨ R + 3 / 4 < (plc r α c u l').2 from key t st le_rfl k0
  intro u h1
  induction u, h1 using Nat.le_induction with
  | base =>
    intro h2 hk0
    rw [(D.look hl).2.1] at hk0 ⊢
    have in₀ := (J s₀ le_rfl st.le).all D
    have hw := wait (s₀ + 1) (by omega) h2
    have hne : tgt r α c (s₀ + 1) f ≠ plc r α c s₀ f := fun h => by
      rw [h, (D.look hl).2.1] at hw; exact lt_irrefl _ hw
    rcases SevenSeenService.foll_look (tm s₀ le_rfl st.le) (O.no_wait (by omega)) (SevenLooseOver.no_home in₀ D.even D.n5) (D.inner s₀ hfi).foll (D.look hl).2.2 with
      h | h | ⟨β, p, hp, hown, X₀, j, k1, k2, hs, hr, -⟩
    · exact absurd h hne
    · exact absurd (.inl ⟨f, ⟨D.inner s₀ hfi, hl, hne⟩, h⟩) nl
    have hf₀ := mem_half.1 ((half s₀ le_rfl st.le f).2 hf)
    obtain rfl : β = b' := own_unique hp.1 (D.lead' s₀).1 ((tm s₀ le_rfl st.le).onCol hf₀.1) hown hf₀.2
    obtain rfl := SevenSpan.lead_one D.n5 (D.cells s₀) hp (D.lead' s₀)
    obtain ⟨-, p1, p2, -⟩ := SevenRowGroups.sig_point (Ξ := X₀) D.n5 D.even hp.1 ((tm s₀ le_rfl st.le).onCol hf₀.1) hown hf₀.1 k1 k2
    rw [← hs] at p1 p2
    obtain ⟨h3, h4⟩ := mem_half.1 ((half s₀ le_rfl st.le k).2 hk)
    have rk1 : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col k) := by exact_mod_cast rk_pos (mem_palette w.1.col k)
    rcases hr k h3 h4 kf with h5 | h5
    · left; linarith
    · right
      unfold rowOf row at h5; linarith
  | succ u h1 ih =>
    intro h2 hk0
    have h1 : s₀ < u := h1
    have move : ∀ {y : ℝ}, (y < (plc r α c u l').2 → y < (tgt r α c u l').2 → y < (plc r α c (u + 1) l').2) ∧
        ((plc r α c u l').2 < y → (tgt r α c u l').2 < y → (plc r α c (u + 1) l').2 < y) := fun {y} => by
      rcases D.one u l' with ⟨β, b0, b1, e1, -⟩ | ⟨-, -, e2, -⟩
      · rw [e1]; exact ⟨fun h3 h4 => mix_gt h3 h4 b0 b1, fun h3 h4 => mix_under h3 h4 b0 b1⟩
      · rw [e2]; exact ⟨fun h _ => h, fun h _ => h⟩
    obtain ⟨ν, d, hN, h3⟩ := K u h1.le (by omega)
    have r1 := reach u h1 (by omega) ν hN.mem
    rcases h3 with ⟨F, rest⟩ | ⟨h3, h4, -⟩
    swap
    · exact .inr (move.1 (by linarith) (by linarith))
    obtain rfl : f = ν := by_contra fun h => by
      have h4 := wait u h1 (by omega)
      rw [rest f ((half u h1.le (by omega) f).2 hf) h] at h4; exact lt_irrefl _ h4
    have hku := (half u h1.le (by omega) k).2 hk
    have k1 : (plc r α c u k).2 = R := by
      rw [← hk0]
      rcases D.one u k with ⟨β, -, -, e1, -⟩ | ⟨-, -, e2, -⟩
      · rw [e1, rest k hku kf]; show _ = _ + β * (_ - _); ring
      · rw [e2]
    rcases ih (by omega) k1 with h4 | h4
    · rcases F.leg with ⟨h5, -⟩ | ⟨h5, -⟩
      · linarith
      · exact .inl (move.2 h4 (h5.trans_lt h4))
    · have h5 := F.others k hku kf (by show (plc r α c u k).2 + 3 / 4 < _; rw [k1]; exact h4)
      have h5 : (plc r α c u k).2 + 3 / 4 < (tgt r α c u l').2 := h5
      rw [k1] at h5
      exact .inr (move.1 h4 h5)

/-! ## The foreign reading at the first last step -/

/-- **A leader of the half of `f` that is exactly at `R`** is what is left of a foreign reading, half of `l'`; and then `f` has no *Look* from `s` on, and an old target at `s`. -/
theorem foreign_half (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hO : ¬ ∃ u ≤ T, Over r α c u) (st : s ≤ t)
    (JK : ∀ v, s ≤ v → v ≤ t → Indoors r α c b b' l l' v ∧ LooseOrder r α c b b' l l' v) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hb : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) (hc : SevenLooseCut.Called r α c t g) (hfg : f ≠ g)
    (rest : ∀ i, i ≠ f → Inner w.1.n (plc r α c t i).1 → tgt r α c t i = plc r α c t i) (V : Views w.1.col (plc r α c t) g a X) (ha : a ≠ w.1.col g)
    (one : ∀ i, i ≠ f → i ≠ g → Inner w.1.n (plc r α c t i).1 → w.1.col i = a) (hf : f ∈ halfOf (plc r α c t) b') (pend : (tgt r α c t f).2 < (plc r α c t f).2)
    (hE : r.EpochsBetween (J + N + 4) t T) :
    (plc r α c t l').2 = row X (rk (palette w.1.col) a) ∧ (tgt r α c t l').2 ≤ row X (rk (palette w.1.col) a) ∧ (plc r α c t f).2 ≤ row X (rk (palette w.1.col) a) ∧
      rowOf w.1.col (row X (rk (palette w.1.col) a)) f + 1 ≤ (tgt r α c t f).2 ∧ tgt r α c s f ≠ plc r α c s f ∧ ∀ v, s ≤ v → v < t → ¬ r.Looks v f := by
  obtain ⟨R, hR⟩ : ∃ R, R = row X (rk (palette w.1.col) a) := ⟨_, rfl⟩
  have tm := team_le D ((JK t st le_rfl).1.all D)
  have hfi := inner_of tm (mem_half.1 hf).1
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun u hu h => hO ⟨u, hu, h⟩⟩
  have hS : ∀ v, s ≤ v → v ≤ t → AllSink r α c v := fun v h1 h2 => (JK v h1 h2).2.loose.sink
  rw [← hR]
  rcases high_low_or_flat D n8 (JK t st le_rfl).1 (JK t st le_rfl).2.half' (hb _ _ (D.lead' t)).1 V ha one hf hfg pend hR with Z | ⟨h1, h2, h3, h4, k, hk, kf, -, k0⟩
  · exact absurd (over_of_foreign_shun D n8 hF hH hN hJ hb hfi hc.1 hfg hc.2.1 rest pend.le V ha one hR Z hE) hO
  have nolook : ∀ v, s ≤ v → v < t → ¬ r.Looks v f := by
    intro v v1 v2 v3
    have h5 := Nat.findGreatest_spec (P := fun u => s ≤ u ∧ u < t ∧ r.Looks u f) v2.le ⟨v1, v2, v3⟩
    have quiet : ∀ u, Nat.findGreatest (fun u => s ≤ u ∧ u < t ∧ r.Looks u f) t < u → u < t → ¬ r.Looks u f := fun u h6 h7 h8 =>
      Nat.findGreatest_is_greatest h6 h7.le ⟨h5.1.trans h6.le, h7, h8⟩
    generalize Nat.findGreatest (fun u => s ≤ u ∧ u < t ∧ r.Looks u f) t = s₀ at h5 quiet
    obtain ⟨h5, h6, h7⟩ := h5
    rcases lead_not_flat O h6 (epochs_le hE) (fun u h8 h9 => (JK u (h5.trans h8) h9).1) (fun u h8 h9 => hS u (h5.trans h8) h9) (fun u h8 h9 => (JK u (h5.trans h8) h9).2.half')
      (first s₀ h5 h6) h7 quiet V hf pend hR hk kf k0 with h | h <;> linarith
  refine ⟨h1, h2, h3, h4, fun h => ?_, nolook⟩
  have h5 := tgt_quiet D st nolook
  have h6 := sinks D st hS hfi
  rw [← h, ← h5] at h6
  linarith

/-- **Case D with a foreign reading**, even `n ≥ 8`: the start is over in time, or `f` had its old target at `s` already and did not look since, and the leader of its half is exactly at the row `R` of
the others.  This has both the case that `f` is pending and the case that all followers rest. -/
theorem over_of_foreign_cross (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (st : s ≤ t)
    (JK : ∀ v, s ≤ v → v ≤ t → Indoors r α c b b' l l' v ∧ LooseOrder r α c b b' l l' v) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hb : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) (hc : SevenLooseCut.Called r α c t g) (hf : Inner w.1.n (plc r α c t f).1) (hfg : f ≠ g)
    (rest : ∀ i, i ≠ f → Inner w.1.n (plc r α c t i).1 → tgt r α c t i = plc r α c t i) (V : Views w.1.col (plc r α c t) g a X) (ha : a ≠ w.1.col g)
    (C : Crosses r α c l l' f g a X t)
    (hE : r.EpochsBetween (J + N + 4 + (3 + sunkEpochs J N (SevenStartEnds.size δ w.1)) +
      SevenLastStart.startEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) t T) :
    (∃ u ≤ T, Over r α c u) ∨ (tgt r α c s f ≠ plc r α c s f ∧ (∀ v, s ≤ v → v < t → ¬ r.Looks v f) ∧ w.1.col f = a ∧
      rowOf w.1.col (row X (rk (palette w.1.col) a)) f + 1 ≤ (tgt r α c t f).2 ∧ (tgt r α c t f).2 < (plc r α c t f).2 ∧ (plc r α c t f).2 ≤ row X (rk (palette w.1.col) a) ∧
      ∃ β p, Leads (plc r α c t) β p ∧ Own β (plc r α c t f).1 ∧ (plc r α c t p).2 = row X (rk (palette w.1.col) a) ∧ (tgt r α c t p).2 ≤ row X (rk (palette w.1.col) a)) := by
  by_contra hno
  obtain ⟨hO, hx⟩ := not_or.1 hno
  have tm := team_le D ((JK t st le_rfl).1.all D)
  have LO := (JK t st le_rfl).2
  have E₁ : r.EpochsBetween (J + N + 4) t T := epochs_fewer hE (by omega)
  have sink := LO.loose.sink f hf
  have hcol : ∀ {i}, Inner w.1.n (plc r α c t i).1 → (tgt r α c t i).2 = (plc r α c t i).2 → tgt r α c t i = plc r α c t i := fun {i} hi h => by
    have hc' : Cells (tgt r α c t) e := fun j => ((D.stay t).2 j).2
    refine Prod.ext ?_ h
    rw [Settle.inner_at D.n5 hc' (Settle.same_inner D.n5 (D.cells t) hc' hi), Settle.inner_at D.n5 (D.cells t) hi]
  rcases sink.lt_or_eq with pend | h0
  · -- `f` is pending
    have fcol : (plc r α c t f).2 ≤ row X (rk (palette w.1.col) a) → rowOf w.1.col (row X (rk (palette w.1.col) a)) f + 1 ≤ (tgt r α c t f).2 → w.1.col f = a := fun h1 h2 => by
      have h3 := abs_le.1 (V.others f hfg hf.foll).1
      rw [gap_eq] at h3
      rcases C.2.2.2 with ⟨h4, -⟩ | ⟨-, h4⟩
      · unfold row at h1 h4
        exact rk_close (mem_palette _ _) V.mem (abs_lt.2 ⟨by linarith, by linarith⟩)
      · linarith
    rcases SevenLastCaseOne.half_own D (plc r α c t f).1 with h | h
    · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := foreign_half D.symm n8 hF hH.symm hN hJ hO st (fun v h1 h2 => ⟨(JK v h1 h2).1.symm, (JK v h1 h2).2.symm⟩) first hb hc hfg rest V ha C.1
        (mem_half.2 ⟨hf.foll, h⟩) pend E₁
      exact hx ⟨h5, h6, fcol h3 h4, h4, pend, h3, b, l, D.lead t, h, h1, h2⟩
    · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := foreign_half D n8 hF hH hN hJ hO st JK first hb hc hfg rest V ha C.1 (mem_half.2 ⟨hf.foll, h⟩) pend E₁
      exact hx ⟨h5, h6, fcol h3 h4, h4, pend, h3, b', l', D.lead' t, h, h1, h2⟩
  -- all followers rest
  have all : ∀ i, Inner w.1.n (plc r α c t i).1 → tgt r α c t i = plc r α c t i := fun i hi => by
    by_cases h : i = f
    · rw [h]; exact hcol hf h0
    · exact rest i h hi
  have open_ := fun cases => hO (SevenLastMono.over_of_foreign_open D (by omega) hF hH hN (by linarith) hb hc.1 hc.2.1 V ha (fun i hi hi' => by rw [all i hi']; exact V.calm hi hi'.foll) cases E₁)
  have one : ∀ i, i ≠ g → Inner w.1.n (plc r α c t i).1 → w.1.col i = a := fun i hi hi' => by_contra fun h => open_ (.inl ⟨i, hi, hi', h⟩)
  have lev : ∀ i j, i ≠ g → j ≠ g → Inner w.1.n (plc r α c t i).1 → Inner w.1.n (plc r α c t j).1 → (plc r α c t i).2 = (plc r α c t j).2 := fun i j h1 h2 h3 h4 =>
    by_contra fun h => open_ (.inr (.inr ⟨fun i _ => all i, i, j, h1, h2, h3, h4, h⟩))
  have s1 := (high_or_sink LO.half V rfl).resolve_left fun h =>
    hO (over_of_foreign_shun D.symm n8 hF hH.symm hN hJ hb hf hc.1 hfg hc.2.1 rest sink V ha C.1 rfl (.inl h) E₁)
  have s2 := (high_or_sink LO.half' V rfl).resolve_left fun h =>
    hO (over_of_foreign_shun D n8 hF hH hN hJ hb hf hc.1 hfg hc.2.1 rest sink V ha C.1 rfl (.inl h) E₁)
  refine hO (over_of_one_row D n8 hF hH hN (by linarith) all (fun β p hp => (hb β p hp).1) (fun β p hp => ⟨(hb β p hp).2, ?_⟩) hc.1 hc.2.1 V ha one lev hE)
  rcases D.third hp with ⟨-, rfl⟩ | ⟨-, rfl⟩
  exacts [s1, s2]

/-- The number of epochs that follow the first last step, if `SevenLastPending.leftEpochs` follow `LooseOrder`. -/
def oneMore (n κ : ℕ) (ρ H : ℝ) (J N S : ℕ) : ℕ :=
  SevenLastPending.oneEpochs J N S + SevenLooseReturn.outEpochs N + (J + N + 8 + sunkEpochs J N S + SevenLastStart.startEpochs n κ ρ H J N S)

theorem leftEpochs_eq (n κ : ℕ) (ρ H : ℝ) (J N S : ℕ) : SevenLastPending.leftEpochs n κ ρ H J N S =
    SevenLooseInner.boundLast n κ ρ H N + (SevenHaltSix.haltEpochs J N S + (N + 2 + 1) + oneMore n κ ρ H J N S) := by
  unfold SevenLastPending.leftEpochs oneMore; rfl

theorem more_le (n κ : ℕ) (ρ H : ℝ) (J N S : ℕ) : J + N + 4 + (3 + sunkEpochs J N S) + SevenLastStart.startEpochs n κ ρ H J N S ≤ oneMore n κ ρ H J N S := by
  unfold oneMore
  generalize sunkEpochs J N S = p
  generalize SevenLastStart.startEpochs n κ ρ H J N S = q
  omega

/-- **From `LooseOrder`, what is left**, even `n ≥ 8`: `SevenLastPending.over_or_left` with a smaller case (D).  In (D) the follower `f` has an old target, and one of these is true.
(D1) `g` reads its true colour.  (D2) `g` takes a foreign colour `a`, which is the colour of all other followers; `f` had an old target at `s` already and did not look from `s` to `t`; the leader of the half of
`f` is exactly at the row `R` of `a` under `X`, its target is not above `R`, and the target of `f` is at least `1` above its row under `R`.  The case that all followers rest does not occur.  Up to `t` the
order of the state holds as in `over_or_left`. -/
theorem over_or_left_low (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : LooseOrder r α c b b' l l' s)
    (hE : r.EpochsBetween (SevenLastPending.leftEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) s T) :
    (∃ u ≤ T, Over r α c u) ∨ ∃ t, s ≤ t ∧ t ≤ T ∧ LastStep r α c t ∧ (∀ v, s ≤ v → v < t → ¬ LastStep r α c v) ∧ SevenLooseReturn.Loose r α c b b' l l' t ∧
      ((∀ β p, Leads (plc r α c t) β p → offs β (tgt r α c t p).1 ≤ 0) → ∀ v, s ≤ v → v ≤ t → Indoors r α c b b' l l' v ∧ LooseOrder r α c b b' l l' v) ∧
      ((¬ ∃ g, SevenLooseCut.Called r α c t g ∧ ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) ∨
        (∃ β p, Leads (plc r α c t) β p ∧ (tgt r α c t p).1 ≠ β) ∨
        (∃ i j, i ≠ j ∧ Inner w.1.n (plc r α c t i).1 ∧ Inner w.1.n (plc r α c t j).1 ∧ tgt r α c t i ≠ plc r α c t i ∧ tgt r α c t j ≠ plc r α c t j) ∨
        ((∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) ∧ ∃ g f a X, SevenLooseCut.Called r α c t g ∧ Inner w.1.n (plc r α c t f).1 ∧ f ≠ g ∧
          (∀ i, i ≠ f → Inner w.1.n (plc r α c t i).1 → tgt r α c t i = plc r α c t i) ∧ Views w.1.col (plc r α c t) g a X ∧ Crosses r α c l l' f g a X t ∧
          tgt r α c t f ≠ plc r α c t f ∧
          (a = w.1.col g ∨ (a ≠ w.1.col g ∧ tgt r α c s f ≠ plc r α c s f ∧ (∀ v, s ≤ v → v < t → ¬ r.Looks v f) ∧ w.1.col f = a ∧
            rowOf w.1.col (row X (rk (palette w.1.col) a)) f + 1 ≤ (tgt r α c t f).2 ∧ (tgt r α c t f).2 < (plc r α c t f).2 ∧ (plc r α c t f).2 ≤ row X (rk (palette w.1.col) a) ∧
            ∃ β p, Leads (plc r α c t) β p ∧ Own β (plc r α c t f).1 ∧ (plc r α c t p).2 = row X (rk (palette w.1.col) a) ∧
              (tgt r α c t p).2 ≤ row X (rk (palette w.1.col) a))))) := by
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have hH0 := hH.1
  -- the same first last step, with the number of epochs that follow it
  have more := fun k => SevenLastPending.over_or_first (J := J) (T := T) (k := k) D (by omega) hF hH hN (by linarith) K
  have left := SevenLastPending.over_or_left D n8 hF hH hN hJ K (T := T)
  obtain ⟨A, hA⟩ : ∃ A, A = oneMore w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) := ⟨_, rfl⟩
  have eA := leftEpochs_eq w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)
  rw [← hA] at eA
  have hA' : J + N + 4 + (3 + sunkEpochs J N (SevenStartEnds.size δ w.1)) + SevenLastStart.startEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) ≤ A :=
    hA ▸ more_le _ _ _ _ _ _ _
  -- the numbers of epochs are large, and Lean must not compute them
  generalize SevenLastPending.leftEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) = L at hE left eA
  replace more := more A (eA ▸ hE)
  replace left := left hE
  rcases left with h | ⟨t, st, tT, hL, first, S, LO, h⟩
  · exact .inl h
  by_cases hO : ∃ u ≤ T, Over r α c u
  · exact .inl hO
  obtain ⟨t', st', hL', first', -, E⟩ := more.resolve_left hO
  obtain rfl : t' = t := by
    rcases Nat.lt_trichotomy t' t with h1 | h1 | h1
    · exact absurd hL' (first t' st' h1)
    · exact h1
    · exact absurd hL (first' t st h1)
  refine .inr ⟨t', st, tT, hL, first, S, LO, h.imp id (Or.imp id (Or.imp id ?_))⟩
  rintro ⟨hb, g, f, a, X, hc, hf, hfg, rest, V, C, hp⟩
  have JK := LO fun β p h => by rw [(hb β p h).2, offs_base (ne_zero D.n5 D.even h.1)]
  by_cases ha : a = w.1.col g
  · exact ⟨hb, g, f, a, X, hc, hf, hfg, rest, V, C, hp.resolve_right fun h => h.2.1 ha, .inl ha⟩
  · have h1 := (over_of_foreign_cross D n8 hF hH hN hJ st JK first hb hc hf hfg rest V ha C (epochs_fewer E hA')).resolve_left hO
    exact ⟨hb, g, f, a, X, hc, hf, hfg, rest, V, C, fun h => by have := h1.2.2.2.2.1; rw [h] at this; exact lt_irrefl _ this, .inr ⟨ha, h1⟩⟩

/-- **From `LooseOrder` with no old target of a follower at `s`** (for example from a rest, `SevenLastPending.order_of_rest`), even `n ≥ 8`: **in case (D) `g` reads its true colour.**  There are two
colours, `f` alone has the one of rank 1 among the followers, and its target is above its row under `R` and at most `1/4` above `R`.  The other three cases are those of `over_or_left`.  This is
`SevenLastCross.over_or_left_of_still` without the foreign colour. -/
theorem over_or_left_low_of_still (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : LooseOrder r α c b b' l l' s)
    (still : ∀ i, Inner w.1.n (plc r α c s i).1 → tgt r α c s i = plc r α c s i)
    (hE : r.EpochsBetween (SevenLastPending.leftEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) s T) :
    (∃ u ≤ T, Over r α c u) ∨ ∃ t, s ≤ t ∧ t ≤ T ∧ LastStep r α c t ∧ (∀ v, s ≤ v → v < t → ¬ LastStep r α c v) ∧ SevenLooseReturn.Loose r α c b b' l l' t ∧
      ((∀ β p, Leads (plc r α c t) β p → offs β (tgt r α c t p).1 ≤ 0) → ∀ v, s ≤ v → v ≤ t → Indoors r α c b b' l l' v ∧ LooseOrder r α c b b' l l' v) ∧
      ((¬ ∃ g, SevenLooseCut.Called r α c t g ∧ ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) ∨
        (∃ β p, Leads (plc r α c t) β p ∧ (tgt r α c t p).1 ≠ β) ∨
        (∃ i j, i ≠ j ∧ Inner w.1.n (plc r α c t i).1 ∧ Inner w.1.n (plc r α c t j).1 ∧ tgt r α c t i ≠ plc r α c t i ∧ tgt r α c t j ≠ plc r α c t j) ∨
        ((∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) ∧ ∃ g f X, SevenLooseCut.Called r α c t g ∧ Inner w.1.n (plc r α c t f).1 ∧ f ≠ g ∧
          (∀ i, i ≠ f → Inner w.1.n (plc r α c t i).1 → tgt r α c t i = plc r α c t i) ∧ Views w.1.col (plc r α c t) g (w.1.col g) X ∧ Crosses r α c l l' f g (w.1.col g) X t ∧
          tgt r α c t f ≠ plc r α c t f ∧ (palette w.1.col).card = 2 ∧ rk (palette w.1.col) (w.1.col f) = 1 ∧ rk (palette w.1.col) (w.1.col g) = 2 ∧
          rowOf w.1.col (row X 2) f < (tgt r α c t f).2 ∧ (tgt r α c t f).2 ≤ row X 2 + 1 / 4)) := by
  have left := over_or_left_low D n8 hF hH hN hJ K (T := T)
  generalize SevenLastPending.leftEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) = L at hE left
  rcases left hE with h | ⟨t, st, tT, hL, first, S, LO, h⟩
  · exact .inl h
  by_cases hO : ∃ u ≤ T, Over r α c u
  · exact .inl hO
  refine .inr ⟨t, st, tT, hL, first, S, LO, h.imp id (Or.imp id (Or.imp id ?_))⟩
  rintro ⟨hb, g, f, a, X, hc, hf, hfg, rest, V, C, hp, h⟩
  have hs := still f (D.inner s hf)
  obtain rfl := h.resolve_right fun h => h.2.1 hs
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun u hu h => hO ⟨u, hu, h⟩⟩
  have JK := LO fun β p h => by rw [(hb β p h).2, offs_base (ne_zero D.n5 D.even h.1)]
  obtain ⟨h1, h2, h3, h4, h5⟩ := SevenLastCross.true_narrow O n8 tT st JK first hc (fun β p h => (hb β p h).1) hf hfg V C rfl (.inl hs)
  rw [h3] at h4 h5
  exact ⟨hb, g, f, X, hc, hf, hfg, rest, V, C, hp, h1, h2, h3, by exact_mod_cast h4, by exact_mod_cast h5⟩

end runs

end SevenLastCrossLow

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
