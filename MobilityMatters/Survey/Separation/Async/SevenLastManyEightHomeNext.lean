module

public import MobilityMatters.Survey.Separation.Async.SevenLastManyEightHomeState
public import MobilityMatters.Survey.Separation.Async.SevenLastManyEightCallRay

/-!
# Even teams, eight robots, C1 with three or more colours: what follows the second case of `HomeState`

Hub task 7931, after 7909 (`SevenLastManyEightHomeState.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler
(ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result: the second case of `HomeState` is over in time or in the class `NextState`, a condition on one state; the run
that task 7909 gave for the second case is over; the states of both cases with all targets on one level go to the residual of task 7925.  The first case outside this class, item (1), and item (3) stay OPEN.**

`HomeState` is the state at C1 in the class `HomeLed`: each half has a follower of the colour of its own leader, all leaders are on their base columns, and `g` is called and reads the colour `a` and the level `X`.  In its first case `a` is the
colour of `g`, in its second case it is another one, and `g` is `3/4` or more off its row.  Let `Y` be the row of `a` for the level `X`.  The *gap* of a robot is its height over its own row.

## The second case

**`NextState`**, for `a` not the colour of `g`, at the time `t` of the last step:
1. both leaders have the colour `a`;
2. every resting follower but `g` has the colour `a` and is at `Y`;
3. `NextMeets`: every other follower but `g` can come to `Y`, or to its row under `Y`, on the way to its target;
4. one of the leaders is at most `3/4` over `Y`, with its place or its target.

**`homeNext_second`**: the start is over in time, or `NextState` holds.  So it is over in time if the leaders have different colours, if a follower of another colour than `a` rests beside `g`, if a pending target stops over `Y`, or if both leaders are, with
their targets, more than `3/4` over `Y`.

*Proof.*  Two followers rest: `k` in the half of `g`, with gap `0` for `X`, and `f` in the other half, with gap in `[-1/4, 0]`.  The pending ones only go down.  While no leader has a good view, this is kept (`NextHeld`):
* *Nobody but `g` reads a level* (`no_read`).  If the rank of `a` is greater than that of `g`, a view that fits `g` is for a level at most `X - 1/2`, which does not fit `k`, and `k` itself does not fit `f`; at the edge, gap `-1/4`, `f` would be shown by a leader
  at the wrong side.  If it is smaller, the level is at least `X + 1/4`, all followers but `g` are off their rows, and one of them has no leader that can show it.
* *`g` reads `a` again*, at a level in `[X - 1/4, X]` (`self_read`), so it stays near `Y`.
* *A leader never sees a final phase* (`no_final`).  A good view of a leader is then a service at a level `Z`: both leaders on their bases at `Z`, every follower at `Z` or on its row for `Z`.  This `Z` can only be the height of `k` (`level`, `good_view`),
  and the same holds for the home line (`home_level`).

If some pending follower cannot come to this height or to its row under it, there is never such a view (`dark_of_not_meets`), and the start is over by `dark_over`.  Else the resting followers have one colour, which is `a`, and it is the colour of both
leaders (`homeNext_colours`).  If both leaders are high, a leader without a good view goes out before it goes down (`NextHigh.next`), so it never is on its base at the height of `k` (`dark_of_high`), and the start is over.

**The residual is smaller**: `HomeNextLeft` is `HomeFloorsLeft` of task 7909 with `NextState` added, and `HomeNextLeft.old` proves the containment.  In the first case `NextState` says nothing.

**`second_reached_over`**: the run of `second_reached` is over at a later time, so it is not a counterexample.  Its state at `t` is in `HomeState`, and `NextState` is false there: both leaders are `7/2` over `Y`.

## All targets on one level, both cases

**`NextLevel`**: three colours or more, both leaders have the colour `a`, it is the last colour of the followers, the targets of all other followers but `g` are at `Y`, and the targets of the followers of the colour `a` are at least `Y - 1/4`.  Then `Cast`, `Sides`
and `Sinks` hold at `t` (`homeNext_sinks`), in the first and in the second case, and by task 7925 the start is over in time, or `CallRayLeft` holds from this state (`HomeRayLeft`).  **`over_or_homeNext_ray` takes `NextLevel` out of the residual and has
`HomeRayLeft` as one more alternative.  This exchanges one open state for another one; that `HomeRayLeft` is contained in `HomeFloorsLeft` is not proved.**

## Status

*Duo* is `D : Duo`: an admitted run of an even team with the leaders `l`, `l'` on the bases `b`, `b'`.  *Open* is `O : Opn`: Duo, `IsFrame`, and the start is not over up to `T`; so what has it is a step of a proof by contradiction.  *Low* is `hH : Low`
(`H` bounds the heights of the leaders over the robots at time `0`).  *Sizes* are `hN : H + 1 + 6κ + 9 + 2δ/α ≤ Nδ/α` and `hJ : H + 1 + 8κ + 10 ≤ Jδ/α`, with `κ` colours.  *Team* is `tm : Team` (at `t` or `τ`).  *Start* is `S : NextStart` (the state of the second
case at `t`, in numbers), *Held* is `K : NextHeld` (what is kept, at `τ`).  *Read* is `V : Views` (`g` reads `a` and `X` at `t`).

| Theorem | Hypotheses | Status |
|---|---|---|
| **`over_or_homeNext`** | Duo, `n = 8`, `hF : IsFrame`, Low, Sizes, `K : RestRooted` at `s`, `W : HomeLed`, `homeNextEpochs` epochs | PROVED here, over time: over, or `LeaderLeft`, or `HomeNextLeft`; the last two are OPEN |
| **`over_or_homeNext_ray`** | the same, with `2 + callEpochs` epochs more | PROVED here, over time: over, or `LeaderLeft`, or `HomeNextLeft` without `NextLevel`, or `HomeRayLeft`; the last three are OPEN |
| **`homeNext_second`** | Open, `n ≥ 8`, Low, Sizes, `W : HomeLed`, `home` (leaders and their targets on the base columns at `t`), `call`, Read, `S : HomeState`, `darkEpochs` epochs from `t` | PROVED here: `NextState` |
| **`second_reached_over`** | `0 < δ ≤ 1/50` | PROVED here: one run of eight robots |
| **`HomeNextLeft.old`**, `HomeNextWith.old` | the new residual | PROVED here: `HomeFloorsLeft` |
| `homeNext_of_floors` | Duo, `n ≥ 8`, `hF`, Low, Sizes, `W`, `h : HomeFloorsLeft` up to `T'`, `darkEpochs` epochs from `T'` | PROVED here: over, or `HomeNextLeft` |
| `homeNext_level` | Duo, `n ≥ 8`, `hF`, Low, `hN` and `hJ` without the `1`, `W`, `h : HomeNextLeft` up to `T'`, two epochs from `T'` and `callEpochs` after them | PROVED here: over, or the residual without `NextLevel`, or `HomeRayLeft` |
| `homeNext_sinks` | Duo, Team, `W`, `rg` (`g` rests), `S : HomeState`, `L : NextLevel` | PROVED here: `Cast` and `Sinks` |
| `homeNext_colours` | Duo, Team, `S : HomeState`, Start, `M : NextMeets` at the height of `k` | PROVED here, one state |
| `homeNext_start` | Duo, Team, `W`, Read, `S : HomeState`, `ne` (`a` is not the colour of `g`) | PROVED here: Start for some `k`, `f`, `h` |
| `homeNext_ends` | Open, Low, Sizes, Start, `gt` (`g` is at most at `Y` at `t`), `run` (Held and `NextDark` from `t` to `T`), `darkEpochs` epochs | PROVED here: impossible |
| `NextHeld.next` | Open, `n ≥ 8`, `τ ≤ T`, Start, Held, `NextDark` at `τ` | PROVED here, one event |
| `NextHeld.dark_of_not_meets` | Open, Start, Held, `hM` (`NextMeets` fails at `t`) | PROVED here: `NextDark` |
| `NextHeld.dark_of_high` | Open, `τ ≤ T`, Start, Held, `h1`, `h2` (both leaders are `NextHigh`) | PROVED here: `NextDark` |
| `NextHigh.next` | Open, `τ ≤ T`, `hB` (no home line, no good view of `l'`), `hk`, `yk` (a follower `k` is at the height `Y`), `h : NextHigh` | PROVED here, one event |
| `NextHeld.start` | Start, `sd : Sides`, `hg` (`g` rests), `own` (`g` is at most `1/4` under `Y`) | PROVED here: Held at `t` |
| `NextHeld.no_read`, `NextHeld.self_read` | Start, Held, Duo, `n ≥ 8`, Team, `V` (a view at `τ`); `no_read` also `ig` (not `g`) | PROVED here, one view |
| `NextHeld.no_final`, `NextHeld.good_view` | Start, Held, Duo, `hp` (a leader); `no_final` also Team and `F : InFinal`, `good_view` also `hS` (a good view) | PROVED here, one view |
| `NextHeld.level`, `NextHeld.home_level` | Start, Held; `F` (all followers at `Z` or on their rows for it); Duo and `hH : HomeX` | PROVED here, one state |
| `NextHeld.gap_k`, `gap_f`, `gap_le` | Start, Held; `gap_le` also `hi`, `ig` (a follower, not `g`) | PROVED here, one state |
| `NextStart.ranks` | Start | PROVED here |
| `homeNext_foll` | Open, `τ ≤ T`, `S : Sides`, `hi` (a follower) | PROVED here, one event |
| `homeNext_side` | Duo, `hB` (no home line, no good view of `l'`), `S` (`l'` is not inside) | PROVED here, one event |
| `homeNext_low` | none | PROVED here: `Low` for some `H` |
| `NextStart`, `NextHeld`, `NextDark`, `NextMeets`, `NextHigh`, `NextState`, `NextLevel`, `HomeNextWith`, `HomeNextLeft`, `HomeRayLeft`, `homeNextEpochs` | | DEFINED |
| The first case of `HomeState` without `NextLevel` (item 1) | | OPEN |
| `NextState` in the second case without `NextLevel` (the rest of item 2) | | OPEN |
| The floor for the exception of `Floors`, and the second case with `a` of lower rank than the colour of `g` (item 3) | | OPEN |

No search and no simulation was made for this file; everything is a proof.

## Not covered here

* **The first case of `HomeState`** (item 1), unless `NextLevel` holds.  By hand: the pending followers may all stop with one gap, so views for a level near `X` stay possible, and the level can go down; the argument of this file does not apply.
* **`NextState` in the second case**, unless `NextLevel` holds: neither that it is over in time, nor that it is reached.  No run into `NextState` with `a` not the colour of `g` is given.
* **What follows `NextLevel`** beyond task 7925: `CallRayLeft` stays open.
* **The floor for the exception of `Floors`** (item 3): in the second case no floor is proved for the nearest follower of the half of `g` if it is pending, nor for the pending ones of this half if `g` is the nearest one.  `NextMeets` bounds these targets only from above.
* **The second case with `a` of lower rank than the colour of `g`** (item 3): neither excluded nor reached.  `homeNext_second` holds for both orders of the ranks.
* `Bunch` is not reached by any theorem here.
* `LeaderLeft`; two or more wearers outside `HomeLed`; colours that are not `Graded`; starts that are not `RestRooted`.
* The time at which the run of `second_reached_over` is over, as a number; other runs into the second case.
* An admitted run that is never over: none is given and none is claimed.
* Odd teams, `n = 4` and `n = 6`, and what happens after the start is over.  `over_or_homeNext` is for `n = 8` only.
* The printed program.

## Source

* [Flocchini2025Separation] P. Flocchini, N. Santoro, Y. Sudo, K. Wada, pp. 186-189 (Theorem 2 and its program; the signals of the leaders on p. 188), of which this is a revision.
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

namespace SevenLastManyEightHomeNext

open SevenSeenService (halfOf mem_half below far same_half)
open SevenLastFalls (Views look_read gap_eq rk_close)
open SevenLastPending (Crowd First crowd_eight)
open SevenRowGroups (ne_zero offs_base)
open SevenLooseInner (LastStep)
open SevenLastTwoOld (offRows mem_off)
open SevenLastManyPlaces (C1)
open SevenLastManyLeader (LeaderLeft)
open SevenLastManyHues (huesEpochs)
open SevenLastOutsideOld (RestRooted)
open SevenLooseBreak (Opn Low)
open SevenSpan (plc tgt)
open SevenMixed (Duo Snd)
open SevenOver (HomeX WaitX part_snd offs_self)
open SevenLoosePending (team_le)
open SevenLastManyEightLook (Cast Sides Sinks Early Late lead_view mix_ge mix_le)
open SevenLastManyEightCast (IsFol)
open SevenLastAloneAfter (dark_over darkEpochs)
open SevenLastManyEightTwoWear (HomeLed HomeState same apart in_half)
open SevenLastManyEightHomeState (Floors HomeFloorsLeft over_or_floors)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' β β' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g k f h p p' i q : Fin w.1.n} {a : Fin w.1.m} {s t τ T N J : ℕ} {H X : ℝ}

/-! ## 1. The state of the second case -/

/-- **The state of the second case, in numbers.** -/
structure NextStart (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' : ℝ) (l l' g k f h : Fin w.1.n) (a : Fin w.1.m) (X : ℝ) (t : ℕ) : Prop where
  ne : a ≠ w.1.col g
  mem : a ∈ palette w.1.col
  fol : IsFol r α c g ∧ IsFol r α c k ∧ IsFol r α c f ∧ IsFol r α c h
  dist : k ≠ g ∧ f ≠ g ∧ f ≠ k
  led : a = w.1.col l
  hue : w.1.col h = a
  gapk : gap w.1.col (plc r α c t) X k = 0
  gapf : -(1 / 4) ≤ gap w.1.col (plc r α c t) X f ∧ gap w.1.col (plc r α c t) X f ≤ 0
  edge : gap w.1.col (plc r α c t) X f ≠ 0 → w.1.col f = w.1.col l'
  own : Own b' (plc r α c t f).1
  rest : tgt r α c t k = plc r α c t k ∧ tgt r α c t f = plc r α c t f
  old : ∀ i, IsFol r α c i → i ≠ g → gap w.1.col (plc r α c t) X i ≤ 0 ∧ (tgt r α c t i).2 ≤ (plc r α c t i).2

/-- **What is kept from `t` on.** -/
structure NextHeld (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' g : Fin w.1.n) (a : Fin w.1.m) (X : ℝ) (t τ : ℕ) : Prop where
  sides : Sides r α c b b' l l' τ
  keep : ∀ i, IsFol r α c i → i ≠ g → (tgt r α c τ i).2 = (tgt r α c t i).2 ∧ (tgt r α c t i).2 ≤ (plc r α c τ i).2 ∧ (plc r α c τ i).2 ≤ (plc r α c t i).2
  self : (row X (rk (palette w.1.col) a) - 1 / 2 ≤ (plc r α c τ g).2 ∧ (plc r α c τ g).2 ≤ row X (rk (palette w.1.col) a) + 1 / 4) ∧
    row X (rk (palette w.1.col) a) - 1 / 2 ≤ (tgt r α c τ g).2 ∧ (tgt r α c τ g).2 ≤ row X (rk (palette w.1.col) a) + 1 / 4

/-- The rank of the colour of `g` is another one. -/
theorem NextStart.ranks (S : NextStart r α c b' l l' g k f h a X t) :
    (rk (palette w.1.col) (w.1.col g) : ℝ) + 1 ≤ rk (palette w.1.col) a ∨ (rk (palette w.1.col) a : ℝ) + 1 ≤ rk (palette w.1.col) (w.1.col g) := by
  by_contra hcon
  push Not at hcon
  have hne : rk (palette w.1.col) a ≠ rk (palette w.1.col) (w.1.col g) := fun e1 => S.ne (rk_close S.mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)) (by rw [e1]; simp))
  rcases Nat.lt_or_gt_of_ne hne with h1 | h1
  · exact absurd hcon.2 (not_lt.2 (by exact_mod_cast h1))
  · exact absurd hcon.1 (not_lt.2 (by exact_mod_cast h1))

/-! ## 2. Who can read what -/

section heights

variable (S : NextStart r α c b' l l' g k f h a X t) (K : NextHeld r α c b b' l l' g a X t τ)
include S K

theorem NextHeld.gap_k (Y : ℝ) : gap w.1.col (plc r α c τ) Y k = X - Y := by
  have h1 := K.keep k S.fol.2.1 S.dist.1
  have h2 := S.gapk
  rw [S.rest.1] at h1
  rw [gap_eq] at h2 ⊢
  linarith [h1.2.1, h1.2.2, le_antisymm h1.2.2 h1.2.1]

theorem NextHeld.gap_f (Y : ℝ) : gap w.1.col (plc r α c τ) Y f = gap w.1.col (plc r α c t) X f + (X - Y) := by
  have h1 := K.keep f S.fol.2.2.1 S.dist.2.1
  rw [S.rest.2] at h1
  rw [gap_eq, gap_eq, le_antisymm h1.2.2 h1.2.1]
  ring

theorem NextHeld.gap_le (Y : ℝ) (hi : IsFol r α c i) (ig : i ≠ g) : gap w.1.col (plc r α c τ) Y i ≤ X - Y := by
  have h1 := (K.keep i hi ig).2.2
  have h2 := (S.old i hi ig).1
  rw [gap_eq] at h2 ⊢
  linarith

/-- **No follower but `g` reads a level.** -/
theorem NextHeld.no_read (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (tm : Team (plc r α c τ) w.1.col e) (ig : i ≠ g) {a' : Fin w.1.m} {Y : ℝ}
    (V : Views w.1.col (plc r α c τ) i a' Y) : False := by
  have fo : ∀ {j}, IsFol r α c j → Foll w.1.n (plc r α c τ j).1 := fun hj => (D.inner τ hj).foll
  obtain ⟨g1, g2⟩ := V.others g ig.symm (fo S.fol.1)
  obtain ⟨g3, g4⟩ := abs_le.1 g1
  have s1 := K.self.1
  unfold row at s1
  rw [gap_eq] at g3 g4
  rcases S.ranks with hr | hr
  · have hY : Y ≤ X - 1 / 2 := by linarith [s1.2]
    by_cases ik : i = k
    · obtain ⟨f1, f2⟩ := V.others f (fun h1 => S.dist.2.2 (h1.trans ik)) (fo S.fol.2.2.1)
      rw [K.gap_f S] at f1 f2
      have f3 := (abs_le.1 f1).2
      have f4 := S.gapf.1
      have e1 : gap w.1.col (plc r α c t) X f = -(1 / 4) := by linarith
      have e2 : X - Y = 1 / 2 := by linarith
      obtain ⟨β₀, p₀, hp, c1, tw, -⟩ := f2 (by rw [e1, e2]; norm_num)
      have cf := S.edge (by rw [e1]; norm_num)
      obtain ⟨β₁, p₁, hp₁, c2, -⟩ := g2 (by rw [gap_eq]; intro h0; linarith [s1.2])
      have col : (plc r α c τ f).1 = (plc r α c t f).1 := D.column τ (D.inner t S.fol.2.2.1)
      have ow : Own b' (plc r α c τ f).1 := by rw [col]; exact S.own
      have hl : w.1.col l = w.1.col l' := by
        rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact c1.trans cf
        · rcases tw with ⟨h1, -⟩ | ⟨-, h1⟩
          · rw [e1, e2] at h1; norm_num at h1
          · exact absurd ow h1
      rcases D.third hp₁ with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact S.ne (S.led.trans c2)
      · exact S.ne (S.led.trans (hl.trans c2))
    · have h1 := (abs_le.1 (V.others k (Ne.symm ik) (fo S.fol.2.1)).1).2
      rw [K.gap_k S] at h1
      linarith
  · have hY : X + 1 / 4 ≤ Y := by linarith [s1.1]
    obtain ⟨j, jM, hj, jF⟩ := (crowd_eight (t := τ) D n8 i g).free tm D.even
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at jM
    have jf : IsFol r α c j := D.inner 0 (SevenLooseHalt.inner_of tm hj)
    have h1 := K.gap_le S Y jf jM.2
    obtain ⟨β₀, p₀, hp, c1, -, cl, -⟩ := (V.others j jM.1 hj).2 (by intro h0; linarith)
    exact jF ⟨β₀, p₀, hp, c1, fun q hq => cl q fun h' => hq (by simp [h'])⟩

/-- **What `g` reads**: its colour `a` again, and a level in `[X - 1/4, X]`. -/
theorem NextHeld.self_read (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (tm : Team (plc r α c τ) w.1.col e) {a' : Fin w.1.m} {Y : ℝ} (V : Views w.1.col (plc r α c τ) g a' Y) :
    a' = a ∧ X - 1 / 4 ≤ Y ∧ Y ≤ X := by
  obtain ⟨j, jM, hj, jF⟩ := (crowd_eight (t := τ) D n8 g g).free tm D.even
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at jM
  have jf : IsFol r α c j := D.inner 0 (SevenLooseHalt.inner_of tm hj)
  have h1 := K.gap_le S Y jf jM.2
  have h0 : gap w.1.col (plc r α c τ) Y j = 0 := by
    by_contra hne
    obtain ⟨β₀, p₀, hp, c1, -, cl, -⟩ := (V.others j jM.1 hj).2 hne
    exact jF ⟨β₀, p₀, hp, c1, fun q hq => cl q fun h' => hq (by simp [h'])⟩
  have h2 := (abs_le.1 (V.others k S.dist.1 (D.inner τ S.fol.2.1).foll).1).2
  rw [K.gap_k S] at h2
  have s1 := K.self.1
  obtain ⟨o1, o2⟩ := abs_le.1 V.own.1
  unfold row at s1 o1 o2
  exact ⟨rk_close V.mem S.mem (abs_lt.2 ⟨by linarith [s1.2], by linarith [s1.1]⟩), by linarith, by linarith⟩

/-- **No place of a final phase**, for the view of a leader. -/
theorem NextHeld.no_final (D : Duo r α c e b b' l l') (tm : Team (plc r α c τ) w.1.col e) (hp : Leads (plc r α c τ) β p) {a' : Fin w.1.m} {Y : ℝ}
    (F : InFinal w.1.n (palette w.1.col) (SevenSeenInside.seenBy w.1.col (plc r α c τ) p a') Y) : False := by
  have fo : ∀ {j}, IsFol r α c j → Foll w.1.n (plc r α c τ j).1 := fun hj => (D.inner τ hj).foll
  have see : ∀ {j}, IsFol r α c j → (plc r α c τ j, w.1.col j) ∈ SevenSeenInside.seenBy w.1.col (plc r α c τ) p a' := fun {j} hj =>
    Finset.mem_image.2 ⟨j, Finset.mem_univ _, by simp only [SevenLooseHalt.ne_of tm (fo hj) hp, ite_false]⟩
  have F1 : ∀ {j}, IsFol r α c j → |gap w.1.col (plc r α c τ) Y j| ≤ 1 / 4 := fun {j} hj => (F.1 _ (see hj) (fo hj)).1
  have F2 : ∀ {i j}, IsFol r α c i → IsFol r α c j → gap w.1.col (plc r α c τ) Y i ≠ 0 → gap w.1.col (plc r α c τ) Y j ≠ 0 → w.1.col j = w.1.col i := fun {i j} hi hj h1 h2 =>
    ((F.1 _ (see hi) (fo hi)).2 h1).1 _ (see hj) (fo hj) h2
  obtain ⟨g3, g4⟩ := abs_le.1 (F1 S.fol.1)
  obtain ⟨k3, k4⟩ := abs_le.1 (F1 S.fol.2.1)
  have s1 := K.self.1
  unfold row at s1
  rw [gap_eq] at g3 g4
  rw [K.gap_k S] at k3 k4
  rcases S.ranks with hr | hr
  · linarith [s1.2]
  · have hY : X + 1 / 4 ≤ Y := by linarith [s1.1]
    have hg : h ≠ g := fun h1 => S.ne (h1 ▸ S.hue).symm
    have h1 := K.gap_le S Y S.fol.2.2.2 hg
    exact S.ne (S.hue.symm.trans (F2 S.fol.1 S.fol.2.2.2 (by rw [gap_eq]; intro h0; linarith [s1.1]) (by intro h0; linarith)))

/-- The only level at which every follower can be on the level or on its row is the height of `k`. -/
theorem NextHeld.level {Y : ℝ} (F : ∀ j, IsFol r α c j → (plc r α c τ j).2 = Y ∨ (plc r α c τ j).2 = Y - ((rk (palette w.1.col) (w.1.col j) : ℝ) + 1 / 2)) :
    Y = (plc r α c t k).2 := by
  have h1 := K.gap_k S X
  have k1 := K.keep k S.fol.2.1 S.dist.1
  rw [S.rest.1] at k1
  have k2 := le_antisymm k1.2.2 k1.2.1
  have s1 := K.self.1
  unfold row at s1
  rw [gap_eq] at h1
  have ha : (0 : ℝ) ≤ rk (palette w.1.col) a := Nat.cast_nonneg _
  rcases F k S.fol.2.1 with h2 | h2
  · rw [← h2, k2]
  · exfalso
    have hY : Y = X := by linarith
    rcases F g S.fol.1 with h3 | h3
    · linarith [s1.2]
    · rcases S.ranks with hr | hr <;> linarith [s1.1, s1.2]

/-- **A good view of a leader**: both leaders are on their base columns at the height of `k`, and every follower is at this height or on its row under it. -/
theorem NextHeld.good_view (D : Duo r α c e b b' l l') (hp : Leads (plc r α c τ) β p) (hS : Snd w.1.col (plc r α c τ) p) :
    (∀ β q, Leads (plc r α c τ) β q → plc r α c τ q = (β, (plc r α c t k).2)) ∧
      ∀ j, IsFol r α c j → (plc r α c τ j).2 = (plc r α c t k).2 ∨ (plc r α c τ j).2 = (plc r α c t k).2 - ((rk (palette w.1.col) (w.1.col j) : ℝ) + 1 / 2) := by
  have tm := team_le D (SevenLooseHalt.inside_of D hS)
  have side : ∀ β q, Leads (plc r α c τ) β q → 0 ≤ offs β (plc r α c τ q).1 := fun β q hq => by
    rcases D.third hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [K.sides.1.1, K.sides.2.1]
  obtain ⟨a', -, Y, h1 | ⟨h1, -, h2⟩⟩ := lead_view tm D.even hp side hS
  · exact (K.no_final S D tm hp h1).elim
  · have h3 : ∀ j, IsFol r α c j → (plc r α c τ j).2 = Y ∨ (plc r α c τ j).2 = Y - ((rk (palette w.1.col) (w.1.col j) : ℝ) + 1 / 2) := fun j hj =>
      h2 j (SevenLooseHalt.ne_of tm (D.inner τ hj).foll hp) (D.inner τ hj).foll
    obtain rfl := K.level S h3
    exact ⟨h1, h3⟩

/-- The home line can only be at the height of `k`. -/
theorem NextHeld.home_level (D : Duo r α c e b b' l l') {Y : ℝ} (hH : HomeX (plc r α c τ) Y) : Y = (plc r α c t k).2 :=
  K.level S fun j hj => .inl (hH.1 j (D.inner τ hj))

end heights

/-! ## 3. One event, and the end -/

/-- **One event for a follower**: it goes on, or it looks and keeps its place, or it reads a colour and a level, and then the leaders are on their base columns. -/
theorem homeNext_foll (O : Opn r α c e b b' l l' T) (ht : τ ≤ T) (S : Sides r α c b b' l l' τ) (hi : IsFol r α c i) :
    (∃ γ : ℝ, 0 ≤ γ ∧ γ ≤ 1 ∧ (plc r α c (τ + 1) i).2 = (plc r α c τ i).2 + γ * ((tgt r α c τ i).2 - (plc r α c τ i).2) ∧ (tgt r α c (τ + 1) i).2 = (tgt r α c τ i).2) ∨
    ((tgt r α c τ i).2 = (plc r α c τ i).2 ∧ (plc r α c (τ + 1) i).2 = (plc r α c τ i).2 ∧
      ((tgt r α c (τ + 1) i).2 = (plc r α c τ i).2 ∨ Team (plc r α c τ) w.1.col e ∧ ∃ a Y, Views w.1.col (plc r α c τ) i a Y ∧ ∃ γ s : ℝ, 0 ≤ γ ∧ γ ≤ 1 ∧
        (tgt r α c (τ + 1) i).2 = (plc r α c τ i).2 + γ * (row Y (rk (palette w.1.col) a) + s - (plc r α c τ i).2) ∧ |s| ≤ 1 / 4)) := by
  have D := O.duo
  have hi := D.inner τ hi
  rcases D.one τ i with ⟨γ, g0, g1, e1, e2⟩ | ⟨-, e0, e1, hT⟩
  · exact .inl ⟨γ, g0, g1, by rw [e1]; rfl, by rw [e2]⟩
  refine .inr ⟨by rw [e0], by rw [e1], ?_⟩
  by_cases out : ∃ β p, Leads (plc r α c τ) β p ∧ 0 < offs β (plc r α c τ p).1
  · obtain ⟨β, p, hp, h⟩ := out
    exact .inl (by rw [SevenLastMono.out_stay O ht hi hT hp h])
  have hin : ∀ β p, Leads (plc r α c τ) β p → offs β (plc r α c τ p).1 ≤ 0 := fun β p hp => not_lt.1 fun h1 => out ⟨β, p, hp, h1⟩
  have home : ∀ β p, Leads (plc r α c τ) β p → (plc r α c τ p).1 = β := by
    intro β p hp
    have h4 := hin β p hp
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact SevenHaltSix.base_of_offs D.b0 (le_antisymm h4 S.1.1)
    · exact SevenHaltSix.base_of_offs D.b0' (le_antisymm h4 S.2.1)
  rcases look_read (team_le D hin) D.even hi.foll hT home with h1 | ⟨a, Y, V, γ, s, g0, g1, hz, hs, -⟩
  · exact .inl (by rw [h1])
  · exact .inr ⟨team_le D hin, a, Y, V, γ, s, g0, g1, hz, hs⟩

/-- One event for a leader without a good view: it does not go inside. -/
theorem homeNext_side (D : Duo r α c e b b' l l') (hB : (¬ ∃ H, HomeX (plc r α c τ) H) ∧ ¬ Snd w.1.col (plc r α c τ) l') (S : 0 ≤ offs b' (plc r α c τ l').1 ∧ 0 ≤ offs b' (tgt r α c τ l').1) :
    0 ≤ offs b' (plc r α c (τ + 1) l').1 ∧ 0 ≤ offs b' (tgt r α c (τ + 1) l').1 := by
  rcases D.one τ l' with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · rw [e1, e2]
    refine ⟨?_, S.2⟩
    show 0 ≤ offs b' ((plc r α c τ l').1 + γ * ((tgt r α c τ l').1 - (plc r α c τ l').1))
    rw [SevenReturns.offs_mix D.b0']
    exact mix_ge g0 g1 S.1 S.2
  · rw [e1]
    exact ⟨S.1, (le_min (by norm_num) S.1).trans (D.bad_mono hl hB).1⟩

/-- No good view for a leader, and no home line. -/
def NextDark (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l l' : Fin w.1.n) (τ : ℕ) : Prop :=
  (¬ ∃ H, HomeX (plc r α c τ) H) ∧ ¬ Snd w.1.col (plc r α c τ) l ∧ ¬ Snd w.1.col (plc r α c τ) l'

/-- **One event keeps the state**, as long as the leaders have no good view. -/
theorem NextHeld.next (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (ht : τ ≤ T) (S : NextStart r α c b' l l' g k f h a X t) (K : NextHeld r α c b b' l l' g a X t τ) (N : NextDark r α c l l' τ) :
    NextHeld r α c b b' l l' g a X t (τ + 1) := by
  have D := O.duo
  refine ⟨⟨homeNext_side D.symm ⟨N.1, N.2.1⟩ K.sides.1, homeNext_side D ⟨N.1, N.2.2⟩ K.sides.2⟩, fun i hi ig => ?_, ?_⟩
  · obtain ⟨k1, k2, k3⟩ := K.keep i hi ig
    rcases homeNext_foll O ht K.sides hi with ⟨γ, g0, g1, e1, e2⟩ | ⟨e0, e1, e2 | ⟨tm, a', Y, V, -⟩⟩
    · rw [e1, e2, k1]
      exact ⟨rfl, mix_ge g0 g1 k2 le_rfl, mix_le g0 g1 k3 (k2.trans k3)⟩
    · rw [e1, e2, ← e0, k1]
      exact ⟨rfl, le_rfl, by rw [← k1, e0]; exact k3⟩
    · exact (K.no_read S D n8 tm ig V).elim
  · obtain ⟨⟨k1, k2⟩, k3, k4⟩ := K.self
    rcases homeNext_foll O ht K.sides S.fol.1 with ⟨γ, g0, g1, e1, e2⟩ | ⟨e0, e1, e2 | ⟨tm, a', Y, V, γ, s, g0, g1, e2, hs⟩⟩
    · rw [e1, e2]
      exact ⟨⟨mix_ge g0 g1 k1 k3, mix_le g0 g1 k2 k4⟩, k3, k4⟩
    · rw [e1, e2]
      exact ⟨⟨k1, k2⟩, k1, k2⟩
    · obtain ⟨rfl, y1, y2⟩ := K.self_read S D n8 tm V
      obtain ⟨s1, s2⟩ := abs_le.1 hs
      rw [e1, e2]
      refine ⟨⟨k1, k2⟩, mix_ge g0 g1 k1 ?_, mix_le g0 g1 k2 ?_⟩ <;> · unfold row; linarith

/-- **The end**: if the leaders never have a good view, the start is over in time. -/
theorem homeNext_ends (O : Opn r α c e b b' l l' T) (hH : Low r α c H l l') (hN : H + 1 + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 1 + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (S : NextStart r α c b' l l' g k f h a X t) (gt : (plc r α c t g).2 ≤ row X (rk (palette w.1.col) a))
    (run : ∀ τ, t ≤ τ → τ ≤ T → NextHeld r α c b b' l l' g a X t τ ∧ NextDark r α c l l' τ) (hE : r.EpochsBetween (darkEpochs J N) t T) : False := by
  have D := O.duo
  have tT := epochs_le hE
  have R := ((O.rels hH).2 t tT).2
  have hH' : Low r α c (H + 1) l l' := ⟨by linarith [hH.1], fun g => ⟨by linarith [(hH.2 g).1], by linarith [(hH.2 g).2]⟩⟩
  obtain ⟨M, hM⟩ : ∃ M, M = max (plc r α c t l').2 (tgt r α c t l').2 := ⟨_, rfl⟩
  have m1 : (plc r α c t l').2 ≤ M := hM ▸ le_max_left _ _
  have m2 : (tgt r α c t l').2 ≤ M := hM ▸ le_max_right _ _
  have low : ∀ j, IsFol r α c j → M ≤ (plc r α c t j).2 + (H + 4 * (palette w.1.col).card + 5) ∧ M ≤ (tgt r α c t j).2 + (H + 4 * (palette w.1.col).card + 5) := fun j hj => by
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := R j (D.inner t hj)
    rw [hM]; exact ⟨max_le h1 h3, max_le h2 h4⟩
  obtain ⟨u, h3, h4⟩ := dark_over (k := k) (y := (plc r α c t k).2) (F := M - (H + 1 + 4 * (palette w.1.col).card + 5)) D O.frame hH' hN hJ S.fol.2.1
    ⟨fun τ h1 h2 => (run τ h1 h2).2.1, fun τ h1 h2 => (run τ h1 h2).2.2.2, fun τ h1 h2 i hi => by
        have hi : IsFol r α c i := D.inner 0 hi
        by_cases ig : i = g
        · subst ig
          linarith [(run τ h1 h2).1.self.1.1, (low i hi).1]
        · linarith [((run τ h1 h2).1.keep i hi ig).2.1, (low i hi).2],
      fun τ h1 h2 => by
        have h3 := (run τ h1 h2).1.keep k S.fol.2.1 S.dist.1
        rw [S.rest.1] at h3
        exact ⟨le_antisymm h3.2.2 h3.2.1, h3.1⟩⟩
    ⟨by linarith, by linarith⟩ hE
  exact O.opn u h3 h4

/-! ## 4. When the leaders have no good view -/

/-- **Every follower but `g` can come to the level `Y`, or to its row under it**: a condition on the places and targets at `t`. -/
def NextMeets (r : SepERun (axesAt δ) program w.1 w.junk) (α c Y : ℝ) (g : Fin w.1.n) (t : ℕ) : Prop :=
  ∀ q, q ≠ g → Inner w.1.n (plc r α c t q).1 → ∃ y, (y = Y ∨ y = Y - ((rk (palette w.1.col) (w.1.col q) : ℝ) + 1 / 2)) ∧ (tgt r α c t q).2 ≤ y ∧ y ≤ (plc r α c t q).2

theorem NextHeld.start (S : NextStart r α c b' l l' g k f h a X t) (sd : Sides r α c b b' l l' t) (hg : tgt r α c t g = plc r α c t g)
    (own : -(1 / 4) ≤ (plc r α c t g).2 - row X (rk (palette w.1.col) a) ∧ (plc r α c t g).2 ≤ row X (rk (palette w.1.col) a)) : NextHeld r α c b b' l l' g a X t t :=
  ⟨sd, fun i hi ig => ⟨rfl, (S.old i hi ig).2, le_rfl⟩, by rw [hg]; exact ⟨⟨by linarith [own.1], by linarith [own.2]⟩, by linarith [own.1], by linarith [own.2]⟩⟩

theorem NextHeld.dark_of_not_meets (O : Opn r α c e b b' l l' T) (S : NextStart r α c b' l l' g k f h a X t) (K : NextHeld r α c b b' l l' g a X t τ) (hM : ¬ NextMeets r α c (plc r α c t k).2 g t) :
    NextDark r α c l l' τ := by
  have D := O.duo
  have key : ¬ ∀ j, IsFol r α c j → (plc r α c τ j).2 = (plc r α c t k).2 ∨ (plc r α c τ j).2 = (plc r α c t k).2 - ((rk (palette w.1.col) (w.1.col j) : ℝ) + 1 / 2) := fun h1 =>
    hM fun q qg hq => by
      have hq' : IsFol r α c q := D.inner 0 hq
      exact ⟨_, h1 q hq', (K.keep q hq' qg).2⟩
  refine ⟨fun ⟨Y, hY⟩ => key fun j hj => .inl ?_, fun hS => key (K.good_view S D (D.lead τ) hS).2, fun hS => key (K.good_view S D (D.lead' τ) hS).2⟩
  rw [← K.home_level S D hY]; exact hY.1 j (D.inner τ hj)

/-- One leader is high, or outside. -/
def NextHigh (r : SepERun (axesAt δ) program w.1 w.junk) (α c β Y : ℝ) (p : Fin w.1.n) (τ : ℕ) : Prop :=
  (2 / 5 ≤ offs β (plc r α c τ p).1 ∧ 2 / 5 ≤ offs β (tgt r α c τ p).1) ∨ (Y + 3 / 4 < (plc r α c τ p).2 ∧ Y + 3 / 4 < (tgt r α c τ p).2)

theorem NextHigh.next (O : Opn r α c e b b' l l' T) (ht : τ ≤ T) (hB : (¬ ∃ H, HomeX (plc r α c τ) H) ∧ ¬ Snd w.1.col (plc r α c τ) l') {Y : ℝ} (hk : Inner w.1.n (plc r α c τ k).1)
    (yk : (plc r α c τ k).2 = Y) (h : NextHigh r α c b' Y l' τ) : NextHigh r α c b' Y l' (τ + 1) := by
  have D := O.duo
  rcases D.one τ l' with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, e0, e1, hT⟩
  · unfold NextHigh; rw [e1, e2]
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine .inl ⟨?_, h2⟩
      show 2 / 5 ≤ offs b' ((plc r α c τ l').1 + γ * ((tgt r α c τ l').1 - (plc r α c τ l').1))
      rw [SevenReturns.offs_mix D.b0']
      exact mix_ge g0 g1 h1 h2
    · refine .inr ⟨?_, h2⟩
      rw [part_snd]
      by_contra hc
      rcases le_total (plc r α c τ l').2 (tgt r α c τ l').2 with h3 | h3
      · nlinarith
      · nlinarith
  · unfold NextHigh; rw [e1]
    by_cases hP : 2 / 5 ≤ offs b' (plc r α c τ l').1
    · exact .inl ⟨hP, (le_min le_rfl hP).trans (D.bad_mono hl hB).1⟩
    · have h1 := (h.resolve_left fun h => hP h.1).1
      obtain ⟨W, ⟨-, hW⟩, h2 | ⟨h2, -⟩ | ⟨-, -, h2⟩⟩ := SevenLooseHalves.break_in D.n5 (D.lead' τ) D.b0' hT (not_le.1 hP) hB.1 (O.no_wait ht) hB.2
      · have := hW k hk
        have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
        linarith
      · exact .inr ⟨h1, by rw [h2]; exact h1⟩
      · linarith [hW k hk]

/-- **Both leaders high**: no good view. -/
theorem NextHeld.dark_of_high (O : Opn r α c e b b' l l' T) (ht : τ ≤ T) (S : NextStart r α c b' l l' g k f h a X t) (K : NextHeld r α c b b' l l' g a X t τ)
    (h1 : NextHigh r α c b (plc r α c t k).2 l τ) (h2 : NextHigh r α c b' (plc r α c t k).2 l' τ) : NextDark r α c l l' τ := by
  have D := O.duo
  have key : ¬ plc r α c τ l' = (b', (plc r α c t k).2) := fun h => by
    unfold NextHigh at h2
    rw [h, offs_self] at h2
    rcases h2 with h2 | h2
    · linarith [h2.1]
    · linarith [h2.1]
  refine ⟨fun ⟨Y, hY⟩ => O.no_wait ht ?_, fun hS => key ((K.good_view S D (D.lead τ) hS).1 _ _ (D.lead' τ)), fun hS => key ((K.good_view S D (D.lead' τ) hS).1 _ _ (D.lead' τ))⟩
  have e1 := K.home_level S D hY
  have at2 : ∀ {β p}, Leads (plc r α c τ) β p → NextHigh r α c β (plc r α c t k).2 p τ → offs β (plc r α c τ p).1 = 2 / 5 ∧ (plc r α c τ p).2 = Y + 1 / 10 := fun {β p} hp h => by
    obtain ⟨⟨h3, h4⟩, h5⟩ := hY.2.1 β p hp
    rcases h with h | h
    · have h6 := le_antisymm h4 h.1
      exact ⟨h6, by rw [h5, h6]; norm_num⟩
    · linarith [h.1]
  refine ⟨Y + 1 / 10, fun β p hp => ?_, fun j hj => by rw [hY.1 j hj]; linarith⟩
  rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [at2 hp h1, at2 hp h2]

/-! ## 5. From `HomeState` -/

/-- **The second case of `HomeState` is the state `NextStart`.** -/
theorem homeNext_start (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) (W : HomeLed r α c b b' l l') (V : Views w.1.col (plc r α c t) g a X) (S : HomeState r α c b b' l l' g a X t)
    (ne : a ≠ w.1.col g) : ∃ k f h, NextStart r α c b' l l' g k f h a X t := by
  have fo : ∀ {γ q}, q ∈ halfOf (plc r α c t) γ → IsFol r α c q := fun h => D.inner 0 (SevenLooseHalt.inner_of tm (mem_half.1 h).1)
  obtain ⟨f, hf, rf, -⟩ := S.some
  obtain ⟨k, hk, kg, rk'⟩ := (S.cases.resolve_left fun h => ne h.1).2.2
  obtain ⟨⟨h, h1, -, h2⟩, -⟩ := W
  have gap0 : ∀ q ∈ halfOf (plc r α c t) b, q ≠ g → gap w.1.col (plc r α c t) X q = 0 := fun q hq qg => by unfold gap; rw [S.rows q hq qg, sub_self]
  have gap1 : ∀ q ∈ halfOf (plc r α c t) b', (-(1 / 4) ≤ gap w.1.col (plc r α c t) X q ∧ gap w.1.col (plc r α c t) X q ≤ 0) ∧ (gap w.1.col (plc r α c t) X q ≠ 0 → w.1.col q = w.1.col l') := fun q hq => by
    unfold gap
    rcases S.rows' q hq with h | ⟨⟨h3, h4⟩, h5, -⟩
    · rw [h, sub_self]; exact ⟨⟨by norm_num, le_rfl⟩, fun h => absurd rfl h⟩
    · exact ⟨⟨by linarith, by linarith⟩, fun _ => h5⟩
  refine ⟨k, f, h, ne, V.mem, ⟨fo S.half, fo hk, fo hf, h1⟩, ⟨kg, fun h => apart D tm S.half hf h.symm, fun h => apart D tm hk hf h.symm⟩, S.led, h2.trans S.led.symm, gap0 k hk kg,
    (gap1 f hf).1, (gap1 f hf).2, (mem_half.1 hf).2, ⟨rk', rf⟩, fun i hi ig => ⟨?_, ?_⟩⟩
  · rcases in_half D (D.inner t hi).foll with h | h
    · exact (gap0 i h ig).le
    · exact (gap1 i h).1.2
  · by_cases h : tgt r α c t i = plc r α c t i
    · rw [h]
    · exact (S.olds i ig (D.inner t hi).foll h).le

/-- **What is left of the second case**, a condition on the places and targets at one time; `Y` is the row of the colour `a` that `g` reads.  Both leaders have the colour `a`; every resting follower but `g` has it and is at `Y`;
every other follower but `g` can come to `Y`, or to its row under `Y`, on the way to its target; and one of the leaders is not more than `3/4` over `Y`, with its place or its target. -/
def NextState (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (p p' g : Fin w.1.n) (a : Fin w.1.m) (X : ℝ) (t : ℕ) : Prop :=
  a ≠ w.1.col g → (w.1.col p = a ∧ w.1.col p' = a) ∧
    (∀ q, q ≠ g → Inner w.1.n (plc r α c t q).1 → tgt r α c t q = plc r α c t q → w.1.col q = a ∧ (plc r α c t q).2 = row X (rk (palette w.1.col) a)) ∧
    NextMeets r α c (row X (rk (palette w.1.col) a)) g t ∧
    ∃ u, (u = p ∨ u = p') ∧ ((plc r α c t u).2 ≤ row X (rk (palette w.1.col) a) + 3 / 4 ∨ (tgt r α c t u).2 ≤ row X (rk (palette w.1.col) a) + 3 / 4)

/-- If every follower can come to the height of `k` or to its row under it, the resting ones have one colour, and it is the colour of both leaders. -/
theorem homeNext_colours (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) (S : HomeState r α c b b' l l' g a X t) (N : NextStart r α c b' l l' g k f h a X t)
    (M : NextMeets r α c (plc r α c t k).2 g t) : (w.1.col l = a ∧ w.1.col l' = a) ∧ (plc r α c t k).2 = row X (rk (palette w.1.col) a) ∧
      ∀ q, q ≠ g → Inner w.1.n (plc r α c t q).1 → tgt r α c t q = plc r α c t q → w.1.col q = a ∧ (plc r α c t q).2 = row X (rk (palette w.1.col) a) := by
  have mem : ∀ q, w.1.col q ∈ palette w.1.col := fun q => Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have low : ∀ q, q ≠ g → Inner w.1.n (plc r α c t q).1 → -(1 / 4) ≤ gap w.1.col (plc r α c t) X q := fun q qg hq => by
    unfold gap
    rcases in_half D hq.foll with h | h
    · rw [S.rows q h qg, sub_self]; norm_num
    · rcases S.rows' q h with h | h
      · rw [h, sub_self]; norm_num
      · linarith [h.1.1]
  have hk := N.gapk
  rw [gap_eq] at hk
  have all : ∀ q, q ≠ g → Inner w.1.n (plc r α c t q).1 → tgt r α c t q = plc r α c t q → w.1.col q = w.1.col k ∧ (plc r α c t q).2 = (plc r α c t k).2 := fun q qg hq rq => by
    obtain ⟨y, hy, y1, y2⟩ := M q qg hq
    rw [rq] at y1
    have e1 := le_antisymm y2 y1
    have h1 := low q qg hq
    have h2 := (N.old q (D.inner 0 hq) qg).1
    rw [gap_eq] at h1 h2
    have hκ : (0 : ℝ) ≤ rk (palette w.1.col) (w.1.col k) := Nat.cast_nonneg _
    rcases hy with hy | hy
    · exact ⟨rk_close (mem q) (mem k) (abs_lt.2 ⟨by linarith, by linarith⟩), by rw [← e1, hy]⟩
    · linarith
  have first : ∀ q, q ≠ g → IsFol r α c q → tgt r α c t q = plc r α c t q → q ∉ offRows r α c X t ∧ SevenLastPending.First (offRows r α c X t) w.1.col (plc r α c t) q := fun q qg hq rq => by
    refine ⟨fun h => ?_, S.rest q qg (D.inner t hq).foll rq⟩
    have h1 := (mem_off.1 h).2
    rw [rq] at h1
    exact absurd (abs_le.2 ⟨low q qg (D.inner t hq), ((N.old q hq qg).1).trans (by norm_num)⟩) (not_le.2 h1)
  obtain ⟨kM, β₁, p₁, a1, a2, a3⟩ := first k N.dist.1 N.fol.2.1 N.rest.1
  obtain ⟨fM, β₂, p₂, b1, b2, b3⟩ := first f N.dist.2.1 N.fol.2.2.1 N.rest.2
  have cf := (all f N.dist.2.1 (D.inner t N.fol.2.2.1) N.rest.2).1
  have fk := (D.inner t N.fol.2.1).foll
  have ff := (D.inner t N.fol.2.2.1).foll
  have two : w.1.col l = w.1.col k ∧ w.1.col l' = w.1.col k := by
    rcases D.third a1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases D.third b1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd (same D tm a1.1 ff fk (b3 k kM fk cf.symm) (a3 f fM ff cf)) N.dist.2.2
    · exact ⟨a2, b2.trans cf⟩
    · exact ⟨b2.trans cf, a2⟩
    · exact absurd (same D tm a1.1 ff fk (b3 k kM fk cf.symm) (a3 f fM ff cf)) N.dist.2.2
  have ak : w.1.col k = a := two.1.symm.trans N.led.symm
  have yk : (plc r α c t k).2 = row X (rk (palette w.1.col) a) := by rw [← ak]; unfold row; linarith
  exact ⟨⟨two.1.trans ak, two.2.trans ak⟩, yk, fun q qg hq rq => ⟨(all q qg hq rq).1.trans ak, (all q qg hq rq).2.trans yk⟩⟩

/-- **The second case ends in time, or `NextState` holds at `t`.** -/
theorem homeNext_second (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 1 + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 1 + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (W : HomeLed r α c b b' l l') (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β)
    (call : SevenLooseCut.Called r α c t g) (V : Views w.1.col (plc r α c t) g a X) (S : HomeState r α c b b' l l' g a X t) (hE : r.EpochsBetween (darkEpochs J N) t T) : NextState r α c l l' g a X t := by
  intro ne
  have D := O.duo
  have o1 : offs b (plc r α c t l).1 = 0 ∧ offs b (tgt r α c t l).1 = 0 := by
    rw [(home b l (D.lead t)).1, (home b l (D.lead t)).2]; exact ⟨offs_self b, offs_self b⟩
  have o2 : offs b' (plc r α c t l').1 = 0 ∧ offs b' (tgt r α c t l').1 = 0 := by
    rw [(home b' l' (D.lead' t)).1, (home b' l' (D.lead' t)).2]; exact ⟨offs_self b', offs_self b'⟩
  have tm := team_le D fun β p hp => by rw [(home β p hp).1, offs_self]
  obtain ⟨k, f, h, Z⟩ := homeNext_start D tm W V S ne
  have K₀ : NextHeld r α c b b' l l' g a X t t := NextHeld.start Z ⟨⟨o1.1.ge, o1.2.ge⟩, o2.1.ge, o2.2.ge⟩ (D.look call.2.1).1 S.own
  have M : NextMeets r α c (plc r α c t k).2 g t := by
    by_contra hM
    have run : ∀ τ, t ≤ τ → τ ≤ T → NextHeld r α c b b' l l' g a X t τ := by
      intro τ h1
      induction τ, h1 using Nat.le_induction with
      | base => exact fun _ => K₀
      | succ τ h1 ih => exact fun h2 => (ih (by omega)).next O n8 (by omega) Z ((ih (by omega)).dark_of_not_meets O Z hM)
    exact homeNext_ends O hH hN hJ Z S.own.2 (fun τ h1 h2 => ⟨run τ h1 h2, (run τ h1 h2).dark_of_not_meets O Z hM⟩) hE
  obtain ⟨c1, c2, c3⟩ := homeNext_colours D tm S Z M
  refine ⟨c1, c3, c2 ▸ M, ?_⟩
  by_contra hno
  push Not at hno
  have h1 := hno l (.inl rfl)
  have h2 := hno l' (.inr rfl)
  rw [← c2] at h1 h2
  have run : ∀ τ, t ≤ τ → τ ≤ T → NextHeld r α c b b' l l' g a X t τ ∧ NextHigh r α c b (plc r α c t k).2 l τ ∧ NextHigh r α c b' (plc r α c t k).2 l' τ := by
    intro τ h3
    induction τ, h3 using Nat.le_induction with
    | base => exact fun _ => ⟨K₀, .inr h1, .inr h2⟩
    | succ τ h3 ih =>
      intro h4
      obtain ⟨K, i1, i2⟩ := ih (by omega)
      have N := K.dark_of_high O (by omega) Z i1 i2
      have yk : (plc r α c τ k).2 = (plc r α c t k).2 := by
        have h5 := K.keep k Z.fol.2.1 Z.dist.1
        rw [Z.rest.1] at h5
        exact le_antisymm h5.2.2 h5.2.1
      have hk := D.inner τ Z.fol.2.1
      exact ⟨K.next O n8 (by omega) Z N, i1.next O.symm (by omega) ⟨N.1, N.2.1⟩ hk yk, i2.next O (by omega) ⟨N.1, N.2.2⟩ hk yk⟩
  exact homeNext_ends O hH hN hJ Z S.own.2 (fun τ h3 h4 => ⟨(run τ h3 h4).1, (run τ h3 h4).1.dark_of_high O h4 Z (run τ h3 h4).2.1 (run τ h3 h4).2.2⟩) hE

/-! ## 6. All targets on one level -/

/-- **All followers but `g` go to one level**, the row `Y` of the colour `a` that `g` reads: `a` is the last colour of the followers and the colour of both leaders, there are three colours or more, the targets of the other colours are `Y`,
and those of the colour `a` are at least `Y - 1/4`. -/
def NextLevel (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (p p' g : Fin w.1.n) (a : Fin w.1.m) (X : ℝ) (t : ℕ) : Prop :=
  3 ≤ (palette w.1.col).card ∧ (w.1.col p = a ∧ w.1.col p' = a) ∧ ∀ q, Inner w.1.n (plc r α c t q).1 →
    (w.1.col q ≠ a → rk (palette w.1.col) (w.1.col q) < rk (palette w.1.col) a ∧ (q ≠ g → (tgt r α c t q).2 = row X (rk (palette w.1.col) a))) ∧
      (w.1.col q = a → q ≠ g → row X (rk (palette w.1.col) a) - 1 / 4 ≤ (tgt r α c t q).2)

/-- **In both cases `NextLevel` gives the state `Cast` with `Sinks`.** -/
theorem homeNext_sinks (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) (W : HomeLed r α c b b' l l') (rg : tgt r α c t g = plc r α c t g)
    (S : HomeState r α c b b' l l' g a X t) (L : NextLevel r α c l l' g a X t) : Cast r α c l l' a ∧ Sinks r α c (row X (rk (palette w.1.col) a)) a t := by
  obtain ⟨c3, ⟨cl, cl'⟩, L⟩ := L
  have fol : ∀ q, w.1.col q ≠ a → IsFol r α c q := fun q hq β hβ hw => by
    rcases D.third (t := 0) ⟨hβ, hw⟩ with ⟨-, rfl⟩ | ⟨-, rfl⟩
    exacts [hq cl, hq cl']
  have C : Cast r α c l l' a := by
    refine ⟨⟨cl, cl'⟩, fun g hg => ((L g (D.inner t hg.1)).1 hg.2).1, ?_, ?_⟩
    · obtain ⟨⟨f, h1, h2, h3⟩, f', h1', h2', h3'⟩ := W
      exact ⟨f, f', ⟨⟨h1, h3.trans cl⟩, h1', h3'.trans cl'⟩, apart D tm (mem_half.2 ⟨(D.inner t h1).foll, by rw [D.column t h1]; exact h2⟩) (mem_half.2 ⟨(D.inner t h1').foll, by rw [D.column t h1']; exact h2'⟩)⟩
    · have h1 : 1 < ((palette w.1.col).erase a).card := by have := Finset.pred_card_le_card_erase (s := palette w.1.col) (a := a); omega
      obtain ⟨x, hx, y, hy, xy⟩ := Finset.one_lt_card.1 h1
      obtain ⟨xa, hx⟩ := Finset.mem_erase.1 hx
      obtain ⟨ya, hy⟩ := Finset.mem_erase.1 hy
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
      exact ⟨i, j, ⟨⟨fol i xa, xa⟩, fol j ya, ya⟩, xy⟩
  refine ⟨C, ?_⟩
  have foe : ∀ q, q ≠ g → IsFol r α c q → w.1.col q ≠ a → (plc r α c t q).2 = row X (rk (palette w.1.col) a) + SevenLastManyEightLook.lag w.1.col a q := fun q qg hq qa => by
    have h1 : (plc r α c t q).2 = rowOf w.1.col X q := by
      rcases in_half D (D.inner t hq).foll with h | h
      · exact S.rows q h qg
      · exact (S.rows' q h).resolve_right fun h => qa (h.2.1.trans cl')
    rw [h1]; unfold rowOf row SevenLastManyEightLook.lag; ring
  have kin : ∀ q, q ≠ g → IsFol r α c q → w.1.col q = a → (row X (rk (palette w.1.col) a) - 1 / 4 ≤ (plc r α c t q).2 ∧ (plc r α c t q).2 ≤ row X (rk (palette w.1.col) a)) ∧
      row X (rk (palette w.1.col) a) - 1 / 4 ≤ (tgt r α c t q).2 ∧ (tgt r α c t q).2 ≤ row X (rk (palette w.1.col) a) := fun q qg hq qa => by
    have h1 : row X (rk (palette w.1.col) a) - 1 / 4 ≤ (plc r α c t q).2 ∧ (plc r α c t q).2 ≤ row X (rk (palette w.1.col) a) := by
      have h2 : rowOf w.1.col X q = row X (rk (palette w.1.col) a) := by unfold rowOf; rw [qa]
      rcases in_half D (D.inner t hq).foll with h | h
      · rw [S.rows q h qg, h2]; exact ⟨by linarith, le_rfl⟩
      · rcases S.rows' q h with h | h
        · rw [h, h2]; exact ⟨by linarith, le_rfl⟩
        · rw [← h2]; exact ⟨h.1.1, h.1.2.le⟩
    refine ⟨h1, (L q (D.inner t hq)).2 qa qg, ?_⟩
    by_cases h : tgt r α c t q = plc r α c t q
    · rw [h]; exact h1.2
    · exact (S.olds q qg (D.inner t hq).foll h).le.trans h1.2
  rcases S.cases with ⟨ag, yg, -⟩ | ⟨ag, -⟩
  · have yg : (plc r α c t g).2 = row X (rk (palette w.1.col) a) := by rw [yg]; unfold rowOf; rw [← ag]
    refine .inl ⟨fun q hq => ?_, fun q hq => ?_⟩
    · have qg : q ≠ g := fun h => hq.2 (h ▸ ag.symm)
      have h1 := foe q qg hq.1 hq.2
      have h2 := C.lag_ge hq
      exact ⟨⟨by linarith, h1.le⟩, ((L q (D.inner t hq.1)).1 hq.2).2 qg⟩
    · have h1 : (row X (rk (palette w.1.col) a) - 1 / 4 ≤ (plc r α c t q).2 ∧ (plc r α c t q).2 ≤ row X (rk (palette w.1.col) a)) ∧
          row X (rk (palette w.1.col) a) - 1 / 4 ≤ (tgt r α c t q).2 ∧ (tgt r α c t q).2 ≤ row X (rk (palette w.1.col) a) := by
        by_cases qg : q = g
        · rw [qg, rg, yg]; exact ⟨⟨by linarith, le_rfl⟩, by linarith, le_rfl⟩
        · exact kin q qg hq.1 hq.2
      refine ⟨⟨by linarith [h1.1.2], by linarith [h1.2.2]⟩, fun j hj => ?_⟩
      have h2 := foe j (fun h => hj.2 (h ▸ ag.symm)) hj.1 hj.2
      exact ⟨by linarith [h1.1.1], by linarith [h1.2.1]⟩
  · refine .inr ⟨g, 0, ⟨fol g (Ne.symm ag), Ne.symm ag⟩, ⟨le_rfl, by norm_num⟩, fun q hq qg => ?_, ?_, fun q hq => ?_⟩
    · have h1 := foe q qg hq.1 hq.2
      have h2 := C.lag_ge hq
      exact ⟨⟨by linarith, by linarith⟩, ((L q (D.inner t hq.1)).1 hq.2).2 qg⟩
    · rw [rg]
      exact ⟨⟨by linarith [S.own.1], by linarith [S.own.2]⟩, by linarith [S.own.1], by linarith [S.own.2]⟩
    · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := kin q (fun h => ag (h ▸ hq.2).symm) hq.1 hq.2
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-! ## 7. The new residual -/

/-- `HomeFloorsLeft` with one more condition `Q` on the state at `t`. -/
def HomeNextWith (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (Q : Fin w.1.n → Fin w.1.n → Fin w.1.n → Fin w.1.m → ℝ → ℕ → Prop) (s T : ℕ) : Prop :=
  ∃ t, s ≤ t ∧ t ≤ T ∧ LastStep r α c t ∧ (∀ v, s ≤ v → v < t → ¬ LastStep r α c v) ∧ (∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) ∧
    ∃ g a X, SevenLooseCut.Called r α c t g ∧ Views w.1.col (plc r α c t) g a X ∧ C1 r α c X t ∧
      ((HomeState r α c b b' l l' g a X t ∧ Floors r α c b b' g a X t ∧ Q l l' g a X t) ∨ (HomeState r α c b' b l' l g a X t ∧ Floors r α c b' b g a X t ∧ Q l' l g a X t))

/-- **What is left of `HomeFloorsLeft`**: `NextState` holds too, a condition on the state at `t`. -/
def HomeNextLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (s T : ℕ) : Prop :=
  HomeNextWith r α c b b' l l' (fun p p' g a X t => NextState r α c p p' g a X t) s T

/-- **Containment**: the new residual implies the one of task 7909. -/
theorem HomeNextWith.old {Q : Fin w.1.n → Fin w.1.n → Fin w.1.n → Fin w.1.m → ℝ → ℕ → Prop} (h : HomeNextWith r α c b b' l l' Q s T) : HomeFloorsLeft r α c b b' l l' s T := by
  obtain ⟨t, h1, h2, h3, h4, h5, g, a, X, h6, h7, h8, h9⟩ := h
  exact ⟨t, h1, h2, h3, h4, h5, g, a, X, h6, h7, h8, h9.imp (fun h => ⟨h.1, h.2.1⟩) fun h => ⟨h.1, h.2.1⟩⟩

theorem HomeNextLeft.old (h : HomeNextLeft r α c b b' l l' s T) : HomeFloorsLeft r α c b b' l l' s T := HomeNextWith.old h

/-- `HomeFloorsLeft` with enough epochs after it: the start is over in time, or the new residual holds. -/
theorem homeNext_of_floors (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 1 + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 1 + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (W : HomeLed r α c b b' l l') {T' : ℕ}
    (h : HomeFloorsLeft r α c b b' l l' s T') (hE : r.EpochsBetween (darkEpochs J N) T' T) : (∃ u ≤ T, Over r α c u) ∨ HomeNextLeft r α c b b' l l' s T' := by
  by_cases hO : ∃ u ≤ T, Over r α c u
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, by push Not at hO; exact hO⟩
  obtain ⟨t, h1, h2, h3, h4, h5, g, a, X, h6, h7, h8, h9⟩ := h
  have hE := epochs_earlier h2 hE
  refine .inr ⟨t, h1, h2, h3, h4, h5, g, a, X, h6, h7, h8, ?_⟩
  rcases h9 with ⟨S, F⟩ | ⟨S, F⟩
  · exact .inl ⟨S, F, homeNext_second O n8 hH hN hJ W h5 h6 h7 S hE⟩
  · exact .inr ⟨S, F, homeNext_second O.symm n8 hH.symm hN hJ ⟨W.2, W.1⟩ h5 h6 h7 S hE⟩

/-- The epochs of `over_or_homeNext`. -/
def homeNextEpochs (n κ : ℕ) (ρ H : ℝ) (J N : ℕ) (S : ℕ) : ℕ := huesEpochs n κ ρ H J N S + darkEpochs J N

/-- **From a rest, eight robots, the class `HomeLed`**: the start is over in time, or `LeaderLeft`, or `HomeNextLeft`. -/
theorem over_or_homeNext (D : Duo r α c e b b' l l') (n8 : w.1.n = 8) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 1 + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 1 + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : RestRooted r α c b b' l l' s) (W : HomeLed r α c b b' l l')
    (hE : r.EpochsBetween (homeNextEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) s T) :
    (∃ u ≤ T, Over r α c u) ∨ LeaderLeft r α c s T ∨ HomeNextLeft r α c b b' l l' s T := by
  obtain ⟨T', h1, h2⟩ := epochs_add _ hE
  have hT := epochs_le h2
  rcases over_or_floors D n8 hF hH (by linarith) (by linarith) K W h1 with ⟨u, h3, h4⟩ | ⟨t, h3, h4, h5⟩ | h3
  · exact .inl ⟨u, h3.trans hT, h4⟩
  · exact .inr (.inl ⟨t, h3, h4.trans hT, h5⟩)
  · refine (homeNext_of_floors D n8.ge hF hH hN hJ W h3 h2).imp id fun h => .inr ?_
    obtain ⟨t, h3, h4, h5⟩ := h
    exact ⟨t, h3, h4.trans hT, h5⟩

/-- The residual of task 7925 from the state `Cast`, `Sides`, `Sinks` at some time `t`. -/
def HomeRayLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (l l' : Fin w.1.n) (s T : ℕ) : Prop :=
  ∃ t a Y τ Ξ, (s ≤ t ∧ t ≤ τ) ∧ (Cast r α c l l' a ∧ Sides r α c b b' l l' t ∧ Sinks r α c Y a t) ∧ (Y ≤ Ξ ∧ Ξ ≤ Y + 1 / 4) ∧
    SevenLastManyEightCallRay.CallRayLeft r α c b b' Y Ξ a e l l' t τ T

/-- **The states with `NextLevel`** go to the residual of the calls of the leaders. -/
theorem homeNext_level (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (W : HomeLed r α c b b' l l') {T' v : ℕ}
    (h : HomeNextLeft r α c b b' l l' s T') (hk : r.EpochsBetween 2 T' v) (hE : r.EpochsBetween (SevenLastManyEightCalls.callEpochs J N) v T) :
    (∃ u ≤ T, Over r α c u) ∨ HomeNextWith r α c b b' l l' (fun p p' g a X t => NextState r α c p p' g a X t ∧ ¬ NextLevel r α c p p' g a X t) s T' ∨ HomeRayLeft r α c b b' e l l' s T := by
  obtain ⟨t, h1, h2, h3, h4, h5, g, a, X, h6, h7, h8, h9⟩ := h
  have hk := epochs_earlier h2 hk
  have tm := team_le D fun β p hp => by rw [(h5 β p hp).1, offs_self]
  have sd : Sides r α c b b' l l' t := by
    unfold Sides
    rw [(h5 b l (D.lead t)).1, (h5 b l (D.lead t)).2, (h5 b' l' (D.lead' t)).1, (h5 b' l' (D.lead' t)).2, offs_self, offs_self]
    exact ⟨⟨le_rfl, le_rfl⟩, le_rfl, le_rfl⟩
  have rg := (D.look h6.2.1).1
  have go : ∀ {Y}, Cast r α c l l' a → Sinks r α c Y a t → (∃ u ≤ T, Over r α c u) ∨ HomeRayLeft r α c b b' e l l' s T := fun {Y} C F => by
    rcases SevenLastManyEightCallRay.callRay_over_or D n8 hF hH hN hJ C sd F hk hE with h | ⟨τ, Ξ, ⟨⟨k1, -⟩, k2⟩, -, k3⟩
    · exact .inl h
    · exact .inr ⟨t, a, Y, τ, Ξ, ⟨h1, k1⟩, ⟨C, sd, F⟩, k2, k3⟩
  rcases h9 with ⟨S, F, Q⟩ | ⟨S, F, Q⟩
  · by_cases L : NextLevel r α c l l' g a X t
    · obtain ⟨C, F'⟩ := homeNext_sinks D tm W rg S L
      exact (go C F').imp id .inr
    · exact .inr (.inl ⟨t, h1, h2, h3, h4, h5, g, a, X, h6, h7, h8, .inl ⟨S, F, Q, L⟩⟩)
  · by_cases L : NextLevel r α c l' l g a X t
    · obtain ⟨C, F'⟩ := homeNext_sinks D.symm tm ⟨W.2, W.1⟩ rg S L
      exact (go ⟨C.lead.symm, C.last, C.kin, C.hues⟩ F').imp id .inr
    · exact .inr (.inl ⟨t, h1, h2, h3, h4, h5, g, a, X, h6, h7, h8, .inr ⟨S, F, Q, L⟩⟩)

/-- **The same with `NextLevel` taken out**: over in time, or `LeaderLeft`, or the new residual without `NextLevel`, or the residual of task 7925 for a state `Cast` with `Sinks`. -/
theorem over_or_homeNext_ray (D : Duo r α c e b b' l l') (n8 : w.1.n = 8) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 1 + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 1 + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : RestRooted r α c b b' l l' s) (W : HomeLed r α c b b' l l')
    (hE : r.EpochsBetween (homeNextEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) + (2 + SevenLastManyEightCalls.callEpochs J N)) s T) :
    (∃ u ≤ T, Over r α c u) ∨ LeaderLeft r α c s T ∨
      HomeNextWith r α c b b' l l' (fun p p' g a X t => NextState r α c p p' g a X t ∧ ¬ NextLevel r α c p p' g a X t) s T ∨ HomeRayLeft r α c b b' e l l' s T := by
  obtain ⟨T', h1, h2⟩ := epochs_add _ hE
  have hT := epochs_le h2
  obtain ⟨v, hk, hE⟩ := epochs_add _ h2
  rcases over_or_homeNext D n8 hF hH hN hJ K W h1 with ⟨u, h3, h4⟩ | ⟨t, h3, h4, h5⟩ | h3
  · exact .inl ⟨u, h3.trans hT, h4⟩
  · exact .inr (.inl ⟨t, h3, h4.trans hT, h5⟩)
  · rcases homeNext_level D n8.ge hF hH (by linarith) (by linarith) W h3 hk hE with h | ⟨t, h3, h4, h5⟩ | h
    · exact .inl h
    · exact .inr (.inr (.inl ⟨t, h3, h4.trans hT, h5⟩))
    · exact .inr (.inr (.inr h))

/-! ## 8. The run of task 7909 is over -/

section reached

open SevenLastManyEightHomeState
open SevenLastHomeOld (five8)

/-- The heights at the start have a bound. -/
theorem homeNext_low (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l l' : Fin w.1.n) : ∃ H, Low r α c H l l' := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ g, |(plc r α c 0 g).2| ≤ M := by
    obtain ⟨M, hM⟩ := (Finset.univ.image fun g => |(plc r α c 0 g).2|).bddAbove
    exact ⟨M, fun g => hM (by simp)⟩
  refine ⟨2 * M, by linarith [(abs_nonneg _).trans (hM l)], fun g => ?_⟩
  have h1 := abs_le.1 (hM g)
  exact ⟨by linarith [h1.1, (abs_le.1 (hM l)).2], by linarith [h1.1, (abs_le.1 (hM l')).2]⟩

/-- **The start that reaches the second case is over**: for the run of `second_reached`, eight robots, three colours, `0 < δ ≤ 1/50`, the second case of `HomeState` holds at `t`, and `Over` holds at a later time.
So this run is not a counterexample. -/
theorem second_reached_over {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 50) : ∃ (r : SevenLooseRun.Run five8 each_twiceₕ δ firstₕ first_cellsₕ) (t : ℕ),
    EAdmitted (axesAt δ) (SevenNotRich.team five8 hueₕ each_twiceₕ firstₕ first_cellsₕ).1 r ∧ Duo r 1 0 (Equiv.refl _) (7 / 2) (-(7 / 2)) 7 0 ∧
      (HomeState r 1 0 (-(7 / 2)) (7 / 2) 0 7 2 (2 : Fin 3) 0 t ∧ (2 : Fin 3) ≠ hueₕ 2) ∧ (∀ s ≤ t, ¬ Over r 1 0 s) ∧ ∃ u, t < u ∧ Over r 1 0 u := by
  obtain ⟨r, t, ⟨hr, D, hF, -, -⟩, ⟨no, -, -⟩, ⟨-, W⟩, ⟨xt, yt⟩, ⟨call, -, V⟩, ⟨-, S, ne⟩, -⟩ := second_reached hδ hδ'
  refine ⟨r, t, hr, D, ⟨S, ne⟩, no, ?_⟩
  obtain ⟨H, hH⟩ := homeNext_low r 1 0 7 0
  obtain ⟨N, hN⟩ := exists_nat_ge ((H + 1 + 6 * (palette hueₕ).card + 9 + 2 * (δ / 1)) / (δ / 1))
  obtain ⟨J, hJ⟩ := exists_nat_ge ((H + 1 + 8 * (palette hueₕ).card + 10) / (δ / 1))
  have h1 : 0 < δ / 1 := by simpa using hδ
  rw [div_le_iff₀ h1] at hN hJ
  obtain ⟨T, hE⟩ := epochs_exist hr.2.1 (darkEpochs J N) t
  by_contra hno
  push Not at hno
  have O : Opn r 1 0 (Equiv.refl _) (7 / 2) (-(7 / 2)) 7 0 T := ⟨D, hF, fun s _ => by
    rcases le_or_gt s t with h | h
    exacts [no s h, hno s h]⟩
  have home : ∀ β p, Leads (plc r 1 0 t) β p → (plc r 1 0 t p).1 = β ∧ (tgt r 1 0 t p).1 = β := fun β p hp => by
    rw [xt] at hp ⊢
    rw [yt]
    rcases SevenLastManyRoot.lead_or late_cellsₕ hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩
  obtain ⟨-, -, -, u, hu, h2⟩ := homeNext_second O.symm (by show 8 ≤ 8; norm_num) hH.symm hN hJ ⟨W.2, W.1⟩ home call V S hE ne
  have e1 : row 0 (rk (palette hueₕ) (2 : Fin 3)) = -(7 / 2) := by rw [rank2ₕ]; unfold row; norm_num
  have e1 : row 0 (rk (palette (SevenNotRich.team five8 hueₕ each_twiceₕ firstₕ first_cellsₕ).1.col) (2 : Fin 3)) = -(7 / 2) := e1
  rw [e1, xt, yt] at h2
  rcases hu with rfl | rfl
  · have h3 : (lateₕ 0).2 = 0 ∧ (lateₕ' 0).2 = 0 := ⟨rfl, rfl⟩
    rw [h3.1, h3.2] at h2; norm_num at h2
  · have h3 : (lateₕ 7).2 = 0 ∧ (lateₕ' 7).2 = 0 := ⟨rfl, rfl⟩
    rw [h3.1, h3.2] at h2; norm_num at h2

end reached

end SevenLastManyEightHomeNext

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
