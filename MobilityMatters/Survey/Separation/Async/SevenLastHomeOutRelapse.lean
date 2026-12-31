module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutJammedOld

/-!
# Even teams, `n ≥ 8`, case B with both leaders home: old targets more than `3/4` above `X`, and what a relapse looks like

Hub task 8042, after 8022 (`SevenLastHomeOutJammedOld.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed program.
Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result**: item (3) of the task is closed; item (1) is not, there is only more known of a relapse; of item (2) only the question in brackets is answered.

The words of `SevenLastHomeOutJammedOld.lean` are used: *homecoming* (`HomeX`), *good view* (`Snd`), *service*, `Below`, `Apart`, `Free`, `Jammed`, `JammedFlat`, `JammedOldKept` (*the invariant*), `JammedOldRelapse` (*a relapse*: `l'` looks exactly at `(b', X)` with a good view, and the invariant holds).
*Inside* and *outside* mean: with a negative or positive distance `offs` outside the base column.  A robot *rests* if its target is its place; else it has an *old target*.

## Results

1. **`relapse_tall_ends`** (item (3), in full): the invariant holds, `l'` is on its base column, its target is there too, more than `3/4` above `X`; and `l`, if it is outside, has its target outside.  Then the run is over in time.  In a `Jammed` state the condition on `l` holds by itself, for `l` is at `(b, X)` (`relapse_jammed_tall`).
2. **The residual** `RelapseLeft`, a condition on one state (`relapse_left`): `JammedOldLeft`, and for neither leader does the invariant hold with a target on its base column more than `3/4` above `X`.  `JammedOldLeft` is a field, so it is contained in it; what it takes out are the states of 1, for either leader, and these are over in time.
   It is not shown that the states taken out occur.
3. **`relapse_up`** (a part of item (1)): from a `RelapseLeft` state with the invariant and a target of `l'` on its base column, not under `X` (`RelapseUp`; `JammedFlat` is one, `relapse_flat`), there comes a `RelapseIn` in an open run: a relapse at which some robot other than `l'` has an old target; and if all followers rest on `X`, this robot is `l`,
   and `l` is strictly inside, with its place or with its target.
4. **`relapse_jammed_le`** (the question of item (2)): in a `Jammed` state no follower is above `X`.  So a follower above `X` that goes down does not occur there, and the list of cases without the invariant in `SevenLastHomeOutJammedOld.lean` lacks nothing in this point.
5. **`over_or_homeRelapse`** puts 2 and 3 into the reduction for case B with both leaders home.

## Why

* **Item (3).**  `l'` looks at its old target `(b', Y)`, `Y > X + 3/4`, within one epoch (`relapse_look`).  There it has no good view (`JammedOldKept.level`), and the followers of its half are on `X`, so it goes out level (`break_level`).
  If a follower is under `X`, place and target, `jammedOld_out_ends` applies.  Else all followers are still *at* `X`, and at most one has an old target, under `X` (`relapse_low_or`).  Then `l'` stays out high (`RelapseHigh`), off its home line, until this follower leaves `X`, and `jammedOld_out_ends` applies again; or for ever, and `blind_over` applies;
  or both leaders are outside, one at exactly `2/5`, and `gone_ends` applies.
* **A relapse.**  The places are those of a service, so if all robots rested the state would be in order, and the start over (`relapse_moves`).  If all followers rest on `X`, the invariant holds with the leaders exchanged too (`relapse_flip`).  So if `l` were at `(b, X)` with an old target not inside, it would be `JammedOldSunk`, and over in time (`relapse_home`).
* **Why item (1) stays open** (by hand, no theorem): after a relapse `l'` has a fresh target towards its nearest follower.  If `l` is inside with an old target straight down, it can come exactly to a signal point of a wrong rank for its nearest follower; this one takes the wrong colour for its own, obeys, and comes down past its right row.
  So a good view can come again.  A number that falls would have to count the followers that are served, not the relapses; none is proved here.

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`).  *Eight* is `n8 : 8 ≤ n`.  *Low* is `hB : Low` (at the start no leader is more than `B` over a robot), `hN`, `hJ` (lower bounds for `N`, `J`);
*Bounds* is Low and `hF : IsFrame`.  *Rooted* is `K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from `s` on before `t`).  *Apart* is `A : Apart` (no follower has the colour of a leader), *Hues* is `hu : Hues` (followers of two colours), *Now* is `ht : t ≤ T`.  *Out* is `out` (`l`, if it is outside, has its target outside).
`hE` gives the number of epochs named in the last column.  "Contradiction" means: over in time, as the run is open.

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_or_homeRelapse`** | Duo, Eight, Bounds, Rooted, `St : LastStep` at `t`, `home`, `home'` (both leaders on their base columns at `t`), `off` (the target of a leader is off its base column), `hE₁` (from `t` to `T₁`), `hE₂` (from `T₁` to `T`) | PROVED: over in time, or `HomeRelapse` for one of the two leaders; `allEpochs`, then `homeRelapseEpochs` |
| **`apart_relapse`** | Open, Eight, Low, Apart, `F : Free` at `s`, `hE` from `s` | PROVED: a `RelapseLeft` state from `s` to `T`, and a `RelapseIn` of a leader after it if it is a `RelapseUp` for this leader; `relapseEpochs` |
| **`relapse_tall_ends`** | Open, Eight, Low, Apart, Hues, `K : JammedOldKept` at `s`, `home'`, `aim` (place and target of `l'` on its base column), `up` (the target more than `3/4` above `X`), Out, `hE` from `s` | PROVED: contradiction; `relapseTallEpochs` |
| **`relapse_jammed_tall`** | Open, Eight, Low, `h : Jammed` at `s`, `K : JammedOldKept` at `s`, `aim`, `up`, `hE` from `s` | PROVED: contradiction; `relapseTallEpochs` |
| **`relapse_left`** | Open, Eight, Low, `h : JammedOldLeft` at `s`, `hE` from `s` | PROVED: `RelapseLeft` at `s`; `relapseTallEpochs` |
| **`relapse_up`** | Open, Eight, Low, `h : RelapseLeft` at `s`, `U : RelapseUp` at `s`, `hE` from `s` | PROVED: a `RelapseIn` from `s` to `T`; `relapseUpEpochs` with `jammedOldMoves` |
| **`relapse_inside`** | Open, Eight, Low, Apart, Hues, `R : JammedOldRelapse` at `s`, `F : AllAt` (all followers rest on `X`), `hE` from `s` | PROVED: `l` has an old target, and its place or its target is strictly inside; `jammedOldBlind` |
| `relapse_home` | Open, Eight, Low, Apart, Hues, `R : JammedOldRelapse` at `s`, `K` (the invariant with the leaders exchanged), `o`, `o'` (`l` not inside, place and target), `hE` from `s` | PROVED: `l` rests at `(b, X)`; `jammedOldBlind` |
| `relapse_moves` | Open, Now, `R : JammedOldRelapse` at `t` | PROVED: a robot other than `l'` has an old target |
| `relapse_flip` | Duo, `R : JammedOldRelapse` at `t`, `F : AllAt` | PROVED: the invariant with the leaders exchanged |
| `relapse_flat` | `h : Jammed`, `F : JammedFlat` at `t` | PROVED: `RelapseUp` |
| `relapse_jammed_le` | `h : Jammed` at `t`, `hf` (`f` is a follower) | PROVED: `f` is not above `X` |
| `relapse_look` | Open, Eight, Apart, Hues, `K : JammedOldKept` at `s`, `home'`, `aim`, Out, `E` (an epoch from `s` to `u`), `hu' : u ≤ T` | PROVED: in this epoch `l'` looks at its old target, with the invariant and Out |
| `relapse_high_ends` | Open, Eight, Low, Apart, Hues, `S : RelapseHigh` at `s`, `hE` from `s` | PROVED: contradiction; `relapseHighEpochs` |
| `RelapseHigh.next` | `S : RelapseHigh` at `t`, Open, Now, Eight, Apart, Hues | PROVED: the same at `t + 1`, or `JammedOldOut` at `t + 1`, or `l` is outside at `t`, place and target |
| `RelapseHigh.look` | `S : RelapseHigh` at `t`, Open, Now, Eight, `hl` (`l'` looks) | PROVED: `High` with the new target, or `l` is at exactly `2/5` outside |
| `RelapseHigh.no_home`, `RelapseHigh.blind`, `RelapseHigh.off` | `S : RelapseHigh` at `t`; the first two Duo; the first Eight; the second `hl` (`l'` looks) | PROVED: no homecoming; no good view of `l'`; `l'` is not inside |
| `relapse_low_or` | `S : JammedOldKept` at `t`, Duo | PROVED: a follower is under `X`, place and target, or all followers are at `X` with targets not above `X` |
| `RelapseLeft.symm` | `h : RelapseLeft` | PROVED: the same with the leaders exchanged |
| `RelapseHigh`, `RelapseLeft`, `RelapseUp`, `RelapseIn`, `HomeRelapse`, and the numbers `relapseHighEpochs`, `relapseTallEpochs`, `relapseUpEpochs`, `relapseEpochs`, `homeRelapseEpochs` | | DEFINED |

No theorem is only stated.  No search and no simulation was run for this file; everything in the table is a proof.  The accepted files are not changed.

**Not covered here.**

* **What follows a `RelapseIn`**, item (1): neither over in time, nor a number that falls from relapse to relapse, nor an admitted run with relapses for ever.  So `JammedFlat` with a target at least `δ / α` above `X` stays open, and so does every `RelapseUp` (with both leaders at rest and a follower with an old target too).  If a follower does not rest on `X` at the relapse, nothing is said of `l`.
* **`JammedOldKept` does not hold**, item (2), with the going leader as `l'`: a follower of the half of `l'` does not rest on `X`; or the target of `l` is above `X`; or no follower of the half of `l` is on or under its row with place and target, and two followers do not rest on `X`, or the only one goes up or is not the nearest of its half.
  In these cases nothing is proved for `Jammed` with a follower that has an old target, whether both leaders rest, or one goes straight up (by any height), or the target of one is `Below` its home line.
* **Leaders that are `Apart` with one of them inside and followers of two colours or more** (so three colours or more in all): closed only by `old_ends`, `left_ends`, `last_ends`, `rows_end`, `stuck_ends`, `shut_ends`, `mixed_ends` and `low_ends` of the earlier files.
* **Leaders that are not `Apart`** (then every colour occurs among the followers): nothing new.
* **Whether a `Dip` occurs at all**: not settled.  A `Dip` that does not come from `HalfHolds`, `Beneath` and `Below` is not treated by itself.
* **`HalfServed`**, **`GoodOld`**, **`Swing`**: taken over as they are.
* **`Meets`** with followers of two colours or more, as it is left open in `SevenLastHomeOutAjar.lean`: too few followers at rest on `H`; the leader `l` inside, or above `H`, or with a target above `H`; `l` going down on its base column or outside with a half that does not hold `H`.
* **`Back`** with no follower at rest on `H`; **`Ended`** (`Arrived`, and a false start of either leader); **`OldLead`**; **`Falsely`** if all followers of the half of `l` have one colour, but not all followers.  Each is taken over as it is.
* **The target of `l'` strictly inside**: `InLess` is taken over.  If the targets of both leaders are off their base columns, `HomeRelapse` is stated for one only.
* **A leader off its base column at `t`**, and case C (both targets on the base columns), for followers of two colours or more; **`n = 6`**, odd teams, case A2.1.
* Whether `RelapseLeft`, `RelapseIn` or `HomeRelapse` occurs, and whether the states that `RelapseLeft` takes out occur, is not proved.  `HomeRelapse`, like `HomeJammedOld`, speaks of all states up to `T₁`, and its new part only of those with `Apart` and `Free`; only `RelapseLeft` is a condition on one state.
* So `SevenLastOutsideOld.OutsideLeft` is not removed as a case of the reduction, and the correctness of the program for even teams stays open; so does the headline row.

## Source

* [Flocchini2025Separation] P. Flocchini, N. Santoro, Y. Sudo, K. Wada, pp. 186-189 (Theorem 2 and its program; the bases of the leaders on p. 187, the rows, the signals and the last signals on p. 188), of which this is a revision.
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

namespace SevenLastHomeOutRelapse

open SevenSpan (plc tgt)
open SevenOver (HomeX)
open SevenMixed (Snd Duo)
open SevenLooseBreak (Low Opn)
open SevenLooseInner (LastStep)
open SevenLastOutsideOld (RestRooted)
open SevenRowGroups (offs_base)
open SevenReturns (offs_mix offs_inj)
open SevenLastHomeOld (in_of_snd)
open SevenLastHomeOutLess (Fo Hues)
open SevenLastHomeOutBack (goneEpochs gone_ends)
open SevenLastHomeOutCalled (At AllAt)
open SevenLastHomeOutHalfway (InHalf Apart out_mix)
open SevenLastHomeOutServed (allEpochs)
open SevenLastHomeOutSkewed (lead_ne foll_ne)
open SevenLastHomeOutHalf (Free apart_symm steepMoves)
open SevenLastHomeOutReunion (break_high)
open SevenLastHomeOutAjar
open SevenLastHomeOutJarred
open SevenLastHomeOutJammed
open SevenLastHomeOutJammedOld

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' d f g : Fin w.1.n}
  {s t T T₁ N J : ℕ} {B X : ℝ}

/-! ## 1. A leader that goes out high while all followers are still at `X` -/

/-- **Under the invariant, some follower is under `X`, place and target, or all followers are at `X`** (one of them may have an old target). -/
theorem relapse_low_or (S : JammedOldKept r α c b b' e l X d t) (D : Duo r α c e b b' l l') :
    (∃ g, Fo r α c g ∧ (plc r α c t g).2 < X ∧ (tgt r α c t g).2 < X) ∨ ∀ f, Fo r α c f → (plc r α c t f).2 = X ∧ (tgt r α c t f).2 ≤ X := by
  rcases S.rest with ⟨g, hg, k1, k2⟩ | ⟨R, M⟩
  · have := rowOf_le w.1.col X g
    exact .inl ⟨g, hg.1, by linarith, by linarith⟩
  by_cases h : ∃ f, Fo r α c f ∧ ¬ ((plc r α c t f).2 = X ∧ (tgt r α c t f).2 ≤ X)
  swap
  · push Not at h
    exact .inr fun f hf => by
      by_contra k
      push Not at k
      exact absurd (h f hf) (by push Not; exact k)
  obtain ⟨f, hf, nf⟩ := h
  have na : ¬ At r α c X t f := fun h => nf ⟨h.1, h.2.le⟩
  obtain rfl : f = d := by_contra fun k => na (R f hf k)
  have hb : InHalf r α c b f := (SevenLastHomeOutStale.half_or D hf).resolve_right fun k => na (S.half f k)
  obtain ⟨m1, m2, -⟩ := M hb na
  have lt : (plc r α c t f).2 < X := lt_of_le_of_ne m1 fun h => nf ⟨h, m2.trans m1⟩
  exact .inl ⟨f, hf, lt, m2.trans_lt lt⟩

/-- **`l'` is out high** (`High`) **while all followers are at `X`**, one of them maybe with an old target under `X`; and `l`, if it is outside, has its target outside. -/
structure RelapseHigh (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (l l' : Fin w.1.n) (X : ℝ) (d : Fin w.1.n) (t : ℕ) : Prop where
  kept : JammedOldKept r α c b b' e l X d t
  flat : ∀ f, Fo r α c f → (plc r α c t f).2 = X ∧ (tgt r α c t f).2 ≤ X
  high : SevenLastHomeOutReunion.High b' X (plc r α c t l') (tgt r α c t l')
  out : 0 < offs b (plc r α c t l).1 → 0 < offs b (tgt r α c t l).1

theorem RelapseHigh.off (S : RelapseHigh r α c b b' e l l' X d t) : 0 ≤ offs b' (plc r α c t l').1 := by
  rcases S.high with ⟨-, -, h, -⟩ | ⟨h, -⟩ | ⟨-, h, -⟩ <;> linarith

theorem RelapseHigh.no_home (S : RelapseHigh r α c b b' e l l' X d t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) : ¬ ∃ H, HomeX (plc r α c t) H := by
  rintro ⟨H, hH⟩
  obtain ⟨f, hf, -⟩ := third_in D.symm n8 l l
  have h1 := hH.1 f (D.inner t hf.1)
  rw [(S.kept.half f hf).1] at h1
  obtain ⟨⟨h2, h3⟩, h4⟩ := hH.2.1 b' l' (D.lead' t)
  rcases S.high with ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨⟨h, -⟩, -⟩ <;> linarith

/-- `l'` has no good view: it looks from outside. -/
theorem RelapseHigh.blind (S : RelapseHigh r α c b b' e l l' X d t) (D : Duo r α c e b b' l l') (hl : r.Looks t l') : ¬ Snd w.1.col (plc r α c t) l' := by
  have o := S.high.out
  rw [(D.look hl).1] at o
  exact SevenMixed.out_not_snd (D.lead' t) o D.b0' l'

/-- **One look of `l'`**: it stays out high, or the other leader stands at exactly `2/5` outside.  (As `High.look`, but a follower at `X` may have an old target.) -/
theorem RelapseHigh.look (S : RelapseHigh r α c b b' e l l' X d t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (hl : r.Looks t l') :
    SevenLastHomeOutReunion.High b' X (plc r α c t l') (tgt r α c (t + 1) l') ∨ offs b (plc r α c t l).1 = 2 / 5 := by
  have D := O.duo
  have e0 := (D.look hl).1
  have hH := S.no_home D n8
  have hS := S.blind D hl
  have h := S.high
  have o := h.out
  rw [e0] at h o
  obtain ⟨m1, m2⟩ := D.bad_mono hl ⟨hH, hS⟩
  have low : (plc r α c t l').2 < X → SevenLastHomeOutReunion.High b' X (plc r α c t l') (tgt r α c (t + 1) l') := fun h => .inr (.inr ⟨⟨h, m2.trans_lt h⟩, o, (lt_min (by norm_num) o).trans_le m1⟩)
  rcases le_or_gt (plc r α c t l').2 X with hi | hi
  · rcases h with ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨⟨h, -⟩, -⟩
    · linarith
    · obtain ⟨W, ⟨f, hf, eW⟩, -, o₁, h₁, β, b0, b1, hA, e1, e2, -⟩ := O.bad_look ht hl hH hS
      have hW : W = X := eW.symm.trans (S.flat f (D.inner 0 hf)).1
      have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
      rcases hA with ⟨k1, -⟩ | ⟨k1, -⟩ | ⟨k1, -⟩ | ⟨-, -, k3, -⟩
      · linarith
      · linarith
      · exact .inl (low (by linarith))
      · exact .inl (.inr (.inl ⟨h, by rw [e1, k3]; linarith⟩))
    · exact .inl (low h)
  · rcases break_high D.n5 (D.lead' t) D.b0' (D.look hl).2.2 hH (O.no_wait ht) hS (fun f hf => (S.flat f (D.inner 0 hf)).1) hi with
      ⟨h1, ⟨β, q, hq, ne, h2⟩ | ⟨h2, h3⟩⟩ | ⟨h1, ⟨h2, h3, h4, h5⟩ | ⟨h2, h3⟩⟩
    · rcases D.third hq with ⟨rfl, rfl⟩ | ⟨rfl, -⟩
      · exact .inr h2
      · exact absurd rfl ne
    · rcases h with ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨⟨h, -⟩, -⟩
      · exact .inl (.inl ⟨h3, h, o.le, by linarith⟩)
      · linarith
      · linarith
    · exact .inl (.inl ⟨h4, h3, o.le, o.trans_le h5⟩)
    · rcases lt_or_gt_of_ne h1 with k | k
      · rcases h with ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨⟨h, -⟩, -⟩
        · linarith [h3 k]
        · linarith
        · linarith
      · exact .inl (.inr (.inl ⟨k, by rw [h2]; exact k⟩))

/-- **One event**: it lasts; or some follower has left `X` downwards, and `l'` is outside for good (`JammedOldOut`); or `l` is outside, place and target. -/
theorem RelapseHigh.next (S : RelapseHigh r α c b b' e l l' X d t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (A : Apart r α c l l') (hu : Hues r α c) :
    ∃ d', RelapseHigh r α c b b' e l l' X d' (t + 1) ∨ (∃ g, JammedOldOut r α c b b' e l l' X d' g (t + 1)) ∨ (0 < offs b (plc r α c t l).1 ∧ 0 < offs b (tgt r α c t l).1) := by
  have D := O.duo
  have hH := S.no_home D n8
  obtain ⟨d', K⟩ := S.kept.next O ht n8 A hu S.off hH
  refine ⟨d', ?_⟩
  have out : 0 < offs b (plc r α c (t + 1) l).1 → 0 < offs b (tgt r α c (t + 1) l).1 := by
    rcases D.one t l with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e1, e2]; exact fun h => out_mix D.b0 b0 b1 S.out h
    · rw [e1]
      exact fun h => (lt_min (by norm_num) h).trans_le (D.symm.bad_mono hl ⟨hH, SevenMixed.out_not_snd (D.lead t) h D.b0 l⟩).1
  have hi : SevenLastHomeOutReunion.High b' X (plc r α c (t + 1) l') (tgt r α c (t + 1) l') ∨ offs b (plc r α c t l).1 = 2 / 5 := by
    rcases D.one t l' with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e1, e2]; exact .inl (S.high.mix D.b0' b0 b1)
    · rw [e1]; exact S.look O ht n8 hl
  rcases hi with hi | hi
  swap
  · have k : 0 < offs b (plc r α c t l).1 := by rw [hi]; norm_num
    exact .inr (.inr ⟨k, S.out k⟩)
  have o : 0 ≤ offs b' (plc r α c (t + 1) l').1 := by
    rcases hi with ⟨-, -, h, -⟩ | ⟨h, -⟩ | ⟨-, h, -⟩ <;> linarith
  rcases relapse_low_or K D with ⟨g, hg, lt⟩ | F
  · exact .inr (.inl ⟨g, K, hg, lt, o, hi.out⟩)
  · exact .inl ⟨K, F, hi, out⟩

/-- The epochs of `relapse_high_ends`. -/
def relapseHighEpochs (J N : ℕ) : ℕ := jammedOldBlind J N + (jammedOldBlind J N + goneEpochs J N)

/-- **`RelapseHigh`: over in time.** -/
theorem relapse_high_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (hu : Hues r α c) (S : RelapseHigh r α c b b' e l l' X d s)
    (hE : r.EpochsBetween (relapseHighEpochs J N) s T) : False := by
  have D := O.duo
  obtain ⟨T₁, E₁, E₂⟩ := epochs_add _ hE
  have hT := epochs_le E₂
  obtain ⟨g, hg, -⟩ := third_in D.symm n8 l l
  have run : ∀ t, s ≤ t → t ≤ T₁ → ∃ d', RelapseHigh r α c b b' e l l' X d' t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => ⟨d, S⟩
    | succ t ht ih =>
      intro h
      obtain ⟨d', K⟩ := ih (by omega)
      obtain ⟨d'', K' | ⟨g', K'⟩ | ⟨o, o'⟩⟩ := K.next O (by omega) n8 A hu
      · exact ⟨d'', K'⟩
      · exact (jammedOld_out_ends O n8 hB hN hJ A hu K' (epochs_fewer (epochs_earlier h E₂) (Nat.le_add_right _ _))).elim
      · exfalso
        have m : 0 < min (2 / 5) (offs b (plc r α c t l).1) := lt_min (by norm_num) o
        have m' : 0 < min (2 / 5) (offs b (tgt r α c t l).1) := lt_min (by norm_num) o'
        exact gone_ends O.symm hB.symm hN hJ (H := X) ⟨o, by linarith [K.kept.lead.1]⟩ ⟨o', .inl (by linarith [K.kept.lead.2])⟩ hg.1 (K.kept.half g hg)
          (epochs_fewer (epochs_earlier (by omega) E₂) (Nat.le_add_left _ _))
  exact SevenLastHomeAlone.blind_over (O.mono hT) hB hN hJ hg.1 (fun τ a1 a2 => (run τ a1 a2).elim fun _ k => k.no_home D n8) (fun τ a1 a2 hl => (run τ a1 a2).elim fun _ k => k.blind D hl)
    (fun τ a1 a2 => (run τ a1 a2).elim fun _ k => k.kept.half g hg) E₁

/-! ## 2. An old target more than `3/4` above `X` -/

/-- **The next look of `l'`**, on its base column with an old target there, in the same epoch: it is at this target, the invariant holds, and `l`, if it is outside, has its target outside. -/
theorem relapse_look (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (A : Apart r α c l l') (hu : Hues r α c) (K : JammedOldKept r α c b b' e l X d s) (home' : (plc r α c s l').1 = b')
    (aim : (tgt r α c s l').1 = b') (out : 0 < offs b (plc r α c s l).1 → 0 < offs b (tgt r α c s l).1) {u : ℕ} (E : r.Epoch s u) (hu' : u ≤ T) :
    ∃ v, s ≤ v ∧ v < u ∧ r.Looks v l' ∧ plc r α c v l' = tgt r α c s l' ∧ (∃ d', JammedOldKept r α c b b' e l X d' v) ∧ (0 < offs b (plc r α c v l).1 → 0 < offs b (tgt r α c v l).1) := by
  have D := O.duo
  have run : ∀ t, s ≤ t → t ≤ T →
      (∃ v, s ≤ v ∧ v < t ∧ r.Looks v l' ∧ plc r α c v l' = tgt r α c s l' ∧ (∃ d', JammedOldKept r α c b b' e l X d' v) ∧ (0 < offs b (plc r α c v l).1 → 0 < offs b (tgt r α c v l).1)) ∨
      ((∃ d', JammedOldKept r α c b b' e l X d' t) ∧ (0 < offs b (plc r α c t l).1 → 0 < offs b (tgt r α c t l).1) ∧ (plc r α c t l').1 = b' ∧ tgt r α c t l' = tgt r α c s l') := by
    intro t h1
    induction t, h1 using Nat.le_induction with
    | base => exact fun _ => .inr ⟨⟨d, K⟩, out, home', rfl⟩
    | succ t h1 ih =>
      intro h2
      rcases ih (by omega) with ⟨v, k1, k2, k3⟩ | ⟨⟨d', K⟩, k0, k1, k2⟩
      · exact .inl ⟨v, k1, by omega, k3⟩
      have o : offs b' (plc r α c t l').1 = 0 := by rw [k1]; exact offs_base D.b0'
      have hH := K.no_home D n8 o
      rcases D.one t l' with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, e0, e1, -⟩
      · refine .inr ⟨K.next O (by omega) n8 A hu o.ge hH, ?_, ?_, e2.trans k2⟩
        · rcases D.one t l with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
          · rw [e1, e2]; exact fun h => out_mix D.b0 b0 b1 k0 h
          · rw [e1]
            exact fun h => (lt_min (by norm_num) h).trans_le (D.symm.bad_mono hl ⟨hH, SevenMixed.out_not_snd (D.lead t) h D.b0 l⟩).1
        · rw [e1, k2]
          show (plc r α c t l').1 + γ * ((tgt r α c s l').1 - (plc r α c t l').1) = b'
          rw [k1, aim]; ring
      · exact .inl ⟨t, h1, by omega, hl, e0.symm.trans k2, ⟨d', K⟩, k0⟩
  obtain ⟨v, v1, v2, hl, v3, -⟩ := SevenLooseCut.next_look D E l'
  rcases run v v1 (by omega) with ⟨v', k1, k2, k3⟩ | ⟨K, k, -, -⟩
  · exact ⟨v', k1, by omega, k3⟩
  · exact ⟨v, v1, v2, hl, v3, K, k⟩

/-- The epochs of `relapse_tall_ends`. -/
def relapseTallEpochs (J N : ℕ) : ℕ := 1 + relapseHighEpochs J N

/-- **The invariant, and `l'` on its base column with a target there more than `3/4` above `X`: over in time.** -/
theorem relapse_tall_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (hu : Hues r α c) (K : JammedOldKept r α c b b' e l X d s) (home' : (plc r α c s l').1 = b')
    (aim : (tgt r α c s l').1 = b') (up : X + 3 / 4 < (tgt r α c s l').2) (out : 0 < offs b (plc r α c s l).1 → 0 < offs b (tgt r α c s l).1)
    (hE : r.EpochsBetween (relapseTallEpochs J N) s T) : False := by
  have D := O.duo
  obtain ⟨u, ⟨u', E, hu'⟩, hE⟩ := epochs_add 1 hE
  have hu' : u' ≤ u := hu'
  have hT := epochs_le hE
  obtain ⟨v, v1, v2, hl, v3, ⟨d', K⟩, out⟩ := relapse_look O n8 A hu K home' aim out E (by omega)
  have hE := epochs_earlier (show v + 1 ≤ u by omega) hE
  have o : offs b' (plc r α c v l').1 = 0 := by rw [v3, aim]; exact offs_base D.b0'
  have hi : X + 3 / 4 < (plc r α c v l').2 := by rw [v3]; exact up
  have hH := K.no_home D n8 o
  have hS : ¬ Snd w.1.col (plc r α c v) l' := fun hS => by
    have := congrArg Prod.snd (K.level D n8 A hu o.ge (D.lead' v) hS).1
    have : (plc r α c v l').2 = X := this
    linarith
  obtain ⟨-, e1, hT'⟩ := D.look hl
  obtain ⟨f, hf, -⟩ := third_in D.symm n8 l l
  obtain ⟨β, b0, b1, h1, h2, h3⟩ := break_level D.n5 (D.lead' v) D.b0' hT' hH (O.no_wait (by omega)) hS (D.inner v hf.1) (by rw [(K.half f hf).1]; exact hi) (by rw [o]; norm_num)
  have bp : 0 < β := by
    rcases h3 with h3 | h3
    · rw [h3]; norm_num
    refine lt_of_le_of_ne b0 fun k => ?_
    subst k
    rw [sq_offs D.b0', h1, h2] at h3
    nlinarith [pow_pos D.step_pos 2]
  have o' : 0 < offs b' (tgt r α c (v + 1) l').1 := by rw [h1, o]; linarith
  obtain ⟨d'', K'⟩ := K.next O (by omega) n8 A hu o.ge hH
  rcases relapse_low_or K' D with ⟨g, hg, lt⟩ | F
  · exact jammedOld_out_ends O n8 hB hN hJ A hu ⟨K', hg, lt, by rw [e1]; exact o.ge, o'⟩ (epochs_fewer hE (Nat.le_add_right _ _))
  · refine relapse_high_ends O n8 hB hN hJ A hu ⟨K', F, .inl ⟨by rw [e1]; exact h2, by rw [e1]; exact hi, by rw [e1]; exact o.ge, o'⟩, ?_⟩ hE
    rw [e1]
    rcases D.one v l with ⟨γ, -, -, -, e2⟩ | ⟨hl', -, -, -⟩
    · rw [e2]; exact out
    · exact absurd (SevenNoSink.looks_same hl' hl) (lead_ne D)

/-! ## 3. A relapse with `l` at its end -/

/-- **At a relapse in an open run some robot has an old target**: the places are those of a service, so the state would be in order with all targets reached. -/
theorem relapse_moves (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (R : JammedOldRelapse r α c b b' e l l' X t) : ∃ i, i ≠ l' ∧ tgt r α c t i ≠ plc r α c t i := by
  have D := O.duo
  by_contra h
  push Not at h
  have e0 : tgt r α c t = plc r α c t := funext fun i => by
    by_cases k : i = l'
    · rw [k]; exact (D.look R.looks).1
    · exact h i k
  obtain ⟨z, z'⟩ := in_of_snd D R.good
  have tm := SevenLastMono.team_in D z z'
  obtain ⟨a, -, hI⟩ := R.serve
  have hs := SevenSeenService.serve_of tm (D.lead' t) hI
  have od : Service.InOrder w.1.col (plc r α c t) (tgt r α c t) X := by rw [e0]; exact ⟨.inl hs, SevenSeenService.serve_notLow tm hs.1⟩
  exact O.opn t ht (.inl ((Service.clean_iff D.n5 D.two w.2.2.2).2 ⟨(D.stay t).framed, fun _ _ hp => tm.lead_near hp, X, od⟩))

/-- **A relapse with the invariant for the exchanged leaders too, `l` and its target not inside**: over in time, or `l` rests at its end `(b, X)`. -/
theorem relapse_home (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (hu : Hues r α c) (R : JammedOldRelapse r α c b b' e l l' X s) (K : JammedOldKept r α c b' b e l' X d s)
    (o : 0 ≤ offs b (plc r α c s l).1) (o' : 0 ≤ offs b (tgt r α c s l).1) (hE : r.EpochsBetween (jammedOldBlind J N) s T) : plc r α c s l = (b, X) ∧ tgt r α c s l = (b, X) := by
  have D := O.duo
  have pl := (K.level D.symm n8 (apart_symm A) hu o (D.lead' s) R.good).1
  refine ⟨pl, ?_⟩
  obtain ⟨d', S⟩ := R.kept
  by_contra ne
  have un : JammedOldUnder b X (tgt r α c s l) := ⟨o', S.lead.2, fun h => lt_of_le_of_ne S.lead.2 fun k => ne (Prod.ext (offs_inj D.b0 (h.trans (offs_base D.b0).symm)) k)⟩
  exact jammedOld_sunk_ends O.symm n8 hB.symm hN hJ (apart_symm A) hu ⟨K, un, .inr ⟨by rw [pl]; exact offs_base D.b0, by rw [pl], .inr (by rw [pl])⟩⟩ hE

/-- With all followers at rest on `X` the invariant holds for both orders of the leaders at a relapse. -/
theorem relapse_flip (D : Duo r α c e b b' l l') (R : JammedOldRelapse r α c b b' e l l' X t) (F : AllAt r α c X t) : JammedOldKept r α c b' b e l' X l' t := by
  have p : (plc r α c t l').2 ≤ X := by rw [R.place]
  exact ⟨fun f hf => F f hf.1, .inr ⟨fun f hf _ => F f hf, fun k _ => absurd rfl (foll_ne D k.1).2⟩, p, by rw [(D.look R.looks).1]; exact p⟩

/-- **A relapse with all followers at rest on `X`**: over in time, or `l` has an old target, and it is strictly inside, place or target. -/
theorem relapse_inside (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (hu : Hues r α c) (R : JammedOldRelapse r α c b b' e l l' X s) (F : AllAt r α c X s)
    (hE : r.EpochsBetween (jammedOldBlind J N) s T) : tgt r α c s l ≠ plc r α c s l ∧ (offs b (plc r α c s l).1 < 0 ∨ offs b (tgt r α c s l).1 < 0) := by
  have D := O.duo
  obtain ⟨i, il', hi⟩ := relapse_moves O (epochs_le hE) R
  have il : i = l := by
    by_contra il
    have hf := SevenLastHomeOutStale.foll_of D il il'
    exact hi (Prod.ext (SevenLastHomeOutStale.tgt_line D hf) ((F i hf).2.trans (F i hf).1.symm))
  subst il
  refine ⟨hi, ?_⟩
  by_contra h
  push Not at h
  obtain ⟨h1, h2⟩ := relapse_home O n8 hB hN hJ A hu R (relapse_flip D R F) h.1 h.2 hE
  exact hi (h2.trans h1.symm)

/-! ## 4. What is left -/

/-- **In a `Jammed` state no follower is above `X`**, so a follower above `X` that goes down does not occur there. -/
theorem relapse_jammed_le (h : Jammed r α c b b' l l' X t) (hf : Fo r α c f) : (plc r α c t f).2 ≤ X := by
  rcases h.jarred.ajar.rejoin.rows f hf with k | k
  · exact k.le
  · have := rowOf_le w.1.col X f
    rw [k]; linarith

/-- **What is left of `JammedOldLeft`**, a condition on one state: it is `JammedOldLeft`; and for neither leader does the invariant hold with a target on its base column more than `3/4` above `X`. -/
structure RelapseLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (l l' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop where
  left : JammedOldLeft r α c b b' e l l' X t
  short : ∀ d, JammedOldKept r α c b b' e l X d t → (tgt r α c t l').1 = b' → (tgt r α c t l').2 ≤ X + 3 / 4
  short' : ∀ d, JammedOldKept r α c b' b e l' X d t → (tgt r α c t l).1 = b → (tgt r α c t l).2 ≤ X + 3 / 4

theorem RelapseLeft.symm (h : RelapseLeft r α c b b' e l l' X t) : RelapseLeft r α c b' b e l' l X t := ⟨h.left.symm, h.short', h.short⟩

/-- In a `Jammed` state with the invariant, a target of `l'` more than `3/4` above `X` on its base column: over in time. -/
theorem relapse_jammed_tall (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : Jammed r α c b b' l l' X s) (K : JammedOldKept r α c b b' e l X d s) (aim : (tgt r α c s l').1 = b')
    (up : X + 3 / 4 < (tgt r α c s l').2) (hE : r.EpochsBetween (relapseTallEpochs J N) s T) : False := by
  have R := h.jarred.ajar.rejoin
  obtain ⟨p1, p2⟩ := R.ends
  exact relapse_tall_ends O n8 hB hN hJ R.apart R.hues K (by rw [p2]) aim up (fun k => by rw [p1] at k; exact absurd (offs_base O.duo.b0) k.ne') hE

/-- **A `JammedOldLeft` state: over in time, or `RelapseLeft`.** -/
theorem relapse_left (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : JammedOldLeft r α c b b' e l l' X s) (hE : r.EpochsBetween (relapseTallEpochs J N) s T) : RelapseLeft r α c b b' e l l' X s :=
  ⟨h, fun _ K aim => not_lt.1 fun up => relapse_jammed_tall O n8 hB hN hJ h.left.jammed K aim up hE,
    fun _ K aim => not_lt.1 fun up => relapse_jammed_tall O.symm n8 hB.symm hN hJ h.left.jammed.symm K aim up hE⟩

/-- The invariant, and the target of `l'` on its base column, not under `X`: how high does not matter. -/
def RelapseUp (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (l l' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop :=
  ∃ d, JammedOldKept r α c b b' e l X d t ∧ (tgt r α c t l').1 = b' ∧ X ≤ (tgt r α c t l').2

/-- **A relapse with what is known of `l`**: if all followers rest on `X`, then `l` has an old target and is strictly inside, place or target. -/
structure RelapseIn (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (l l' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop where
  relapse : JammedOldRelapse r α c b b' e l l' X t
  moves : ∃ i, i ≠ l' ∧ tgt r α c t i ≠ plc r α c t i
  inside : AllAt r α c X t → tgt r α c t l ≠ plc r α c t l ∧ (offs b (plc r α c t l).1 < 0 ∨ offs b (tgt r α c t l).1 < 0)

/-- The epochs of `relapse_up`. -/
def relapseUpEpochs (J N q : ℕ) : ℕ := jammedOldFallEpochs J N q + jammedOldBlind J N

/-- **From a `RelapseLeft` state with `RelapseUp`** (`JammedFlat` is one) **there comes a `RelapseIn`**, in an open run. -/
theorem relapse_up (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : RelapseLeft r α c b b' e l l' X s) (U : RelapseUp r α c b b' e l l' X s)
    (hE : r.EpochsBetween (relapseUpEpochs J N (jammedOldMoves (δ / α))) s T) : ∃ v, s ≤ v ∧ v ≤ T ∧ RelapseIn r α c b b' e l l' X v := by
  obtain ⟨d, K, aim, ge⟩ := U
  have R := h.left.left.jammed.jarred.ajar.rejoin
  obtain ⟨T₂, E₁, E₂⟩ := epochs_add _ hE
  have hT := epochs_le E₂
  obtain ⟨v, v1, v2, V⟩ := jammedOld_relapse (O.mono hT) n8 hB hN hJ R.apart R.hues ⟨K, by rw [R.ends.2], aim, ge, h.short d K aim⟩ E₁
  exact ⟨v, v1, v2.trans hT, V, relapse_moves O (v2.trans hT) V, fun F => relapse_inside O n8 hB hN hJ R.apart R.hues V F (epochs_earlier v2 E₂)⟩

/-- `JammedFlat` is a `RelapseUp`. -/
theorem relapse_flat (h : Jammed r α c b b' l l' X t) (F : JammedFlat r α c b b' l l' X t) : RelapseUp r α c b b' e l l' X t :=
  ⟨l, (jammedOld_flat h F).kept, F.2.2.1, F.2.2.2.1.le⟩

/-! ## 5. Case B with both leaders home -/

/-- **`HomeJammedOld`, and**: from every state up to `T₁` with the leaders `Apart` and neither inside there comes a `RelapseLeft` state, and from this one a `RelapseIn` if it is a `RelapseUp`. -/
structure HomeRelapse (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (l l' : Fin w.1.n) (t T₁ T : ℕ) : Prop where
  old : HomeJammedOld r α c b b' e l l' t T₁ T
  left : ∀ s ≤ T₁, Apart r α c l l' → Free r α c b b' l l' s → ∃ X v, s ≤ v ∧ v ≤ T ∧ RelapseLeft r α c b b' e l l' X v ∧
    (RelapseUp r α c b b' e l l' X v → ∃ u, v ≤ u ∧ u ≤ T ∧ RelapseIn r α c b b' e l l' X u) ∧
    (RelapseUp r α c b' b e l' l X v → ∃ u, v ≤ u ∧ u ≤ T ∧ RelapseIn r α c b' b e l' l X u)

/-- The epochs of `apart_relapse`. -/
def relapseEpochs (J N S m q : ℕ) : ℕ := jammedOldEpochs J N S m q + (relapseTallEpochs J N + relapseUpEpochs J N q)

/-- **Leaders that are `Apart`, neither inside**: over in time, or a `RelapseLeft` state, with a `RelapseIn` after it if it is a `RelapseUp`. -/
theorem apart_relapse (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (F : Free r α c b b' l l' s)
    (hE : r.EpochsBetween (relapseEpochs J N (SevenStartEnds.size δ w.1) (climbMoves (δ / α)) (jammedOldMoves (δ / α))) s T) : ∃ X v, s ≤ v ∧ v ≤ T ∧ RelapseLeft r α c b b' e l l' X v ∧
    (RelapseUp r α c b b' e l l' X v → ∃ u, v ≤ u ∧ u ≤ T ∧ RelapseIn r α c b b' e l l' X u) ∧
    (RelapseUp r α c b' b e l' l X v → ∃ u, v ≤ u ∧ u ≤ T ∧ RelapseIn r α c b' b e l' l X u) := by
  obtain ⟨T₂, E₁, E₂⟩ := epochs_add _ hE
  have hT := epochs_le E₂
  obtain ⟨X, v, h1, h2, h, -, -⟩ := apart_jammedOld (O.mono hT) n8 hB hN hJ A F E₁
  have E := epochs_earlier h2 E₂
  have L := relapse_left O n8 hB hN hJ h (epochs_fewer E (Nat.le_add_right _ _))
  have E := epochs_fewer E (Nat.le_add_left _ _)
  exact ⟨X, v, h1, h2.trans hT, L, fun U => relapse_up O n8 hB hN hJ L U E, fun U => relapse_up O.symm n8 hB.symm hN hJ L.symm U E⟩

/-- The epochs of `over_or_homeRelapse` after `T₁`, for `n` robots. -/
@[irreducible] def homeRelapseEpochs (n J N S m k q : ℕ) : ℕ := homeJammedOldEpochs n J N S m k q + relapseEpochs J N S k q

/-- **Case B with both leaders home**, even `n ≥ 8`, any colours: over in time, or `HomeRelapse` for one of the leaders. -/
theorem over_or_homeRelapse (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE₁ : r.EpochsBetween (allEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T₁)
    (hE₂ : r.EpochsBetween (homeRelapseEpochs w.1.n J N (SevenStartEnds.size δ w.1) (steepMoves w.1.n (palette w.1.col).card (δ / α)) (climbMoves (δ / α)) (jammedOldMoves (δ / α))) T₁ T) :
    (∃ v ≤ T, Over r α c v) ∨ HomeRelapse r α c b b' e l l' t T₁ T ∨ HomeRelapse r α c b' b e l' l t T₁ T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  unfold homeRelapseEpochs at hE₂
  have E := epochs_fewer hE₂ (Nat.le_add_left _ _)
  rcases over_or_homeJammedOld D n8 hF hB hN hJ K st first St home home' off hE₁ (epochs_fewer hE₂ (Nat.le_add_right _ _)) with h | h | h
  · exact .inl h
  · exact .inr (.inl ⟨h, fun s hs A F => apart_relapse O n8 hB hN hJ A F (epochs_earlier hs E)⟩)
  · exact .inr (.inr ⟨h, fun s hs A F => apart_relapse O.symm n8 hB.symm hN hJ A F (epochs_earlier hs E)⟩)

end SevenLastHomeOutRelapse

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
