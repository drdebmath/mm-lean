module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutCalled

@[expose] public section

/-!
# Even teams, `n ≥ 8`, case B with both leaders home, the target of `l'` outside: `OldFoll`, an old target of a follower

Hub task 7853, after 7844 (`SevenLastHomeOutCalled.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not
the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result** on all three cases of `OldFoll`: none is closed in full; each is reduced to a false start, to `Arrived`, or to a condition on
one state that comes before two more epochs are over.

A **homecoming** (`HomeX`) on `H` is a state with all followers on `H` and each leader on its *home line*, from its *end* `(b, H)` on the base column to `2/5` outside with the slope `1/4`, not both at their ends.  A leader is *outside* if it is off its
base column on the side away from the followers, *inside* if it is off on the other side.  An *old target* is one from a look before the present state.  `Past` the home line is outside and below it, or more than `2/5` outside and at most `1/10` above `H`.
At `OldFoll`, at a time `s`, it is a homecoming on `H`, `l'` is outside and looks, and some follower has an old target off `H`; and (a) `l` is at `(b, H)`, or (b) `l` goes in along its home line, or (c) all followers have a target off `H`.

## Results

1. **`two_epochs`**: a leader is outside all through two epochs, whatever the old targets of followers and leaders are.  Then the start is over in time, or `Ended`: a false start of a leader (`SomeFalse`), or `Arrived`, always after a homecoming with all
   followers at rest.  These are the two states that `SevenLastHomeOutCalled.still_ends` leaves.
2. **`ended_or_back`**: from any homecoming the start is over in time, or `Ended`, or **`Back`** at some `τ`: `τ` is the first time that no leader is outside, two epochs are not over since `s`, one leader rests exactly at its end for some height, and every
   follower is on the way that it had at `s`, and rests or still has its old target.
3. **`meets_of`**, for (a) and (b) with a follower that rests on `H`: over in time, or `Ended`, or **`Meets`**: `Back`; a follower that had its target off `H` at `s` is off `H` at `τ`, with its place or its target; one leader rests exactly at `(b', H)` or
   `(b, H)`; and the other one is as in `Other`: its way is `Tame` or `Unmoved`, and if it is not above its home line with a target `Past` it, no three followers of its half hold `H`.
4. **`outside_ends`**, a part of (a) in full: `l` is at `(b, H)` with its target outside, and three followers of its half hold `H` (`HalfHolds`; for example all followers of its half rest, `halfHolds_of`).  Then the start is over in time, whatever the old
   targets of the other followers are.
5. **The residual** (`over_or_outFoll`, and `over_or_homeFoll` for case B with both leaders home): over in time, or `OutFoll`: as `OutOld`, but `OldFoll` is now `FollLeft`: `OldFoll`, not the part closed in 4, and `Ended`, `Meets` or `Back`.  `OutFoll` is
   contained in `OutOld` (`OutFoll.outOld`).

## Why

* **While a leader is outside a follower that looks stays** (`Out.still`) and no view is good (`Out.blind`).  So every follower keeps its way (`onWay`), and after one epoch all followers rest (`rests_after`).
* **In the second epoch** each leader looks.  If there is a homecoming then, all followers are at rest at it, and `still_ends` applies.  If not, these looks are bad, and a bad look from outside has its target outside (`out_way`).  So a leader that is
  outside stays outside until the next homecoming (`away_ends`); and if none comes, `SevenLastHomeAlone.blind_over` ends the start.
* **A leader comes back from outside only along a home line**, exactly to its end (`lead_way`, `comes`).  A follower that rested at `s` still rests, so this line is the one for `H` if there is such a follower.
* **Beside a follower on `H`** the lowest follower is not above `H`, and this is all that the looks of the leaders need to be `Tame` (`look_tame_one`).  If all followers are on `H` at `τ` with their targets, `SevenLastHomeOutCalled.arrives` applies.
* **Three followers of one half** hold `H` as long as their leader is not inside, whatever the others do (`SevenLastHomeOutCalled.Holds.next`); so `past_ends` holds with these three only (`trio_ends`).

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`), with `ht : t ≤ T` where `t` is used.  *Low* is `hB : Low`
(at the start no leader is more than `B` over a robot), `hN`, `hJ` (lower bounds for `N`, `J`); *Bounds* is Low and `hF : IsFrame`.  *Rooted* is `K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from `s` on before `t`).  *Home* is `home`,
`home'` (both leaders exactly on their base columns at `t`).  *Read* is `R : Reads r α c t X`.  *Eight* is `n8 : 8 ≤ n`.  *Homecoming* is `hH : HomeX` at `s`.  *Kept out* is `hx` (a leader is outside at all times from `s` on before the time in question).
`hE` gives the number of epochs in the last column.

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_or_homeFoll`** | Duo, Eight, Bounds, Rooted, `St : LastStep` at `t`, Home, `off` (the target of a leader is off its base column), `hE` | PROVED: over in time, or `HomeFoll` for one of the two leaders; `follEpochs` |
| **`over_or_outFoll`** | Duo, Eight, Bounds, Rooted, `hE`, Home, Read, `h : OutLeft` | PROVED: over in time, or `OutFoll`; `follEpochs` |
| `outFoll_of` | Open (no `ht`), Eight, Low, `h : OutOld` up to `σ`, `hE` from `σ` on | PROVED: `OutFoll`; `backEpochs` |
| `OutFoll.outOld` | `h : OutFoll` | PROVED: `OutOld` |
| **`oldFoll_cases`** | Open (no `ht`), Eight, Low, `h : OldFoll` at `s`, `hE` | PROVED: `FollLeft`; `backEpochs` |
| **`meets_of`** | Open (no `ht`), Eight, Low, Homecoming, `S : Back`, `hg`, `gH` (a follower with its target on `H` at `s`), `hE` from `τ` on | PROVED: `Ended` or `Meets`; `dropEpochs` |
| **`ended_or_back`** | Open (no `ht`), Eight, Low, Homecoming, `hE` | PROVED: `Ended`, or `Back` at some `τ`; `backEpochs` |
| **`two_epochs`** | Open (no `ht`), Eight, Low, `E₁`, `E₂` (two epochs, from `s` to `u₂`), Kept out, `hE` from `u₂` on | PROVED: `Ended`; `awayEpochs` |
| `away_ends` | Open (no `ht`), Eight, Low, `rest` (all followers rest, at any heights), `p`, `z` (place and target of `l'` are outside), `hE` | PROVED: `Ended`; `awayEpochs` |
| **`outside_ends`** | Open (no `ht`), Low, Homecoming, `hp` (`l` is at `(b, H)`), `hz` (its target is outside), `h : HalfHolds` for the half of `l`, `hE` | PROVED: contradiction, so over in time; `1 + goneEpochs` |
| **`trio_ends`** | Open (no `ht`), Low, `C : Trio`, `F : Holds`, `hp : Beneath`, `hz : Past` (place and target of `l'`), `hE` | PROVED: contradiction; `1 + goneEpochs` |
| `halfHolds_of` | Duo, Eight, `h` (all followers of the half of `b'` are on `H` with their targets) | PROVED, one state |
| `lead_way`, `comes` | Open (no `ht`), Homecoming, Kept out; the place of `l'` is outside (`h0`), for `comes` at `τ` and not at `τ + 1` (`h1`) | PROVED, over time |
| `way_on` | Open (no `ht`), Homecoming, Kept out, `hg`, `gH` (a follower with its target on `H` at `s`) | PROVED, over time |
| `way_home` | Open, `hH : HomeX` at `t` | PROVED, one state |
| `look_tame_one` | Open, `hl` (`l'` looks), `hg`, `gH` (a follower on `H`), `out : Out` | PROVED, one look |
| `out_way` | Duo, `hl` (`l'` looks at `v`), `hx` (from `v` on a leader is outside and it is no homecoming) | PROVED, over time |
| `onWay`; `rests_after` | Open (no `ht`), `hf` (a follower), Kept out; `rests_after` also `E` (one epoch) | PROVED, over time |
| `Out.still`; `Out.blind`; `out_of_home` | Open, `h : Out`, `hf`, `hl` (a follower looks); `h : Out`, Duo; Duo, `hH : HomeX` | PROVED, one look; one state |
| `OnWay.rest`, `Out.symm`, `Ended.symm`, `Ended.mono`, `oldLead_mono` | as stated | PROVED |
| `HalfHolds`, `Out`, `OnWay`, `Ended`, `AtEnd`, `Back`, `Other`, `Meets`, `FollLeft`, `OutFoll`, `HomeFoll`, `awayEpochs`, `backEpochs`, `follEpochs` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.  No run that is never over was found, so the revision is not refuted here.  `trio_ends` and `look_tame_one` have the proofs of `past_ends` and `look_tame` of
`SevenLastHomeOutCalled.lean` under weaker hypotheses, and `way_home` is a step inside the proof of `rest_ends` there; that accepted file is not changed.

**Not covered here.**

* **`Meets`**, the rest of cases (a) and (b) when some follower rests on `H`: nothing is proved from it on.  One leader rests at its end, a follower is still off `H` or has its old target off `H`, and the other leader
  * rests at its end too, or goes down on its base column; or
  * is on its base column with a target `Past` the line, and no three followers of its half hold `H`; or
  * is strictly inside, or above `H`, or goes up from `H`: the other ways that `Tame` and `Unmoved` allow.
* In `Meets` with both leaders at rest at their ends, the case of one old target of `SevenLastHomeOutBack.Lone` is not taken out, though `lone_ends` closes it at a homecoming.
* **`Back`**, case (c), no follower rests on `H` at `s`: nothing is proved from it on.  The height of the leader that is back need not be `H` there, and nothing is said about the other leader but that it is not outside.
* **`Ended`**: `Arrived`, and a false start (`SomeFalse`) of either leader, always after a homecoming with all followers at rest; each is its own task.
* Whether `Meets`, `Back` or `OldFoll` occurs at a first last step: neither a run with it is given, nor a proof that there is none.  What the four cases of `OutLess` and the last signal before `s` say about the old targets is not used.
* `OutFoll` is contained in `OutOld`; that it is strictly smaller is not proved.
* **`OldLead`** (an old target of `l`, all followers at rest) and **`Falsely`** are taken over from `SevenLastHomeOutCalled.lean` as they are.
* **The target of `l'` strictly inside**: `InLess` is taken over from `SevenLastHomeInRest.lean` as it is; it is its own task.  If the targets of both leaders are off their base columns, `HomeFoll` is stated for one only.
* **A leader off its base column at `t`**, and case C (both targets on the base columns).
* **`n = 6`**, odd teams, case A2.1.
* So `SevenLastOutsideOld.OutsideLeft` is not removed as a case of the reduction, and the correctness of the program for even teams stays open; so does the headline row.

## Source

* [Flocchini2025Separation] P. Flocchini, N. Santoro, Y. Sudo, K. Wada, pp. 186-189 (Theorem 2 and its program; the bases of the leaders on p. 187, the rows, the signals and the last signals on p. 188), of which this is a revision.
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

namespace SevenLastHomeOutFoll

open SevenSpan (plc tgt)
open SevenOver (HomeX)
open SevenMixed (Snd Duo)
open SevenLooseBreak (Low Opn)
open SevenLooseInner (LastStep)
open SevenLastOutsideOld (RestRooted)
open SevenRowGroups (offs_base)
open SevenReturns (offs_mix offs_inj)
open SevenLastHomeStrip (Reads)
open SevenLastHomeJoin (OutLeft)
open SevenLastHomeOutFar (OutLess)
open SevenLooseReturn (LastRise)
open SevenLastHomeOutLess (Fo)
open SevenLastHomeOutBack (Past Falsely gone_ends goneEpochs dropEpochs look_out look_home kinds_home)
open SevenLastHomeOutCalled

section time

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g k q f : Fin w.1.n}
  {s t u u₁ u₂ v σ T T₁ N J τ : ℕ} {H B X : ℝ}

/-! ## 1. An old target outside, beside three resting followers of one half -/

/-- **An old target of a leader outside ends the start, beside three followers of its half that hold `H`**: `l'` is not inside and not above its home line, and its target is `Past` this line.  Nothing is asked of `l` or of the
other followers: they may have any old targets.  (`SevenLastHomeOutCalled.past_ends` asks that all followers rest.) -/
theorem trio_ends (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (C : Trio r α c b' g k q) (F : Holds r α c H g k q s) (hp : Beneath b' H (plc r α c s l'))
    (hz : Past b' H (tgt r α c s l')) (hE : r.EpochsBetween (1 + goneEpochs J N) s T) : False := by
  have D := O.duo
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  have hT := epochs_le hE
  have run : ∀ τ, s ≤ τ → τ ≤ T → (Beneath b' H (plc r α c τ l') ∧ Past b' H (tgt r α c τ l')) ∧ Holds r α c H g k q τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨⟨hp, hz⟩, F⟩
    | succ τ hτ ih =>
      intro h
      obtain ⟨⟨i1, i2⟩, i3⟩ := ih (by omega)
      refine ⟨?_, i3.next C O (by omega) i1.1⟩
      rcases D.one τ l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e0, e1, -⟩
      · rw [e1, e2]; exact ⟨i1.mix D.b0' (.of_past i2) b0 b1, i2⟩
      · rw [e0] at i2
        rw [e1]
        refine ⟨i1, ?_⟩
        rcases look_out O (by omega) hl (i2.no_home D C.foll.1 i3.1.1) (SevenMixed.out_not_snd (D.lead' τ) i2.1 D.b0' l') C.foll.1 i3.1.1 i1.1 i1.2 with k | ⟨-, -, k⟩
        · exact k
        · rw [k i2.1]; exact i2
  obtain ⟨v, v1, v2, -, v3, v4⟩ := SevenLooseCut.next_look D E l'
  exact gone_ends (s := v) O hB hN hJ (by rw [v3]; exact hz.edge) (by rw [v4]; exact hz) C.foll.1 (run v v1 (by omega)).2.1 (epochs_earlier (by omega) hE)

/-- The half of the base `b` has three followers that hold `H` at `t`. -/
def HalfHolds (r : SepERun (axesAt δ) program w.1 w.junk) (α c b H : ℝ) (t : ℕ) : Prop := ∃ g k q, Trio r α c b g k q ∧ Holds r α c H g k q t

/-- If all followers of the half of `b'` rest on `H`, this half holds `H`; for `n ≥ 8`. -/
theorem halfHolds_of (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (h : ∀ f, Fo r α c f → Own b' (plc r α c 0 f).1 → At r α c H t f) : HalfHolds r α c b' H t := by
  obtain ⟨g, k, q, C⟩ := trio_ex D n8
  have h1 := h g C.foll.1 C.own.1
  have h2 := h k C.foll.2.1 C.own.2.1
  have h3 := h q C.foll.2.2 C.own.2.2
  exact ⟨g, k, q, C, h1, h2.by, h3.by, fun _ => h2⟩

/-! ## 2. While a leader is outside -/

/-- A leader is outside. -/
def Out (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop :=
  0 < offs b (plc r α c t l).1 ∨ 0 < offs b' (plc r α c t l').1

theorem Out.symm (h : Out r α c b b' l l' t) : Out r α c b' b l' l t := Or.symm h

/-- At a homecoming a leader is outside. -/
theorem out_of_home (D : Duo r α c e b b' l l') (hH : HomeX (plc r α c t) H) : Out r α c b b' l l' t := by
  obtain ⟨β, p, hp, hne⟩ := hH.2.2
  have h0 := (hH.2.1 β p hp).1.1
  rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact .inl (lt_of_le_of_ne h0 fun h => hne (offs_inj D.b0 (h.symm.trans (offs_base D.b0).symm)))
  · exact .inr (lt_of_le_of_ne h0 fun h => hne (offs_inj D.b0' (h.symm.trans (offs_base D.b0').symm)))

/-- While a leader is outside a follower that looks stays. -/
theorem Out.still (h : Out r α c b b' l l' t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hf : Fo r α c f) (hl : r.Looks t f) : tgt r α c (t + 1) f = plc r α c t f := by
  have D := O.duo
  obtain ⟨-, -, hT⟩ := D.look hl
  rcases h with z | z
  · exact SevenLastInsideOld.out_still O ht (D.inner t hf) hT (D.lead t) z
  · exact SevenLastInsideOld.out_still O ht (D.inner t hf) hT (D.lead' t) z

/-- While a leader is outside no view is good. -/
theorem Out.blind (h : Out r α c b b' l l' t) (D : Duo r α c e b b' l l') (i : Fin w.1.n) : ¬ Snd w.1.col (plc r α c t) i := by
  rcases h with z | z
  · exact SevenMixed.out_not_snd (D.lead t) z D.b0 i
  · exact SevenMixed.out_not_snd (D.lead' t) z D.b0' i

/-- **The follower `f` since `s`**: its height at `τ` is on the way that it had at `s`, and it still has its old target, or rests. -/
def OnWay (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (s τ : ℕ) (f : Fin w.1.n) : Prop :=
  (∃ β, 0 ≤ β ∧ β ≤ 1 ∧ (plc r α c τ f).2 = (plc r α c s f).2 + β * ((tgt r α c s f).2 - (plc r α c s f).2)) ∧
    ((tgt r α c τ f).2 = (tgt r α c s f).2 ∨ (tgt r α c τ f).2 = (plc r α c τ f).2)

/-- A follower that rests at `s` is still there. -/
theorem OnWay.rest (h : OnWay r α c s τ f) (h0 : (tgt r α c s f).2 = (plc r α c s f).2) : At r α c (plc r α c s f).2 τ f := by
  obtain ⟨⟨β, -, -, h1⟩, h2⟩ := h
  have h3 : (plc r α c τ f).2 = (plc r α c s f).2 := by rw [h1, h0]; ring
  exact ⟨h3, h2.elim (fun h => h.trans h0) fun h => h.trans h3⟩

/-- **As long as a leader is outside every follower keeps its way.** -/
theorem onWay (O : Opn r α c e b b' l l' T) (hf : Fo r α c f) : ∀ τ, s ≤ τ → τ ≤ T → (∀ x, s ≤ x → x < τ → Out r α c b b' l l' x) → OnWay r α c s τ f := by
  have D := O.duo
  intro τ hτ
  induction τ, hτ using Nat.le_induction with
  | base => exact fun _ _ => ⟨⟨0, le_rfl, zero_le_one, by ring⟩, .inl rfl⟩
  | succ τ hτ ih =>
    intro h hx
    obtain ⟨⟨β, b0, b1, h1⟩, h2⟩ := ih (by omega) fun x a1 a2 => hx x a1 (by omega)
    rcases D.one τ f with ⟨γ, c0, c1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · have e3 : (plc r α c (τ + 1) f).2 = (plc r α c τ f).2 + γ * ((tgt r α c τ f).2 - (plc r α c τ f).2) := by rw [e1]; rfl
      rcases h2 with h2 | h2
      · exact ⟨⟨β + γ * (1 - β), by nlinarith [mul_nonneg c0 (sub_nonneg.2 b1)], by nlinarith [mul_nonneg (sub_nonneg.2 c1) (sub_nonneg.2 b1)], by rw [e3, h2, h1]; ring⟩,
          .inl (by rw [e2, h2])⟩
      · have e4 : (plc r α c (τ + 1) f).2 = (plc r α c τ f).2 := by rw [e3, h2]; ring
        exact ⟨⟨β, b0, b1, e4.trans h1⟩, .inr (by rw [e2, h2, e4])⟩
    · have e2 := (hx τ hτ (by omega)).still O (by omega) hf hl
      exact ⟨⟨β, b0, b1, by rw [e1]; exact h1⟩, .inr (by rw [e2, e1])⟩

/-- **After one epoch with a leader outside all followers rest.** -/
theorem rests_after (O : Opn r α c e b b' l l' T) (E : r.Epoch s u) (uT : u ≤ T) (hx : ∀ x, s ≤ x → x < u → Out r α c b b' l l' x) (hf : Fo r α c f) :
    (tgt r α c u f).2 = (plc r α c u f).2 := by
  obtain ⟨v, v1, v2, vl, -, -⟩ := SevenLooseCut.next_look O.duo E f
  have h1 : (tgt r α c (v + 1) f).2 = (plc r α c (v + 1) f).2 := by
    rw [(hx v v1 v2).still O (by omega) hf vl, (O.duo.look vl).2.1]
  have h2 := (onWay O hf (s := v + 1) u (by omega) uT fun x a1 a2 => hx x (by omega) a2).rest h1
  exact h2.2.trans h2.1.symm

/-! ## 3. A leader outside for two epochs -/

/-- **What `SevenLastHomeOutCalled.still_ends` leaves**, at some height and at some time from `s` to `T`: a false start of a leader, or `Arrived` for one of the two orders of the leaders. -/
def Ended (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (s T : ℕ) : Prop :=
  ∃ H, SomeFalse r α c b b' l l' H s T ∨ ∃ τ, s ≤ τ ∧ τ ≤ T ∧ (Arrived r α c b b' l l' H τ ∨ Arrived r α c b' b l' l H τ)

theorem Ended.symm (h : Ended r α c b b' l l' s T) : Ended r α c b' b l' l s T := by
  obtain ⟨H, ⟨τ, h1, h2, h3⟩ | ⟨τ, h1, h2, h3⟩⟩ := h
  · exact ⟨H, .inl ⟨τ, h1, h2, h3.symm⟩⟩
  · exact ⟨H, .inr ⟨τ, h1, h2, h3.symm⟩⟩

theorem Ended.mono (h : Ended r α c b b' l l' t T₁) (h0 : s ≤ t) (h' : T₁ ≤ T) : Ended r α c b b' l l' s T := by
  obtain ⟨H, ⟨τ, h1, h2, h3⟩ | ⟨τ, h1, h2, h3⟩⟩ := h
  · exact ⟨H, .inl ⟨τ, h0.trans h1, h2.trans h', h3⟩⟩
  · exact ⟨H, .inr ⟨τ, h0.trans h1, h2.trans h', h3⟩⟩

/-- The epochs of `away_ends`. -/
def awayEpochs (J N : ℕ) : ℕ := (J + (N + 2 + 1) + 1) + homeEpochs J N

/-- **All followers rest, at any heights, and `l'` is outside with its target**: over in time, or `Ended`.  Until the first homecoming `l'` stays outside. -/
theorem away_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (rest : ∀ f, Fo r α c f → (tgt r α c s f).2 = (plc r α c s f).2) (p : 0 < offs b' (plc r α c s l').1)
    (z : 0 < offs b' (tgt r α c s l').1) (hE : r.EpochsBetween (awayEpochs J N) s T) : Ended r α c b b' l l' s T := by
  have D := O.duo
  unfold awayEpochs at hE
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  have T1T := epochs_le hE₂
  have run : ∀ τ, s ≤ τ → τ ≤ T₁ → (∀ x, s ≤ x → x < τ → ¬ ∃ H, HomeX (plc r α c x) H) → 0 < offs b' (plc r α c τ l').1 ∧ 0 < offs b' (tgt r α c τ l').1 := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ _ => ⟨p, z⟩
    | succ τ hτ ih =>
      intro h hx
      obtain ⟨i1, i2⟩ := ih (by omega) fun x a1 a2 => hx x a1 (by omega)
      rcases D.one τ l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
      · rw [e1, e2]
        refine ⟨?_, i2⟩
        show 0 < offs b' (_ + β * (_ - _))
        rw [offs_mix D.b0']
        have := SevenLastBadInside.mix_lt b0 b1 (neg_lt_zero.2 i1) (neg_lt_zero.2 i2)
        linarith
      · rw [e1]
        exact ⟨i1, (lt_min (by norm_num) i1).trans_le (D.bad_mono hl ⟨hx τ hτ (by omega), Out.blind (.inr i1) D l'⟩).1⟩
  by_cases hh : ∃ σ, s ≤ σ ∧ σ ≤ T₁ ∧ ∃ H, HomeX (plc r α c σ) H
  · obtain ⟨σ, hσ⟩ : ∃ σ, σ = Nat.find hh := ⟨_, rfl⟩
    obtain ⟨s1, s2, H, hH⟩ : s ≤ σ ∧ σ ≤ T₁ ∧ ∃ H, HomeX (plc r α c σ) H := hσ ▸ Nat.find_spec hh
    have before : ∀ x, s ≤ x → x < σ → ¬ ∃ H, HomeX (plc r α c x) H := fun x a1 a2 h => Nat.find_min hh (hσ ▸ a2) ⟨a1, by omega, h⟩
    have still : ∀ f, Fo r α c f → (tgt r α c σ f).2 = H := fun f hf => by
      have h := (onWay O hf σ s1 (by omega) fun x a1 a2 => .inr (run x a1 (by omega) fun y b1 b2 => before y b1 (by omega)).1).rest (rest f hf)
      exact h.2.trans (h.1.symm.trans (hH.1 f (D.inner σ hf)))
    exact Ended.mono ⟨H, still_ends O n8 hB hN hJ hH still (epochs_earlier s2 hE₂)⟩ s1 le_rfl
  · push Not at hh
    have all := fun τ (a1 : s ≤ τ) (a2 : τ ≤ T₁) => run τ a1 a2 fun x a3 a4 ⟨H, h⟩ => hh x a3 (by omega) H h
    obtain ⟨g, hg⟩ := SevenSpan.inner_ex D.n5 (D.cells 0)
    exact (SevenLastHomeAlone.blind_over (g := g) (y := (plc r α c s g).2) (v := s) (T := T₁) ⟨D, O.frame, fun v hv => O.opn v (hv.trans T1T)⟩ hB hN hJ hg
      (fun τ a1 a2 ⟨H, h⟩ => hh τ a1 a2 H h) (fun τ a1 a2 _ => Out.blind (.inr (all τ a1 a2).1) D l')
      (fun τ a1 a2 => (onWay O hg τ a1 (by omega) fun x a3 a4 => .inr (all x a3 (by omega)).1).rest (rest g hg)) hE₁).elim

/-- After a look of `l'` with a leader outside and no homecoming, its target is outside whenever its place is. -/
theorem out_way (D : Duo r α c e b b' l l') (hl : r.Looks v l') (hx : ∀ x, v ≤ x → x < u → Out r α c b b' l l' x ∧ ¬ ∃ H, HomeX (plc r α c x) H) :
    ∀ τ, v + 1 ≤ τ → τ ≤ u → 0 < offs b' (plc r α c τ l').1 → 0 < offs b' (tgt r α c τ l').1 := by
  have look : ∀ x, v ≤ x → x < u → r.Looks x l' → 0 < offs b' (plc r α c (x + 1) l').1 → 0 < offs b' (tgt r α c (x + 1) l').1 := fun x a1 a2 hl h => by
    rw [(D.look hl).2.1] at h
    exact (lt_min (by norm_num) h).trans_le (D.bad_mono hl ⟨(hx x a1 a2).2, (hx x a1 a2).1.blind D l'⟩).1
  intro τ hτ
  induction τ, hτ using Nat.le_induction with
  | base => exact fun h => look v le_rfl (by omega) hl
  | succ τ hτ ih =>
    intro h h0
    rcases D.one τ l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, -, -⟩
    · by_contra no
      rw [e2] at no
      have p1 := not_lt.1 fun h' => no (ih (by omega) h')
      have z1 := not_lt.1 no
      rw [e1] at h0
      have h0 : 0 < offs b' (_ + β * (_ - _)) := h0
      rw [offs_mix D.b0'] at h0
      nlinarith [mul_nonneg b0 (neg_nonneg.2 z1), mul_nonneg (sub_nonneg.2 b1) (neg_nonneg.2 p1)]
    · exact look τ (by omega) (by omega) hl h0

/-- **A leader is outside all through two epochs**: over in time, or `Ended`.  Nothing is asked of the old targets. -/
theorem two_epochs (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (E₁ : r.Epoch s u₁) (E₂ : r.Epoch u₁ u₂) (hx : ∀ x, s ≤ x → x < u₂ → Out r α c b b' l l' x)
    (hE : r.EpochsBetween (awayEpochs J N) u₂ T) : Ended r α c b b' l l' s T := by
  have D := O.duo
  have uT := epochs_le hE
  have s1 := E₁.1
  have s2 := E₂.1
  have rest : ∀ τ, u₁ ≤ τ → τ ≤ u₂ → ∀ f, Fo r α c f → (tgt r α c τ f).2 = (plc r α c τ f).2 := fun τ a1 a2 f hf => by
    have h := (onWay O hf (s := u₁) τ a1 (by omega) fun x a3 a4 => hx x (by omega) (by omega)).rest (rests_after O E₁ (by omega) (fun x a3 a4 => hx x a3 (by omega)) hf)
    exact h.2.trans h.1.symm
  by_cases hh : ∃ σ, u₁ ≤ σ ∧ σ < u₂ ∧ ∃ H, HomeX (plc r α c σ) H
  · obtain ⟨σ, a1, a2, H, hH⟩ := hh
    exact Ended.mono ⟨H, still_ends O n8 hB hN hJ hH (fun f hf => (rest σ a1 a2.le f hf).trans (hH.1 f (D.inner σ hf)))
      (epochs_earlier a2.le (epochs_fewer hE (by unfold awayEpochs; omega)))⟩ (by omega) le_rfl
  push Not at hh
  have ok : ∀ x, u₁ ≤ x → x < u₂ → Out r α c b b' l l' x ∧ ¬ ∃ H, HomeX (plc r α c x) H := fun x a1 a2 => ⟨hx x (by omega) a2, fun ⟨H, h⟩ => hh x a1 a2 H h⟩
  obtain ⟨v, v1, v2, vl, -, -⟩ := SevenLooseCut.next_look D E₂ l
  obtain ⟨v', v1', v2', vl', -, -⟩ := SevenLooseCut.next_look D E₂ l'
  -- just after the later one of the two looks
  obtain ⟨m, m1, m2, m3, m4⟩ : ∃ m, v + 1 ≤ m ∧ v' + 1 ≤ m ∧ m ≤ u₂ ∧ Out r α c b b' l l' m := by
    rcases le_total v v' with h | h
    · exact ⟨v' + 1, by omega, le_rfl, by omega, by unfold Out; rw [(D.look vl').2.1]; exact hx v' (by omega) v2'⟩
    · exact ⟨v + 1, le_rfl, by omega, by omega, by unfold Out; rw [(D.look vl).2.1]; exact hx v (by omega) v2⟩
  have hE' := epochs_earlier m3 hE
  rcases m4 with h | h
  · exact (away_ends O.symm n8 hB.symm hN hJ (rest m (by omega) m3) h
      (out_way D.symm vl (fun x a1 a2 => ⟨(ok x (by omega) a2).1.symm, (ok x (by omega) a2).2⟩) m m1 m3 h) hE').symm.mono (by omega) le_rfl
  · exact (away_ends O n8 hB hN hJ (rest m (by omega) m3) h (out_way D vl' (fun x a1 a2 => ok x (by omega) a2) m m2 m3 h) hE').mono (by omega) le_rfl

/-! ## 4. The first time that nobody is outside -/

/-- The leader `l'` rests exactly at the end `(b', H)`. -/
def AtEnd (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' : ℝ) (l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop := plc r α c t l' = (b', H) ∧ tgt r α c t l' = (b', H)

/-- **The leaders are back before the old moves are over**: `τ` is the first time after `s` that no leader is outside, and two epochs are not over since `s`; one leader rests exactly at the end of its home line for some height,
which is the one of every follower that rested at `s`; and every follower is on the way that it had at `s`, and rests or still has its old target. -/
structure Back (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (s τ : ℕ) : Prop where
  soon : s < τ ∧ ¬ r.EpochsBetween 2 s τ
  before : ∀ x, s ≤ x → x < τ → Out r α c b b' l l' x
  not_out : offs b (plc r α c τ l).1 ≤ 0 ∧ offs b' (plc r α c τ l').1 ≤ 0
  foll : ∀ f, Fo r α c f → OnWay r α c s τ f
  home : ∃ H, (AtEnd r α c b' l' H τ ∨ AtEnd r α c b l H τ) ∧ ∀ g, Fo r α c g → (tgt r α c s g).2 = (plc r α c s g).2 → (plc r α c s g).2 = H

/-- **The way of the leader `l'` while a leader is outside**, from a homecoming on: if it is outside, its target is outside, or it goes in along the home line for some height, which is the one of every follower that rested at `s`. -/
theorem lead_way (O : Opn r α c e b b' l l' T) (hH : HomeX (plc r α c s) H) : ∀ τ, s ≤ τ → τ ≤ T → (∀ x, s ≤ x → x < τ → Out r α c b b' l l' x) → 0 < offs b' (plc r α c τ l').1 →
    0 < offs b' (tgt r α c τ l').1 ∨ ∃ H', Along b' H' (plc r α c τ l') (tgt r α c τ l') ∧ ∀ g, Fo r α c g → (tgt r α c s g).2 = (plc r α c s g).2 → (plc r α c s g).2 = H' := by
  have D := O.duo
  intro τ hτ
  induction τ, hτ using Nat.le_induction with
  | base =>
    intro h _ h0
    rcases kinds_home O h hH with ⟨k1, k2⟩ | ⟨-, k⟩ | ⟨k, -⟩
    · exact .inr ⟨H, ⟨hH.2.1 b' l' (D.lead' s), k1, k2⟩, fun g hg _ => hH.1 g (D.inner s hg)⟩
    · exact .inl k.1
    · rw [k] at h0; simp only [offs_base D.b0', lt_self_iff_false] at h0
  | succ τ hτ ih =>
    intro h hx h0
    have hx' := fun x a1 (a2 : x < τ) => hx x a1 (by omega)
    rcases D.one τ l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · by_cases z : 0 < offs b' (tgt r α c τ l').1
      · exact .inl (by rw [e2]; exact z)
      have p : 0 < offs b' (plc r α c τ l').1 := by
        by_contra p
        rw [e1] at h0
        have h0 : 0 < offs b' (_ + β * (_ - _)) := h0
        rw [offs_mix D.b0'] at h0
        nlinarith [mul_nonneg b0 (neg_nonneg.2 (not_lt.1 z)), mul_nonneg (sub_nonneg.2 b1) (neg_nonneg.2 (not_lt.1 p))]
      obtain ⟨H', h1, h2⟩ := (ih (by omega) hx' p).resolve_left z
      exact .inr ⟨H', by rw [e1, e2]; exact h1.mix D.b0' b0 b1, h2⟩
    · rw [e1] at h0 ⊢
      by_cases hh : ∃ H, HomeX (plc r α c τ) H
      · obtain ⟨H', hh⟩ := hh
        obtain ⟨k1, k2⟩ := look_home D hl hh
        exact .inr ⟨H', ⟨hh.2.1 b' l' (D.lead' τ), k1, k2⟩, fun g hg h1 => ((onWay O hg τ hτ (by omega) hx').rest h1).1.symm.trans (hh.1 g (D.inner τ hg))⟩
      · exact .inl ((lt_min (by norm_num) h0).trans_le (D.bad_mono hl ⟨hh, (hx τ hτ (by omega)).blind D l'⟩).1)

/-- **The leader `l'` comes home** at the first time that nobody is outside, if it was outside just before: it rests exactly at the end of its home line. -/
theorem comes (O : Opn r α c e b b' l l' T) (hH : HomeX (plc r α c s) H) (hτ : s ≤ τ) (hT : τ + 1 ≤ T) (hx : ∀ x, s ≤ x → x < τ + 1 → Out r α c b b' l l' x)
    (h0 : 0 < offs b' (plc r α c τ l').1) (h1 : offs b' (plc r α c (τ + 1) l').1 ≤ 0) :
    ∃ H', AtEnd r α c b' l' H' (τ + 1) ∧ ∀ g, Fo r α c g → (tgt r α c s g).2 = (plc r α c s g).2 → (plc r α c s g).2 = H' := by
  have D := O.duo
  rcases D.one τ l' with ⟨β, b0, b1, e1, e2⟩ | ⟨-, -, e1, -⟩
  · rcases lead_way O hH τ hτ (by omega) (fun x a1 a2 => hx x a1 (by omega)) h0 with h | ⟨H', h, h'⟩
    · exfalso
      rw [e1] at h1
      have h1 : offs b' (_ + β * (_ - _)) ≤ 0 := h1
      rw [offs_mix D.b0'] at h1
      have := SevenLastBadInside.mix_lt b0 b1 (neg_lt_zero.2 h0) (neg_lt_zero.2 h)
      linarith
    · rw [e1] at h1
      have h2 : Tame b' H' (plc r α c τ l') (tgt r α c τ l') := .inl h
      refine ⟨H', ?_, h'⟩
      unfold AtEnd
      rw [e1, e2]
      exact h2.back D.b0' h0 b0 b1 h1
  · rw [e1] at h1; exact absurd h0 (not_lt.2 h1)

/-- The epochs of `ended_or_back`. -/
def backEpochs (J N : ℕ) : ℕ := 2 + awayEpochs J N

/-- **Any homecoming, any old targets of the followers and of the leaders**: over in time, or `Ended`, or `Back` at some `τ`. -/
theorem ended_or_back (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hH : HomeX (plc r α c s) H) (hE : r.EpochsBetween (backEpochs J N) s T) :
    Ended r α c b b' l l' s T ∨ ∃ τ, Back r α c b b' l l' s τ ∧ r.EpochsBetween (awayEpochs J N) τ T := by
  have D := O.duo
  unfold backEpochs at hE
  obtain ⟨u, hE₂, hE⟩ := epochs_add 2 hE
  have uT := epochs_le hE
  by_cases hx : ∃ τ, s ≤ τ ∧ τ ≤ u ∧ ¬ Out r α c b b' l l' τ
  swap
  · push Not at hx
    obtain ⟨u₁, E₁, u₂, E₂, hu⟩ := hE₂
    have hu : u₂ ≤ u := hu
    exact .inl (two_epochs O n8 hB hN hJ E₁ E₂ (fun x a1 a2 => hx x a1 (by omega)) (epochs_earlier hu hE))
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = Nat.find hx := ⟨_, rfl⟩
  obtain ⟨s1, s2, s3⟩ : s ≤ τ ∧ τ ≤ u ∧ ¬ Out r α c b b' l l' τ := hτ ▸ Nat.find_spec hx
  have before : ∀ x, s ≤ x → x < τ → Out r α c b b' l l' x := fun x a1 a2 => by
    by_contra h
    exact Nat.find_min hx (hτ ▸ a2) ⟨a1, by omega, h⟩
  have hE' := epochs_earlier s2 hE
  by_cases h2 : r.EpochsBetween 2 s τ
  · obtain ⟨u₁, E₁, u₂, E₂, hu⟩ := h2
    have hu : u₂ ≤ τ := hu
    exact .inl (two_epochs O n8 hB hN hJ E₁ E₂ (fun x a1 a2 => before x a1 (by omega)) (epochs_earlier hu hE'))
  have sτ : s ≠ τ := by rintro rfl; exact s3 (out_of_home D hH)
  obtain ⟨m, rfl⟩ : ∃ m, τ = m + 1 := ⟨τ - 1, by omega⟩
  have n1 : offs b (plc r α c (m + 1) l).1 ≤ 0 := not_lt.1 fun h => s3 (.inl h)
  have n2 : offs b' (plc r α c (m + 1) l').1 ≤ 0 := not_lt.1 fun h => s3 (.inr h)
  refine .inr ⟨m + 1, ⟨⟨by omega, h2⟩, before, ⟨n1, n2⟩, fun f hf => onWay O hf (m + 1) s1 (by omega) before, ?_⟩, hE'⟩
  rcases before m (by omega) (by omega) with h | h
  · obtain ⟨H', k1, k2⟩ := comes O.symm hH (by omega) (by omega) (fun x a1 a2 => (before x a1 a2).symm) h n1
    exact ⟨H', .inr k1, k2⟩
  · obtain ⟨H', k1, k2⟩ := comes O hH (by omega) (by omega) before h n2
    exact ⟨H', .inl k1, k2⟩

/-! ## 5. Beside one follower that rests on `H` -/

/-- **A look of the leader `l'` while a leader is outside, beside one follower on `H`**, is `Tame`.  (`SevenLastHomeOutCalled.look_tame` asks that all followers rest on `H`.) -/
theorem look_tame_one (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hl : r.Looks t l') (hg : Fo r α c g) (gH : (plc r α c t g).2 = H) (out : Out r α c b b' l l' t) :
    Tame b' H (plc r α c t l') (tgt r α c (t + 1) l') := by
  have D := O.duo
  by_cases hH : ∃ H, HomeX (plc r α c t) H
  · obtain ⟨H', h⟩ := hH
    obtain rfl : H' = H := (h.1 g (D.inner t hg)).symm.trans gH
    obtain ⟨h1, h2⟩ := look_home D hl h
    exact .inl ⟨h.2.1 b' l' (D.lead' t), h1, h2⟩
  obtain ⟨W, -, hW, o₁, h₁, β, b0, b1, hA, e1, e2, -⟩ := O.bad_look ht hl hH (out.blind D l')
  have WH : W ≤ H := (hW g (D.inner t hg)).trans_eq gH
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  rcases hA with ⟨-, k2, k3, -⟩ | ⟨k1, -, k2, k3⟩ | ⟨k1, k2, k3⟩ | ⟨-, k2, k3, k4⟩
  · exact .inr (.inl ⟨by rw [e1, k2]; ring, by rw [e2]; nlinarith⟩)
  · exact .inr (.inr (.inl ⟨by rw [e2, k3]; ring, .inl (by rw [e1, k2]; nlinarith)⟩))
  · refine .inr (.inr (.inl ⟨by rw [e2, k3]; ring, ?_⟩))
    rcases le_total (offs b' (plc r α c t l').1) (2 / 5) with h | h
    · exact .inl (by rw [e1, k2]; nlinarith)
    · exact .inr ⟨by rw [e1, k2]; nlinarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h)], by linarith⟩
  · exact .inr (.inl ⟨by rw [e1, k3]; ring, by rw [e2, k4]; nlinarith⟩)

/-- The way of a leader at any homecoming on `H` of an open run is `Tame` or `Unmoved`. -/
theorem way_home (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hH : HomeX (plc r α c t) H) :
    Tame b' H (plc r α c t l') (tgt r α c t l') ∨ Unmoved b' H (plc r α c t l') (tgt r α c t l') := by
  have D := O.duo
  have P := hH.2.1 b' l' (D.lead' t)
  rcases kinds_home O ht hH with ⟨k1, k2⟩ | ⟨-, k⟩ | ⟨k, k2⟩
  · exact .inl (.inl ⟨P, k1, k2⟩)
  · exact .inl (.inr (.inr (.inr ⟨.of_line P, k⟩)))
  have o : offs b' (plc r α c t l').1 = 0 := by rw [k]; exact offs_base D.b0'
  have h2 : (plc r α c t l').2 = H := by rw [k]
  rcases lt_trichotomy (offs b' (tgt r α c t l').1) 0 with z | z | z
  · exact .inr (.inl ⟨o.le, z⟩)
  · rcases le_total (tgt r α c t l').2 (plc r α c t l').2 with h | h
    · exact .inl (.inr (.inl ⟨z.trans o.symm, h⟩))
    · exact .inr (.inr ⟨⟨o, z⟩, h2.ge, h⟩)
  · exact .inl (.inr (.inr (.inr ⟨.of_line P, k2 z⟩)))

/-- **As long as a leader is outside, beside a follower that rests on `H`**, the way of the leader `l'` is `Tame` or `Unmoved`. -/
theorem way_on (O : Opn r α c e b b' l l' T) (hH : HomeX (plc r α c s) H) (hg : Fo r α c g) (gH : (tgt r α c s g).2 = H) :
    ∀ τ, s ≤ τ → τ ≤ T → (∀ x, s ≤ x → x < τ → Out r α c b b' l l' x) → Tame b' H (plc r α c τ l') (tgt r α c τ l') ∨ Unmoved b' H (plc r α c τ l') (tgt r α c τ l') := by
  have D := O.duo
  have g0 := hH.1 g (D.inner s hg)
  intro τ hτ
  induction τ, hτ using Nat.le_induction with
  | base => exact fun h _ => way_home O h hH
  | succ τ hτ ih =>
    intro h hx
    have hx' := fun x a1 (a2 : x < τ) => hx x a1 (by omega)
    rcases D.one τ l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e1, e2]
      exact (ih (by omega) hx').imp (fun h => h.mix D.b0' b0 b1) fun h => h.mix D.b0' b0 b1
    · rw [e1]
      exact .inl (look_tame_one O (by omega) hl hg (((onWay O hg τ hτ (by omega) hx').rest (gH.trans g0.symm)).1.trans g0) (hx τ hτ (by omega)))

/-- **The other leader**, when one is back at its end: its way is `Tame` or `Unmoved`; and if it is not above its home line and its target is `Past` this line, no three followers of its half hold `H`. -/
def Other (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (l : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop :=
  (Tame b H (plc r α c t l) (tgt r α c t l) ∨ Unmoved b H (plc r α c t l) (tgt r α c t l)) ∧
    (Beneath b H (plc r α c t l) → Past b H (tgt r α c t l) → ¬ HalfHolds r α c b H t)

/-- **What is left beside a follower that rests on `H`**: `Back`; some follower is off `H` or has its old target off `H`; and one leader rests exactly at the end `(b', H)` or `(b, H)`, and the other one is as in `Other`. -/
structure Meets (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (s τ : ℕ) : Prop where
  back : Back r α c b b' l l' s τ
  old : ∃ f, Fo r α c f ∧ (tgt r α c s f).2 ≠ H ∧ ¬ At r α c H τ f
  ends : (AtEnd r α c b' l' H τ ∧ Other r α c b l H τ) ∨ (AtEnd r α c b l H τ ∧ Other r α c b' l' H τ)

/-- **`Back` beside a follower that rests on `H`**: over in time, or `Ended`, or `Meets`. -/
theorem meets_of (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hH : HomeX (plc r α c s) H) (S : Back r α c b b' l l' s τ) (hg : Fo r α c g) (gH : (tgt r α c s g).2 = H)
    (hE : r.EpochsBetween (dropEpochs J N) τ T) : Ended r α c b b' l l' s T ∨ Meets r α c b b' l l' H s τ := by
  have D := O.duo
  have τT := epochs_le hE
  have sτ := S.soon.1.le
  have pl : ∀ f, Fo r α c f → (plc r α c s f).2 = H := fun f hf => hH.1 f (D.inner s hf)
  have W := way_on O.symm hH hg gH τ sτ τT fun x a1 a2 => (S.before x a1 a2).symm
  have W' := way_on O hH hg gH τ sτ τT S.before
  have hE' : r.EpochsBetween (1 + goneEpochs J N) τ T := epochs_fewer hE (by unfold dropEpochs; omega)
  obtain ⟨H', h1, h2⟩ := S.home
  obtain rfl : H = H' := (pl g hg).symm.trans (h2 g hg (gH.trans (pl g hg).symm))
  by_cases F : AllAt r α c H τ
  · left
    refine Ended.mono (t := τ) (T₁ := T) ⟨H, ?_⟩ sτ le_rfl
    rcases h1 with h1 | h1
    · exact (arrives O n8 hB hN hJ F h1 S.not_out.1 W hE).imp id fun h => ⟨τ, le_rfl, τT, .inl h⟩
    · rcases arrives O.symm n8 hB.symm hN hJ F h1 S.not_out.2 W' hE with ⟨x, x1, x2, x3⟩ | h
      · exact .inl ⟨x, x1, x2, x3.symm⟩
      · exact .inr ⟨τ, le_rfl, τT, .inr h⟩
  right
  unfold AllAt at F
  push Not at F
  obtain ⟨f, hf, F⟩ := F
  refine ⟨S, ⟨f, hf, fun h => F ?_, F⟩, ?_⟩
  · have := (S.foll f hf).rest (h.trans (pl f hf).symm)
    rwa [pl f hf] at this
  · exact h1.imp (fun h => ⟨h, W, fun p z ⟨g, k, q, C, h⟩ => trio_ends O.symm hB.symm hN hJ C h p z hE'⟩)
      fun h => ⟨h, W', fun p z ⟨g, k, q, C, h⟩ => trio_ends O hB hN hJ C h p z hE'⟩

/-! ## 6. `OldFoll` -/

/-- **What is left of `OldFoll` at `s`**, up to `T`: `OldFoll`; if `l` has its target outside, no three followers of its half hold `H`; and

* `Ended`: a false start or `Arrived`, always with all followers at rest; or
* some follower rests on `H` at `s`, and `Meets` at some `τ`; or
* no follower rests on `H` at `s`, and `Back` at some `τ`. -/
structure FollLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (s T : ℕ) : Prop where
  old : OldFoll r α c b b' l l' H s
  aim : Past b H (tgt r α c s l) → ¬ HalfHolds r α c b H s
  why : Ended r α c b b' l l' s T ∨ ∃ τ ≤ T, ((∃ g, Fo r α c g ∧ (tgt r α c s g).2 = H) ∧ Meets r α c b b' l l' H s τ) ∨
    ((∀ f, Fo r α c f → (tgt r α c s f).2 ≠ H) ∧ Back r α c b b' l l' s τ)

/-- **A target of `l` outside at any homecoming, beside three followers of its half that hold `H`**: over in time, whatever the old targets of the other followers are. -/
theorem outside_ends (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hH : HomeX (plc r α c s) H) (hp : plc r α c s l = (b, H)) (hz : 0 < offs b (tgt r α c s l).1) (h : HalfHolds r α c b H s)
    (hE : r.EpochsBetween (1 + goneEpochs J N) s T) : False := by
  have D := O.duo
  obtain ⟨g, k, q, C, h⟩ := h
  have P := hH.2.1 b l (D.lead s)
  refine trio_ends O.symm hB.symm hN hJ C h (.of_line P) ?_ hE
  rcases kinds_home O.symm (epochs_le hE) hH with ⟨-, k2⟩ | ⟨-, k⟩ | ⟨-, k⟩
  · rw [hp] at k2; simp only [offs_base D.b0] at k2; exact absurd hz (not_lt.2 k2)
  · exact k
  · exact k hz

/-- **`OldFoll`, all three cases: over in time, or `FollLeft`.** -/
theorem oldFoll_cases (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : OldFoll r α c b b' l l' H s) (hE : r.EpochsBetween (backEpochs J N) s T) : FollLeft r α c b b' l l' H s T := by
  have D := O.duo
  have hH := h.1.home
  have big : dropEpochs J N ≤ awayEpochs J N := by unfold awayEpochs homeEpochs; omega
  have big' : 1 + goneEpochs J N ≤ dropEpochs J N := by unfold dropEpochs; omega
  have hE₁ : r.EpochsBetween (1 + goneEpochs J N) s T := epochs_fewer hE (by unfold backEpochs; omega)
  refine ⟨h, fun z hh => ?_, ?_⟩
  · obtain ⟨g, k, q, C, hh⟩ := hh
    exact trio_ends O.symm hB.symm hN hJ C hh (.of_line (hH.2.1 b l (D.lead s))) z hE₁
  rcases ended_or_back O n8 hB hN hJ hH hE with h | ⟨τ, S, hE'⟩
  · exact .inl h
  have τT := epochs_le hE'
  by_cases hg : ∃ g, Fo r α c g ∧ (tgt r α c s g).2 = H
  · obtain ⟨g, hg, gH⟩ := hg
    exact (meets_of O n8 hB hN hJ hH S hg gH (epochs_fewer hE' big)).imp id fun h => ⟨τ, τT, .inl ⟨⟨g, hg, gH⟩, h⟩⟩
  · push Not at hg
    exact .inr ⟨τ, τT, .inr ⟨hg, S⟩⟩

/-! ## 7. The residual of case B with both leaders home -/

/-- `OldLead` up to a later time. -/
theorem oldLead_mono (h : OldLead r α c b b' l l' H s T₁) (h' : T₁ ≤ T) : OldLead r α c b b' l l' H s T := by
  obtain ⟨h1, h2, ⟨τ, a1, a2, a3⟩ | ⟨τ, a1, a2, a3⟩⟩ := h
  · exact ⟨h1, h2, .inl ⟨τ, a1, a2.trans h', a3⟩⟩
  · exact ⟨h1, h2, .inr ⟨τ, a1, a2.trans h', a3⟩⟩

/-- **What is left of `OutOld`**: as `OutOld`, but an old target of a follower is now `FollLeft`; an old target of `l` (`OldLead`) and `Falsely` are as before. -/
structure OutFoll (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t T : ℕ) : Prop where
  old : OutLess r α c b b' l l' X t
  back : ∃ u σ, (t ≤ u ∧ u < σ ∧ σ ≤ T) ∧ LastRise r α c u ∧
    ((∃ H, FollLeft r α c b b' l l' H σ T ∨ OldLead r α c b b' l l' H σ T) ∧ (∀ v, t ≤ v → v < σ → r.Looks v l' → ¬ ∃ H, HomeX (plc r α c v) H) ∧ ¬ r.EpochsBetween 3 t σ ∨
      Falsely r α c b b' l l' σ T)

/-- **`OutFoll` is contained in `OutOld`.** -/
theorem OutFoll.outOld (h : OutFoll r α c b b' l l' X t T) : OutOld r α c b b' l l' X t T := by
  obtain ⟨u, σ, h1, h2, h3⟩ := h.back
  exact ⟨h.old, u, σ, h1, h2, h3.imp (fun ⟨⟨H, h3⟩, h4⟩ => ⟨⟨H, h3.imp (fun h => h.old) id⟩, h4⟩) id⟩

/-- `OutOld` up to `σ`, and `backEpochs` more: over in time, or `OutFoll`. -/
theorem outFoll_of (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : OutOld r α c b b' l l' X t σ) (hE : r.EpochsBetween (backEpochs J N) σ T) :
    OutFoll r α c b b' l l' X t T := by
  have σT := epochs_le hE
  obtain ⟨u, ρ, ⟨h1, h2, h3⟩, h4, h5⟩ := h.back
  refine ⟨h.old, u, ρ, ⟨h1, h2, h3.trans σT⟩, h4, ?_⟩
  rcases h5 with ⟨⟨H, h5⟩, h6⟩ | ⟨H, h5, h6, τ, h7, h8, h9⟩
  · exact .inl ⟨⟨H, h5.imp (fun h => oldFoll_cases O n8 hB hN hJ h (epochs_earlier h3 hE)) fun h => oldLead_mono h σT⟩, h6⟩
  · exact .inr ⟨H, h5, h6, τ, h7, h8.trans σT, h9⟩

/-- The epochs of `over_or_outFoll`. -/
def follEpochs (n κ : ℕ) (ρ B : ℝ) (J N S : ℕ) : ℕ := oldEpochs n κ ρ B J N S + backEpochs J N

/-- **`OutLeft` at the first last step: over in time or `OutFoll`**, any even `n ≥ 8`, any colours. -/
theorem over_or_outFoll (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (follEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) (h : OutLeft r α c b b' l l' X t) :
    (∃ v ≤ T, Over r α c v) ∨ OutFoll r α c b b' l l' X t T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  unfold follEpochs at hE
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  rcases over_or_outOld D n8 hF hB hN hJ K st first hE₁ home home' R h with ⟨v, hv, h⟩ | h
  · exact .inl ⟨v, hv.trans (epochs_le hE₂), h⟩
  · exact .inr (outFoll_of O n8 hB hN hJ h hE₂)

/-- **The residual of case B with both leaders home**, for the leader `l'` whose target is off its base column: `OutFoll`, or `InLess` as it is. -/
def HomeFoll (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t T : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (OutFoll r α c b b' l l' X t T ∨ SevenLastHomeInRest.InLess r α c b b' l l' X t)

/-- **Case B with both leaders home**, even `n ≥ 8`, any colours: over in time, or `HomeFoll` for one of the leaders. -/
theorem over_or_homeFoll (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (follEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T) :
    (∃ v ≤ T, Over r α c v) ∨ HomeFoll r α c b b' l l' t T ∨ HomeFoll r α c b' b l' l t T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  unfold follEpochs at hE
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  rcases over_or_homeOld D n8 hF hB hN hJ K st first St home home' off hE₁ with ⟨v, hv, h⟩ | ⟨X, R, h⟩ | ⟨X, R, h⟩
  · exact .inl ⟨v, hv.trans (epochs_le hE₂), h⟩
  · exact .inr (.inl ⟨X, R, h.imp (fun h => outFoll_of O n8 hB hN hJ h hE₂) id⟩)
  · exact .inr (.inr ⟨X, R, h.imp (fun h => outFoll_of O.symm n8 hB.symm hN hJ h hE₂) id⟩)

end time
end SevenLastHomeOutFoll
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
