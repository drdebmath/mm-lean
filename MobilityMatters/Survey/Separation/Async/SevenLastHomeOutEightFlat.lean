module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutHalfWrongEight

@[expose] public section

/-!
# Even teams, case B with both leaders home: what follows `Flat`, and a leader whose colour no other follower has

Hub task 8011, after 7988 (`SevenLastHomeOutHalfWrongEight.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed
program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result** on `EightRest`: a part of the `Strayed` states without `Kin` is over in time, among them every single wrong target; the rest is open.

**The question.**  In `HalfWrong` the leader `l'` looks from its end `(b', H)`, the places are those of a service on `H`, and some old target (one from an earlier look) is wrong.  `Strayed` for a set `F` with `|F| + 6 ≤ n`: the robots of `F` are followers on their own rows
under `H`, each with a target at least `1/2` and less than `3/2` below it, and the leader of its half has another colour.  7988 ends the start if every robot of `F` has the second colour or shares its colour with a follower outside `F` (`Kin`).  Without `Kin` it ends the
start or reaches `Flat`: all followers level at `H - 5/2`, some robot of `F` of the first colour, all followers outside `F` of the second.  What follows `Flat` was open.

## Results

1. **`over_of_one`**: exactly one wrong target, of a robot that is `Lone`, and every even `n ≥ 8`: the start is over in time, **whatever the colours are**.  Every colour has two robots, so with one robot in `F` there is `Kin` or `Sole`.
2. **`over_of_sole`**: `Strayed` is over in time if `Kin` or `Sole` holds.  `Sole`: some leader has a colour that no follower outside `F` has.  Nothing more is asked of the targets of `F`.
3. **`over_or_homeline`**: without any condition on colours, `Strayed` is over in time, or a state is reached that is `Flat` and in which **both leaders are on the home line to `H - 5/2`** (`Homeline`): at their ends or up to `2/5` outside, on the line that a team that goes
   home follows.  So `Flat` is harmless while one of the leaders is anywhere else.
4. **The smaller residual** (`over_or_flatRest`): `HalfWrong` with two colours is over in time or `FlatRest`, a condition on one state.  It is contained in `EightRest` (`FlatRest.eightRest`), and what it takes out is over in time.  In a `Strayed` state that is left, both
   leaders and all followers outside `F` have the second colour, and two robots of `F` have the first (`FlatRest.colours`).  `over_or_homeFlatRest` is the same for case B with both leaders home.

## Why

* **Level followers show nothing wrong unless both leaders are on the home line.**  7988 uses "not level" only to exclude two views: a homecoming and a service on a lower level.  A homecoming needs both leaders on the line (`flat_home`).  In a service that shows all
  followers right, on a level at most `H - 1/3`, a leader inside its base would be on a way to a signal point, so lower than the level; but after the fall a leader inside is at most `1/3` below `H` (`Slid.high`).  So both leaders are exactly at their ends (`flat_end`), again a
  `Homeline` (`flat_service`).  The lemmas of 7988 on one look and one event then hold with "no `Homeline`" for "not level".
* **A leader that nobody calls stays high.**  Before the first robot of `F` leaves its row the state is orderly, and a leader goes down only for a caller of its colour that is off its row.  With `Sole` there is none, so this leader `p` stays at most `1/3` below `H`, place and
  target (`flat_high`).
* **Then it does not come to the home line** (`Aloft`, `aloft_next`).  If the level state can occur at all, the fallen robot has the first colour and the other followers the second, so `p` is the leader `l'` of the other half.  It never has a good view after the fall, and a bad look moves
  it level, or straight down at more than `2/5` outside, or by at least 6 down (a break), or, from `2/5` outside, down if the other leader is at `2/5` too, near the lowest follower.  In the last case both leaders stay at `2/5` or more outside; both on the home line would then be a complete
  break (`WaitX`), which ends the start.  In the other cases `l'` is too high, too far out or too low for the line.

## Status

The names of hypotheses are those of 7988.  *Duo*: `D : Duo`, an admitted run of an even team with `n ≥ 5`, two colours or more, and its two leaders.  *Open*: `O : Opn … T`, `Duo`, Frame and not over up to `T`; with *`ht`*, `t ≤ T`.  *Two*: `hκ`, exactly two colours.
*Frame*: `hF`.  *Low*: `hB`.  *Sizes*: `hN`, `hJ`.  *Epochs*: `hE`, `halfWrongEpochs J N` epochs from the state to `T`.  *Team*: `h : Team` for the places.  *Even*: `ho`.  *Slid*: `S : Slid` for places and targets.  *No wait*: `hW`, no complete break.  *Off line*: `hN`, no
`Homeline`.  *Turn*: `hT`, one look with its new target.  *Order*: `hC`, an orderly state under `H`.

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_of_one`** | Duo, `n ≥ 8`, Two, Frame, Low, Sizes, Epochs; `HalfAway` at `s`; `h1`: `f` is `Lone`; `rest`: every other robot is at its target | PROVED: over by `T` |
| **`over_of_sole`** | Duo, Two, Frame, Low, Sizes, Epochs; `HalfAway` at `s`; `Strayed` for `F` at `s`; `K`: `Kin` or `Sole` | PROVED: over by `T` |
| **`over_of_high`** | Duo, Two, Frame, Low, Sizes, Epochs; `Strayed` for `F` at `s`; `hp`, `sole`: a leader `p` whose colour no follower outside `F` has; `hi`: `p` is at most `1/3` below `H` at `s` | PROVED: over by `T` |
| **`over_or_homeline`** | Duo, Two, Frame, Low, Sizes, Epochs; `Strayed` for `F` at `s` | PROVED: over by `T`, or `Flat` and `Homeline` at one `u` in `[s, T]` |
| **`over_or_flatRest`** | Duo, Two, Frame, Low, Sizes, Epochs; `HalfWrong` at `t` | PROVED: over by `T`, or `FlatRest` at `t` |
| `over_or_homeFlatRest` | Duo, `n ≥ 8`, Two, Frame, Low, Sizes; `K : RestRooted` at `s`; `st : s ≤ t`; `first`: no last step from `s` on before `t`; `St : LastStep` at `t`; `home`, `home'`: both leaders on their base columns; `off`: the target of one of them is off its base column; `hE₁`, `hE₂`, `hE₃` (epochs from `t` to `T₁`, `T`, `T'`) | PROVED: over by `T'`, or `HomeFlatRest` for one of the leaders |
| `FlatRest.eightRest`; `FlatStep.eightStep`; `HomeFlatRest.homeEightRest` | the smaller residual | PROVED: containment |
| `flat_colours`; `FlatRest.colours` | Duo, Two; for `F` neither `Kin` nor `Sole`; `FlatRest` and `Strayed` for `F` | PROVED: the colours of what is left |
| `flat_ends` | Slid at `s`, Open, Two, Low, Sizes, `darkEpochs J N` epochs from `s` to `T`; a property `I` that holds at `s` (`I₀`), is kept (`on`) and excludes a `Homeline` (`no`), at the times in `[s, T]` at which `Slid` holds | PROVED, over time: a contradiction |
| `flat_enter` | Strayed at `s`, Duo, one epoch from `s` to `T₁`; a property `P` that holds at `s` (`P₀`) and is kept by `Strayed` states (`on`) | PROVED: some event before `T₁` leads from `Strayed` with `P` to `Slid` |
| `aloft_next` | Slid, Open, `ht`, Two, `Aloft`, `Outgoing` | PROVED, one event |
| `flat_next` | Slid, Open, `ht`, Two, Off line | PROVED, one event |
| `Aloft.look` | `n ≥ 5`, Two, `hl'`: the leader `l'`, `b' ≠ 0`, `third`: no other leaders than `l`, `l'`; Turn, no home line, No wait, `hS`: no good view; `mono`: the way outwards of a bad look; a follower lower than `H - 3/2`; `Outgoing`, `Aloft` | PROVED, one look |
| `Aloft.off_line` | `Aloft`, no other leaders than `l`, `l'`, No wait | PROVED, one state: no `Homeline` |
| `Aloft.mix`, `Outgoing.mix` | the bases are not `0`; the parts of the ways are in `[0, 1]` | PROVED, one move |
| `flat_good` | Slid, Team, Even, Two, Off line, No wait, Turn, a good view of `l` | PROVED, one look |
| `flat_still`, `flat_falls` | Slid, Team, Even, Two, Off line, No wait, Turn; `flat_still`: a follower `i ≠ f`; `flat_falls`: `f` is at its target | PROVED, one look |
| `flat_blind`, `flat_service` | Slid, Team, Even, Two, Off line; the second also `hc`: all followers are shown right | PROVED, one state |
| `flat_home` | Slid, Two, Off line | PROVED, one state |
| `flat_end` | Slid, Team, Even, a service that shows all followers right on a level at most `H - 1/3`, a leader | PROVED: it is at its end |
| `flat_high`; `flat_in` | Team, Order, a leader `p`; for the first `none`: every follower of its colour is on its row, and `hi`: `p` is at most `1/3` below `H`; for the second its base is not `0` | PROVED, one state: the target is at most `1/3` below `H`; it is not outside |
| `flat_served` | `HalfAway`, Duo, a leader | PROVED: it is at most `1/3` below `H` |
| `flat_hue`, `Homeline.symm` | two equal ranks; `Homeline` | PROVED: helpers |
| `Homeline`, `Aloft`, `Outgoing`, `Sole`, `FlatRest`, `FlatStep`, `HomeFlatRest` | | DEFINED |

No theorem is only stated.  No search and no simulation was run for this file; everything in the table is a proof.  `flat_blind`, `flat_good`, `flat_still`, `flat_falls` and `flat_next` are the proofs of 7988 for `Slid` with the weaker hypothesis Off line; the accepted file is
not changed.

**Not covered here**, neither proved nor refuted, all in `FlatRest`:

* **Both leaders and all followers outside `F` of the second colour, and two or more robots of the first colour in `F`**: only `over_or_homeline` is proved.  What follows a `Flat` state with both leaders on the home line is open, also whether such a state occurs.
* **More than `n - 6` wrong targets**, for example three or more for `n = 8`.
* **A wrong target of a follower that is not on its own row**: it is on `H`, or between `H` and its row, or below its row.
* **Another depth**: a target above the place, or less than `1/2` below it, or `3/2` or more below it.
* **The leader of its half has its colour**.
* **The leader `l` with a wrong target**, for example straight up from its end.
* **Which of these cases, and which states of `Strayed`, occur** in an admitted run: no run is given.  So it is not proved that `FlatRest` is strictly smaller than `EightRest`, only that it is contained in it and that the difference is over in time.
* **Whether any of it occurs after a first last step** of case B (7932), and **three or more colours**.
* **`HalfStuck`**, the other alternative of `FlatStep`, and everything else that 7940, 7962, 7988 and the files before them list as open: taken over.  So the correctness of the program for even teams stays open; so does the headline row.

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

namespace SevenLastHomeOutEightFlat

open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenMixed (Snd Duo Turn)
open SevenLooseBreak (Low Opn)
open SevenLooseInner (LastStep)
open SevenLooseHalt (inner_of)
open SevenSeenInside (seenBy)
open SevenLastBadInside (Shown svc_foll rank_ge gate)
open SevenLastAloneAfter (Dark darkEpochs dark_over snd_shown)
open SevenLastOutsideOld (RestRooted)
open SevenRowGroups (offs_base)
open SevenReturns (offs_mix offs_inj)
open SevenLowWide (InDisc Kept Fair fair_circle)
open SevenLastHomeOutLess (Fo)
open SevenLastHomeOutCalled
open SevenLastHomeOutFoll (AtEnd)
open SevenLastHomeOutMeets
open SevenLastHomeOutSwing (SoonOld)
open SevenLastHomeOutSoon (fullEpochs)
open SevenLastHomeOutHalf (halfEpochs steepMoves)
open SevenLastHomeOutHalfServed
open SevenLastHomeOutHalfAway
open SevenLastHomeOutHalfWrong
open SevenLastHomeOutHalfWrongLeft (mix_gt hold hold_in hold_out Stray ManyWrong HalfWrongRest RestStep HomeHalfRest over_or_homeHalfRest)
open SevenLastHomeOutHalfWrongEight


/-! ## 1. Level followers are harmless unless both leaders are on the home line -/

section static

variable {n m : ℕ} {x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b b' β H Z v X ρ s s' : ℝ} {i j k k' p q l l' f : Fin n} {u z : ℝ × ℝ}
  {c d : Fin n → Fin m} {M F : Finset (Fin n)} {V : Fin n → Prop}

/-- **All followers are level at `H - 5/2` and both leaders are on the home line to this height**: at their ends or up to `2/5` outside. -/
def Homeline (x : Fin n → ℝ × ℝ) (b b' : ℝ) (l l' : Fin n) (H : ℝ) : Prop :=
  SevenLastHomeOutHalfWrongEight.Level x H ∧ SevenMixed.Line b (H - 5 / 2) (x l) ∧ SevenMixed.Line b' (H - 5 / 2) (x l')

theorem Homeline.symm (h : Homeline x b b' l l' H) : Homeline x b' b l' l H := ⟨h.1, h.2.2, h.2.1⟩

/-- With two colours a rank gives the colour. -/
theorem flat_hue (h : (rk (palette col) (col i) : ℝ) = rk (palette col) (col j)) : col i = col j :=
  rk_eq_of_mem (mem_palette col i) (mem_palette col j) (by exact_mod_cast h)

section slid

variable (S : Slid col e x y b b' l l' f F M H)

include S

/-- **A homecoming after a fall** is a `Homeline`. -/
theorem flat_home (hκ : (palette col).card = 2) (hN : ¬ Homeline x b b' l l' H) : ¬ ∃ Z, HomeX x Z := by
  rintro ⟨Z, h1, h2, -⟩
  have hL := S.level_at hκ h1
  obtain rfl : Z = H - 5 / 2 := (h1 f S.ff).symm.trans (hL f S.ff)
  exact hN ⟨hL, h2 b l S.ld, h2 b' l' S.ld'⟩

/-- In a service on a level below `H - 1/3` that shows all followers right every leader is exactly at its end: a leader inside is at most `1/3` below `H`. -/
theorem flat_end (h : Team x col e) (ho : ¬ Odd n) (hI : InService n (palette col) (Shown x c v) X) (hc : ∀ j, Foll n (x j).1 → c j = col j) (low : X + v ≤ H - 1 / 3)
    (hp : Leads x β p) : x p = (β, X + v) := by
  have b0 := (S.lane_of h ho hp).1
  rcases hI.2.2 β hp.1 _ (Shown.mem p) hp.2 with h1 | ⟨q', hq, hf, hw, ⟨s, s0, s1, h1, h2⟩, -⟩
  · have e1 : (x p).1 = β := congrArg Prod.fst h1
    have e2 : (x p).2 - v = X := congrArg Prod.snd h1
    exact Prod.ext e1 (by show (x p).2 = X + v; linarith)
  · obtain ⟨j, rfl⟩ := Shown.ex hq
    have hf : Foll n (x j).1 := hf
    obtain ⟨σ, a, d, hσ, ha, hd, -, hs, he⟩ := sig_form hp.1 (h.onCol hf) hw hf (rk_pos (by rw [hc j hf]; exact mem_palette col j)) (rk_le (palette col) (c j))
    have h1 : (x p).1 - β = s * ((sig n (palette col).card β X (x j).1 (rk (palette col) (c j))).1 - β) := h1
    have h2 : (x p).2 - v - X = s * ((sig n (palette col).card β X (x j).1 (rk (palette col) (c j))).2 - X) := h2
    rw [he X] at h1 h2
    simp only at h1 h2
    rcases s0.eq_or_lt with rfl | s0
    · exact Prod.ext (by show (x p).1 = β; linarith) (by show (x p).2 = X + v; linarith)
    · exfalso
      have o : offs β (x p).1 < 0 := by
        rw [SevenLowWide.offs_sign b0, h1, hs b0]
        rcases hσ with rfl | rfl <;> nlinarith [mul_pos s0 ha]
      have := S.high h ho hp o
      nlinarith [mul_pos s0 hd]

/-- **No service is read after a fall** outside a `Homeline`, if all followers are shown right. -/
theorem flat_service (h : Team x col e) (ho : ¬ Odd n) (hκ : (palette col).card = 2) (hN : ¬ Homeline x b b' l l' H) (hc : ∀ j, Foll n (x j).1 → c j = col j) :
    ¬ InService n (palette col) (Shown x c v) X := by
  intro hI
  have cf := hc f S.ff.foll
  obtain ⟨k, hk, -⟩ := S.pair
  obtain ⟨-, h2⟩ := S.svc h ho hI cf hk (hc k (S.mark k hk).2.1.foll)
  have all : ∀ j, Inner n (x j).1 → (x j).2 = X + v := fun j hj => ((S.plain h ho hI cf).2 j hj.foll (hc j hj.foll)).resolve_right fun h1 => by
    have h3 := (S.deep j hj).1
    rw [row_val] at h1 h3
    linarith
  have hL := S.level_at hκ all
  have eZ : X + v = H - 5 / 2 := (all f S.ff).symm.trans (hL f S.ff)
  have line : ∀ {β p}, Leads x β p → SevenMixed.Line β (H - 5 / 2) (x p) := fun {β p} hp => by
    have o := offs_base (S.lane_of h ho hp).1
    rw [flat_end S h ho hI hc (by linarith) hp, eZ]
    exact ⟨by simp only [o]; norm_num, by simp only [o]; ring⟩
  exact hN ⟨hL, line S.ld, line S.ld'⟩

theorem flat_blind (h : Team x col e) (ho : ¬ Odd n) (hκ : (palette col).card = 2) (hN : ¬ Homeline x b b' l l' H) : ¬ Snd col x l' := by
  intro hS
  obtain ⟨c, hc, X, hI | hF⟩ := snd_shown hS
  · exact flat_service S h ho hκ hN (fun j hj => hc j fun e' => h.not_foll S.ld' (e' ▸ hj)) hI
  · have h1 := (S.final h ho hF fun j hj => hc j fun e' => h.not_foll S.ld' (e' ▸ hj)).2
    rw [hc l (S.l_ne h)] at h1
    exact S.lead h1

theorem flat_good (h : Team x col e) (ho : ¬ Odd n) (hκ : (palette col).card = 2) (hN : ¬ Homeline x b b' l l' H) (hW : ¬ ∃ H, WaitX x H) (hS : Snd col x l) (hT : Turn col x l ρ z) :
    (x l).1 = b ∧ z.1 = b ∧ z.2 ≤ H := by
  obtain ⟨a, ha, hin, X, hX⟩ := hS
  have eS : Shown x (fun j => if j = l then a else col j) 0 = seenBy col x l a := by unfold Shown; simp only [sub_zero]
  have hc : ∀ j, Foll n (x j).1 → (fun j => if j = l then a else col j) j = col j := fun j hj => by
    show (if j = l then a else col j) = col j
    exact ite_eq_right fun e' : j = l => h.not_foll S.ld (e' ▸ hj)
  rcases hX with hI | hF
  · exact absurd (by rw [eS]; exact hI) (flat_service (v := 0) (X := X) S h ho hκ hN hc)
  have hF' : InFinal n (palette col) (Shown x (fun j => if j = l then a else col j) 0) X := by rw [eS]; exact hF
  obtain ⟨k, hk, -⟩ := S.pair
  have mk := (S.mark k hk).2.1.foll
  obtain rfl : X = H := by linarith [(S.final h ho hF' hc).1]
  have hb := S.on_base hF' (hc f S.ff.foll) hk (hc k mk) S.ld
  have P : Pat col x (fun j => Foll n (x j).1) _ (X + 0) := pat_of_final hF' hc
  have g1 := (S.rows P (by linarith) hk mk).2
  obtain ⟨zt, γ, g0, g2, hz, -, hzt⟩ := SevenSeenOver.lead_go h ho S.ld hT (flat_home S hκ hN) hW
    (fun β p hp => (hin β hp.1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ p)) hp.2).2) ha hF ⟨k, mk, by rw [add_zero] at g1; rw [g1]; ring⟩
  have le := S.lane.start.1
  have key : zt.1 = b ∧ zt.2 ≤ X := by
    rcases hzt with ⟨-, rfl⟩ | ⟨-, h1, ⟨f, -, -, h2⟩ | ⟨-, ⟨rfl, -⟩ | ⟨h2, -⟩⟩⟩
    · exact ⟨rfl, le_rfl⟩
    · exact ⟨h1, by rw [h2]; linarith [rowOf_le col X f]⟩
    · exact ⟨h1, le⟩
    · exact ⟨h1, h2.le⟩
  refine ⟨hb, ?_, ?_⟩
  · rw [hz]; show (x l).1 + γ * (zt.1 - (x l).1) = b
    rw [hb, key.1]; ring
  · rw [hz]; exact SevenLastInside.mix_le g0 g2 le key.2

theorem flat_still (h : Team x col e) (ho : ¬ Odd n) (hκ : (palette col).card = 2) (hN : ¬ Homeline x b b' l l' H) (hW : ¬ ∃ H, WaitX x H) (hi : Foll n (x i).1) (hif : i ≠ f) (hT : Turn col x i ρ z) : z = x i := by
  obtain ⟨k, hk, ki⟩ := S.other i
  have mk := (S.mark k hk).2.1.foll
  rcases SevenSeenService.foll_look h hW (flat_home S hκ hN) hi hT with h3 | home | ⟨β, p, hp, hob, Ξ, q, q1, q2, hs, -, -⟩
  · exact h3
  · rcases look_pat h ho hi hT home with h3 | ⟨a, X, -, P, -⟩
    · exact h3
    · exact absurd (S.calls h P hif.symm (S.level_ge h ho P)) S.lead
  rcases gate h hW (flat_home S hκ hN) hi hT with h3 | ⟨c, hc, ht, X, hI | hF⟩
  · exact h3
  · exfalso
    obtain ⟨p0, -⟩ := sig_inside (S.lane_of h ho hp).1 hp.1 h hi hob q1 q2 hs
    have hi' := S.high h ho hp p0
    have le : (x p).2 - (x i).2 ≤ X := reach_le h hc hp.1 (hI.2.2 β hp.1 _ (SevenLastBadInside.Shown.mem p) hp.2)
    linarith [(S.svc h ho hI (ht f hif.symm S.ff.foll) hk (ht k ki mk)).2]
  · exfalso
    obtain ⟨p0, -⟩ := sig_inside (S.lane_of h ho hp).1 hp.1 h hi hob q1 q2 hs
    rw [S.on_base hF (ht f hif.symm S.ff.foll) hk (ht k ki mk) hp, offs_base (S.lane_of h ho hp).1] at p0
    exact lt_irrefl _ p0

theorem flat_falls (h : Team x col e) (ho : ¬ Odd n) (hκ : (palette col).card = 2) (hN : ¬ Homeline x b b' l l' H) (hW : ¬ ∃ H, WaitX x H) (idle : y f = x f) (hT : Turn col x f ρ z) :
    rowOf col H f - 3 / 2 < z.2 ∧ z.2 ≤ rowOf col H f - 1 / 2 := by
  have A : rowOf col H f - 3 / 2 < (y f).2 ∧ (y f).2 ≤ rowOf col H f - 1 / 2 := ⟨(S.deep f S.ff).2, S.aim⟩
  rw [idle] at A
  rcases SevenSeenService.foll_look h hW (flat_home S hκ hN) S.ff.foll hT with h3 | home | ⟨β, p, hp, hob, Ξ, q, q1, q2, hs, -, -, z1, z2⟩
  · rw [h3]; exact A
  · rcases look_pat h ho S.ff.foll hT home with h3 | ⟨a, X, ha, P, near, γ, s, g0, g1, hz, hs⟩
    · rw [h3]; exact A
    · obtain ⟨m1, m2⟩ := abs_le.1 near
      obtain ⟨s1, s2⟩ := abs_le.1 hs
      have er : row X (rk (palette col) a) = X - ((rk (palette col) a : ℝ) + 1 / 2) := rfl
      have ra := two_ranks hκ ha
      have rf := two_ranks hκ (mem_palette col f)
      rw [row_val] at A ⊢
      rw [er] at m1 m2 hz
      have top : X < H + 5 / 4 := by rcases ra with ra | ra <;> rcases rf with rf | rf <;> rw [ra] at m1 <;> rw [rf] at A <;> linarith [A.2]
      obtain ⟨k₁, h1, k₂, h2, n1⟩ := S.pair
      have ge : H ≤ X := not_below h ho P (S.mark k₁ h1).2.1.foll (S.mark k₂ h2).2.1.foll (S.mark_ne h1) (S.mark_ne h2) n1 (S.mark_up h1) (S.mark_up h2)
      have le : X ≤ H + 1 / 4 := by
        have h3 := (abs_le.1 (P.near k₁ (S.mark_ne h1) (S.mark k₁ h1).2.1.foll)).1
        rw [(S.rows P top h1 (S.mark_ne h1)).2] at h3; linarith
      obtain ⟨A1, A2⟩ := A
      rcases ra with ra | ra <;> rcases rf with rf | rf <;> rw [ra] at m1 m2 hz <;> rw [rf] at A1 A2 ⊢
      · linarith
      · linarith
      · rw [hz]; exact ⟨mix_gt g0 g1 A1 (by linarith), SevenLastInside.mix_le g0 g1 A2 (by linarith)⟩
      · linarith
  · obtain ⟨p0, p1⟩ := sig_inside (S.lane_of h ho hp).1 hp.1 h S.ff.foll hob q1 q2 hs
    have hi := S.high h ho hp p0
    have q3 : (q : ℝ) ≤ 2 := by exact_mod_cast hκ ▸ q2
    have z1 : Ξ - ((q : ℝ) + 1 / 2) ≤ z.2 := z1
    refine ⟨?_, z2.trans A.2⟩
    rw [row_val]
    linarith [rank_ge col f]

end slid

/-! ## 2. A leader that stays high while nobody calls it -/

/-- The target of a leader in an orderly state is not outside. -/
theorem flat_in (h : Team x col e) (hC : Service.InOrder col x y H) (hp : Leads x β p) (hb : β ≠ 0) : offs β (y p).1 ≤ 0 := by
  have ob := offs_base hb
  have ray : ∀ {q : Fin n} {s : ℝ}, Foll n (x q).1 → Own β (x q).1 → 0 ≤ s → s ≤ 1 → offs β (onWay β H (signalFor col x β H q) s).1 ≤ 0 := fun hq oq s0 s1 =>
    not_lt.1 fun o => (h.way_facts (col := col) (Ξ := H) hp.1 hq oq s0 s1).2.1 (SevenStretch.outside_of_offs hb o)
  rcases hC.1 with ⟨hS, -⟩ | hF
  · obtain ⟨q, hq, oq, s, s', s0, s1, s0', s1', ex, ey, -⟩ := hS.lead β p hp
    rw [ey]; exact ray hq oq s0' s1'
  · rcases hF.lead β p hp with ⟨-, h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, -⟩ | ⟨-, ⟨q, hq, oq, s, s', s0, s1, s2, ex, ey⟩ | ⟨-, h1, h2, -⟩⟩
    · rw [h2, h1]; exact ob.le
    · rw [h2, h1]; exact ob.le
    · rw [h2]; exact ob.le
    · rw [ey]; exact ray hq oq s0 (s1.trans s2)
    · rw [h2]; exact ob.le

/-- **A leader that is at most `1/3` below `H` keeps such a target**, if every follower of its colour is on its row: nobody gives it a last signal. -/
theorem flat_high (h : Team x col e) (hC : Service.InOrder col x y H) (hp : Leads x β p) (none : ∀ g, Foll n (x g).1 → col g = col p → (x g).2 = rowOf col H g) (hi : H - 1 / 3 ≤ (x p).2) :
    H - 1 / 3 ≤ (y p).2 := by
  have ray : ∀ {q : Fin n} {s : ℝ}, Foll n (x q).1 → Own β (x q).1 → 0 ≤ s → s ≤ 1 → H - 1 / 3 ≤ (onWay β H (signalFor col x β H q) s).2 := fun hq oq s0 s1 =>
    (h.way_facts (col := col) (Ξ := H) hp.1 hq oq s0 s1).2.2.2.1.le
  rcases hC.1 with ⟨hS, -⟩ | hF
  · obtain ⟨q, hq, oq, s, s', s0, s1, s0', s1', ex, ey, -⟩ := hS.lead β p hp
    rw [ey]; exact ray hq oq s0' s1'
  · rcases hF.lead β p hp with ⟨-, h1, h2⟩ | ⟨h1, h2⟩ | ⟨-, -, -, -, -, g, ⟨g1, g2, -⟩, -, g3, -⟩ | ⟨-, ⟨q, hq, oq, s, s', s0, s1, s2, ex, ey⟩ | ⟨-, -, -, h3, -⟩⟩
    · rw [h2]; exact hi
    · rw [h2]; exact hi
    · exfalso
      unfold gap at g3
      rw [none g g1 g2, sub_self, abs_zero] at g3
      norm_num at g3
    · rw [ey]; exact ray hq oq s0 (s1.trans s2)
    · exact hi.trans h3

/-! ## 3. A leader that is high when a follower falls never comes to the home line -/

/-- **Where the leader `l'` can be after the fall**, place `u'` and target `z'` (`u`, `z` those of `l`): at most `1/3` below `H`; more than `2/5` outside; far below the team; or both leaders are at least `2/5` outside. -/
def Aloft (b b' H : ℝ) (u z u' z' : ℝ × ℝ) : Prop :=
  (H - 1 / 3 ≤ u'.2 ∧ H - 1 / 3 ≤ z'.2) ∨ (2 / 5 < offs b' u'.1 ∧ 2 / 5 < offs b' z'.1) ∨ (u'.2 ≤ H - 7 ∧ z'.2 ≤ H - 7) ∨
    ((2 / 5 ≤ offs b u.1 ∧ 2 / 5 ≤ offs b z.1) ∧ 2 / 5 ≤ offs b' u'.1 ∧ 2 / 5 ≤ offs b' z'.1)

/-- A leader outside does not turn back, but to `2/5`. -/
def Outgoing (b : ℝ) (u z : ℝ × ℝ) : Prop := 0 < offs b u.1 → min (2 / 5) (offs b u.1) ≤ offs b z.1

theorem Outgoing.mix (hb : b ≠ 0) (h : Outgoing b u z) (b0 : 0 ≤ β) (b1 : β ≤ 1) : Outgoing b (partWay u z β) z := by
  intro h0
  have h0 : 0 < offs b (u.1 + β * (z.1 - u.1)) := h0
  show min (2 / 5) (offs b (u.1 + β * (z.1 - u.1))) ≤ _
  rw [offs_mix hb] at h0 ⊢
  rcases le_or_gt (offs b u.1) (offs b z.1) with h1 | h1
  · exact (min_le_right _ _).trans (by nlinarith)
  · have hu : 0 < offs b u.1 := by nlinarith
    rcases min_le_iff.1 (h hu) with h2 | h2
    · exact (min_le_left _ _).trans h2
    · linarith

/-- One event in which nobody looks. -/
theorem Aloft.mix {u z u' z' : ℝ × ℝ} {γ : ℝ} (hb : b ≠ 0) (hb' : b' ≠ 0) (h : Aloft b b' H u z u' z') (b0 : 0 ≤ β) (b1 : β ≤ 1) (g0 : 0 ≤ γ) (g1 : γ ≤ 1) :
    Aloft b b' H (partWay u z β) z (partWay u' z' γ) z' := by
  have o1 : offs b (partWay u z β).1 = offs b u.1 + β * (offs b z.1 - offs b u.1) := offs_mix hb _ _ _
  have o2 : offs b' (partWay u' z' γ).1 = offs b' u'.1 + γ * (offs b' z'.1 - offs b' u'.1) := offs_mix hb' _ _ _
  have o3 : (partWay u' z' γ).2 = u'.2 + γ * (z'.2 - u'.2) := rfl
  unfold Aloft
  rw [o1, o2, o3]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨⟨h1, h2⟩, h3, h4⟩
  · exact .inl ⟨mix_ge g0 g1 h1 h2, h2⟩
  · exact .inr (.inl ⟨mix_gt g0 g1 h1 h2, h2⟩)
  · exact .inr (.inr (.inl ⟨SevenLastInside.mix_le g0 g1 h1 h2, h2⟩))
  · exact .inr (.inr (.inr ⟨⟨mix_ge b0 b1 h1 h2, h2⟩, mix_ge g0 g1 h3 h4, h4⟩))

/-- **`Aloft` excludes a `Homeline`**, but for a complete break. -/
theorem Aloft.off_line (h : Aloft b b' H (x l) u (x l') z) (hl : ∀ β p, Leads x β p → (β = b ∧ p = l) ∨ (β = b' ∧ p = l')) (hW : ¬ ∃ H, WaitX x H) : ¬ Homeline x b b' l l' H := by
  rintro ⟨hL, ⟨⟨-, a2⟩, a3⟩, ⟨a4, a5⟩, a6⟩
  rcases h with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨⟨h1, -⟩, h3, -⟩
  · linarith
  · linarith
  · linarith
  · have e1 := le_antisymm a2 h1
    have e2 := le_antisymm a5 h3
    refine hW ⟨H - 12 / 5, fun β p hp => ?_, fun g hg => by rw [hL g hg]; linarith⟩
    rcases hl β p hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨e1, by rw [a3, e1]; ring⟩
    · exact ⟨e2, by rw [a6, e2]; ring⟩

/-- **One look of `l'` without a good view**, with a follower below `H - 3/2`. -/
theorem Aloft.look (hn : 5 ≤ n) (hκ : (palette col).card = 2) (hl' : Leads x b' l') (hb' : b' ≠ 0) (third : ∀ β p, Leads x β p → (β = b ∧ p = l) ∨ (β = b' ∧ p = l'))
    (hT : Turn col x l' ρ z) (hH : ¬ ∃ H, HomeX x H) (hW : ¬ ∃ h, WaitX x h) (hS : ¬ Snd col x l') (mono : min (2 / 5) (offs b' (x l').1) ≤ offs b' z.1 ∧ z.2 ≤ (x l').2)
    (hf : Inner n (x f).1) (low : (x f).2 < H - 3 / 2) (G : Outgoing b (x l) u) (h : Aloft b b' H (x l) u (x l') (x l')) : Aloft b b' H (x l) u (x l') z := by
  obtain ⟨W, -, hWf, o₁, h₁, β, b0, b1, e1, e2, B⟩ := SevenLastSixBelow.look_dest hn hl' hb' hT hH hW hS
  have w1 := hWf f hf
  rw [hκ] at B
  push_cast at B
  obtain ⟨m1, m2⟩ := mono
  have side : offs b' (x l').1 = 2 / 5 → (∃ b'' j, Leads x b'' j ∧ offs b'' (x j).1 = 2 / 5 ∧ (x j).2 ≤ W + 1 / 10) → H - 1 / 3 ≤ (x l').2 → Aloft b b' H (x l) u (x l') z := by
    rintro ho ⟨b'', j, hj, h1, h2⟩ hi
    rcases third _ _ hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have := G (by rw [h1]; norm_num)
      rw [h1, min_self] at this
      rw [ho, min_self] at m1
      exact .inr (.inr (.inr ⟨⟨h1.ge, this⟩, ho.ge, m1⟩))
    · linarith
  rcases h with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, h3, -⟩
  · have level : h₁ = (x l').2 → Aloft b b' H (x l) u (x l') z := fun h => .inl ⟨h1, by rw [e2, h, sub_self, mul_zero, add_zero]; exact h1⟩
    rcases B with ⟨ho, hq⟩ | ⟨-, h2⟩ | ⟨-, -, h2⟩ | h2 | ⟨-, -, h2⟩ | ⟨h2, h3, h4⟩
    · exact side ho hq h1
    · exact level h2
    · exact level h2
    · linarith
    · exact level h2
    · have h5 : 2 / 5 < offs b' (x l').1 := lt_of_le_of_ne (not_lt.1 fun h => by linarith [h4 h]) (Ne.symm h2)
      exact .inr (.inl ⟨h5, by rw [e1, h3, sub_self, mul_zero, add_zero]; exact h5⟩)
  · have keep : 2 / 5 < o₁ → Aloft b b' H (x l) u (x l') z := fun h => .inr (.inl ⟨h1, by rw [e1]; exact mix_gt b0 b1 h1 h⟩)
    rcases B with ⟨ho, -⟩ | ⟨h2, -⟩ | ⟨ho, -⟩ | h2 | ⟨-, h2, -⟩ | ⟨-, h2, -⟩
    · linarith
    · exact keep (by rw [h2]; exact h1)
    · linarith
    · exact .inr (.inr (.inl ⟨by linarith, by linarith⟩))
    · exact keep (by rw [h2]; norm_num)
    · exact keep (by rw [h2]; exact h1)
  · exact .inr (.inr (.inl ⟨h1, m2.trans h1⟩))
  · exact .inr (.inr (.inr ⟨h1, h3, (le_min le_rfl h3).trans m1⟩))

end static

/-! ## 4. After the fall, over time -/

section time

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f f' i p : Fin w.1.n}
  {s t T T' T₁ N J : ℕ} {H B β : ℝ} {M F : Finset (Fin w.1.n)}

theorem flat_next (S : Slid w.1.col e (plc r α c t) (tgt r α c t) b b' l l' f F M H) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hκ : (palette w.1.col).card = 2) (hN : ¬ Homeline (plc r α c t) b b' l l' H) :
    Slid w.1.col e (plc r α c (t + 1)) (tgt r α c (t + 1)) b b' l l' f F M H ∧ ∀ k ∈ M, plc r α c (t + 1) k = plc r α c t k := by
  have D := O.duo
  have hW := O.no_wait ht
  have hH := flat_home S hκ hN
  by_cases hl : ∃ i, r.Looks t i
  · obtain ⟨i, hi⟩ := hl
    obtain ⟨idle, eP, hT⟩ := D.look hi
    have team : offs b (plc r α c t l).1 ≤ 0 → offs b' (plc r α c t l').1 ≤ 0 → Team (plc r α c t) w.1.col e := SevenLastMono.team_in D
    have stay : ∀ j, j ≠ f → Inner w.1.n (plc r α c t j).1 → j = i → tgt r α c (t + 1) j = plc r α c t j := by
      rintro j hj hin rfl
      rcases lt_or_ge 0 (offs b (plc r α c t l).1) with z | z
      · exact SevenLastMono.out_stay O ht hin hT (D.lead t) z
      rcases lt_or_ge 0 (offs b' (plc r α c t l').1) with z' | z'
      · exact SevenLastMono.out_stay O ht hin hT (D.lead' t) z'
      exact flat_still S (team z z') D.even hκ hN hW hin.foll hj hT
    have band : rowOf w.1.col H f - 3 / 2 < (tgt r α c (t + 1) f).2 ∧ (tgt r α c (t + 1) f).2 ≤ rowOf w.1.col H f - 1 / 2 := by
      have A : rowOf w.1.col H f - 3 / 2 < (tgt r α c t f).2 ∧ (tgt r α c t f).2 ≤ rowOf w.1.col H f - 1 / 2 := ⟨(S.deep f S.ff).2, S.aim⟩
      by_cases h : f = i
      · subst h
        rcases lt_or_ge 0 (offs b (plc r α c t l).1) with z | z
        · rw [SevenLastMono.out_stay O ht S.ff hT (D.lead t) z, ← idle]; exact A
        rcases lt_or_ge 0 (offs b' (plc r α c t l').1) with z' | z'
        · rw [SevenLastMono.out_stay O ht S.ff hT (D.lead' t) z', ← idle]; exact A
        exact flat_falls S (team z z') D.even hκ hN hW idle hT
      · rw [tgt_keep D hi h]; exact A
    have nf : ∀ {j}, j ∉ F → j ≠ f := fun hj h => hj (h ▸ S.fF)
    have up : ∀ k, Up w.1.col (plc r α c t) (tgt r α c t) F H k → Up w.1.col (plc r α c t) (tgt r α c (t + 1)) F H k := fun k ⟨k1, k2, k3, k4⟩ => by
      refine ⟨k1, k2, k3, ?_⟩
      by_cases h : k = i
      · rw [stay k (nf k1) k2 h]; exact k3
      · rw [tgt_keep D hi h]; exact k4
    rw [eP]
    refine ⟨⟨S.ld, S.ld', S.ne, S.b0, S.b0', S.ff, S.fF, S.own, S.lead, S.two, fun k hk => ?_, fun j hj => ?_, fun j hj hin => ⟨(S.floor j hj hin).1, ?_⟩, fun j hin => ⟨(S.deep j hin).1, ?_⟩, S.place, band.2, ?_, ?_⟩, fun _ _ => rfl⟩
    · obtain ⟨k1, k2, k3, k4⟩ := S.mark k hk
      refine ⟨k1, k2, ?_, k4⟩
      by_cases h : k = i
      · exact stay k (nf k1) k2 h
      · rw [tgt_keep D hi h]; exact k3
    · exact (S.more j hj).imp (fun ⟨k, k', n1, n2, n3, u, u'⟩ => ⟨k, k', n1, n2, n3, up k u, up k' u'⟩) id
    · by_cases h : j = i
      · rw [stay j (nf hj) hin h]; exact (S.floor j hj hin).1
      · rw [tgt_keep D hi h]; exact (S.floor j hj hin).2
    · by_cases hj : j = f
      · rw [hj]; exact band.1
      by_cases h : j = i
      · rw [stay j hj hin h]; exact (S.deep j hin).1
      · rw [tgt_keep D hi h]; exact (S.deep j hin).2
    · by_cases h : l = i
      · subst h
        by_cases hS : Snd w.1.col (plc r α c t) l
        · have z := not_lt.1 fun z => SevenMixed.out_not_snd (D.lead t) z D.b0 l hS
          have z' := not_lt.1 fun z => SevenMixed.out_not_snd (D.lead' t) z D.b0' l hS
          obtain ⟨h1, h2, h3⟩ := flat_good S (team z z') D.even hκ hN hW hS hT
          exact kept_outside D.b0 (by rw [h1]; exact (offs_base D.b0).ge) (by rw [h2]; exact (offs_base D.b0).ge) S.lane.start.1 h3
        · exact bad_kept O.symm ht hi hH hS S.lane S.ff S.low
      · rw [tgt_keep D hi h]; exact S.lane
    · by_cases h : l' = i
      · subst h
        refine bad_kept O ht hi hH (fun hS => ?_) S.lane' S.ff S.low
        have z := not_lt.1 fun z => SevenMixed.out_not_snd (D.lead t) z D.b0 l' hS
        have z' := not_lt.1 fun z => SevenMixed.out_not_snd (D.lead' t) z D.b0' l' hS
        exact flat_blind S (team z z') D.even hκ hN hS
      · rw [tgt_keep D hi h]; exact S.lane'
  · obtain ⟨γ, hγ, h1, h2⟩ := move_all D hl
    have mk : ∀ k ∈ M, plc r α c (t + 1) k = plc r α c t k := fun k hk => by rw [h1 k, (S.mark k hk).2.2.1, mix_self]
    have h2' : tgt r α c (t + 1) = tgt r α c t := funext h2
    have fresh : ∀ j, (plc r α c (t + 1) j).2 = (plc r α c t j).2 + γ j * ((tgt r α c t j).2 - (plc r α c t j).2) := fun j => by rw [h1 j]; rfl
    have up : ∀ k, Up w.1.col (plc r α c t) (tgt r α c t) F H k → Up w.1.col (plc r α c (t + 1)) (tgt r α c t) F H k := fun k ⟨k1, k2, k3, k4⟩ =>
      ⟨k1, D.inner _ k2, by rw [fresh k]; exact mix_ge (hγ k).1 (hγ k).2 k3 k4, k4⟩
    rw [h2']
    refine ⟨⟨D.lead _, D.lead' _, S.ne, S.b0, S.b0', D.inner _ S.ff, S.fF, by rw [D.column (t + 1) S.ff]; exact S.own, S.lead, S.two, fun k hk => ?_, fun j hj => ?_, fun j hj hin => ?_, fun j hin => ?_, ?_, S.aim, ?_, ?_⟩, mk⟩
    · rw [mk k hk]; exact S.mark k hk
    · rcases S.more j hj with ⟨k, k', n1, n2, n3, u, u'⟩ | ⟨⟨d, d1, d2, d3, d4⟩, d', d1', d2', d3', d4'⟩
      · exact .inl ⟨k, k', n1, n2, n3, up k u, up k' u'⟩
      · exact .inr ⟨⟨d, d1, D.inner _ d2, by rw [D.column (t + 1) d2]; exact d3, d4⟩, d', d1', D.inner _ d2', by rw [D.column (t + 1) d2']; exact d3', d4'⟩
    · have A := S.floor j hj (D.inner t hin)
      refine ⟨?_, A.2⟩
      rw [fresh j]; exact mix_ge (hγ j).1 (hγ j).2 A.1 A.2
    · have A := S.deep j (D.inner t hin)
      refine ⟨?_, A.2⟩
      rw [fresh j]; exact mix_gt (hγ j).1 (hγ j).2 A.1 A.2
    · have A := S.place
      have A' := S.aim
      rw [fresh f]
      exact (SevenLastInside.mix_le (hγ f).1 (hγ f).2 (le_max_left _ _) (le_max_right _ _)).trans_lt (max_lt A (by linarith))
    · rw [h1 l]; exact S.lane.move (hγ l).1 (hγ l).2
    · rw [h1 l']; exact S.lane'.move (hγ l').1 (hγ l').2


/-- **`Aloft` and `Outgoing` are kept** by one event after the fall. -/
theorem aloft_next (S : Slid w.1.col e (plc r α c t) (tgt r α c t) b b' l l' f F M H) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hκ : (palette w.1.col).card = 2)
    (A : Aloft b b' H (plc r α c t l) (tgt r α c t l) (plc r α c t l') (tgt r α c t l')) (G : Outgoing b (plc r α c t l) (tgt r α c t l)) :
    Aloft b b' H (plc r α c (t + 1) l) (tgt r α c (t + 1) l) (plc r α c (t + 1) l') (tgt r α c (t + 1) l') ∧ Outgoing b (plc r α c (t + 1) l) (tgt r α c (t + 1) l) := by
  have D := O.duo
  have hW := O.no_wait ht
  have hN := A.off_line (fun β p hp => D.third hp) hW
  have hH := flat_home S hκ hN
  by_cases hl : ∃ i, r.Looks t i
  · obtain ⟨i, hi⟩ := hl
    obtain ⟨idle, eP, hT⟩ := D.look hi
    have team : ∀ {q}, Snd w.1.col (plc r α c t) q → Team (plc r α c t) w.1.col e := fun {q} hS =>
      SevenLastMono.team_in D (not_lt.1 fun z => SevenMixed.out_not_snd (D.lead t) z D.b0 q hS) (not_lt.1 fun z => SevenMixed.out_not_snd (D.lead' t) z D.b0' q hS)
    rw [eP]
    by_cases h' : l' = i
    · subst h'
      have hS : ¬ Snd w.1.col (plc r α c t) l' := fun hS => flat_blind S (team hS) D.even hκ hN hS
      rw [idle] at A
      have ne : l ≠ l' := fun e' => D.ne (wide_unique D.n5 (D.lead t).1 (D.lead' t).1 (D.lead t).2 (e' ▸ (D.lead' t).2))
      rw [tgt_keep D hi ne]
      exact ⟨Aloft.look D.n5 hκ (D.lead' t) D.b0' (fun β p hp => D.third hp) hT hH hW hS (D.bad_mono hi ⟨hH, hS⟩) S.ff S.low G A, G⟩
    rw [tgt_keep D hi h']
    by_cases h : l = i
    · subst h
      have G' : Outgoing b (plc r α c t l) (tgt r α c (t + 1) l) := fun h0 =>
        (D.symm.bad_mono hi ⟨hH, fun hS => SevenMixed.out_not_snd (D.lead t) h0 D.b0 l hS⟩).1
      refine ⟨?_, G'⟩
      rcases A with A | A | A | ⟨⟨a1, -⟩, a3⟩
      · exact .inl A
      · exact .inr (.inl A)
      · exact .inr (.inr (.inl A))
      · exact .inr (.inr (.inr ⟨⟨a1, (le_min le_rfl a1).trans (G' (by linarith))⟩, a3⟩))
    · rw [tgt_keep D hi h]; exact ⟨A, G⟩
  · obtain ⟨γ, hγ, h1, h2⟩ := move_all D hl
    rw [h1 l, h1 l', h2 l, h2 l']
    exact ⟨A.mix D.b0 D.b0' (hγ l).1 (hγ l).2 (hγ l').1 (hγ l').2, G.mix D.b0 (hγ l).1 (hγ l).2⟩

/-- **After the fall the start is over in time**, if some property `I` is kept and excludes a `Homeline`. -/
theorem flat_ends (I : ℕ → Prop) (S : Slid w.1.col e (plc r α c s) (tgt r α c s) b b' l l' f F M H) (O : Opn r α c e b b' l l' T) (hκ : (palette w.1.col).card = 2) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (darkEpochs J N) s T) (I₀ : I s)
    (no : ∀ τ, s ≤ τ → τ ≤ T → Slid w.1.col e (plc r α c τ) (tgt r α c τ) b b' l l' f F M H → I τ → ¬ Homeline (plc r α c τ) b b' l l' H)
    (on : ∀ τ, s ≤ τ → τ ≤ T → Slid w.1.col e (plc r α c τ) (tgt r α c τ) b b' l l' f F M H → I τ → I (τ + 1)) : False := by
  have D := O.duo
  obtain ⟨k, hk, -⟩ := S.pair
  have key : ∀ τ, s ≤ τ → τ ≤ T → (Slid w.1.col e (plc r α c τ) (tgt r α c τ) b b' l l' f F M H ∧ I τ) ∧ plc r α c τ k = plc r α c s k := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨⟨S, I₀⟩, rfl⟩
    | succ τ hτ ih =>
      intro h
      obtain ⟨⟨S', I'⟩, h1⟩ := ih (by omega)
      obtain ⟨S'', h2⟩ := flat_next S' O (by omega) hκ (no τ hτ (by omega) S' I')
      exact ⟨⟨S'', on τ hτ (by omega) S' I'⟩, (h2 k hk).trans h1⟩
  have dk : Dark r α c l' (H - 4) (plc r α c s k).2 k s T := by
    refine ⟨fun τ h1 h2 => ?_, fun τ h1 h2 hS => ?_, fun τ h1 h2 i hi => ?_, fun τ h1 h2 => ?_⟩
    · obtain ⟨⟨S', I'⟩, -⟩ := key τ h1 h2
      exact flat_home S' hκ (no τ h1 h2 S' I')
    · obtain ⟨⟨S', I'⟩, -⟩ := key τ h1 h2
      have z := not_lt.1 fun z => SevenMixed.out_not_snd (D.lead τ) z D.b0 l' hS
      have z' := not_lt.1 fun z => SevenMixed.out_not_snd (D.lead' τ) z D.b0' l' hS
      exact flat_blind S' (SevenLastMono.team_in D z z') D.even hκ (no τ h1 h2 S' I') hS
    · have h3 := ((key τ h1 h2).1.1.deep i hi).1
      rw [row_val] at h3
      rcases two_ranks hκ (mem_palette w.1.col i) with h4 | h4 <;> rw [h4] at h3 <;> linarith
    · obtain ⟨⟨S', -⟩, h3⟩ := key τ h1 h2
      exact ⟨by rw [h3], by rw [(S'.mark k hk).2.2.1, h3]⟩
  obtain ⟨u', hu, h3⟩ := dark_over (F := H - 4) D O.frame hB hN hJ (D.inner 0 (S.mark k hk).2.1) dk (by
    rw [hκ]
    have h5 := S.lane'.start.1
    have h7 := (kept_end S.lane').1
    have h6 := hB.1
    push_cast
    constructor <;> linarith) hE
  exact O.opn u' hu h3

/-- **The first wrong follower leaves within one epoch**: up to this event the state is `Strayed`, and a property `P` that `Strayed` states keep holds. -/
theorem flat_enter (P : ℕ → Prop) (L : Strayed r α c e b b' l l' F H s) (D : Duo r α c e b b' l l') (E : r.Epoch s T₁) (P₀ : P s)
    (on : ∀ τ, s ≤ τ → Strayed r α c e b b' l l' F H τ → P τ → P (τ + 1)) : ∃ t, s ≤ t ∧ t < T₁ ∧ Strayed r α c e b b' l l' F H t ∧ P t ∧
      ∃ f M, Slid w.1.col e (plc r α c (t + 1)) (tgt r α c (t + 1)) b b' l l' f F M H ∨ Slid w.1.col e (plc r α c (t + 1)) (tgt r α c (t + 1)) b' b l' l f F M H := by
  by_contra hno
  push Not at hno
  obtain ⟨f₀, hf₀⟩ := L.some
  obtain ⟨v, v1, v2, -, v4, -⟩ := SevenLooseCut.next_look D E f₀
  have key : ∀ τ, s ≤ τ → τ < T₁ → Strayed r α c e b b' l l' F H τ ∧ P τ ∧ ∀ f ∈ F, plc r α c τ f = plc r α c s f := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨L, P₀, fun _ _ => rfl⟩
    | succ τ hτ ih =>
      intro h
      obtain ⟨L', P', h3⟩ := ih (by omega)
      rcases L'.next D with ⟨a1, a2⟩ | ⟨f, M, a⟩
      · exact ⟨a1, on τ hτ L' P', fun f hf => (a2 f hf).trans (h3 f hf)⟩
      · exact absurd a (by have := hno τ hτ (by omega) L' P' f M; tauto)
  obtain ⟨-, -, h3⟩ := key v v1 v2
  have h4 := (L.lone f₀ hf₀).aim.2
  rw [← v4, h3 f₀ hf₀, (L.lone f₀ hf₀).row] at h4
  linarith

/-! ## 5. What follows `Flat` -/

/-- **A state with wrong old targets on the followers' own rows**, two colours, even `n ≥ |F| + 6`: over in time, or at some time the state is `Flat` **and both leaders are on the home line to `H - 5/2`**. -/
theorem over_or_homeline (D : Duo r α c e b b' l l') (hκ : (palette w.1.col).card = 2) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (L : Strayed r α c e b b' l l' F H s) (hE : r.EpochsBetween (halfWrongEpochs J N) s T) :
    (∃ u ≤ T, Over r α c u) ∨ ∃ u, s ≤ u ∧ u ≤ T ∧ SevenLastHomeOutHalfWrongEight.Flat r α c F H u ∧ Homeline (plc r α c u) b b' l l' H := by
  by_contra hO
  push Not at hO
  obtain ⟨hO, hZ⟩ := hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, hO⟩
  unfold halfWrongEpochs at hE
  obtain ⟨u, ⟨s₁, E, h1⟩, E₂⟩ := epochs_add 1 hE
  have h1 : s₁ ≤ u := h1
  have h2 := epochs_le E₂
  have flat : ∀ τ, s ≤ τ → τ ≤ T → ∀ {b₁ b₂ : ℝ} {l₁ l₂ f : Fin w.1.n} {M : Finset (Fin w.1.n)}, Slid w.1.col e (plc r α c τ) (tgt r α c τ) b₁ b₂ l₁ l₂ f F M H → SevenLastHomeOutHalfWrongEight.Level (plc r α c τ) H →
      SevenLastHomeOutHalfWrongEight.Flat r α c F H τ := fun τ h1 h2 _ _ _ _ f _ S hL => by
    obtain ⟨a1, a2⟩ := S.level_ranks hκ hL
    exact ⟨fun j hj => hL j (D.inner τ hj), ⟨f, S.fF, a1⟩, fun g g1 g2 => a2 g g1 (D.inner τ g2)⟩
  obtain ⟨t, t1, t2, -, -, f, M, S | S⟩ := flat_enter (fun _ => True) L D E trivial fun _ _ _ _ => trivial
  · exact flat_ends (fun _ => True) S O hκ hB hN hJ (epochs_earlier (by omega) E₂) trivial (fun τ h3 h4 S' _ h => hZ τ (by omega) h4 (flat τ (by omega) h4 S' h.1) h) fun _ _ _ _ _ => trivial
  · exact flat_ends (fun _ => True) S O.symm hκ hB.symm hN hJ (epochs_earlier (by omega) E₂) trivial (fun τ h3 h4 S' _ h => hZ τ (by omega) h4 (flat τ (by omega) h4 S' h.1) h.symm)
      fun _ _ _ _ _ => trivial

/-- **A leader whose colour no follower outside `F` has.** -/
def Sole (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l l' : Fin w.1.n) (F : Finset (Fin w.1.n)) : Prop :=
  ∃ p, (p = l ∨ p = l') ∧ ∀ g, g ∉ F → Fo r α c g → w.1.col g ≠ w.1.col p

/-- **With such a leader the start is over in time**, whatever the wrong targets are, if this leader is at most `1/3` below `H` at `s`. -/
theorem over_of_high (D : Duo r α c e b b' l l') (hκ : (palette w.1.col).card = 2) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (L : Strayed r α c e b b' l l' F H s) (hp : p = l ∨ p = l') (sole : ∀ g, g ∉ F → Fo r α c g → w.1.col g ≠ w.1.col p) (hi : H - 1 / 3 ≤ (plc r α c s p).2)
    (hE : r.EpochsBetween (halfWrongEpochs J N) s T) : ∃ u ≤ T, Over r α c u := by
  by_contra hO
  push Not at hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, hO⟩
  unfold halfWrongEpochs at hE
  obtain ⟨u, ⟨s₁, E, h1⟩, E₂⟩ := epochs_add 1 hE
  have h1 : s₁ ≤ u := h1
  have h2 := epochs_le E₂
  have out : ∀ {τ β q}, Strayed r α c e b b' l l' F H τ → Leads (plc r α c τ) β q → q ∉ F := fun {τ β q} L' h hm => D.inner τ (L'.lone _ hm).ff _ h.1 h.2
  have aim : ∀ {τ}, Strayed r α c e b b' l l' F H τ → H - 1 / 3 ≤ (plc r α c τ p).2 → H - 1 / 3 ≤ (tgt r α c τ p).2 := by
    intro τ L' h
    have key : ∀ {β}, Leads (plc r α c τ) β p → H - 1 / 3 ≤ (tgt r α c τ p).2 := fun {β} hq => by
      have := flat_high L'.tm L'.order hq (fun g hg hc => ?_) h
      · rwa [hold_out (out L' hq)] at this
      · have hin : Inner w.1.n (plc r α c τ g).1 := fun β hb hw => L'.tm.not_foll ⟨hb, hw⟩ hg
        exact (L'.lone g (by_contra fun hm => sole g hm (D.inner 0 hin) hc)).row
    rcases hp with rfl | rfl
    · exact key (D.lead τ)
    · exact key (D.lead' τ)
  obtain ⟨t, t1, t2, L', hi', f, M, S⟩ := flat_enter (fun τ => H - 1 / 3 ≤ (plc r α c τ p).2) L D E hi fun τ _ L' h => by
    rcases D.one τ p with ⟨γ, g0, g1, e1, -⟩ | ⟨-, -, e1, -⟩
    · rw [e1]; exact mix_ge g0 g1 h (aim L' h)
    · rw [e1]; exact h
  have hE' : r.EpochsBetween (darkEpochs J N) (t + 1) T := epochs_earlier (by omega) E₂
  -- one half
  have half : ∀ {b₁ b₂ : ℝ} {l₁ l₂ : Fin w.1.n}, Opn r α c e b₁ b₂ l₁ l₂ T → Low r α c B l₁ l₂ → (p = l₁ ∨ p = l₂) → Slid w.1.col e (plc r α c (t + 1)) (tgt r α c (t + 1)) b₁ b₂ l₁ l₂ f F M H → False := by
    intro b₁ b₂ l₁ l₂ O' hB' hp' S'
    have D' := O'.duo
    by_cases mixed : (rk (palette w.1.col) (w.1.col f) : ℝ) = 1 ∧ ∀ g, g ∉ F → Fo r α c g → (rk (palette w.1.col) (w.1.col g) : ℝ) = 2
    swap
    · refine flat_ends (fun _ => True) S' O' hκ hB' hN hJ hE' trivial (fun τ h3 h4 S'' _ h => mixed ?_) fun _ _ _ _ _ => trivial
      obtain ⟨a1, a2⟩ := S''.level_ranks hκ h.1
      exact ⟨a1, fun g g1 g2 => a2 g g1 (D.inner τ g2)⟩
    obtain ⟨rf, rg⟩ := mixed
    obtain ⟨k, hk, -⟩ := S'.pair
    have kF := (S'.mark k hk).1
    have kI : Fo r α c k := D.inner 0 (S'.mark k hk).2.1
    -- `p` is the other leader
    obtain rfl : p = l₂ := by
      refine hp'.resolve_left ?_
      rintro rfl
      rcases two_ranks hκ (mem_palette w.1.col p) with h | h
      · exact S'.lead (flat_hue (h.trans rf.symm))
      · exact sole k kF kI (flat_hue ((rg k kF kI).trans h.symm))
    -- nobody looks at `t`
    have fF := S'.fF
    have quiet : ¬ ∃ i, r.Looks t i := by
      rintro ⟨i, hi⟩
      have h3 := S'.place
      rw [(D.look hi).2.1, (L'.lone f fF).row] at h3
      exact lt_irrefl _ h3
    obtain ⟨γ, hγ, m1, m2⟩ := move_all D quiet
    have a1 := aim L' hi'
    have A : Aloft b₁ b₂ H (plc r α c (t + 1) l₁) (tgt r α c (t + 1) l₁) (plc r α c (t + 1) p) (tgt r α c (t + 1) p) :=
      .inl ⟨by rw [m1 p]; exact mix_ge (hγ p).1 (hγ p).2 hi' a1, by rw [m2 p]; exact a1⟩
    have o1 : offs b₁ (plc r α c t l₁).1 ≤ 0 := SevenLastLeft.order_in L'.tm L'.order (D'.lead t) D'.b0
    have o2 : offs b₁ (tgt r α c t l₁).1 ≤ 0 := by
      have := flat_in L'.tm L'.order (D'.lead t) D'.b0
      rwa [hold_out (out L' (D'.lead t))] at this
    have G : Outgoing b₁ (plc r α c (t + 1) l₁) (tgt r α c (t + 1) l₁) := fun h0 => by
      rw [m1 l₁] at h0
      have h0 : 0 < offs b₁ ((plc r α c t l₁).1 + γ l₁ * ((tgt r α c t l₁).1 - (plc r α c t l₁).1)) := h0
      rw [offs_mix D'.b0] at h0
      exact absurd h0 (not_lt.2 (SevenLastInside.mix_le (hγ l₁).1 (hγ l₁).2 o1 o2))
    exact flat_ends (fun τ => Aloft b₁ b₂ H (plc r α c τ l₁) (tgt r α c τ l₁) (plc r α c τ p) (tgt r α c τ p) ∧ Outgoing b₁ (plc r α c τ l₁) (tgt r α c τ l₁)) S' O' hκ hB' hN hJ hE' ⟨A, G⟩
      (fun τ _ h4 _ I => I.1.off_line (fun β q hq => D'.third hq) (O'.no_wait h4)) fun τ _ h4 S'' I => aloft_next S'' O' h4 hκ I.1 I.2
  rcases S with S | S
  · exact half O hB hp S
  · exact half O.symm hB.symm hp.symm S

/-- In a service every leader is at most `1/3` below the level. -/
theorem flat_served (h : HalfAway r α c b b' l l' H t) (D : Duo r α c e b b' l l') (hp : Leads (plc r α c t) β p) : H - 1 / 3 ≤ (plc r α c t p).2 := by
  obtain ⟨q, hq, oq, s, -, s0, s1, -, -, ex, -⟩ := h.serve.lead β p hp
  rw [ex]
  exact ((away_ord h D).1.way_facts (col := w.1.col) (Ξ := H) hp.1 hq oq s0 s1).2.2.2.1.le

/-- **`Strayed` at a `HalfAway`, with `Kin` or with a leader whose colour no follower outside `F` has**: over in time.  Nothing more is asked of the targets of `F`. -/
theorem over_of_sole (D : Duo r α c e b b' l l') (hκ : (palette w.1.col).card = 2) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (A : HalfAway r α c b b' l l' H s) (L : Strayed r α c e b b' l l' F H s) (K : Kin r α c F ∨ Sole r α c l l' F) (hE : r.EpochsBetween (halfWrongEpochs J N) s T) : ∃ u ≤ T, Over r α c u := by
  rcases K with K | ⟨p, hp, sole⟩
  · exact over_of_strayed D hκ hF hB hN hJ L K hE
  · refine over_of_high D hκ hF hB hN hJ L hp sole ?_ hE
    rcases hp with rfl | rfl
    · exact flat_served A D (D.lead s)
    · exact flat_served A D (D.lead' s)

/-- **If neither holds**: the followers outside `F` and both leaders have the second colour, and at least two robots of `F` have the first. -/
theorem flat_colours (D : Duo r α c e b b' l l') (hκ : (palette w.1.col).card = 2) (hK : ¬ Kin r α c F) (hS : ¬ Sole r α c l l' F) :
    (∃ f ∈ F, ∃ f' ∈ F, f ≠ f' ∧ (rk (palette w.1.col) (w.1.col f) : ℝ) = 1 ∧ (rk (palette w.1.col) (w.1.col f') : ℝ) = 1) ∧
      (∀ g, g ∉ F → Fo r α c g → (rk (palette w.1.col) (w.1.col g) : ℝ) = 2) ∧ (rk (palette w.1.col) (w.1.col l) : ℝ) = 2 ∧ (rk (palette w.1.col) (w.1.col l') : ℝ) = 2 := by
  unfold Kin at hK
  push Not at hK
  obtain ⟨f, hf, k1, k2⟩ := hK
  have rf := (two_ranks hκ (mem_palette w.1.col f)).resolve_right k1
  have rg : ∀ g, g ∉ F → Fo r α c g → (rk (palette w.1.col) (w.1.col g) : ℝ) = 2 := fun g g1 g2 =>
    (two_ranks hκ (mem_palette w.1.col g)).resolve_left fun h => k2 g g1 g2 (flat_hue (h.trans rf.symm))
  have rp : ∀ p, (p = l ∨ p = l') → (rk (palette w.1.col) (w.1.col p) : ℝ) = 2 := fun p hp => by
    by_contra h
    exact hS ⟨p, hp, fun g g1 g2 hc => h (by rw [← hc]; exact rg g g1 g2)⟩
  refine ⟨?_, rg, rp l (.inl rfl), rp l' (.inr rfl)⟩
  obtain ⟨j, j1, j2⟩ := w.2.2.2 f
  have rj : (rk (palette w.1.col) (w.1.col j) : ℝ) = 1 := by rw [j2]; exact rf
  have hj : Fo r α c j := fun β h1 h2 => by
    have : (rk (palette w.1.col) (w.1.col j) : ℝ) = 2 := by
      rcases D.third (t := 0) ⟨h1, h2⟩ with ⟨-, h⟩ | ⟨-, h⟩
      · exact rp j (.inl h)
      · exact rp j (.inr h)
    rw [rj] at this; norm_num at this
  exact ⟨f, hf, j, by_contra fun h => by have := rg j h hj; rw [rj] at this; norm_num at this, j1.symm, rf, rj⟩

/-- **Exactly one wrong old target**, of a follower on its own row, **whatever the colours are**: over in time, two colours, every even `n ≥ 8`. -/
theorem over_of_one (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hκ : (palette w.1.col).card = 2) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (h : HalfAway r α c b b' l l' H s) (h1 : SevenLastHomeOutHalfWrongEight.Lone r α c b b' l l' H s f) (rest : ∀ j, j ≠ f → tgt r α c s j = plc r α c s j)
    (hE : r.EpochsBetween (halfWrongEpochs J N) s T) : ∃ u ≤ T, Over r α c u := by
  have L : Strayed r α c e b b' l l' {f} H s := strayed_of_rest h D ⟨f, Finset.mem_singleton_self f⟩ (by rw [Finset.card_singleton]; omega) (fun j hj => by rw [Finset.mem_singleton.1 hj]; exact h1)
    fun j hj => rest j fun e' => hj (Finset.mem_singleton.2 e')
  refine over_of_sole D hκ hF hB hN hJ h L (by_contra fun hno => ?_) hE
  push Not at hno
  obtain ⟨⟨g, g1, g', g2, ne, -⟩, -⟩ := flat_colours D hκ hno.1 hno.2
  exact ne ((Finset.mem_singleton.1 g1).trans (Finset.mem_singleton.1 g2).symm)

/-! ## 6. A smaller residual -/

/-- **What is left of `HalfWrong`**: no set `F` makes the state `Strayed` with `Kin` or `Sole`.  A condition on one state. -/
structure FlatRest (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  wrong : HalfWrong r α c b b' l l' H t
  none : ¬ ∃ F, Strayed r α c e b b' l l' F H t ∧ (Kin r α c F ∨ Sole r α c l l' F)

/-- **`FlatRest` is contained in `EightRest`.** -/
theorem FlatRest.eightRest (h : FlatRest r α c e b b' l l' H t) : EightRest r α c e b b' l l' H t := ⟨h.wrong, fun ⟨F, L, K⟩ => h.none ⟨F, L, .inl K⟩⟩

/-- **The `Strayed` states that are left in `FlatRest`**: both leaders and all followers outside `F` have the second colour, and two robots of `F` have the first. -/
theorem FlatRest.colours (h : FlatRest r α c e b b' l l' H t) (D : Duo r α c e b b' l l') (hκ : (palette w.1.col).card = 2) (L : Strayed r α c e b b' l l' F H t) :
    (∃ f ∈ F, ∃ f' ∈ F, f ≠ f' ∧ (rk (palette w.1.col) (w.1.col f) : ℝ) = 1 ∧ (rk (palette w.1.col) (w.1.col f') : ℝ) = 1) ∧
      (∀ g, g ∉ F → Fo r α c g → (rk (palette w.1.col) (w.1.col g) : ℝ) = 2) ∧ (rk (palette w.1.col) (w.1.col l) : ℝ) = 2 ∧ (rk (palette w.1.col) (w.1.col l') : ℝ) = 2 :=
  flat_colours D hκ (fun K => h.none ⟨F, L, .inl K⟩) fun K => h.none ⟨F, L, .inr K⟩

/-- **What `FlatRest` takes out of `EightRest` is over in time**, two colours. -/
theorem over_or_flatRest (D : Duo r α c e b b' l l') (hκ : (palette w.1.col).card = 2) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (h : HalfWrong r α c b b' l l' H t) (hE : r.EpochsBetween (halfWrongEpochs J N) t T) : (∃ u ≤ T, Over r α c u) ∨ FlatRest r α c e b b' l l' H t := by
  by_cases h1 : ∃ F, Strayed r α c e b b' l l' F H t ∧ (Kin r α c F ∨ Sole r α c l l' F)
  · obtain ⟨F, L, K⟩ := h1
    exact .inl (over_of_sole D hκ hF hB hN hJ h.away L K hE)
  · exact .inr ⟨h, h1⟩

/-- `EightStep` with `FlatRest` in place of `EightRest`. -/
def FlatStep (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' : Fin w.1.n) (s T : ℕ) : Prop :=
  ∀ H, Split r α c b' H s → AtEnd r α c b' l' H s → ∃ σ ≤ T, (HalfServed r α c b' l' H s σ ∧ Split r α c b' H σ) ∧
    (FlatRest r α c e b b' l l' H σ ∨ ∃ ρ ≤ T, SoonOld r α c b b' l l' H σ ρ ∧ HalfStuck r α c b b' l l' H ρ)

theorem FlatStep.eightStep (h : FlatStep r α c e b b' l l' s T) : EightStep r α c e b b' l l' s T := fun H S A => by
  obtain ⟨σ, h1, h2, h3⟩ := h H S A
  exact ⟨σ, h1, h2, h3.imp (fun h => h.eightRest) id⟩

/-- **The residual of case B with both leaders home, two colours**: `HomeHalfWrong`, with `FlatStep` for both leaders at every state up to `T₁`. -/
structure HomeFlatRest (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' : Fin w.1.n) (t T₁ T : ℕ) : Prop where
  old : HomeHalfWrong r α c b b' l l' t T₁ T
  rest : ∀ s ≤ T₁, FlatStep r α c e b b' l l' s T ∧ FlatStep r α c e b' b l' l s T

/-- **`HomeFlatRest` is contained in `HomeEightRest`.** -/
theorem HomeFlatRest.homeEightRest (h : HomeFlatRest r α c e b b' l l' t T₁ T) : HomeEightRest r α c e b b' l l' t T₁ T :=
  ⟨h.old, fun s hs => ⟨(h.rest s hs).1.eightStep, (h.rest s hs).2.eightStep⟩⟩

/-- **Case B with both leaders home**, even `n ≥ 8`, two colours: over in time, or `HomeFlatRest` for one of the leaders.  The hypotheses and the epochs are those of `SevenLastHomeOutHalfWrongEight.over_or_homeEightRest`. -/
theorem over_or_homeFlatRest (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hκ : (palette w.1.col).card = 2) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE₁ : r.EpochsBetween (fullEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T₁)
    (hE₂ : r.EpochsBetween (halfEpochs J N (SevenStartEnds.size δ w.1) (steepMoves w.1.n (palette w.1.col).card (δ / α)) +
      servedStepEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) T₁ T) (hE₃ : r.EpochsBetween (halfWrongEpochs J N) T T') :
    (∃ v ≤ T', Over r α c v) ∨ HomeFlatRest r α c e b b' l l' t T₁ T ∨ HomeFlatRest r α c e b' b l' l t T₁ T := by
  by_cases hO : ∃ v ≤ T', Over r α c v
  · exact .inl hO
  have le := epochs_le hE₃
  have step : ∀ {b b' : ℝ} {l l' : Fin w.1.n} {s : ℕ}, Duo r α c e b b' l l' → Low r α c B l l' → WrongStep r α c b b' l l' s T → FlatStep r α c e b b' l l' s T := fun D hB h H S A => by
    obtain ⟨σ, h1, h2, h3⟩ := h H S A
    exact ⟨σ, h1, h2, h3.imp (fun h => (over_or_flatRest D hκ hF hB hN hJ h (epochs_earlier h1 hE₃)).resolve_left hO) id⟩
  rcases over_or_homeHalfWrong D n8 hF hB hN hJ K st first St home home' off hE₁ hE₂ with ⟨v, h1, h2⟩ | h | h
  · exact .inl ⟨v, h1.trans le, h2⟩
  · exact .inr (.inl ⟨h, fun s hs => ⟨step D hB (h.wrong s hs).1, step D.symm hB.symm (h.wrong s hs).2⟩⟩)
  · exact .inr (.inr ⟨h, fun s hs => ⟨step D.symm hB.symm (h.wrong s hs).1, step D hB (h.wrong s hs).2⟩⟩)

end time

end SevenLastHomeOutEightFlat

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
