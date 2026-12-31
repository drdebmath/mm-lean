module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeInFlat
public import MobilityMatters.Survey.Separation.Async.SevenLastReach

@[expose] public section

/-!
# Even teams, case B with both leaders on their base columns, the target of `l'` strictly inside: the case `Few`

Hub task 7835, after 7829 (`SevenLastHomeInFlat.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH);
not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result** on case B: a smaller residual `InRare` for `InFew`, which is not shown to end, nor shown to be impossible.

**Case B, both leaders home**: at the first last step `t` after a rest both leaders are exactly on their base columns, and the target of `l'` is off its base column, here strictly inside.  `X` is the height that the robot reads which looks at
`t` (`Reads`).  `Flat`: the whole half of `l'` rests at the height of `l'` and has one colour `a`.  A target is *far* if it is more than `1/4` below the row of its follower under `X`.  `Few`: one or two followers have another colour than `a`; all are in the
half of `l` and have far targets.

## Results

1. **`Few` and `InFew` occur** (`few_reached`): the run of `SevenLastReach.crest_reached` (`n = 8`, two colours, every `0 < δ ≤ 1/4`), which starts at rest, satisfies both at its first last step.
2. **Every such run is over in time** (`reached_over`, `reached_ends`), whatever the scheduler does afterwards.  So it is no counterexample.
3. **`Flat` without a foreign colour is over in time for two colours** (`over_of_hues`), every even `n ≥ 8`, with one or with two followers of another colour than `a`.
4. **For three colours or more**: over in time, or `Rare` (`over_or_rare`).  `Rare` is `Few` where the two leaders have one colour that no follower has (`Rare.leaders`), and every follower with a far target is still on its row or above it.
5. **Together** (`over_or_inRare`, `over_or_homeRare`), even `n ≥ 8`, at the first last step after a rest: over in time, or `InRare` in place of `InFew`.

## Why

* **`l` is below `Y`, the height of `l'`** (`below_of_flat`).  Let `u < t` be the last look of `l'` (`Past.look`).  It saw a service under `Y`, so `l` was not above `Y` at `u`.  From then on `l` only falls (`falls`): it can go up only along a ray whose follower is on its row, and no
  follower of its half is ever as low as its row under `Y + 1`.  The follower with the far target is under way at `t`, so `l` called it.  If this was after `u`, `l` was at a signal point, below the reading, and the reading was not above `Y`; if not, `l` was
  at a signal point at `u`, or all followers of its half were at `Y` at `u` and none could be under way.
* **The state `Sinks` lasts** (`Sinks.next`).  Two free followers `g`, `g'` are exactly on their rows under `X` (`SevenLastHomeInFlat.flat_pair`), `l` is below both, and `l'` is at `X - 5/6` or lower.  So `l` is never at a reading at which `g` or `g'` rests, and no leader sees a service
  (`Drop.view`).  While `l'` is inside no follower gets a new target (`Drop.still`).  A good final view has the reading `X`, and with it a leader stays or goes down (`Drop.look`).  This is where the colours come in: a leader whose colour no follower has may go up to the
  reading when all followers are on their rows.  A follower below its row in the half of `l` excludes this as well (`Hold`).
* **From the first idle look of the follower with the far target on it is `Lost`**: more than `1/4` below its row, or in the band of a foreign colour.  This lasts (`Sinks.lost`), and then no leader has a good view (`Drop.blind`).  `SevenLastHomeAlone.blind_over` ends the run.

## Status

PROVED: proved here in full.  DEFINED: a definition.

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`).  *Bounds'* are `hH : Low` (at the start no leader is
more than `H` over a robot) and `hN` (a lower bound for `N`); *Bounds* are also `hF : IsFrame` and `hJ` (a lower bound for `J`).  *Rooted* is `K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from `s` on before `t`).  *Home* is `home`,
`home'` (both leaders exactly on their base columns at `t`).  *Read* is `R : Reads r α c t X`, *Own* is `own` (not `Foreign`).  *Inside* is `inw` (the target of `l'` is strictly inside), *Down* is `down` (it is not above the place of `l'`), *Aim* is `aim`
(the target of `l` is not strictly inside).  *Near* is `near` (all followers at most `1/4` from their rows under `X`, places only).  *Flat* is `F : Flat r α c b' l' a t`.  *Exit* is `hE` with `SevenLooseReturn.outEpochs N` epochs from `t` to `T`, *Stray* with
`strayEpochs`, *Long* with `crestEpochs`.  *Past* is `P : Past` (`s₀ ≤ t`, all rest at `s₀`; from `s₀` to `t` `Loose` and no leader outside; no last step before `t`).  *Flow* is `F : SevenLastHomeInside.Flow` (one half in numbers from `s₀` to `t`), *Floor* is `fl`
(at `t` each follower of this half is at least `1` above its row under `Y`).  *Event* is `S : Sinks` at `t`, Open, `t ≤ T`.  *Run* is `h : Reached inward r t` (the run of `SevenLastReach.lean`).

| Statement | Hypotheses | Status |
|---|---|---|
| **`few_reached`** (item 1) | `0 < δ ≤ 1/4` | PROVED: there are a run and a time with `Reached inward`, `Few`, `InFew` and `HomeFew` |
| `reached_few`, `reached_inFew` (item 1) | Run | PROVED: `Few`; `InFew` |
| **`reached_over`** (item 2) | Run, `hN`, `hJ`, Long | PROVED: over in time |
| **`reached_ends`** (item 2) | Run, `0 < δ` | PROVED: over at some time |
| **`over_of_hues`** (item 3) | as `over_or_rare`, and `two` (two colours) | PROVED: over in time |
| **`over_or_rare`** (item 4) | Duo, `8 ≤ n`, Bounds, Rooted, Long, Home, Read, Own, Inside, Down, Aim, Flat | PROVED: over in time, or `Rare` |
| `Rare.three`, `Rare.leaders` (item 4) | `h : Rare`; `.leaders` also Duo, Home | PROVED, one state: at least three colours; the leaders have one colour, and no follower has it |
| **`over_or_inRare`** (item 5) | Duo, `8 ≤ n`, Bounds, Rooted, Long, Home, Read, `h : InFew` | PROVED: over in time, or `InRare` |
| **`over_or_homeRare`** (item 5) | Duo, `8 ≤ n`, Bounds, Rooted, `St : LastStep` at `t`, Home, `off` (the target of a leader is off its base column), Long | PROVED: over in time, or `HomeRare` for one of the two leaders |
| `HomeRare.few` | `h : HomeRare` | PROVED: `HomeFew` holds |
| **`over_of_sinks`** | Duo, Bounds, `S : Sinks` at `t`, Stray | PROVED: over in time |
| **`below_of_flat`** | Past, Open, `8 ≤ n`, Bounds', Exit, `home'` (`l'` home), Inside, Near, Flat, `hi`, `ho`, `pend` (a follower of the half of `l` with its target below its place) | PROVED: `l` is below `l'`, and its target is not above it |
| `Sinks.next` | Event | PROVED: one event |
| `Sinks.lost`, `.turn`, `.leader` | Event; `.lost` also `h : Lost`; `.turn` also `hj`, `hT` (the *Look* of a follower); `.leader` also `hp`, `hl` (the *Look* of a leader) | PROVED: one event |
| `Sinks.drop`, `.calm`, `.at_rest`, `lost_far` | `S : Sinks`; `.drop` also Duo, `z`, `z'` (no leader outside); `.calm` also Duo; `.at_rest` also `h` (the follower rests); `lost_far` only `h : Lost` | PROVED, one state |
| `Drop.look` | `C : Drop`, `H : Hold`, `hp`, `hT` (a *Look* of a leader), `hW` (no wait), `hS` (a good view) | PROVED, one state |
| `Drop.view`, `.blind` | `C : Drop`, `hp`, `hS`; `.blind` has `hi`, `far` (a follower more than `1/4` from its row) for `hS` | PROVED, one state |
| `Drop.still` | `C : Drop`, `6 ≤ n`, `hW`, `hj`, `hT` (a *Look* of a follower), `off` (`l'` off its base column) | PROVED, one state |
| `Drop.stray`, `.reading`, `.room`, `.homes` | `C : Drop`; all but `.reading` also `h'` (`l'` home); `.stray` also `hi`, `far`, `hT`; `.reading` also `hi`, `gi` (another follower than `g`, `g'`), `V : Views` | PROVED, one state |
| `Drop.same`, `.row_low`, `.no_level`, `.home_no`, `.beside`, `.ray`, `.calm` | `C : Drop` (not for `.same`), and for `.same` two gaps `0`; `.row_low` `hk`; `.no_level` `hk`, `h`, `e'`; `.home_no` `hp`, `h`, `hk`, `ho`; `.ray` `hk`, `ho`, `s0`, `s1`, `ex` | PROVED, one state |
| `aim_under`, `falls` | Flow, Floor, `s₀ ≤ w`, `h` (the leader is not above `Y` at `w`); `w ≤ t`, or `w ≤ w' ≤ t` | PROVED: numbers |
| `below_num` | Flow, Floor, `s₀ ≤ u ≤ t`, `base`, `up` (nobody of the half above `Y` at `u`), `spot` (all at `Y`, or the leader below), `hq`, `qν`, `hf`, `pend` | PROVED: numbers |
| `Drop`, `Hold`, `Shown`, `Sinks`, `Rare`, `InRare`, `HomeRare` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.  No run that is never over was found, so the revision is not refuted here.  `Drop.still`, `Drop.view` and `Drop.reading` follow `Haze.still`, `Haze.home_of_snd` (`SevenLastHomeInFlat.lean`) and `Dip.on_row`
(`SevenLastHomeInLess.lean`); they are proved again, as those ask for a follower of another colour near its row.

**Not covered here.**

* **What follows `InRare`**, and which of its cases occur at a first last step.  In full they are, all with the fields of `InFew`:
  * *no foreign colour, `Flat` and `Rare`*, three colours or more, any even `n ≥ 8`.  No run or state with `Rare` is given, so it is not shown that it occurs;
  * *no foreign colour, `Crest`, `n = 8`*, with one of: far old targets (`FarAims`); one colour in the half of `l`; `HighAim` for `l`; `TooHigh`.  Nothing is new here for these four;
  * *a foreign colour is read* (`Foreign`), and `Kept`, with `n = 8`, or `Flat`, or this colour read in the half of `l'` (`ForeignIn`).  Nothing is new here.
* **The target of `l'` outside** (`OutRest`): not treated, and kept in `HomeRare` as it is.
* **A leader off its base column at `t`**, but for `l` in `below_of_flat`; case C; **`n = 6`**; odd teams; case A2.1.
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

namespace SevenLastHomeInFew

/-! ## 1. One half in numbers: the leader falls after the last look of the other one -/

section numbers

open SevenLastHomeInside (Cal Flow)
open SevenLastHomeInside.Flow (way_ge way_le)

variable {N : ℕ} {H I : Finset (Fin N)} {A d ρ κ : Fin N → ℝ} {rnk : Fin N → ℕ} {M : ℕ} {C S : Fin N → ℕ → ℝ} {ν f q : Fin N} {y z : ℕ → Fin N → ℝ} {P v P' v' : ℕ → ℝ} {s₀ t u w w' : ℕ} {Y : ℝ}

/-- **A leader that is not above `Y` has its target not above its place**, if at `t` no follower of its half is down at its row under `Y`, by `1`.  It could only go up along a ray whose follower is on its row, and this reading would be `1` or more above `Y`. -/
theorem aim_under (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (fl : ∀ g ∈ H, Y + 1 - ρ g ≤ y t g) (h0 : s₀ ≤ w) (h1 : w ≤ t) (h : v w ≤ Y) : v' w ≤ v w := by
  rcases F.leg h0 h1 with ⟨⟨-, a1⟩, -⟩ | ⟨w₀, u1, u2, -, mv, way⟩
  · exact a1.le
  obtain ⟨γ, g0, g1, -, a4, -⟩ := way w u2.le le_rfl
  rcases mv with ⟨-, e⟩ | ⟨X, g, hg, s, s', t0, t1, t0', t1', ⟨-, b1⟩, ⟨-, b2⟩, -, -, dir⟩ | ⟨e, -⟩ | ⟨-, e, -⟩
  · rw [e, sub_self, mul_zero, add_zero] at a4; linarith
  · obtain ⟨-, d0, -, -⟩ := F.sg.nums hg
    rcases dir with ⟨ss, -⟩ | ⟨ss, yg⟩
    · have : v' w ≤ v w₀ := by rw [b1, b2]; nlinarith
      rw [a4]; exact way_le g1 this
    · exfalso
      have h2 := fl g hg
      have h3 := F.anti hg u1 u2.le h1
      have h4 := F.anti hg h0 h1 le_rfl
      have h5 := (F.ray_near hg (X := X) t0 t1).2
      rw [← b1] at h5
      have h6 : v w₀ ≤ v' w := by rw [b1, b2]; nlinarith
      have h7 : v w₀ ≤ v w := by rw [a4]; nlinarith [mul_nonneg g0 (sub_nonneg.2 h6)]
      linarith
  · rw [e, sub_self, mul_zero, add_zero] at a4; linarith
  · rw [a4]; exact way_le g1 e

/-- From a time at which it is not above `Y` the leader only falls. -/
theorem falls (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (fl : ∀ g ∈ H, Y + 1 - ρ g ≤ y t g) (h0 : s₀ ≤ w) (h : v w ≤ Y) (h1 : w ≤ w') : w' ≤ t → v w' ≤ v w := by
  induction w', h1 using Nat.le_induction with
  | base => exact fun _ => le_rfl
  | succ x h1 ih =>
    intro h2
    have h3 := ih (by omega)
    rcases F.lead x (by omega) (by omega) with ⟨-, β, b0, -, -, e⟩ | ⟨⟨-, e⟩, -⟩
    · rw [e]; exact (way_ge b0 (aim_under F fl (by omega) (by omega) (h3.trans h))).trans h3
    · rw [e]; exact h3

/-- **The leader of a follower that is still under way is below `Y` at `t`**: at some time after `u` it was at a signal point, or it is there at `u`. -/
theorem below_num (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (fl : ∀ g ∈ H, Y + 1 - ρ g ≤ y t g) (h0 : s₀ ≤ u) (h1 : u ≤ t) (base : v u ≤ Y) (up : ∀ g ∈ H, y u g ≤ Y)
    (spot : (∀ g ∈ H, y u g = Y) ∨ v u < Y) (hq : q ∈ H) (qν : q ≠ ν) (hf : f ∈ H) (pend : z t f < y t f) : v t < Y := by
  have fall : ∀ {w'}, u ≤ w' → w' ≤ t → v w' ≤ v u := fun h => falls F fl h0 base h
  obtain ⟨x, x1, x2, ⟨X₀, k, k1, k2, -, e2, oth, -, -, -⟩, still⟩ := F.last hf (h0.trans h1) le_rfl pend
  rcases Nat.lt_or_ge x u with xu | xu
  · rcases spot with all | h
    · refine lt_of_le_of_ne ((fall h1 le_rfl).trans base) fun hc => ?_
      have vu : v u = Y := le_antisymm base (by rw [← hc]; exact fall h1 le_rfl)
      have h2 := F.all_rest hq qν h0 h1 (fun g hg => (all g hg).trans vu.symm) hf
      have h3 := F.anti hf h0 h1 le_rfl
      rw [still u xu h1] at h2
      linarith
    · exact (fall h1 le_rfl).trans_lt h
  · have h2 := (fall xu x2.le).trans base
    refine (falls F fl x1 h2 x2.le le_rfl).trans_lt (lt_of_le_of_ne h2 fun hc => ?_)
    obtain ⟨-, s0, -⟩ := F.sg.pos f hf k k1 k2
    have s1 := F.sg.third hf k1 k2
    obtain ⟨j, hj, jf⟩ : ∃ j ∈ H, j ≠ f := by
      by_cases h : q = f
      · exact ⟨ν, F.mem, fun h' => qν (h.trans h'.symm)⟩
      · exact ⟨q, hq, h⟩
    have h3 := (F.anti hj h0 xu x2.le).trans (up j hj)
    have h4 := (fl j hj).trans (F.anti hj x1 x2.le le_rfl)
    rcases oth j hj jf with h | h <;> linarith

end numbers

/-! ## 2. The places with `l` at home and below two free followers -/

open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenMixed (Turn Snd Duo)
open SevenSeenInside (seenBy)
open SevenSeenOver (lev_gap)
open SevenSeenService (halfOf mem_half below)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of ne_of)
open SevenLooseInner (LastStep)
open SevenLastOutsideOld (RestRooted)
open SevenRowGroups (offs_base)
open SevenReturns (offs_mix offs_inj)
open SevenLastFalls (Views rk_close)
open SevenLastHomeOld (not_out in_of_snd)
open SevenLastHomeWide (height)
open SevenLastHomeStrip (Free Reads)
open SevenLastHomeJoin (OnRow Foreign FarAims HighAim)
open SevenLastHomeRest (Room Lean OutRest Crest Flat TooHigh)
open SevenLastHomeInRest (Band Held Sunk strayEpochs far_row ForeignIn Kept Past)
open SevenLastHomeInLess (flatEpochs crestEpochs)
open SevenLastHomeInCrest (InFlat)
open SevenLastHomeInFlat (Lost Few InFew HomeFew)

section static

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b b' β ρ X Ξ Z : ℝ} {l l' g g' i j k p : Fin n} {a : Fin m} {z : ℝ × ℝ}

/-- **The places**, no leader outside: two free followers `g`, `g'` exactly on their rows under `X`; `l` on its base column and below both (`low`); `l'` at `X - 5/6` or lower.  Nothing is asked of the other followers. -/
structure Drop (x : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (e : Fin n ≃ Fin n) (b b' : ℝ) (l l' g g' : Fin n) (X : ℝ) : Prop where
  tm : Team x col e
  even : ¬ Odd n
  lead : Leads x b l
  lead' : Leads x b' l'
  ne : b ≠ b'
  two : ∀ β p, Leads x β p → (β = b ∧ p = l) ∨ (β = b' ∧ p = l')
  inn : ∀ β p, Leads x β p → ¬ Outside β (x p).1
  gg : g ≠ g'
  free : ∀ k, k = g ∨ k = g' → Free x col b b' l l' k ∧ gap col x X k = 0
  home : (x l).1 = b
  low : ∀ k, k = g ∨ k = g' → (x l).2 < (x k).2
  sunk : (x l').2 ≤ X - 5 / 6

/-- **Why no good final view raises a leader**: each leader colour occurs among the followers; or some follower of the half of `l` is below its row under `X`. -/
def Hold (x : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (b X : ℝ) : Prop :=
  (∀ j, ∃ k, Inner n (x k).1 ∧ col k = col j) ∨ ∃ i, Inner n (x i).1 ∧ Own b (x i).1 ∧ gap col x X i < 0

namespace Drop

/-- A row that is hit exactly gives the reading. -/
theorem same (h : gap col x X k = 0) (h' : gap col x Ξ k = 0) : Ξ = X := by
  rw [SevenLastHomeFew.gap_shift (X := X)] at h'; linarith

theorem row_low (C : Drop x col e b b' l l' g g' X) (hk : k = g ∨ k = g') : (x k).2 ≤ X - 3 / 2 := by
  have h := (C.free k hk).2
  have := rowOf_le col X k
  unfold gap at h; linarith

/-- **`l` is not at the reading**, if one of `g`, `g'` is there or on its row. -/
theorem no_level (C : Drop x col e b b' l l' g g' X) (hk : k = g ∨ k = g') (h : (x k).2 = Ξ ∨ (x k).2 = rowOf col Ξ k) (e' : (x l).2 = Ξ) : False := by
  have h1 := C.low k hk
  rcases h with h | h
  · linarith
  · have h2 := same (C.free k hk).2 (sub_eq_zero.2 h)
    have h3 := C.row_low hk
    linarith

/-- A leader on its base column calls nobody. -/
theorem home_no (C : Drop x col e b b' l l' g g' X) (hp : Leads x β p) (h : (x p).1 = β) (hk : Foll n (x k).1) (ho : Own β (x k).1) : x p ≠ signalFor col x β Ξ k := fun e' =>
  SevenMixed.sig_off hp.1 (C.tm.onCol hk) ho hk (rk_pos (mem_palette col k)) (rk_le _ _) ((congrArg Prod.fst e').symm.trans h)

theorem beside (C : Drop x col e b b' l l' g g' X) (j : Fin n) : ∃ v, (v = g ∨ v = g') ∧ v ≠ j := by
  by_cases h : g = j
  · exact ⟨g', .inr rfl, fun h' => C.gg (h.trans h'.symm)⟩
  · exact ⟨g, .inl rfl, h⟩

/-- `l` on a ray is at the reading. -/
theorem ray (C : Drop x col e b b' l l' g g' X) (hk : Foll n (x k).1) (ho : Own b (x k).1) {s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) (ex : x l = onWay b Ξ (signalFor col x b Ξ k) s) : (x l).2 = Ξ := by
  rw [Service.onWay_col C.tm C.lead.1 hk ho s0 s1 (by rw [← ex]; exact C.home)] at ex
  exact congrArg Prod.snd ex

/-- There is no homecoming: `l` would be at the height of the followers or higher. -/
theorem calm (C : Drop x col e b b' l l' g g' X) : ¬ ∃ H, HomeX x H := fun ⟨H, h1, h2, _⟩ => by
  have h3 := h1 g (C.free g (.inl rfl)).1.1
  obtain ⟨⟨h4, -⟩, h5⟩ := h2 b l C.lead
  linarith [C.low g (.inl rfl)]

/-- **While `l'` is strictly inside no follower gets a new target.** -/
theorem still (C : Drop x col e b b' l l' g g' X) (n6 : 6 ≤ n) (hW : ¬ ∃ H, WaitX x H) (hj : Inner n (x j).1) (hT : Turn col x j ρ z) (off : (x l').1 ≠ b') : z = x j := by
  by_contra hz
  obtain ⟨β, p, Ξ, k, R, -, -⟩ := SevenLateSignals.gate_both C.tm n6 C.even hW C.calm hj.foll hT hz ⟨b', l', C.lead', off⟩
  have hp : (x p).1 ≠ β := fun h => SevenMixed.sig_off R.lead.1 (C.tm.onCol hj.foll) R.own hj.foll R.k1 R.k2 ((congrArg Prod.fst R.point).symm.trans h)
  obtain ⟨rfl, rfl⟩ := (C.two β p R.lead).resolve_left fun ⟨h1, h2⟩ => hp (by rw [h1, h2]; exact C.home)
  obtain ⟨v, hv, vj⟩ := C.beside j
  have iv := (C.free v hv).1.1
  rcases R.leads b l C.lead C.ne with ⟨f, hf, ho, s, s0, s1, ex⟩ | ⟨-, all⟩
  · refine C.no_level hv ((R.other v iv.foll vj).resolve_right fun ⟨_, _, ρ', p', hp', ho', hne, h⟩ => ?_) (C.ray hf ho s0 s1 ex)
    obtain ⟨rfl, rfl⟩ := (C.two ρ' p' hp').resolve_right fun h => hne h.1
    exact C.home_no hp' C.home iv.foll ho' h
  · have h1 := same (C.free v hv).2 (sub_eq_zero.2 (all v iv.foll vj))
    obtain ⟨σ, A, D, -, -, hD, hN, -, F⟩ := sig_form R.lead.1 (C.tm.onCol hj.foll) R.own hj.foll R.k1 R.k2
    have p2 : (x p).2 = Ξ - D := by have := R.point; rw [F Ξ] at this; exact congrArg Prod.snd this
    have hD' : D ≤ 1 / 3 := by nlinarith [sq_nonneg A]
    linarith [C.sunk]

/-- **A good view of a leader is one of a final phase under `X`**, and `l'` is on its base column: in a service `l` would be at the reading. -/
theorem view (C : Drop x col e b b' l l' g g' X) (hp : Leads x β p) (hS : Snd col x p) : (x l').1 = b' ∧ ∃ c ∈ palette col, InFinal n (palette col) (seenBy col x p c) X := by
  obtain ⟨c, hcK, -, Ξ, hI | hF⟩ := hS
  · exfalso
    obtain ⟨S, -⟩ := SevenSeenService.serve_of C.tm hp hI
    obtain ⟨f', hf'⟩ := SevenLastHomeInRest.signal_once (col := col) C.tm C.lead'.1 (x l') Ξ
    obtain ⟨v, hv, vf⟩ := C.beside f'
    have iv := (C.free v hv).1.1
    obtain ⟨f, hf, ho, s, -, s0, s1, -, -, ex, -⟩ := S.lead b l C.lead
    refine C.no_level hv ?_ (C.ray hf ho s0 s1 ex)
    rcases (S.foll v iv.foll).2 with ⟨-, h⟩ | ⟨-, -, -, ρ', p', hp', ho', h, -⟩
    · exact h
    · exfalso
      rcases C.two ρ' p' hp' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact C.home_no hp' C.home iv.foll ho' h
      · exact vf (hf' v iv.foll ho' h)
  · have no : ∀ {f β p}, Free x col b b' l l' f → Leads x β p → ¬ SevenLastHomeWide.Nearest x col β p f := fun {f β p} hf hp => by
      rcases C.two β p hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [hf.2.1, hf.2.2]
    have call : ∀ f, Free x col b b' l l' f → gap col x Ξ f ≠ 0 → c = col f ∧ ∀ k, Inner n (x k).1 → col k = col f → |(x f).1 - β| ≤ |(x k).1 - β| := fun f hf h0 => by
      have hl := lev_gap (col := col) (x := x) (i := f) (Ξ := Ξ)
      obtain ⟨β', q, hq, hcq, hcl, -⟩ := SevenSeenInside.final_off hF hf.1 (ne_of C.tm hf.1.foll hp) fun h' => h0 (by linarith)
      by_cases hqp : q = p
      · subst hqp
        rw [ite_eq_left rfl] at hcq
        obtain rfl := C.tm.lead_base hq hp
        exact ⟨hcq, fun k hk hc => hcl k (ne_of C.tm hk.foll hp) hk hc⟩
      · rw [ite_eq_right hqp] at hcq
        exact absurd ⟨hcq.symm, fun k hk hc => hcl k (ne_of C.tm hk.foll hp) hk (hc.trans hcq)⟩ (no hf hq)
    obtain ⟨f, hf, h0⟩ : ∃ f, (f = g ∨ f = g') ∧ gap col x Ξ f = 0 := by
      have hg := (C.free g (.inl rfl)).1
      have hg' := (C.free g' (.inr rfl)).1
      by_contra hn
      push Not at hn
      obtain ⟨c1, k1⟩ := call g hg (hn g (.inl rfl))
      obtain ⟨c2, k2⟩ := call g' hg' (hn g' (.inr rfl))
      exact C.gg (C.tm.foll_inj hg.1.foll hg'.1.foll (dist_one C.even hp.1 (C.tm.onCol hg.1.foll) (C.tm.onCol hg'.1.foll) (le_antisymm (k1 g' hg'.1 (c2.symm.trans c1)) (k2 g hg.1 (c1.symm.trans c2)))))
    obtain rfl := same (C.free f hf).2 h0
    refine ⟨?_, c, hcK, hF⟩
    by_contra off
    have low := C.sunk
    have m' : (x l', if l' = p then c else col l') ∈ seenBy col x p c := Finset.mem_image_of_mem _ (Finset.mem_univ l')
    rcases hF.2 b' C.lead'.1 _ m' C.lead'.2 with ⟨-, h, -⟩ | h | ⟨h, -⟩ | ⟨-, h | ⟨-, h, -⟩⟩
    · exact off h
    · exact off (congrArg Prod.fst h)
    · exact off h
    · have h : Ξ - 1 / 3 ≤ (x l').2 := SevenLastMono.service_high h
      linarith
    · exact off h

/-- **With a follower more than `1/4` from its row under `X` no leader has a good view.** -/
theorem blind (C : Drop x col e b b' l l' g g' X) (hp : Leads x β p) (hi : Inner n (x i).1) (far : ¬ |gap col x X i| ≤ 1 / 4) : ¬ Snd col x p := fun hS => by
  obtain ⟨-, c, -, hF⟩ := C.view hp hS
  have h := SevenSeenInside.final_near hF hi (ne_of C.tm hi.foll hp)
  rw [lev_gap] at h
  exact far h

theorem homes (C : Drop x col e b b' l l' g g' X) (h' : (x l').1 = b') : ∀ β p, Leads x β p → (x p).1 = β := fun β p hp => by
  rcases C.two β p hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [C.home, h']

/-- **A *Look* of a leader with a good view leaves it on its base column, and does not raise it**, if `Hold`. -/
theorem look (C : Drop x col e b b' l l' g g' X) (H : Hold x col b X) (hp : Leads x β p) (hT : Turn col x p ρ z) (hW : ¬ ∃ H, WaitX x H) (hS : Snd col x p) : z.1 = β ∧ z.2 ≤ (x p).2 := by
  obtain ⟨h', c, hcK, hF⟩ := C.view hp hS
  have hx := C.homes h' β p hp
  -- below the reading by more than `1/3`
  have deep : (x p).2 < X - 1 / 3 := by
    rcases C.two β p hp with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · linarith [C.low g (.inl rfl), C.row_low (.inl rfl)]
    · linarith [C.sunk]
  have top : ∀ {c' : Fin m}, ((x p, c') : (ℝ × ℝ) × Fin m).1 ≠ (β, X) := fun {c'} h => by
    have : (x p).2 = X := congrArg Prod.snd h
    linarith
  have mp : (x p, c) ∈ seenBy col x p c := Finset.mem_image.2 ⟨p, Finset.mem_univ p, by simp⟩
  have own1 : ∀ {k β₀}, Inner n (x k).1 → Base n β₀ → (Own β₀ (x k).1 ↔ Own β (x k).1) → β₀ = β := fun {k β₀} hk h0 h => by
    by_contra hne
    have ho := SevenLastHomeFew.own_or (SevenLastHomeWide.bases C.even hp.1 h0 (Ne.symm hne)) (x k).1
    have ho' : Own β (x k).1 ∧ Own β₀ (x k).1 := by
      rcases ho with ho | ho
      exacts [⟨ho, h.2 ho⟩, ⟨h.1 ho, ho⟩]
    exact hne (own_unique h0 hp.1 (C.tm.onCol hk.foll) ho'.2 ho'.1)
  -- who is off its row, on the side of `β`, has the colour that `p` takes for its own
  have calls : ∀ {k}, Inner n (x k).1 → (gap col x X k < 0 ∧ Own β (x k).1) ∨ (0 < gap col x X k ∧ ¬ Own β (x k).1) → c = col k := fun {k} hk h => by
    have hl := lev_gap (col := col) (x := x) (i := k) (Ξ := X)
    obtain ⟨β₀, q, hq, hcq, -, dir⟩ := SevenSeenInside.final_off hF hk (ne_of C.tm hk.foll hp) fun h' => by
      rcases h with h | h
      · linarith [h.1]
      · linarith [h.1]
    have e0 : β₀ = β := own1 hk hq.1 (by
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases dir with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact ⟨fun _ => h2, fun _ => h4⟩
      · linarith
      · linarith
      · exact ⟨fun h => absurd h h4, fun h => absurd h h2⟩)
    subst e0
    have : q = p := by
      rcases C.two β₀ q hq with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> rcases C.two β₀ p hp with ⟨h2, rfl⟩ | ⟨h2, rfl⟩
      · rfl
      · exact absurd (h1.symm.trans h2) C.ne
      · exact absurd (h2.symm.trans h1) C.ne
      · rfl
    rw [ite_eq_left this] at hcq
    exact hcq
  have offR : ∀ {k}, Inner n (x k).1 → (∀ q ∈ seenBy col x p c, Foll n q.1.1 → Right (palette col) X q) → gap col x X k = 0 := fun {k} hk h =>
    sub_eq_zero.2 (h _ (SevenSeenInside.mem_seenBy (ne_of C.tm hk.foll hp)) hk.foll)
  -- not all followers are on their rows, or the colour `c` occurs among them
  have hue : (∀ q ∈ seenBy col x p c, Foll n q.1.1 → Right (palette col) X q) → (∀ q ∈ seenBy col x p c, Foll n q.1.1 → q.2 ≠ c) → False := fun h1 h2 => by
    rcases H with H | ⟨i, hi, -, h0⟩
    · obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hcK
      obtain ⟨k, hk, hc⟩ := H j
      exact h2 _ (SevenSeenInside.mem_seenBy (ne_of C.tm hk.foll hp)) hk.foll (hc.trans hj)
    · rw [offR hi h1] at h0; exact lt_irrefl _ h0
  -- the colour of the other leader occurs among the followers
  have other : ∀ β₁ p₁, Leads x β₁ p₁ → β₁ ≠ β → ∃ k, Foll n (x k).1 ∧ col k = col p₁ := fun β₁ p₁ hp₁ hne => by
    rcases H with H | ⟨i, hi, ho, h0⟩
    · obtain ⟨k, hk, hc⟩ := H p₁
      exact ⟨k, hk.foll, hc⟩
    have ip := ne_of C.tm hi.foll hp
    have hl := lev_gap (col := col) (x := x) (i := i) (Ξ := X)
    have p₁p : p₁ ≠ p := fun h => hne (C.tm.lead_base (h ▸ hp₁) hp)
    rcases C.two β p hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨-, hoff⟩ := hF.1 _ (SevenSeenInside.mem_seenBy ip) hi.foll
      obtain ⟨-, -, turn⟩ := hoff (by rw [SevenSeenInside.off_lev]; linarith)
      obtain ⟨rfl, rfl⟩ := (C.two β₁ p₁ hp₁).resolve_left fun h => hne h.1
      obtain ⟨-, t1, t2⟩ := turn _ hp₁.1 _ (SevenSeenInside.mem_seenBy p₁p) hp₁.2
      have placed : Placed n (palette col) (seenBy col x p c) β₁ X (x p₁, col p₁) → ∃ k, Foll n (x k).1 ∧ col k = col p₁ := fun ⟨⟨q, hq, hqf, hqc⟩, _⟩ => by
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hq
        have : k ≠ p := ne_of C.tm hqf hp
        rw [show (if k = p then c else col k) = col k from ite_eq_right this] at hqc
        exact ⟨k, hqf, hqc⟩
      rcases lt_trichotomy (col p₁) (col i) with h | h | h
      · exact placed (t1 h)
      · exact ⟨i, hi.foll, h.symm⟩
      · rcases t2 h with h | h
        · exact placed h
        · have : (x p₁).2 = X := congrArg Prod.snd h
          linarith [C.sunk]
    · obtain ⟨rfl, rfl⟩ := (C.two β₁ p₁ hp₁).resolve_right fun h => hne h.1
      obtain ⟨β₀, q, hq, hcq, -, dir⟩ := SevenSeenInside.final_off hF hi ip fun h' => by linarith
      have o0 : Own β₀ (x i).1 := by
        rcases dir with h | h
        · exact h.2
        · linarith [h.1]
      obtain rfl := own_unique hq.1 hp₁.1 (C.tm.onCol hi.foll) o0 ho
      have : q = p₁ := by
        rcases C.two _ q hq with h | h
        · exact h.2
        · exact absurd h.1 hne
      subst this
      rw [ite_eq_right p₁p] at hcq
      exact ⟨i, hi.foll, hcq.symm⟩
  obtain ⟨f₀, hf₀, e0⟩ : ∃ f, Foll n (x f).1 ∧ gap col x X f = 0 := ⟨g, (C.free g (.inl rfl)).1.1.foll, (C.free g (.inl rfl)).2⟩
  obtain ⟨zt, γ, g0, g1, ez, -, h⟩ := SevenSeenOver.lead_go C.tm C.even hp hT C.calm hW C.inn hcK hF ⟨f₀, hf₀, e0⟩
  have lp := hF.2 β hp.1 _ mp hp.2
  have key : zt.1 = β ∧ zt.2 ≤ (x p).2 := by
    rcases h with ⟨h | ⟨β₁, p₁, hp₁, hne, h⟩, -⟩ | ⟨-, h1, ⟨k, hk, hK, h2⟩ | ⟨no, ⟨h2, -⟩ | ⟨h2, h3⟩⟩⟩
    · exact absurd hx h
    · obtain ⟨k, hk, hc⟩ := other β₁ p₁ hp₁ hne
      exact absurd hc (h k hk)
    · have ik := inner_of C.tm hk
      have hc : c = col k := calls ik (hK.imp (fun h => ⟨by rw [h.2]; norm_num, h.1⟩) fun h => ⟨by rw [h.2]; norm_num, h.1⟩)
      refine ⟨h1, ?_⟩
      rw [h2]
      show row X (rk (palette col) (col k)) ≤ _
      rw [← hc]
      rcases lp with ⟨-, -, h⟩ | h | ⟨-, h, -⟩ | ⟨h, -⟩
      · exact h.ge
      · exact absurd h top
      · exact h
      · have := offR ik h
        rcases hK with h | h <;> rw [this] at h <;> norm_num at h
    · rw [h2]; exact ⟨hx, le_rfl⟩
    · exfalso
      rcases lp with ⟨-, -, h⟩ | h | ⟨-, -, -, q, hq, hqf, -, ⟨-, -, h⟩, h4⟩ | ⟨h, h4 | ⟨h4, -⟩⟩
      · exact h3 _ (rk_pos hcK) (rk_le _ _) h
      · exact top h
      · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hq
        have kp : k ≠ p := ne_of C.tm hqf hp
        have ek : off (palette col) X (x k, if k = p then c else col k) = gap col x X k := by rw [ite_eq_right kp]; rfl
        rw [ek] at h h4
        refine no ⟨k, hqf, ?_⟩
        rcases h with ⟨h5, h6⟩ | ⟨h5, h6⟩
        · rw [abs_of_neg h5] at h4; exact .inl ⟨h6, by linarith⟩
        · rw [abs_of_pos h5] at h4; exact .inr ⟨h6, h4⟩
      · have h : X - 1 / 3 ≤ (x p).2 := SevenLastMono.service_high h4
        linarith
      · exact hue h h4
  rw [ez]
  refine ⟨?_, ?_⟩
  · show (x p).1 + γ * (zt.1 - (x p).1) = β
    rw [key.1, hx]; ring
  · show (x p).2 + γ * (zt.2 - (x p).2) ≤ _
    nlinarith [mul_nonneg g0 (sub_nonneg.2 key.2)]

/-- With both leaders on their base columns the places are those of `Room`. -/
theorem room (C : Drop x col e b b' l l' g g' X) (h' : (x l').1 = b') : Room x col e b b' l l' g g' X 0 :=
  ⟨C.tm, C.even, C.lead, C.lead', C.two, C.inn, C.home, h', by norm_num, C.gg, fun k hk => ⟨(C.free k hk).1, by rw [(C.free k hk).2, neg_zero], (C.free k hk).2.le⟩⟩

/-- **In the view of a follower beside `g` and `g'` one of these two is on its row**, so the reading is `X`.  As `SevenLastHomeInLess.Dip.on_row`, which asks for two colours near their rows. -/
theorem reading (C : Drop x col e b b' l l' g g' X) (hi : Inner n (x i).1) (gi : ∀ k, k = g ∨ k = g' → k ≠ i) (V : Views col x i a Z) : Z = X := by
  suffices h : ∃ f, (f = g ∨ f = g') ∧ gap col x Z f = 0 by
    obtain ⟨f, hf, h⟩ := h
    exact same (C.free f hf).2 h
  by_contra hn
  push Not at hn
  have off : ∀ f, f = g ∨ f = g' → ∃ β p, Leads x β p ∧ (∀ k, k ≠ i → Inner n (x k).1 → col k = col f → |(x f).1 - β| ≤ |(x k).1 - β|) ∧ col i = col f ∧ |(x i).1 - β| < |(x f).1 - β| := fun f hf => by
    obtain ⟨β, p, hp, hc, -, H, -⟩ := (V.others f (gi f hf) (C.free f hf).1.1.foll).2 (hn f hf)
    have no : ¬ SevenLastHomeWide.Nearest x col β p f := by
      rcases C.two β p hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [(C.free f hf).1.2.1, (C.free f hf).1.2.2]
    have h : ¬ (col i = col f → |(x f).1 - β| ≤ |(x i).1 - β|) := fun hle => no ⟨hc.symm, fun k hk hkc => by
      by_cases hki : k = i
      · rw [hki]; exact hle (by rw [← hki, hkc, hc])
      · exact H k hki hk.foll (hkc.trans hc)⟩
    push Not at h
    exact ⟨β, p, hp, fun k hk h1 h2 => H k hk h1.foll h2, h.1, h.2⟩
  obtain ⟨β₁, p₁, hp₁, H₁, c₁, k₁⟩ := off g (.inl rfl)
  obtain ⟨β₂, p₂, hp₂, H₂, c₂, k₂⟩ := off g' (.inr rfl)
  have mg := (C.free g (.inl rfl)).1.1
  have mg' := (C.free g' (.inr rfl)).1.1
  have cc : col g' = col g := c₂.symm.trans c₁
  have h1 := H₁ g' (gi g' (.inr rfl)) mg' cc
  have h2 := H₂ g (gi g (.inl rfl)) mg cc.symm
  by_cases hβ : β₁ = β₂
  · subst hβ
    exact C.gg (C.tm.foll_inj mg.foll mg'.foll (dist_one C.even hp₁.1 (C.tm.onCol mg.foll) (C.tm.onCol mg'.foll) (le_antisymm h1 h2)))
  · have bb := SevenLastHomeWide.bases C.even hp₁.1 hp₂.1 hβ
    have sum : ∀ k, Inner n (x k).1 → |(x k).1 - β₁| + |(x k).1 - β₂| = 2 * half n := fun k hk => by
      obtain ⟨u1, u2⟩ := abs_le.1 (onCol_abs (C.tm.onCol hk.foll))
      rcases (base_even C.even).1 hp₂.1 with h | h
      · have h' : β₁ = -half n := by linarith
        rw [h, h', abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]; ring
      · have h' : β₁ = half n := by linarith
        rw [h, h', abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]; ring
    linarith [sum i hi, sum g mg]

/-- **A *Look* of a follower `i` more than `1/4` from its row**, both leaders on their base columns: it stays, or it takes a foreign colour, and its place and its target are in the band of this colour. -/
theorem stray (C : Drop x col e b b' l l' g g' X) (h' : (x l').1 = b') (hi : Inner n (x i).1) (far : ¬ |gap col x X i| ≤ 1 / 4) (hT : Turn col x i ρ z) :
    z = x i ∨ ∃ a ∈ palette col, a ≠ col i ∧ Band col X 0 a (x i).2 ∧ Band col X 0 a z.2 := by
  have gi : ∀ k, k = g ∨ k = g' → k ≠ i := by
    rintro k hk rfl
    exact far (by rw [(C.free k hk).2, abs_zero]; norm_num)
  rcases SevenLastFalls.look_read C.tm C.even hi.foll hT (C.homes h') with h | ⟨a, Z, V, γ, s, b0, b1, ez, hs, -⟩
  · exact .inl h
  obtain rfl := C.reading hi gi V
  have h1 := abs_le.1 V.own.1
  have h2 := abs_le.1 hs
  refine .inr ⟨a, V.mem, fun h => far ?_, ⟨by linarith, h1.2⟩, ?_⟩
  · have h3 := V.own.1
    rw [h] at h3; exact h3
  · have key : z.2 - row Z (rk (palette col) a) = (1 - γ) * ((x i).2 - row Z (rk (palette col) a)) + γ * s := by rw [ez]; ring
    unfold Band
    rw [key]
    have c0 := sub_nonneg.2 b1
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left h1.1 c0, mul_le_mul_of_nonneg_left h2.1 b0]
    · nlinarith [mul_le_mul_of_nonneg_left h1.2 c0, mul_le_mul_of_nonneg_left h2.2 b0]

end Drop

end static

/-! ## 3. The state in the run, and over in time -/

section time

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' b₀ : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g g' i j : Fin w.1.n} {a : Fin w.1.m} {s s₀ t T N J : ℕ} {H X : ℝ}

/-- Each colour of the team occurs among the followers. -/
def Shown (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (t : ℕ) : Prop := ∀ j, ∃ k, Inner w.1.n (plc r α c t k).1 ∧ w.1.col k = w.1.col j

/-- **The state**, places and targets: `g`, `g'` free and exactly on their rows under `X` (`pair`); the follower `i` of the half of `l` has a far target, and it is below its row already, or each colour is `Shown`; or it is `Lost` (`way`); `l` is `Held` and below
`g` and `g'` (`low`); `l'` is `Sunk`.  Nothing is asked of the other followers. -/
structure Sinks (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' g g' i : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop where
  gg : g ≠ g'
  pair : ∀ k, k = g ∨ k = g' → Free (plc r α c t) w.1.col b b' l l' k ∧ gap w.1.col (plc r α c t) X k = 0 ∧ gap w.1.col (tgt r α c t) X k = 0
  foll : Inner w.1.n (plc r α c t i).1 ∧ Own b (plc r α c t i).1
  way : (gap w.1.col (tgt r α c t) X i < -(1 / 4) ∧ (gap w.1.col (plc r α c t) X i < 0 ∨ Shown r α c t)) ∨ Lost r α c X 0 i t
  low : Held r α c b l t ∧ ∀ k, k = g ∨ k = g' → (plc r α c t l).2 < (plc r α c t k).2 ∧ (tgt r α c t l).2 < (plc r α c t k).2
  sunk : Sunk r α c X l' t

/-- A lost follower is more than `1/4` from its row. -/
theorem lost_far (h : Lost r α c X 0 i t) : ¬ |gap w.1.col (plc r α c t) X i| ≤ 1 / 4 := by
  rcases h with ⟨h, -⟩ | ⟨a, mem, ne, h, -⟩
  · exact fun h' => by linarith [(abs_le.1 h').1]
  · exact far_row (by norm_num) mem ne h (by linarith) le_rfl

namespace Sinks

theorem drop (S : Sinks r α c b b' l l' g g' i X t) (D : Duo r α c e b b' l l') (z : offs b (plc r α c t l).1 ≤ 0) (z' : offs b' (plc r α c t l').1 ≤ 0) : Drop (plc r α c t) w.1.col e b b' l l' g g' X := by
  refine ⟨SevenLastMono.team_in D z z', D.even, D.lead t, D.lead' t, D.ne, fun β p hp => D.third hp, fun β p hp => ?_, S.gg, fun k hk => ⟨(S.pair k hk).1, (S.pair k hk).2.1⟩,
    offs_inj D.b0 ((le_antisymm z S.low.1.1).trans (offs_base D.b0).symm), fun k hk => (S.low.2 k hk).1, S.sunk.1⟩
  rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [not_out D.b0 z, not_out D.b0' z']

theorem calm (S : Sinks r α c b b' l l' g g' i X t) (D : Duo r α c e b b' l l') : ¬ ∃ H, HomeX (plc r α c t) H := fun ⟨H, h1, h2, _⟩ => by
  have h3 := h1 g (S.pair g (.inl rfl)).1.1
  obtain ⟨⟨h4, -⟩, h5⟩ := h2 b l (D.lead t)
  linarith [(S.low.2 g (.inl rfl)).1]

/-- A follower that looks stays, or both leaders are on their base columns. -/
theorem turn (S : Sinks r α c b b' l l' g g' i X t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hj : Inner w.1.n (plc r α c t j).1) (hT : Turn w.1.col (plc r α c t) j (δ / α) (tgt r α c (t + 1) j)) :
    tgt r α c (t + 1) j = plc r α c t j ∨ ((plc r α c t l').1 = b' ∧ Drop (plc r α c t) w.1.col e b b' l l' g g' X) := by
  have D := O.duo
  rcases lt_or_ge 0 (offs b (plc r α c t l).1) with z | z
  · exact .inl (SevenLastInsideOld.out_still O ht hj hT (D.lead t) z)
  rcases lt_or_ge 0 (offs b' (plc r α c t l').1) with z' | z'
  · exact .inl (SevenLastInsideOld.out_still O ht hj hT (D.lead' t) z')
  have C := S.drop D z z'
  have n6 : 6 ≤ w.1.n := by
    have h5 := D.n5
    have : w.1.n ≠ 5 := fun h => D.even (by rw [h]; decide)
    omega
  by_cases h' : (plc r α c t l').1 = b'
  · exact .inr ⟨h', C⟩
  · exact .inl (C.still n6 (O.no_wait ht) hj hT h')

/-- **A lost follower stays lost.** -/
theorem lost (S : Sinks r α c b b' l l' g g' i X t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (h : Lost r α c X 0 i t) : Lost r α c X 0 i (t + 1) := by
  have D := O.duo
  rcases D.one t i with ⟨β, b0, b1, e1, e2⟩ | ⟨-, -, e1, hT⟩
  · unfold Lost gap Band at h ⊢
    rw [e1, e2]
    have conv : ∀ y lo : ℝ, ((plc r α c t i).2 - y < lo → (tgt r α c t i).2 - y < lo → (partWay (plc r α c t i) (tgt r α c t i) β).2 - y < lo) := fun y lo h1 h2 => by
      have := SevenLastBadInside.mix_lt b0 b1 (sub_lt_iff_lt_add.1 h1) (sub_lt_iff_lt_add.1 h2)
      show _ + β * (_ - _) - _ < _
      linarith
    rcases h with ⟨h1, h2⟩ | ⟨a, mem, ne, ⟨h1, h2⟩, h3, h4⟩
    · exact .inl ⟨conv _ _ h1 h2, h2⟩
    · refine .inr ⟨a, mem, ne, ?_, h3, h4⟩
      show _ ≤ _ + β * (_ - _) - _ ∧ _ + β * (_ - _) - _ ≤ _
      have c0 := sub_nonneg.2 b1
      constructor
      · nlinarith [mul_le_mul_of_nonneg_left h1 c0, mul_le_mul_of_nonneg_left h3 b0]
      · nlinarith [mul_le_mul_of_nonneg_left h2 c0, mul_le_mul_of_nonneg_left h4 b0]
  · have stay : tgt r α c (t + 1) i = plc r α c t i → Lost r α c X 0 i (t + 1) := fun h' => by
      unfold Lost gap at h ⊢
      rw [e1, h']
      exact h.imp (fun h => ⟨h.1, h.1⟩) fun ⟨a, mem, ne, h, _⟩ => ⟨a, mem, ne, h, h⟩
    rcases S.turn O ht S.foll.1 hT with h' | ⟨h', C⟩
    · exact stay h'
    rcases C.stray h' S.foll.1 (lost_far h) hT with h' | ⟨a, mem, ne, h1, h2⟩
    · exact stay h'
    · exact .inr ⟨a, mem, ne, by rw [e1]; exact h1, h2⟩

/-- At rest the follower with the far target is lost. -/
theorem at_rest (S : Sinks r α c b b' l l' g g' i X t) (h : tgt r α c t i = plc r α c t i) : Lost r α c X 0 i t := by
  rcases S.way with ⟨h1, -⟩ | h1
  · left
    have h2 : gap w.1.col (plc r α c t) X i < -(1 / 4) := by unfold gap at h1 ⊢; rw [← h]; exact h1
    exact ⟨by linarith, by linarith⟩
  · exact h1

/-- **One look of a leader**: it goes not up, and `Held` lasts. -/
theorem leader (S : Sinks r α c b b' l l' g g' i X t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) {β : ℝ} {p : Fin w.1.n} (hp : Leads (plc r α c t) β p) (hl : r.Looks t p) :
    (tgt r α c (t + 1) p).2 ≤ (plc r α c t p).2 ∧ (0 ≤ offs β (plc r α c t p).1 → 0 ≤ offs β (tgt r α c (t + 1) p).1) := by
  have D := O.duo
  by_cases hS : Snd w.1.col (plc r α c t) p
  · obtain ⟨z, z'⟩ := in_of_snd D hS
    have C := S.drop D z z'
    have H : Hold (plc r α c t) w.1.col b X := by
      rcases S.way with ⟨-, h | h⟩ | h
      · exact .inr ⟨i, S.foll.1, S.foll.2, h⟩
      · exact .inl h
      · exact absurd hS (C.blind hp S.foll.1 (lost_far h))
    obtain ⟨h1, h2⟩ := C.look H hp (D.look hl).2.2 (O.no_wait ht) hS
    refine ⟨h2, fun _ => ?_⟩
    rw [h1]
    rcases D.third hp with ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [(offs_base D.b0).ge, (offs_base D.b0').ge]
  · rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨m1, m2⟩ := D.symm.bad_mono hl ⟨S.calm D, hS⟩
      exact ⟨m2, fun h => (le_min (by norm_num) h).trans m1⟩
    · obtain ⟨m1, m2⟩ := D.bad_mono hl ⟨S.calm D, hS⟩
      exact ⟨m2, fun h => (le_min (by norm_num) h).trans m1⟩

/-- **The state lasts**, while the start is open. -/
theorem next (S : Sinks r α c b b' l l' g g' i X t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) : Sinks r α c b b' l l' g g' i X (t + 1) := by
  have D := O.duo
  have pair : ∀ k, k = g ∨ k = g' → Free (plc r α c (t + 1)) w.1.col b b' l l' k ∧ gap w.1.col (plc r α c (t + 1)) X k = 0 ∧ gap w.1.col (tgt r α c (t + 1)) X k = 0 := fun k hk => by
    obtain ⟨hf, h1, h2⟩ := S.pair k hk
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := SevenLastHomeInRest.keep (y := rowOf w.1.col X k) (lo := 0) (hi := 0) D ⟨h1.ge, h1.le⟩ ⟨h2.ge, h2.le⟩ fun hT => by
      have : (tgt r α c (t + 1) k).2 = (plc r α c t k).2 := by
        rcases S.turn O ht hf.1 hT with h | ⟨h', C⟩
        · rw [h]
        · exact ((C.room h').foll hf.1 ⟨by rw [h1]; norm_num, by rw [h1]; norm_num⟩ hT).2 hf
      rw [this]; exact ⟨h1.ge, h1.le⟩
    exact ⟨SevenLastHomeFar.free_same D (t + 1) hf, le_antisymm a2 a1, le_antisymm a4 a3⟩
  have high : ∀ k, k = g ∨ k = g' → (plc r α c (t + 1) k).2 = (plc r α c t k).2 := fun k hk => (sub_eq_zero.1 (pair k hk).2.1).trans (sub_eq_zero.1 (S.pair k hk).2.1).symm
  refine ⟨S.gg, pair, ⟨D.inner (t + 1) S.foll.1, by rw [D.column (t + 1) S.foll.1]; exact S.foll.2⟩, ?_, ?_, ?_⟩
  · rcases S.way with ⟨h1, h2⟩ | h
    swap
    · exact .inr (S.lost O ht h)
    rcases D.one t i with ⟨β, b0, b1, e1, e2⟩ | ⟨-, e0, -, -⟩
    swap
    · exact .inr (S.lost O ht (S.at_rest e0))
    refine .inl ⟨by unfold gap at h1 ⊢; rw [e2]; exact h1, h2.imp (fun h2 => ?_) fun h2 j => ?_⟩
    · unfold gap at h1 h2 ⊢
      rw [e1]
      have := SevenLastBadInside.mix_lt b0 b1 (sub_lt_iff_lt_add.1 h2) (sub_lt_iff_lt_add.1 (h1.trans (by norm_num : -(1 / 4 : ℝ) < 0)))
      show _ + β * (_ - _) - _ < _
      linarith
    · obtain ⟨k, hk, hc⟩ := h2 j
      exact ⟨k, D.inner (t + 1) hk, hc⟩
  · obtain ⟨⟨h1, h2⟩, h3⟩ := S.low
    unfold Held
    rcases D.one t l with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e1, e2]
      refine ⟨⟨?_, h2⟩, fun k hk => ?_⟩
      · show 0 ≤ offs b (_ + β * (_ - _))
        rw [offs_mix D.b0]
        nlinarith [mul_nonneg b0 h2, mul_nonneg (sub_nonneg.2 b1) h1]
      · rw [high k hk]
        exact ⟨SevenLastBadInside.mix_lt b0 b1 (h3 k hk).1 (h3 k hk).2, (h3 k hk).2⟩
    · obtain ⟨m1, m2⟩ := S.leader O ht (D.lead t) hl
      refine ⟨⟨by rw [e1]; exact h1, m2 h1⟩, fun k hk => ?_⟩
      rw [high k hk]
      exact ⟨by rw [e1]; exact (h3 k hk).1, m1.trans_lt (h3 k hk).1⟩
  · obtain ⟨h1, h2⟩ := S.sunk
    unfold Sunk
    rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e1, e2]
      refine ⟨?_, h2⟩
      show _ + β * (_ - _) ≤ _
      nlinarith [mul_nonneg b0 (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h1)]
    · exact ⟨by rw [e1]; exact h1, (S.leader O ht (D.lead' t) hl).1.trans h1⟩

end Sinks

/-- **The start is over in time from `Sinks`**, a statement on the state at `t` only, whatever the scheduler does after `t`; even `n`, any colours. -/
theorem over_of_sinks (D : Duo r α c e b b' l l') (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (S : Sinks r α c b b' l l' g g' i X t) (hE : r.EpochsBetween (strayEpochs J N) t T) : ∃ v ≤ T, Over r α c v := by
  by_contra hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  obtain ⟨t₁, ⟨t₁', E₁, h1⟩, hE⟩ := epochs_add 1 hE
  have h1 : t₁' ≤ t₁ := h1
  have h3 := epochs_le hE
  have all : ∀ τ, t ≤ τ → τ ≤ T → Sinks r α c b b' l l' g g' i X τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => S
    | succ τ hτ ih => exact fun h => (ih (by omega)).next O (by omega)
  obtain ⟨v, v1, v2, -, v3, v4⟩ := SevenLooseCut.next_look D E₁ i
  have far : ∀ τ, v ≤ τ → τ ≤ T → Lost r α c X 0 i τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun h => (all v v1 h).at_rest (v4.trans v3.symm)
    | succ τ hτ ih => exact fun h => (all τ (by omega) (by omega)).lost O (by omega) (ih (by omega))
  refine SevenLastHomeAlone.blind_over (g := g) (y := rowOf w.1.col X g) (v := t₁) O hH hN hJ (D.inner 0 (S.pair g (.inl rfl)).1.1) (fun τ a1 a2 => (all τ (by omega) a2).calm D)
    (fun τ a1 a2 _ hS => ?_) (fun τ a1 a2 => ?_) hE
  · obtain ⟨z, z'⟩ := in_of_snd D hS
    have R := all τ (by omega) a2
    exact (R.drop D z z').blind (D.lead' τ) R.foll.1 (lost_far (far τ (by omega) a2)) hS
  · obtain ⟨-, k1, k2⟩ := (all τ (by omega) a2).pair g (.inl rfl)
    exact ⟨sub_eq_zero.1 k1, sub_eq_zero.1 k2⟩

/-! ## 4. With `Flat` the leader `l` is below the half of `l'` -/

/-- **With `Flat` and a follower of the half of `l` under way at `t`, `l` is below the height of `l'`, and its target is not above it.**  At the last look of `l'` before `t` it saw a service under its height `Y`; from then on `l` only falls (`falls`), and it was at a signal point
(`below_num`). -/
theorem below_of_flat (P : Past r α c b b' l l' s₀ t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (home' : (plc r α c t l').1 = b') (inw : offs b' (tgt r α c t l').1 < 0)
    (near : ∀ j, Inner w.1.n (plc r α c t j).1 → |gap w.1.col (plc r α c t) X j| ≤ 1 / 4) (F : Flat r α c b' l' a t)
    (hi : Inner w.1.n (plc r α c t i).1) (ho : Own b (plc r α c t i).1) (pend : (tgt r α c t i).2 < (plc r α c t i).2) :
    (plc r α c t l).2 < (plc r α c t l').2 ∧ (tgt r α c t l).2 ≤ (plc r α c t l).2 := by
  have D := O.duo
  have n6 : 6 ≤ w.1.n := by omega
  obtain ⟨u, u1, u2, -, S⟩ := P.look D n6 home' inw
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (plc r α c t l').2 := ⟨_, rfl⟩
  rw [← hY] at S ⊢
  have tm₀ := P.team D le_rfl P.le
  have tmu := P.team D u1 u2.le
  have tmt := P.team D P.le le_rfl
  obtain ⟨k₀, hk₀⟩ := Finset.card_pos.1 (lt_of_lt_of_le (by norm_num) (SevenLateSignals.half_three tmt D.even n8 (D.lead' t).1))
  obtain ⟨-, ky, -⟩ := F k₀ hk₀
  rw [← hY] at ky
  have i₀ : Inner w.1.n (plc r α c t k₀).1 := inner_of tmt (mem_half.1 hk₀).1
  have Yle : Y ≤ X - 5 / 4 := by
    have h1 := (abs_le.1 (near k₀ i₀)).2
    have h2 := rowOf_le w.1.col X k₀
    unfold gap at h1; linarith
  -- the half of `l` in numbers
  obtain ⟨hB0, hR⟩ := O.symm.rels hH.symm
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have W := SevenLastHomeInside.raw_of (N := N) O.symm n6 hB0 hR (by linarith) (epochs_fewer hE (by unfold SevenLooseReturn.outEpochs; omega)) P.symm.le P.symm.rest P.symm.loose P.symm.inn P.symm.first
  obtain ⟨ν, _, V, q, hq⟩ := SevenLooseHalves.nearest_ex tm₀ (D.cells s₀) n6 D.even (D.lead s₀).1
  have G := W.flow V.mem V.min hq
  have mem : ∀ {g} v, g ∈ halfOf (plc r α c s₀) b → Inner w.1.n (plc r α c v g).1 ∧ Own b (plc r α c v g).1 := fun {g} v hg => by
    have h1 := inner_of tm₀ (mem_half.1 hg).1
    exact ⟨D.inner v h1, by rw [D.column v h1]; exact (mem_half.1 hg).2⟩
  have fl : ∀ g ∈ halfOf (plc r α c s₀) b, Y + 1 - below w.1.col g ≤ (plc r α c t g).2 := fun g hg => by
    have h1 := (abs_le.1 (near g (mem t hg).1)).1
    unfold gap rowOf row at h1
    unfold below
    linarith
  have hi₀ : i ∈ halfOf (plc r α c s₀) b := (SevenSeenService.same_half tm₀ tmt).2 ⟨hi.foll, ho⟩
  have base : (plc r α c u l).2 ≤ Y := by
    obtain ⟨f, hf, ho, s, -, s0, s1, -, -, ex, -⟩ := S.lead b l (D.lead u)
    have := (tmu.way_facts (col := w.1.col) (Ξ := Y) (D.lead u).1 hf ho s0 s1).2.2.1
    rwa [← ex] at this
  have at_u : ∀ g ∈ halfOf (plc r α c s₀) b, (plc r α c u g).2 ≤ Y ∧ ((plc r α c u g).2 = Y ∨ (plc r α c u l).2 < Y) := fun g hg => by
    obtain ⟨m1, m2⟩ := mem u hg
    rcases (S.foll g m1.foll).2 with ⟨-, h | h⟩ | ⟨-, -, h0, β, p, hp, hO, h, -⟩
    · exact ⟨h.le, .inl h⟩
    · exfalso
      have h1 := fl g hg
      have h2 : (plc r α c t g).2 ≤ (plc r α c u g).2 := G.anti hg u1 u2.le le_rfl
      unfold rowOf row at h; unfold below at h1; linarith
    · refine ⟨h0, .inr ?_⟩
      obtain rfl : β = b := own_unique hp.1 (D.lead u).1 (tmu.onCol m1.foll) hO m2
      obtain rfl := SevenSpan.lead_one D.n5 (D.cells u) hp (D.lead u)
      obtain ⟨σ, A, E, -, -, hE', -, -, F'⟩ := sig_form hp.1 (tmu.onCol m1.foll) m2 m1.foll (rk_pos (mem_palette w.1.col g)) (rk_le (palette w.1.col) (w.1.col g))
      have h2 : (plc r α c u p).2 = Y - E := by unfold signalFor at h; rw [F' Y] at h; exact congrArg Prod.snd h
      linarith
  have spot : (∀ g ∈ halfOf (plc r α c s₀) b, (plc r α c u g).2 = Y) ∨ (plc r α c u l).2 < Y := by
    by_cases h : (plc r α c u l).2 < Y
    · exact .inr h
    · exact .inl fun g hg => (at_u g hg).2.resolve_right h
  have h1 : (plc r α c t l).2 < Y := below_num G fl u1 u2.le base (fun g hg => (at_u g hg).1) spot hq.1 hq.2 hi₀ pend
  exact ⟨h1, aim_under G fl P.le le_rfl h1.le⟩

/-! ## 5. What is left of `Few` -/

/-- **What is left of `Flat` without a foreign colour**: `Few`; some colour, so that of a leader, does not occur among the followers; and every follower with a far target is still on its row or above it. -/
structure Rare (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (a : Fin w.1.m) (X : ℝ) (t : ℕ) : Prop where
  few : Few r α c b a X t
  gone : ¬ Shown r α c t
  high : ∀ q, Inner w.1.n (plc r α c t q).1 → gap w.1.col (tgt r α c t) X q < -(1 / 4) → 0 ≤ gap w.1.col (plc r α c t) X q

/-- `Rare` needs three colours. -/
theorem Rare.three (h : Rare r α c b a X t) : 3 ≤ (palette w.1.col).card := by
  obtain ⟨k, mk, ck⟩ := h.few.one
  obtain ⟨q, mq, cq⟩ := h.few.other
  have := h.gone
  unfold Shown at this
  push Not at this
  obtain ⟨j, hj⟩ := this
  refine Finset.two_lt_card.2 ⟨w.1.col k, mem_palette _ k, w.1.col q, mem_palette _ q, w.1.col j, mem_palette _ j, fun h => cq (h.symm.trans ck), hj k mk.1, hj q mq.1⟩

/-- **In `Rare` the two leaders have one colour, and no follower has it**: each colour occurs twice. -/
theorem Rare.leaders (h : Rare r α c b₀ a X t) (D : Duo r α c e b b' l l') (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') :
    w.1.col l = w.1.col l' ∧ ∀ k, Inner w.1.n (plc r α c t k).1 → w.1.col k ≠ w.1.col l := by
  have tm := SevenLastMono.team_in D (t := t) (by rw [home, offs_base D.b0]) (by rw [home', offs_base D.b0'])
  have gone := h.gone
  unfold Shown at gone
  push Not at gone
  obtain ⟨j, hj⟩ := gone
  have lead : ∀ i, w.1.col i = w.1.col j → i = l ∨ i = l' := fun i hi => by
    rcases tm.foll_or i with h | ⟨β, hp⟩
    · exact absurd hi (hj i (inner_of tm h))
    · exact (D.third hp).imp And.right And.right
  obtain ⟨i, ij, hi⟩ := tm.twice j
  rcases lead j rfl with rfl | rfl <;> rcases lead i hi with rfl | rfl
  · exact absurd rfl ij
  · exact ⟨hi.symm, hj⟩
  · exact ⟨hi, fun k hk h => hj k hk (h.trans hi)⟩
  · exact absurd rfl ij

/-- **`Flat`, no foreign colour**, at the first last step, even `n ≥ 8`, the target of `l` not strictly inside: over in time, or `Rare`. -/
theorem over_or_rare (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (crestEpochs J N (SevenStartEnds.size δ w.1)) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) (own : ¬ Foreign r α c X t) (inw : offs b' (tgt r α c t l').1 < 0) (down : (tgt r α c t l').2 ≤ (plc r α c t l').2)
    (aim : 0 ≤ offs b (tgt r α c t l).1) (F : Flat r α c b' l' a t) : (∃ v ≤ T, Over r α c v) ∨ Rare r α c b a X t := by
  rcases SevenLastHomeInFlat.over_or_few D n8 hF hH hN hJ K st first hE home home' R own inw down aim F with h | few
  · exact .inl h
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  have E1 : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T := epochs_fewer hE (by unfold crestEpochs SevenLastHomeRest.restEpochs SevenLastHomeJoin.homeEpochs; omega)
  have near : ∀ j, Inner w.1.n (plc r α c t j).1 → |gap w.1.col (plc r α c t) X j| ≤ 1 / 4 :=
    (SevenLastHomeStrip.near_of_reads D home home' R).resolve_right fun ⟨i, a, h1, h2, h3, h4, _⟩ => own ⟨i, a, h1, h2, h3, h4⟩
  obtain ⟨s₀, P⟩ := Past.of O hH hN K st first E1
  have tm := P.team D P.le le_rfl
  obtain ⟨g, g', gg, ⟨hg, hg'⟩, ⟨g0, g0'⟩, cg, cg'⟩ := SevenLastHomeInFlat.flat_pair D n8 home home' R F few.one
  -- each follower with a far target is in the half of `l`, so `l` is below `l'`
  have key : ∀ q, Inner w.1.n (plc r α c t q).1 → gap w.1.col (tgt r α c t) X q < -(1 / 4) → (gap w.1.col (plc r α c t) X q < 0 ∨ Shown r α c t) → ∃ v ≤ T, Over r α c v := fun q hq far way => by
    have nq := (abs_le.1 (near q hq)).1
    have ho : Own b (plc r α c t q).1 := by
      refine (SevenLastHomeFew.own_or (SevenLastHomeWide.bases D.even (D.lead t).1 (D.lead' t).1 D.ne) (plc r α c t q).1).resolve_right fun h => ?_
      obtain ⟨-, y1, y2⟩ := F q (mem_half.2 ⟨hq.foll, h⟩)
      unfold gap at far nq
      rw [y2, ← y1] at far
      linarith
    obtain ⟨b1, b2⟩ := below_of_flat P O n8 hH hN E1 home' inw near F hq ho (by unfold gap at far nq; linarith)
    have low : ∀ k, OnRow r α c b b' l l' X t k → w.1.col k = a → (plc r α c t l').2 ≤ (plc r α c t k).2 := fun k hk ck => by
      by_contra hn
      refine SevenLastHomeJoin.half_not_above D n8 home home' R (fun f hf f' hf' => (F f hf).1.trans (F f' hf').1.symm) fun f hf => ?_
      obtain ⟨c0, y0, -⟩ := F f hf
      have h1 := hk.2
      unfold gap rowOf at h1 ⊢
      rw [c0, y0]
      rw [ck] at h1
      linarith
    have hX := SevenLastHomeInLess.flat_low D n8 home home' near F
    refine over_of_sinks (g := g) (g' := g') (i := q) (X := X) D hF hH hN hJ ⟨gg, ?_, ⟨hq, ho⟩, .inl ⟨far, way⟩, ⟨⟨by rw [home, offs_base D.b0], aim⟩, fun k hk => ?_⟩, ⟨by linarith, by linarith⟩⟩
      (epochs_fewer hE (by unfold crestEpochs flatEpochs SevenLastHomeInLess.fallEpochs; omega))
    · rintro k (rfl | rfl)
      exacts [⟨hg.1, hg.2, g0⟩, ⟨hg'.1, hg'.2, g0'⟩]
    · have h : (plc r α c t l').2 ≤ (plc r α c t k).2 := by
        rcases hk with rfl | rfl
        exacts [low _ hg cg, low _ hg' cg']
      exact ⟨b1.trans_le h, b2.trans_lt (b1.trans_le h)⟩
  by_cases sh : Shown r α c t
  · obtain ⟨q, mq, cq⟩ := few.other
    exact .inl (key q mq.1 (few.far q mq.1 cq).2 (.inr sh))
  · by_cases h : ∃ q, Inner w.1.n (plc r α c t q).1 ∧ gap w.1.col (tgt r α c t) X q < -(1 / 4) ∧ gap w.1.col (plc r α c t) X q < 0
    · obtain ⟨q, h1, h2, h3⟩ := h
      exact .inl (key q h1 h2 (.inl h3))
    · push Not at h
      exact .inr ⟨few, sh, h⟩

/-- **With two colours it is over in time.** -/
theorem over_of_hues (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (crestEpochs J N (SevenStartEnds.size δ w.1)) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) (own : ¬ Foreign r α c X t) (inw : offs b' (tgt r α c t l').1 < 0) (down : (tgt r α c t l').2 ≤ (plc r α c t l').2)
    (aim : 0 ≤ offs b (tgt r α c t l).1) (F : Flat r α c b' l' a t) (two : (palette w.1.col).card = 2) : ∃ v ≤ T, Over r α c v :=
  (over_or_rare D n8 hF hH hN hJ K st first hE home home' R own inw down aim F).resolve_right fun h => by have := h.three; omega

/-- **What is left with the target of `l'` strictly inside**: `InFew`, with `Rare` in place of `Few`; the first two cases are those of `InFew`. -/
structure InRare (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop where
  old : InFew r α c b b' l l' X t
  why : (Foreign r α c X t ∧ Kept r α c b b' l l' X t ∧ (w.1.n = 8 ∨ (∃ a, Flat r α c b' l' a t) ∨ ForeignIn r α c b' X t)) ∨
    (¬ Foreign r α c X t ∧ w.1.n = 8 ∧ Crest r α c b' l' X t ∧ (FarAims r α c X t ∨ ¬ SevenLastHomeWide.Mixed (plc r α c t) w.1.col b ∨ HighAim r α c b l X t ∨ TooHigh r α c l l' X t)) ∨
    (¬ Foreign r α c X t ∧ 0 ≤ offs b (tgt r α c t l).1 ∧ ∃ a, Flat r α c b' l' a t ∧ Rare r α c b a X t)

/-- `InFew` at the first last step: over in time or `InRare`. -/
theorem over_or_inRare (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (crestEpochs J N (SevenStartEnds.size δ w.1)) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) (h : InFew r α c b b' l l' X t) : (∃ v ≤ T, Over r α c v) ∨ InRare r α c b b' l l' X t := by
  have k := h.old.old.old.old.old
  rcases h.why with h1 | h1 | ⟨own, aim, a, F, -⟩
  · exact .inr ⟨h, .inl h1⟩
  · exact .inr ⟨h, .inr (.inl h1)⟩
  · exact (over_or_rare D n8 hF hH hN hJ K st first hE home home' R own k.inw k.down.le aim F).imp id fun f => ⟨h, .inr (.inr ⟨own, aim, a, F, f⟩)⟩

/-- **The residual of this file**, for the leader `l'` whose target is off its base column. -/
def HomeRare (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (OutRest r α c b b' l l' X t ∨ InRare r α c b b' l l' X t)

/-- It is part of `HomeFew`. -/
theorem HomeRare.few (h : HomeRare r α c b b' l l' t) : HomeFew r α c b b' l l' t := by
  obtain ⟨X, R, h | h⟩ := h
  exacts [⟨X, R, .inl h⟩, ⟨X, R, .inr h.old⟩]

/-- **Case B with both leaders home, the residual with `InRare` for `InFew`.** -/
theorem over_or_homeRare (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (crestEpochs J N (SevenStartEnds.size δ w.1)) t T) : (∃ v ≤ T, Over r α c v) ∨ HomeRare r α c b b' l l' t ∨ HomeRare r α c b' b l' l t := by
  have K' := SevenLastHomeInside.rooted_symm K
  rcases SevenLastHomeInFlat.over_or_homeFew D n8 hF hH hN hJ K st first St home home' off hE with h | ⟨X, R, h | h⟩ | ⟨X, R, h | h⟩
  · exact .inl h
  · exact .inr (.inl ⟨X, R, .inl h⟩)
  · exact (over_or_inRare D n8 hF hH hN hJ K st first hE home home' R h).imp id fun h => .inl ⟨X, R, .inr h⟩
  · exact .inr (.inr ⟨X, R, .inl h⟩)
  · exact (over_or_inRare D.symm n8 hF hH.symm hN hJ K' st first hE home' home R h).imp id fun h => .inr ⟨X, R, .inr h⟩

end time

/-! ## 6. The run of `SevenLastReach.crest_reached` -/

section run

open SevenLooseRun (Run)
open SevenLastHomeOld (five8 fol8)
open SevenLastReach (shade shade_twice shade_card first first_cells Reached inward late aims late_inner late_team late_gaps half_late)
open SevenLastManyRoot (sideL sideR BR)

variable {δ : ℝ} {r : Run five8 shade_twice δ first first_cells} {t T N J : ℕ}

/-- **`Few` holds** at the last step of this run: follower `1` is the only one with another colour than `0`. -/
theorem reached_few (h : Reached inward r t) : Few r 1 0 (-(7 / 2)) 0 (3 / 2) t := by
  have own : ∀ {k : Fin 8}, k ≠ 0 ∧ k ≠ 7 → shade k ≠ 0 → k = 1 := by decide
  have o1 : Own (-(7 / 2)) (late 1).1 := by show (0 : ℝ) ≤ -(5 / 2) * -(7 / 2); norm_num
  have o2 : Own (-(7 / 2)) (late 2).1 := by show (0 : ℝ) ≤ -(3 / 2) * -(7 / 2); norm_num
  have mem : ∀ {k : Fin 8}, k ≠ 0 ∧ k ≠ 7 → Own (-(7 / 2)) (late k).1 → SevenLastHomeWide.Mem (plc r 1 0 t) (-(7 / 2)) k := fun hk ho => by
    rw [h.places]; exact ⟨late_inner.2 hk, ho⟩
  refine ⟨?_, ⟨(2 : Fin 8), mem (by decide) o2, by decide⟩, ⟨(1 : Fin 8), mem (by decide) o1, by decide⟩, fun q hq hc => ?_⟩
  · refine (Finset.card_le_card (t := ({1} : Finset (Fin 8))) fun f hf => ?_).trans (by simp)
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hf
    rw [h.places] at h1
    exact Finset.mem_singleton.2 (own (late_inner.1 (inner_of late_team (mem_half.1 h1).1)) h2)
  · rw [h.places] at hq ⊢
    obtain rfl := own (late_inner.1 hq) hc
    refine ⟨o1, ?_⟩
    rw [h.targets]
    show gap shade (aims inward) (3 / 2) 1 < _
    rcases late_gaps inward (j := 1) (by decide) with h' | h'
    · rw [h'.2.2]; norm_num
    · exact absurd rfl h'.1

/-- **`InFew` holds** there. -/
theorem reached_inFew (h : Reached inward r t) : InFew r 1 0 (-(7 / 2)) (7 / 2) 0 7 (3 / 2) t := by
  obtain ⟨hC, lean⟩ := h.inCrest
  have y0 : 0 ≤ offs (-(7 / 2)) (tgt r 1 0 t 0).1 := by rw [h.targets]; show 0 ≤ offs _ (SevenLastManyRoot.pt _ _ _).1; rw [SevenLastManyRoot.offs_pt sideL, neg_zero]
  exact ⟨⟨hC, .inr (.inr ⟨h.no_foreign, ⟨0, h.flat⟩, y0, .inl ⟨h.far, .inl lean⟩⟩)⟩, .inr (.inr ⟨h.no_foreign, y0, 0, h.flat, reached_few h⟩)⟩

/-- **So `InFew`, with `Few`, is reached from rest at a first last step.** -/
theorem few_reached {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) : ∃ (r : Run five8 shade_twice δ first first_cells) (t : ℕ), Reached inward r t ∧ Few r 1 0 (-(7 / 2)) 0 (3 / 2) t ∧ InFew r 1 0 (-(7 / 2)) (7 / 2) 0 7 (3 / 2) t ∧ HomeFew r 1 0 (-(7 / 2)) (7 / 2) 0 7 t := by
  obtain ⟨r, t, h, -⟩ := SevenLastReach.crest_reached hδ hδ'
  exact ⟨r, t, h, reached_few h, reached_inFew h, 3 / 2, h.reads, .inr (reached_inFew h)⟩

/-- **Every such run is over in time**, whatever the scheduler does after `t`. -/
theorem reached_over (h : Reached inward r t) (hN : 1 / 2 + 6 * (2 : ℝ) + 9 + 2 * (δ / 1) ≤ N * (δ / 1)) (hJ : 1 / 2 + 8 * (2 : ℝ) + 10 ≤ J * (δ / 1))
    (hE : r.EpochsBetween (crestEpochs J N (SevenStartEnds.size δ (SevenNotRich.team five8 shade shade_twice first first_cells).1)) t T) : ∃ v ≤ T, Over r 1 0 v := by
  have card : ((palette shade).card : ℝ) = 2 := by rw [shade_card]; norm_num
  have hL : Low r 1 0 (1 / 2) 0 7 := by
    refine ⟨by norm_num, fun g => ?_⟩
    rw [h.start.1]
    show (1 / 2 : ℝ) ≤ (first g).2 + 1 / 2 ∧ (0 : ℝ) ≤ (first g).2 + 1 / 2
    have : ∀ g : Fin 8, (0 : ℝ) ≤ (first g).2 := by
      intro g
      fin_cases g
      · show (0 : ℝ) ≤ 1 / 2; norm_num
      all_goals exact le_rfl
    constructor <;> linarith [this g]
  have k := (reached_inFew h).old.old.old.old.old
  have hh : (plc r 1 0 t 0).1 = -(7 / 2) := by rw [h.places]; exact SevenLastReach.corner_1
  have hh' : (plc r 1 0 t 7).1 = 7 / 2 := by rw [h.places]; rfl
  have aim : 0 ≤ offs (-(7 / 2)) (tgt r 1 0 t 0).1 := by rw [h.targets]; show 0 ≤ offs _ (SevenLastManyRoot.pt _ _ _).1; rw [SevenLastManyRoot.offs_pt sideL, neg_zero]
  rcases over_or_rare h.duo (show 8 ≤ 8 from le_rfl) h.frame hL (by show _ + 6 * ((palette shade).card : ℝ) + _ + _ ≤ _; rw [card]; exact hN) (by show _ + 8 * ((palette shade).card : ℝ) + _ ≤ _; rw [card]; exact hJ)
    h.root (Nat.zero_le t) (fun v _ hv => h.none v hv) hE hh hh' h.reads h.no_foreign k.inw k.down.le aim h.flat with h1 | h1
  · exact h1
  · have h2 : 3 ≤ (palette shade).card := h1.three
    rw [shade_card] at h2; omega

/-- **Every such run is over at some time.** -/
theorem reached_ends (hδ : 0 < δ) (h : Reached inward r t) : ∃ v, Over r 1 0 v := by
  have d : 0 < δ / 1 := by rw [div_one]; exact hδ
  obtain ⟨N, hN⟩ := exists_nat_ge ((1 / 2 + 6 * (2 : ℝ) + 9 + 2 * (δ / 1)) / (δ / 1))
  obtain ⟨J, hJ⟩ := exists_nat_ge ((1 / 2 + 8 * (2 : ℝ) + 10) / (δ / 1))
  obtain ⟨T, hE⟩ := epochs_exist h.adm.2.1 (crestEpochs J N (SevenStartEnds.size δ (SevenNotRich.team five8 shade shade_twice first first_cells).1)) t
  obtain ⟨v, -, hv⟩ := reached_over h ((div_le_iff₀ d).1 hN) ((div_le_iff₀ d).1 hJ) hE
  exact ⟨v, hv⟩

end run

end SevenLastHomeInFew

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
