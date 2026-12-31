module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutRipe

@[expose] public section

/-!
# Even teams, `n ≥ 8`, case B with both leaders home, the target of `l'` outside: the residual `Rind`

Hub task 7945, after 7928 (`SevenLastHomeOutRipe.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed program.
Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result**: for leaders that are `Apart`, the cases (ii) and (iv) of `Rind` with the leader `l` inside end in time or come to case (i), unless `l` is still on its base column and goes inside on an old target.  Case (i) is left as it is.
The new residual `Crust` is a condition on one state and its event, and is contained in `Rind`.

The words of `SevenLastHomeOutRipe.lean` are used.  A *homecoming* (`HomeX`), a *good view* (`Snd`: a service or a final phase), a *final view* (`SeesFinal`).  *Mostly*: every follower rests on `H`, or is in the half of `l` and was called down.  The leaders are `Apart` if they share a colour that no follower has.
No leader is inside, with place and target: `Free`.  *Over in time*: the run is over after the given number of epochs.  `Rind` has three cases: (i) `l'` looks from its end `(b', H)` with the good view of a service that the targets do not fit; (ii) `l'` rests at its end, and it has a final view or a follower reads a final phase, beside a follower that is not
`Near` `H`; (iv) `l'` goes down, `l` is above `H` with its place or its target, with a final view of `l'` or a follower that reads.  `Serves`: `l'` looks from its end `(b', H)` and reads a service that is not a final phase.

## Results

1. **`inner_serves`**: from a `Ripe` state with leaders `Apart` and `l` **`Tame`**, over in time, or `Serves` at the same time or later, still *Mostly*.  `Tame`: the place of `l` is inside, or its target is not inside, or place and target are both between `H - 1/3` and `H`.  (7928 asks for `Free`.)
   As there, the states are *not* shown to be over: they may come to (i), and nothing is proved from (i) on.
2. **`rind_crust`**: from any `Rind`, over in time, or a **`Crust`** at the same time or later: `Rind`, and if the leaders are `Apart`, then `Serves` or **`Enters`**.  `Enters` is the negation of `Tame` (`tame_or_enters`): the place of `l` is not inside, its target is inside, and not both are between `H - 1/3` and `H`.
3. **What is left of (iv)** (`Crust.sunk`): `l` is on its base column and `Enters`.
4. `over_or_homeCrust` puts 2 into case B with both leaders home.

## Why

* **The state lasts** (`Kept`, `Kept.next`): *Mostly*; place and target of `l'` are not inside; `l` is `Tame`.  A follower that takes the colour of the leaders for its own needs both leaders on their base columns.  If the target of `l` is not inside, then nobody is inside after this look, `read_over` of 7928.  Otherwise `l` is not lower than `H - 1/3`; but the follower
  is in the half of `l`, and by its view `l` is on the row of the leaders, `1` or more off `H` and not above `H + 1/2`: contradiction (`no_read`).  All other looks of followers go down or stay.
* **The first good look of `l'`** (`good_comes`).  In case (ii) with a called follower `i`, the followers other than `i` are exactly on their rows, `i` is not above `H` and goes below it.  So after one epoch there is no homecoming, and `l'`, which stays at `H` or lower, has a good view in time (`SevenLastHomeAlone.blind_over`).  It is `Serves` or final.
* **A final look of `l'` with a follower off its row** (`final_serves`): the leader `l`, whose colour no follower has, is at `(b, Z)`, where `H` is the row of the followers of the half of `l'` under `Z`.  As `Z` is above `H`, `Tame` gives `Free`, and `free_serves` of 7928 applies.
* **A final look with all followers on their rows** (`rows_serves`).  If a follower gets a target below its row, it stays below, and `l'` has no final view any more; it is blind, over in time.  Otherwise all followers rest on their rows.  Then `l'` stays on its base column between the lowest row and `Z` (`lost_over`), it does not come back to `H` once it is above, and
  while it is not on `H` the leader `l` reads only final phases.  So `l` has a final view in time, from a place of a service, inside, or on its base column.  A leader whose colour no follower has goes from there straight to its end (`absent_go`), and all places on this way are places of a final phase (`ray_good`).  From then on every look is good and final, and
  `SevenSeenService.over_of_final` ends the run.

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`), with `ht : t ≤ T` where "`ht`" is written.  *Eight* is `n8 : 8 ≤ n`.
*Two colours* is `hu : Hues` (two followers have different colours).  *Low* is `hB : Low` (at the start no leader is more than `B` over a robot), `hN`, `hJ` (lower bounds for `N`, `J`).  *Mostly* is `F : Mostly`, *Apart* is `A : Apart`, *Tame* is `Q : Tame … H U`, *Kept* is `K : Kept … H U`.  *Trio* is `C : Trio … g k q` (three followers of the half of `l'`),
*One colour* is `c1`, `c2` (`k` and `q` have the colour of `g`).  *Side* is `h0`, `a0` (place and target of `l'` are not inside).  `hf`, `hi`, `hj`: that robot is a follower.  *Rows exact*: `rows` (all followers are exactly on their rows under `Z`).  *Reserve* is `hE` (or `hE₂`) with `blindEpochs` that are left after the event.
`hE` gives the number of epochs in the last column.  "Contradiction" means: over in time, as the run is open.

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_or_homeCrust`** | Duo, Eight, Low, `hF : IsFrame`, `K : RestRooted` at `s`, `st : s ≤ t`, `first` (no last step from `s` on before `t`), `St : LastStep` at `t`, `home`, `home'` (both leaders on their base columns at `t`), `off` (the target of a leader is off its base column), `hE` | PROVED: over in time, or `HomeCrust` for one of the two leaders; the epochs of `over_or_homeRind`, `+ crustEpochs` |
| `HomeCrust.homeRind`; `OutCrust.outRind`; `CrustLeft.left`; **`Crust.rind`** (a field) | `h`, the smaller residual | PROVED: the residual of 7928, at the same times |
| `outCrust_of`; `crustLeft_of` | Open, Eight, Low, `h : OutRind` up to `σ`; `h : RindLeft` up to `σ`; `hE` from `σ` on | PROVED: `OutCrust`; `CrustLeft`; `crustEpochs` |
| **`rind_crust`** | `h : Rind`, Open, Eight, Low, `hE` | PROVED: `Crust` at some time from `s` on; `crustEpochs` |
| **`Crust.sunk`** | `h : Crust`, Duo, `lt` (the target of `l'` is below `H`) | PROVED: 3 above, one state |
| **`inner_serves`** | `h : Ripe`, Open, Eight, Low, Apart, Tame (`U = H`), `hE` | PROVED: `Serves`, still Mostly, at some time from `s` on; `innerEpochs` |
| `tame_or_enters` | none | PROVED: Tame (`U = H`) or `Enters`, one state |
| **`final_serves`** | Open, Eight, Two colours, Low, Apart, Kept (`U = H`), `hl`, `hS`, `hF` (`l'` looks and has a final view), `hE` | PROVED: as `inner_serves`; `finalEpochs` |
| **`rows_serves`** | Open, Eight, Two colours, Low, Apart, Trio, `hue` (the followers of the half of `l'` have the colour of `g`), Kept (`U = Z`), `hl`, `hS`, `hF`, `hf`, `L : FarUnder` (`f`), `rf` (the row of `f` is `1` or more under `H`), `exact₀` (Rows exact at `v`), `hE` | PROVED: the same; `restEpochs` |
| **`good_comes`** | Open, Eight, Two colours, Low, Apart, Trio, One colour, Kept (`U = H`), `cap` (place and target of `l'` are not above `H`), `hi`, `lt` (the target of `i` is below `H`), `hE₁`, Reserve | PROVED: a good look of `l'` by `T₁`, with Kept and `l'` not above `H`; `1 + blindEpochs` |
| `lost_over` | Open, Eight, Low, Apart, `calm` (no homecoming), `R : Rows`, `good` (each good look of `l'` is final), `h : Lost` (the target of `l'`), `hE` | PROVED: contradiction; `1 + blindEpochs` |
| **`ray_good`** | Duo, Apart, `tm₀ : Team` at `x₀`, Rows exact, `same` (the followers are where they were at `x₀`), `leg'` (`l'` is on its `Leg`), `z` (`l` is not outside), `leg` (`l` is at a place of a service seen at `x₀`, or on its `Leg`) | PROVED: every robot has a good and final view, one state |
| `reach_mix`; `Leg.mix`; `floor_top` | `h : Reach`; `h`, `h' : Leg`; and `b0`, `b1` (a part of the way between 0 and 1); none | PROVED: the place on the way is again such a place; the lowest row is not above `Z` |
| **`Kept.next`** | Kept, Open, Eight, Two colours, Low, Apart, Trio, One colour, `hU` (`l'` is not above `U` when `l` looks and `l'` is on `H` or `Z`), `good` (a good look of `l'` is final), Reserve | PROVED: Kept at `t + 1` |
| `mostly_next`; `foll_down`; `under_next` | Open, Eight, Two colours, Low, Apart, Reserve; and Mostly, Tame, Side; and also `hi`, `hl` (`i` looks); Kept, `hi`, `h1`, `h2` (place and target of `i` are below `X`) instead | PROVED: Mostly at `t + 1`; `i` stays at its height or goes down in the half of `l`; `i` stays below `X`, one event |
| **`no_read`** | Open, Eight, Two colours, Low, Mostly, Apart, Tame, `a0`, `hi`, `hl`, `home` (both leaders are on their base columns), `V : Views` (`i` takes the colour of the leaders for its own), `bd` (its new target is within `1/4` of the row of the leaders), `hc` (if `i` is in the half of `l`, then `l` is on this row), Reserve | PROVED: contradiction |
| `tame_next` | Open, `ht`, Apart, Two colours, Mostly, Trio, One colour, Tame, `h0`, `hU` | PROVED: Tame at `t + 1` |
| `cap_next` | Duo, `gi`, `gH` (the follower `g` is on `H`), `h1`, `h2` (place and target of `l'` are not above `H`), `bl` (`l'` has no good look) | PROVED: the same at `t + 1` |
| `kinds` | Duo, Two colours, Mostly, Trio, `h0`, `hp : Leads`, `hS : Snd` | PROVED: a final view, or a service on the height of `l'`, which is `H` or `Z`, one state |
| `kinds_low` | the same and `low` (no follower is above its row) | PROVED: a final view, or `l'` is at `(b', H)`, one state |
| `right_final` | Duo, `tm : Team`, `hp : Leads`, `low`, `hI : InService` on `Z` | PROVED: also a final phase on `Z` |
| `near_at` | Trio, Two colours, `h : Near` (`f`), `cf` (`f` has the colour of `g`) | PROVED: `f` rests on `H` |
| `final_aim` | Open, `ht`, Apart, `S : Seated`, `hp : Leads`, `hl`, `hS`, `hF` (`p` looks and has a final view) | PROVED: `p` goes towards `(β, Z)`, to it or at least `δ / α` far, one look |
| `serve_low` | Duo, `hp : Leads`, `hl`, `hS`, `nf` (the view is not final), `hI : InService` on `X` | PROVED: place and target are between `X - 1/3` and `X`, one look |
| `home_still`; `snd_no_home`; `own_half` | Open, `ht`, `hH` (a homecoming), `hi`, `hl`; Duo, `hS : Snd`; Duo, `h` (not in the half of `l'`) | PROVED: the follower stays; no homecoming; in the half of `l` |
| `Tame.mono` | `h : Tame … H U`, `hU : U ≤ Y` | PROVED: `Tame … H Y` |
| **`absent_go`** | `h : Team`, `ho` (`n` is even), `hl : Leads`, `hT : Turn` (one look), `hH`, `hW` (no homecoming, no waiting), `hin` (no leader is outside), `ha`, `hI : InFinal` (the view), `hex` (a follower is on its row), `ab` (no follower has the colour of the other leader) | PROVED: the leader goes towards `(b, Ξ)`, one look |
| `home_go` | `hn : 5 ≤ n`, `hl : Leads`, `hT : Turn`, `hH` (a homecoming) | PROVED: the leader goes towards its end, one look |
| `Tame`, `Enters`, `Kept`, `Leg`, `Crust`, `CrustLeft`, `OutCrust`, `HomeCrust`, `restEpochs`, `finalEpochs`, `innerEpochs`, `crustEpochs` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.  No run that is never over was found, so the revision is not refuted here.
`absent_go` repeats the proof of `SevenSeenOver.lead_go`, `lost_over` that of `SevenLastHomeOutHalf.lost_ends` and `ray_good` that of `SevenLastHomeOutHalf.rows_good`, under other hypotheses; those files are not changed.

**Not covered here.**

* **`Crust`**, its cases.  Nothing is proved from it on; neither a run with it is given, nor a proof that there is none:
  * (i) `l'` looks from its end with the good view of a service on `H`, and the places and targets do not fit this service: **no progress and no measure**, any colours, `Apart` or not.  That it comes again and again is not excluded: `inner_serves` ends at the *next* such view, not at the last one.  So item (1) of the task is **not closed**;
  * (ii) `l'` rests at its end and has a final view itself, or a follower reads a final phase, beside a follower that is not `Near` `H`: left if the leaders are not `Apart` (**no progress**), and if they are `Apart` and `l` `Enters`;
  * (iv) (the leaders are `Apart`): left if `l` is on its base column and `Enters`.
* **Strictness**: `Crust` is contained in `Rind`; that a `Rind` that is not a `Crust` occurs in a run is not proved.
* **`Lift`** with the leaders exchanged; **`Rising`**; **a false start** (`SomeFalse`, `Falsely`); **`OldFoll`**, an old target of a follower: taken over from 7928 as they are; later results on them are not joined here.
* Whether `OutCrust` occurs at a first last step.
* **The target of `l'` strictly inside**: `InLess` is taken over as it is.  If the targets of both leaders are off their base columns, `HomeCrust` is stated for one only.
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

namespace SevenLastHomeOutRind

/-! ## 1. One look of a leader -/

section static

open SevenMixed (Snd Turn)
open SevenOver (HomeX WaitX)
open SevenSeenInside (seenBy)
open SevenSeenOver (lead_call final_down seenBy_down gap_lower)

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b ρ Ξ : ℝ} {i : Fin n} {a : Fin m} {z : ℝ × ℝ}

/-- **One look of a leader in a final view, when no follower has the colour of the other leader**: it goes towards `(b, Ξ)`, from wherever it is.  (`SevenSeenOver.lead_go` leaves other targets open.) -/
theorem absent_go (h : Team x col e) (ho : ¬ Odd n) (hl : Leads x b i) (hT : Turn col x i ρ z) (hH : ¬ ∃ H, HomeX x H) (hW : ¬ ∃ H, WaitX x H)
    (hin : ∀ b l, Leads x b l → ¬ Outside b (x l).1) (ha : a ∈ palette col) (hI : InFinal n (palette col) (seenBy col x i a) Ξ) (hex : ∃ f, Foll n (x f).1 ∧ gap col x Ξ f = 0)
    (ab : ∃ b' l', Leads x b' l' ∧ b' ≠ b ∧ ∀ f, Foll n (x f).1 → col f ≠ col l') :
    ∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ z = partWay (x i) (b, Ξ) β ∧ (β = 1 ∨ ρ ^ 2 ≤ Service.sqDist (x i) z) := by
  obtain ⟨Q, σ, β, t, hσ, hQ, hs, b0, b1, hz, hd⟩ := hT
  have hA := SevenSpan.pts_iff hQ
  have hu : ¬ Inner n (x i).1 := fun hu => hu b hl.1 hl.2
  rcases hs with ⟨⟨H, hH'⟩, -⟩ | ⟨-, ⟨⟨H, hW'⟩, -⟩ | ⟨-, ⟨hu', -⟩ | ⟨-, b', hb', hw', hs⟩⟩⟩
  · exact absurd ⟨_, (SevenOver.homeAt_iff hA).1 hH'⟩ hH
  · exact absurd ⟨_, (SevenOver.waitAt_iff hA).1 hW'⟩ hW
  · exact absurd hu' hu
  obtain rfl := wide_unique h.n5 hb' hl.1 hw' hl.2
  have hN : ∀ q ∈ seenBy col x i a, ∀ b, Base n b → Wide q.1.1 b → Near q.1.1 b ∧ ¬ Outside b q.1.1 := by
    intro q hq b hb hw
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hq
    exact ⟨h.lead_near ⟨hb, hw⟩, hin b l ⟨hb, hw⟩⟩
  rcases hs with ⟨-, ht⟩ | ⟨hno, -⟩
  swap
  · refine absurd ⟨a, ha, ?_⟩ hno
    rw [Length.sight_insert _ hQ rfl]
    exact Length.sound_down _ ⟨fun b hb q hq hw => hN q hq b hb hw, Ξ, .inr hI⟩
  have h' : Team (lower (x i).2 x) col e := Service.team_shift h _
  have hI' := final_down (x i).2 hI
  rw [seenBy_down] at hI'
  have hC := lead_call (i := i) (b := b') (x := lower (x i).2 x) h' ho hQ (sub_self _) hl hin hI' (by
    obtain ⟨f, hf, hg⟩ := hex
    exact ⟨f, hf, by rw [gap_lower]; exact hg⟩) ht
  refine ⟨β, b0, b1, ?_, hd⟩
  rcases hC with ⟨-, rfl⟩ | ⟨hnc, -⟩
  · rw [hz]; exact congrArg (fun y => partWay (x i) y β) (Prod.ext rfl (sub_add_cancel _ _))
  · obtain ⟨b₁, l₁, hl₁, ne, hab⟩ := ab
    have li : l₁ ≠ i := by
      rintro rfl
      exact ne (wide_unique h.n5 hl₁.1 hl.1 hl₁.2 hl.2)
    refine absurd (.inr ⟨b₁, hl₁.1, ne, _, hQ.mem li, h.lead_near hl₁, fun q hq hf => ?_⟩) hnc
    obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
    exact hab j hf

/-- **One look of a leader at a homecoming**: it goes towards its end. -/
theorem home_go (hn : 5 ≤ n) (hl : Leads x b i) (hT : Turn col x i ρ z) (hH : ∃ H, HomeX x H) : ∃ H β, HomeX x H ∧ 0 ≤ β ∧ β ≤ 1 ∧ z = partWay (x i) (b, H) β := by
  obtain ⟨Q, σ, β, t, hσ, hQ, hs, b0, b1, hz, -⟩ := hT
  have hA := SevenSpan.pts_iff hQ
  rcases hs with ⟨-, H, hH', ⟨hu, -⟩ | ⟨-, b', hb', hw', rfl⟩⟩ | ⟨no, -⟩
  · exact absurd hl.2 (hu b hl.1)
  · obtain rfl := wide_unique hn hb' hl.1 hw' hl.2
    exact ⟨_, β, (SevenOver.homeAt_iff hA).1 hH', b0, b1, hz⟩
  · obtain ⟨H, hH⟩ := hH
    exact absurd ⟨H - (x i).2, (SevenOver.homeAt_iff hA).2 (by rwa [sub_add_cancel])⟩ no

end static

section time

open SevenSpan (plc tgt)
open SevenOver (HomeX)
open SevenMixed (Snd Duo)
open SevenSeenInside (seenBy)
open SevenSeenService (SeesFinal)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (ne_of)
open SevenLooseInner (LastStep)
open SevenLastOutsideOld (RestRooted)
open SevenRowGroups (offs_base)
open SevenReturns (offs_mix offs_inj)
open SevenLastFalls (Views)
open SevenLastHomeOld (in_of_snd not_out)
open SevenLastHomeStrip (Reads)
open SevenLastHomeOutFar (OutLess)
open SevenLooseReturn (LastRise)
open SevenLastHomeOutLess (Fo Hues one_hue)
open SevenLastHomeOutBack (Falsely goneEpochs)
open SevenLastHomeOutCalled (At SomeFalse OldFoll AllAt Trio trio_ex)
open SevenLastHomeOutFalse (gap_final)
open SevenLastHomeOutArrived (Rising)
open SevenLastHomeOutHalfway (Lift Apart)
open SevenLastHomeOutCrossing (Mostly Sinking trio_two foll_rest)
open SevenLastHomeOutHalf (Free leadRow leadRow_far rowOf_sub view_exact blindEpochs steepMoves off_lead near_final lead_col abs_mix floor Lost Rows rows_height rows_view third_foll rest_next)
open SevenLastHomeOutBlot
open SevenLastHomeOutRejoin (Seated topOf row_topOf Shut shut_ends)
open SevenLastHomeOutRipe
open SevenLastBadInside (mix_lt)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g k q f i j p : Fin w.1.n}
  {s t u v σ T T₁ N J τ : ℕ} {H B U X Y Z β : ℝ}

/-! ## 2. One event -/

/-- **The leader `l` is not entering on an old target**: its place is inside; or its target is not inside; or place and target are between `H - 1/3` and `U` (so it is from a service that begins on `H` or higher). -/
def Tame (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (l : Fin w.1.n) (H U : ℝ) (t : ℕ) : Prop :=
  offs b (plc r α c t l).1 < 0 ∨ 0 ≤ offs b (tgt r α c t l).1 ∨
    ((H - 1 / 3 ≤ (plc r α c t l).2 ∧ (plc r α c t l).2 ≤ U) ∧ H - 1 / 3 ≤ (tgt r α c t l).2 ∧ (tgt r α c t l).2 ≤ U)

theorem Tame.mono (h : Tame r α c b l H U t) (hU : U ≤ Y) : Tame r α c b l H Y t :=
  h.imp id (Or.imp id fun h => ⟨⟨h.1.1, h.1.2.trans hU⟩, h.2.1, h.2.2.trans hU⟩)

theorem snd_no_home (D : Duo r α c e b b' l l') (hS : Snd w.1.col (plc r α c t) p) : ¬ ∃ H, HomeX (plc r α c t) H := by
  rintro ⟨H, hH⟩
  obtain ⟨z, z'⟩ := in_of_snd D hS
  obtain ⟨β, p, hp, hne⟩ := hH.2.2
  have h1 := (hH.2.1 β p hp).1.1
  rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hne (offs_inj D.b0 ((le_antisymm z h1).trans (offs_base D.b0).symm))
  · exact hne (offs_inj D.b0' ((le_antisymm z' h1).trans (offs_base D.b0').symm))

/-- At a homecoming a follower that looks stays. -/
theorem home_still (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hH : ∃ H, HomeX (plc r α c t) H) (hi : Fo r α c i) (hl : r.Looks t i) : tgt r α c (t + 1) i = plc r α c t i := by
  have D := O.duo
  obtain ⟨H, hH⟩ := hH
  obtain ⟨β, p, hp, hne⟩ := hH.2.2
  have h1 := (hH.2.1 β p hp).1.1
  have b0 := SevenRowGroups.ne_zero D.n5 D.even hp.1
  refine SevenLastInsideOld.out_still O ht (D.inner t hi) (D.look hl).2.2 hp (lt_of_le_of_ne h1 fun h => hne (offs_inj b0 (h.symm.trans (offs_base b0).symm)))

theorem own_half (D : Duo r α c e b b' l l') (y : ℝ) (h : ¬ Own b' y) : Own b y := by
  refine (SevenLastHomeFew.own_or (b := b) (b' := b') ?_ y).resolve_right h
  rcases SevenLastHomeOutCalled.ends_of D with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
  ring

/-- **No follower takes the colour of the leaders for its own**, while `Mostly` holds, `l` is `Tame` and the target of `l'` is not inside: else over in time. -/
theorem no_read (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hu : Hues r α c) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (F : Mostly r α c b H t) (Q : Tame r α c b l H U t) (a0 : 0 ≤ offs b' (tgt r α c t l').1)
    (hi : Fo r α c i) (hl : r.Looks t i) (home : (plc r α c t l).1 = b ∧ (plc r α c t l').1 = b') (V : Views w.1.col (plc r α c t) i (w.1.col l) X)
    (bd : |(tgt r α c (t + 1) i).2 - leadRow w l X| ≤ 1 / 4) (hc : Own b (plc r α c 0 i).1 → (plc r α c t l).2 = leadRow w l X) (hE : r.EpochsBetween (blindEpochs J N) (t + 1) T) : False := by
  have D := O.duo
  rcases Q with h | h | ⟨⟨h, -⟩, -⟩
  · rw [home.1, offs_base D.b0] at h; exact lt_irrefl _ h
  · have Fr : Free r α c b b' l l' t := ⟨⟨by rw [home.1, offs_base D.b0], h⟩, by rw [home.2, offs_base D.b0'], a0⟩
    exact read_over O n8 hu hB hN hJ A F (free_quiet Fr D hi hl) hi hl V bd hE
  obtain ⟨g, k, q, C⟩ := trio_ex D n8
  have by1 : ∀ {j}, Fo r α c j → Own b' (plc r α c 0 j).1 → |(plc r α c t j).2 - H| ≤ 1 / 4 := fun hj oj => (F.near D hj oj).1.1
  have gH : (plc r α c t g).2 = H := (F.holds D hu C).1.1
  have gi : g ≠ i := by
    rintro rfl
    have := read_far D A V C.foll.2.1 C.ne.1.symm
    rw [gH] at this; linarith [by1 C.foll.2.1 C.own.2.1]
  have oi : ¬ Own b' (plc r α c 0 i).1 := fun oi => by
    have := read_far D A V C.foll.1 gi
    rw [gH, abs_sub_comm] at this; linarith [by1 hi oi]
  have e1 := hc (own_half D _ oi)
  have e2 := view_exact D A V C.foll.1 gi
  have e3 := leadRow_far A C.foll.1 X
  rw [← e2, gH] at e3
  have e4 : |(plc r α c t i).2 - leadRow w l X| ≤ 1 / 4 := V.own.1
  have e5 := (mostly_top F hi).1
  obtain ⟨e6, e7⟩ := abs_le.1 e4
  rcases le_abs.1 e3 with h1 | h1 <;> linarith

/-- **One look of a follower**, in the same state: it does not go up. -/
theorem foll_down (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hu : Hues r α c) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (F : Mostly r α c b H t) (Q : Tame r α c b l H U t)
    (h0 : 0 ≤ offs b' (plc r α c t l').1) (a0 : 0 ≤ offs b' (tgt r α c t l').1) (hE : r.EpochsBetween (blindEpochs J N) (t + 1) T) (hi : Fo r α c i) (hl : r.Looks t i) :
    (tgt r α c (t + 1) i).2 = (plc r α c t i).2 ∨ (Own b (plc r α c 0 i).1 ∧ (tgt r α c (t + 1) i).2 ≤ (plc r α c t i).2) := by
  have tT : t ≤ T := (Nat.le_succ t).trans (epochs_le hE)
  by_cases hH : ∃ H, HomeX (plc r α c t) H
  · exact .inl (by rw [home_still O tT hH hi hl])
  rcases foll_apart O tT A h0 hH hi hl with h | h | ⟨h1, X, V, bd, hc⟩
  · exact .inl h
  · exact .inr h
  · exact (no_read O n8 hu hB hN hJ A F Q a0 hi hl h1 V bd hc hE).elim

/-- **One event keeps `Mostly`**, in the same state. -/
theorem mostly_next (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hu : Hues r α c) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (F : Mostly r α c b H t) (Q : Tame r α c b l H U t)
    (h0 : 0 ≤ offs b' (plc r α c t l').1) (a0 : 0 ≤ offs b' (tgt r α c t l').1) (hE : r.EpochsBetween (blindEpochs J N) (t + 1) T) : Mostly r α c b H (t + 1) := by
  have D := O.duo
  intro j hj
  rcases D.one t j with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · have e1' : (plc r α c (t + 1) j).2 = (plc r α c t j).2 + β * ((tgt r α c t j).2 - (plc r α c t j).2) := by rw [e1]; rfl
    unfold SevenLastHomeOutLess.Near SevenLastHomeOutFalse.Sent
    rw [e2, e1']
    rcases F j hj with ⟨⟨h1, h2⟩, h3⟩ | ⟨h1, h2, h3, h4⟩
    · left
      refine ⟨⟨?_, h2⟩, fun h => ?_⟩
      · rw [show (plc r α c t j).2 + β * ((tgt r α c t j).2 - (plc r α c t j).2) - H = ((plc r α c t j).2 - H) + β * (((tgt r α c t j).2 - H) - ((plc r α c t j).2 - H)) by ring]
        exact abs_mix h1 h2 b0 b1
      · obtain ⟨h4, h5⟩ := h3 h
        rw [h4, h5]; exact ⟨by ring, rfl⟩
    · right
      have k1 := mul_nonneg b0 (sub_nonneg.2 h2)
      have k2 := mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h2)
      exact ⟨h1, by linarith, by linarith, fun h => by linarith [h4 h]⟩
  · have tp := mostly_top F hj
    unfold SevenLastHomeOutLess.Near SevenLastHomeOutFalse.Sent
    rw [e1]
    rcases foll_down O n8 hu hB hN hJ A F Q h0 a0 hE hj hl with h | ⟨h1, h2⟩
    · rw [h]
      exact (F j hj).imp (fun k => ⟨⟨k.1.1, k.1.1⟩, fun k' => ⟨(k.2 k').1, (k.2 k').1⟩⟩) fun k => ⟨k.1, le_rfl, k.2.2⟩
    · exact .inr ⟨h1, h2, tp⟩

/-- **What a leader `p` with a good view sees, beside `g` at rest on `H`**, `l'` not inside: a final phase; or a service, whose height is the height of `l'`, and this is `H` or the height that has the row of `g` on `H`. -/
theorem kinds (D : Duo r α c e b b' l l') (hu : Hues r α c) (F : Mostly r α c b H t) (C : Trio r α c b' g k q) (h0 : 0 ≤ offs b' (plc r α c t l').1) (hp : Leads (plc r α c t) β p)
    (hS : Snd w.1.col (plc r α c t) p) :
    SeesFinal r α c t p ∨ ((plc r α c t l').1 = b' ∧ ((plc r α c t l').2 = H ∨ (plc r α c t l').2 = topOf w g H) ∧
      ∃ a ∈ palette w.1.col, InService w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) (plc r α c t l').2) := by
  obtain ⟨z, z'⟩ := in_of_snd D hS
  have tm := SevenLastMono.team_in D z z'
  have home' : (plc r α c t l').1 = b' := offs_inj D.b0' ((le_antisymm z' h0).trans (offs_base D.b0').symm)
  obtain ⟨a, ha, -, X, hI | hF⟩ := id hS
  swap
  · exact .inl ⟨a, ha, X, hF⟩
  have top := (SevenLastHomeOutRest.serve_top tm hp hI (D.lead' t) home').1
  refine .inr ⟨home', ?_, a, ha, by rw [top]; exact hI⟩
  have fg := D.inner t C.foll.1
  have og : Own b' (plc r α c t g).1 := by rw [D.column t (D.inner 0 C.foll.1)]; exact C.own.1
  have gH : (plc r α c t g).2 = H := (F.holds D hu C).1.1
  rcases SevenLastMono.service_good tm hp hI fg.foll fun γ m hm ho => (by
      rcases D.third hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd (own_unique (D.lead t).1 (D.lead' t).1 (tm.onCol fg.foll) ho og) D.ne
      · exact home') with h | h
  · exact .inl (by rw [top, ← h, gH])
  · right
    unfold gap rowOf row at h
    unfold topOf
    rw [top]; linarith

/-- **One look of a leader in a final view beside three `Seated` followers**, the leaders `Apart`: it goes towards `(β, Z)`. -/
theorem final_aim (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Apart r α c l l') (S : Seated r α c b' Z g k q t) (hp : Leads (plc r α c t) β p) (hl : r.Looks t p)
    (hS : Snd w.1.col (plc r α c t) p) (hF : SeesFinal r α c t p) :
    ∃ γ : ℝ, 0 ≤ γ ∧ γ ≤ 1 ∧ tgt r α c (t + 1) p = partWay (plc r α c t p) (β, Z) γ ∧ (γ = 1 ∨ (δ / α) ^ 2 ≤ Service.sqDist (plc r α c t p) (tgt r α c (t + 1) p)) := by
  have D := O.duo
  obtain ⟨z, z'⟩ := in_of_snd D hS
  have tm := SevenLastMono.team_in D z z'
  obtain ⟨a, ha, Y, hF⟩ := hF
  obtain rfl := seat_level S D A tm hp hF
  refine absent_go tm D.even hp (D.look hl).2.2 (snd_no_home D hS) (O.no_wait ht) (fun γ m hm => ?_) ha hF ⟨g, (D.inner t S.foll.1).foll, sub_eq_zero.2 S.rest.1.1⟩ ?_
  · rcases D.third hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [not_out D.b0 z, not_out D.b0' z']
  · have fo : ∀ {j}, Foll w.1.n (plc r α c t j).1 → Fo r α c j := fun h => D.inner 0 (SevenLooseHalt.inner_of tm h)
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨b', l', D.lead' t, D.ne.symm, fun f hf => A.1 ▸ A.2 f (fo hf)⟩
    · exact ⟨b, l, D.lead t, D.ne, fun f hf => A.2 f (fo hf)⟩

/-- **One look of a leader in the view of a service that is not final**: its target is at most `1/3` below the height of the service, and not above it. -/
theorem serve_low (D : Duo r α c e b b' l l') (hp : Leads (plc r α c t) β p) (hl : r.Looks t p) (hS : Snd w.1.col (plc r α c t) p) (nf : ¬ SeesFinal r α c t p) {a : Fin w.1.m}
    (hI : InService w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) X) :
    (X - 1 / 3 ≤ (plc r α c t p).2 ∧ (plc r α c t p).2 ≤ X) ∧ X - 1 / 3 ≤ (tgt r α c (t + 1) p).2 ∧ (tgt r α c (t + 1) p).2 ≤ X := by
  obtain ⟨z, z'⟩ := in_of_snd D hS
  have tm := SevenLastMono.team_in D z z'
  obtain ⟨S, -⟩ := SevenSeenService.lead_look tm hp (D.look hl).2.2 hI nf
  obtain ⟨u1, u2⟩ := SevenLastMono.service_target tm D.even hp (D.look hl).2.2 hI nf
  obtain ⟨f, -, -, s, s', s0, s1, s0', s1', ex, ey, -⟩ := S.lead β p hp
  rw [Function.update_self] at ey
  have key : ∀ {v : ℝ}, 0 ≤ v → v ≤ 1 → X - 1 / 3 ≤ (onWay β X (signalFor w.1.col (plc r α c t) β X f) v).2 := fun {v} v0 v1 => by
    show X - 1 / 3 ≤ X + v * (X - Real.sin _ / 3 - X)
    have := Real.sin_le_one (ang w.1.n (palette w.1.col).card β (plc r α c t f).1 (rk (palette w.1.col) (w.1.col f)))
    nlinarith
  exact ⟨⟨by rw [ex]; exact key s0 s1, u1⟩, by rw [ey]; exact key s0' s1', u2⟩

/-- **One event keeps `l` `Tame`**; `hU`: `l'` is not above `U` when `l` reads a service. -/
theorem tame_next (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Apart r α c l l') (hu : Hues r α c) (F : Mostly r α c b H t) (C : Trio r α c b' g k q) (c1 : w.1.col k = w.1.col g)
    (c2 : w.1.col q = w.1.col g) (Q : Tame r α c b l H U t) (h0 : 0 ≤ offs b' (plc r α c t l').1)
    (hU : r.Looks t l → (plc r α c t l').2 = H ∨ (plc r α c t l').2 = topOf w g H → (plc r α c t l').2 ≤ U) : Tame r α c b l H U (t + 1) := by
  have D := O.duo
  have top : H ≤ topOf w g H := by unfold topOf; have : (0 : ℝ) ≤ rk (palette w.1.col) (w.1.col g) := Nat.cast_nonneg _; linarith
  rcases D.one t l with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e0, e1, hT⟩
  · have o : offs b (plc r α c (t + 1) l).1 = offs b (plc r α c t l).1 + β * (offs b (tgt r α c t l).1 - offs b (plc r α c t l).1) := by rw [e1]; exact offs_mix D.b0 _ _ _
    have h2 : (plc r α c (t + 1) l).2 = (plc r α c t l).2 + β * ((tgt r α c t l).2 - (plc r α c t l).2) := by rw [e1]; rfl
    unfold Tame
    rw [e2, o, h2]
    rcases le_or_gt 0 (offs b (tgt r α c t l).1) with a | a
    · exact .inr (.inl a)
    rcases Q with h | h | ⟨⟨h1, h2⟩, h3, h4⟩
    · exact .inl (by rcases b0.eq_or_lt with rfl | c0
                     · linarith
                     · nlinarith [mul_pos c0 (neg_pos.2 a), mul_nonneg (sub_nonneg.2 b1) (neg_pos.2 h).le])
    · exact absurd a (not_lt.2 h)
    · exact .inr (.inr ⟨⟨by nlinarith [mul_nonneg b0 (sub_nonneg.2 h3), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h1)],
        by nlinarith [mul_nonneg b0 (sub_nonneg.2 h4), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h2)]⟩, h3, h4⟩)
  unfold Tame
  rw [e1]
  rcases lt_or_ge (offs b (plc r α c t l).1) 0 with a | a
  · exact .inl a
  right
  by_cases hH : ∃ H, HomeX (plc r α c t) H
  · obtain ⟨H', β, -, b0, b1, ez⟩ := home_go D.n5 (D.lead t) hT hH
    left
    rw [ez]
    show 0 ≤ offs b ((plc r α c t l).1 + β * (b - (plc r α c t l).1))
    rw [offs_mix D.b0, offs_base D.b0]
    nlinarith [mul_nonneg (sub_nonneg.2 b1) a]
  by_cases hS : Snd w.1.col (plc r α c t) l
  swap
  · exact .inl ((le_min (by norm_num) a).trans (D.symm.bad_mono hl ⟨hH, hS⟩).1)
  by_cases hF : SeesFinal r α c t l
  · obtain ⟨γ, -, -, ez, -⟩ := final_aim O ht A (seat_of F D hu C c1 c2) (D.lead t) hl hS hF
    left
    have home : (plc r α c t l).1 = b := offs_inj D.b0 ((le_antisymm (in_of_snd D hS).1 a).trans (offs_base D.b0).symm)
    rw [ez]
    show 0 ≤ offs b ((plc r α c t l).1 + γ * (b - (plc r α c t l).1))
    rw [home, sub_self, mul_zero, add_zero, offs_base D.b0]
  · rcases kinds D hu F C h0 (D.lead t) hS with h | ⟨-, h, a', -, hI⟩
    · exact absurd h hF
    obtain ⟨⟨k1, k2⟩, k3, k4⟩ := serve_low D (D.lead t) hl hS hF hI
    have up := hU hl h
    have lo : H ≤ (plc r α c t l').2 := by rcases h with h | h <;> rw [h]; exact top
    exact .inr ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-! ## 3. The state that lasts -/

/-- **The state that lasts**: `Mostly`, place and target of `l'` are not inside, and `l` is `Tame`. -/
structure Kept (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H U : ℝ) (t : ℕ) : Prop where
  foll : Mostly r α c b H t
  side : 0 ≤ offs b' (plc r α c t l').1
  aim : 0 ≤ offs b' (tgt r α c t l').1
  tame : Tame r α c b l H U t

/-- **One event keeps `Kept`**, if `l'` does not read a service that is not final. -/
theorem Kept.next (K : Kept r α c b b' l l' H U t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hu : Hues r α c) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (C : Trio r α c b' g k q)
    (c1 : w.1.col k = w.1.col g) (c2 : w.1.col q = w.1.col g) (hU : r.Looks t l → (plc r α c t l').2 = H ∨ (plc r α c t l').2 = topOf w g H → (plc r α c t l').2 ≤ U)
    (good : r.Looks t l' → Snd w.1.col (plc r α c t) l' → SeesFinal r α c t l') (hE : r.EpochsBetween (blindEpochs J N) (t + 1) T) : Kept r α c b b' l l' H U (t + 1) := by
  have D := O.duo
  have tT : t ≤ T := (Nat.le_succ t).trans (epochs_le hE)
  obtain ⟨F, h0, a0, Q⟩ := K
  have side : 0 ≤ offs b' (plc r α c (t + 1) l').1 ∧ 0 ≤ offs b' (tgt r α c (t + 1) l').1 := by
    rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, hT⟩
    · rw [e2, e1]
      refine ⟨?_, a0⟩
      show 0 ≤ offs b' ((plc r α c t l').1 + β * ((tgt r α c t l').1 - (plc r α c t l').1))
      rw [offs_mix D.b0']
      nlinarith [mul_nonneg b0 a0, mul_nonneg (sub_nonneg.2 b1) h0]
    rw [e1]
    refine ⟨h0, ?_⟩
    by_cases hH : ∃ H, HomeX (plc r α c t) H
    · obtain ⟨H', β, -, b0, b1, ez⟩ := home_go D.n5 (D.lead' t) hT hH
      rw [ez]
      show 0 ≤ offs b' ((plc r α c t l').1 + β * (b' - (plc r α c t l').1))
      rw [offs_mix D.b0', offs_base D.b0']
      nlinarith [mul_nonneg (sub_nonneg.2 b1) h0]
    by_cases hS : Snd w.1.col (plc r α c t) l'
    swap
    · exact (le_min (by norm_num) h0).trans (D.bad_mono hl ⟨hH, hS⟩).1
    obtain ⟨γ, -, -, ez, -⟩ := final_aim O tT A (seat_of F D hu C c1 c2) (D.lead' t) hl hS (good hl hS)
    have home : (plc r α c t l').1 = b' := offs_inj D.b0' ((le_antisymm (in_of_snd D hS).2 h0).trans (offs_base D.b0').symm)
    rw [ez]
    show 0 ≤ offs b' ((plc r α c t l').1 + γ * (b' - (plc r α c t l').1))
    rw [home, sub_self, mul_zero, add_zero, offs_base D.b0']
  exact ⟨mostly_next O n8 hu hB hN hJ A F Q h0 a0 hE, side.1, side.2, tame_next O tT A hu F C c1 c2 Q h0 hU⟩

/-- **One event keeps `l'` at most as high as `H`**, if it has no good view. -/
theorem cap_next (D : Duo r α c e b b' l l') (gi : Fo r α c g) (gH : (plc r α c t g).2 = H) (h1 : (plc r α c t l').2 ≤ H) (h2 : (tgt r α c t l').2 ≤ H)
    (bl : r.Looks t l' → ¬ Snd w.1.col (plc r α c t) l') : (plc r α c (t + 1) l').2 ≤ H ∧ (tgt r α c (t + 1) l').2 ≤ H := by
  rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, hT⟩
  · rw [e2, e1]
    refine ⟨?_, h2⟩
    show (plc r α c t l').2 + β * ((tgt r α c t l').2 - (plc r α c t l').2) ≤ H
    nlinarith [mul_nonneg b0 (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h1)]
  rw [e1]
  refine ⟨h1, ?_⟩
  by_cases hH : ∃ H, HomeX (plc r α c t) H
  · obtain ⟨H', β, hx, b0, b1, ez⟩ := home_go D.n5 (D.lead' t) hT hH
    have e : H' = H := (hx.1 g (D.inner t gi)).symm.trans gH
    rw [ez, e]
    show (plc r α c t l').2 + β * (H - (plc r α c t l').2) ≤ H
    nlinarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h1)]
  · exact (D.bad_mono hl ⟨hH, bl hl⟩).2.trans h1

/-- One event keeps a follower below `H`. -/
theorem under_next (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hu : Hues r α c) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (K : Kept r α c b b' l l' H U t) (hE : r.EpochsBetween (blindEpochs J N) (t + 1) T) (hi : Fo r α c i)
    (h1 : (plc r α c t i).2 < X) (h2 : (tgt r α c t i).2 < X) : (plc r α c (t + 1) i).2 < X ∧ (tgt r α c (t + 1) i).2 < X := by
  rcases O.duo.one t i with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · rw [e1, e2]; exact ⟨mix_lt b0 b1 h1 h2, h2⟩
  · rw [e1]
    refine ⟨h1, ?_⟩
    rcases foll_down O n8 hu hB hN hJ A K.foll K.tame K.side K.aim hE hi hl with h | ⟨-, h⟩
    · rw [h]; exact h1
    · exact h.trans_lt h1

/-! ## 4. The first good look of `l'` -/

/-- **`l'` is not above `H` and a follower goes below `H`**: `l'` has a good view in time, and the state is still the same. -/
theorem good_comes (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hu : Hues r α c) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (C : Trio r α c b' g k q) (c1 : w.1.col k = w.1.col g) (c2 : w.1.col q = w.1.col g)
    (K : Kept r α c b b' l l' H H s) (cap : (plc r α c s l').2 ≤ H ∧ (tgt r α c s l').2 ≤ H) (hi : Fo r α c i) (lt : (tgt r α c s i).2 < H)
    (hE₁ : r.EpochsBetween (1 + blindEpochs J N) s T₁) (hE₂ : r.EpochsBetween (blindEpochs J N) T₁ T) :
    ∃ v, s ≤ v ∧ v ≤ T₁ ∧ Kept r α c b b' l l' H H v ∧ (plc r α c v l').2 ≤ H ∧ r.Looks v l' ∧ Snd w.1.col (plc r α c v) l' := by
  have D := O.duo
  have T1 := epochs_le hE₂
  have gH : ∀ {t}, Kept r α c b b' l l' H H t → (plc r α c t g).2 = H ∧ (tgt r α c t g).2 = H := fun K => (K.foll.holds D hu C).1
  have run : ∀ u, u ≤ T₁ → (∀ τ, s ≤ τ → τ < u → r.Looks τ l' → ¬ Snd w.1.col (plc r α c τ) l') →
      ∀ τ, s ≤ τ → τ ≤ u → Kept r α c b b' l l' H H τ ∧ (plc r α c τ l').2 ≤ H ∧ (tgt r α c τ l').2 ≤ H := by
    intro u hu' bl τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨K, cap⟩
    | succ τ hτ ih =>
      intro hh
      obtain ⟨K', k1, k2⟩ := ih (by omega)
      have b := bl τ hτ (by omega)
      exact ⟨K'.next O n8 hu hB hN hJ A C c1 c2 (fun _ _ => k1) (fun hl hS => absurd hS (b hl)) (epochs_earlier (by omega) hE₂), cap_next D C.foll.1 (gH K').1 k1 k2 b⟩
  by_cases ex : ∃ v, s ≤ v ∧ v ≤ T₁ ∧ r.Looks v l' ∧ Snd w.1.col (plc r α c v) l'
  · obtain ⟨a1, a2, a3, a4⟩ := Nat.find_spec ex
    obtain ⟨K', k1, -⟩ := run _ a2 (fun τ h1 h2 h3 h4 => Nat.find_min ex h2 ⟨h1, by omega, h3, h4⟩) _ a1 le_rfl
    exact ⟨_, a1, a2, K', k1, a3, a4⟩
  exfalso
  have bl : ∀ τ, s ≤ τ → τ ≤ T₁ → r.Looks τ l' → ¬ Snd w.1.col (plc r α c τ) l' := fun τ h1 h2 h3 h4 => ex ⟨τ, h1, h2, h3, h4⟩
  have all := run T₁ le_rfl fun τ h1 h2 => bl τ h1 h2.le
  obtain ⟨x, ⟨x', E, hx⟩, hE₁⟩ := epochs_add 1 hE₁
  have hx : x' ≤ x := hx
  have xT := epochs_le hE₁
  obtain ⟨v, v1, v2, -, v3, v4⟩ := SevenLooseCut.next_look D E i
  have low : ∀ τ, v ≤ τ → τ ≤ T₁ → (plc r α c τ i).2 < H ∧ (tgt r α c τ i).2 < H := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨by rw [v3]; exact lt, by rw [v4]; exact lt⟩
    | succ τ hτ ih =>
      intro hh
      obtain ⟨i1, i2⟩ := ih (by omega)
      exact under_next O n8 hu hB hN hJ A (all τ (by omega) (by omega)).1 (epochs_earlier (by omega) hE₂) hi i1 i2
  exact SevenLastHomeAlone.blind_over (O.mono T1) hB hN hJ (D.inner 0 C.foll.1)
    (fun τ h1 h2 ⟨H', hH⟩ => by
      have e1 := hH.1 g (D.inner τ C.foll.1)
      have e2 := hH.1 i (D.inner τ hi)
      rw [(gH (all τ (by omega) h2).1).1] at e1
      linarith [(low τ h1 h2).1])
    (fun τ h1 h2 => bl τ (by omega) h2) (fun τ h1 h2 => gH (all τ (by omega) h2).1) (epochs_earlier (by omega : v ≤ x) hE₁)

/-! ## 5. All followers on their rows -/

/-- **A service with no follower above its row is a final phase.** -/
theorem right_final {a : Fin w.1.m} (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) (hp : Leads (plc r α c t) β p) (low : ∀ f, Fo r α c f → (plc r α c t f).2 ≤ rowOf w.1.col Z f)
    (hI : InService w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) Z) : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) Z := by
  have right : ∀ v ∈ seenBy w.1.col (plc r α c t) p a, Foll w.1.n v.1.1 → Right (palette w.1.col) Z v := fun v hv hf => by
    have h := hI.2.1 v hv hf
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hv
    have jp : j ≠ p := ne_of tm hf hp
    have l1 : (plc r α c t j).2 ≤ row Z (rk (palette w.1.col) (w.1.col j)) := low j (D.inner 0 (SevenLooseHalt.inner_of tm hf))
    have l2 : row Z (rk (palette w.1.col) (w.1.col j)) < Z := by
      have : (0 : ℝ) ≤ rk (palette w.1.col) (w.1.col j) := Nat.cast_nonneg _
      unfold row; linarith
    simp only [jp, ite_false] at h ⊢
    rcases h with (h | h) | ⟨-, -, -, ⟨h, -⟩, -⟩
    · have h : (plc r α c t j).2 = Z := h
      linarith
    · exact h
    · have h : row Z (rk (palette w.1.col) (w.1.col j)) < (plc r α c t j).2 := h
      linarith
  refine ⟨fun v hv hf => ?_, fun β hβ v hv hw => .inr (.inr (.inr ⟨right, .inl (hI.2.2 β hβ v hv hw)⟩))⟩
  have h0 : off (palette w.1.col) Z v = 0 := sub_eq_zero.2 (right v hv hf)
  exact ⟨by rw [h0]; norm_num, fun h => absurd h0 h⟩

/-- **A good view when no follower is above its row** is of a final phase, or `l'` is at `(b', H)`. -/
theorem kinds_low (D : Duo r α c e b b' l l') (hu : Hues r α c) (F : Mostly r α c b H t) (C : Trio r α c b' g k q) (h0 : 0 ≤ offs b' (plc r α c t l').1)
    (low : ∀ f, Fo r α c f → (plc r α c t f).2 ≤ rowOf w.1.col (topOf w g H) f) (hp : Leads (plc r α c t) β p) (hS : Snd w.1.col (plc r α c t) p) :
    SeesFinal r α c t p ∨ plc r α c t l' = (b', H) := by
  obtain ⟨z, z'⟩ := in_of_snd D hS
  rcases kinds D hu F C h0 hp hS with h | ⟨h1, h2 | h2, a, ha, hI⟩
  · exact .inl h
  · exact .inr (Prod.ext h1 h2)
  · rw [h2] at hI
    exact .inl ⟨a, ha, _, right_final D (SevenLastMono.team_in D z z') hp low hI⟩

/-- A follower of the colour of `g` that is `Near` rests on `H`. -/
theorem near_at (C : Trio r α c b' g k q) (hu : Hues r α c) (h : SevenLastHomeOutLess.Near r α c H t f) (cf : w.1.col f = w.1.col g) : At r α c H t f := by
  refine h.2 (.inl ?_)
  by_cases gf : g = f
  · subst gf; exact (trio_two C hu).1
  obtain ⟨x, hx, ne⟩ : ∃ x, Fo r α c x ∧ w.1.col x ≠ w.1.col g := by
    obtain ⟨x, x', hx, hx', hc⟩ := hu
    by_cases h : w.1.col x = w.1.col g
    · exact ⟨x', hx', fun h' => hc (h.trans h'.symm)⟩
    · exact ⟨x, hx, h⟩
  exact ⟨g, x, gf, fun h => ne (by rw [h, cf]), C.foll.1, hx, ne.symm⟩

/-- On the base column `β`, between the lowest row and `Z`. -/
def Leg (w : SepWorld) (β Z : ℝ) (z : ℝ × ℝ) : Prop := z.1 = β ∧ floor w Z ≤ z.2 ∧ z.2 ≤ Z

theorem floor_top : floor w Z ≤ Z := Service.row_card_le _ _

theorem Leg.mix {z z' : ℝ × ℝ} (h : Leg w β Z z) (h' : Leg w β Z z') (b0 : 0 ≤ X) (b1 : X ≤ 1) : Leg w β Z (partWay z z' X) := by
  obtain ⟨i1, i2, i3⟩ := h
  obtain ⟨j1, j2, j3⟩ := h'
  refine ⟨?_, ?_, ?_⟩
  · show z.1 + X * (z'.1 - z.1) = β
    rw [i1, j1]; ring
  · show _ ≤ z.2 + X * (z'.2 - z.2)
    nlinarith [mul_nonneg b0 (sub_nonneg.2 j2), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 i2)]
  · show z.2 + X * (z'.2 - z.2) ≤ _
    nlinarith [mul_nonneg b0 (sub_nonneg.2 j3), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 i3)]

/-- **The target of `l'` is `Lost`**, all followers rest on their rows, there is no homecoming, and `l'` reads no service that is not final: over in time.  (`SevenLastHomeOutHalf.lost_ends` asks this of both leaders.) -/
theorem lost_over (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (calm : ∀ τ, s ≤ τ → τ ≤ T → ¬ ∃ H, HomeX (plc r α c τ) H) (R : Rows r α c Z s T)
    (good : ∀ τ, s ≤ τ → τ ≤ T → r.Looks τ l' → Snd w.1.col (plc r α c τ) l' → SeesFinal r α c τ l') (h : Lost b' (floor w Z) (tgt r α c s l')) (hE : r.EpochsBetween (1 + blindEpochs J N) s T) :
    False := by
  have D := O.duo
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  have hT := epochs_le hE
  obtain ⟨v, v1, v2, -, v3, v4⟩ := SevenLooseCut.next_look D E l'
  have blind : ∀ τ, s ≤ τ → τ ≤ T → Lost b' (floor w Z) (plc r α c τ l') → r.Looks τ l' → ¬ Snd w.1.col (plc r α c τ) l' := fun τ a1 a2 L hl hS => by
    obtain ⟨h1, h2, -⟩ := rows_view D n8 A (fun f hf => (R τ a1 a2 f hf).1) (D.lead' τ) hS (good τ a1 a2 hl hS) L.1
    rcases L.2 with h | h
    · linarith
    · rw [h1, offs_base D.b0'] at h; exact lt_irrefl _ h
  have run : ∀ τ, v ≤ τ → τ ≤ T → Lost b' (floor w Z) (plc r α c τ l') ∧ Lost b' (floor w Z) (tgt r α c τ l') := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨by rw [v3]; exact h, by rw [v4]; exact h⟩
    | succ τ hτ ih =>
      intro hh
      obtain ⟨i1, i2⟩ := ih (by omega)
      rcases D.one τ l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
      · rw [e1, e2]; exact ⟨i1.mix D.b0' i2 b0 b1, i2⟩
      · rw [e1]
        obtain ⟨m1, m2⟩ := D.bad_mono hl ⟨calm τ (by omega) (by omega), blind τ (by omega) (by omega) i1 hl⟩
        exact ⟨i1, (le_min (by norm_num) i1.1).trans m1, i1.2.imp (fun h => m2.trans_lt h) fun h => (lt_min (by norm_num) h).trans_le m1⟩
  obtain ⟨g, hg, -⟩ := third_foll D n8 l l
  exact SevenLastHomeAlone.blind_over O hB hN hJ (D.inner 0 hg) (fun τ a1 a2 => calm τ (by omega) a2) (fun τ a1 a2 hl => blind τ (by omega) a2 (run τ a1 a2).1 hl)
    (fun τ a1 a2 => R τ (by omega) a2 g hg) (epochs_earlier (by omega) hE)

/-- A place of a service stays one on the way to its end. -/
theorem reach_mix {S : GridView w.1.m} {z : ℝ × ℝ} (h : Reach w.1.n (palette w.1.col) S b Z z) (b0 : 0 ≤ β) (b1 : β ≤ 1) : Reach w.1.n (palette w.1.col) S b Z (partWay z (b, Z) β) := by
  have e1 : (partWay z (b, Z) β).1 = z.1 + β * (b - z.1) := rfl
  have e2 : (partWay z (b, Z) β).2 = z.2 + β * (Z - z.2) := rfl
  rcases h with h | ⟨q, hq, h1, h2, ⟨s, s0, s1, h3, h4⟩, h5⟩
  · left
    rw [h]; exact Prod.ext (by show b + β * (b - b) = b; ring) (by show Z + β * (Z - Z) = Z; ring)
  · refine .inr ⟨q, hq, h1, h2, ⟨(1 - β) * s, mul_nonneg (sub_nonneg.2 b1) s0, by nlinarith, ?_, ?_⟩, h5⟩
    · rw [e1, mul_assoc, ← h3]; ring
    · rw [e2, mul_assoc, ← h4]; ring

/-- **All followers on their rows, `l'` on its `Leg`, `l` on its `Leg` or at a place of a service**: every robot has a final view.  (`SevenLastHomeOutHalf.rows_good` asks both leaders to be on their base columns.) -/
theorem ray_good {a : Fin w.1.m} {x₀ : ℕ} (D : Duo r α c e b b' l l') (A : Apart r α c l l') (tm₀ : Team (plc r α c x₀) w.1.col e)
    (rows : ∀ f, Fo r α c f → (plc r α c t f).2 = rowOf w.1.col Z f) (same : ∀ f, Fo r α c f → plc r α c x₀ f = plc r α c t f) (leg' : Leg w b' Z (plc r α c t l')) (z : offs b (plc r α c t l).1 ≤ 0)
    (leg : Reach w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c x₀) l a) b Z (plc r α c t l) ∨ Leg w b Z (plc r α c t l)) (p : Fin w.1.n) :
    Snd w.1.col (plc r α c t) p ∧ SeesFinal r α c t p := by
  have z' : offs b' (plc r α c t l').1 ≤ 0 := by rw [leg'.1, offs_base D.b0']
  have tm := SevenLastMono.team_in D z z'
  have fo : ∀ {j}, Foll w.1.n (plc r α c t j).1 → Fo r α c j := fun h => D.inner 0 (SevenLooseHalt.inner_of tm h)
  have eq : ∀ j, (if j = p then w.1.col p else w.1.col j) = w.1.col j := fun j => by split_ifs with h; exacts [by rw [h], rfl]
  have right : ∀ v ∈ seenBy w.1.col (plc r α c t) p (w.1.col p), Foll w.1.n v.1.1 → Right (palette w.1.col) Z v := fun v hv hf => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hv
    show (plc r α c t j).2 = row Z (rk (palette w.1.col) (if j = p then w.1.col p else w.1.col j))
    rw [eq]; exact rows j (fo hf)
  have fin : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p (w.1.col p)) Z := by
    refine ⟨fun v hv hf => ?_, fun β hβ v hv hw => ?_⟩
    · have h0 : off (palette w.1.col) Z v = 0 := sub_eq_zero.2 (right v hv hf)
      exact ⟨by rw [h0]; norm_num, fun h => absurd h0 h⟩
    · obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hv
      have hq : Leads (plc r α c t) β q := ⟨hβ, hw⟩
      refine .inr (.inr (.inr ⟨right, ?_⟩))
      have away : ∀ v' ∈ seenBy w.1.col (plc r α c t) p (w.1.col p), Foll w.1.n v'.1.1 → v'.2 ≠ (if q = p then w.1.col p else w.1.col q) := fun v' hv' hf' => by
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hv'
        show (if j = p then w.1.col p else w.1.col j) ≠ (if q = p then w.1.col p else w.1.col q)
        rw [eq, eq, lead_col D A hq]
        exact A.2 j (fo hf')
      rcases D.third hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      swap
      · exact .inr ⟨away, leg'⟩
      rcases leg with h | h
      swap
      · exact .inr ⟨away, h⟩
      left
      rcases h with h | ⟨y, hy, h1, h2, h3, -⟩
      · exact .inl h
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
      have hj : Fo r α c j := D.inner 0 (SevenLooseHalt.inner_of tm₀ h1)
      have jl : j ≠ q := ne_of tm (D.inner t hj).foll hq
      refine .inr ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ j), (D.inner t hj).foll, ?_, ?_, fun v hv hf _ _ => right v hv hf⟩
      · have h2 : Own β (plc r α c x₀ j).1 := h2
        rw [same j hj] at h2; exact h2
      · simp only [jl, ite_false] at h3
        rw [same j hj] at h3
        simp only [eq]; exact h3
  refine ⟨⟨w.1.col p, mem_palette w.1.col p, fun β hβ v hv hw => ?_, Z, .inr fin⟩, w.1.col p, mem_palette w.1.col p, Z, fin⟩
  obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hv
  have hq : Leads (plc r α c t) β q := ⟨hβ, hw⟩
  refine ⟨tm.lead_near hq, ?_⟩
  rcases D.third hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [not_out D.b0 z, not_out D.b0' z']

/-- The epochs of `rows_serves`; `S` is `SevenStartEnds.size`. -/
def restEpochs (J N S : ℕ) : ℕ := blindEpochs J N + (1 + (1 + (blindEpochs J N + (43 * S + ((1 + blindEpochs J N) + ((1 + blindEpochs J N) + blindEpochs J N))))))

/-- **All followers exactly on their rows at a final look of `l'` from its end or below**, `l` anywhere and `Tame`: over in time, or `l'` reads a service from its end. -/
theorem rows_serves (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hu : Hues r α c) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (C : Trio r α c b' g k q) (hue : ∀ j, Fo r α c j → Own b' (plc r α c 0 j).1 → w.1.col j = w.1.col g)
    (K : Kept r α c b b' l l' H (topOf w g H) v) (hl : r.Looks v l') (hS : Snd w.1.col (plc r α c v) l') (hF : SeesFinal r α c v l')
    (hf : Fo r α c f) (L : FarUnder r α c H f v) (rf : rowOf w.1.col (topOf w g H) f ≤ H - 1) (exact₀ : ∀ j, Fo r α c j → (plc r α c v j).2 = rowOf w.1.col (topOf w g H) j)
    (hE : r.EpochsBetween (restEpochs J N (SevenStartEnds.size δ w.1)) v T) : ∃ τ, v ≤ τ ∧ τ ≤ T ∧ Mostly r α c b H τ ∧ Serves r α c b' l' H τ := by
  have D := O.duo
  have ρ0 : 0 < δ / α := div_pos D.pos (D.stay v).1
  by_contra no
  have noS : ∀ τ, v ≤ τ → τ ≤ T → Mostly r α c b H τ → ¬ Serves r α c b' l' H τ := fun τ h1 h2 h3 h4 => no ⟨τ, h1, h2, h3, h4⟩
  have c1 := hue k C.foll.2.1 C.own.2.1
  have c2 := hue q C.foll.2.2 C.own.2.2
  have top : H < topOf w g H := by
    have : (0 : ℝ) ≤ rk (palette w.1.col) (w.1.col g) := Nat.cast_nonneg _
    unfold topOf; linarith
  unfold restEpochs at hE
  obtain ⟨T₁, E₁, hE⟩ := epochs_add _ hE
  obtain ⟨U₁, ⟨U₁', G₁, g1⟩, hE⟩ := epochs_add 1 hE
  obtain ⟨T₂, ⟨T₂', G₂, g2⟩, hE⟩ := epochs_add 1 hE
  obtain ⟨T₃, E₃, hE⟩ := epochs_add _ hE
  obtain ⟨T₄, E₄, hE⟩ := epochs_add _ hE
  obtain ⟨Ta, E₅, hE⟩ := epochs_add _ hE
  obtain ⟨Tb, E₆, E₇⟩ := epochs_add _ hE
  have g1 : U₁' ≤ U₁ := g1
  have g2 : T₂' ≤ T₂ := g2
  have l1 := epochs_le E₁
  have l2 := G₁.1
  have l2' := G₂.1
  have l3 := epochs_le E₃
  have l4 := epochs_le E₄
  have l5 := epochs_le E₅
  have l6 := epochs_le E₆
  have l7 := epochs_le E₇
  -- what a leader reads
  have good : ∀ {t β p}, v ≤ t → t ≤ T → Kept r α c b b' l l' H (topOf w g H) t → (∀ j, Fo r α c j → (plc r α c t j).2 ≤ rowOf w.1.col (topOf w g H) j) → Leads (plc r α c t) β p →
      Snd w.1.col (plc r α c t) p → SeesFinal r α c t p ∨ plc r α c t l' = (b', H) := fun _ _ K low hp hS => kinds_low D hu K.foll C K.side low hp hS
  have good' : ∀ {t}, v ≤ t → t ≤ T → Kept r α c b b' l l' H (topOf w g H) t → (∀ j, Fo r α c j → (plc r α c t j).2 ≤ rowOf w.1.col (topOf w g H) j) → r.Looks t l' →
      Snd w.1.col (plc r α c t) l' → SeesFinal r α c t l' := fun {t} h1 h2 K low hl hS => by
    by_contra nf
    exact noS t h1 h2 K.foll ⟨⟨hl, hS⟩, (good h1 h2 K low (D.lead' t) hS).resolve_left nf, nf⟩
  have inv : ∀ t, v ≤ t → t ≤ Tb → Kept r α c b b' l l' H (topOf w g H) t ∧ FarUnder r α c H f t ∧
      ∀ j, Fo r α c j → (plc r α c t j).2 ≤ rowOf w.1.col (topOf w g H) j ∧ (tgt r α c t j).2 ≤ rowOf w.1.col (topOf w g H) j := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      refine fun _ => ⟨K, L, fun j hj => ⟨(exact₀ j hj).le, ?_⟩⟩
      rcases K.foll j hj with h | h
      · have cj : w.1.col j = w.1.col g := one_hue (x := plc r α c v) (Z := topOf w g H) (by unfold gap; rw [exact₀ j hj, sub_self]; norm_num) (by unfold gap; rw [exact₀ g C.foll.1, sub_self]; norm_num)
          (by rw [(K.foll.holds D hu C).1.1]; exact h.1.1)
        have := near_at C hu h cj
        exact (this.2.trans this.1.symm).trans_le (exact₀ j hj).le
      · exact h.2.1.trans (exact₀ j hj).le
    | succ t ht ih =>
      intro hh
      obtain ⟨K, L, R⟩ := ih (by omega)
      have E := epochs_earlier hh E₇
      have K' := K.next O n8 hu hB hN hJ A C c1 c2 (fun _ h => h.elim (fun h => h.le.trans top.le) le_of_eq) (good' ht (by omega) K fun j hj => (R j hj).1) E
      refine ⟨K', L.next D hf K'.foll, fun j hj => ?_⟩
      obtain ⟨i1, i2⟩ := R j hj
      rcases D.one t j with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
      · rw [e1, e2]
        refine ⟨?_, i2⟩
        show (plc r α c t j).2 + β * ((tgt r α c t j).2 - (plc r α c t j).2) ≤ _
        nlinarith [mul_nonneg b0 (sub_nonneg.2 i2), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 i1)]
      · rw [e1]
        refine ⟨i1, ?_⟩
        rcases foll_down O n8 hu hB hN hJ A K.foll K.tame K.side K.aim E hj hl with h | ⟨-, h⟩
        · rw [h]; exact i1
        · exact h.trans i1
  have gH : ∀ t, v ≤ t → t ≤ Tb → At r α c H t g := fun t h1 h2 => ((inv t h1 h2).1.foll.holds D hu C).1
  have calm : ∀ t, v ≤ t → t ≤ Tb → ¬ ∃ H, HomeX (plc r α c t) H := fun t h1 h2 ⟨H', hH⟩ => by
    have e1 := hH.1 g (D.inner t C.foll.1)
    have e2 := hH.1 f (D.inner t hf)
    rw [(gH t h1 h2).1] at e1
    linarith [(inv t h1 h2).2.1.1]
  -- no follower gets a target below its row
  have aims : ∀ t, v ≤ t → t ≤ Ta → ∀ j, Fo r α c j → (tgt r α c t j).2 = rowOf w.1.col (topOf w g H) j := by
    intro t h1 h2 j hj
    refine le_antisymm ((inv t h1 (by omega)).2.2 j hj).2 (not_lt.1 fun lt => ?_)
    obtain ⟨x, ⟨x', E, hx⟩, hE'⟩ := epochs_add 1 (epochs_earlier h2 E₆)
    have hx : x' ≤ x := hx
    have xT := epochs_le hE'
    obtain ⟨y, y1, y2, -, y3, y4⟩ := SevenLooseCut.next_look D E j
    have low : ∀ τ, y ≤ τ → τ ≤ Tb → (plc r α c τ j).2 < rowOf w.1.col (topOf w g H) j ∧ (tgt r α c τ j).2 < rowOf w.1.col (topOf w g H) j := by
      intro τ hτ
      induction τ, hτ using Nat.le_induction with
      | base => exact fun _ => ⟨by rw [y3]; exact lt, by rw [y4]; exact lt⟩
      | succ τ hτ ih =>
        intro hh
        obtain ⟨i1, i2⟩ := ih (by omega)
        exact under_next O n8 hu hB hN hJ A (inv τ (by omega) (by omega)).1 (epochs_earlier hh E₇) hj i1 i2
    refine SevenLastHomeAlone.blind_over (O.mono l7) hB hN hJ (D.inner 0 C.foll.1) (fun τ a1 a2 => calm τ (by omega) a2) (fun τ a1 a2 hl hS => ?_) (fun τ a1 a2 => gH τ (by omega) a2)
      (epochs_earlier (by omega : y ≤ x) hE')
    obtain ⟨K, -, R⟩ := inv τ (by omega) a2
    obtain ⟨a, -, Y, hF⟩ := good' (by omega) (by omega) K (fun j hj => (R j hj).1) hl hS
    obtain ⟨z, z'⟩ := in_of_snd D hS
    have tm := SevenLastMono.team_in D z z'
    obtain rfl := seat_level (seat_of K.foll D hu C c1 c2) D A tm (D.lead' τ) hF
    have lt := (low τ a1 a2).1
    rcases (off_lead D A tm (D.lead' τ) hF hj lt.ne).2.2 with ⟨-, o⟩ | ⟨h, -⟩
    · rw [D.column τ (D.inner 0 hj)] at o
      have cj := hue j hj o
      have := (near_at C hu (K.foll.near D hj o) cj).1
      rw [row_topOf cj, this] at lt
      exact lt_irrefl _ lt
    · exact lt_asymm lt h
  have R : Rows r α c (topOf w g H) v Ta := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ j hj => ⟨exact₀ j hj, aims v le_rfl (by omega) j hj⟩
    | succ t ht ih =>
      intro hh j hj
      obtain ⟨i1, i2⟩ := ih (by omega) j hj
      refine ⟨?_, aims _ (by omega) hh j hj⟩
      rcases D.one t j with ⟨β, -, -, e1, -⟩ | ⟨-, -, e1, -⟩
      · rw [e1]
        show (plc r α c t j).2 + β * ((tgt r α c t j).2 - (plc r α c t j).2) = _
        rw [i1, i2]; ring
      · rw [e1]; exact i1
  have Rm : ∀ {t}, v ≤ t → t ≤ Ta → ∀ j, Fo r α c j → (plc r α c t j).2 = rowOf w.1.col (topOf w g H) j := fun h1 h2 j hj => (R _ h1 h2 j hj).1
  have fin' : ∀ t, v ≤ t → t ≤ Ta → r.Looks t l' → Snd w.1.col (plc r α c t) l' → SeesFinal r α c t l' := fun t h1 h2 hl hS =>
    good' h1 (by omega) (inv t h1 (by omega)).1 (fun j hj => (Rm h1 h2 j hj).le) hl hS
  have aim : ∀ {t β p}, v ≤ t → t ≤ Ta → Leads (plc r α c t) β p → r.Looks t p → Snd w.1.col (plc r α c t) p → SeesFinal r α c t p → ∃ γ : ℝ, 0 ≤ γ ∧ γ ≤ 1 ∧
      tgt r α c (t + 1) p = partWay (plc r α c t p) (β, topOf w g H) γ ∧ (γ = 1 ∨ (δ / α) ^ 2 ≤ Service.sqDist (plc r α c t p) (tgt r α c (t + 1) p)) := fun h1 h2 hp hl hS hF =>
    final_aim O (by omega) A (seat_of (inv _ h1 (by omega)).1.foll D hu C c1 c2) hp hl hS hF
  -- `l'` stays on its `Leg`
  have legs : ∀ t, v ≤ t → t ≤ T₄ → Leg w b' (topOf w g H) (plc r α c t l') ∧ Leg w b' (topOf w g H) (tgt r α c t l') := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      intro _
      have := rows_view D n8 A exact₀ (D.lead' v) hS hF K.side
      exact ⟨this, by rw [(D.look hl).1]; exact this⟩
    | succ t ht ih =>
      intro hh
      obtain ⟨i1, i2⟩ := ih (by omega)
      rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
      · rw [e1, e2]; exact ⟨i1.mix i2 b0 b1, i2⟩
      rw [e1]
      refine ⟨i1, ?_⟩
      by_cases hS : Snd w.1.col (plc r α c t) l'
      · obtain ⟨γ, a0, a1, ez, -⟩ := aim ht (by omega) (D.lead' t) hl hS (fin' t ht (by omega) hl hS)
        rw [ez]
        exact i1.mix ⟨rfl, floor_top, le_rfl⟩ a0 a1
      · have m2 := (D.bad_mono hl ⟨calm t ht (by omega), hS⟩).2
        have o := (inv (t + 1) (by omega) (by omega)).1.aim
        have nl : ¬ Lost b' (floor w (topOf w g H)) (tgt r α c (t + 1) l') := fun h =>
          lost_over (O.mono (by omega : Ta ≤ T)) n8 hB hN hJ A (fun τ a1 a2 => calm τ (by omega) (by omega)) (fun τ a1 a2 => R τ (by omega) a2) (fun τ a1 a2 => fin' τ (by omega) a2) h
            (epochs_earlier hh E₅)
        unfold Lost at nl
        push Not at nl
        obtain ⟨n1, n2⟩ := nl o
        exact ⟨offs_inj D.b0' ((le_antisymm n2 o).trans (offs_base D.b0').symm), n1, m2.trans i1.2.2⟩
  -- from `H` on `l'` has only good looks
  have high : ∀ t, v ≤ t → t + 1 ≤ T₄ → r.Looks t l' → H ≤ (plc r α c t l').2 → Snd w.1.col (plc r α c t) l' := fun t h1 h2 hl hh => by
    by_contra hS
    have pf := Rm h1 (by omega) f hf
    have out := high_out D.n5 (D.lead' t) D.b0' ρ0 (D.look hl).2.2 (calm t h1 (by omega)) (O.no_wait (by omega)) hS (by rw [(legs t h1 (by omega)).1.1]; exact offs_base D.b0') (D.inner t hf) (by rw [pf]; linarith)
    rw [(legs (t + 1) (by omega) h2).2.1, offs_base D.b0'] at out
    exact lt_irrefl _ out
  have rise : ∀ t, v ≤ t → t ≤ T₄ → (plc r α c t l').2 < H ∨ (plc r α c t l').2 ≤ (tgt r α c t l').2 := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => .inr (by rw [(D.look hl).1])
    | succ t ht ih =>
      intro hh
      rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
      · have e : (plc r α c (t + 1) l').2 = (plc r α c t l').2 + β * ((tgt r α c t l').2 - (plc r α c t l').2) := by rw [e1]; rfl
        rw [e2, e]
        rcases le_or_gt (plc r α c t l').2 (tgt r α c t l').2 with h | h
        · exact .inr (by nlinarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h)])
        · have := (ih (by omega)).resolve_right (not_le.2 h)
          exact .inl (by nlinarith [mul_nonneg b0 (sub_nonneg.2 h.le)])
      rw [e1]
      rcases lt_or_ge (plc r α c t l').2 H with h | h
      · exact .inl h
      have hS := high t ht hh hl h
      obtain ⟨γ, a0, a1, ez, -⟩ := aim ht (by omega) (D.lead' t) hl hS (fin' t ht (by omega) hl hS)
      right
      rw [ez]
      show _ ≤ (plc r α c t l').2 + γ * (topOf w g H - (plc r α c t l').2)
      nlinarith [mul_nonneg a0 (sub_nonneg.2 (legs t ht (by omega)).1.2.2)]
  have up : ∀ {u}, v ≤ u → H < (plc r α c u l').2 → ∀ t, u ≤ t → t ≤ T₄ → H < (plc r α c t l').2 := by
    intro u hv hu' t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => hu'
    | succ t ht ih =>
      intro hh
      have i := ih (by omega)
      have k := (rise t (by omega) (by omega)).resolve_left (not_lt.2 i.le)
      rcases D.one t l' with ⟨β, b0, -, e1, -⟩ | ⟨-, -, e1, -⟩
      · rw [e1]
        show H < (plc r α c t l').2 + β * ((tgt r α c t l').2 - (plc r α c t l').2)
        nlinarith [mul_nonneg b0 (sub_nonneg.2 k)]
      · rw [e1]; exact i
  -- `l` has a final look in time, if `l'` is not on `H` meanwhile
  have seek : ∀ {u u'}, v ≤ u → u' ≤ T₄ → r.EpochsBetween (blindEpochs J N) u u' → (∀ t, u ≤ t → t ≤ u' → (plc r α c t l').2 ≠ H) →
      ∃ x, u ≤ x ∧ x ≤ u' ∧ r.Looks x l ∧ Snd w.1.col (plc r α c x) l ∧ SeesFinal r α c x l := by
    intro u u' h1 h2 E ne
    by_contra no
    refine SevenLastHomeAlone.blind_over (O.mono (by omega : u' ≤ T)).symm hB.symm hN hJ (D.inner 0 C.foll.1) (fun τ a1 a2 => calm τ (by omega) (by omega)) (fun τ a1 a2 hl hS => ?_)
      (fun τ a1 a2 => gH τ (by omega) (by omega)) E
    rcases good (by omega) (by omega) (inv τ (by omega) (by omega)).1 (fun j hj => (Rm (by omega) (by omega) j hj).le) (D.lead τ) hS with h | h
    · exact no ⟨τ, a1, a2, hl, hS, h⟩
    · exact ne τ a1 a2 (by rw [h])
  obtain ⟨x₀, x1, x2, hlx, hSx, hFx⟩ : ∃ x, v ≤ x ∧ x ≤ T₃ ∧ r.Looks x l ∧ Snd w.1.col (plc r α c x) l ∧ SeesFinal r α c x l := by
    by_cases ne : ∀ t, v ≤ t → t ≤ T₁ → (plc r α c t l').2 ≠ H
    · obtain ⟨x, h1, h2, h3⟩ := seek le_rfl (by omega) E₁ ne
      exact ⟨x, h1, by omega, h3⟩
    push Not at ne
    obtain ⟨t₁, a1, a2, a3⟩ := ne
    have k := (rise t₁ a1 (by omega)).resolve_left (by rw [a3]; exact lt_irrefl _)
    rw [a3] at k
    obtain ⟨y, y1, y2, yl, y3, -⟩ := SevenLooseCut.next_look D (⟨a2.trans G₁.1, fun i => by
      obtain ⟨m, m', h1, h2⟩ := G₁.2 i
      exact ⟨m, m', a2.trans h1, h2⟩⟩ : r.Epoch t₁ U₁') l'
    have hy : H ≤ (plc r α c y l').2 := by rw [y3]; exact k
    have yS := high y (by omega) (by omega) yl hy
    obtain ⟨γ, b0, b1, ez, far⟩ := aim (by omega) (by omega) (D.lead' y) yl yS (fin' y (by omega) (by omega) yl yS)
    have hz : H < (tgt r α c (y + 1) l').2 := by
      have leg := (legs y (by omega) (by omega)).1
      have e2 : (tgt r α c (y + 1) l').2 = (plc r α c y l').2 + γ * (topOf w g H - (plc r α c y l').2) := by rw [ez]; rfl
      rw [e2]
      rcases far with rfl | far
      · linarith
      rcases hy.lt_or_eq with h | h
      · nlinarith [mul_nonneg b0 (sub_nonneg.2 leg.2.2)]
      · have γ0 : 0 < γ := by
          refine lt_of_le_of_ne b0 fun h0 => ?_
          rw [ez, ← h0, SevenRowGroups.part_zero] at far
          unfold Service.sqDist at far
          nlinarith [pow_pos ρ0 2]
        rw [← h]
        nlinarith [mul_pos γ0 (sub_pos.2 top)]
    obtain ⟨x, h1, h2, -, h3, -⟩ := SevenLooseCut.next_look D (⟨(show y + 1 ≤ U₁ by omega).trans G₂.1, fun i => by
      obtain ⟨m, m', h1, h2⟩ := G₂.2 i
      exact ⟨m, m', (show y + 1 ≤ U₁ by omega).trans h1, h2⟩⟩ : r.Epoch (y + 1) T₂') l'
    have hx : H < (plc r α c x l').2 := by rw [h3]; exact hz
    obtain ⟨x', k1, k2, k3⟩ := seek (by omega) l4 E₃ fun t a1 a2 => (up (by omega) hx t (by omega) (by omega)).ne'
    exact ⟨x', by omega, k2, k3⟩
  -- from this look on `l` is on the way to its end, and every robot has a final view
  obtain ⟨zx, zx'⟩ := in_of_snd D hSx
  have tmx := SevenLastMono.team_in D zx zx'
  have xR := Rm x1 (by omega)
  obtain ⟨a, -, Y, hFa⟩ := id hFx
  obtain rfl := rows_height D n8 A tmx xR (D.lead x₀) hFa
  have way₀ : Reach w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c x₀) l a) b (topOf w g H) (plc r α c x₀ l) ∨ Leg w b (topOf w g H) (plc r α c x₀ l) := by
    by_cases home : (plc r α c x₀ l).1 = b
    · exact .inr (rows_view D n8 A xR (D.lead x₀) hSx hFx (by rw [home, offs_base D.b0]))
    have lp := hFa.2 b (D.lead x₀).1 _ (Finset.mem_image_of_mem (fun j => (plc r α c x₀ j, if j = l then a else w.1.col j)) (Finset.mem_univ l)) (D.lead x₀).2
    rcases lp with h | h | h | ⟨-, h | h⟩
    · exact absurd h.2.1 home
    · exact absurd (congrArg Prod.fst h) home
    · exact absurd h.1 home
    · exact .inl h
    · exact absurd h.2.1 home
  have wayM : ∀ {z : ℝ × ℝ}, (∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ z = partWay (plc r α c x₀ l) (b, topOf w g H) β) → offs b z.1 ≤ 0 ∧
      (Reach w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c x₀) l a) b (topOf w g H) z ∨ Leg w b (topOf w g H) z) := by
    rintro z ⟨β, b0, b1, rfl⟩
    constructor
    · show offs b ((plc r α c x₀ l).1 + β * (b - (plc r α c x₀ l).1)) ≤ 0
      rw [offs_mix D.b0, offs_base D.b0]
      nlinarith [mul_nonneg (sub_nonneg.2 b1) (neg_nonneg.2 zx)]
    · exact way₀.imp (fun h => reach_mix h b0 b1) fun h => h.mix ⟨rfl, floor_top, le_rfl⟩ b0 b1
  have same : ∀ t, x₀ ≤ t → t ≤ Ta → ∀ j, Fo r α c j → plc r α c x₀ j = plc r α c t j := fun t h1 h2 j hj =>
    Prod.ext ((D.column x₀ (D.inner 0 hj)).trans (D.column t (D.inner 0 hj)).symm) ((xR j hj).trans (Rm (by omega) h2 j hj).symm)
  have fine : ∀ t, x₀ ≤ t → t ≤ T₄ → (∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ plc r α c t l = partWay (plc r α c x₀ l) (b, topOf w g H) β) → ∀ p, Snd w.1.col (plc r α c t) p ∧ SeesFinal r α c t p :=
    fun t h1 h2 h => ray_good D A tmx (Rm (by omega) (by omega)) (same t h1 (by omega)) (legs t (by omega) h2).1 (wayM h).1 (wayM h).2
  have way : ∀ t, x₀ ≤ t → t ≤ T₄ → (∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ plc r α c t l = partWay (plc r α c x₀ l) (b, topOf w g H) β) ∧
      ∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ tgt r α c t l = partWay (plc r α c x₀ l) (b, topOf w g H) β := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      intro _
      have h : ∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ plc r α c x₀ l = partWay (plc r α c x₀ l) (b, topOf w g H) β := ⟨0, le_rfl, zero_le_one, SevenRowGroups.part_zero.symm⟩
      exact ⟨h, by rw [(D.look hlx).1]; exact h⟩
    | succ t ht ih =>
      intro hh
      obtain ⟨i1, i2⟩ := ih (by omega)
      rcases D.one t l with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
      · rw [e1, e2]
        refine ⟨?_, i2⟩
        obtain ⟨β₁, p0, p1, h1⟩ := i1
        obtain ⟨β₂, q0, q1, h2⟩ := i2
        refine ⟨β₁ + β * (β₂ - β₁), by nlinarith [mul_nonneg b0 q0, mul_nonneg (sub_nonneg.2 b1) p0], by nlinarith [mul_nonneg b0 (sub_nonneg.2 q1), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 p1)], ?_⟩
        rw [h1, h2]
        unfold partWay
        exact Prod.ext (by dsimp only; ring) (by dsimp only; ring)
      · rw [e1]
        refine ⟨i1, ?_⟩
        obtain ⟨hS, hF⟩ := fine t ht (by omega) i1 l
        obtain ⟨γ, a0, a1, ez, -⟩ := aim (by omega) (by omega) (D.lead t) hl hS hF
        obtain ⟨β₁, p0, p1, h1⟩ := i1
        refine ⟨β₁ + γ * (1 - β₁), by nlinarith [mul_nonneg a0 (sub_nonneg.2 p1)], by nlinarith [mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 p1)], ?_⟩
        rw [ez, h1]
        unfold partWay
        exact Prod.ext (by dsimp only; ring) (by dsimp only; ring)
  obtain ⟨x, hx, hO⟩ := SevenSeenService.over_of_final D.pos n8 D.even D.two D.adm O.frame (epochs_earlier x2 E₄)
    (fun q τ m1 m2 _ => SevenMixed.Duo.sees_iff.2 (.inr (fine τ m1 m2.le (way τ m1 m2.le).1 q).1))
    (fun τ m1 m2 β p hp => by
      rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨not_out D.b0 (wayM (way τ m1 m2).1).1, not_out D.b0 (wayM (way τ m1 m2).2).1⟩
      · exact ⟨not_out D.b0' (by rw [(legs τ (by omega) m2).1.1, offs_base D.b0']), not_out D.b0' (by rw [(legs τ (by omega) m2).2.1, offs_base D.b0'])⟩)
    (fun τ m1 m2 β p _ _ => (fine τ m1 m2.le (way τ m1 m2.le).1 p).2)
  exact O.opn x (by omega) hO

/-! ## 6. From a final look of `l'` -/

/-- The epochs of `final_serves`; `S` is `SevenStartEnds.size`. -/
def finalEpochs (J N S : ℕ) : ℕ := restEpochs J N S + serveEpochs J N S

/-- **`l'` reads a final phase from its base column, not above `H`**, `l` anywhere and `Tame`: over in time, or `l'` reads a service from its end. -/
theorem final_serves (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hu : Hues r α c) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (K : Kept r α c b b' l l' H H v) (hl : r.Looks v l') (hS : Snd w.1.col (plc r α c v) l')
    (hF : SeesFinal r α c v l') (hE : r.EpochsBetween (finalEpochs J N (SevenStartEnds.size δ w.1)) v T) : ∃ τ, v ≤ τ ∧ τ ≤ T ∧ Mostly r α c b H τ ∧ Serves r α c b' l' H τ := by
  have D := O.duo
  have F := K.foll
  obtain ⟨g, k, q, C⟩ := trio_ex D n8
  have gH : (plc r α c v g).2 = H := (F.holds D hu C).1.1
  have hL := D.lead' v
  obtain ⟨a, ha, Y, hFa⟩ := id hF
  obtain ⟨f, hf, L⟩ := deep_ex F D n8 hu hL hFa
  have hue : ∀ j, Fo r α c j → Own b' (plc r α c 0 j).1 → w.1.col j = w.1.col g := fun j hj oj =>
    one_hue (gap_final D hL hFa hj) (gap_final D hL hFa C.foll.1) (by rw [gH]; exact (F.near D hj oj).1.1)
  have c1 := hue k C.foll.2.1 C.own.2.1
  have c2 := hue q C.foll.2.2 C.own.2.2
  obtain ⟨z, z'⟩ := in_of_snd D hS
  have tm := SevenLastMono.team_in D z z'
  obtain rfl := seat_level (seat_of F D hu C c1 c2) D A tm hL hFa
  have top : H < topOf w g H := by
    have : (0 : ℝ) ≤ rk (palette w.1.col) (w.1.col g) := Nat.cast_nonneg _
    unfold topOf; linarith
  have rf : rowOf w.1.col (topOf w g H) f ≤ H - 1 := by
    have n1 := (abs_le.1 (near_final D hL hFa hf)).1
    have lt : rowOf w.1.col (topOf w g H) f < H := by linarith [L.1]
    unfold rowOf row topOf at lt ⊢
    have : (rk (palette w.1.col) (w.1.col g) : ℝ) < rk (palette w.1.col) (w.1.col f) := by linarith
    have : (rk (palette w.1.col) (w.1.col g) : ℝ) + 1 ≤ rk (palette w.1.col) (w.1.col f) := by exact_mod_cast this
    linarith
  by_cases ex : ∀ j, Fo r α c j → (plc r α c v j).2 = rowOf w.1.col (topOf w g H) j
  · exact rows_serves O n8 hu hB hN hJ A C hue ⟨F, K.side, K.aim, K.tame.mono top.le⟩ hl hS hF hf L rf ex (epochs_fewer hE (Nat.le_add_right _ _))
  -- a follower `j` is off its row: `l` is at its end
  push Not at ex
  obtain ⟨j, hj, ne⟩ := ex
  have jl : j ≠ l' := ne_of tm (D.inner v hj).foll hL
  have ll : l ≠ l' := fun h => D.ne (wide_unique D.n5 (D.lead v).1 hL.1 (h ▸ (D.lead v).2) hL.2)
  have mem : ∀ i, (plc r α c v i, if i = l' then a else w.1.col i) ∈ seenBy w.1.col (plc r α c v) l' a := fun i =>
    Finset.mem_image_of_mem (fun i => (plc r α c v i, if i = l' then a else w.1.col i)) (Finset.mem_univ i)
  have turn := ((hFa.1 _ (mem j) (D.inner v hj).foll).2 (by
    simp only [jl, ite_false]
    exact sub_ne_zero.2 ne)).2.2 b (D.lead v).1 _ (mem l) (D.lead v).2
  simp only [jl, ll, ite_false] at turn
  have noP : ¬ Placed w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c v) l' a) b (topOf w g H) (plc r α c v l, w.1.col l) := by
    rintro ⟨⟨y, hy, h1, h2⟩, -⟩
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
    simp only [ne_of tm h1 hL, ite_false] at h2
    exact A.2 i (D.inner 0 (SevenLooseHalt.inner_of tm h1)) h2
  have at_end : plc r α c v l = (b, topOf w g H) := by
    rcases lt_trichotomy (w.1.col l) (w.1.col j) with h | h | h
    · exact absurd (turn.2.1 h) noP
    · exact absurd h.symm (A.2 j hj)
    · exact (turn.2.2 h).resolve_left noP
  have Fr : Free r α c b b' l l' v := by
    refine ⟨⟨by rw [at_end]; exact (offs_base D.b0).ge, ?_⟩, K.side, K.aim⟩
    rcases K.tame with h | h | ⟨⟨-, h⟩, -⟩
    · rw [at_end] at h
      exact absurd h (by rw [offs_base D.b0]; exact lt_irrefl _)
    · exact h
    · rw [at_end] at h
      exact absurd h (not_le.2 top)
  exact free_serves O n8 hu hB hN hJ A Fr F C c1 c2 hf L rf (epochs_fewer hE (Nat.le_add_left _ _))

/-! ## 7. From `Ripe` -/

/-- **The leader `l` enters on an old target**: its place is not inside, its target is inside, and place and target are not both between `H - 1/3` and `H`. -/
def Enters (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (l : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop :=
  0 ≤ offs b (plc r α c t l).1 ∧ offs b (tgt r α c t l).1 < 0 ∧
    ¬ ((H - 1 / 3 ≤ (plc r α c t l).2 ∧ (plc r α c t l).2 ≤ H) ∧ H - 1 / 3 ≤ (tgt r α c t l).2 ∧ (tgt r α c t l).2 ≤ H)

theorem tame_or_enters : Tame r α c b l H H t ∨ Enters r α c b l H t := by
  by_cases h1 : offs b (plc r α c t l).1 < 0
  · exact .inl (.inl h1)
  by_cases h2 : 0 ≤ offs b (tgt r α c t l).1
  · exact .inl (.inr (.inl h2))
  by_cases h3 : (H - 1 / 3 ≤ (plc r α c t l).2 ∧ (plc r α c t l).2 ≤ H) ∧ H - 1 / 3 ≤ (tgt r α c t l).2 ∧ (tgt r α c t l).2 ≤ H
  · exact .inl (.inr (.inr h3))
  · exact .inr ⟨not_lt.1 h1, not_le.1 h2, h3⟩

/-- The epochs of `inner_serves`; `S` is `SevenStartEnds.size`. -/
def innerEpochs (J N S : ℕ) : ℕ := 1 + ((1 + blindEpochs J N) + finalEpochs J N S)

/-- **From `Ripe`, the leaders `Apart`, `l` inside or not, but not entering on an old target**: over in time, or `l'` looks from its end and reads a service.  (`SevenLastHomeOutRipe.ripe_serves` asks that no leader is inside.) -/
theorem inner_serves (h : Ripe r α c b b' l l' H s) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (Q : Tame r α c b l H H s) (hE : r.EpochsBetween (innerEpochs J N (SevenStartEnds.size δ w.1)) s T) :
    ∃ τ, s ≤ τ ∧ τ ≤ T ∧ Mostly r α c b H τ ∧ Serves r α c b' l' H τ := by
  have D := O.duo
  have hu := h.blot.stain.hues
  have F := h.blot.stain.foll
  obtain ⟨home', low'⟩ := h.blot.stain.base
  have h0 : 0 ≤ offs b' (plc r α c s l').1 := by rw [home', offs_base D.b0']
  have sT := epochs_le hE
  unfold innerEpochs at hE
  obtain ⟨g, k, q, C⟩ := trio_ex D n8
  have gH : (plc r α c s g).2 = H := (F.holds D hu C).1.1
  have top : H < topOf w g H := by
    have : (0 : ℝ) ≤ rk (palette w.1.col) (w.1.col g) := Nat.cast_nonneg _
    unfold topOf; linarith
  by_cases now : r.Looks s l' ∧ Snd w.1.col (plc r α c s) l'
  · obtain ⟨hl, hS⟩ := now
    by_cases hF : SeesFinal r α c s l'
    · exact final_serves O n8 hu hB hN hJ A ⟨F, h0, by rw [(D.look hl).1]; exact h0, Q⟩ hl hS hF (epochs_fewer hE (by omega))
    · rcases kinds D hu F C h0 (D.lead' s) hS with h | ⟨-, h | h, -⟩
      · exact absurd h hF
      · exact ⟨s, le_rfl, sT, F, ⟨hl, hS⟩, Prod.ext home' h, hF⟩
      · rw [h] at low'; exact absurd low' (not_le.2 top)
  rcases h.who with hn | ⟨hp, i, a, X, ⟨inn, hl, ne⟩, V⟩
  · exact absurd hn now
  have hi : Fo r α c i := D.inner 0 inn
  obtain ⟨a0, a1⟩ : 0 ≤ offs b' (tgt r α c s l').1 ∧ (tgt r α c s l').2 ≤ H := by
    rcases h.blot.stain.why with ⟨hr, -⟩ | ⟨S, -⟩
    · rw [hr.2]; exact ⟨(offs_base D.b0').ge, le_rfl⟩
    · exact ⟨S.2.1, le_of_lt S.2.2⟩
  obtain ⟨x, ⟨x', E, hx⟩, hE⟩ := epochs_add 1 hE
  have hx : x' ≤ x := hx
  have hs : s + 1 ≤ x := by
    obtain ⟨y, y1, y2, -⟩ := SevenLooseCut.next_look D E i
    omega
  have hE := epochs_earlier hs hE
  have hEb : r.EpochsBetween (blindEpochs J N) (s + 1) T := epochs_fewer hE (by omega)
  have e1 := (D.look hl).2.1
  have still : (tgt r α c (s + 1) i).2 ≠ (plc r α c s i).2 := fun h => ne (by
    have := foll_rest (H := (plc r α c s i).2) (t := s + 1) D hi ⟨by rw [e1], h⟩
    rwa [e1] at this)
  obtain ⟨oi, down⟩ := (foll_down O n8 hu hB hN hJ A F Q h0 a0 hEb hi hl).resolve_left still
  -- the others are exactly on their rows
  have ow : ∀ {j}, Own b' (plc r α c 0 j).1 → j ≠ i := fun {j} oj e => by
    subst e
    exact D.ne (own_unique (D.lead 0).1 (D.lead' 0).1 ⟨e j, (e j).2, Settle.inner_at D.n5 (D.cells 0) hi⟩ oi oj)
  have ex : ∀ {j}, Fo r α c j → j ≠ i → gap w.1.col (plc r α c s) X j = 0 := fun hj ji => sub_eq_zero.2 (by
    by_contra h
    obtain ⟨β, p, hp, hc, -⟩ := (V.others _ ji (D.inner s hj).foll).2 (sub_ne_zero.2 h)
    exact A.2 _ hj (hc.symm.trans (lead_col D A hp)))
  have g0 := ex C.foll.1 (ow C.own.1)
  have hue : ∀ {j}, Fo r α c j → Own b' (plc r α c 0 j).1 → w.1.col j = w.1.col g := fun hj oj =>
    one_hue (by rw [ex hj (ow oj)]; norm_num) (by rw [g0]; norm_num) (by rw [gH]; exact (F.near D hj oj).1.1)
  have c1 := hue C.foll.2.1 C.own.2.1
  have c2 := hue C.foll.2.2 C.own.2.2
  -- and `i` is not above `H`
  have iH : (plc r α c s i).2 ≤ H := by
    by_contra gt
    have gt := not_le.1 gt
    have t1 := (mostly_top F hi).1
    have g0 : H = row X (rk (palette w.1.col) (w.1.col g)) := by rw [← gH]; exact sub_eq_zero.1 g0
    obtain ⟨o1, o2⟩ := V.own
    obtain ⟨o3, o4⟩ := abs_le.1 o1
    have ea : a = w.1.col g := SevenLastFalls.rk_close V.mem (mem_palette w.1.col g) (abs_lt.2 (by
      unfold row at g0 o3 o4
      constructor <;> linarith))
    obtain ⟨β, p, hp, hc, -⟩ := o2 (by rw [ea, ← g0]; exact (sub_pos.2 gt).ne')
    exact A.2 g C.foll.1 (ea.symm.trans (hc.symm.trans (lead_col D A hp)))
  have lt : (tgt r α c (s + 1) i).2 < H := (lt_of_le_of_ne down still).trans_le iH
  have bl : r.Looks s l' → ¬ Snd w.1.col (plc r α c s) l' := fun h1 h2 => now ⟨h1, h2⟩
  have K : Kept r α c b b' l l' H H (s + 1) := Kept.next ⟨F, h0, a0, Q⟩ O n8 hu hB hN hJ A C c1 c2 (fun _ _ => low') (fun h1 h2 => absurd h2 (bl h1)) hEb
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  obtain ⟨v, v1, v2, K', cap, vl, vS⟩ := good_comes O n8 hu hB hN hJ A C c1 c2 K (cap_next D C.foll.1 gH low' a1 bl) hi lt hE₁
    (epochs_fewer hE₂ (by unfold finalEpochs restEpochs; omega))
  have E' := epochs_earlier v2 hE₂
  by_cases hF : SeesFinal r α c v l'
  · obtain ⟨τ, h1, h2, h3⟩ := final_serves O n8 hu hB hN hJ A K' vl vS hF E'
    exact ⟨τ, by omega, h2, h3⟩
  · rcases kinds D hu K'.foll C K'.side (D.lead' v) vS with h | ⟨h1, h | h, -⟩
    · exact absurd h hF
    · exact ⟨v, by omega, epochs_le E', K'.foll, ⟨vl, vS⟩, Prod.ext h1 h, hF⟩
    · rw [h] at cap; exact absurd cap (not_le.2 top)

/-! ## 8. The residual -/

/-- **The residual, a condition on one state and its event**: `Rind`; and if the leaders are `Apart`, then `l'` looks from its end `(b', H)` and reads a service, not a final phase (`Serves`), or `l` enters on an old target (`Enters`). -/
structure Crust (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  rind : Rind r α c b b' l l' H t
  apart : Apart r α c l l' → Serves r α c b' l' H t ∨ Enters r α c b l H t

/-- The epochs of `rind_crust`; `S` is `SevenStartEnds.size`. -/
def crustEpochs (J N S : ℕ) : ℕ := innerEpochs J N S + goneEpochs J N

/-- **From `Rind`**: over in time, or `Crust` at the same time or later. -/
theorem rind_crust (h : Rind r α c b b' l l' H s) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (crustEpochs J N (SevenStartEnds.size δ w.1)) s T) : ∃ τ, s ≤ τ ∧ τ ≤ T ∧ Crust r α c b b' l l' H τ := by
  have D := O.duo
  unfold crustEpochs at hE
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  have T1 := epochs_le hE₂
  by_cases A : Apart r α c l l'
  swap
  · exact ⟨s, le_rfl, (epochs_le hE₁).trans T1, h, fun A' => absurd A' A⟩
  rcases tame_or_enters (r := r) (α := α) (c := c) (b := b) (l := l) (H := H) (t := s) with Q | Q
  swap
  · exact ⟨s, le_rfl, (epochs_le hE₁).trans T1, h, fun _ => .inr Q⟩
  obtain ⟨τ, a1, a2, F, R⟩ := inner_serves h.ripe (O.mono T1) n8 hB hN hJ A Q hE₁
  have K := ripe_of_serves F R O (a2.trans T1) n8 h.ripe.blot.stain.hues
  exact ⟨τ, a1, a2.trans T1, ⟨K, fun _ _ => R, fun _ S => shut_ends O hB hN hJ A (by rw [K.blot.stain.base.1, offs_base D.b0']) S (epochs_earlier a2 hE₂)⟩, fun _ => .inl R⟩

/-- **Case (iv) in the residual**: if the target of `l'` is below `H`, then `l` is on its base column and enters on an old target. -/
theorem Crust.sunk (h : Crust r α c b b' l l' H t) (D : Duo r α c e b b' l l') (lt : (tgt r α c t l').2 < H) : (plc r α c t l).1 = b ∧ Enters r α c b l H t := by
  have E : Enters r α c b l H t := by
    refine (h.apart (h.rind.ripe.blot.sunk lt).apart).resolve_left fun R => ?_
    obtain ⟨⟨hl, -⟩, hp, -⟩ := R
    rw [(D.look hl).1, hp] at lt
    exact lt_irrefl _ lt
  exact ⟨offs_inj D.b0 ((le_antisymm h.rind.ripe.blot.stain.lead E.1).trans (offs_base D.b0).symm), E⟩

/-! ## 9. Case B with both leaders home -/

/-- `RindLeft` with `Crust` in place of `Rind`. -/
def CrustLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (s T : ℕ) : Prop :=
  SomeFalse r α c b b' l l' H s T ∨ ∃ τ, s ≤ τ ∧ τ ≤ T ∧ (Rising r α c b b' l l' H τ ∨ Lift r α c b' b l' l H τ ∨ Crust r α c b b' l l' H τ)

theorem CrustLeft.left (h : CrustLeft r α c b b' l l' H s T) : RindLeft r α c b b' l l' H s T :=
  h.imp id fun ⟨τ, h1, h2, h3⟩ => ⟨τ, h1, h2, h3.imp id fun h => h.imp id Crust.rind⟩

theorem crustLeft_of (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : RindLeft r α c b b' l l' H s σ) (hE : r.EpochsBetween (crustEpochs J N (SevenStartEnds.size δ w.1)) σ T) : CrustLeft r α c b b' l l' H s T := by
  have σT := epochs_le hE
  rcases h with ⟨τ, h1, h2, h3⟩ | ⟨τ, h1, h2, h3 | h3 | h3⟩
  · exact .inl ⟨τ, h1, h2.trans σT, h3⟩
  · exact .inr ⟨τ, h1, h2.trans σT, .inl h3⟩
  · exact .inr ⟨τ, h1, h2.trans σT, .inr (.inl h3)⟩
  · obtain ⟨x, x1, x2, x3⟩ := rind_crust h3 O n8 hB hN hJ (epochs_earlier h2 hE)
    exact .inr ⟨x, h1.trans x1, x2, .inr (.inr x3)⟩

/-- **`OutRind` with `Crust` in place of `Rind`.** -/
structure OutCrust (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t T : ℕ) : Prop where
  old : OutLess r α c b b' l l' X t
  back : ∃ u σ, (t ≤ u ∧ u < σ ∧ σ ≤ T) ∧ LastRise r α c u ∧
    ((∃ H, OldFoll r α c b b' l l' H σ ∨ (SevenLastHomeOutBack.Called r α c b b' l l' H σ ∧ AllAt r α c H σ ∧ CrustLeft r α c b b' l l' H σ T)) ∧
        (∀ v, t ≤ v → v < σ → r.Looks v l' → ¬ ∃ H, HomeX (plc r α c v) H) ∧ ¬ r.EpochsBetween 3 t σ ∨
      Falsely r α c b b' l l' σ T)

/-- **`OutCrust` is contained in `OutRind`.** -/
theorem OutCrust.outRind (h : OutCrust r α c b b' l l' X t T) : OutRind r α c b b' l l' X t T := by
  obtain ⟨u, σ, h1, h2, h3⟩ := h.back
  exact ⟨h.old, u, σ, h1, h2, h3.imp (fun ⟨⟨H, h3⟩, h4⟩ => ⟨⟨H, h3.imp id fun ⟨k1, k2, k3⟩ => ⟨k1, k2, k3.left⟩⟩, h4⟩) id⟩

theorem outCrust_of (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : OutRind r α c b b' l l' X t σ) (hE : r.EpochsBetween (crustEpochs J N (SevenStartEnds.size δ w.1)) σ T) : OutCrust r α c b b' l l' X t T := by
  have σT := epochs_le hE
  obtain ⟨u, ρ, ⟨h1, h2, h3⟩, h4, h5⟩ := h.back
  refine ⟨h.old, u, ρ, ⟨h1, h2, h3.trans σT⟩, h4, ?_⟩
  rcases h5 with ⟨⟨H, h5⟩, h6⟩ | ⟨H, h5, h6, τ, h7, h8, h9⟩
  · exact .inl ⟨⟨H, h5.imp id fun ⟨k1, k2, k3⟩ => ⟨k1, k2, crustLeft_of O n8 hB hN hJ k3 hE⟩⟩, h6⟩
  · exact .inr ⟨H, h5, h6, τ, h7, h8.trans σT, h9⟩

/-- **The residual of case B with both leaders home**, for the leader `l'` whose target is off its base column: `OutCrust`, or `InLess` as it is. -/
def HomeCrust (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t T : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (OutCrust r α c b b' l l' X t T ∨ SevenLastHomeInRest.InLess r α c b b' l l' X t)

/-- **`HomeCrust` is contained in `HomeRind`.** -/
theorem HomeCrust.homeRind (h : HomeCrust r α c b b' l l' t T) : HomeRind r α c b b' l l' t T := by
  obtain ⟨X, R, h⟩ := h
  exact ⟨X, R, h.imp OutCrust.outRind id⟩

/-- **Case B with both leaders home**, even `n ≥ 8`, any colours: over in time, or `HomeCrust` for one of the leaders. -/
theorem over_or_homeCrust (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween ((((SevenLastHomeOutSpoilt.allEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1) +
      SevenLastHomeOutStain.lateEpochs J N (SevenStartEnds.size δ w.1) (steepMoves w.1.n (palette w.1.col).card (δ / α))) +
      ripeEpochs J N (SevenStartEnds.size δ w.1) (steepMoves w.1.n (palette w.1.col).card (δ / α))) + rindEpochs J N (SevenStartEnds.size δ w.1)) + crustEpochs J N (SevenStartEnds.size δ w.1)) t T) :
    (∃ v ≤ T, Over r α c v) ∨ HomeCrust r α c b b' l l' t T ∨ HomeCrust r α c b' b l' l t T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  rcases over_or_homeRind D n8 hF hB hN hJ K st first St home home' off hE₁ with ⟨v, hv, h⟩ | ⟨X, R, h⟩ | ⟨X, R, h⟩
  · exact .inl ⟨v, hv.trans (epochs_le hE₂), h⟩
  · exact .inr (.inl ⟨X, R, h.imp (fun h => outCrust_of O n8 hB hN hJ h hE₂) id⟩)
  · exact .inr (.inr ⟨X, R, h.imp (fun h => outCrust_of O.symm n8 hB.symm hN hJ h hE₂) id⟩)

end time

end SevenLastHomeOutRind

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
