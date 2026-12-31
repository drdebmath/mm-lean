module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutStaleStart
public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutSpoiled
public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutSpoilt

@[expose] public section

/-!
# Even teams, `n ≥ 8`, case B with both leaders home, the target of `l'` outside: `Stalled`, false starts with a far old target, and the joint residual inside `HomeNext`

Hub task 8013, after 7990 (`SevenLastHomeOutStaleStart.lean`), with the reductions of 7875 (`SevenLastHomeOutSpoiled.lean`) and 7883 (`SevenLastHomeOutSpoilt.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of
[Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result**: item (1) of the task is closed up to one
case and two known later states, item (3) is cut to a smaller condition on one state, and item (2) is only joined, not closed.

*Over in time*: the run is over after the given number of epochs.  All results are for runs that are not over up to `T`, so "over in time" is the other case and does not appear in the conclusions.  **`Stalled`** (7861): both leaders are exactly on their base columns, a follower
of the half of `l'` was called down and is below `H` at none of the heights `H - (m + 1/2)`, and a robot that looks reads a final phase.  **`Spoiled`** (7861): `l` rests exactly at `(b, H)` and has a good view, and the pending targets do not fit the service.  **`Lifts`** and
**`Spoilt`** (7875): the leaders share a colour that no follower has and one of them has a final view for a height above `H`; and `Spoiled`, a little wider, without two cases that end.  **`Lift`** (7864) is the case of `Lifts` with `l` not above `H` and its target below.
**`Stain`** (7883): what is left of `Crossing`.  A follower is **`Near`** `H` if place and target are within `1/4` of `H`, and on `H` unless no other follower has its colour (and there are two colours); it is **`Sent`** in a half if it is one of this half and was called down.

## Results

1. **`Stalled`, any history** (`nextStalled_spoils`): if the target of `l` is not strictly inside, over in time, or `Lifts`, or `Spoils` at some time.  `stalled_ends` of 7875 needed that `l` is on one of the ways that follow `Rising`, and that `l'` goes below `H` or a follower is
   more than `1/4` below `H`.  Both conditions are gone.  **Left of item (1)**: `Stalled` with the target of `l` strictly inside, and `Lifts` and `Spoilt`.
2. **`Stalled` or `Spoiled`, any history** (`nextStalled_either`): `Stalled` with the target of `l` strictly inside, or `Lifts` or `Spoilt` at some time.  If some follower has the colour of `l`, so with exactly two colours, no `Lifts` (`nextStalled_either_hue`).
3. **`FarStart`** (`nextStalled_far_of`): a false start, any history, is over in time, or `Lift` for one of the leaders or `Stain` comes, or it is **`NextStalledFar`** at this very time: `FarStart`, and if the followers have two colours, then for each half some follower that is not
   `Near` is not `Sent` in it.  In words (`NextStalledFar.kinds`): all followers have one colour; or a follower that is not `Near` has its target above `H`; or in both halves such a follower has its target not above `H`.  With exactly two colours only `Stain` and `NextStalledFar`
   (`nextStalled_far_two`).  If all followers that are not `Near` are `Sent` in the half of `l'`: over in time, or `Lift` (`nextStalled_false_sent`).
4. **The joint residual** (`nextStalled_over_or_home`): case B with both leaders home is over in time, or `NextStalledHome`.  **It is contained in `HomeNext`** (`NextStalledHome.homeNext`).  What is new: after `Rising` there is a state `Lifts` or `Spoilt`, so a run is never left at
   `Stalled`; after `Inside` there is a state `Lift` (leaders exchanged) or `Stain`, so it is never left at `Crossing`.  With exactly two colours these are `Spoilt` (`NextStalledRises.hue`) and `Stain` (`NextStalledInside.two`).

**What is smaller.**  `NextStalledHome` is `HomeNext` with these later states as further conditions, so the containment holds by definition of the fields; what it takes out is over in time.  The old states `Stalled`, `Spoiled` and `Crossing` are still named in it, as states that the run
passes.  `NextStalledFar` is `FarStart` with two more conditions; what it takes out is over in time **or comes to `Lift` or `Stain`**, which are not shown to end.  No run that reaches one of the states taken out is given, and it is not shown that one exists.

## Why

* **A leader at rest** (`nextStalled_rest_way`).  At its first look the place of `l` is its target.  Every place that is not inside is then a `Way` or `Done` of 7861: above the home line it is a way down of length zero, on the line a way home, at `(b, H)` or below the line it is `Done`.
  So the way that led there does not matter.  Up to this look `Stays` of 7875 lasts.
* **A follower that stays below `H`** (`NextStalledDips`).  The follower `q` of `Stalled` is strictly below `H`, with its target.  If two other followers have different colours, it stays below `H`, or some follower is more than `1/4` below: a signal sends it down, and a final view would need all
  others, which are within `1/4` of `H`, on the row of the resting follower `g`, so of one colour.  While it is below `H` there is no homecoming, and the count of the bad looks (`tally` of 7875) ends the start, as `l` is off `(b, H)` after one look.
* **False starts.**  At a false start `l'` rests exactly at its end.  So the two accepted reductions `Served.ends` (called followers in the half of `l'`) and `rest_stain` (in the half of `l`) apply as they are.

## Status

PROVED: proved here in full, from the accepted files.  DEFINED: a definition.

*Open* is `O : Opn … T` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases, a frame at the start, not over up to `T`).  *Eight* is `n8 : 8 ≤ n`.  *Colours* is `hu : Hues` (two followers have different colours).  *Low* is `hB : Low` (at the start no leader
is more than `B` over a robot), `hN`, `hJ` (lower bounds for `N`, `J`).  *Crew* is `C : Crew … g g'` (two followers of the half of `l` that rest).  `hE` gives the number of epochs in the last column.

| Statement | Hypotheses | Status |
|---|---|---|
| **`nextStalled_spoils`** | `S : Stalled` at `s`, `h` (the target of `l` is not strictly inside), Open, Eight, Colours, Low, `hE` | PROVED: `Lifts` or `Spoils` at some time; `nextStalledAimsEpochs` |
| `nextStalled_spoiled` | `h : Spoiled` at `s`, Open, Eight, Low, `hE` | PROVED: `Spoilt` at `s`; `nextStalledCutEpochs` |
| **`nextStalled_either`**; `nextStalled_either_hue` | `h` (`Stalled` or `Spoiled` at `s`), Open, Eight, Colours, Low, `hE`; also `hue` (a follower has the colour of `l`) | PROVED: `Stalled` with the target of `l` strictly inside, or later `Lifts` or `Spoilt`; without `Lifts`; the sum of both |
| **`nextStalled_far_of`**; `nextStalled_far_two` | `F : FalseStart` at `s`, Open, Eight, Low, `hE`; also `h2` (exactly two colours) | PROVED: `NextStalledFar` at `s`, or later `Lift` (either leader) or `Stain`; without `Lift`; `nextStalledFarEpochs` |
| `nextStalled_false_sent` | `F : FalseStart` at `s`, `h` (each follower is `Near`, or `Sent` in the half of `l'`), Open, Eight, Colours, Low, `hE` | PROVED: `Lift` at some time; `servedEpochs + keptEpochs` |
| `NextStalledFar.kinds` | `h : NextStalledFar`, `D : Duo` (Open without the frame and "not over") | PROVED: the three kinds in 3 |
| **`nextStalled_over_or_home`** | `D : Duo`, Eight, `hF : IsFrame`, Low, `K : RestRooted` at `s`, `st : s ≤ t`, `first` (no last step from `s` on before `t`), `St : LastStep` at `t`, `home`, `home'` (both leaders exactly on their base columns), `off` (the target of a leader is off its base column), `hE` | PROVED: over in time, or `NextStalledHome` for one of the leaders; `nextStalledHomeEpochs` |
| **`NextStalledHome.homeNext`**; `NextStalledOut.outNext`, `NextStalledCalled.calledNext`, `NextStalledFoll.follNext`, `NextStalledArrived.arrivedNext`, `NextStalledInside.insideNext` | `h`, the smaller residual | PROVED: the residual of 7990, at the same times |
| `NextStalledRises.hue`; `NextStalledInside.two` | `h`, `hue` (a follower has the colour of `l`); `h`, `h2` (exactly two colours), `hu : Hues` | PROVED: `Spoilt` at some time; `Stain` at some time |
| `nextStalled_out_of`, `nextStalled_called_of`, `nextStalled_arrived_of`, `nextStalled_rises_of` | Open, Eight, Low, `h` (the residual of 7990 up to `T₁`), for the last two also `h1 : τ ≤ T₁`, `hE` from `T₁` on | PROVED: the new residual up to `T`; `nextStalledJoinEpochs` |
| `nextStalled_aims_ends`; `nextStalled_dips_ends` | `S : Stays` at `s`, `h` (the target of `l` is not strictly inside; `l` is on a `Way`), `d` (`NextStalledAims`; `NextStalledDips`), Open, Eight, Colours, Crew, Low, `hE` | PROVED: `Lifts` or `Spoils` at some time; `nextStalledAimsEpochs`; `nextStalledDipsEpochs` |
| `NextStalledDips.next`; `NextStalledAims.next` | `h`, `S : Stays` at `t`, Open, `ht : t ≤ T`, Crew; also `no` (not `Lifts`) | PROVED: a follower more than `1/4` below `H`, or `NextStalledDips`, at `t + 1`; `NextStalledAims` at `t + 1` |
| `nextStalled_aims_of` | `S : Stalled` | PROVED: `NextStalledAims` |
| `nextStalled_rest_way` | `hb : b ≠ 0`, `h` (the place is not inside) | PROVED: `Way` or `Done` from the place to itself |
| `nextStalled_endLeft_mono` | `h : EndLeft` up to `T₁`, `h' : T₁ ≤ T` | PROVED: `EndLeft` up to `T` |
| `NextStalledDips`, `NextStalledAims`, `NextStalledFar`, `NextStalledRises`, `NextStalledInside`, `NextStalledArrived`, `NextStalledFoll`, `NextStalledCalled`, `NextStalledOut`, `NextStalledHome`; `nextStalledDipsEpochs`, `nextStalledAimsEpochs`, `nextStalledCutEpochs`, `nextStalledFarEpochs`, `nextStalledJoinEpochs`, `nextStalledHomeEpochs` | | DEFINED |

All of this is proof; no simulation, no search and no other computation was run for this file.

**Not covered here.**  These cases stay open:

* **`Stalled` with the target of `l` strictly inside**, given with no history.  After `Rising` it is not needed.
* **`Spoilt` and `Lifts`**, what follows `Rising`; **`Stain` and `Lift`**, what follows `Inside`.  They are cut further in other accepted files (`SevenLastHomeOutCutsDown.lean`: `CutsDown` or a `Reunion`; `SevenLastHomeOutCore.lean`: `Pith`).  **Those cuts are not joined here**: with them the import closure
  would be over the limit of 245 files.
* **`NextStalledFar`**: neither an admitted run nor a proof that it is over in time.  For followers of one colour, `SevenLastHomeOutJarred.jarred_hue_ends` (7979) ends the start from every state; it is not imported here, for the same reason.
* **What is left of an old target of a follower**: `MeetsLeft`, if a follower rests on `H`; `Back` with a `Misread` before, if none does.  Taken over from `HomeNext` as they are.  `SevenLastHomeOutNearMeets.lean` (8006) cuts the first and excludes the second; this is not joined here, for the same reason.
* **The target of `l'` strictly inside**: `InLess` is taken over as it is.  If the targets of both leaders are off their base columns, `NextStalledHome` is stated for one only.
* Strictness: that a run reaches one of the states taken out is not proved.
* **A leader off its base column at `t`**, and case C (both targets on the base columns); **`n = 6`**; odd teams; case A2.1.
* The numbers of epochs are not sharp.
* So the correctness of the program for even teams stays open; so does the headline row.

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

namespace SevenLastHomeOutNextStalled

section stalled

open SevenSpan (plc tgt)
open SevenOver (HomeX)
open SevenMixed (Snd Duo)
open SevenSeenService (SeesFinal)
open SevenLooseBreak (Low Opn)
open SevenRowGroups (offs_base)
open SevenReturns (offs_mix)
open SevenLastFalls (Views rk_close)
open SevenLastHomeStrip (Reads pot)
open SevenLastBadInside (mix_lt)
open SevenLastHomeOutLess (Fo Hues Two)
open SevenLastHomeOutBack (Past Edge goneEpochs loneEpochs)
open SevenLastHomeOutFalse (Sent)
open SevenLastHomeOutHalfway (Crew crew_of)
open SevenLastHomeOutRising (Way Done Away Sunk Stalled Spoiled at_end home_stay)
open SevenLastHomeOutSpoiled

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g g' f i j q : Fin w.1.n}
  {s t u v T N J τ : ℕ} {H B : ℝ} {p z : ℝ × ℝ}

/-! ## 1. A leader at rest -/

/-- **Every place of rest that is not inside is a `Way` or `Done`.** -/
theorem nextStalled_rest_way (hb : b ≠ 0) (h : 0 ≤ offs b p.1) : Way b H p p ∨ Done b H p p := by
  rcases lt_or_ge (H + min (2 / 5) (offs b p.1) / 4) p.2 with ab | ab
  · exact .inl (.inr (.inl ⟨⟨h, rfl⟩, le_rfl, ab⟩))
  rcases h.eq_or_lt with h0 | h0
  · rw [← h0, min_eq_right (by norm_num)] at ab
    have ab : p.2 ≤ H := by linarith
    rcases ab.lt_or_eq with k | k
    · exact .inr (.inl ⟨⟨h, ab⟩, h, k⟩)
    · have := at_end hb h0.symm k
      exact .inr (.inr (.inr ⟨this, this⟩))
  rcases ab.lt_or_eq with k | k
  · exact .inr (.inr (.inl ⟨⟨h0, ab⟩, h0, .inl k⟩))
  rcases lt_or_ge (2 / 5) (offs b p.1) with k' | k'
  · exact .inr (.inr (.inl ⟨⟨h0, ab⟩, h0, .inr ⟨k', by rw [k, min_eq_left k'.le]; linarith⟩⟩))
  · rw [min_eq_right k'] at k
    exact .inl (.inr (.inr (.inr ⟨⟨⟨⟨h, k'⟩, k⟩, ⟨h, k'⟩, k⟩, le_rfl, h0⟩)))

/-! ## 2. A follower that stays below `H` -/

/-- **A follower strictly below `H`, place and target**, while two others have different colours. -/
def NextStalledDips (r : SepERun (axesAt δ) program w.1 w.junk) (α c H : ℝ) (t : ℕ) : Prop := ∃ q, Fo r α c q ∧ Two r α c q ∧ (plc r α c t q).2 < H ∧ (tgt r α c t q).2 < H

/-- **`NextStalledDips` lasts beside `Stays`, until some follower is more than `1/4` below `H`.** -/
theorem NextStalledDips.next (h : NextStalledDips r α c H t) (S : Stays r α c b b' l l' g g' H t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (C : Crew r α c b g g') : Sunk r α c H (t + 1) ∨ NextStalledDips r α c H (t + 1) := by
  have D := O.duo
  by_cases hs : Sunk r α c H t
  · exact .inl (S.sunk_next D hs)
  obtain ⟨q, hq, tw, h1, h2⟩ := h
  refine .inr ⟨q, hq, tw, ?_⟩
  rcases D.one t q with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · rw [e1, e2]; exact ⟨mix_lt b0 b1 h1 h2, h2⟩
  rw [e1]
  refine ⟨h1, ?_⟩
  obtain ⟨-, -, hT⟩ := D.look hl
  have hq' := D.inner t hq
  have stay : tgt r α c (t + 1) q = plc r α c t q → (tgt r α c (t + 1) q).2 < H := fun h => by rw [h]; exact h1
  by_cases hH : ∃ H, HomeX (plc r α c t) H
  · exact stay (home_stay hq' hT hH.choose_spec)
  rcases lt_or_ge 0 (offs b (plc r α c t l).1) with z | z
  · exact stay (SevenLastInsideOld.out_still O ht hq' hT (D.lead t) z)
  rcases lt_or_ge 0 (offs b' (plc r α c t l').1) with z' | z'
  · exact stay (SevenLastInsideOld.out_still O ht hq' hT (D.lead' t) z')
  have tm := SevenLastMono.team_in D z z'
  rcases SevenSeenService.foll_look tm (O.no_wait ht) hH hq'.foll hT with h | h | ⟨β, p, hp, own, Ξ, k, k1, k2, hs, -, -, -, low⟩
  · exact stay h
  · rcases SevenLastFalls.look_read tm D.even hq'.foll hT h with h | ⟨a, Z, V, -⟩
    · exact stay h
    exfalso
    have hr : rowOf w.1.col Z g = H := (S.toCore.read D C tm V).1
    have key : ∀ f, f ≠ q → Fo r α c f → w.1.col f = w.1.col g := fun f fq hf => by
      have k1 := (V.others f fq (D.inner t hf).foll).1
      have k2 := (S.low f hf).1
      have k3 : H - 1 / 4 ≤ (plc r α c t f).2 := not_lt.1 fun h => hs ⟨f, hf, h⟩
      obtain ⟨k4, k5⟩ := abs_le.1 k1
      unfold gap rowOf row at k4 k5
      unfold rowOf row at hr
      exact rk_close (mem_palette w.1.col f) (mem_palette w.1.col g) (abs_lt.2 ⟨by linarith, by linarith⟩)
    obtain ⟨f, f', n1, n2, hf, hf', ne⟩ := tw
    exact ne ((key f n1 hf).trans (key f' n2 hf').symm)
  · exact low.trans_lt h1

/-- **What keeps the homecomings away**: a follower more than `1/4` below `H`, or the target of `l'` below `H`, or `NextStalledDips`. -/
def NextStalledAims (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop := (Sunk r α c H t ∨ (tgt r α c t l').2 < H) ∨ NextStalledDips r α c H t

/-- **`NextStalledAims` lasts beside `Stays`**, unless the state is `Lifts`. -/
theorem NextStalledAims.next (h : NextStalledAims r α c l' H t) (S : Stays r α c b b' l l' g g' H t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (C : Crew r α c b g g') (no : ¬ Lifts r α c b b' l l' H t) :
    NextStalledAims r α c l' H (t + 1) := by
  have D := O.duo
  rcases h with (h | h) | h
  · exact .inl (.inl (S.sunk_next D h))
  · rcases D.one t l' with ⟨β, -, -, -, e2⟩ | ⟨hl, e0, -, -⟩
    · exact .inl (.inr (by rw [e2]; exact h))
    rw [e0] at h
    by_cases hS : Snd w.1.col (plc r α c t) l'
    · rcases S.good O ht C no (D.lead' t) hl hS with ⟨-, -, -, k | k⟩ | ⟨-, -, -, k⟩
      · exact .inl (.inr k)
      · exact .inl (.inl (S.sunk_next D k))
      · exact .inl (.inr (k.trans_lt h))
    by_cases hH : ∃ H, HomeX (plc r α c t) H
    · obtain ⟨X, hX⟩ := hH
      rw [(S.home_at D C hX).2.2.1] at h
      exact absurd h (lt_irrefl _)
    · exact .inl (.inr ((D.bad_mono hl ⟨hH, hS⟩).2.trans_lt h))
  · exact (h.next S O ht C).imp .inl id

/-! ## 3. The end -/

/-- The epochs of `nextStalled_dips_ends`. -/
def nextStalledDipsEpochs (J N S : ℕ) : ℕ := 1 + (1 + (tallyEpochs J N S + staysEpochs J N S))

/-- **From `Stays` with `l` on a `Way` and `NextStalledDips`**: over in time, or `Lifts`, or `Spoils`. -/
theorem nextStalled_dips_ends (S : Stays r α c b b' l l' g g' H s) (h : Way b H (plc r α c s l) (tgt r α c s l)) (d : NextStalledDips r α c H s) (O : Opn r α c e b b' l l' T)
    (n8 : 8 ≤ w.1.n) (hu : Hues r α c) (C : Crew r α c b g g') (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hE : r.EpochsBetween (nextStalledDipsEpochs J N (SevenStartEnds.size δ w.1)) s T) : ∃ u, s ≤ u ∧ u ≤ T ∧ (Lifts r α c b b' l l' H u ∨ Spoils r α c b b' l l' H u) := by
  have D := O.duo
  by_contra no
  push Not at no
  have no1 := fun u h1 h2 => (no u h1 h2).1
  unfold nextStalledDipsEpochs at hE
  obtain ⟨u₁, ⟨u₁', E₁, h1⟩, hE⟩ := epochs_add 1 hE
  obtain ⟨u₂, ⟨u₂', E₂, h2⟩, hE⟩ := epochs_add 1 hE
  obtain ⟨T₁, hb, hd⟩ := epochs_add _ hE
  have h1 : u₁' ≤ u₁ := h1
  have h2 : u₂' ≤ u₂ := h2
  have h4 := epochs_le hb
  have h5 := epochs_le hd
  have hκ : (1 : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast lt_of_lt_of_le (rk_pos (mem_palette w.1.col l)) (rk_le _ _)
  have step : ∀ {τ}, s ≤ τ → τ + 1 ≤ T₁ → Stays r α c b b' l l' g g' H τ → Way b H (plc r α c τ l) (tgt r α c τ l) →
      (Stays r α c b b' l l' g g' H (τ + 1) ∧ Way b H (plc r α c (τ + 1) l) (tgt r α c (τ + 1) l)) ∧ (Away b H (plc r α c τ l) → Away b H (plc r α c (τ + 1) l)) := fun {τ} a1 a2 K W => by
    rcases way_next W K.toCore O (by omega) C (no1 τ a1 (by omega)) with ⟨k1, k2⟩ | ⟨k, k'⟩
    · exact ⟨⟨K.next O (by omega) C (no1 τ a1 (by omega)) k1.side, k1⟩, k2⟩
    · exfalso
      obtain ⟨u, v1, v2, v3⟩ := done_ends k k' (K.next O (by omega) C (no1 τ a1 (by omega)) (done_side k D.b0)) O n8 hu C hB hN hJ
        (epochs_earlier a2 (epochs_fewer hd (by unfold staysEpochs; omega)))
      rcases v3 with v3 | v3
      · exact (no u (by omega) v2).1 v3
      · exact (no u (by omega) v2).2 v3
  have run : ∀ τ, s ≤ τ → τ ≤ T₁ → (Stays r α c b b' l l' g g' H τ ∧ Way b H (plc r α c τ l) (tgt r α c τ l)) ∧ NextStalledDips r α c H τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨⟨S, h⟩, d⟩
    | succ τ hτ ih =>
      intro a
      obtain ⟨⟨K, W⟩, d⟩ := ih (by omega)
      obtain ⟨K', W'⟩ := (step hτ a K W).1
      refine ⟨⟨K', W'⟩, (d.next K O (by omega) C).resolve_left fun k => ?_⟩
      obtain ⟨u, v1, v2, v3⟩ := K'.ends W' (.inl k) O n8 hu C hB hN hJ (epochs_earlier a hd)
      rcases v3 with v3 | v3
      · exact (no u (by omega) v2).1 v3
      · exact (no u (by omega) v2).2 v3
  -- `l` has left `(b, H)`
  obtain ⟨v₁, a1, a2, a3, -⟩ := SevenLooseCut.next_look D E₁ l
  have away : ∀ τ, v₁ ≤ τ → τ ≤ T₁ → Away b H (plc r α c τ l) := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base =>
      intro a
      have W := (run v₁ a1 a).1.2
      rw [(D.look a3).1] at W
      exact way_still W
    | succ τ hτ ih =>
      intro a
      obtain ⟨⟨K, W⟩, -⟩ := run τ (by omega) (by omega)
      exact (step (by omega) a K W).2 (ih (by omega))
  have calm : ∀ τ, s ≤ τ → τ ≤ T₁ → ¬ ∃ H, HomeX (plc r α c τ) H := fun τ d1 d2 ⟨X, hX⟩ => by
    obtain ⟨⟨K, -⟩, q, hq, -, k, -⟩ := run τ d1 d2
    rw [(K.home_at D C hX).2.1 q hq] at k
    exact lt_irrefl _ k
  obtain ⟨v₃, d1, d2, d3, -⟩ := SevenLooseCut.next_look D E₂ l
  have out : ∀ τ, v₃ + 1 ≤ τ → τ ≤ T₁ → 0 < offs b (plc r α c τ l).1 → 0 < offs b (tgt r α c τ l).1 := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun a => out_next D.symm (calm v₃ (by omega) (by omega)) (.inl d3)
    | succ τ hτ ih => exact fun a => out_next D.symm (calm τ (by omega) (by omega)) (.inr (ih (by omega)))
  obtain ⟨hB0, hR⟩ := O.rels hB
  obtain ⟨⟨K₃, W₃⟩, -⟩ := run (v₃ + 1) (by omega) (by omega)
  refine tally (v₀ := v₃ + 1) n8 (O.mono h5) C.mg.1 hB0 (fun τ h => hR τ (h.trans h5)) (by linarith) (fun τ f1 f2 => calm τ (by omega) f2) (fun τ f1 f2 => (run τ (by omega) f2).1.1.rest g (.inl rfl))
    (fun τ f1 f2 => ⟨out τ f1 f2, (run τ (by omega) f2).1.1.out'⟩) (fun τ f1 f2 β p hp hl hS => ?_) J (v₃ + 1) le_rfl ?_ (epochs_earlier (by omega) hb)
  · obtain ⟨⟨K, -⟩, -⟩ := run τ (by omega) f2
    rcases K.good O (by omega) C (no1 τ (by omega) (by omega)) hp hl hS with ⟨k, -⟩ | k
    · exact absurd k ((away τ (by omega) f2).ne D.b0)
    · exact k
  · have k1 := ((hR (v₃ + 1) (by omega)).1 g (D.inner _ C.mg.1)).2.2
    rw [(K₃.rest g (.inl rfl)).2] at k1
    unfold pot
    linarith [aim_in D (v₃ + 1), K₃.other.2, way_aim W₃, hB.1]

/-- The epochs of `nextStalled_aims_ends`. -/
def nextStalledAimsEpochs (J N S : ℕ) : ℕ := 1 + nextStalledDipsEpochs J N S

/-- **From `Stays` with `NextStalledAims`, wherever `l` is, if its target is not inside**: over in time, or `Lifts`, or `Spoils`. -/
theorem nextStalled_aims_ends (S : Stays r α c b b' l l' g g' H s) (h : 0 ≤ offs b (tgt r α c s l).1) (d : NextStalledAims r α c l' H s) (O : Opn r α c e b b' l l' T)
    (n8 : 8 ≤ w.1.n) (hu : Hues r α c) (C : Crew r α c b g g') (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hE : r.EpochsBetween (nextStalledAimsEpochs J N (SevenStartEnds.size δ w.1)) s T) : ∃ u, s ≤ u ∧ u ≤ T ∧ (Lifts r α c b b' l l' H u ∨ Spoils r α c b b' l l' H u) := by
  have D := O.duo
  by_contra no
  push Not at no
  have no1 := fun u h1 h2 => (no u h1 h2).1
  unfold nextStalledAimsEpochs at hE
  obtain ⟨u, ⟨u', E, hu'⟩, hE⟩ := epochs_add 1 hE
  have hu' : u' ≤ u := hu'
  have uT := epochs_le hE
  -- up to the first look of `l`
  obtain ⟨v, ⟨v1, vl⟩, first⟩ : ∃ v, (s ≤ v ∧ r.Looks v l) ∧ ∀ τ, s ≤ τ → τ < v → ¬ r.Looks τ l := by
    obtain ⟨x, x1, -, x2, -⟩ := SevenLooseCut.next_look D E l
    have hex : ∃ v, s ≤ v ∧ r.Looks v l := ⟨x, x1, x2⟩
    exact ⟨Nat.find hex, Nat.find_spec hex, fun τ h1 h2 h3 => Nat.find_min hex h2 ⟨h1, h3⟩⟩
  have v2 : v < u' := by
    obtain ⟨x, x1, x2, x3, -⟩ := SevenLooseCut.next_look D E l
    exact lt_of_le_of_lt (not_lt.1 fun k => first x x1 k x3) x2
  have run : ∀ τ, s ≤ τ → τ ≤ v → (Stays r α c b b' l l' g g' H τ ∧ 0 ≤ offs b (tgt r α c τ l).1) ∧ NextStalledAims r α c l' H τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨⟨S, h⟩, d⟩
    | succ τ hτ ih =>
      intro a
      obtain ⟨⟨K, o⟩, d⟩ := ih (by omega)
      have nl := no1 τ hτ (by omega)
      rcases D.one τ l with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -⟩
      swap
      · exact absurd hl (first τ hτ (by omega))
      refine ⟨⟨K.next O (by omega) C nl ?_, by rw [e2]; exact o⟩, d.next K O (by omega) C nl⟩
      rw [e1]
      show 0 ≤ offs b (_ + β * (_ - _))
      rw [offs_mix D.b0]
      nlinarith [mul_nonneg (sub_nonneg.2 b1) K.side, mul_nonneg b0 o]
  obtain ⟨⟨K, o⟩, d⟩ := run v v1 le_rfl
  have rest := (D.look vl).1
  have hE := epochs_earlier (by omega : v ≤ u) hE
  have fin : ∃ u, v ≤ u ∧ u ≤ T ∧ (Lifts r α c b b' l l' H u ∨ Spoils r α c b b' l l' H u) := by
    rcases nextStalled_rest_way (H := H) D.b0 o with k | k
    · have k : Way b H (plc r α c v l) (tgt r α c v l) := by rw [← rest]; exact k
      rcases d with d | d
      · exact K.ends k d O n8 hu C hB hN hJ (epochs_fewer hE (by unfold nextStalledDipsEpochs; omega))
      · exact nextStalled_dips_ends K k d O n8 hu C hB hN hJ hE
    · have k : Done b H (plc r α c v l) (tgt r α c v l) := by rw [← rest]; exact k
      exact done_ends k (by rw [← rest]; exact id) K O n8 hu C hB hN hJ (epochs_fewer hE (by unfold nextStalledDipsEpochs staysEpochs; omega))
  obtain ⟨x, x1, x2, x3⟩ := fin
  rcases x3 with x3 | x3
  · exact (no x (by omega) x2).1 x3
  · exact (no x (by omega) x2).2 x3

/-- `Stalled` has `NextStalledAims`. -/
theorem nextStalled_aims_of (S : Stalled r α c b b' l l' H s) : NextStalledAims r α c l' H s := by
  obtain ⟨q, hq, ⟨-, h1, -, -⟩, h2, h3 | h3, -⟩ := S.stuck
  · exact .inr ⟨q, hq, h3, h2, h1.trans_lt h2⟩
  · exact .inl (.inl ⟨q, hq, h3⟩)

/-- **`Stalled` with any history, if the target of `l` is not strictly inside**: over in time, or `Lifts`, or `Spoils`. -/
theorem nextStalled_spoils (S : Stalled r α c b b' l l' H s) (h : 0 ≤ offs b (tgt r α c s l).1) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hu : Hues r α c)
    (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hE : r.EpochsBetween (nextStalledAimsEpochs J N (SevenStartEnds.size δ w.1)) s T) : ∃ u, s ≤ u ∧ u ≤ T ∧ (Lifts r α c b b' l l' H u ∨ Spoils r α c b b' l l' H u) := by
  have D := O.duo
  have z : offs b (plc r α c s l).1 = 0 := by rw [S.home, offs_base D.b0]
  have z' : offs b' (plc r α c s l').1 = 0 := by rw [S.home', offs_base D.b0']
  obtain ⟨g, g', C⟩ := crew_of D n8 (SevenLastMono.team_in D z.le z'.le) (S.one D n8)
  exact nextStalled_aims_ends (stays_of_kept S.kept D hu C z.ge (by rw [z']; exact fun h => absurd h (lt_irrefl _))) h (nextStalled_aims_of S) O n8 hu C hB hN hJ hE

/-- The epochs of `nextStalled_spoiled`. -/
def nextStalledCutEpochs (n κ : ℕ) (ρ B : ℝ) (J N S : ℕ) : ℕ := goneEpochs J N + loneEpochs n κ ρ B J N S

/-- **`Spoiled` with any history**: over in time, or `Spoilt` at the same time. -/
theorem nextStalled_spoiled (h : Spoiled r α c b b' l l' H s) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hE : r.EpochsBetween (nextStalledCutEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) s T) : Spoilt r α c b b' l l' H s :=
  (spoils_of_spoiled h O.duo).cut O n8 hB hN hJ hE

/-- **`Stalled` or `Spoiled` with any history**: over in time; or `Stalled` with the target of `l` strictly inside; or `Lifts` or `Spoilt` at some time. -/
theorem nextStalled_either (h : Stalled r α c b b' l l' H s ∨ Spoiled r α c b b' l l' H s) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hu : Hues r α c)
    (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hE : r.EpochsBetween (nextStalledAimsEpochs J N (SevenStartEnds.size δ w.1) + nextStalledCutEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) s T) :
    (Stalled r α c b b' l l' H s ∧ offs b (tgt r α c s l).1 < 0) ∨ ∃ u, s ≤ u ∧ u ≤ T ∧ (Lifts r α c b b' l l' H u ∨ Spoilt r α c b b' l l' H u) := by
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  have h1 := epochs_le hE₁
  have h2 := epochs_le hE₂
  rcases h with h | h
  · rcases lt_or_ge (offs b (tgt r α c s l).1) 0 with o | o
    · exact .inl ⟨h, o⟩
    obtain ⟨u, u1, u2, u3⟩ := nextStalled_spoils h o (O.mono h2) n8 hu hB hN hJ hE₁
    exact .inr ⟨u, u1, u2.trans h2, u3.imp id fun k => k.cut O n8 hB hN hJ (epochs_earlier u2 hE₂)⟩
  · exact .inr ⟨s, le_rfl, h1.trans h2, .inr (nextStalled_spoiled h O n8 hB hN hJ (epochs_earlier h1 hE₂))⟩

/-- **The same if some follower has the colour of `l`**, so with exactly two colours: no `Lifts`. -/
theorem nextStalled_either_hue (h : Stalled r α c b b' l l' H s ∨ Spoiled r α c b b' l l' H s) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hu : Hues r α c)
    (hue : ∃ f, Fo r α c f ∧ w.1.col f = w.1.col l)
    (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hE : r.EpochsBetween (nextStalledAimsEpochs J N (SevenStartEnds.size δ w.1) + nextStalledCutEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) s T) :
    (Stalled r α c b b' l l' H s ∧ offs b (tgt r α c s l).1 < 0) ∨ ∃ u, s ≤ u ∧ u ≤ T ∧ Spoilt r α c b b' l l' H u := by
  obtain ⟨f, hf, hc⟩ := hue
  exact (nextStalled_either h O n8 hu hB hN hJ hE).imp id fun ⟨u, u1, u2, u3⟩ => ⟨u, u1, u2, u3.resolve_left fun k => k.apart.2 f hf hc⟩

end stalled

/-! ## 4. False starts with a far old target -/

section far

open SevenSpan (plc tgt)
open SevenMixed (Duo)
open SevenLooseBreak (Low Opn)
open SevenLastHomeOutLess (Fo Hues Two FalseStart)
open SevenLastHomeOutFalse (Sent Served half_two servedEpochs)
open SevenLastHomeOutHalfway (Lift keptEpochs halfway_or_lift)
open SevenLastHomeOutCrossing (Mostly)
open SevenLastHomeOutSpoilt (Stain stainEpochs rest_stain)
open SevenLastHomeOutStaleStart (FarStart far_of_false)
open SevenLastHomeOutSomeFalse (startEpochs)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f : Fin w.1.n}
  {s t T T₁ N J τ : ℕ} {H B : ℝ}

/-- **What is left of `FarStart`**, a condition on one state: `FarStart`, and if the followers have two colours, then in each half some follower that is not `Near` was not called down in this half. -/
structure NextStalledFar (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  far : FarStart r α c b b' l l' H t
  there : Hues r α c → ∃ f, Fo r α c f ∧ ¬ SevenLastHomeOutLess.Near r α c H t f ∧ ¬ Sent r α c b' H t f
  here : Hues r α c → ∃ f, Fo r α c f ∧ ¬ SevenLastHomeOutLess.Near r α c H t f ∧ ¬ Sent r α c b H t f

/-- **`NextStalledFar` in words**: one colour; or a follower that is not `Near` has its target above `H`; or in both halves such a follower has its target below `H`. -/
theorem NextStalledFar.kinds (h : NextStalledFar r α c b b' l l' H t) (D : Duo r α c e b b' l l') :
    ¬ Hues r α c ∨ (∃ f, Fo r α c f ∧ ¬ SevenLastHomeOutLess.Near r α c H t f ∧ H < (tgt r α c t f).2) ∨
      ((∃ f, Fo r α c f ∧ Own b (plc r α c 0 f).1 ∧ ¬ SevenLastHomeOutLess.Near r α c H t f ∧ (tgt r α c t f).2 ≤ H) ∧ ∃ f, Fo r α c f ∧ Own b' (plc r α c 0 f).1 ∧ ¬ SevenLastHomeOutLess.Near r α c H t f ∧ (tgt r α c t f).2 ≤ H) := by
  by_cases hu : Hues r α c
  swap
  · exact .inl hu
  right
  by_cases up : ∃ f, Fo r α c f ∧ ¬ SevenLastHomeOutLess.Near r α c H t f ∧ H < (tgt r α c t f).2
  · exact .inl up
  push Not at up
  have key : ∀ {β f}, Fo r α c f → ¬ SevenLastHomeOutLess.Near r α c H t f → ¬ Sent r α c β H t f → ¬ Own β (plc r α c 0 f).1 := fun {β f} hf n1 n2 o => by
    have pf : (plc r α c t f).2 = H := h.far.1.2.1 f (D.inner t hf)
    exact n2 ⟨o, by rw [pf]; exact up f hf n1, by rw [pf]; norm_num, fun _ => pf.le⟩
  have own : ∀ {f}, Fo r α c f → Own b (plc r α c 0 f).1 ∨ Own b' (plc r α c 0 f).1 := fun {f} hf => (SevenLastHomeOutStale.half_or D hf).imp And.right And.right
  obtain ⟨f, hf, n1, n2⟩ := h.there hu
  obtain ⟨f', hf', n1', n2'⟩ := h.here hu
  exact .inr ⟨⟨f, hf, (own hf).resolve_right (key hf n1 n2), n1, up f hf n1⟩, ⟨f', hf', (own hf').resolve_left (key hf' n1' n2'), n1', up f' hf' n1'⟩⟩

/-- **A false start at which every follower is `Near` or was called down in the half of `l'`**: over in time, or `Lift`. -/
theorem nextStalled_false_sent (F : FalseStart r α c b b' l l' H s) (h : ∀ j, Fo r α c j → SevenLastHomeOutLess.Near r α c H s j ∨ Sent r α c b' H s j) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hu : Hues r α c)
    (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hE : r.EpochsBetween (servedEpochs J N + keptEpochs J N (SevenStartEnds.size δ w.1)) s T) : ∃ u, s ≤ u ∧ u ≤ T ∧ Lift r α c b b' l l' H u := by
  have D := O.duo
  obtain ⟨⟨hl, -⟩, -, p, p', a1, a2⟩ := F
  have z : offs b (plc r α c s l).1 = 0 := by rw [p, SevenRowGroups.offs_base D.b0]
  have z' : offs b' (plc r α c s l').1 = 0 := by rw [p', SevenRowGroups.offs_base D.b0']
  have S : Served r α c b b' l l' H s := ⟨h, ⟨z.ge, by rw [p]⟩, ⟨by rw [a1, SevenRowGroups.offs_base D.b0], a2⟩, by rw [(D.look hl).1, p']; exact ⟨le_rfl, le_rfl⟩⟩
  obtain ⟨g, -, hg, og, tg⟩ := half_two D n8 hu (SevenLastMono.team_in D z.le z'.le) l
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  have h2 := epochs_le hE₂
  obtain ⟨u, u1, u2, k⟩ := S.ends (O.mono (t := T₁) h2) n8 hu hB hN hJ hg og tg hE₁
  obtain ⟨x, x1, x2, x3⟩ := halfway_or_lift k O n8 hu hB hN hJ (epochs_earlier u2 hE₂)
  exact ⟨x, u1.trans x1, x2, x3⟩

/-- The epochs of `nextStalled_far_of`. -/
def nextStalledFarEpochs (J N S : ℕ) : ℕ := startEpochs J N S + ((servedEpochs J N + keptEpochs J N S) + stainEpochs J N S)

/-- **A false start, any history**: over in time; or `NextStalledFar` at the same time; or `Lift` for one of the leaders, or `Stain`, at some time. -/
theorem nextStalled_far_of (F : FalseStart r α c b b' l l' H s) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hE : r.EpochsBetween (nextStalledFarEpochs J N (SevenStartEnds.size δ w.1)) s T) :
    NextStalledFar r α c b b' l l' H s ∨ ∃ u, s ≤ u ∧ u ≤ T ∧ (Lift r α c b b' l l' H u ∨ Lift r α c b' b l' l H u ∨ Stain r α c b b' l l' H u) := by
  have D := O.duo
  unfold nextStalledFarEpochs at hE
  have hE₁ := epochs_fewer hE (Nat.le_add_right _ _)
  have hE₂ := epochs_fewer hE ((Nat.le_add_right _ _).trans (Nat.le_add_left _ _))
  have hE₃ := epochs_fewer hE ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _))
  by_contra no
  push Not at no
  obtain ⟨no, no'⟩ := no
  refine no ⟨far_of_false O n8 hB hN hJ F hE₁, fun hu => ?_, fun hu => ?_⟩
  · by_contra k
    push Not at k
    obtain ⟨u, u1, u2, u3⟩ := nextStalled_false_sent F (fun j hj => or_iff_not_imp_left.2 (k j hj)) O n8 hu hB hN hJ hE₂
    exact (no' u u1 u2).1 u3
  · by_contra k
    push Not at k
    have M : Mostly r α c b H s := fun j hj => or_iff_not_imp_left.2 (k j hj)
    obtain ⟨u, u1, u2, u3⟩ := rest_stain M ⟨F.2.2.2.1, (D.look F.1.1).1.trans F.2.2.2.1⟩ O n8 hu hB hN hJ hE₃
    rcases u3 with u3 | u3
    exacts [(no' u u1 u2).2.1 u3, (no' u u1 u2).2.2 u3]

/-- **With exactly two colours**: over in time, or `NextStalledFar`, or `Stain`. -/
theorem nextStalled_far_two (F : FalseStart r α c b b' l l' H s) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (h2 : (palette w.1.col).card = 2) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hE : r.EpochsBetween (nextStalledFarEpochs J N (SevenStartEnds.size δ w.1)) s T) :
    NextStalledFar r α c b b' l l' H s ∨ ∃ u, s ≤ u ∧ u ≤ T ∧ Stain r α c b b' l l' H u := by
  by_cases hu : Hues r α c
  swap
  · have hE₁ := epochs_fewer hE (by unfold nextStalledFarEpochs; exact Nat.le_add_right _ _)
    exact .inl ⟨far_of_false O n8 hB hN hJ F hE₁, fun h => absurd h hu, fun h => absurd h hu⟩
  have all := SevenLastHomeOutHalfway.all_of_two h2 hu
  refine (nextStalled_far_of F O n8 hB hN hJ hE).imp id fun ⟨u, u1, u2, u3⟩ => ⟨u, u1, u2, ?_⟩
  rcases u3 with u3 | u3 | u3
  · obtain ⟨f, hf, hc⟩ := all _ (mem_palette _ l)
    exact absurd hc (u3.apart.2 f hf)
  · obtain ⟨f, hf, hc⟩ := all _ (mem_palette _ l')
    exact absurd hc (u3.apart.2 f hf)
  · exact u3

end far

/-! ## 5. The joint residual -/

section join

open SevenSpan (plc tgt)
open SevenOver (HomeX)
open SevenMixed (Duo)
open SevenLooseBreak (Low Opn)
open SevenLooseInner (LastStep)
open SevenLastOutsideOld (RestRooted)
open SevenLastHomeStrip (Reads)
open SevenLastHomeJoin (OutLeft)
open SevenLastHomeOutFar (OutLess)
open SevenLooseReturn (LastRise)
open SevenLastHomeOutLess (Fo Hues)
open SevenLastHomeOutBack (Past goneEpochs loneEpochs)
open SevenLastHomeOutCalled (AllAt Arrived OldFoll)
open SevenLastHomeOutFoll (Back HalfHolds)
open SevenLastHomeOutArrived (Rising Inside)
open SevenLastHomeOutHalfway (Lift all_of_two)
open SevenLastHomeOutInside (Crossing keepEpochs)
open SevenLastHomeOutMeets (MeetsLeft EndLeft)
open SevenLastHomeOutSpoiled (Lifts Spoilt rising_spoilt)
open SevenLastHomeOutSpoilt (Stain stainEpochs inside_stain)
open SevenLastHomeOutFollJoin (RisesTo)
open SevenLastHomeOutStaleStart

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' : Fin w.1.n} {s t T T₁ N J τ : ℕ} {H B X : ℝ}

/-- `EndLeft` up to a later time. -/
theorem nextStalled_endLeft_mono (h : EndLeft r α c b b' l l' H τ T₁) (h' : T₁ ≤ T) : EndLeft r α c b b' l l' H τ T :=
  ⟨h.home, h.other, h.lone, h.one, h.fall, fun k => (h.half k).imp fun _ => And.imp (·.trans h') id, fun k1 k2 k3 => (h.both k1 k2 k3).imp fun _ => And.imp (·.trans h') id⟩

/-- **After `Rising`**: `RisesTo`, and at some time `Lifts` or `Spoilt`, up to `T`. -/
structure NextStalledRises (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (τ T : ℕ) : Prop where
  old : RisesTo r α c b b' l l' H τ T
  spoilt : ∃ u, τ ≤ u ∧ u ≤ T ∧ (Lifts r α c b b' l l' H u ∨ Spoilt r α c b b' l l' H u)

/-- **After `Inside`**: `NextStalledRises` or `Crossing` at some time, and `Lift` with the leaders exchanged or `Stain` at some time, up to `T`. -/
structure NextStalledInside (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (τ T : ℕ) : Prop where
  here : Inside r α c b b' l l' H τ
  old : ∃ x, τ ≤ x ∧ x ≤ T ∧ (NextStalledRises r α c b b' l l' H x T ∨ Crossing r α c b b' l l' H x)
  stain : ∃ x, τ ≤ x ∧ x ≤ T ∧ (Lift r α c b' b l' l H x ∨ Stain r α c b b' l l' H x)

/-- `ArrivedNext` with `NextStalledRises` and `NextStalledInside`. -/
def NextStalledArrived (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (τ T : ℕ) : Prop :=
  Arrived r α c b b' l l' H τ ∧ ((∃ x, τ ≤ x ∧ x ≤ T ∧ NextStalledRises r α c b b' l l' H x T) ∨ NextStalledInside r α c b b' l l' H τ T)

/-- `FollNext` with `NextStalledArrived`. -/
structure NextStalledFoll (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (s T : ℕ) : Prop where
  old : OldFoll r α c b b' l l' H s
  aim : Past b H (tgt r α c s l) → ¬ HalfHolds r α c b H s
  why : (∃ H τ, s ≤ τ ∧ τ ≤ T ∧ (NextStalledArrived r α c b b' l l' H τ T ∨ NextStalledArrived r α c b' b l' l H τ T)) ∨
    ∃ τ ≤ T, ((∃ g, Fo r α c g ∧ (tgt r α c s g).2 = H) ∧ MeetsLeft r α c b b' l l' H s τ T) ∨ ((∀ f, Fo r α c f → (tgt r α c s f).2 ≠ H) ∧ Back r α c b b' l l' s τ)

/-- `CalledNext` with `NextStalledFoll` and `NextStalledArrived`. -/
structure NextStalledCalled (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (s T : ℕ) : Prop where
  called : SevenLastHomeOutBack.Called r α c b b' l l' H s
  why : NextStalledFoll r α c b b' l l' H s T ∨ (AllAt r α c H s ∧ ∃ τ, s ≤ τ ∧ τ ≤ T ∧ NextStalledArrived r α c b b' l l' H τ T)

/-- `OutNext` with `NextStalledCalled`. -/
structure NextStalledOut (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t T : ℕ) : Prop where
  old : OutLess r α c b b' l l' X t
  back : ∃ u σ, (t ≤ u ∧ u < σ ∧ σ ≤ T) ∧ LastRise r α c u ∧
    (∃ H, NextStalledCalled r α c b b' l l' H σ T ∧ ((∀ f, Fo r α c f → (tgt r α c σ f).2 ≠ H) → ∃ v i, t ≤ v ∧ v < σ ∧ SevenLastHomeOutNone.Misread r α c i v)) ∧
      (∀ v, t ≤ v → v < σ → r.Looks v l' → ¬ ∃ H, HomeX (plc r α c v) H) ∧ ¬ r.EpochsBetween 3 t σ

/-- **The residual of case B with both leaders home**, for the leader `l'` whose target is off its base column: `NextStalledOut`, or `InLess` as it is. -/
def NextStalledHome (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t T : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (NextStalledOut r α c b b' l l' X t T ∨ SevenLastHomeInRest.InLess r α c b b' l l' X t)

/-! ### It is part of the old one -/

/-- `NextStalledInside` is contained in `InsideNext`. -/
theorem NextStalledInside.insideNext (h : NextStalledInside r α c b b' l l' H τ T) : InsideNext r α c b b' l l' H τ T := by
  obtain ⟨x, x1, x2, x3⟩ := h.old
  exact ⟨h.here, x, x1, x2, x3.imp NextStalledRises.old id⟩

/-- `NextStalledArrived` is contained in `ArrivedNext`. -/
theorem NextStalledArrived.arrivedNext (h : NextStalledArrived r α c b b' l l' H τ T) : ArrivedNext r α c b b' l l' H τ T :=
  ⟨h.1, h.2.imp (fun ⟨x, x1, x2, x3⟩ => ⟨x, x1, x2, x3.old⟩) NextStalledInside.insideNext⟩

/-- `NextStalledFoll` is contained in `FollNext`. -/
theorem NextStalledFoll.follNext (h : NextStalledFoll r α c b b' l l' H s T) : FollNext r α c b b' l l' H s T :=
  ⟨h.old, h.aim, h.why.imp (fun ⟨H, τ, h1, h2, h3⟩ => ⟨H, τ, h1, h2, h3.imp NextStalledArrived.arrivedNext NextStalledArrived.arrivedNext⟩) id⟩

/-- `NextStalledCalled` is contained in `CalledNext`. -/
theorem NextStalledCalled.calledNext (h : NextStalledCalled r α c b b' l l' H s T) : CalledNext r α c b b' l l' H s T :=
  ⟨h.called, h.why.imp NextStalledFoll.follNext fun ⟨k, τ, h1, h2, h3⟩ => ⟨k, τ, h1, h2, h3.arrivedNext⟩⟩

/-- **`NextStalledOut` is contained in `OutNext`.** -/
theorem NextStalledOut.outNext (h : NextStalledOut r α c b b' l l' X t T) : OutNext r α c b b' l l' X t T := by
  obtain ⟨u, σ, h1, h2, ⟨H, k, m⟩, h4⟩ := h.back
  exact ⟨h.old, u, σ, h1, h2, ⟨H, k.calledNext, m⟩, h4⟩

/-- **`NextStalledHome` is contained in `HomeNext`.** -/
theorem NextStalledHome.homeNext (h : NextStalledHome r α c b b' l l' t T) : HomeNext r α c b b' l l' t T := by
  obtain ⟨X, R, h⟩ := h
  exact ⟨X, R, h.imp NextStalledOut.outNext id⟩

/-! ### With two colours -/

/-- If some follower has the colour of `l`, so with exactly two colours, only `Spoilt` is left after `Rising`. -/
theorem NextStalledRises.hue (h : NextStalledRises r α c b b' l l' H τ T) (hue : ∃ f, Fo r α c f ∧ w.1.col f = w.1.col l) : ∃ u, τ ≤ u ∧ u ≤ T ∧ Spoilt r α c b b' l l' H u := by
  obtain ⟨u, u1, u2, u3⟩ := h.spoilt
  obtain ⟨f, hf, hc⟩ := hue
  exact ⟨u, u1, u2, u3.resolve_left fun k => k.apart.2 f hf hc⟩

/-- With exactly two colours, both of them among the followers, only `Stain` is left after `Inside`. -/
theorem NextStalledInside.two (h : NextStalledInside r α c b b' l l' H τ T) (h2 : (palette w.1.col).card = 2) (hu : Hues r α c) : ∃ u, τ ≤ u ∧ u ≤ T ∧ Stain r α c b b' l l' H u := by
  obtain ⟨u, u1, u2, u3⟩ := h.stain
  obtain ⟨f, hf, hc⟩ := all_of_two h2 hu _ (mem_palette _ l')
  exact ⟨u, u1, u2, u3.resolve_left fun k => k.apart.2 f hf hc⟩

/-! ### The reduction -/

/-- The epochs that the join needs after those of `over_or_homeNext`. -/
def nextStalledJoinEpochs (n κ : ℕ) (ρ B : ℝ) (J N S : ℕ) : ℕ := SevenLastHomeOutSpoiled.spoiltEpochs n κ ρ B J N S + (keepEpochs J N + stainEpochs J N S)

/-- `RisesTo` up to `T₁`, and `nextStalledJoinEpochs` more: over in time, or `NextStalledRises`. -/
theorem nextStalled_rises_of (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : RisesTo r α c b b' l l' H τ T₁) (h1 : τ ≤ T₁)
    (hE : r.EpochsBetween (nextStalledJoinEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) T₁ T) : NextStalledRises r α c b b' l l' H τ T := by
  have hT := epochs_le hE
  obtain ⟨h0, u, u1, u2, u3⟩ := h
  exact ⟨⟨h0, u, u1, u2.trans hT, u3⟩, rising_spoilt O n8 hB hN hJ h0 (epochs_earlier h1 (epochs_fewer hE (Nat.le_add_right _ _)))⟩

/-- `ArrivedNext` up to `T₁`, and `nextStalledJoinEpochs` more: over in time, or `NextStalledArrived`. -/
theorem nextStalled_arrived_of (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : ArrivedNext r α c b b' l l' H τ T₁) (h1 : τ ≤ T₁)
    (hE : r.EpochsBetween (nextStalledJoinEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) T₁ T) : NextStalledArrived r α c b b' l l' H τ T := by
  have hT := epochs_le hE
  refine ⟨h.1, h.2.imp (fun ⟨x, x1, x2, x3⟩ => ⟨x, x1, x2.trans hT, nextStalled_rises_of O n8 hB hN hJ x3 x2 hE⟩) fun ⟨k, x, x1, x2, x3⟩ => ⟨k, ⟨x, x1, x2.trans hT, ?_⟩, ?_⟩⟩
  · exact x3.imp (fun x3 => nextStalled_rises_of O n8 hB hN hJ x3 x2 hE) id
  · exact inside_stain k O n8 hB hN hJ (epochs_earlier h1 (epochs_fewer hE (Nat.le_add_left _ _)))

/-- **`CalledNext` up to `T₁`, and `nextStalledJoinEpochs` more**: over in time, or `NextStalledCalled`. -/
theorem nextStalled_called_of (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : CalledNext r α c b b' l l' H s T₁)
    (hE : r.EpochsBetween (nextStalledJoinEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) T₁ T) : NextStalledCalled r α c b b' l l' H s T := by
  have hT := epochs_le hE
  refine ⟨h.called, h.why.imp (fun F => ⟨F.old, F.aim, ?_⟩) fun ⟨k, τ, h1, h2, h3⟩ => ⟨k, τ, h1, h2.trans hT, nextStalled_arrived_of O n8 hB hN hJ h3 h2 hE⟩⟩
  rcases F.why with ⟨H, τ, h1, h2, h3⟩ | ⟨τ, h1, h2⟩
  · exact .inl ⟨H, τ, h1, h2.trans hT, h3.imp (fun h3 => nextStalled_arrived_of O n8 hB hN hJ h3 h2 hE) fun h3 => nextStalled_arrived_of O.symm n8 hB.symm hN hJ h3 h2 hE⟩
  · exact .inr ⟨τ, h1.trans hT, h2.imp (fun ⟨k1, k2, k3⟩ => ⟨k1, k2, k3.imp (nextStalled_endLeft_mono · hT) (nextStalled_endLeft_mono · hT)⟩) id⟩

/-- **`OutNext` up to `T₁`, and `nextStalledJoinEpochs` more**: over in time, or `NextStalledOut`. -/
theorem nextStalled_out_of (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : OutNext r α c b b' l l' X t T₁)
    (hE : r.EpochsBetween (nextStalledJoinEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) T₁ T) : NextStalledOut r α c b b' l l' X t T := by
  obtain ⟨u, σ, ⟨h1, h2, h3⟩, h4, ⟨H, k, m⟩, h5⟩ := h.back
  exact ⟨h.old, u, σ, ⟨h1, h2, h3.trans (epochs_le hE)⟩, h4, ⟨H, nextStalled_called_of O n8 hB hN hJ k hE, m⟩, h5⟩

/-- The epochs of `nextStalled_over_or_home`. -/
def nextStalledHomeEpochs (n κ : ℕ) (ρ B : ℝ) (J N S : ℕ) : ℕ := homeNextEpochs n κ ρ B J N S + nextStalledJoinEpochs n κ ρ B J N S

/-- **Case B with both leaders home**, even `n ≥ 8`, any colours: over in time, or `NextStalledHome` for one of the leaders. -/
theorem nextStalled_over_or_home (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (nextStalledHomeEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T) :
    (∃ v ≤ T, Over r α c v) ∨ NextStalledHome r α c b b' l l' t T ∨ NextStalledHome r α c b' b l' l t T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  unfold nextStalledHomeEpochs at hE
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  rcases over_or_homeNext D n8 hF hB hN hJ K st first St home home' off hE₁ with ⟨v, hv, h⟩ | ⟨X, R, h⟩ | ⟨X, R, h⟩
  · exact .inl ⟨v, hv.trans (epochs_le hE₂), h⟩
  · exact .inr (.inl ⟨X, R, h.imp (fun h => nextStalled_out_of O n8 hB hN hJ h hE₂) id⟩)
  · exact .inr (.inr ⟨X, R, h.imp (fun h => nextStalled_out_of O.symm n8 hB.symm hN hJ h hE₂) id⟩)

end join

end SevenLastHomeOutNextStalled

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
