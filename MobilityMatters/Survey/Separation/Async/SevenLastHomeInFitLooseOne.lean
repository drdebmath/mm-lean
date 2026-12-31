module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeInFitLooseSeen

@[expose] public section

/-!
# Even teams, case B with both leaders on their base columns, the target of `l'` strictly inside: the followers without an old target have one colour

Hub task 8144, after 8129 (`SevenLastHomeInFitLooseSeen.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed program.
Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result**: of the state `FitLooseFalseOne` that 8129 left open (item 1 of the task), the part in which the misreader `i` has another colour than the others is settled: the start is over in time.  The part in which `i` has their colour stays open.

**The state.**  *At the call*, at a time `v`: `l'` is at the signal point of the misreader `i` under the level `X`, `i` is at its target and `3/4` or more above its row, every other follower is exactly on its row for `X`.  A follower beside `i` can have an *old target*, under its row; `K` is the set of those.  In `FitLooseFalseOne` all followers beside `i` outside `K` have one colour, so they are all on one row.

## Results

1. **After the call** (`fitLooseOne_call`), every even `n ≥ 8`, any number of colours, every scheduler.  Let `K` have at least one and **at most `n - 7`** followers (one for `n = 8`), in any half; let `l` be at rest or aim outwards; and let `i` have another colour than every follower outside `K`.  **Then the start is over in time**, within `fitLooseOneEpochs` epochs, whatever a robot sees.
2. **The residual** (`over_or_homeFitLooseOne`): `FitLooseOneState` in place of `FitLooseSeenState`.  It is `FitLooseCallState`, and at a call with such a `K` and `l`: `FitLooseOneAll`, **all followers outside `K`, `i` among them, have one colour**, a condition on the state at `v`.  Then some old target belongs to a follower of another colour (`FitLooseOneAll.old`).
   `FitLooseOneState.seen`, `FitLooseOneLeft.seen`, `FitLooseOneNoose.seen`, `InFitLooseOne.seen` and `HomeFitLooseOne.seen` give the containment in the old ones.

## Why

* **What the second colour was needed for.**  If all resting followers are on one row `R`, a view could also show a homecoming to `R`, or a service of level `R` with both leaders at `R` on their base columns.  In 8114 and 8129 a resting follower of a second colour excludes both.
* **If `i` is near its row** when the first old target `k` moves, `i` is this follower, and the lemmas of 8129 apply with `g := i`.
* **If not, `l'` still rests strictly inside** (`FitLooseLateHold.act`), at `X - 1/3` or higher, and this excludes both readings too (`FitLooseOneUp.no_home`, `.no_serve`).  Without a good view `l'` goes only level and outwards (`FitLooseOneUp.next`).  Once it is outside, `SevenLastManyEightRest.Off.ends` ends the start.
* **Before that a good view needs `FitLooseOneSettled`**: both leaders on their base columns and `i` at an allowed height.  Then `i` is near its row, and 8129 applies again.  If that never comes, `l'` is blind, and `SevenLastHomeAlone.blind_over` ends the start (`FitLooseOneUp.ends`).

## Status

PROVED: proved here in full.  DEFINED: a definition.

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`).  *Eight* is `n8 : 8 ≤ n`.  *In time* is `ht : t ≤ T`.  *Bounds* are `hH : Low` (at the start no leader is more than `H` over a robot) and `hN` (a lower bound for `N`); `hJ` is one for `J`; *Frame* is `hF : IsFrame`.
*Rooted* is `K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from `s` on before `t`).  *Hues* is `hue` (two followers of different colours).  *Up* is `S : FitLooseOneUp` at `t` for `k`, `i` and a set `F`.  *Mute* is `M : FitLooseSeenMute` (`G`, and `i` for `g`, the team at `v`).
*Team* is `tm₀` (the team at `v`), *Mem* is `mem` (`i` is a follower of the half of `l'`), `ki` says that `k` is not `i`.  *Unsettled* is `no` (not `FitLooseOneSettled` at `t`).  *More* is `hE` with `fitLooseOneEpochs` epochs from `T₁` to `T`.

| Statement | Hypotheses | Status |
|---|---|---|
| **`fitLooseOne_call`** | `S : FitLooseRestSet` at `v`, Open, Eight, Bounds, `hJ`, Hues, `at_` (`l'` at its target), `hi` (`i` at its target), `few : FitLooseCallFew` (the old targets are those of `K`, one or more and at most `n - 7`, and `l` is at rest or aims outwards), `odd` (`i` has another colour than every other follower outside `K`), `hE` (`fitLooseOneEpochs` epochs from `v`) | PROVED: contradiction |
| **`over_or_homeFitLooseOne`** | Duo, Eight, Frame, Bounds, `hJ`, Rooted, `St : LastStep` at `t`, `home`, `home'` (both leaders on their base columns), `off` (the target of a leader is off its base column), `hE` (`crestEpochs`, twice `lostEpochs J N + 1`, `fitLooseSeenEpochs` and `fitLooseOneEpochs` epochs) | PROVED: over in time, or `HomeFitLooseOne` for one of the two leaders |
| `fitLooseOne_state`, `fitLooseOne_noose`, `fitLooseOne_inFit` | `h` (`FitLooseSeenState` at `v`, `FitLooseSeenNoose`, `InFitLooseSeen`, up to `T₁`), Open, Eight, Bounds, `hJ`, More; for the first also `vT : v ≤ T₁` and Hues at `v` | PROVED: `FitLooseOneState`, `FitLooseOneNoose`, `InFitLooseOne`, up to `T` |
| `FitLooseOneState.seen`, `FitLooseOneLeft.seen`, `FitLooseOneNoose.seen`, `InFitLooseOne.seen`, `HomeFitLooseOne.seen` | `h`, the state named | PROVED: `FitLooseSeenState`, `FitLooseSeenLeft`, `FitLooseSeenNoose`, `InFitLooseSeen`, `HomeFitLooseSeen` |
| `FitLooseOneAll.one` | `h : FitLooseOneAll` | PROVED: `FitLooseFalseOne` |
| `FitLooseOneAll.old` | `h : FitLooseOneAll`, `iK` (`i` is a follower outside `K`), Hues | PROVED: a member of `K` has another colour than `i` |
| **`FitLooseOneUp.ends`** | Up, Open, Eight, Bounds, `hJ`, Team, Mem, `ki`, `I0` (`I` holds at `t`), `step` (one event keeps `I` while Up and Unsettled), `fin` (Up and `FitLooseOneSettled` exclude `I`), `E₁` (`lostEpochs J N` epochs up to `T₁`), `E₂` (`N + 2` epochs from `T₁`) | PROVED: contradiction |
| `FitLooseOneUp.ends_mute` | Up, Open, Eight, Bounds, `hJ`, Team, Mem, `ki`, `hue` (`i` has another colour than a member of `F`), `due` (`k` does not call the leader of its half), `hE` (twice `lostEpochs J N` epochs) | PROVED: contradiction |
| `FitLooseOneUp.ends_fits` | Up, Open, Mute, `GF` (`G` is in `F`), Eight, Bounds, `hJ`, Mem, `ki`, `fits` (every follower beside `i` is as in `FitLooseSeenFits` or `FitLooseOneBad`), `hE` (`fitLooseOneEpochs` epochs less one) | PROVED: contradiction |
| `FitLooseOneUp.next` | Up, Open, Eight, Team, Mem, `ki`, In time, Unsettled | PROVED: Up after one event, or `l'` is outside (`SevenLastManyEightRest.Off`) |
| `FitLooseOneUp.held` | Up, Duo, `h` (`FitLooseOneSettled`), `hi` (`i` is a follower), `hue` (as above), `fi`, `hf`, `low` (`f`, not `i`, is a follower under its row with its target) | PROVED: `FitLooseFalseHeld` for `f` |
| `FitLooseOneUp.no_home` | Up, Duo | PROVED: no homecoming is seen |
| `FitLooseOneUp.no_serve`; `.home` | Up, Duo, `tm` (the team at `t`), `ko` (`o` is not `k`), `cf` (the colours of the other followers are the true ones); for the first also `hc` (the colours are present), for the second `hS` (a final view) | PROVED: `o` sees no service; both leaders are on their base columns |
| `FitLooseOneUp.glance` | Up, Open, In time, `hl`, `kj`, `hj` (`j`, a follower other than `k`, looks) | PROVED: `j` stays, or both leaders are on their base columns and `j` reads `X`, with its target |
| `FitLooseOneUp.still` | Up, Open, Team, `hi`, Unsettled, In time, `hl`, `kj`, `ij`, `hj`, `near` (`j`, a follower other than `k` and `i`, looks within `1/4` of its row) | PROVED: `j` stays |
| `FitLooseOneUp.dive` | Up, Open, Team, `hi`, Unsettled, Eight, In time, `hl`, `fi`, `hf` (`f`, a follower other than `i`, looks), `y1`, `y2` (`y` is its row or up to `1/4` less), `low` (`f` is under `y`) | PROVED: its new target is under `y` |
| `FitLooseOneUp.sight` | Up, Duo, `hp` (`p` is a leader), `hS` (it has a good view) | PROVED: the team is on its columns, both leaders are on their base columns, the view is a final phase for `X` |
| `FitLooseOneUp.settled` | Up, Duo, Team, Mem, `hS` (`l'` has a good view) | PROVED: `FitLooseOneSettled` |
| `FitLooseOneUp.rows`; `.three` | Up | PROVED: `F` is on its rows; it has three members |
| `fitLooseOne_step` | Up, Open, Eight, Team, `hi`, `GF`, In time, Unsettled, `fi`, `hf` (`f` is a follower other than `i`), `h` (`FitLooseSeenFits` or `FitLooseOneBad` for `f`) | PROVED: the same after one event |
| `fitLooseOne_late` | `h : FitLooseSeenLate` at `t`, Up, Open, Team, In time, `ki`, `hi` | PROVED: `FitLooseSeenLate` after one event |
| `fitLooseOne_rim` | Duo, `h : FitLooseSeenOut` for `l`, `rim` (`l` does not go inside from `2/5` or farther out), `look` (nor does a look send it inwards) | PROVED: both after one event |
| `FitLooseOneUp`, `FitLooseOneSettled`, `FitLooseOneBad`, `fitLooseOneEpochs`, `FitLooseOneAll`, `FitLooseOneState`, `FitLooseOneLeft`, `FitLooseOneNoose`, `InFitLooseOne`, `HomeFitLooseOne` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.

**Not covered here.**

* **What follows `InFitLooseOne`**, and which of its cases occur at a first last step.  In full they are, all with the fields of `InFitLooseRest`:
  * *case (1), `Ready`, `CanFit` and `FitLooseOneLeft`*: a misread colour, `Crest`, the misreader is `j` itself, two follower colours, `l` at `(b, X)` with its target strictly inside (b) or at rest beside a follower under way (c), **and** one of these:
    * `FitLooseRestHigh` (item 4 of the task): a follower of the half of `l` is above its row for `X` at `t`.  Nothing new here;
    * at the call, one or more and at most `n - 7` old targets, `l` at rest or aiming outwards, and **`FitLooseOneAll`** (the rest of item 1 of the task): all followers without an old target have one colour, `i` too, with `FitLooseCallShallow` or `FitLooseCallDown` later, as in 8092.  A new service on the row of that colour, or a homecoming to it, is not excluded there;
    * at the call, **more than `n - 7` old targets** (two or more for `n = 8`; item 2 of the task): as in 8073, with `FitLooseLateMany` at the call or `FitLooseLateHome` later;
    * at the call, **`l` under way inwards** (only case (b); item 3 of the task), with or without old targets of followers: as in 8073, with `FitLooseLateMany` at the call or `FitLooseLateHome` later;
    * *too early* (only case (b)): `l` is at its target strictly inside and `l'` has not arrived.  Nothing new here.
  * *case (2), `Ready` for `l`*: as in `SevenLastHomeInFit.lean`, with `Shallow` or a later state `Fallen`, and two follower colours.  Nothing new here.
  * *no misread colour, `Perch`* with at least three colours and `PerchLeft`.  Nothing new here.
  None of them is shown to end, nor to be impossible, and no run with one of them is given.  No run that reaches the hypotheses of `fitLooseOne_call` is given either.
* `FitLooseOneAll` is a condition on the state at the call, but `FitLooseOneState` still holds the later states of `FitLooseCallState`, so it depends on the run up to `T`.
* **The target of `l'` outside** (`OutRest`): not treated, and kept in `HomeFitLooseOne` as it is, for every even `n ≥ 8`.
* **A leader off its base column at `t`**; case C; **`n = 6`**; odd teams; case A2.1.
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

namespace SevenLastHomeInFitLooseOne

/-! ## 1. A follower is under its row while the leader `l'` is still up -/

section up

open SevenSpan (plc tgt)
open SevenOver (HomeX)
open SevenMixed (Duo Snd)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of)
open SevenLastBadInside (Shown)
open SevenLastManyEight (mix_lt)
open SevenLastManyEightRest (Off)
open SevenReturns (offs_mix)
open SevenRowGroups (offs_base ne_zero)
open SevenLastFalls (Views)
open SevenSeenInside (seenBy)
open SevenHaltSix (Fit haltEpochs)
open SevenLastHomeInStray (le_next ge_next)
open SevenLastHomeInCrestEight (lostEpochs)
open SevenLastHomeInFitLooseCall (fitLooseCall_serve fitLooseCall_final)
open SevenLastHomeInFitLooseFalse
open SevenLastHomeInFitLooseSeen

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' H X β y : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' k j p i f : Fin w.1.n} {t v T T₁ N J : ℕ} {F G : Finset (Fin w.1.n)}

/-- **`k` is under its row while `l'` is up**: four or more followers in `F` rest on their rows; `l'` is not outside, at `X - 1/3` or higher with its target, and it goes outwards only level; both leaders are as in `FitLooseSeenOut`, and `l` does not go inside from `2/5` or farther out; the misreader `i` is as in `FitLooseSeenLate`.  Nothing is said about colours. -/
structure FitLooseOneUp (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' X : ℝ) (l l' k i : Fin w.1.n) (F : Finset (Fin w.1.n)) (v t : ℕ) : Prop where
  inn : Inner w.1.n (plc r α c t k).1
  low : (plc r α c t k).2 < rowOf w.1.col X k ∧ (tgt r α c t k).2 < rowOf w.1.col X k
  rest : ∀ j ∈ F, Inner w.1.n (plc r α c t j).1 ∧ (plc r α c t j).2 = rowOf w.1.col X j ∧ tgt r α c t j = plc r α c t j
  card : 4 ≤ F.card
  free : i ∉ F
  side : offs b' (plc r α c t l').1 ≤ 0
  high : X - 1 / 3 ≤ (plc r α c t l').2 ∧ X - 1 / 3 ≤ (tgt r α c t l').2
  lev : offs b' (tgt r α c t l').1 ≤ 0 ∨ (tgt r α c t l').2 = (plc r α c t l').2
  out : FitLooseSeenOut r α c b l t
  out' : FitLooseSeenOut r α c b' l' t
  rim : 2 / 5 ≤ offs b (plc r α c t l).1 → 2 / 5 ≤ offs b (tgt r α c t l).1
  late : FitLooseSeenLate r α c X v i t

/-- **Both leaders are on their base columns, and the place of `i` is allowed.** -/
def FitLooseOneSettled (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' X : ℝ) (l l' i : Fin w.1.n) (v t : ℕ) : Prop :=
  FitLooseSeenHome r α c b b' l l' t ∧ Fit w.1.col (plc r α c v) i (gap w.1.col (plc r α c t) X i)

/-- One event for a leader that does not aim inwards. -/
theorem fitLooseOne_rim (D : Duo r α c e b b' l l') (h : FitLooseSeenOut r α c b l t) (rim : 2 / 5 ≤ offs b (plc r α c t l).1 → 2 / 5 ≤ offs b (tgt r α c t l).1)
    (look : r.Looks t l → min (2 / 5) (offs b (plc r α c t l).1) ≤ offs b (tgt r α c (t + 1) l).1) :
    FitLooseSeenOut r α c b l (t + 1) ∧ (2 / 5 ≤ offs b (plc r α c (t + 1) l).1 → 2 / 5 ≤ offs b (tgt r α c (t + 1) l).1) := by
  obtain ⟨h1, h2⟩ := h
  unfold FitLooseSeenOut
  rcases D.one t l with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · have e3 : offs b (plc r α c (t + 1) l).1 = (1 - γ) * offs b (plc r α c t l).1 + γ * offs b (tgt r α c t l).1 := by
      rw [e1, SevenOver.part_fst, offs_mix D.b0]; ring
    rw [e2, e3]
    have g2 := sub_nonneg.2 g1
    refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩
    · by_contra h3
      have h4 := not_le.1 fun h4 => h3 (h1 h4)
      rcases g0.eq_or_lt with rfl | g0
      · linarith
      · nlinarith [mul_pos_of_neg_of_neg (neg_neg_of_pos g0) (not_le.1 h3), mul_nonneg g2 (neg_nonneg.2 h4.le)]
    · by_contra h3
      have h4 := not_lt.1 fun h4 => h3 (h2 h4)
      nlinarith [mul_nonneg g0 (neg_nonneg.2 (not_lt.1 h3)), mul_nonneg g2 (neg_nonneg.2 h4)]
    · by_contra h3
      have h4 := not_le.1 fun h4 => h3 (rim h4)
      have h3 := not_le.1 h3
      rcases g0.eq_or_lt with rfl | g0
      · linarith
      · nlinarith [mul_pos g0 (sub_pos.2 h3), mul_nonneg g2 (sub_nonneg.2 h4.le)]
  · have h3 := look hl
    rw [e1]
    exact ⟨⟨fun h => (le_min (by norm_num) h).trans h3, fun h => (lt_min (by norm_num) h).trans_le h3⟩, fun h => (le_min le_rfl h).trans h3⟩

namespace FitLooseOneUp

theorem rows (S : FitLooseOneUp r α c b b' X l l' k i F v t) : ∀ j ∈ F, Foll w.1.n (plc r α c t j).1 ∧ (plc r α c t j).2 = rowOf w.1.col X j := fun j hj => ⟨(S.rest j hj).1.foll, (S.rest j hj).2.1⟩

/-- There is no home line: `l'` is too high for one. -/
theorem no_home (S : FitLooseOneUp r α c b b' X l l' k i F v t) (D : Duo r α c e b b' l l') : ¬ ∃ H, HomeX (plc r α c t) H := by
  rintro ⟨H, h, h', -⟩
  obtain ⟨u, hu⟩ := Finset.card_pos.1 (lt_of_lt_of_le (by norm_num) S.card)
  obtain ⟨u1, u2, -⟩ := S.rest u hu
  have h1 := (h' b' l' (D.lead' t)).2
  have h2 := h u u1
  have h3 := rowOf_le w.1.col X u
  linarith [S.high.1, S.side]

/-- No robot but `k` sees a service. -/
theorem no_serve (S : FitLooseOneUp r α c b b' X l l' k i F v t) (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) {o : Fin w.1.n} (ko : k ≠ o) {c' : Fin w.1.n → Fin w.1.m} {h Ξ : ℝ}
    (hc : ∀ j, c' j ∈ palette w.1.col) (cf : ∀ f, f ≠ o → Foll w.1.n (plc r α c t f).1 → c' f = w.1.col f) : ¬ InService w.1.n (palette w.1.col) (Shown (plc r α c t) c' h) Ξ := fun hS => by
  have h1 := Finset.pred_card_le_card_erase (s := F) (a := o)
  have h2 := S.card
  obtain ⟨p, hp, q, hq, s, hs, pq, ps, qs⟩ := Finset.two_lt_card.1 (show 2 < (F.erase o).card by omega)
  have g : ∀ {j}, j ∈ F.erase o → o ≠ j ∧ Foll w.1.n (plc r α c t j).1 ∧ (plc r α c t j).2 = rowOf w.1.col X j := fun h => ⟨(Finset.ne_of_mem_erase h).symm, S.rows _ (Finset.mem_of_mem_erase h)⟩
  exact fitLooseCall_serve (l₀ := l) tm D.even (D.lead t).1 (D.lead' t).1 D.ne (D.lead' t) S.high.1 hc cf S.inn.foll ko.symm S.low.1 (g hp).2.1 (g hq).2.1 pq (g hp).1 (g hq).1 (g hp).2.2 (g hq).2.2
    (.inr ⟨s, ⟨ps, qs, (g hs).1⟩, (g hs).2⟩) hS

/-- A final view of a robot other than `k`: both leaders are on their base columns. -/
theorem home (S : FitLooseOneUp r α c b b' X l l' k i F v t) (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) {o : Fin w.1.n} (ko : k ≠ o) {c' : Fin w.1.n → Fin w.1.m} {h Ξ : ℝ}
    (cf : ∀ f, f ≠ o → Foll w.1.n (plc r α c t f).1 → c' f = w.1.col f) (hS : InFinal w.1.n (palette w.1.col) (Shown (plc r α c t) c' h) Ξ) : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β := by
  have h1 := Finset.pred_card_le_card_erase (s := F) (a := o)
  have h2 := S.card
  obtain ⟨u, hu, u', hu', uv⟩ := Finset.one_lt_card.1 (show 1 < (F.erase o).card by omega)
  obtain ⟨u1, u2⟩ := S.rows u (Finset.mem_of_mem_erase hu)
  obtain ⟨v1, v2⟩ := S.rows u' (Finset.mem_of_mem_erase hu')
  exact (fitLooseCall_final tm D.even (D.lead t).1 (D.lead' t).1 D.ne S.inn.foll ko.symm S.low.1 u1 v1 uv (Finset.ne_of_mem_erase hu).symm (Finset.ne_of_mem_erase hu').symm u2 v2 cf hS).1.2

theorem three (S : FitLooseOneUp r α c b b' X l l' k i F v t) : 3 ≤ F.card := by have := S.card; omega

/-- **A look of a follower `j` other than `k`**: it stays, or both leaders are on their base columns and it reads `X`. -/
theorem glance (S : FitLooseOneUp r α c b b' X l l' k i F v t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hl : r.Looks t j) (kj : k ≠ j) (hj : Inner w.1.n (plc r α c t j).1) :
    tgt r α c (t + 1) j = plc r α c t j ∨ (FitLooseSeenHome r α c b b' l l' t ∧ ∃ a, Views w.1.col (plc r α c t) j a X ∧ (|gap w.1.col (plc r α c t) X j| ≤ 1 / 4 → a = w.1.col j) ∧
      ∃ γ s : ℝ, 0 ≤ γ ∧ γ ≤ 1 ∧ (tgt r α c (t + 1) j).2 = (plc r α c t j).2 + γ * (row X (rk (palette w.1.col) a) + s - (plc r α c t j).2) ∧
        ((s = -(1 / 4) ∧ ∃ β p, Leads (plc r α c t) β p ∧ w.1.col p = a ∧ Own β (plc r α c t j).1 ∧ SevenLastDown.Closest (plc r α c t) w.1.col a j β) ∨
          (s = 1 / 4 ∧ ∃ β p, Leads (plc r α c t) β p ∧ w.1.col p = a ∧ ¬ Own β (plc r α c t j).1 ∧ SevenLastDown.Closest (plc r α c t) w.1.col a j β) ∨ s = 0)) := by
  have D := O.duo
  obtain ⟨-, -, hT⟩ := D.look hl
  by_cases hz : tgt r α c (t + 1) j = plc r α c t j
  · exact .inl hz
  right
  have out : ¬ ∃ β p, Leads (plc r α c t) β p ∧ 0 < offs β (plc r α c t p).1 := fun ⟨β, p, hp, h⟩ => hz (SevenLastInsideOld.out_still O ht hj hT hp h)
  have tm := FitLooseFalseHeld.team D out
  have hh : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β := by
    rcases SevenLastBadInside.gate tm (O.no_wait ht) (S.no_home D) hj.foll hT with h | ⟨c', hc, cf, Ξ, h | h⟩
    · exact absurd h hz
    · exact absurd h (S.no_serve D tm kj hc cf)
    · exact S.home D tm kj cf h
  rcases SevenLastDown.look_why tm D.even hj.foll hT hh with h | ⟨a, Ξ, V, γ, s, g0, g1, ez, hs⟩
  · exact absurd h hz
  have aj : |gap w.1.col (plc r α c t) X j| ≤ 1 / 4 → a = w.1.col j := fun near => by
    obtain ⟨n1, n2⟩ := abs_le.1 near
    obtain ⟨u, hu⟩ := Finset.card_pos.1 (show 0 < (F.erase j).card by
      have := Finset.pred_card_le_card_erase (s := F) (a := j)
      have := S.card
      omega)
    obtain ⟨u1, u2⟩ := S.rows u (Finset.mem_of_mem_erase hu)
    obtain ⟨m1, m2⟩ := abs_le.1 (V.others u (Finset.ne_of_mem_erase hu) u1).1
    obtain ⟨o1, o2⟩ := abs_le.1 V.own.1
    unfold gap at m1 m2 n1 n2
    rw [u2] at m1 m2
    unfold rowOf row at m1 m2 n1 n2
    unfold row at o1 o2
    exact rk_eq_of_mem V.mem (mem_palette _ j) (fitLooseFalse_rank (by linarith) (by linarith))
  obtain rfl := fitLooseFalse_views tm D.even (D.lead t).1 (D.lead' t).1 D.ne V S.three S.rows fun h => aj (by unfold gap; rw [(S.rows j h).2, sub_self, abs_zero]; norm_num)
  refine ⟨⟨hh b l (D.lead t), hh b' l' (D.lead' t)⟩, a, V, aj, γ, s, g0, g1, ez, ?_⟩
  rcases hs with ⟨h, ⟨β, p, h1, h2, h3, -, h4⟩, -⟩ | ⟨h, h1⟩ | ⟨h, -⟩
  · exact .inl ⟨h, β, p, h1, h2, h3, h4⟩
  · exact .inr (.inl ⟨h, h1⟩)
  · exact .inr (.inr h)

/-- **A follower within `1/4` of its row that looks stays**, if the state is not `FitLooseOneSettled`. -/
theorem still (S : FitLooseOneUp r α c b b' X l l' k i F v t) (O : Opn r α c e b b' l l' T) (tm₀ : Team (plc r α c v) w.1.col e) (hi : Inner w.1.n (plc r α c v i).1) (no : ¬ FitLooseOneSettled r α c b b' X l l' i v t)
    (ht : t ≤ T) (hl : r.Looks t j) (kj : k ≠ j) (ij : i ≠ j) (hj : Inner w.1.n (plc r α c t j).1) (near : |gap w.1.col (plc r α c t) X j| ≤ 1 / 4) : tgt r α c (t + 1) j = plc r α c t j := by
  refine (S.glance O ht hl kj hj).resolve_right fun ⟨h, a, V, ha, _⟩ => no ⟨h, ?_⟩
  obtain rfl := ha near
  exact (fitLooseSeen_fit V ij (O.duo.inner t hi).foll).same (h.team O.duo) tm₀

/-- **A look of a follower `f` under `y`**, its row or up to `1/4` less, keeps it there, if the state is not `FitLooseOneSettled`. -/
theorem dive (S : FitLooseOneUp r α c b b' X l l' k i F v t) (O : Opn r α c e b b' l l' T) (tm₀ : Team (plc r α c v) w.1.col e) (hi : Inner w.1.n (plc r α c v i).1) (no : ¬ FitLooseOneSettled r α c b b' X l l' i v t)
    (n8 : 8 ≤ w.1.n) (ht : t ≤ T) (hl : r.Looks t f) (fi : i ≠ f) (hf : Inner w.1.n (plc r α c t f).1) (y1 : rowOf w.1.col X f - 1 / 4 ≤ y) (y2 : y ≤ rowOf w.1.col X f) (low : (plc r α c t f).2 < y) : (tgt r α c (t + 1) f).2 < y := by
  have D := O.duo
  obtain ⟨-, -, hT⟩ := D.look hl
  by_cases hz : tgt r α c (t + 1) f = plc r α c t f
  · rw [hz]; exact low
  have out : ¬ ∃ β p, Leads (plc r α c t) β p ∧ 0 < offs β (plc r α c t p).1 := fun ⟨β, p, hp, h⟩ => hz (SevenLastInsideOld.out_still O ht hf hT hp h)
  have tm := FitLooseFalseHeld.team D out
  by_cases hh : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β
  swap
  · push Not at hh
    obtain ⟨-, -, -, -, -, -, h⟩ := SevenLateSignals.gate_both tm (by omega) D.even (O.no_wait ht) (S.no_home D) hf.foll hT hz hh
    exact h.trans_lt low
  rcases SevenLastDown.look_why tm D.even hf.foll hT hh with h | ⟨a, Ξ, V, γ, s, g0, g1, ez, hs⟩
  · exact absurd h hz
  obtain rfl := fitLooseFalse_views tm D.even (D.lead t).1 (D.lead' t).1 D.ne V S.three S.rows fun h => absurd (S.rest f h).2.1 (low.trans_le y2).ne
  by_cases ha : a = w.1.col f
  · subst ha
    exact absurd ⟨⟨hh b l (D.lead t), hh b' l' (D.lead' t)⟩, (fitLooseSeen_fit V fi (D.inner t hi).foll).same tm tm₀⟩ no
  have own := abs_le.1 V.own.1
  have s4 : s ≤ 1 / 4 := by rcases hs with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> linarith
  have hr : rk (palette w.1.col) a ≠ rk (palette w.1.col) (w.1.col f) := fun h => ha (rk_eq_of_mem V.mem (mem_palette _ _) h)
  unfold rowOf at y1 y2
  unfold row at y1 y2 own ez
  rcases Nat.lt_or_gt_of_ne hr with h | h
  · have h : (rk (palette w.1.col) a : ℝ) + 1 ≤ rk (palette w.1.col) (w.1.col f) := by exact_mod_cast h
    linarith [own.1]
  · have h : (rk (palette w.1.col) (w.1.col f) : ℝ) + 1 ≤ rk (palette w.1.col) a := by exact_mod_cast h
    rw [ez]
    exact mix_lt g0 g1 low (by linarith)

/-- **A good view of a leader `p`** is that of a final phase for `X`, with both leaders on their base columns. -/
theorem sight (S : FitLooseOneUp r α c b b' X l l' k i F v t) (D : Duo r α c e b b' l l') (hp : Leads (plc r α c t) β p) (hS : Snd w.1.col (plc r α c t) p) :
    Team (plc r α c t) w.1.col e ∧ (∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) ∧ ∃ a ∈ palette w.1.col, InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) X := by
  have inn := SevenLastHomeOld.in_of_snd D hS
  have tm : Team (plc r α c t) w.1.col e := SevenLastMono.team_in D inn.1 inn.2
  have kl : k ≠ p := fun h => S.inn β hp.1 (by rw [h]; exact hp.2)
  have fl : ∀ {f}, Foll w.1.n (plc r α c t f).1 → f ≠ p := fun hf h => by subst h; exact tm.not_foll hp hf
  obtain ⟨a, ha, -, Ξ, h1⟩ := hS
  have e1 : Shown (plc r α c t) (fun j => if j = p then a else w.1.col j) 0 = seenBy w.1.col (plc r α c t) p a := by
    unfold Shown; simp only [sub_zero]
  have hc : ∀ j, (fun j => if j = p then a else w.1.col j) j ∈ palette w.1.col := fun j => by
    show (if j = p then a else w.1.col j) ∈ _
    split_ifs
    · exact ha
    · exact mem_palette _ j
  have cf : ∀ f, f ≠ p → Foll w.1.n (plc r α c t f).1 → (fun j => if j = p then a else w.1.col j) f = w.1.col f := fun f hf _ => ite_eq_right hf
  have h1 : InService w.1.n (palette w.1.col) (Shown (plc r α c t) (fun j => if j = p then a else w.1.col j) 0) Ξ ∨ InFinal w.1.n (palette w.1.col) (Shown (plc r α c t) (fun j => if j = p then a else w.1.col j) 0) Ξ := by
    rw [e1]; exact h1
  rcases h1 with h1 | h1
  · exact absurd h1 (S.no_serve D tm kl hc cf)
  have hh := S.home D tm kl cf h1
  have cf' : ∀ f, Foll w.1.n (plc r α c t f).1 → (fun j => if j = p then a else w.1.col j) f = w.1.col f := fun f hf => cf f (fl hf) hf
  have gp : ∀ {u}, u ∈ F → gap w.1.col (plc r α c t) (Ξ + 0) u = X - Ξ := fun hu => by unfold gap; rw [(S.rows _ hu).2]; unfold rowOf row; ring
  obtain rfl : Ξ = X := by
    by_contra hne
    have L0 : X - Ξ ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
    obtain ⟨u₁, hu₁, u₂, hu₂, u₃, hu₃, n1, n2, n3⟩ := Finset.two_lt_card.1 (show 2 < F.card from S.three)
    have mem : ∀ {u}, u = u₁ ∨ u = u₂ ∨ u = u₃ → u ∈ F := by rintro u (rfl | rfl | rfl) <;> assumption
    refine fitLooseFalse_level (κ := fun j => if j = p then a else w.1.col j) (L := X - Ξ) tm D.even (D.lead t).1 (D.lead' t).1 D.ne n1 n2 n3 fun u hu => ⟨(S.rows u (mem hu)).1, ?_⟩
    obtain ⟨-, -, ⟨β, P, h2, h3, h4, h5⟩, -⟩ := SevenLastHomeInTop.calls_of cf' h1 (S.rows u (mem hu)).1 (by rw [gp (mem hu)]; exact L0)
    rw [gp (mem hu)] at h5
    exact ⟨β, P, h2, h3, h5, fun v hv => h4 v (S.rows v (mem hv)).1⟩
  exact ⟨tm, hh, a, ha, by rw [← e1]; exact h1⟩

/-- **A good view of `l'`** comes only in the state `FitLooseOneSettled`. -/
theorem settled (S : FitLooseOneUp r α c b b' X l l' k i F v t) (D : Duo r α c e b b' l l') (tm₀ : Team (plc r α c v) w.1.col e) (mem : Inner w.1.n (plc r α c v i).1 ∧ Own b' (plc r α c v i).1)
    (hS : Snd w.1.col (plc r α c t) l') : FitLooseOneSettled r α c b b' X l l' i v t := by
  obtain ⟨tm, hh, ⟨a, ha, hI⟩⟩ := S.sight D (D.lead' t) hS
  refine ⟨⟨hh b l (D.lead t), hh b' l' (D.lead' t)⟩, by_contra fun no => no ?_⟩
  have pos := S.late.above no
  have hi := D.inner t mem.1
  have own : Own b' (plc r α c t i).1 := by rw [D.column t mem.1]; exact mem.2
  have e1 : Shown (plc r α c t) (fun j => if j = l' then a else w.1.col j) 0 = seenBy w.1.col (plc r α c t) l' a := by
    unfold Shown; simp only [sub_zero]
  have cf' : ∀ f, Foll w.1.n (plc r α c t f).1 → (fun j => if j = l' then a else w.1.col j) f = w.1.col f := fun f hf => ite_eq_right fun h => by subst h; exact tm.not_foll (D.lead' t) hf
  obtain ⟨h2, -, ⟨β, p, hp, cp, cl, tp⟩, -⟩ := SevenLastHomeInTop.calls_of cf' (by rw [e1]; exact hI) hi.foll (by rw [add_zero]; exact pos.ne')
  rw [add_zero] at h2 tp
  have nb : ¬ Own β (plc r α c t i).1 := tp.elim (fun h => absurd h.1 pos.not_gt) And.right
  have pl : p ≠ l' := fun h => by
    subst h
    obtain rfl : β = b' := tm.lead_base hp (D.lead' t)
    exact nb own
  have cp : w.1.col p = w.1.col i := (ite_eq_right pl).symm.trans cp
  exact Fit.same tm tm₀ ⟨h2, fun _ => ⟨β, p, hp, ⟨hi.foll, cp.symm, fun f hf hc => cl f hf (hc.trans cp)⟩, tp⟩⟩

end FitLooseOneUp

/-- One event for the misreader; the proof of `FitLooseSeenLate.next` with the present state. -/
theorem fitLooseOne_late (h : FitLooseSeenLate r α c X v i t) (S : FitLooseOneUp r α c b b' X l l' k i F v t) (O : Opn r α c e b b' l l' T) (tm₀ : Team (plc r α c v) w.1.col e) (ht : t ≤ T) (ki : k ≠ i) (hi : Inner w.1.n (plc r α c t i).1) :
    FitLooseSeenLate r α c X v i (t + 1) := by
  have D := O.duo
  unfold FitLooseSeenLate
  rcases D.one t i with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, e0, e1, -⟩
  · have e3 : gap w.1.col (plc r α c (t + 1)) X i = gap w.1.col (plc r α c t) X i + γ * ((tgt r α c t i).2 - rowOf w.1.col X i - gap w.1.col (plc r α c t) X i) := by
      unfold gap; rw [e1]; show _ + γ * (_ - _) - _ = _; ring
    have g2 := sub_nonneg.2 g1
    rw [e2, e3]
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine .inl ⟨h1, ?_⟩
      rcases h2 with h2 | h2
      · exact .inl (h2.mix h1 g0 g1)
      by_cases h3 : 0 ≤ gap w.1.col (plc r α c t) X i + γ * ((tgt r α c t i).2 - rowOf w.1.col X i - gap w.1.col (plc r α c t) X i)
      · exact .inr h3
      left
      have h3 := not_le.1 h3
      have h4 : (tgt r α c t i).2 - rowOf w.1.col X i < 0 := by
        by_contra h
        nlinarith [mul_nonneg g0 (not_lt.1 h), mul_nonneg g2 h2]
      obtain ⟨β, p, hp, hc, ht⟩ := h1.2 h4.ne
      refine ⟨abs_le.2 ⟨?_, by linarith⟩, fun _ => ⟨β, p, hp, hc, .inl ⟨h3, (ht.resolve_right fun h => absurd h.1 h4.not_gt).2⟩⟩⟩
      nlinarith [(abs_le.1 h1.1).1, mul_nonneg g2 h2]
    · exact .inr (.inl ⟨h1, by nlinarith⟩)
    · refine .inr (.inr ⟨?_, h2⟩)
      nlinarith [mul_nonneg g0 (sub_nonneg.2 h2.le), mul_nonneg g2 (sub_nonneg.2 h1.le), mul_pos_of_neg_of_neg (show (1/4 : ℝ) - gap w.1.col (plc r α c t) X i < 0 by linarith) (show (1/4 : ℝ) - ((tgt r α c t i).2 - rowOf w.1.col X i) < 0 by linarith)]
  · have eg : (tgt r α c t i).2 - rowOf w.1.col X i = gap w.1.col (plc r α c t) X i := by rw [e0]; rfl
    rw [e1]
    rw [FitLooseSeenLate, eg] at h
    rcases S.glance O ht hl ki hi with h1 | ⟨hh, a, V, ha, γ, s, g0, g1, ez, hs⟩
    · rw [h1]; exact h
    have tm := hh.team D
    obtain ⟨o1, o2⟩ := abs_le.1 V.own.1
    have g2 := sub_nonneg.2 g1
    by_cases near : |gap w.1.col (plc r α c t) X i| ≤ 1 / 4
    · obtain rfl := ha near
      have ez : (tgt r α c (t + 1) i).2 - rowOf w.1.col X i = gap w.1.col (plc r α c t) X i + γ * (s - gap w.1.col (plc r α c t) X i) := by unfold gap; rw [ez]; unfold rowOf; ring
      rw [ez]
      have fs : (s = -(1 / 4) ∨ s = 1 / 4 → ∃ β p, Leads (plc r α c v) β p ∧ Caller w.1.col (plc r α c v) β p i ∧ Towards (plc r α c v) β i s) := by
        have cl : ∀ {β p}, w.1.col p = w.1.col i → SevenLastDown.Closest (plc r α c t) w.1.col (w.1.col i) i β → Caller w.1.col (plc r α c t) β p i := fun cp hC => ⟨hi.foll, cp.symm, fun f hf hc => by
          by_cases fi : f = i
          · rw [fi]
          · exact hC f fi hf (hc.trans cp)⟩
        intro _
        rcases hs with ⟨rfl, β, p, hp, cp, own, hC⟩ | ⟨rfl, β, p, hp, cp, own, hC⟩ | rfl
        · exact ⟨β, p, (tm.same_lead tm₀).2 hp, tm.same_caller tm₀ (cl cp hC), SevenHaltSix.towards_same tm tm₀ hi.foll (.inl ⟨by norm_num, own⟩)⟩
        · exact ⟨β, p, (tm.same_lead tm₀).2 hp, tm.same_caller tm₀ (cl cp hC), SevenHaltSix.towards_same tm tm₀ hi.foll (.inr ⟨by norm_num, own⟩)⟩
        · norm_num at *
      have Fs : Fit w.1.col (plc r α c v) i s := by
        rcases hs with ⟨h, -⟩ | ⟨h, -⟩ | h
        · exact ⟨by rw [h]; norm_num, fun _ => fs (.inl h)⟩
        · exact ⟨by rw [h]; norm_num, fun _ => fs (.inr h)⟩
        · rw [h]; exact .zero
      by_cases Fg : Fit w.1.col (plc r α c v) i (gap w.1.col (plc r α c t) X i)
      · exact .inl ⟨Fg.mix Fs g0 g1, .inl Fg⟩
      have pos : 0 < gap w.1.col (plc r α c t) X i := FitLooseSeenLate.above (by rw [FitLooseSeenLate, eg]; exact h) Fg
      by_cases h3 : gap w.1.col (plc r α c t) X i + γ * (s - gap w.1.col (plc r α c t) X i) < 0
      · have h4 : s < 0 := by
          by_contra h
          nlinarith [mul_nonneg g0 (not_lt.1 h), mul_nonneg g2 pos.le]
        obtain ⟨β, p, hp, hc, ht⟩ := Fs.2 h4.ne
        refine .inl ⟨⟨abs_le.2 ⟨?_, by linarith⟩, fun _ => ⟨β, p, hp, hc, .inl ⟨h3, (ht.resolve_right fun h => absurd h.1 h4.not_gt).2⟩⟩⟩, .inr pos.le⟩
        nlinarith [(abs_le.1 Fs.1).1, mul_nonneg g2 pos.le]
      have h3 := not_lt.1 h3
      by_cases h4 : s ≤ 0
      · exact .inr (.inl ⟨h3, by nlinarith⟩)
      · have h4 := not_le.1 h4
        obtain ⟨β, p, hp, hc, ht⟩ := Fs.2 h4.ne'
        have own := (ht.resolve_left fun h => absurd h.1 h4.not_gt).2
        exact absurd ⟨near, fun _ => ⟨β, p, hp, hc, .inr ⟨pos, own⟩⟩⟩ Fg
    · have far : 1 / 4 < gap w.1.col (plc r α c t) X i := by
        by_contra h5
        refine near ?_
        rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
        · exact h.1
        · exact abs_le.2 ⟨by linarith, not_lt.1 h5⟩
        · exact absurd h h5
      refine .inr (.inr ⟨far, ?_⟩)
      have s1 : -(1 / 4) ≤ s := by rcases hs with ⟨h, -⟩ | ⟨h, -⟩ | h <;> rw [h] <;> norm_num
      have hr : rk (palette w.1.col) a < rk (palette w.1.col) (w.1.col i) := by
        unfold gap rowOf row at far
        unfold row at o1 o2
        by_contra h
        have h : (rk (palette w.1.col) (w.1.col i) : ℝ) ≤ rk (palette w.1.col) a := by exact_mod_cast not_lt.1 h
        have h6 : rk (palette w.1.col) a = rk (palette w.1.col) (w.1.col i) := fitLooseFalse_rank (by linarith) (by linarith)
        refine near (abs_le.2 ?_)
        unfold gap rowOf row
        rw [← h6]
        exact ⟨by linarith, by linarith⟩
      have hr : (rk (palette w.1.col) a : ℝ) + 1 ≤ rk (palette w.1.col) (w.1.col i) := by exact_mod_cast hr
      rw [ez]
      unfold gap at far
      unfold rowOf row at far ⊢
      nlinarith [mul_nonneg g0 (show (0 : ℝ) ≤ s + 1 / 4 by linarith), mul_nonneg g0 (show (0 : ℝ) ≤ (rk (palette w.1.col) (w.1.col i) : ℝ) - rk (palette w.1.col) a - 1 by linarith), mul_nonneg g2 (sub_nonneg.2 far.le),
        mul_nonneg g0 (show (0 : ℝ) ≤ 1 by norm_num), g0.eq_or_lt]

namespace FitLooseOneUp

/-- **One event** keeps the state as long as it is not `FitLooseOneSettled`; or `l'` leaves its base outwards, level. -/
theorem next (S : FitLooseOneUp r α c b b' X l l' k i F v t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (tm₀ : Team (plc r α c v) w.1.col e) (mem : Inner w.1.n (plc r α c v i).1 ∧ Own b' (plc r α c v i).1) (ki : k ≠ i)
    (ht : t ≤ T) (no : ¬ FitLooseOneSettled r α c b b' X l l' i v t) : FitLooseOneUp r α c b b' X l l' k i F v (t + 1) ∨ ∃ y u, Off r α c b b' y l l' u (t + 1) := by
  have D := O.duo
  obtain ⟨u, hu⟩ := Finset.card_pos.1 (lt_of_lt_of_le (by norm_num) S.card)
  have low : (plc r α c (t + 1) k).2 < rowOf w.1.col X k ∧ (tgt r α c (t + 1) k).2 < rowOf w.1.col X k := by
    rcases D.one t k with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · refine ⟨?_, by rw [e2]; exact S.low.2⟩
      rw [e1, SevenOver.part_snd]
      exact mix_lt g0 g1 S.low.1 S.low.2
    · exact ⟨by rw [e1]; exact S.low.1, S.dive O tm₀ mem.1 no n8 ht hl ki.symm S.inn (by linarith) le_rfl S.low.1⟩
  have rest : ∀ j ∈ F, Inner w.1.n (plc r α c (t + 1) j).1 ∧ (plc r α c (t + 1) j).2 = rowOf w.1.col X j ∧ tgt r α c (t + 1) j = plc r α c (t + 1) j := fun j hj => by
    obtain ⟨h1, h2, h3⟩ := S.rest j hj
    rcases D.one t j with ⟨γ, -, -, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · have h4 : plc r α c (t + 1) j = plc r α c t j := by rw [e1, h3, mix_self]
      exact ⟨D.inner _ h1, by rw [h4]; exact h2, by rw [e2, h4, h3]⟩
    · refine ⟨D.inner _ h1, by rw [e1]; exact h2, ?_⟩
      rw [e1]
      exact S.still O tm₀ mem.1 no ht hl (fun h => S.low.1.ne (by rw [h]; exact h2)) (fun h => S.free (h ▸ hj)) h1 (by unfold gap; rw [h2, sub_self, abs_zero]; norm_num)
  obtain ⟨out, rim⟩ := fitLooseOne_rim D S.out S.rim fun hl => by
    by_cases hS : Snd w.1.col (plc r α c t) l
    · obtain ⟨tm, hh, a, ha, hI⟩ := S.sight D (D.lead t) hS
      obtain ⟨u1, u2⟩ := S.rows u hu
      rw [(SevenHaltSix.final_look tm D.even (D.lead t) hh (D.look hl).2.2 (O.no_wait ht) ha hI ⟨u, u1, by unfold gap; rw [u2, sub_self]⟩).1, hh b l (D.lead t), offs_base D.b0]
      exact min_le_right _ _
    · exact (D.symm.bad_mono hl ⟨S.no_home D, hS⟩).1
  have blind : ¬ Snd w.1.col (plc r α c t) l' := fun hS => no (S.settled D tm₀ mem hS)
  obtain ⟨out', -⟩ := fitLooseOne_rim D.symm S.out' (fun h => by linarith [S.side]) fun hl => (D.bad_mono hl ⟨S.no_home D, blind⟩).1
  have late := fitLooseOne_late S.late S O tm₀ ht ki (D.inner t mem.1)
  have hu1 := rowOf_le w.1.col X u
  rcases D.one t l' with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, h0, e1, hT⟩
  · have e3 : offs b' (plc r α c (t + 1) l').1 = (1 - γ) * offs b' (plc r α c t l').1 + γ * offs b' (tgt r α c t l').1 := by
      rw [e1, SevenOver.part_fst, offs_mix D.b0']; ring
    have g2 := mul_nonneg (sub_nonneg.2 g1) (neg_nonneg.2 S.side)
    have hi := ge_next D S.high.1 S.high.2
    have same : (tgt r α c t l').2 = (plc r α c t l').2 → (plc r α c (t + 1) l').2 = (plc r α c t l').2 := fun h => by rw [e1, SevenOver.part_snd, h]; ring
    by_cases side : offs b' (plc r α c (t + 1) l').1 ≤ 0
    · exact .inl ⟨D.inner _ S.inn, low, rest, S.card, S.free, side, ⟨hi, by rw [e2]; exact S.high.2⟩, by rw [e2]; exact S.lev.imp id fun h => h.trans (same h).symm, out, out', rim, late⟩
    · have side := not_le.1 side
      have aim : 0 < offs b' (tgt r α c t l').1 := by
        by_contra h
        nlinarith [mul_nonneg g0 (neg_nonneg.2 (not_lt.1 h))]
      have h := S.lev.resolve_left (not_le.2 aim)
      obtain ⟨u1, u2, u3⟩ := rest u hu
      refine .inr ⟨(plc r α c t l').2, u, ⟨side, by rw [e2]; exact aim⟩, rim, u1, ⟨?_, ?_⟩, .inl ⟨same h, by rw [e2]; exact h⟩⟩
      · linarith [S.high.1]
      · rw [u3]; linarith [S.high.1]
  · obtain ⟨W, ⟨-, hW⟩, h⟩ := SevenLooseHalves.break_in D.n5 (D.lead' t) D.b0' hT (by linarith [S.side]) (S.no_home D) (O.no_wait ht) blind
    obtain ⟨u1, u2, -⟩ := S.rest u hu
    have h4 := hW u u1
    have h6 : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
    have h7 := S.high.1
    have lev : (tgt r α c (t + 1) l').2 = (plc r α c t l').2 := by
      rcases h with h | ⟨h, -⟩ | ⟨-, -, h⟩
      · exfalso; linarith
      · exact h
      · exfalso; linarith
    exact .inl ⟨D.inner _ S.inn, low, rest, S.card, S.free, by rw [e1]; exact S.side, by rw [e1, lev]; exact ⟨h7, h7⟩, .inr (by rw [e1]; exact lev), out, out', rim, late⟩

/-- **From there the start ends in time**, if the state `FitLooseOneSettled` ends it; `I` is what this needs to know, and it is kept until then. -/
theorem ends (S : FitLooseOneUp r α c b b' X l l' k i F v t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (tm₀ : Team (plc r α c v) w.1.col e) (mem : Inner w.1.n (plc r α c v i).1 ∧ Own b' (plc r α c v i).1) (ki : k ≠ i) (I : ℕ → Prop) (I0 : I t)
    (step : ∀ τ, τ + 1 ≤ T₁ → FitLooseOneUp r α c b b' X l l' k i F v τ → ¬ FitLooseOneSettled r α c b b' X l l' i v τ → I τ → I (τ + 1))
    (fin : ∀ τ, τ ≤ T₁ → FitLooseOneUp r α c b b' X l l' k i F v τ → FitLooseOneSettled r α c b b' X l l' i v τ → ¬ I τ)
    (E₁ : r.EpochsBetween (lostEpochs J N) t T₁) (E₂ : r.EpochsBetween (N + 2) T₁ T) : False := by
  have D := O.duo
  have TT := epochs_le E₂
  have all : ∀ τ, t ≤ τ → τ ≤ T₁ → FitLooseOneUp r α c b b' X l l' k i F v τ ∧ I τ := fun τ hτ => by
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨S, I0⟩
    | succ τ hτ ih =>
      intro h
      obtain ⟨S, hI⟩ := ih (by omega)
      have no : ¬ FitLooseOneSettled r α c b b' X l l' i v τ := fun h' => fin τ (by omega) S h' hI
      exact ⟨(S.next O n8 tm₀ mem ki (by omega) no).resolve_right fun ⟨y, u, h'⟩ => h'.ends O hH hN (epochs_earlier h E₂), step τ h S no hI⟩
  obtain ⟨u, hu⟩ := Finset.card_pos.1 (lt_of_lt_of_le (by norm_num) S.card)
  have O₁ : Opn r α c e b b' l l' T₁ := ⟨D, O.frame, fun τ hτ => O.opn τ (by omega)⟩
  refine SevenLastHomeAlone.blind_over (g := u) (v := t) (y := rowOf w.1.col X u) O₁ hH hN hJ (D.inner 0 (S.rest u hu).1) (fun τ h1 h2 => (all τ h1 h2).1.no_home D) (fun τ h1 h2 _ hS => ?_) (fun τ h1 h2 => ?_)
    (epochs_fewer E₁ (by unfold lostEpochs SevenLastAloneAfter.darkEpochs; omega))
  · obtain ⟨S, hI⟩ := all τ h1 h2
    exact fin τ h2 S (S.settled D tm₀ mem hS) hI
  · obtain ⟨-, h3, h4⟩ := (all τ h1 h2).1.rest u hu
    exact ⟨h3, by rw [h4]; exact h3⟩

/-- **In the state `FitLooseOneSettled` the misreader `i` is the follower of a second colour** that `FitLooseFalseHeld` asks for. -/
theorem held (S : FitLooseOneUp r α c b b' X l l' k i F v t) (D : Duo r α c e b b' l l') (h : FitLooseOneSettled r α c b b' X l l' i v t) (hi : Inner w.1.n (plc r α c v i).1) (hue : ∃ j ∈ F, w.1.col i ≠ w.1.col j)
    (fi : f ≠ i) (hf : Inner w.1.n (plc r α c t f).1) (low : (plc r α c t f).2 < rowOf w.1.col X f ∧ (tgt r α c t f).2 < rowOf w.1.col X f) : FitLooseFalseHeld r α c b b' X l l' f F t := by
  have z1 : 0 ≤ offs b (plc r α c t l).1 := by rw [h.1.1, offs_base D.b0]
  have z2 : 0 ≤ offs b' (plc r α c t l').1 := by rw [h.1.2, offs_base D.b0']
  exact ⟨hf, low, S.rest, S.three, ⟨i, ⟨fi, D.inner t hi⟩, ⟨h.2.1, (S.late.fit h.2).1⟩, hue⟩, .inl ⟨z1, S.out.1 z1⟩, .inl ⟨z2, S.out'.1 z2⟩, .inl S.card⟩

end FitLooseOneUp

/-- **`f`, not in `G`, is under its row with a target that is not allowed.** -/
def FitLooseOneBad (r : SepERun (axesAt δ) program w.1 w.junk) (α c X : ℝ) (G : Finset (Fin w.1.n)) (v : ℕ) (f : Fin w.1.n) (t : ℕ) : Prop :=
  f ∉ G ∧ ((plc r α c t f).2 < rowOf w.1.col X f ∧ (tgt r α c t f).2 < rowOf w.1.col X f) ∧ ¬ Fit w.1.col (plc r α c v) f ((tgt r α c t f).2 - rowOf w.1.col X f)

/-- One event for a follower beside `i`: its height and target are allowed or it waits on its row, or it is as in `FitLooseOneBad`. -/
theorem fitLooseOne_step (S : FitLooseOneUp r α c b b' X l l' k i F v t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (tm₀ : Team (plc r α c v) w.1.col e) (hi : Inner w.1.n (plc r α c v i).1) (GF : G ⊆ F)
    (ht : t ≤ T) (no : ¬ FitLooseOneSettled r α c b b' X l l' i v t) (fi : f ≠ i) (hf : Inner w.1.n (plc r α c t f).1) (h : FitLooseSeenFits r α c X G i v f t ∨ FitLooseOneBad r α c X G v f t) :
    FitLooseSeenFits r α c X G i v f (t + 1) ∨ FitLooseOneBad r α c X G v f (t + 1) := by
  have D := O.duo
  by_cases hl : r.Looks t f
  swap
  · rcases h with h | ⟨h1, h2, h3⟩
    · exact (h.step D fun h => absurd h hl).imp id fun h => ⟨h.1.1, h.2⟩
    · rcases D.one t f with ⟨γ, g0, g1, e1, e2⟩ | ⟨h, -⟩
      · refine .inr ⟨h1, ⟨?_, by rw [e2]; exact h2.2⟩, by rw [e2]; exact h3⟩
        rw [e1, SevenOver.part_snd]
        exact mix_lt g0 g1 h2.1 h2.2
      · exact absurd h hl
  obtain ⟨e0, e1, -⟩ := D.look hl
  by_cases low : (plc r α c t f).2 < rowOf w.1.col X f
  · have h1 := S.dive O tm₀ hi no n8 ht hl fi.symm hf (by linarith) le_rfl low
    have fG : f ∉ G := fun h => low.ne (S.rest f (GF h)).2.1
    by_cases h2 : Fit w.1.col (plc r α c v) f ((tgt r α c (t + 1) f).2 - rowOf w.1.col X f)
    swap
    · exact .inr ⟨fG, ⟨by rw [e1]; exact low, h1⟩, h2⟩
    rcases h with h | ⟨-, -, h3⟩
    · exact .inl ⟨by rw [e1]; exact h.1, .inl h2⟩
    exfalso
    rw [e0] at h3
    refine h3 ⟨?_, fun _ => ?_⟩
    · by_contra h4
      have h5 : (plc r α c t f).2 < rowOf w.1.col X f - 1 / 4 := by
        by_contra h5
        exact h4 (abs_le.2 ⟨by linarith, by linarith⟩)
      have h6 := S.dive O tm₀ hi no n8 ht hl fi.symm hf le_rfl (by linarith) h5
      linarith [(abs_le.1 h2.1).1]
    · obtain ⟨β, p, hp, hc, ht⟩ := h2.2 (by linarith)
      exact ⟨β, p, hp, hc, .inl ⟨by linarith, (ht.resolve_right fun h => by linarith [h.1]).2⟩⟩
  · have h := h.resolve_right fun h => low h.2.1.1
    have fk : k ≠ f := fun h => low (h ▸ S.low.1)
    refine .inl ⟨by rw [e1]; exact h.1, .inl ?_⟩
    rw [S.still O tm₀ hi no ht hl fk fi.symm hf h.1.1]
    exact h.1

/-- **It ends in time if `k` calls nobody in its half.** -/
theorem FitLooseOneUp.ends_mute (S : FitLooseOneUp r α c b b' X l l' k i F v t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (tm₀ : Team (plc r α c v) w.1.col e) (mem : Inner w.1.n (plc r α c v i).1 ∧ Own b' (plc r α c v i).1) (ki : k ≠ i) (hue : ∃ j ∈ F, w.1.col i ≠ w.1.col j)
    (due : ¬ FitLooseSeenDue r α c k v) (hE : r.EpochsBetween (lostEpochs J N + lostEpochs J N) t T) : False := by
  have D := O.duo
  obtain ⟨T₁, E₁, E₂⟩ := epochs_add _ hE
  refine S.ends (T₁ := T₁) O n8 hH hN hJ tm₀ mem ki (fun _ => True) trivial (fun _ _ _ _ _ => trivial) (fun τ hτ S h _ => ?_) E₁ (epochs_fewer E₂ (by unfold lostEpochs; omega))
  exact (S.held D h mem.1 hue ki S.inn S.low).ends O n8 hH hN hJ (fun σ _ _ h => due (fitLooseSeen_due h.1 D tm₀ (D.inner σ S.inn))) (epochs_earlier hτ E₂)

/-- **It ends in time** if `F` contains a mute set `G`, and the followers beside `i` have allowed heights and targets, or old targets that wait or lead under the row. -/
theorem FitLooseOneUp.ends_fits (S : FitLooseOneUp r α c b b' X l l' k i F v t) (O : Opn r α c e b b' l l' T) (M : FitLooseSeenMute r α c e G i v) (GF : G ⊆ F) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (mem : Inner w.1.n (plc r α c v i).1 ∧ Own b' (plc r α c v i).1) (ki : k ≠ i)
    (fits : ∀ f, f ≠ i → Inner w.1.n (plc r α c t f).1 → FitLooseSeenFits r α c X G i v f t ∨ FitLooseOneBad r α c X G v f t)
    (hE : r.EpochsBetween (lostEpochs J N + (lostEpochs J N + (haltEpochs J N (SevenStartEnds.size δ w.1) + lostEpochs J N + 2))) t T) : False := by
  have D := O.duo
  obtain ⟨T₁, E₁, E₂⟩ := epochs_add _ hE
  have TT := epochs_le E₂
  refine S.ends (T₁ := T₁) O n8 hH hN hJ M.team mem ki (fun τ => ∀ f, f ≠ i → Inner w.1.n (plc r α c τ f).1 → FitLooseSeenFits r α c X G i v f τ ∨ FitLooseOneBad r α c X G v f τ) fits
    (fun τ hτ S no h f fi hf => fitLooseOne_step S O n8 M.team mem.1 GF (by omega) no fi (D.inner τ hf) (h f fi (D.inner τ hf))) (fun τ hτ S h fits => ?_) E₁ (epochs_fewer E₂ (by unfold lostEpochs; omega))
  have hue : ∃ j ∈ F, w.1.col i ≠ w.1.col j := by
    obtain ⟨j, hj, h⟩ := M.hue
    exact ⟨j, GF hj, h⟩
  have sunk : ∀ {f}, f ≠ i → Inner w.1.n (plc r α c τ f).1 → ((plc r α c τ f).2 < rowOf w.1.col X f ∧ (tgt r α c τ f).2 < rowOf w.1.col X f) → FitLooseSeenSunk r α c b b' X l l' f G i τ := fun fi hf low =>
    ⟨⟨F, GF, S.held D h mem.1 hue fi hf low⟩, fi, ⟨h.2.1, (S.late.fit h.2).1⟩, S.out, S.out'⟩
  by_cases bad : ∃ f, f ≠ i ∧ Inner w.1.n (plc r α c τ f).1 ∧ FitLooseOneBad r α c X G v f τ
  · obtain ⟨f, fi, hf, -, low, no⟩ := bad
    exact (sunk fi hf low).bad O M n8 hH hN hJ no (epochs_earlier hτ (epochs_fewer E₂ (by omega)))
  · push Not at bad
    exact FitLooseSeenWait.ends ⟨sunk ki S.inn S.low, fun f fi hf => (fits f fi hf).resolve_right (bad f fi hf), S.late⟩ O M ki mem n8 hH hN hJ (epochs_earlier hτ E₂)

end up

/-! ## 2. After the call -/

section run

open Service (InOrder)
open SevenSpan (plc tgt)
open SevenMixed (Duo)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of)
open SevenRowGroups (offs_base)
open SevenLastHomeWide (Mem)
open SevenLastHomeInStray (le_next)
open SevenLastHomeInCrestEight (lostEpochs)
open SevenLastHomeInFit (FitTop FitExit fit_event fit_turn fit_inn)
open SevenLastHomeInFitLooseRest (FitLooseRestSet fitLooseRest_ray)
open SevenHaltSix (Fit haltEpochs)
open SevenLastHomeInFitLooseFalse
open SevenLastHomeInFitLooseSeen
open SevenLastHomeInFitLooseLate (fitLooseLateGhost FitLooseLateHold fitLooseLate_split)
open SevenLastHomeInPerchThree (Held)
open SevenLastHomeInFitLooseCall (fitLooseCallGhost fitLooseCall_in fitLooseCall_out fitLooseCall_wait fitLooseCall_part fitLooseCall_keep fitLooseCall_flat fitLooseCall_lead fitLooseCall_rest fitLooseCall_count fitLooseCall_ray FitLooseCallFew)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' H X : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' i k : Fin w.1.n} {t v T N J : ℕ} {A : Prop} {W : Fin w.1.n → Prop} {K : Finset (Fin w.1.n)}

/-- The epochs that a call with few old targets needs, if the misreader has a colour of its own. -/
def fitLooseOneEpochs (J N S : ℕ) : ℕ := lostEpochs J N + fitLooseSeenEpochs J N S

/-- **What follows the right call with at most `n - 7` old targets**, `l` at rest or aiming outwards, if `i` has another colour than every follower without an old target: **the start is over in time**, whatever is seen.  The induction up to the first move of an old target is that of `fitLooseSeen_call`. -/
theorem fitLooseOne_call (S : FitLooseRestSet r α c b b' X A l l' i v) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hue : ∃ f f', Inner w.1.n (plc r α c v f).1 ∧ Inner w.1.n (plc r α c v f').1 ∧ w.1.col f ≠ w.1.col f')
    (at_ : plc r α c v l' = tgt r α c v l') (hi : tgt r α c v i = plc r α c v i) (few : FitLooseCallFew r α c b l i K v)
    (odd : ∀ f, i ≠ f → f ∉ K → Inner w.1.n (plc r α c v f).1 → w.1.col i ≠ w.1.col f)
    (hE : r.EpochsBetween (fitLooseOneEpochs J N (SevenStartEnds.size δ w.1)) v T) : False := by
  have D := O.duo
  have tm := S.team D
  have tm₀ := tm
  obtain ⟨⟨⟨k₀, hk₀⟩, card⟩, olds, new, hl⟩ := few
  have il' : i ≠ l' := fun h => S.mem.1 b' (D.lead' v).1 (by rw [h]; exact (D.lead' v).2)
  have nl : ∀ {k}, k ∈ K → k ≠ l := fun h h' => (olds _ h).2.1 b (D.lead v).1 (by rw [h']; exact (D.lead v).2)
  have nl' : ∀ {k}, k ∈ K → k ≠ l' := fun h h' => (olds _ h).2.1 b' (D.lead' v).1 (by rw [h']; exact (D.lead' v).2)
  have ll : l' ≠ l := fun h => D.ne (tm.lead_base (D.lead v) (by have h1 := D.lead' v; rwa [h] at h1))
  have hE : r.EpochsBetween (lostEpochs J N + (lostEpochs J N + (haltEpochs J N (SevenStartEnds.size δ w.1) + lostEpochs J N + 2)) + 1) v T := epochs_fewer hE (by unfold fitLooseOneEpochs fitLooseSeenEpochs; omega)
  obtain ⟨u, Ep, hE⟩ := hE
  have uT := epochs_le hE
  have E2 : r.EpochsBetween (N + 2) u T := epochs_fewer (show r.EpochsBetween (lostEpochs J N + (lostEpochs J N + (haltEpochs J N (SevenStartEnds.size δ w.1) + lostEpochs J N + 2))) u T from hE) (by unfold lostEpochs; omega)
  obtain ⟨W, hW⟩ : ∃ W : Fin w.1.n → Prop, W = fun j => j ∈ K ∨ (j = l ∧ 0 < offs b (tgt r α c v l).1) := ⟨_, rfl⟩
  have wk : ∀ {k}, k ∈ K → W k := fun h => by rw [hW]; exact .inl h
  have wl' : ¬ W l' := by rw [hW]; rintro (h | ⟨h, -⟩); exacts [nl' h rfl, ll h]
  have wl : W l → 0 < offs b (tgt r α c v l).1 := fun h => by rw [hW] at h; exact (h.resolve_left fun h => nl h rfl).2
  have onlyW : ∀ j, W j → j ∈ K ∨ j = l := fun j h => by rw [hW] at h; exact h.imp id And.left
  have top : W l → plc r α c v l = (b, X) ∧ (tgt r α c v l).2 = X := fun h => by
    have out := wl h
    rcases S.top with ⟨g, hg, s, s', -, ⟨s0, -⟩, -, h, -⟩ | ⟨h, -, h'⟩
    · obtain ⟨h4, h5, -⟩ := fitLooseRest_ray D X hg s'
      rw [h, h4] at out
      exact absurd out (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos s0 h5.le))
    · exact ⟨h, h'⟩
  have rest : ∀ j, i ≠ j → j ∉ K → Inner w.1.n (plc r α c v j).1 → tgt r α c v j = plc r α c v j := fun j ij kj hj =>
    Prod.ext (SevenLastInsideOld.tgt_fst D hj) (le_antisymm (by rw [(S.rows j ij hj).1]; exact (S.rows j ij hj).2) (not_lt.1 (new j ij kj hj)))
  obtain ⟨E, hEd⟩ : ∃ E : Fin w.1.n → Prop, E = fun j => (i ≠ j ∧ j ∉ K) ∧ Inner w.1.n (plc r α c v j).1 := ⟨_, rfl⟩
  have ord := S.order D hue at_
  have g₀ : fitLooseCallGhost r α c W v = plc r α c v := funext fun j => by
    by_cases wj : W j
    · exact fitLooseCall_in wj
    rw [fitLooseCall_out wj]
    by_cases ji : j = i
    · rw [ji, hi]
    rcases tm.foll_or (j := j) with h | ⟨β, h⟩
    · exact rest j (Ne.symm ji) (fun h => wj (wk h)) (inner_of tm h)
    · rcases D.third h with ⟨-, h⟩ | ⟨-, h⟩
      · subst h
        exact hl.resolve_right fun h => wj (by rw [hW]; exact .inr ⟨rfl, h⟩)
      · rw [h, at_]
  have start : FitLooseLateHold r α c b b' X l l' i E v := by
    have g : fitLooseLateGhost r α c l' i v = plc r α c v := by
      unfold fitLooseLateGhost
      rw [hi, ← at_, Function.update_eq_self, Function.update_eq_self]
    have off : (plc r α c v l').1 ≠ b' := fun h => by
      have h1 := (fitLooseRest_ray D.symm X S.mem 1).2.1
      rw [← S.aim, ← at_, h, offs_base D.b0'] at h1
      exact lt_irrefl _ h1
    refine ⟨S.mem, S.ceil.1, S.inn' D, ?_, S.rows, fun j hj => ?_, S.top.imp (fun ⟨g, hg, s, s', h1, h2, h3, h4, _⟩ => ⟨g, hg, s, s', h1, h2, h3, h4⟩) id⟩
    · rw [g]
      refine (fitLooseLate_split (i := i) tm ?_ (D.lead' v) (fun β p hp => ?_) (fun j ij hj => (S.rows j ij (inner_of tm hj)).1) (.inr off) ord).resolve_right fun h => off (h.1 b' l' (D.lead' v))
      · obtain ⟨f, f', hf, hf', hc⟩ := hue
        exact ⟨f, f', hf.foll, hf'.foll, hc⟩
      · rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact S.ray D
        · obtain ⟨s, s0, s1, h⟩ := S.way
          exact ⟨i, S.mem.1.foll, S.mem.2, s, s0, s1, h⟩
    · rw [hEd] at hj
      exact ⟨⟨hj.1.1, hj.2⟩, rest j hj.1.1 hj.1.2 hj.2⟩
  obtain ⟨q, q1, q2, -, q4, -⟩ := SevenLooseCut.next_look D Ep k₀
  -- the state until a follower of `K` moves
  have main : ∀ τ, v ≤ τ → τ ≤ q → ((∀ k ∈ K, tgt r α c τ k = tgt r α c v k ∧ (plc r α c τ k).2 = rowOf w.1.col X k) ∧ (W l → plc r α c τ l = (b, X) ∧ tgt r α c τ l = tgt r α c v l)) ∧
      (Team (plc r α c τ) w.1.col e ∧ InOrder w.1.col (plc r α c τ) (fitLooseCallGhost r α c W τ) X) ∧
      (FitLooseLateHold r α c b b' X l l' i E τ ∨ Finish w.1.col (plc r α c τ) (fitLooseCallGhost r α c W τ) X) := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨⟨fun k hk => ⟨rfl, (S.rows k (olds k hk).1 (olds k hk).2.1).1⟩, fun h => ⟨(top h).1, rfl⟩⟩, ⟨tm, by rw [g₀]; exact ord⟩, .inl start⟩
    | succ τ hτ ih =>
      intro hq
      obtain ⟨⟨ks, l1⟩, ⟨tm, ho⟩, ph⟩ := ih (by omega)
      have inn := fun {k} (h : k ∈ K) => D.inner τ (olds k h).2.1
      have k3 : ∀ {k}, k ∈ K → (tgt r α c τ k).2 < rowOf w.1.col X k := fun {k} h => by
        obtain ⟨h1, h2, h3⟩ := olds k h
        rw [(ks k h).1, ← (S.rows k h1 h2).1]; exact h3
      have k5 : ∀ {k}, k ∈ K → tgt r α c (τ + 1) k = tgt r α c τ k := fun {k} hk => by
        rcases D.one τ k with ⟨-, -, -, -, h⟩ | ⟨-, h, -, -⟩
        · exact h
        · have h3 := k3 hk
          rw [h, (ks k hk).2] at h3
          exact absurd h3 (lt_irrefl _)
      have inn' : offs b' (plc r α c τ l').1 ≤ 0 := fit_inn tm D.even ho (D.lead' τ)
      obtain ⟨j, hj⟩ := fit_event D τ
      by_cases mk : ∀ k ∈ K, plc r α c (τ + 1) k = plc r α c τ k
      swap
      · exfalso
        push Not at mk
        obtain ⟨k, kK, mk⟩ := mk
        have hk := inn kK
        have k2 := (ks k kK).2
        have k3 := k3 kK
        have k5 := k5 kK
        obtain rfl : k = j := by_contra fun h => mk (hj k h).1
        have low : (plc r α c (τ + 1) k).2 < rowOf w.1.col X k ∧ (tgt r α c (τ + 1) k).2 < rowOf w.1.col X k :=
          ⟨lt_of_le_of_ne (le_next D k2.le k3.le) fun h => mk (Prod.ext (D.column (τ + 1) hk) (h.trans k2.symm)), by rw [k5]; exact k3⟩
        have el := hj l (nl kK).symm
        have el' := hj l' (nl' kK).symm
        obtain ⟨B, B3, all, L1, L2, more⟩ : ∃ B : Finset (Fin w.1.n), 3 ≤ B.card ∧ (∀ f ∈ B, f ∉ K ∧ Inner w.1.n (plc r α c τ f).1 ∧ (plc r α c τ f).2 = rowOf w.1.col X f ∧ tgt r α c τ f = plc r α c τ f) ∧
            FitLooseFalseLead r α c b X l τ ∧ FitLooseFalseLead r α c b' X l' τ ∧ (4 ≤ B.card ∨ Held r α c b l τ ∨ Held r α c b' l' τ) := by
          rcases ph with Q | F
          · obtain ⟨B, B5, all⟩ := fitLooseCall_count tm (fun β p hp => (D.third hp).imp And.right And.right) (insert i K)
            have h1 := Finset.card_insert_le i K
            refine ⟨B, by omega, fun f hf => ?_, ?_, .inr (Q.up D).high, .inl (by omega)⟩
            · obtain ⟨h2, h3⟩ := all f hf
              simp only [Finset.mem_insert, not_or] at h2
              have h3 := inner_of tm h3
              exact ⟨h2.2, h3, (Q.rows f (Ne.symm h2.1) h3).1, (Q.rest f (by rw [hEd]; exact ⟨⟨Ne.symm h2.1, h2.2⟩, D.inner v h3⟩)).2⟩
            · rcases Q.top with ⟨g, hg, s, s', ⟨s0, s1⟩, ⟨s0', s1'⟩, h3, h4⟩ | ⟨h3, h4, -⟩
              · exact .inr ⟨by rw [h3]; exact (fitLooseCall_ray tm D.even (D.lead τ).1 hg.1.foll hg.2 s0 s1).2, by rw [h4]; exact (fitLooseCall_ray tm D.even (D.lead τ).1 hg.1.foll hg.2 s0' s1').2⟩
              · exact .inl ⟨by rw [h3, offs_base D.b0], h4.le⟩
          · have facts : ∀ β p, β ≠ 0 → Leads (plc r α c τ) β p → FitLooseFalseLead r α c β X p τ ∧ (Held r α c β p τ ∨ ∀ f, Foll w.1.n (plc r α c τ f).1 → (plc r α c τ f).2 = rowOf w.1.col X f ∧ fitLooseCallGhost r α c W τ f = plc r α c τ f) := fun β p b0 hp => by
              by_cases wp : W p
              · rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · obtain ⟨h1, h2⟩ := l1 wp
                  have h : Held r α c β p τ := ⟨by rw [h1, offs_base b0], by rw [h2]; exact (wl wp).le⟩
                  exact ⟨.inl h, .inl h⟩
                · exact absurd wp wl'
              · have h := fitLooseCall_lead tm D.even F hp
                rw [fitLooseCall_out wp] at h
                rcases h with ⟨h1, h2⟩ | ⟨⟨-, h1⟩, h2⟩
                · have h : Held r α c β p τ := ⟨by rw [h1, offs_base b0], by rw [h2, offs_base b0]⟩
                  exact ⟨.inl h, .inl h⟩
                · exact ⟨.inr h1, .inr h2⟩
            obtain ⟨B, ⟨B3, B4⟩, all⟩ := fitLooseCall_rest tm D.even F (fun β p hp => D.third hp) K
            obtain ⟨L1, h1⟩ := facts b l D.b0 (D.lead τ)
            refine ⟨B, by omega, fun f hf => ?_, L1, (facts b' l' D.b0' (D.lead' τ)).1, ?_⟩
            · obtain ⟨h1, h2, h3, h4⟩ := all f hf
              have wf : ¬ W f := fun h => by
                rcases onlyW f h with h | h
                · exact h1 h
                · subst h; exact tm.not_foll (D.lead τ) h2
              rw [fitLooseCall_out wf] at h4
              exact ⟨h1, inner_of tm h2, h3, h4⟩
            · rcases h1 with h1 | h1
              · exact .inr (.inl h1)
              · have := B4 h1
                exact .inl (by omega)
        have out : ∀ {f}, f ∉ K → Inner w.1.n (plc r α c τ f).1 → ¬ W f := fun fK hf h => by
          rcases onlyW _ h with h | h
          · exact fK h
          · subst h; exact hf b (D.lead τ).1 (D.lead τ).2
        have ord : Serve w.1.col (plc r α c τ) (fitLooseCallGhost r α c W τ) X ∨ Finish w.1.col (plc r α c τ) (fitLooseCallGhost r α c W τ) X := ho.1.imp And.left id
        have fin : ∀ f, f ∉ K → Inner w.1.n (plc r α c τ f).1 → Finish w.1.col (plc r α c τ) (fitLooseCallGhost r α c W τ) X → Fit w.1.col (plc r α c v) f (gap w.1.col (plc r α c τ) X f) ∧ Fit w.1.col (plc r α c v) f ((tgt r α c τ f).2 - rowOf w.1.col X f) := fun f fK hf F => by
          obtain ⟨-, h1, h2⟩ := F.foll f hf.foll
          have h3 := F.back f hf.foll
          have h4 := F.out f hf.foll
          unfold gap at h2 h4
          rw [fitLooseCall_out (out fK hf)] at h2 h4
          refine ⟨Fit.same tm tm₀ ⟨h1, fun h => ?_⟩, Fit.same tm tm₀ ⟨h2, fun h => ?_⟩⟩
          · obtain ⟨β, p, a1, a2, a3, -⟩ := h3 h; exact ⟨β, p, a1, a2, a3⟩
          · obtain ⟨β, p, a1, a2, a3, -⟩ := h4 h; exact ⟨β, p, a1, a2, a3⟩
        have iK : i ∉ K := fun h => (olds i h).1 rfl
        have hi' := D.inner τ S.mem.1
        have late : FitLooseSeenLate r α c X v i τ := by
          rcases ph with Q | F
          · have gi : fitLooseLateGhost r α c l' i τ i = tgt r α c τ i := by unfold fitLooseLateGhost; rw [Function.update_of_ne il', Function.update_self]
            obtain ⟨-, h⟩ := Q.serve.1.foll i hi'.foll
            rw [gi] at h
            have r1 := rowOf_le w.1.col X i
            refine .inr (.inl ?_)
            unfold gap
            rcases h with ⟨h, h1 | h1⟩ | ⟨h1, h2, -⟩
            · rw [h]; exact ⟨by linarith, le_rfl⟩
            · rw [h]; exact ⟨by linarith, le_rfl⟩
            · exact ⟨by linarith, by linarith⟩
          · exact .inl ⟨(fin i iK hi' F).2, .inl (fin i iK hi' F).1⟩
        have O1 : FitLooseSeenOut r α c b l τ := by
          by_cases wl₁ : W l
          · obtain ⟨-, h2⟩ := l1 wl₁
            have := wl wl₁
            rw [← h2] at this
            exact ⟨fun _ => this.le, fun _ => this⟩
          · have h : Finish w.1.col (plc r α c τ) (fitLooseCallGhost r α c W τ) X ∨ FitLooseLateHold r α c b b' X l l' i E τ := ph.symm
            rcases h with F | Q
            · have h := fitLooseSeen_order D tm (.inr F) (.inr F)
              rw [fitLooseCall_out wl₁] at h; exact h
            · have h := fitLooseSeen_order D tm ord (.inl fun f hf own => (Q.rows f (fun h => D.ne (own_unique (D.lead τ).1 (D.lead' τ).1 (tm.onCol hf.foll) own (by rw [← h, D.column τ S.mem.1]; exact S.mem.2))) hf).1)
              rw [fitLooseCall_out wl₁] at h; exact h
        have O2 : FitLooseSeenOut r α c b' l' τ := by
          have h : (∀ f, Inner w.1.n (plc r α c τ f).1 → Own b' (plc r α c τ f).1 → (plc r α c τ f).2 = rowOf w.1.col X f) → FitLooseSeenOut r α c b' l' τ := fun rows => by
            have h := fitLooseSeen_order D.symm tm ord (.inl rows)
            rw [fitLooseCall_out wl'] at h; exact h
          rcases ph with Q | F
          · rcases Q.act D with ⟨h1, -⟩ | ⟨-, h2⟩
            · exact h fun f hf _ => by
                by_cases fi : i = f
                · rw [← fi]; exact h1
                · exact (Q.rows f fi hf).1
            · have h3 : offs b' (plc r α c τ l').1 < 0 := lt_of_le_of_ne inn' fun h => h2 (SevenHaltSix.base_of_offs D.b0' h)
              exact ⟨fun h => absurd h (not_le.2 h3), fun h => absurd h h3.not_gt⟩
          · have h := fitLooseSeen_order D.symm tm (.inr F) (.inr F)
            rw [fitLooseCall_out wl'] at h; exact h
        have hE₁ : r.EpochsBetween (lostEpochs J N + (lostEpochs J N + (haltEpochs J N (SevenStartEnds.size δ w.1) + lostEpochs J N + 2))) (τ + 1) T := epochs_earlier (by omega) hE
        have ki : k ≠ i := fun h => iK (h ▸ kK)
        have li : ∀ {f}, f ∉ K → Inner w.1.n (plc r α c τ f).1 → i ≠ f → w.1.col i ≠ w.1.col f := fun fK hf fi => odd _ fi fK (D.inner v hf)
        -- `i` is near its row, or `l'` still rests strictly inside
        have near : (|gap w.1.col (plc r α c (τ + 1)) X i| ≤ 1 / 4 ∧ |gap w.1.col (tgt r α c (τ + 1)) X i| ≤ 1 / 4) ∨
            (FitLooseLateHold r α c b b' X l l' i E τ ∧ tgt r α c τ l' = plc r α c τ l') := by
          unfold gap
          rw [(hj i ki.symm).1, (hj i ki.symm).2]
          rcases ph with Q | F
          · rcases Q.act D with ⟨h1, h2⟩ | ⟨h1, -⟩
            · left
              rw [h1, h2, sub_self, abs_zero]; norm_num
            · exact .inr ⟨Q, h1⟩
          · exact .inl ⟨(fin i iK hi' F).1.1, (fin i iK hi' F).2.1⟩
        have late' : FitLooseSeenLate r α c X v i (τ + 1) := by
          unfold FitLooseSeenLate gap at late ⊢
          rw [(hj i ki.symm).1, (hj i ki.symm).2]; exact late
        have O1' : FitLooseSeenOut r α c b l (τ + 1) := by
          unfold FitLooseSeenOut at O1 ⊢
          rw [el.1, el.2]; exact O1
        have O2' : FitLooseSeenOut r α c b' l' (τ + 1) := by
          unfold FitLooseSeenOut at O2 ⊢
          rw [el'.1, el'.2]; exact O2
        -- the state while `l'` is up
        have up : FitLooseLateHold r α c b b' X l l' i E τ → tgt r α c τ l' = plc r α c τ l' → ∀ F : Finset (Fin w.1.n), 4 ≤ F.card → (∀ f ∈ F, i ≠ f ∧ f ∉ K ∧ Inner w.1.n (plc r α c τ f).1 ∧ (plc r α c τ f).2 = rowOf w.1.col X f ∧ tgt r α c τ f = plc r α c τ f) →
            FitLooseOneUp r α c b b' X l l' k i F v (τ + 1) := fun Q h0 F F4 all => by
          have hl := fit_inn tm D.even ho (D.lead τ)
          refine ⟨D.inner _ hk, low, fun f hf => ?_, F4, fun h => (all i h).1 rfl, by rw [el'.1]; exact inn', by rw [el'.1, el'.2]; exact (Q.up D).high, .inr (by rw [el'.1, el'.2, h0]), O1', O2', fun h => ?_, late'⟩
          · obtain ⟨-, h1, h2, h3, h4⟩ := all f hf
            have fk : f ≠ k := fun h => h1 (h ▸ kK)
            rw [(hj f fk).1, (hj f fk).2]
            exact ⟨h2, h3, h4⟩
          · rw [el.1] at h
            linarith
        obtain ⟨B₁, B₁4, B₁all⟩ : ∃ B₁ : Finset (Fin w.1.n), 4 ≤ B₁.card ∧ ∀ f ∈ B₁, i ≠ f ∧ f ∉ K ∧ Inner w.1.n (plc r α c τ f).1 := by
          obtain ⟨B₁, h1, h2⟩ := fitLooseCall_count tm (fun β p hp => (D.third hp).imp And.right And.right) (insert i K)
          have h3 := Finset.card_insert_le i K
          refine ⟨B₁, by omega, fun f hf => ?_⟩
          obtain ⟨h4, h5⟩ := h2 f hf
          simp only [Finset.mem_insert, not_or] at h4
          exact ⟨Ne.symm h4.1, h4.2, inner_of tm h5⟩
        have B₁rest : FitLooseLateHold r α c b b' X l l' i E τ → ∀ f ∈ B₁, i ≠ f ∧ f ∉ K ∧ Inner w.1.n (plc r α c τ f).1 ∧ (plc r α c τ f).2 = rowOf w.1.col X f ∧ tgt r α c τ f = plc r α c τ f := fun Q f hf => by
          obtain ⟨h1, h2, h3⟩ := B₁all f hf
          exact ⟨h1, h2, h3, (Q.rows f h1 h3).1, (Q.rest f (by rw [hEd]; exact ⟨⟨h1, h2⟩, D.inner v h3⟩)).2⟩
        obtain ⟨u₀, hu₀, iu₀⟩ : ∃ u₀ ∈ B, i ≠ u₀ := by
          obtain ⟨u₀, h⟩ := Finset.card_pos.1 (show 0 < (B.erase i).card by
            have := Finset.pred_card_le_card_erase (s := B) (a := i)
            omega)
          exact ⟨u₀, Finset.mem_of_mem_erase h, (Finset.ne_of_mem_erase h).symm⟩
        have mk : |gap w.1.col (plc r α c (τ + 1)) X i| ≤ 1 / 4 ∧ |gap w.1.col (tgt r α c (τ + 1)) X i| ≤ 1 / 4 → ∀ F : Finset (Fin w.1.n), B ⊆ F → (∀ f ∈ F, f ∉ K ∧ Inner w.1.n (plc r α c τ f).1 ∧ (plc r α c τ f).2 = rowOf w.1.col X f ∧ tgt r α c τ f = plc r α c τ f) →
            FitLooseFalseHeld r α c b b' X l l' k F (τ + 1) := fun near F BF all => by
          refine ⟨D.inner _ hk, low, fun f hf => ?_, B3.trans (Finset.card_le_card BF), ⟨i, ⟨ki, D.inner _ hi'⟩, near, u₀, BF hu₀, li (all u₀ (BF hu₀)).1 (all u₀ (BF hu₀)).2.1 iu₀⟩, ?_, ?_, ?_⟩
          · obtain ⟨h1, h2, h3, h4⟩ := all f hf
            have fk : f ≠ k := fun h => h1 (h ▸ kK)
            rw [(hj f fk).1, (hj f fk).2]
            exact ⟨h2, h3, h4⟩
          · unfold FitLooseFalseLead Held at L1 ⊢
            rw [el.1, el.2]; exact L1
          · unfold FitLooseFalseLead Held at L2 ⊢
            rw [el'.1, el'.2]; exact L2
          · have more := more.imp (fun h => h.trans (Finset.card_le_card BF)) id
            unfold Held at more ⊢
            rw [el.1, el.2, el'.1, el'.2]; exact more
        by_cases due : FitLooseSeenDue r α c k v
        swap
        · rcases near with near | ⟨Q, h0⟩
          · exact (mk near B subset_rfl all).ends O n8 hH hN hJ (fun σ _ _ h => due (fitLooseSeen_due h.1 D tm₀ (D.inner σ hk))) (epochs_fewer hE₁ (by omega))
          · obtain ⟨u, hu⟩ := Finset.card_pos.1 (lt_of_lt_of_le (by norm_num) B₁4)
            obtain ⟨h1, h2, h3⟩ := B₁all u hu
            exact (up Q h0 B₁ B₁4 (B₁rest Q)).ends_mute O n8 hH hN hJ tm₀ S.mem ki ⟨u, hu, li h2 h3 h1⟩ due (epochs_fewer hE₁ (by omega))
        obtain ⟨β, p, hp, hc, -⟩ := due
        obtain ⟨Z, ⟨KZ, Z1⟩, callers⟩ := fitLooseSeen_callers tm₀ D.even (fun β p hp => D.third hp) kK hp hc
        obtain ⟨G, G3, Gall⟩ := fitLooseCall_count tm₀ (fun β p hp => (D.third hp).imp And.right And.right) (insert i Z)
        have Z2 := Finset.card_insert_le i Z
        have G3 : 3 ≤ G.card := by omega
        have Gall : ∀ j ∈ G, (i ≠ j ∧ j ∉ K) ∧ Inner w.1.n (plc r α c v j).1 ∧ ∀ β p, Leads (plc r α c v) β p → ¬ Caller w.1.col (plc r α c v) β p j := fun j hj => by
          obtain ⟨h1, h2⟩ := Gall j hj
          simp only [Finset.mem_insert, not_or] at h1
          exact ⟨⟨Ne.symm h1.1, fun h => h1.2 (KZ h)⟩, inner_of tm₀ h2, fun β p hp hc => h1.2 (callers j β p hp hc)⟩
        obtain ⟨u, hu⟩ := Finset.card_pos.1 (lt_of_lt_of_le (by norm_num) G3)
        have M : FitLooseSeenMute r α c e G i v := ⟨tm₀, fun j hj => (Gall j hj).2, G3, S.mem.1, u, hu, odd u (Gall u hu).1.1 (Gall u hu).1.2 (Gall u hu).2.1⟩
        have fits : ∀ f, f ≠ i → Inner w.1.n (plc r α c τ f).1 → FitLooseSeenFits r α c X G i v f τ := fun f fi hf => by
          by_cases fK : f ∈ K
          · have h1 : gap w.1.col (plc r α c τ) X f = 0 := by unfold gap; rw [(ks f fK).2, sub_self]
            refine ⟨by rw [h1]; exact .zero, .inr ⟨⟨fun h => (Gall f h).1.2 fK, fi⟩, h1, ?_⟩⟩
            obtain ⟨h1, h2, h3⟩ := olds f fK
            rw [(ks f fK).1, ← (S.rows f h1 h2).1]; exact h3
          rcases ph with Q | F
          · have h1 : gap w.1.col (plc r α c τ) X f = 0 := by unfold gap; rw [(Q.rows f fi.symm hf).1, sub_self]
            have h2 : (tgt r α c τ f).2 - rowOf w.1.col X f = 0 := by rw [(Q.rest f (by rw [hEd]; exact ⟨⟨fi.symm, fK⟩, D.inner v hf⟩)).2, (Q.rows f fi.symm hf).1, sub_self]
            exact ⟨by rw [h1]; exact .zero, .inl (by rw [h2]; exact .zero)⟩
          · exact ⟨(fin f fK hf F).1, .inl (fin f fK hf F).2⟩
        have fits' : ∀ f, f ≠ i → f ≠ k → Inner w.1.n (plc r α c (τ + 1) f).1 → FitLooseSeenFits r α c X G i v f (τ + 1) := fun f fi fk hf => by
          have h := fits f fi (D.inner τ hf)
          unfold FitLooseSeenFits gap at h ⊢
          rw [(hj f fk).1, (hj f fk).2]; exact h
        have look : ¬ r.Looks τ k := fun hl => by
          rw [(D.look hl).1, k2] at k3
          exact lt_irrefl _ k3
        have own := (fits k ki hk).step D fun hl => absurd hl look
        have Grest : ∀ f ∈ G, i ≠ f ∧ f ∉ K ∧ Inner w.1.n (plc r α c τ f).1 ∧ (plc r α c τ f).2 = rowOf w.1.col X f ∧ tgt r α c τ f = plc r α c τ f := fun f hf => by
          obtain ⟨⟨h1, h2⟩, h3, -⟩ := Gall f hf
          exact ⟨h1, h2, (fits f (Ne.symm h1) (D.inner τ h3)).rest D M hf⟩
        rcases near with near | ⟨Q, h0⟩
        swap
        · refine (up Q h0 (B₁ ∪ G) (B₁4.trans (Finset.card_le_card Finset.subset_union_left)) fun f hf => (Finset.mem_union.1 hf).elim (B₁rest Q f) (Grest f)).ends_fits O M Finset.subset_union_right n8 hH hN hJ S.mem ki (fun f fi hf => ?_) hE₁
          by_cases fk : f = k
          · rw [fk]; exact own.imp id fun h => ⟨h.1.1, h.2⟩
          · exact .inl (fits' f fi fk hf)
        have Sk : FitLooseSeenSunk r α c b b' X l l' k G i (τ + 1) :=
          ⟨⟨B ∪ G, Finset.subset_union_right, mk near _ Finset.subset_union_left fun f hf => (Finset.mem_union.1 hf).elim (all f) fun h => (Grest f h).2⟩, ki, near, O1', O2'⟩
        rcases own with h | ⟨-, -, bad⟩
        swap
        · exact Sk.bad O M n8 hH hN hJ bad (epochs_fewer hE₁ (by omega))
        refine FitLooseSeenWait.ends ⟨Sk, fun f fi hf => ?_, late'⟩ O M ki S.mem n8 hH hN hJ (epochs_fewer hE₁ (by omega))
        by_cases fk : f = k
        · rw [fk]; exact h
        · exact fits' f fi fk hf
      by_cases ml : W l ∧ plc r α c (τ + 1) l ≠ plc r α c τ l
      · exfalso
        obtain ⟨w1, ml⟩ := ml
        obtain ⟨h1, h2⟩ := l1 w1
        obtain rfl : l = j := by_contra fun h => ml (hj l h).1
        have F : FitTop r α c b X l τ := ⟨h1, .inr (by rw [h2]; exact ⟨wl w1, (top w1).2⟩)⟩
        rcases D.one τ l with ⟨γ, g0, g1, e1, e2⟩ | ⟨-, -, e1, -⟩
        · rcases F.move D g0 e1 e2 with ⟨h3, -⟩ | ⟨h3, h4, h5⟩
          · exact ml h3
          · refine FitExit.ends (X := X) ⟨h3, ⟨h4, h5⟩, by rw [(hj l' ll).1]; exact inn', k₀, D.inner _ (inn hk₀), ?_, ?_⟩ O hH hN (epochs_earlier (by omega) E2)
            · rw [mk k₀ hk₀, (ks k₀ hk₀).2]; linarith [rowOf_le w.1.col X k₀]
            · rw [k5 hk₀]; linarith [rowOf_le w.1.col X k₀, k3 hk₀]
        · exact ml (by rw [e1])
      push Not at ml
      have pl : W l → tgt r α c τ l ≠ plc r α c τ l := fun h h' => by
        obtain ⟨h1, h2⟩ := l1 h
        have h3 := wl h
        rw [← h2, h', h1, offs_base D.b0] at h3
        exact lt_irrefl _ h3
      have still : ∀ j, W j → plc r α c (τ + 1) j = plc r α c τ j := fun j h => by
        rcases onlyW j h with h' | rfl
        exacts [mk j h', ml h]
      have ord' := fitLooseCall_wait D tm ho still
      refine ⟨⟨fun k hk => ⟨(k5 hk).trans (ks k hk).1, by rw [mk k hk]; exact (ks k hk).2⟩, fun h => ?_⟩, ord', ?_⟩
      · obtain ⟨h1, h2⟩ := l1 h
        refine ⟨(ml h).trans h1, ?_⟩
        rcases D.one τ l with ⟨-, -, -, -, e2⟩ | ⟨-, e0, -, -⟩
        exacts [e2.trans h2, absurd e0 (pl h)]
      rcases ph with Q | F
      · rcases Q.next D with h | ⟨-, -, h⟩ | F | ⟨k', ik', hk', h1, h2, h3⟩
        · exact .inl h
        · right
          rcases ord'.2.1 with ⟨h1, -⟩ | h1
          · exact fitLooseCall_flat h1 fun f hf => h f (inner_of ord'.1 hf)
          · exact h1
        · exact (F.ends O hH hN (epochs_earlier (by omega) E2)).elim
        · exfalso
          by_cases kk : k' ∈ K
          · rw [mk k' kk, (ks k' kk).2] at h1
            exact lt_irrefl _ h1
          · obtain ⟨-, h4⟩ := Q.rest k' (by rw [hEd]; exact ⟨⟨ik', kk⟩, D.inner v hk'⟩)
            have h5 := (Q.rows k' ik' hk').1
            have h6 : plc r α c (τ + 1) k' = plc r α c τ k' := by
              rcases D.one τ k' with ⟨γ, -, -, e1, -⟩ | ⟨-, -, e1, -⟩
              · rw [e1, h4, mix_self]
              · rw [e1]
            rw [h6, h5] at h1
            exact lt_irrefl _ h1
      · exact .inr (fitLooseCall_keep tm ord'.1 D.even F ord'.2 (fitLooseCall_part D still))
  obtain ⟨h1, h2, old⟩ := olds k₀ hk₀
  rw [(S.rows k₀ h1 h2).1, ← q4, ((main q q1 le_rfl).1.1 k₀ hk₀).2] at old
  exact lt_irrefl _ old

end run

/-! ## 3. The joined statements -/

section time

open SevenSpan (plc tgt)
open SevenMixed (Duo)
open SevenSeenService (halfOf)
open SevenLooseBreak (Low Opn)
open SevenLooseInner (LastStep)
open SevenLastFalls (Views)
open SevenLastOutsideOld (RestRooted)
open SevenLastHomeStrip (Reads)
open SevenLastHomeJoin (Foreign)
open SevenLastHomeRest (OutRest Crest)
open SevenLastHomeInTop (Perch)
open SevenLastHomeInLess (crestEpochs)
open SevenLastHomeInPerchThree (Shallow Fallen PerchLeft)
open SevenLastHomeInCrestEight (lostEpochs)
open SevenLastHomeInSnare (CanFit)
open SevenLastHomeInFitLoose (FitLooseHues)
open SevenLastHomeInFitLooseRest (FitLooseRestHigh FitLooseRestLeft InFitLooseRest)
open SevenLastHomeInFitLooseCall (FitLooseCallFew FitLooseCallState)
open SevenLastHomeInFitLooseFalse
open SevenLastHomeInFitLooseSeen

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' i : Fin w.1.n} {s t v T T₁ N J : ℕ} {H X : ℝ} {A : Prop}

/-- **All followers without an old target have one colour, the misreader `i` among them.** -/
def FitLooseOneAll (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (K : Finset (Fin w.1.n)) (v : ℕ) : Prop :=
  ∀ f f', (f ∉ K ∧ Inner w.1.n (plc r α c v f).1) → (f' ∉ K ∧ Inner w.1.n (plc r α c v f').1) → w.1.col f = w.1.col f'

/-- It is a part of `FitLooseFalseOne`. -/
theorem FitLooseOneAll.one {K : Finset (Fin w.1.n)} (h : FitLooseOneAll r α c K v) : FitLooseFalseOne r α c i K v := fun f f' hf hf' => h f f' hf.2 hf'.2

/-- Then some follower with an old target has another colour. -/
theorem FitLooseOneAll.old {K : Finset (Fin w.1.n)} (h : FitLooseOneAll r α c K v) (iK : i ∉ K ∧ Inner w.1.n (plc r α c v i).1)
    (hue : ∃ f f', Inner w.1.n (plc r α c v f).1 ∧ Inner w.1.n (plc r α c v f').1 ∧ w.1.col f ≠ w.1.col f') : ∃ k ∈ K, w.1.col k ≠ w.1.col i := by
  by_contra no
  push Not at no
  obtain ⟨f, f', hf, hf', hc⟩ := hue
  have key : ∀ g, Inner w.1.n (plc r α c v g).1 → w.1.col g = w.1.col i := fun g hg => by
    by_cases gK : g ∈ K
    · exact no g gK
    · exact h g i ⟨gK, hg⟩ iK
  exact hc ((key f hf).trans (key f' hf').symm)

/-- **What is left of `FitLooseSeenState`** at `v`: `FitLooseCallState`, and at the call, if at most `n - 7` followers beside `i` have old targets and `l` is at rest or aims outwards, all other followers have one colour, `i` too.  This last part is a condition on the state at `v` alone. -/
def FitLooseOneState (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' X : ℝ) (A : Prop) (l l' i : Fin w.1.n) (T v : ℕ) : Prop :=
  FitLooseCallState r α c b b' X A l l' i T v ∧ (plc r α c v l' = tgt r α c v l' → ∀ K, FitLooseCallFew r α c b l i K v → FitLooseOneAll r α c K v)

/-- It is a part of `FitLooseSeenState`. -/
theorem FitLooseOneState.seen (h : FitLooseOneState r α c b b' X A l l' i T v) : FitLooseSeenState r α c b b' X A l l' i T v :=
  ⟨h.1, fun at_ K few => (h.2 at_ K few).one⟩

/-- **`FitLooseSeenState` is `FitLooseOneState`** in a run that stays open for `fitLooseOneEpochs` epochs more. -/
theorem fitLooseOne_state (h : FitLooseSeenState r α c b b' X A l l' i T₁ v) (vT : v ≤ T₁) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hue : ∃ f f', Inner w.1.n (plc r α c v f).1 ∧ Inner w.1.n (plc r α c v f').1 ∧ w.1.col f ≠ w.1.col f') (hE : r.EpochsBetween (fitLooseOneEpochs J N (SevenStartEnds.size δ w.1)) T₁ T) :
    FitLooseOneState r α c b b' X A l l' i T v := by
  have tT := epochs_le hE
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨⟨⟨h1, fun at_ => (h2 at_).imp id fun ⟨τ, a1, a2, a3⟩ => ⟨τ, a1, a2.trans tT, a3⟩⟩, fun at_ K few => ?_⟩, fun at_ K few => ?_⟩
  · obtain ⟨k, kK, τ, a1, a2, a3⟩ := h3 at_ K few
    exact ⟨k, kK, τ, a1, a2.trans tT, a3⟩
  have one := h4 at_ K few
  have hi : tgt r α c v i = plc r α c v i := by
    rcases h1.2 with ⟨⟨-, h1⟩, -⟩ | ⟨-, h1, -⟩
    exacts [h1, absurd at_ h1]
  -- some follower without an old target has the colour of `i`, or the start is over in time
  obtain ⟨g, ig, gK, hg, gi⟩ : ∃ g, i ≠ g ∧ g ∉ K ∧ Inner w.1.n (plc r α c v g).1 ∧ w.1.col i = w.1.col g := by
    by_contra no
    push Not at no
    exact fitLooseOne_call h1.1 O n8 hH hN hJ hue at_ hi few no (epochs_earlier vT hE)
  have key : ∀ f, f ∉ K ∧ Inner w.1.n (plc r α c v f).1 → w.1.col f = w.1.col i := fun f hf => by
    by_cases fi : i = f
    · rw [fi]
    · exact (one f g ⟨fi, hf⟩ ⟨ig, gK, hg⟩).trans gi.symm
  exact fun f f' hf hf' => (key f hf).trans (key f' hf').symm

/-- `FitLooseSeenLeft` with `FitLooseOneState` in place of `FitLooseSeenState`. -/
def FitLooseOneLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' i : Fin w.1.n) (X : ℝ) (T t : ℕ) : Prop :=
  FitLooseRestLeft r α c b b' l l' i X t ∧ (FitLooseRestHigh r α c b l X t ∨ ∃ v, t ≤ v ∧ v ≤ T ∧ FitLooseOneState r α c b b' X (tgt r α c t l = plc r α c t l) l l' i T v)

theorem FitLooseOneLeft.seen (h : FitLooseOneLeft r α c b b' l l' i X T t) : FitLooseSeenLeft r α c b b' l l' i X T t :=
  ⟨h.1, h.2.imp id fun ⟨v, h1, h2, h3⟩ => ⟨v, h1, h2, h3.seen⟩⟩

/-- `FitLooseSeenNoose` with `FitLooseOneLeft` in place of `FitLooseSeenLeft` in case (1); case (2) is untouched. -/
def FitLooseOneNoose (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (T t : ℕ) : Prop :=
  FitLooseHues r α c t ∧
  ∃ i a j, SevenLooseCut.Called r α c t i ∧ Views w.1.col (plc r α c t) i a X ∧ a ≠ w.1.col i ∧ j ∈ halfOf (plc r α c t) b' ∧ 0 < gap w.1.col (plc r α c t) (plc r α c t l').2 j ∧
    (∀ f ∈ halfOf (plc r α c t) b', f ≠ j → gap w.1.col (plc r α c t) (plc r α c t l').2 f = 0) ∧ 3 / 4 ≤ gap w.1.col (plc r α c t) X i ∧ (plc r α c t l').2 = X ∧
    ((i = j ∧ SevenLastHomeInLure.Ready r α c b' b l' l i X t ∧ CanFit r α c b l X t ∧ FitLooseOneLeft r α c b b' l l' i X T t) ∨
      (i ∈ halfOf (plc r α c t) b ∧ SevenLastHomeInLure.Ready r α c b b' l l' i X t ∧ offs b (tgt r α c t l).1 < 0 ∧ (plc r α c t l).2 = (plc r α c t l').2 ∧
        (Shallow r α c b' j (plc r α c t l').2 t ∨
          ∃ f g, f ∈ halfOf (plc r α c t) b' ∧ g ∈ halfOf (plc r α c t) b' ∧ f ≠ j ∧ g ≠ j ∧ ∃ u v, r.Epoch t u ∧ t < v ∧ v < u ∧ Fallen r α c b b' l l' j f g (plc r α c t l').2 v)))

/-- It is a part of `FitLooseSeenNoose`. -/
theorem FitLooseOneNoose.seen (h : FitLooseOneNoose r α c b b' l l' X T t) : FitLooseSeenNoose r α c b b' l l' X T t := by
  obtain ⟨h0, i, a, j, h1, h2, h3, h4, h5, h6, h7, h8, h⟩ := h
  exact ⟨h0, i, a, j, h1, h2, h3, h4, h5, h6, h7, h8, h.imp (fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.seen⟩) id⟩

/-- **`FitLooseSeenNoose` is `FitLooseOneNoose`** in a run that stays open for `fitLooseOneEpochs` epochs more. -/
theorem fitLooseOne_noose (h : FitLooseSeenNoose r α c b b' l l' X T₁ t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (fitLooseOneEpochs J N (SevenStartEnds.size δ w.1)) T₁ T) : FitLooseOneNoose r α c b b' l l' X T t := by
  have D := O.duo
  obtain ⟨h0, i, a, j, h1, h2, h3, h4, h5, h6, h7, h8, h⟩ := h
  refine ⟨h0, i, a, j, h1, h2, h3, h4, h5, h6, h7, h8, h.imp (fun ⟨ij, Q, C, F, h⟩ => ⟨ij, Q, C, F, h.imp id fun ⟨v, v1, v2, S⟩ => ⟨v, v1, v2.trans (epochs_le hE), ?_⟩⟩) id⟩
  refine fitLooseOne_state S v2 O n8 hH hN hJ ?_ hE
  obtain ⟨f, f', hf, hf', hc⟩ := F.1.1
  exact ⟨f, f', D.inner _ hf, D.inner _ hf', hc⟩

/-- `InFitLooseSeen` with `FitLooseOneNoose` in place of `FitLooseSeenNoose`. -/
structure InFitLooseOne (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (T t : ℕ) : Prop where
  old : InFitLooseRest r α c b b' l l' X t
  why : (Foreign r α c X t ∧ Crest r α c b' l' X t ∧ FitLooseOneNoose r α c b b' l l' X T t) ∨
    (¬ Foreign r α c X t ∧ 3 ≤ (palette w.1.col).card ∧ ∃ j, Perch r α c b b' l l' j X t ∧ PerchLeft r α c b b' l l' j X t)

/-- It is a part of `InFitLooseSeen`. -/
theorem InFitLooseOne.seen (h : InFitLooseOne r α c b b' l l' X T t) : InFitLooseSeen r α c b b' l l' X T t :=
  ⟨h.old, h.why.imp (fun h => ⟨h.1, h.2.1, h.2.2.seen⟩) id⟩

/-- **`InFitLooseSeen` is `InFitLooseOne`** in a run that stays open for `fitLooseOneEpochs` epochs more. -/
theorem fitLooseOne_inFit (h : InFitLooseSeen r α c b b' l l' X T₁ t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (fitLooseOneEpochs J N (SevenStartEnds.size δ w.1)) T₁ T) : InFitLooseOne r α c b b' l l' X T t :=
  ⟨h.old, h.why.imp (fun h => ⟨h.1, h.2.1, fitLooseOne_noose h.2.2 O n8 hH hN hJ hE⟩) id⟩

/-- `HomeFitLooseSeen` with its second part cut down to `InFitLooseOne`; `OutRest` is untouched. -/
def HomeFitLooseOne (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (T t : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (OutRest r α c b b' l l' X t ∨ InFitLooseOne r α c b b' l l' X T t)

/-- It is a part of `HomeFitLooseSeen`. -/
theorem HomeFitLooseOne.seen (h : HomeFitLooseOne r α c b b' l l' T t) : HomeFitLooseSeen r α c b b' l l' T t := by
  obtain ⟨X, R, h⟩ := h
  exact ⟨X, R, h.imp id fun h => h.seen⟩

/-- **Case B with both leaders on their base columns, at least eight robots: over in time, or `HomeFitLooseOne` for one order of the two leaders.** -/
theorem over_or_homeFitLooseOne (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (crestEpochs J N (SevenStartEnds.size δ w.1) + (lostEpochs J N + 1) + (lostEpochs J N + 1) + fitLooseSeenEpochs J N (SevenStartEnds.size δ w.1) + fitLooseOneEpochs J N (SevenStartEnds.size δ w.1)) t T) :
    (∃ v ≤ T, Over r α c v) ∨ HomeFitLooseOne r α c b b' l l' T t ∨ HomeFitLooseOne r α c b' b l' l T t := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  obtain ⟨T₁, E₁, E₂⟩ := epochs_add _ hE
  rcases over_or_homeFitLooseSeen D n8 hF hH hN hJ K st first St home home' off E₁ with ⟨v, h1, h2⟩ | ⟨X, R, h⟩ | ⟨X, R, h⟩
  · exact .inl ⟨v, h1.trans (epochs_le E₂), h2⟩
  · exact .inr (.inl ⟨X, R, h.imp id fun h => fitLooseOne_inFit h O n8 hH hN hJ E₂⟩)
  · exact .inr (.inr ⟨X, R, h.imp id fun h => fitLooseOne_inFit h O.symm n8 hH.symm hN hJ E₂⟩)

end time

end SevenLastHomeInFitLooseOne

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
