module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeInFew

@[expose] public section

/-!
# Even teams, case B with both leaders on their base columns, the target of `l'` strictly inside: `Rare` cannot occur

Hub task 7841, after 7835 (`SevenLastHomeInFew.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH);
not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result** on case B: one of the three cases of `InRare` is closed in full, and the smaller residual `InTop` takes the place of `InRare`.

**Case B, both leaders home**: at the first last step `t` after a rest both leaders are exactly on their base columns, and the target of `l'` is off its base column, here strictly inside.  `X` is the height that the robot reads which looks at
`t` (`Reads`).  `Flat`: the whole half of `l'` rests at the height `Y` of `l'` and has one colour `a`.  `Few`: one or two followers have another colour than `a`; all are in the half of `l`, with targets more than `1/4` below their rows under `X`.
`Rare`: `Few`, some colour is missing among the followers, and every follower with such a target is still on its row or above it.

## Results

1. **At most one follower of the half of `l` is under way at `t`**, with `Flat` (`flat_pending`).  So in `Few` exactly one follower has another colour than `a` (`few_one`).
2. **`Rare` cannot occur** (`no_rare`), every even `n ≥ 8`, any number of colours.
3. **`Flat` without a foreign colour is over in time** (`over_of_flat`), every even `n ≥ 8`, any number of colours, if the target of `l` is not strictly inside.  `SevenLastHomeInFew.over_of_hues` had two colours only.
4. **With `Crest` the condition `TooHigh` always holds** (`crest_tooHigh`).  So the four reasons that `InRare` lists for `Crest` at `n = 8` say nothing, and this case is `Crest` at `n = 8` as such (`inRare_iff`).
5. **Together** (`over_or_inTop`, `over_or_homeTop`), even `n ≥ 8`, at the first last step after a rest: over in time, or `InTop` in place of `InRare`.

## Why

* In the numbers of one half (`SevenLastHomeInside.Flow.half`) at each time only the nearest follower `ν` of the half is under way, or `ν` is `Kept`: the leader is at most `1/3` below the reading under which `ν` is on its row.  Two followers under way
  leave only the second (`two_pending`).
* At `t` every follower is at most `1/4` from its row under `X`, and the row of `a` under `X` is at most `1/4` from `Y`.  So `ν` is `1` or more above its row under `Y`, and `Kept` puts `l` at `Y + 2/3` or higher.  But `l` is below `Y` as soon as one follower
  of its half is under way (`SevenLastHomeInFew.below_of_flat`).
* In `Rare` the two leaders have one colour that no follower has (`Rare.leaders`).  Each colour occurs twice in the team, so the follower of another colour than `a` has a second one of its colour beside it, and both are under way.

## Status

PROVED: proved here in full.  DEFINED: a definition.

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`).  *Bounds'* are `hH : Low` (at the start no leader is
more than `H` over a robot) and `hN` (a lower bound for `N`); *Bounds* are also `hF : IsFrame` and `hJ` (a lower bound for `J`).  *Rooted* is `K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from `s` on before `t`).  *Home* is `home`,
`home'` (both leaders exactly on their base columns at `t`).  *Read* is `R : Reads r α c t X`, *Own* is `own` (not `Foreign`).  *Inside* is `inw` (the target of `l'` is strictly inside), *Down* is `down` (it is not above the place of `l'`), *Aim* is `aim`
(the target of `l` is not strictly inside).  *Near* is `near` (all followers at most `1/4` from their rows under `X`, places only).  *Flat* is `F : Flat r α c b' l' a t`.  *Exit* is `hE` with `SevenLooseReturn.outEpochs N` epochs from `t` to `T`, *Long* with
`crestEpochs`.  *Past* is `P : Past` (`s₀ ≤ t`, all rest at `s₀`; from `s₀` to `t` `Loose` and no leader outside; no last step before `t`).  *Flow* is `F : SevenLastHomeInside.Flow` (one half in numbers from `s₀` to `t`).

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_of_flat`** (item 1 of the task) | Duo, `8 ≤ n`, Bounds, Rooted, Long, Home, Read, Own, Inside, Down, Aim, Flat | PROVED: over in time |
| **`no_rare`** (item 1) | Past, Open, `8 ≤ n`, Bounds', Exit, Home, Inside, Near, Flat | PROVED: `Rare` does not hold |
| **`flat_pending`** | Past, Open, `8 ≤ n`, Bounds', Exit, `home'` (`l'` home), Inside, Near, Flat; `hi`, `ho`, `pend` and `hj`, `ho'`, `pend'` (two followers of the half of `l` with their targets below their places) | PROVED: they are the same one |
| `few_one` | as `flat_pending` up to Flat, `h : Few`; `hi`, `ci`, `hj`, `cj` (two followers of other colours than `a`) | PROVED: they are the same one |
| `two_pending` | Flow, `s₀ ≤ w ≤ t`, `hf`, `hf'`, `ne`, `pend`, `pend'` (two followers of the half under way at `w`) | PROVED: numbers |
| `crest_tooHigh` (item 2) | `h : Crest`, `hi` (there is a follower) | PROVED, one state: `TooHigh` |
| `inRare_iff` | Past, Open, `8 ≤ n`, Bounds', Exit, Home, Inside, Read | PROVED: `InRare` holds exactly if `InTop` holds |
| **`over_or_inTop`** | Duo, `8 ≤ n`, Bounds, Rooted, Long, Home, Read, `h : InRare` | PROVED: over in time, or `InTop` |
| **`over_or_homeTop`** | Duo, `8 ≤ n`, Bounds, Rooted, `St : LastStep` at `t`, Home, `off` (the target of a leader is off its base column), Long | PROVED: over in time, or `HomeTop` for one of the two leaders |
| `HomeTop.rare` | `h : HomeTop` | PROVED: `HomeRare` holds |
| `InTop`, `HomeTop` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.  The hypotheses of `over_of_flat` do occur together: the run of `SevenLastReach.crest_reached` has them (`SevenLastHomeInFew.reached_over` uses the same ones), with `n = 8` and two colours.  For three colours or
more no such run is given.

**Not covered here.**

* **What follows `InTop`**, and which of its cases occur at a first last step.  In full they are, all with the fields of `InRare`:
  * *no foreign colour, `Crest`, `n = 8`*.  Not shown to end, nor to be impossible, and no run with it is given.  The four reasons of `InRare` close no part of it (`crest_tooHigh`);
  * *a foreign colour is read* (`Foreign`), and `Kept`, with `n = 8`, or `Flat`, or this colour read in the half of `l'` (`ForeignIn`).  Nothing is new here.
* **The target of `l'` outside** (`OutRest`): not treated, and kept in `HomeTop` as it is.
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

namespace SevenLastHomeInRare

/-! ## 1. One half in numbers -/

section numbers

open SevenLastHomeInside (Flow)

variable {N : ℕ} {H I : Finset (Fin N)} {A d ρ κ : Fin N → ℝ} {rnk : Fin N → ℕ} {M : ℕ} {C S : Fin N → ℕ → ℝ} {ν f f' : Fin N} {y z : ℕ → Fin N → ℝ} {P v P' v' : ℕ → ℝ} {s₀ t : ℕ}

/-- **Two followers of one half that are under way at once** put the leader at most `1/3` below the reading under which the nearest follower `ν` is on its row: only `ν` can be under way, or `ν` is `Kept`. -/
theorem two_pending (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) {w : ℕ} (h0 : s₀ ≤ w) (h1 : w ≤ t) (hf : f ∈ H) (hf' : f' ∈ H) (ne : f ≠ f')
    (pend : z w f < y w f) (pend' : z w f' < y w f') : y w ν + ρ ν ≤ v w + 1 / 3 := by
  obtain ⟨a, -, -, ⟨-, rest⟩ | K⟩ := F.half w h0 h1
  · exfalso
    by_cases h : f = ν
    · exact pend'.ne (rest f' hf' fun h' => ne (h.trans h'.symm))
    · exact pend.ne (rest f hf h)
  · exact K.1

end numbers

/-! ## 2. With `Flat` one follower of the half of `l` is under way -/

open SevenSpan (plc tgt)
open SevenMixed (Duo)
open SevenSeenService (halfOf mem_half below)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of)
open SevenLooseInner (LastStep)
open SevenLastOutsideOld (RestRooted)
open SevenLastHomeStrip (Reads)
open SevenLastHomeJoin (Foreign FarAims HighAim)
open SevenLastHomeRest (OutRest Crest Flat TooHigh)
open SevenLastHomeInRest (ForeignIn Kept Past)
open SevenLastHomeInLess (crestEpochs)
open SevenLastHomeInFlat (Few)
open SevenLastHomeInFew (Rare InRare HomeRare)

section time

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' i j : Fin w.1.n} {a : Fin w.1.m} {s s₀ t T N J : ℕ} {H X : ℝ}

/-- **With `Flat` at most one follower of the half of `l` is under way at `t`.**  With two the nearest one `ν` of the half would be low under the leader (`two_pending`); but at `t` it is `1` or more above its row under the height `Y` of `l'`, so `l` would be at `Y + 2/3` or
higher, and `l` is below `Y` (`SevenLastHomeInFew.below_of_flat`). -/
theorem flat_pending (P : Past r α c b b' l l' s₀ t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (home' : (plc r α c t l').1 = b') (inw : offs b' (tgt r α c t l').1 < 0)
    (near : ∀ j, Inner w.1.n (plc r α c t j).1 → |gap w.1.col (plc r α c t) X j| ≤ 1 / 4) (F : Flat r α c b' l' a t)
    (hi : Inner w.1.n (plc r α c t i).1) (ho : Own b (plc r α c t i).1) (pend : (tgt r α c t i).2 < (plc r α c t i).2)
    (hj : Inner w.1.n (plc r α c t j).1) (ho' : Own b (plc r α c t j).1) (pend' : (tgt r α c t j).2 < (plc r α c t j).2) : i = j := by
  by_contra ij
  have D := O.duo
  have n6 : 6 ≤ w.1.n := by omega
  have low := (SevenLastHomeInFew.below_of_flat P O n8 hH hN hE home' inw near F hi ho pend).1
  have tm₀ := P.team D le_rfl P.le
  have tmt := P.team D P.le le_rfl
  obtain ⟨k₀, hk₀⟩ := Finset.card_pos.1 (lt_of_lt_of_le (by norm_num) (SevenLateSignals.half_three tmt D.even n8 (D.lead' t).1))
  obtain ⟨-, ky, -⟩ := F k₀ hk₀
  have i₀ : Inner w.1.n (plc r α c t k₀).1 := inner_of tmt (mem_half.1 hk₀).1
  have Yle : (plc r α c t l').2 ≤ X - 5 / 4 := by
    have h1 := (abs_le.1 (near k₀ i₀)).2
    have h2 := rowOf_le w.1.col X k₀
    unfold gap at h1; linarith
  -- the half of `l` in numbers
  obtain ⟨hB0, hR⟩ := O.symm.rels hH.symm
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have W := SevenLastHomeInside.raw_of (N := N) O.symm n6 hB0 hR (by linarith) (epochs_fewer hE (by unfold SevenLooseReturn.outEpochs; omega)) P.symm.le P.symm.rest P.symm.loose P.symm.inn P.symm.first
  obtain ⟨ν, _, V, q, hq⟩ := SevenLooseHalves.nearest_ex tm₀ (D.cells s₀) n6 D.even (D.lead s₀).1
  have G := W.flow V.mem V.min hq
  have hi₀ : i ∈ halfOf (plc r α c s₀) b := (SevenSeenService.same_half tm₀ tmt).2 ⟨hi.foll, ho⟩
  have hj₀ : j ∈ halfOf (plc r α c s₀) b := (SevenSeenService.same_half tm₀ tmt).2 ⟨hj.foll, ho'⟩
  have key : (plc r α c t ν).2 + below w.1.col ν ≤ (plc r α c t l).2 + 1 / 3 := two_pending G P.le le_rfl hi₀ hj₀ ij pend pend'
  have h1 := (abs_le.1 (near ν (D.inner t (inner_of tm₀ (mem_half.1 V.mem).1)))).1
  unfold gap rowOf row at h1
  unfold below at key
  linarith

/-- **So in `Few` one follower has another colour than `a`.** -/
theorem few_one (P : Past r α c b b' l l' s₀ t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (home' : (plc r α c t l').1 = b') (inw : offs b' (tgt r α c t l').1 < 0)
    (near : ∀ j, Inner w.1.n (plc r α c t j).1 → |gap w.1.col (plc r α c t) X j| ≤ 1 / 4) (F : Flat r α c b' l' a t) (h : Few r α c b a X t)
    (hi : Inner w.1.n (plc r α c t i).1) (ci : w.1.col i ≠ a) (hj : Inner w.1.n (plc r α c t j).1) (cj : w.1.col j ≠ a) : i = j := by
  have pend : ∀ {q}, Inner w.1.n (plc r α c t q).1 → w.1.col q ≠ a → (tgt r α c t q).2 < (plc r α c t q).2 := fun {q} hq cq => by
    have h1 := (h.far q hq cq).2
    have h2 := (abs_le.1 (near q hq)).1
    unfold gap at h1 h2; linarith
  exact flat_pending P O n8 hH hN hE home' inw near F hi (h.far i hi ci).1 (pend hi ci) hj (h.far j hj cj).1 (pend hj cj)

/-- **`Rare` cannot occur at a first last step after a rest**, for every even `n ≥ 8` and any number of colours: the follower of another colour than `a` is the only one, no leader has its colour (`Rare.leaders`), and each colour occurs twice. -/
theorem no_rare (P : Past r α c b b' l l' s₀ t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (inw : offs b' (tgt r α c t l').1 < 0)
    (near : ∀ j, Inner w.1.n (plc r α c t j).1 → |gap w.1.col (plc r α c t) X j| ≤ 1 / 4) (F : Flat r α c b' l' a t) : ¬ Rare r α c b a X t := fun h => by
  have D := O.duo
  have tm := P.team D P.le le_rfl
  obtain ⟨hc, no⟩ := h.leaders D home home'
  obtain ⟨q, mq, cq⟩ := h.few.other
  obtain ⟨k, kq, ck⟩ := tm.twice q
  rcases tm.foll_or k with hk | ⟨β, hp⟩
  · exact kq (few_one P O n8 hH hN hE home' inw near F h.few (inner_of tm hk) (by rw [ck]; exact cq) mq.1 cq)
  · rcases D.third hp with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact no q mq.1 ck.symm
    · exact no q mq.1 (ck.symm.trans hc.symm)

/-- **`Flat` without a foreign colour is over in time**, at the first last step, every even `n ≥ 8`, any number of colours. -/
theorem over_of_flat (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (crestEpochs J N (SevenStartEnds.size δ w.1)) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) (own : ¬ Foreign r α c X t) (inw : offs b' (tgt r α c t l').1 < 0) (down : (tgt r α c t l').2 ≤ (plc r α c t l').2)
    (aim : 0 ≤ offs b (tgt r α c t l).1) (F : Flat r α c b' l' a t) : ∃ v ≤ T, Over r α c v := by
  by_contra hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  have E1 : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T := epochs_fewer hE (by unfold crestEpochs SevenLastHomeRest.restEpochs SevenLastHomeJoin.homeEpochs; omega)
  have near : ∀ j, Inner w.1.n (plc r α c t j).1 → |gap w.1.col (plc r α c t) X j| ≤ 1 / 4 :=
    (SevenLastHomeStrip.near_of_reads D home home' R).resolve_right fun ⟨i, a, h1, h2, h3, h4, _⟩ => own ⟨i, a, h1, h2, h3, h4⟩
  obtain ⟨s₀, P⟩ := Past.of O hH hN K st first E1
  exact no_rare P O n8 hH hN E1 home home' inw near F ((SevenLastHomeInFew.over_or_rare D n8 hF hH hN hJ K st first hE home home' R own inw down aim F).resolve_left hO)

/-! ## 3. What is left -/

/-- **`Crest` implies `TooHigh`**: `l'` is at `X - 1/4` or higher, and every row is at `X - 3/2` or lower. -/
theorem crest_tooHigh (h : Crest r α c b' l' X t) (hi : Inner w.1.n (plc r α c t i).1) : TooHigh r α c l l' X t := by
  have h1 := h.1
  exact ⟨⟨i, hi, by linarith [rowOf_le w.1.col X i]⟩, fun _ _ => by linarith [rowOf_le w.1.col X l']⟩

/-- **What is left with the target of `l'` strictly inside**: a foreign colour is read, as in `InRare`; or `Crest` with `n = 8`. -/
structure InTop (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop where
  old : InRare r α c b b' l l' X t
  why : (Foreign r α c X t ∧ Kept r α c b b' l l' X t ∧ (w.1.n = 8 ∨ (∃ a, Flat r α c b' l' a t) ∨ ForeignIn r α c b' X t)) ∨ (¬ Foreign r α c X t ∧ w.1.n = 8 ∧ Crest r α c b' l' X t)

/-- `InRare` at the first last step: over in time or `InTop`. -/
theorem over_or_inTop (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (crestEpochs J N (SevenStartEnds.size δ w.1)) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) (h : InRare r α c b b' l l' X t) : (∃ v ≤ T, Over r α c v) ∨ InTop r α c b b' l l' X t := by
  have k := h.old.old.old.old.old.old
  rcases h.why with h1 | ⟨own, h8, hC, -⟩ | ⟨own, aim, a, F, -⟩
  · exact .inr ⟨h, .inl h1⟩
  · exact .inr ⟨h, .inr ⟨own, h8, hC⟩⟩
  · exact .inl (over_of_flat D n8 hF hH hN hJ K st first hE home home' R own k.inw k.down.le aim F)

/-- **At a first last step `InRare` and `InTop` are the same**: `Rare` is impossible, and the reasons for `Crest` say nothing.  So nothing but these two facts is new in `InTop`. -/
theorem inRare_iff (P : Past r α c b b' l l' s₀ t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (inw : offs b' (tgt r α c t l').1 < 0) (R : Reads r α c t X) :
    InRare r α c b b' l l' X t ↔ InTop r α c b b' l l' X t := by
  refine ⟨fun h => ⟨h, ?_⟩, fun h => h.old⟩
  rcases h.why with h1 | ⟨own, h8, hC, -⟩ | ⟨own, -, a, F, hR⟩
  · exact .inl h1
  · exact .inr ⟨own, h8, hC⟩
  · have near : ∀ j, Inner w.1.n (plc r α c t j).1 → |gap w.1.col (plc r α c t) X j| ≤ 1 / 4 :=
      (SevenLastHomeStrip.near_of_reads O.duo home home' R).resolve_right fun ⟨i, a, h1, h2, h3, h4, _⟩ => own ⟨i, a, h1, h2, h3, h4⟩
    exact absurd hR (no_rare P O n8 hH hN hE home home' inw near F)

/-- **The residual of this file**, for the leader `l'` whose target is off its base column. -/
def HomeTop (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (OutRest r α c b b' l l' X t ∨ InTop r α c b b' l l' X t)

/-- It is part of `HomeRare`. -/
theorem HomeTop.rare (h : HomeTop r α c b b' l l' t) : HomeRare r α c b b' l l' t := by
  obtain ⟨X, R, h | h⟩ := h
  exacts [⟨X, R, .inl h⟩, ⟨X, R, .inr h.old⟩]

/-- **Case B with both leaders home, the residual with `InTop` for `InRare`.** -/
theorem over_or_homeTop (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (crestEpochs J N (SevenStartEnds.size δ w.1)) t T) : (∃ v ≤ T, Over r α c v) ∨ HomeTop r α c b b' l l' t ∨ HomeTop r α c b' b l' l t := by
  have K' := SevenLastHomeInside.rooted_symm K
  rcases SevenLastHomeInFew.over_or_homeRare D n8 hF hH hN hJ K st first St home home' off hE with h | ⟨X, R, h | h⟩ | ⟨X, R, h | h⟩
  · exact .inl h
  · exact .inr (.inl ⟨X, R, .inl h⟩)
  · exact (over_or_inTop D n8 hF hH hN hJ K st first hE home home' R h).imp id fun h => .inl ⟨X, R, .inr h⟩
  · exact .inr (.inr ⟨X, R, .inl h⟩)
  · exact (over_or_inTop D.symm n8 hF hH.symm hN hJ K' st first hE home' home R h).imp id fun h => .inr ⟨X, R, .inr h⟩

end time

end SevenLastHomeInRare

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
