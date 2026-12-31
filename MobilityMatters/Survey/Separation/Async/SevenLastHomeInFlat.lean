module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeInCrest

@[expose] public section

/-!
# Even teams, case B with both leaders on their base columns, the target of `l'` strictly inside: the case `Flat`

Hub task 7829, after 7824 (`SevenLastHomeInCrest.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH);
not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result** on case B: a smaller residual `InFew` for `InFlat`, which is not shown to end, nor shown to be impossible.

**Case B, both leaders home**: at the first last step `t` after a rest both leaders are exactly on their base columns, and the target of `l'` is off its base column, here strictly inside.  `X` is the height that the robot reads which looks at
`t` (`Reads`).  `Flat`: the whole half of `l'` rests at the height of `l'` and has one colour `a`.  A target is *far* if it is more than `1/4` below the row of its follower under `X`.

## Results

1. **`Flat` leaves at most two followers of other colours than `a` in the half of `l`** (`flat_two`), even `n ≥ 8`, if no follower is more than `1/4` from its row under `X`.
2. **So the half of `l` has two colours** (`flat_hues`, `flat_mixed`): the case of `InFlat` with `Flat`, `n = 8`, no far old targets and one colour in the half of `l` cannot occur at a first last step.
3. **Two free followers of the half of `l'` are exactly on their rows, places and targets** (`flat_pair`).  So *fewer than two near targets* is no reason any more: neither `n - 6` targets exactly `1/4` below their rows, nor the failure of `Sheer`.
4. **Over in time from `Flat`** if no target is far (`over_of_level`), or if some target is far and one follower of another colour than `a` has a target that is not (`over_of_fades`): then `Lean` may hold.
5. **Together** (`over_or_few`, `over_or_inFew`, `over_or_homeFew`), even `n ≥ 8`, at the first last step after a rest: over in time, or `InFew` in place of `InFlat`.  Of `Flat` without a foreign colour only `Few` is left: one or two followers have another
   colour than `a`, all in the half of `l`, and **all of them have far targets**.

## Why

* **`flat_two`.**  Let `u < t` be the last look of `l'` (`Past.look`).  It saw a service under its own height `Y`, and a follower `k₀` of its half is at `Y` from `u` to `t`.  Nobody is on its row under `Y` at `u`, as at `t` it would be too low.  So at `u`
  each follower of the half of `l` is at `Y`, but for one that `l` signals.  Of three with other colours than `a` two are at `Y`; let `j` be the farther one of the two and `g` the nearer one.  `j` rests at `u` (`Past.rests`).
  While `j` is at `Y`, `l` and its target are at most `1/3` above `Y` (`stay_low`).  If `j` is called later, `g` is on its row under the reading, and `k₀` is at the reading or on its row under it.  In the first case the reading is `Y`, and `g` is too low;
  in the second it is `3/2` or more above `Y`, and `l`, which calls `j`, is at most `1/3` under it, which is too high.  So `j` is at `Y` at `t` too, like `k₀`, and near its row: it has the colour `a`.
* **`flat_pair`.**  The followers of the half of `l'` have one height and one colour, so one distance from their rows.  If it is not `0`, two of them would be the closest ones of their colour to the same leader.  None is the closest to `l`, as the half of `l` has the
  colour `a`; one at most is the closest to `l'`.
* **`over_of_fades`.**  `SevenLastHomeInLess.over_of_falls` asks for two colours in the window beside each robot while `l'` is inside.  But `l'` calls in its own half only.  So `g`, `g'` in this half and `q` of another colour in the other half are enough: `q` and one of
  `g`, `g'` are never called.  The far follower stays far, or it takes a foreign colour and stays in the band of this colour (`Lost`); with it no leader has a good view.

## Status

PROVED: proved here in full.  DEFINED: a definition.

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`).  *Bounds'* are `hH : Low` (at the start no leader is
more than `H` over a robot) and `hN` (a lower bound for `N`); *Bounds* are also `hF : IsFrame` and `hJ` (a lower bound for `J`).  *Rooted* is `K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from `s` on before `t`).  *Home* is `home`,
`home'` (both leaders exactly on their base columns at `t`).  *Read* is `R : Reads r α c t X`, *Own* is `own` (not `Foreign`).  *Inside* is `inw` (the target of `l'` is strictly inside), *Aim* is `aim` (the target of `l` is not).  *Near* is `near` (all
followers at most `1/4` from their rows under `X`, places only).  *Flat* is `F : Flat r α c b' l' a t`.  *Exit* is `hE` with `SevenLooseReturn.outEpochs N` epochs from `t` to `T`, *Stray* with `strayEpochs`, *Mid* with `flatEpochs`, *Long* with
`crestEpochs`.  *Past* is `P : Past` (`s₀ ≤ t`, all rest at `s₀`; from `s₀` to `t` `Loose` and no leader outside; no last step before `t`).  *Flow* is `F : SevenLastHomeInside.Flow` (one half in numbers from `s₀` to `t`).

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_or_homeFew`** (item 5) | Duo, `8 ≤ n`, Bounds, Rooted, `St : LastStep` at `t`, Home, `off` (the target of a leader is off its base column), Long | PROVED: over in time, or `HomeFew` for one of the two leaders |
| **`over_or_inFew`** (item 5) | Duo, `8 ≤ n`, Bounds, Rooted, Long, Home, Read, `h : InFlat` | PROVED: over in time, or `InFew` |
| **`over_or_few`** (item 5) | Duo, `8 ≤ n`, Bounds, Rooted, Long, Home, Read, Own, Inside, `down` (the target of `l'` is not above its place), Aim, Flat | PROVED: over in time, or `Few` |
| **`flat_two`** (item 1) | Past, Open, `8 ≤ n`, Bounds', Exit, `home'` (`l'` home), Inside, Near, Flat | PROVED: at most two of another colour |
| **`flat_hues`**, **`flat_mixed`** (item 2) | as `flat_two` | PROVED: a follower of the colour `a` and one of another in the half of `l`; `Mixed` |
| **`flat_pair`** (item 3) | Duo, `8 ≤ n`, Home, Read, Flat, `hue` (a follower of the colour `a` in the half of `l`) | PROVED, one state |
| **`over_of_fades`** (item 4) | Duo, Bounds, `S : Fades` at `t`, `hi`, `far` (a follower with its target more than `1/4 + d` below its row), Stray | PROVED: over in time |
| **`over_of_level`** (item 4) | Duo, `8 ≤ n`, Bounds, Home, `near` (places and targets at most `1/4` from the rows), `gg`, `hg`, `hg'`, `h1`, `h2` (two free followers exactly on their rows, places and targets), `mix` (two colours in the half of `l`), Aim, `deep` (`l'` and its target at `X - 1` or lower), Mid | PROVED: over in time |
| `Few.lean` | `h : Few` | PROVED, one state: `FarAims` and `Lean` hold |
| `HomeFew.flat` | `h : HomeFew` | PROVED: `HomeFlat` holds |
| `Fades.next`, `.lost` | `S : Fades` at `t`, Open, `t ≤ T`; `.lost` also `hi`, `h : Lost` | PROVED: one event |
| `Fades.turn`, `.rest` | `S : Fades` at `t`, Open, `t ≤ T`, `hj` (a follower; one of `g`, `g'`), `hT` (its *Look*) | PROVED: one event |
| `Fades.blind`, `.haze`, `.calm` | `S : Fades`; `.blind` also Duo, `hi`, `h : Lost`; `.haze` also Duo, `z`, `z'` (no leader outside) | PROVED, one state |
| `Haze.still` | `C : Haze`, `6 ≤ n`, `hW` (no wait), `hj`, `hT` (a *Look* of a follower), `off` (`l'` off its base column) | PROVED, one state |
| `Haze.home_of_snd` | `C : Haze`, `hp`, `hS` (a leader with a good view) | PROVED, one state |
| `Haze.wins`, `.dip`, `.calm`, `.home_no`, `.beside`, `.fog` | `C : Haze`; `.wins` also `hk` (one of the three); `.dip`, `.fog` also `h'` (`l'` home); `.home_no` also `hp`, `h` (a leader on its base column), `hk`, `ho` (a follower of its half); `.fog` also `mem`, `ne`, `hi`, `hb` (a follower in the band of a colour not its own) | PROVED, one state |
| `aim_le`, `stay_low` | Flow; `s₀ ≤ u ≤ t`; for `stay_low` `j` in the half at `Y` (`hj`, `yj`), `s₀ ≤ w < t`, `a`, `a'` (the leader and its target at most `1/3` above `Y`) | PROVED: numbers |
| `Trio`, `Haze`, `Fades`, `Lost`, `Few`, `InFew`, `HomeFew` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.  No run that is never over was found, so the revision is not refuted here.  `Haze.still`, `Haze.home_of_snd` and `Fades` follow `Dip` and `Falls` of `SevenLastHomeInLess.lean`; they are proved
again, as those ask for two colours beside each robot.

**Not covered here.**

* **What follows `InFew`**, and which of its cases occur at a first last step.  In full they are, all with the fields of `InFlat`:
  * *no foreign colour, `Flat` and `Few`*, any even `n ≥ 8`: the one or two followers of another colour than `a` all have targets more than `1/4` below their rows, so `FarAims` and `Lean` hold;
  * *no foreign colour, `Crest`, `n = 8`*, with one of: far old targets (`FarAims`); one colour in the half of `l`; `HighAim` for `l`; `TooHigh`.  Nothing is new here for these four;
  * *a foreign colour is read* (`Foreign`), and `Kept`, with `n = 8`, or `Flat`, or this colour read in the half of `l'` (`ForeignIn`).  Nothing is new here.
* No run or state with `InFew` is given, so it is not shown that `Few` occurs, nor that `InFew` is strictly smaller than `InFlat` as a condition on runs.
* **The target of `l'` outside** (`OutRest`): not treated, and kept in `HomeFew` as it is.
* **A leader off its base column at `t`**, but for `l` in `flat_two`, `flat_hues` and `flat_mixed`; case C; **`n = 6`**; odd teams; case A2.1.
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

namespace SevenLastHomeInFlat

/-! ## 1. One half in numbers: how high the leader can be -/

section numbers

open SevenLastHomeInside (Cal Flow)
open SevenLastHomeInside.Flow (way_ge)

variable {N : ℕ} {H I : Finset (Fin N)} {A d ρ κ : Fin N → ℝ} {rnk : Fin N → ℕ} {M : ℕ} {C S : Fin N → ℕ → ℝ} {ν j : Fin N} {y z : ℕ → Fin N → ℝ} {P v P' v' : ℕ → ℝ} {s₀ t : ℕ}

/-- The target of the leader is at most `1/3` above its place. -/
theorem aim_le (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) {u : ℕ} (h0 : s₀ ≤ u) (h1 : u ≤ t) : v' u ≤ v u + 1 / 3 := by
  rcases F.leg h0 h1 with ⟨⟨-, a1⟩, -⟩ | ⟨w₀, -, u2, -, mv, way⟩
  · linarith
  obtain ⟨γ, g0, g1, -, a4, -⟩ := way u u2.le le_rfl
  rcases mv with ⟨-, e⟩ | ⟨X, g, hg, s, s', t0, t1, t0', t1', ⟨-, b1⟩, ⟨-, b2⟩, -⟩ | ⟨e, -⟩ | ⟨-, e, -⟩
  · rw [e, sub_self, mul_zero, add_zero] at a4; linarith
  · obtain ⟨n1, n2⟩ := F.ray_near hg (X := X) t0 t1
    obtain ⟨n3, n4⟩ := F.ray_near hg (X := X) t0' t1'
    rw [← b1] at n1 n2
    rw [← b2] at n3 n4
    nlinarith [mul_nonneg g0 (sub_nonneg.2 n4), mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 n2)]
  · rw [e, sub_self, mul_zero, add_zero] at a4; linarith
  · nlinarith [mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 e)]

/-- **While a follower `j` of the half is at `Y` the leader stays at most `1/3` above `Y`**, place and target. -/
theorem stay_low (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (hj : j ∈ H) {w : ℕ} {Y : ℝ} (h0 : s₀ ≤ w) (h1 : w < t) (yj : y w j = Y) (a : v w ≤ Y + 1 / 3) (a' : v' w ≤ Y + 1 / 3) :
    v (w + 1) ≤ Y + 1 / 3 ∧ v' (w + 1) ≤ Y + 1 / 3 := by
  rcases F.lead w h0 h1 with ⟨⟨-, e2⟩, β, b0, b1, -, e4⟩ | ⟨⟨-, e2⟩, -, mv⟩
  · refine ⟨?_, by rw [e2]; exact a'⟩
    rw [e4]
    nlinarith [mul_nonneg b0 (sub_nonneg.2 a'), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 a)]
  refine ⟨by rw [e2]; exact a, ?_⟩
  rcases mv with ⟨-, e⟩ | ⟨X, g, hg, s, s', t0, t1, t0', t1', ⟨-, b1⟩, ⟨-, b2⟩, all, -⟩ | ⟨e, -⟩ | ⟨-, e, -⟩
  · rw [e]; exact a
  · obtain ⟨-, n2⟩ := F.ray_near hg (X := X) t0 t1
    obtain ⟨n3, -⟩ := F.ray_near hg (X := X) t0' t1'
    rw [← b1] at n2
    rw [← b2] at n3
    have r := (F.sg.nums hj).2.2.2
    rcases all j hj with h | h <;> linarith
  · rw [e]; exact a
  · exact e.trans a

end numbers

/-! ## 2. The half of `l` when the half of `l'` is `Flat` -/

open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenMixed (Turn Snd Duo)
open SevenSeenInside (seenBy)
open SevenSeenOver (lev_gap)
open SevenSeenService (halfOf mem_half)
open SevenLooseBreak (Low Opn Rel)
open SevenLooseHalt (inner_of ne_of)
open SevenLooseInner (LastStep)
open SevenLastOutsideOld (RestRooted)
open SevenRowGroups (offs_base)
open SevenReturns (offs_mix offs_inj)
open SevenLastFalls (Views)
open SevenLastHomeOld (not_out in_of_snd)
open SevenLastHomeWide (Mixed height same)
open SevenLastHomeStrip (Free Reads)
open SevenLastHomeJoin (OnRow Foreign FarAims HighAim)
open SevenLastHomeRest (Win Room no_home Sturdy Lean OutRest Crest Flat TooHigh restEpochs)
open SevenLastHomeInRest (Band Held Sunk Fog strayEpochs clash signal_once ForeignIn Kept InLess Past)
open SevenLastHomeInLess (Dip lead_step fallEpochs awayEpochs flatEpochs crestEpochs)
open SevenLastHomeInCrest (InFlat HomeFlat)

section half

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' : Fin w.1.n} {a : Fin w.1.m} {s s₀ t T N J : ℕ} {H X : ℝ}

/-- **`Flat` leaves at most two followers of other colours in the half of `l`.**  At the last look `u` of `l'` each of them was at the height `Y` of `l'`, but for one that `l` signals.  Of two at `Y` the farther one `j` rests at `u`.  A call of `j` before `t`
puts the nearer one on its row under the reading, which is `Y` or the reading with `Y` for the row of `a`: the first is too low at `t`, and for the second `l` would be more than `1` above `Y` (`stay_low`).  So `j` is at `Y` at `t`, and has the colour `a`. -/
theorem flat_two (P : Past r α c b b' l l' s₀ t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (home' : (plc r α c t l').1 = b') (inw : offs b' (tgt r α c t l').1 < 0)
    (near : ∀ j, Inner w.1.n (plc r α c t j).1 → |gap w.1.col (plc r α c t) X j| ≤ 1 / 4) (F : Flat r α c b' l' a t) : ((halfOf (plc r α c t) b).filter fun f => w.1.col f ≠ a).card ≤ 2 := by
  have D := O.duo
  have n6 : 6 ≤ w.1.n := by omega
  by_contra hc
  obtain ⟨u, u1, u2, u3, S⟩ := P.look D n6 home' inw
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (plc r α c t l').2 := ⟨_, rfl⟩
  rw [← hY] at S
  have tmt := P.team D P.le le_rfl
  have tmu := P.team D u1 u2.le
  obtain ⟨k₀, hk₀⟩ := Finset.card_pos.1 (lt_of_lt_of_le (by norm_num) (SevenLateSignals.half_three tmt D.even n8 (D.lead' t).1))
  obtain ⟨ca, ky, -⟩ := F k₀ hk₀
  rw [← hY] at ky
  have i₀ : Inner w.1.n (plc r α c t k₀).1 := inner_of tmt (mem_half.1 hk₀).1
  have sink : ∀ {j v v'}, Inner w.1.n (plc r α c t j).1 → s₀ ≤ v → v ≤ v' → v' ≤ t → (plc r α c v' j).2 ≤ (plc r α c v j).2 := fun {j v v'} hj h1 h2 h3 =>
    SevenLastOutsideOld.sinks D P.loose (D.inner 0 hj) v v' h1 h2 h3
  have upper : ∀ {j}, Inner w.1.n (plc r α c t j).1 → (plc r α c u j).2 ≤ Y := fun {j} hj => by
    rcases (S.foll j (D.inner u hj).foll).2 with ⟨-, h | h⟩ | ⟨-, -, h, -⟩
    · exact h.le
    · rw [h]; linarith [rowOf_le w.1.col Y j]
    · exact h
  have kv : ∀ {v}, u ≤ v → v ≤ t → (plc r α c v k₀).2 = Y := fun {v} h1 h2 => le_antisymm ((sink i₀ u1 h1 h2).trans (upper i₀)) (by rw [← ky]; exact sink i₀ (by omega) h2 le_rfl)
  have ra : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col k₀) := by exact_mod_cast rk_pos (mem_palette w.1.col k₀)
  -- nobody is on its row under `Y` between `u` and `t`
  have low : ∀ {j v}, Inner w.1.n (plc r α c t j).1 → u ≤ v → v ≤ t → (plc r α c v j).2 ≠ rowOf w.1.col Y j := fun {j v} hj h1 h2 h => by
    have h3 := sink hj (by omega) h2 le_rfl
    have r1 := height w.1.col (plc r α c t) X j
    have r2 := height w.1.col (plc r α c t) X k₀
    obtain ⟨a1, -⟩ := abs_le.1 (near j hj)
    obtain ⟨-, a2⟩ := abs_le.1 (near k₀ i₀)
    unfold rowOf row at h
    linarith
  have mem : ∀ {f} v, f ∈ halfOf (plc r α c t) b → Inner w.1.n (plc r α c v f).1 ∧ Own b (plc r α c v f).1 := fun {f} v hf => by
    have h1 := inner_of tmt (mem_half.1 hf).1
    exact ⟨D.inner v h1, by rw [D.column v h1]; exact (mem_half.1 hf).2⟩
  obtain ⟨f₀, hf₀⟩ := signal_once (col := w.1.col) tmu (D.lead u).1 (plc r α c u l) Y
  obtain ⟨B, hB⟩ : ∃ B, B = ((halfOf (plc r α c t) b).filter fun f => w.1.col f ≠ a).erase f₀ := ⟨_, rfl⟩
  have cB : 1 < B.card := by rw [hB]; have := Finset.pred_card_le_card_erase (s := (halfOf (plc r α c t) b).filter fun f => w.1.col f ≠ a) (a := f₀); omega
  have mB : ∀ {f}, f ∈ B → f ∈ halfOf (plc r α c t) b ∧ w.1.col f ≠ a ∧ (plc r α c u f).2 = Y := fun {f} hf => by
    rw [hB] at hf
    obtain ⟨h0, hf⟩ := Finset.mem_erase.1 hf
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hf
    refine ⟨h1, h2, ?_⟩
    obtain ⟨m1, m2⟩ := mem u h1
    rcases (S.foll f m1.foll).2 with ⟨-, h | h⟩ | ⟨-, -, -, ρ, q, hq, ho, h, -⟩
    · exact h
    · exact absurd h (low (inner_of tmt (mem_half.1 h1).1) le_rfl u2.le)
    · obtain rfl : ρ = b := own_unique hq.1 (D.lead u).1 (tmu.onCol m1.foll) ho m2
      obtain rfl := SevenSpan.lead_one D.n5 (D.cells u) hq (D.lead u)
      exact absurd (hf₀ f m1.foll m2 h) h0
  -- `g` is nearer than `j`
  obtain ⟨g, hg, min⟩ := Finset.exists_min_image B (fun f => |(plc r α c t f).1 - b|) (Finset.card_pos.1 (by omega))
  obtain ⟨j, hj, jg⟩ := Finset.exists_mem_ne cB g
  have lt : ∀ v, |(plc r α c v g).1 - b| < |(plc r α c v j).1 - b| := fun v => by
    have m1 := (mem t (mB hj).1).1
    have m2 := (mem t (mB hg).1).1
    rw [D.column v m1, D.column v m2]
    exact lt_of_le_of_ne (min j hj) fun h => jg (tmt.foll_inj m1.foll m2.foll (dist_one D.even (D.lead t).1 (tmt.onCol m1.foll) (tmt.onCol m2.foll) h.symm))
  have lowl : (plc r α c u l).2 ≤ Y := by
    obtain ⟨f, hf, ho, s, -, s0, s1, -, -, ex, -⟩ := S.lead b l (D.lead u)
    have := (tmu.way_facts (col := w.1.col) (Ξ := Y) (D.lead u).1 hf ho s0 s1).2.2.1
    rwa [← ex] at this
  have hu : ∀ {f}, f ∈ B → f ∈ halfOf (plc r α c u) b := fun hf => mem_half.2 ⟨(mem u (mB hf).1).1.foll, (mem u (mB hf).1).2⟩
  have rest : (tgt r α c u j).2 = Y := by
    rw [P.symm.rests O.symm n6 hH.symm hN hE u1 u2.le (hu hj) (hu hg) (lt u) (by rw [(mB hg).2.2]; exact lowl)]
    exact (mB hj).2.2
  -- the half of `l` in numbers
  obtain ⟨hB0, hR⟩ := O.symm.rels hH.symm
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have W := SevenLastHomeInside.raw_of (N := N) O.symm n6 hB0 hR (by linarith) (epochs_fewer hE (by unfold SevenLooseReturn.outEpochs; omega)) P.symm.le P.symm.rest P.symm.loose P.symm.inn P.symm.first
  have tm₀ := P.team D le_rfl P.le
  obtain ⟨ν, _, V, q, hq⟩ := SevenLooseHalves.nearest_ex tm₀ (D.cells s₀) n6 D.even (D.lead s₀).1
  have G := W.flow V.mem V.min hq
  have hj₀ : j ∈ halfOf (plc r α c s₀) b := (SevenSeenService.same_half tm₀ tmu).2 (mem_half.1 (hu hj))
  have all : ∀ v, u ≤ v → v ≤ t → ((plc r α c v j).2 = Y ∧ (tgt r α c v j).2 = Y) ∧ (plc r α c v l).2 ≤ Y + 1 / 3 ∧ (tgt r α c v l).2 ≤ Y + 1 / 3 := by
    intro v hv
    induction v, hv using Nat.le_induction with
    | base =>
      have h := aim_le G u1 u2.le
      exact fun _ => ⟨⟨(mB hj).2.2, rest⟩, by linarith, h.trans (by linarith)⟩
    | succ v hv ih =>
      intro h
      obtain ⟨⟨a1, a2⟩, a3, a4⟩ := ih (by omega)
      refine ⟨?_, stay_low G hj₀ (by omega) (by omega) a1 a3 a4⟩
      obtain ⟨m1, m2⟩ := mem v (mB hj).1
      rcases D.one v j with ⟨β, -, -, e4, e5⟩ | ⟨hl, -, e4, hT⟩
      · refine ⟨?_, by rw [e5]; exact a2⟩
        rw [e4]; show _ + β * (_ - _) = _; rw [a1, a2]; ring
      refine ⟨by rw [e4]; exact a1, by_contra fun hz => ?_⟩
      have hne : tgt r α c (v + 1) j ≠ plc r α c v j := fun h => hz (by rw [h]; exact a1)
      have hin := (P.inn v (by omega) (by omega)).all D
      have tm := P.team D (v := v) (by omega) (by omega)
      have off : ∃ β q, Leads (plc r α c v) β q ∧ (plc r α c v q).1 ≠ β := by
        by_contra h
        push Not at h
        exact P.first v (by omega) (by omega) (.inl ⟨j, ⟨m1, hl, hne⟩, h⟩)
      obtain ⟨β, p, Ξ, k, R, -, -⟩ := SevenLateSignals.gate_both tm n6 D.even (SevenLooseOver.no_wait (D.lead v) hin) (SevenLooseOver.no_home hin D.even D.n5) m1.foll hT hne off
      obtain rfl : β = b := own_unique R.lead.1 (D.lead v).1 (tm.onCol m1.foll) R.own m2
      obtain rfl := SevenSpan.lead_one D.n5 (D.cells v) R.lead (D.lead v)
      obtain ⟨m3, m4⟩ := mem v (mB hg).1
      have h1 := R.clear g m3.foll m4 (lt v)
      have h2 : (plc r α c v k₀).2 = Ξ ∨ (plc r α c v k₀).2 = rowOf w.1.col Ξ k₀ := by
        refine (R.other k₀ (D.inner v i₀).foll fun h => (mB hj).2.1 (by rw [← h]; exact ca)).resolve_right fun ⟨_, _, ρ, q', hq', ho, hρ, h⟩ => ?_
        obtain ⟨rfl, rfl⟩ := (D.third hq').resolve_left fun h => hρ h.1
        have hx : (plc r α c v q').1 = ρ := by rw [u3 v hv (by omega)]; exact home'
        exact SevenMixed.sig_off hq'.1 (tm.onCol (D.inner v i₀).foll) ho (D.inner v i₀).foll (rk_pos (mem_palette w.1.col k₀)) (rk_le _ _) ((congrArg Prod.fst h).symm.trans hx)
      rw [kv hv (by omega)] at h2
      rcases h2 with h2 | h2
      · rw [← h2] at h1
        exact low (mem t (mB hg).1).1 hv (by omega) h1
      · obtain ⟨σ, A, E, -, -, hD, hN', -, F'⟩ := sig_form R.lead.1 (tm.onCol m1.foll) R.own m1.foll R.k1 R.k2
        have p2 : (plc r α c v p).2 = Ξ - E := by have := R.point; rw [F' Ξ] at this; exact congrArg Prod.snd this
        have hD' : E ≤ 1 / 3 := by nlinarith [sq_nonneg A]
        unfold rowOf row at h2
        linarith
  exact (mB hj).2.1 ((SevenLastHomeJoin.one_hue (near j (mem t (mB hj).1).1) (near k₀ i₀) ((all t u2.le le_rfl).1.1.trans ky.symm)).trans ca)

/-- **With `Flat` the half of `l` has a follower of the colour `a` and one of another colour**, for every even `n ≥ 8`. -/
theorem flat_hues (P : Past r α c b b' l l' s₀ t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (home' : (plc r α c t l').1 = b') (inw : offs b' (tgt r α c t l').1 < 0)
    (near : ∀ j, Inner w.1.n (plc r α c t j).1 → |gap w.1.col (plc r α c t) X j| ≤ 1 / 4) (F : Flat r α c b' l' a t) :
    (∃ h, SevenLastHomeWide.Mem (plc r α c t) b h ∧ w.1.col h = a) ∧ ∃ q, SevenLastHomeWide.Mem (plc r α c t) b q ∧ w.1.col q ≠ a := by
  have D := O.duo
  have tm := P.team D P.le le_rfl
  constructor
  · by_contra hn
    push Not at hn
    have h2 := flat_two P O n8 hH hN hE home' inw near F
    rw [Finset.filter_true_of_mem fun f hf => hn f ⟨inner_of tm (mem_half.1 hf).1, (mem_half.1 hf).2⟩] at h2
    have := SevenLateSignals.half_three tm D.even n8 (D.lead t).1
    omega
  · by_contra hn
    push Not at hn
    obtain ⟨u, u1, u2, -, S⟩ := P.look D (by omega) home' inw
    obtain ⟨k, k', hk, hk', hc⟩ := S.two
    have all : ∀ {k}, Foll w.1.n (plc r α c u k).1 → w.1.col k = a := fun {k} hk => by
      have hk : Inner w.1.n (plc r α c t k).1 := D.inner t (inner_of (P.team D u1 u2.le) hk)
      rcases SevenLastHomeFew.own_or (SevenLastHomeWide.bases D.even (D.lead t).1 (D.lead' t).1 D.ne) (plc r α c t k).1 with ho | ho
      · exact hn k ⟨hk, ho⟩
      · exact (F k (mem_half.2 ⟨hk.foll, ho⟩)).1
    exact hc ((all hk).trans (all hk').symm)

/-- **So `Flat` with one colour in the half of `l` cannot occur**, for every even `n ≥ 8`. -/
theorem flat_mixed (P : Past r α c b b' l l' s₀ t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (home' : (plc r α c t l').1 = b') (inw : offs b' (tgt r α c t l').1 < 0)
    (near : ∀ j, Inner w.1.n (plc r α c t j).1 → |gap w.1.col (plc r α c t) X j| ≤ 1 / 4) (F : Flat r α c b' l' a t) : Mixed (plc r α c t) w.1.col b := by
  obtain ⟨⟨h, mh, ch⟩, q, mq, cq⟩ := flat_hues P O n8 hH hN hE home' inw near F
  exact ⟨h, q, mh, mq, fun h => cq (h.symm.trans ch)⟩

/-- **With `Flat` two free followers of the half of `l'` rest exactly on their rows**, if some follower of the half of `l` has the colour `a`.  Two followers of one height and one colour in the same half would call the same leader. -/
theorem flat_pair (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) (F : Flat r α c b' l' a t)
    (hue : ∃ h, SevenLastHomeWide.Mem (plc r α c t) b h ∧ w.1.col h = a) :
    ∃ g g', g ≠ g' ∧ (OnRow r α c b b' l l' X t g ∧ OnRow r α c b b' l l' X t g') ∧ (gap w.1.col (tgt r α c t) X g = 0 ∧ gap w.1.col (tgt r α c t) X g' = 0) ∧ w.1.col g = a ∧ w.1.col g' = a := by
  have tm := SevenLastMono.team_in D (t := t) (by rw [home, offs_base D.b0]) (by rw [home', offs_base D.b0'])
  have h3 := SevenLateSignals.half_three tm D.even n8 (D.lead' t).1
  have inn : ∀ {k}, k ∈ halfOf (plc r α c t) b' → Inner w.1.n (plc r α c t k).1 := fun hk => inner_of tm (mem_half.1 hk).1
  have eqg : ∀ {k k'}, k ∈ halfOf (plc r α c t) b' → k' ∈ halfOf (plc r α c t) b' → gap w.1.col (plc r α c t) X k = gap w.1.col (plc r α c t) X k' := fun {k k'} hk hk' => by
    obtain ⟨c1, y1, -⟩ := F k hk
    obtain ⟨c2, y2, -⟩ := F k' hk'
    unfold gap rowOf; rw [c1, c2, y1, y2]
  obtain ⟨K, hK, cK, call⟩ : ∃ K ⊆ halfOf (plc r α c t) b', 1 < K.card ∧ ∀ k ∈ K, gap w.1.col (plc r α c t) X k ≠ 0 → ∃ β p, Leads (plc r α c t) β p ∧ Towards (plc r α c t) β k (gap w.1.col (plc r α c t) X k) ∧
      ∀ k' ∈ K, |(plc r α c t k).1 - β| ≤ |(plc r α c t k').1 - β| := by
    rcases R with ⟨i, a', -, V⟩ | ⟨β, p, a', hp, -, -, hI⟩
    · refine ⟨(halfOf (plc r α c t) b').erase i, Finset.erase_subset _ _, by have := Finset.pred_card_le_card_erase (s := halfOf (plc r α c t) b') (a := i); omega, fun k hk h0 => ?_⟩
      obtain ⟨k1, k2⟩ := Finset.mem_erase.1 hk
      obtain ⟨β, p, hp, -, ht, H, -⟩ := (V.others k k1 (inn k2).foll).2 h0
      refine ⟨β, p, hp, ht, fun k' hk' => ?_⟩
      obtain ⟨k3, k4⟩ := Finset.mem_erase.1 hk'
      exact H k' k3 (inn k4).foll ((F k' k4).1.trans (F k k2).1.symm)
    · refine ⟨halfOf (plc r α c t) b', Finset.Subset.refl _, by omega, fun k hk h0 => ?_⟩
      have hl := lev_gap (col := w.1.col) (x := plc r α c t) (i := k) (Ξ := X)
      obtain ⟨β', q, hq, -, hcl, dir⟩ := SevenSeenInside.final_off hI (inn hk) (ne_of tm (inn hk).foll hp) fun h' => h0 (by linarith)
      refine ⟨β', q, hq, dir.imp (fun h => ⟨by linarith [h.1], h.2⟩) fun h => ⟨by linarith [h.1], h.2⟩, fun k' hk' => hcl k' (ne_of tm (inn hk').foll hp) (inn hk') ((F k' hk').1.trans (F k hk).1.symm)⟩
  have zero : ∀ k ∈ halfOf (plc r α c t) b', gap w.1.col (plc r α c t) X k = 0 := by
    obtain ⟨k, hk, k', hk', kk⟩ := Finset.one_lt_card.1 cK
    by_contra hn
    push Not at hn
    obtain ⟨k₁, hk₁, h0⟩ := hn
    have z := (eqg hk₁ (hK hk)).symm ▸ h0
    have e' := eqg (hK hk) (hK hk')
    obtain ⟨β, p, hp, t1, H1⟩ := call k hk (by rw [eqg (hK hk) hk₁]; exact h0)
    obtain ⟨β', p', hp', t2, H2⟩ := call k' hk' (by rw [eqg (hK hk') hk₁]; exact h0)
    rw [← e'] at t2
    have own : ∀ {k β p}, k ∈ halfOf (plc r α c t) b' → Leads (plc r α c t) β p → (Own β (plc r α c t k).1 → β = b') ∧ (¬ Own β (plc r α c t k).1 → β = b) := fun {k β p} hk hp =>
      ⟨fun h => own_unique hp.1 (D.lead' t).1 (tm.onCol (mem_half.1 hk).1) h (mem_half.1 hk).2, fun h => by
        rcases D.third hp with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact h1
        · exact absurd (h1 ▸ (mem_half.1 hk).2) h⟩
    have bb : β = β' := by
      rcases t1 with ⟨s1, o1⟩ | ⟨s1, o1⟩ <;> rcases t2 with ⟨s2, o2⟩ | ⟨s2, o2⟩
      · rw [(own (hK hk) hp).1 o1, (own (hK hk') hp').1 o2]
      · linarith
      · linarith
      · rw [(own (hK hk) hp).2 o1, (own (hK hk') hp').2 o2]
    subst bb
    exact kk (tm.foll_inj (inn (hK hk)).foll (inn (hK hk')).foll (dist_one D.even hp.1 (tm.onCol (inn (hK hk)).foll) (tm.onCol (inn (hK hk')).foll) (le_antisymm (H1 k' hk') (H2 k hk))))
  -- at most one of the half calls `l'`, and none calls `l`
  have one : ((halfOf (plc r α c t) b').filter (SevenLastHomeWide.Nearest (plc r α c t) w.1.col b' l')).card ≤ 1 := Finset.card_le_one.2 fun k hk k' hk' => by
    obtain ⟨k1, k2, k3⟩ := Finset.mem_filter.1 hk
    obtain ⟨k4, k5, k6⟩ := Finset.mem_filter.1 hk'
    exact tm.foll_inj (inn k1).foll (inn k4).foll (dist_one D.even (D.lead' t).1 (tm.onCol (inn k1).foll) (tm.onCol (inn k4).foll) (le_antisymm (k3 k' (inn k4) k5) (k6 k (inn k1) k2)))
  have h4 := Finset.le_card_sdiff ((halfOf (plc r α c t) b').filter (SevenLastHomeWide.Nearest (plc r α c t) w.1.col b' l')) (halfOf (plc r α c t) b')
  obtain ⟨g, hg, g', hg', gg⟩ := Finset.one_lt_card.1 (by omega : 1 < (halfOf (plc r α c t) b' \ (halfOf (plc r α c t) b').filter (SevenLastHomeWide.Nearest (plc r α c t) w.1.col b' l')).card)
  obtain ⟨h, mh, ch⟩ := hue
  have good : ∀ {k}, k ∈ halfOf (plc r α c t) b' \ (halfOf (plc r α c t) b').filter (SevenLastHomeWide.Nearest (plc r α c t) w.1.col b' l') →
      OnRow r α c b b' l l' X t k ∧ gap w.1.col (tgt r α c t) X k = 0 ∧ w.1.col k = a := fun {k} hk => by
    obtain ⟨k1, k2⟩ := Finset.mem_sdiff.1 hk
    obtain ⟨c1, y1, y2⟩ := F k k1
    have z := zero k k1
    refine ⟨⟨⟨inn k1, fun hn => ?_, fun hn => k2 (Finset.mem_filter.2 ⟨k1, hn⟩)⟩, z⟩, by unfold gap at z ⊢; rw [y2, ← y1]; exact z, c1⟩
    exact SevenLastHomeInside.closer tm D.even (D.lead' t).1 (D.lead t).1 D.ne.symm ⟨inn k1, (mem_half.1 k1).2⟩ mh (hn.2 h mh.1 (ch.trans (c1.symm.trans hn.1)))
  exact ⟨g, g', gg, ⟨(good hg).1, (good hg').1⟩, ⟨(good hg).2.1, (good hg').2.1⟩, (good hg).2.2, (good hg').2.2⟩

end half

/-! ## 3. A far target, and one follower of another colour near its row -/

/-- The three followers `g`, `g'`, `q`. -/
def Trio {n : ℕ} (g g' q k : Fin n) : Prop := (k = g ∨ k = g') ∨ k = q

section static

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b b' β ρ X d : ℝ} {l l' g g' i j k p q : Fin n} {a : Fin m} {z : ℝ × ℝ}

/-- **The places**, no leader outside: as `SevenLastHomeInLess.Dip`, but with three followers in the window only, `g`, `g'` and `q`, where `q` has another colour than `g` and than `g'`.  If `l'` is off its base column it is at `X - 5/6` or lower, and `q` is not in its half. -/
structure Haze (x : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (e : Fin n ≃ Fin n) (b b' : ℝ) (l l' g g' q : Fin n) (X d : ℝ) : Prop where
  tm : Team x col e
  even : ¬ Odd n
  lead : Leads x b l
  lead' : Leads x b' l'
  two : ∀ β p, Leads x β p → (β = b ∧ p = l) ∨ (β = b' ∧ p = l')
  inn : ∀ β p, Leads x β p → ¬ Outside β (x p).1
  small : d < 1 / 4
  gg : g ≠ g'
  free : ∀ k, k = g ∨ k = g' → Free x col b b' l l' k ∧ -d ≤ gap col x X k ∧ gap col x X k ≤ 0
  hue : ∀ k, k = g ∨ k = g' → col k ≠ col q
  win : Inner n (x q).1 ∧ Win col x X d q
  ceil : ∀ k, Inner n (x k).1 → (x k).2 ≤ X - 1 / 2
  home : (x l).1 = b
  side : (x l').1 = b' ∨ ((x l').2 ≤ X - 5 / 6 ∧ ¬ Own b' (x q).1)

namespace Haze

theorem wins (C : Haze x col e b b' l l' g g' q X d) (hk : Trio g g' q k) : Inner n (x k).1 ∧ Win col x X d k := by
  rcases hk with hk | rfl
  · obtain ⟨h, h1, h2⟩ := C.free k hk
    exact ⟨h.1, by linarith, by linarith⟩
  · exact C.win

/-- With `l'` on its base column these are the places of `Dip`. -/
theorem dip (C : Haze x col e b b' l l' g g' q X d) (h' : (x l').1 = b') : Dip x col e b b' l l' g g' (Trio g g' q) X d :=
  ⟨C.tm, C.even, C.lead, C.lead', C.two, C.inn, C.small, C.gg, C.free, fun _ hk => C.wins hk, ⟨g, q, .inl (.inl rfl), .inr rfl, C.hue g (.inl rfl)⟩, C.ceil, C.home, .inl h'⟩

theorem calm (C : Haze x col e b b' l l' g g' q X d) : ¬ ∃ H, HomeX x H :=
  no_home C.small (C.wins (.inl (.inl rfl))).1 C.win.1 (C.hue g (.inl rfl)) (C.wins (.inl (.inl rfl))).2 C.win.2

/-- A leader on its base column calls nobody. -/
theorem home_no (C : Haze x col e b b' l l' g g' q X d) (hp : Leads x β p) (h : (x p).1 = β) (hk : Foll n (x k).1) (ho : Own β (x k).1) {Ξ : ℝ} : x p ≠ signalFor col x β Ξ k := fun e' =>
  SevenMixed.sig_off hp.1 (C.tm.onCol hk) ho hk (rk_pos (mem_palette col k)) (rk_le _ _) ((congrArg Prod.fst e').symm.trans h)

/-- **One of `g`, `g'` is not `j`**. -/
theorem beside (C : Haze x col e b b' l l' g g' q X d) (j : Fin n) : ∃ v, (v = g ∨ v = g') ∧ v ≠ j := by
  by_cases h : g = j
  · exact ⟨g', .inr rfl, fun h' => C.gg (h.trans h'.symm)⟩
  · exact ⟨g, .inl rfl, h⟩

/-- **While `l'` is strictly inside, and low, no follower gets a new target**: `l'` calls in its own half only, so `q` and one of `g`, `g'` are not called, and would both be at the reading. -/
theorem still (C : Haze x col e b b' l l' g g' q X d) (n6 : 6 ≤ n) (hW : ¬ ∃ H, WaitX x H) (hj : Inner n (x j).1) (hT : Turn col x j ρ z) (off : (x l').1 ≠ b') : z = x j := by
  by_contra hz
  obtain ⟨low, hq'⟩ := C.side.resolve_left off
  obtain ⟨β, p, Ξ, k, R, -, -⟩ := SevenLateSignals.gate_both C.tm n6 C.even hW C.calm hj.foll hT hz ⟨b', l', C.lead', off⟩
  have hp : (x p).1 ≠ β := fun h => SevenMixed.sig_off R.lead.1 (C.tm.onCol hj.foll) R.own hj.foll R.k1 R.k2 ((congrArg Prod.fst R.point).symm.trans h)
  obtain ⟨rfl, rfl⟩ := (C.two β p R.lead).resolve_left fun ⟨h1, h2⟩ => hp (by rw [h1, h2]; exact C.home)
  obtain ⟨σ, A, D, -, -, hD, hN, -, F⟩ := sig_form R.lead.1 (C.tm.onCol hj.foll) R.own hj.foll R.k1 R.k2
  have p2 : (x p).2 = Ξ - D := by have := R.point; rw [F Ξ] at this; exact congrArg Prod.snd this
  have hD' : D ≤ 1 / 3 := by nlinarith [sq_nonneg A]
  obtain ⟨v, hv, vj⟩ := C.beside j
  have qj : q ≠ j := fun h => hq' (by rw [h]; exact R.own)
  have spot : ∀ k, k ≠ j → Trio g g' q k → (x k).2 = Ξ ∨ (x k).2 = rowOf col Ξ k := fun k h1 h2 =>
    (R.other k (C.wins h2).1.foll h1).resolve_right fun ⟨_, _, ρ, p, hp, ho, hne, h⟩ => by
      obtain ⟨rfl, rfl⟩ := (C.two ρ p hp).resolve_right fun h => hne h.1
      exact C.home_no hp C.home (C.wins h2).1.foll ho h
  exact clash C.small (C.hue v hv) (C.wins (.inl hv)).2 C.win.2 (by linarith) (spot v vj (.inl hv)) (spot q qj (.inr rfl))

/-- **A good view of a leader** finds `l'` on its base column. -/
theorem home_of_snd (C : Haze x col e b b' l l' g g' q X d) (hp : Leads x β p) (hS : Snd col x p) : (x l').1 = b' := by
  have sm := C.small
  by_contra off
  obtain ⟨low, hq'⟩ := C.side.resolve_left off
  obtain ⟨c, hcK, -, Ξ, hI | hF⟩ := hS
  · obtain ⟨S, -⟩ := SevenSeenService.serve_of C.tm hp hI
    obtain ⟨f', hf'⟩ := signal_once (col := col) C.tm C.lead'.1 (x l') Ξ
    obtain ⟨v, hv, vf⟩ := C.beside f'
    have spot : ∀ k, (k ≠ f' ∨ ¬ Own b' (x k).1) → Trio g g' q k → (x k).2 = Ξ ∨ (x k).2 = rowOf col Ξ k := fun k h1 h2 => by
      have hk := (C.wins h2).1.foll
      rcases (S.foll k hk).2 with ⟨-, h⟩ | ⟨-, -, -, ρ, p', hp', ho, h, -⟩
      · exact h
      · exfalso
        rcases C.two ρ p' hp' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact C.home_no hp' C.home hk ho h
        · exact h1.elim (fun h1 => h1 (hf' k hk ho h)) fun h1 => h1 ho
    obtain ⟨f, hf, ho, s, -, s0, s1, -, -, ex, -⟩ := S.lead b' l' C.lead'
    have h2 := (C.tm.way_facts (col := col) (Ξ := Ξ) C.lead'.1 hf ho s0 s1).2.2.2.1
    rw [← ex] at h2
    exact clash C.small (C.hue v hv) (C.wins (.inl hv)).2 C.win.2 (by linarith) (spot v (.inl vf) (.inl hv)) (spot q (.inr hq') (.inr rfl))
  · -- a final phase: one of `g`, `g'` is on its row, and `l'` is at most `1/3` under the reading
    have no : ∀ {f β p}, Free x col b b' l l' f → Leads x β p → ¬ SevenLastHomeWide.Nearest x col β p f := fun {f β p} hf hp => by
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
    obtain ⟨-, g1, g2⟩ := C.free f hf
    rw [SevenLastHomeFew.gap_shift (X := X)] at h0
    have m' : (x l', if l' = p then c else col l') ∈ seenBy col x p c := Finset.mem_image_of_mem _ (Finset.mem_univ l')
    rcases hF.2 b' C.lead'.1 _ m' C.lead'.2 with ⟨-, h, -⟩ | h | ⟨h, -⟩ | ⟨-, h | ⟨-, h, -⟩⟩
    · exact off h
    · exact off (congrArg Prod.fst h)
    · exact off h
    · have h : Ξ - 1 / 3 ≤ (x l').2 := SevenLastMono.service_high h
      linarith
    · exact off h

/-- With both leaders on their base columns and `i` in the band of a colour that is not its own the places are those of `Fog`. -/
theorem fog (C : Haze x col e b b' l l' g g' q X d) (h' : (x l').1 = b') (mem : a ∈ palette col) (ne : a ≠ col i) (hi : Inner n (x i).1) (hb : Band col X d a (x i).2) :
    Fog x col e b b' l l' g g' i a (Trio g g' q) X d :=
  ⟨C.tm, C.even, C.lead, C.lead', C.two, C.inn, C.small, C.gg, C.free, fun _ hk => C.wins hk, ⟨g, q, .inl (.inl rfl), .inr rfl, C.hue g (.inl rfl)⟩, mem, ne, hi, hb, .inl ⟨C.home, h'⟩⟩

end Haze

end static

section time

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g g' i j q : Fin w.1.n} {a : Fin w.1.m} {s t T N J : ℕ} {H X d : ℝ}

/-- **The state**, places and targets: `SevenLastHomeInLess.Falls` with the three followers `g`, `g'`, `q` in the window only (`pair`, `win`), `q` of another colour than the two (`hue`); `l` `Held`; `l'` `Held`, or `Sunk` and `q` not in its half (`side`). -/
structure Fades (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' g g' q : Fin w.1.n) (X d : ℝ) (t : ℕ) : Prop where
  small : d < 1 / 4
  gg : g ≠ g'
  hue : ∀ k, k = g ∨ k = g' → w.1.col k ≠ w.1.col q
  pair : ∀ k, k = g ∨ k = g' → Free (plc r α c t) w.1.col b b' l l' k ∧ (-d ≤ gap w.1.col (plc r α c t) X k ∧ gap w.1.col (plc r α c t) X k ≤ 0) ∧
    (-d ≤ gap w.1.col (tgt r α c t) X k ∧ gap w.1.col (tgt r α c t) X k ≤ 0)
  win : Inner w.1.n (plc r α c t q).1 ∧ Win w.1.col (plc r α c t) X d q ∧ Win w.1.col (tgt r α c t) X d q
  ceil : ∀ k, Inner w.1.n (plc r α c t k).1 → (plc r α c t k).2 ≤ X - 1 / 2 ∧ (tgt r α c t k).2 ≤ X - 1 / 2
  side : Held r α c b l t ∧ (Held r α c b' l' t ∨ (Sunk r α c X l' t ∧ ¬ Own b' (plc r α c t q).1))

/-- **The follower `i` is far**, place and target: more than `1/4 + d` below its row, or in the band of a colour that is not its own. -/
def Lost (r : SepERun (axesAt δ) program w.1 w.junk) (α c X d : ℝ) (i : Fin w.1.n) (t : ℕ) : Prop :=
  (gap w.1.col (plc r α c t) X i < -(1 / 4) - d ∧ gap w.1.col (tgt r α c t) X i < -(1 / 4) - d) ∨
    ∃ a ∈ palette w.1.col, a ≠ w.1.col i ∧ Band w.1.col X d a (plc r α c t i).2 ∧ Band w.1.col X d a (tgt r α c t i).2

namespace Fades

theorem calm (S : Fades r α c b b' l l' g g' q X d t) : ¬ ∃ H, HomeX (plc r α c t) H := by
  have sm := S.small
  obtain ⟨h, ⟨h1, h2⟩, -⟩ := S.pair g (.inl rfl)
  exact no_home S.small h.1 S.win.1 (S.hue g (.inl rfl)) ⟨by linarith, by linarith⟩ S.win.2.1

/-- While no leader is outside the places are those of `Haze`. -/
theorem haze (S : Fades r α c b b' l l' g g' q X d t) (D : Duo r α c e b b' l l') (z : offs b (plc r α c t l).1 ≤ 0) (z' : offs b' (plc r α c t l').1 ≤ 0) :
    Haze (plc r α c t) w.1.col e b b' l l' g g' q X d := by
  refine ⟨SevenLastMono.team_in D z z', D.even, D.lead t, D.lead' t, fun β p hp => D.third hp, fun β p hp => ?_, S.small, S.gg, fun k hk => ⟨(S.pair k hk).1, (S.pair k hk).2.1⟩,
    S.hue, ⟨S.win.1, S.win.2.1⟩, fun k hk => (S.ceil k hk).1, offs_inj D.b0 ((le_antisymm z S.side.1.1).trans (offs_base D.b0).symm), ?_⟩
  · rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [not_out D.b0 z, not_out D.b0' z']
  · exact S.side.2.imp (fun h => offs_inj D.b0' ((le_antisymm z' h.1).trans (offs_base D.b0').symm)) fun h => ⟨h.1.1, h.2⟩

/-- A follower that looks stays, or both leaders are on their base columns. -/
theorem turn (S : Fades r α c b b' l l' g g' q X d t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hj : Inner w.1.n (plc r α c t j).1) (hT : Turn w.1.col (plc r α c t) j (δ / α) (tgt r α c (t + 1) j)) :
    tgt r α c (t + 1) j = plc r α c t j ∨ ((plc r α c t l').1 = b' ∧ Haze (plc r α c t) w.1.col e b b' l l' g g' q X d) := by
  have D := O.duo
  rcases lt_or_ge 0 (offs b (plc r α c t l).1) with z | z
  · exact .inl (SevenLastInsideOld.out_still O ht hj hT (D.lead t) z)
  rcases lt_or_ge 0 (offs b' (plc r α c t l').1) with z' | z'
  · exact .inl (SevenLastInsideOld.out_still O ht hj hT (D.lead' t) z')
  have C := S.haze D z z'
  have n6 : 6 ≤ w.1.n := by
    have h5 := D.n5
    have : w.1.n ≠ 5 := fun h => D.even (by rw [h]; decide)
    omega
  by_cases h' : (plc r α c t l').1 = b'
  · exact .inr ⟨h', C⟩
  · exact .inl (C.still n6 (O.no_wait ht) hj hT h')

/-- A *Look* of `g` or `g'` keeps its height. -/
theorem rest (S : Fades r α c b b' l l' g g' q X d t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hj : j = g ∨ j = g') (hT : Turn w.1.col (plc r α c t) j (δ / α) (tgt r α c (t + 1) j)) :
    (tgt r α c (t + 1) j).2 = (plc r α c t j).2 := by
  obtain ⟨hf, ⟨h1, h2⟩, -⟩ := S.pair j hj
  rcases S.turn O ht hf.1 hT with h | ⟨h', C⟩
  · rw [h]
  · exact (((C.dip h').room h').foll hf.1 ⟨by linarith, by linarith⟩ hT).2 hf

/-- **The state lasts**, while the start is open. -/
theorem next (S : Fades r α c b b' l l' g g' q X d t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) : Fades r α c b b' l l' g g' q X d (t + 1) := by
  have D := O.duo
  have sm := S.small
  refine ⟨S.small, S.gg, S.hue, fun k hk => ?_, ?_, fun k hk => ?_, ?_⟩
  · obtain ⟨hf, h1, h2⟩ := S.pair k hk
    exact ⟨SevenLastHomeFar.free_same D (t + 1) hf, SevenLastHomeInRest.keep (y := rowOf w.1.col X k) D h1 h2 fun hT => by rw [S.rest O ht hk hT]; exact h1⟩
  · obtain ⟨hj, h1, h2⟩ := S.win
    refine ⟨D.inner (t + 1) hj, SevenLastHomeInRest.keep (y := rowOf w.1.col X q) D h1 h2 fun hT => ?_⟩
    rcases S.turn O ht hj hT with h | ⟨h', C⟩
    · rw [h]; exact h1
    · have h3 := (((C.dip h').room h').foll hj h1 hT).1
      have h4 : (tgt r α c (t + 1) q).2 - rowOf w.1.col X q = gap w.1.col (plc r α c t) X q + ((tgt r α c (t + 1) q).2 - (plc r α c t q).2) := by unfold gap; ring
      rw [h4]; exact h3
  · have hk := D.inner t hk
    obtain ⟨h1, h2⟩ := S.ceil k hk
    rcases D.one t k with ⟨β, b0, b1, e1, e2⟩ | ⟨-, -, e1, hT⟩
    · rw [e1, e2]
      refine ⟨?_, h2⟩
      show _ + β * (_ - _) ≤ _
      nlinarith [mul_nonneg b0 (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h1)]
    · rw [e1]
      refine ⟨h1, ?_⟩
      rcases S.turn O ht hk hT with h | ⟨h', C⟩
      · rw [h]; exact h1
      rcases SevenLastFalls.look_read C.tm C.even hk.foll hT ((C.dip h').room h').homes with h | ⟨a, Z, V, β, u, b0, b1, ez, hs, -⟩
      · rw [h]; exact h1
      obtain ⟨g₀, hg, gk⟩ := C.beside k
      obtain ⟨mg, -, g2⟩ := C.free g₀ hg
      have v1 := (abs_le.1 (V.others g₀ gk mg.1.foll).1).1
      rw [SevenLastHomeFew.gap_shift (X := X)] at v1
      have ra : (1 : ℝ) ≤ rk (palette w.1.col) a := by exact_mod_cast rk_pos V.mem
      have h3 : row Z (rk (palette w.1.col) a) + u ≤ X - 1 / 2 := by unfold row; linarith [(abs_le.1 hs).2]
      rw [ez]
      nlinarith [mul_nonneg b0 (sub_nonneg.2 h3), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h1)]
  · have good : ∀ {β p}, Leads (plc r α c t) β p → r.Looks t p → Snd w.1.col (plc r α c t) p → (tgt r α c (t + 1) p).1 = β ∧ (plc r α c t l).1 = b ∧ (plc r α c t l').1 = b' := fun {β p} hp hl hS => by
      obtain ⟨z, z'⟩ := in_of_snd D hS
      have C := S.haze D z z'
      have h' := C.home_of_snd hp hS
      exact ⟨(C.dip h').look hp (D.look hl).2.2 (O.no_wait ht) hS, C.home, h'⟩
    have h1 := lead_step (X := X) D.symm S.calm fun hl hS => ⟨(good (D.lead t) hl hS).2.1, (good (D.lead t) hl hS).1⟩
    have h2 := lead_step (X := X) D S.calm fun hl hS => ⟨(good (D.lead' t) hl hS).2.2, (good (D.lead' t) hl hS).1⟩
    obtain ⟨k1, k2⟩ := S.side
    refine ⟨h1.1 k1, k2.elim (fun h => .inl (h2.1 h)) fun ⟨h, hB⟩ => (h2.2 h).imp id fun h => ⟨h, ?_⟩⟩
    rw [D.column (t + 1) S.win.1, ← D.column t S.win.1]; exact hB

/-- **A far follower stays far.** -/
theorem lost (S : Fades r α c b b' l l' g g' q X d t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hi : Inner w.1.n (plc r α c t i).1) (h : Lost r α c X d i t) : Lost r α c X d i (t + 1) := by
  have D := O.duo
  rcases h with ⟨h1, h2⟩ | ⟨a, mem, ne, h1, h2⟩
  · rcases D.one t i with ⟨β, b0, b1, e1, e2⟩ | ⟨-, -, e1, hT⟩
    · left
      unfold gap at h1 h2 ⊢
      rw [e1, e2]
      refine ⟨?_, h2⟩
      have := SevenLastBadInside.mix_lt b0 b1 (sub_lt_iff_lt_add.1 h1) (sub_lt_iff_lt_add.1 h2)
      show _ + β * (_ - _) - _ < _
      linarith
    have stay : tgt r α c (t + 1) i = plc r α c t i → Lost r α c X d i (t + 1) := fun h => by
      left; unfold gap at h1 ⊢; rw [e1, h]; exact ⟨h1, h1⟩
    rcases S.turn O ht hi hT with h | ⟨h', C⟩
    · exact stay h
    have C' := C.dip h'
    rcases SevenLastFalls.look_read C.tm C.even hi.foll hT (C'.room h').homes with h | ⟨a, Z, V, β, u, b0, b1, ez, hs, -⟩
    · exact stay h
    obtain ⟨ne, hb⟩ := C'.stray hi h1 V
    exact .inr ⟨a, V.mem, ne, by rw [e1]; exact hb, (C.fog h' V.mem ne hi hb).astray C.home h' hT⟩
  · refine .inr ⟨a, mem, ne, SevenLastHomeInRest.keep (y := row X (rk (palette w.1.col) a)) D h1 h2 fun hT => ?_⟩
    rcases S.turn O ht hi hT with h | ⟨h', C⟩
    · rw [h]; exact h1
    · exact (C.fog h' mem ne hi h1).astray C.home h' hT

/-- **With a far follower no leader has a good view.** -/
theorem blind (S : Fades r α c b b' l l' g g' q X d t) (D : Duo r α c e b b' l l') (hi : Inner w.1.n (plc r α c t i).1) (h : Lost r α c X d i t) : ¬ Snd w.1.col (plc r α c t) l' := fun hS => by
  obtain ⟨z, z'⟩ := in_of_snd D hS
  have C := S.haze D z z'
  have h' := C.home_of_snd (D.lead' t) hS
  rcases h with ⟨h1, -⟩ | ⟨a, mem, ne, h1, -⟩
  · linarith [((C.dip h').view (D.lead' t) hS).2.2 i hi]
  · exact (C.fog h' mem ne hi h1).blind (D.lead' t) hS

end Fades

/-- **The start is over in time from `Fades`, if some follower has its target more than `1/4 + d` below its row**, a statement on the state at `t` only, whatever the scheduler does after `t`; even `n`, any colours. -/
theorem over_of_fades (D : Duo r α c e b b' l l') (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (S : Fades r α c b b' l l' g g' q X d t) (hi : Inner w.1.n (plc r α c t i).1) (far : gap w.1.col (tgt r α c t) X i < -(1 / 4) - d) (hE : r.EpochsBetween (strayEpochs J N) t T) : ∃ v ≤ T, Over r α c v := by
  by_contra hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  obtain ⟨t₁, ⟨t₁', E₁, h1⟩, hE⟩ := epochs_add 1 hE
  have h1 : t₁' ≤ t₁ := h1
  have h3 := epochs_le hE
  have all : ∀ τ, t ≤ τ → τ ≤ T → Fades r α c b b' l l' g g' q X d τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => S
    | succ τ hτ ih => exact fun h => (ih (by omega)).next O (by omega)
  obtain ⟨u, q1, q2, -, q3, q4⟩ := SevenLooseCut.next_look D E₁ g
  have rest : ∀ τ, u ≤ τ → τ ≤ T → (plc r α c τ g).2 = (plc r α c u g).2 ∧ (tgt r α c τ g).2 = (plc r α c u g).2 := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨rfl, by rw [q4, q3]⟩
    | succ τ hτ ih =>
      intro h
      obtain ⟨i1, i2⟩ := ih (by omega)
      rcases D.one τ g with ⟨γ, -, -, e1, e2⟩ | ⟨-, -, e1, hT⟩
      · refine ⟨?_, by rw [e2]; exact i2⟩
        rw [e1]; show _ + γ * (_ - _) = _; rw [i1, i2]; ring
      · exact ⟨by rw [e1]; exact i1, ((all τ (by omega) (by omega)).rest O (by omega) (.inl rfl) hT).trans i1⟩
  -- the far follower arrives
  obtain ⟨v, v1, v2, -, v3, v4⟩ := SevenLooseCut.next_look D E₁ i
  have low : ∀ τ, v ≤ τ → τ ≤ T → Lost r α c X d i τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => intro _; left; unfold gap at far ⊢; rw [v3, v4]; exact ⟨far, far⟩
    | succ τ hτ ih => exact fun h => (all τ (by omega) (by omega)).lost O (by omega) (D.inner τ hi) (ih (by omega))
  exact SevenLastHomeAlone.blind_over (g := g) (y := (plc r α c u g).2) (v := t₁) O hH hN hJ (D.inner 0 (S.pair g (.inl rfl)).1.1) (fun τ a1 a2 => (all τ (by omega) a2).calm)
    (fun τ a1 a2 _ => (all τ (by omega) a2).blind D (D.inner τ hi) (low τ (by omega) a2)) (fun τ a1 a2 => rest τ (by omega) a2) hE

/-! ## 4. `Flat`: over in time, or every follower of another colour has a far target -/

/-- **No far target**: `SevenLastHomeInLess.over_of_deep` with two given free followers exactly on their rows, places and targets, in place of `¬ FarAims`.  Targets exactly `1/4` below their rows are allowed, however many. -/
theorem over_of_level (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b')
    (near : ∀ i, Inner w.1.n (plc r α c t i).1 → |gap w.1.col (plc r α c t) X i| ≤ 1 / 4 ∧ |gap w.1.col (tgt r α c t) X i| ≤ 1 / 4) (gg : g ≠ g')
    (hg : OnRow r α c b b' l l' X t g) (hg' : OnRow r α c b b' l l' X t g') (h1 : gap w.1.col (tgt r α c t) X g = 0) (h2 : gap w.1.col (tgt r α c t) X g' = 0)
    (mix : Mixed (plc r α c t) w.1.col b) (aim : 0 ≤ offs b (tgt r α c t l).1) (deep : (plc r α c t l').2 ≤ X - 1 ∧ (tgt r α c t l').2 ≤ X - 1)
    (hE : r.EpochsBetween (flatEpochs J N (SevenStartEnds.size δ w.1)) t T) : ∃ v ≤ T, Over r α c v := by
  by_cases hue : ∃ f, Inner w.1.n (plc r α c t f).1 ∧ w.1.col f = w.1.col l
  · refine SevenLastHomeStrip.over_of_under (g := g) (g' := g') (X := X) (d := 0) (ε := 0) D n8 hF hH hN hJ
      ⟨by norm_num, near, hg.1, hg'.1, gg, by rw [hg.2]; norm_num, by rw [hg'.2]; norm_num, by rw [h1]; norm_num, by rw [h2]; norm_num, hue, mix, home, aim,
        ⟨by linarith [deep.1], by linarith [deep.2]⟩, fun h => ?_⟩ (epochs_fewer hE (by unfold flatEpochs; omega))
    rw [home', offs_base D.b0'] at h; exact absurd h (lt_irrefl _)
  · push Not at hue
    refine SevenLastHomeInLess.over_of_away (g := g) (g' := g') (X := X) (d := 0) (M := row X (palette w.1.col).card + 1 / 2) D n8 hF hH hN hJ
      ⟨SevenLastHomeAlone.alone_of D hue, by norm_num, gg, fun i hi => ?_, fun τ => (same D t τ).mixed mix, fun i _ => ?_⟩
      ⟨near, fun i hi => ?_, ⟨by rw [home, offs_base D.b0], aim⟩, deep⟩ (epochs_fewer hE (by unfold flatEpochs; omega))
    · rcases hi with rfl | rfl
      exacts [D.inner 0 hg.1.1, D.inner 0 hg'.1.1]
    · have : row X (palette w.1.col).card ≤ rowOf w.1.col X i := SevenLastHomeWide.row_le _
      linarith
    · rcases hi with rfl | rfl
      · rw [hg.2, h1]; norm_num
      · rw [hg'.2, h2]; norm_num

/-- **The half of `l` in the case that is left of `Flat`**: one or two of its followers have another colour than `a`, at least one has the colour `a`, and every follower of another colour, all of them in this half, has its target more than `1/4` below its row. -/
structure Few (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (a : Fin w.1.m) (X : ℝ) (t : ℕ) : Prop where
  two : ((halfOf (plc r α c t) b).filter fun f => w.1.col f ≠ a).card ≤ 2
  one : ∃ h, SevenLastHomeWide.Mem (plc r α c t) b h ∧ w.1.col h = a
  other : ∃ q, SevenLastHomeWide.Mem (plc r α c t) b q ∧ w.1.col q ≠ a
  far : ∀ q, Inner w.1.n (plc r α c t q).1 → w.1.col q ≠ a → Own b (plc r α c t q).1 ∧ gap w.1.col (tgt r α c t) X q < -(1 / 4)

/-- `Few` implies `FarAims` and `Lean`. -/
theorem Few.lean (h : Few r α c b a X t) : FarAims r α c X t ∧ Lean r α c X t := by
  obtain ⟨q, m, hq⟩ := h.other
  have key : ∀ v, Sturdy r α c X t v → w.1.col v = a := fun v hv => by_contra fun hc => by linarith [(h.far v hv.1 hc).2, (abs_le.1 hv.2.2).1]
  exact ⟨.inl ⟨q, m.1, (h.far q m.1 hq).2⟩, q, fun v v' _ _ h1 h2 => (key v h1).trans (key v' h2).symm⟩

/-- **`Flat`, no foreign colour**, at the first last step, even `n ≥ 8`, the target of `l` not strictly inside: over in time, or `Few`. -/
theorem over_or_few (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (crestEpochs J N (SevenStartEnds.size δ w.1)) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) (own : ¬ Foreign r α c X t) (inw : offs b' (tgt r α c t l').1 < 0) (down : (tgt r α c t l').2 ≤ (plc r α c t l').2)
    (aim : 0 ≤ offs b (tgt r α c t l).1) (F : Flat r α c b' l' a t) : (∃ v ≤ T, Over r α c v) ∨ Few r α c b a X t := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  have E1 : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T := epochs_fewer hE (by unfold crestEpochs restEpochs SevenLastHomeJoin.homeEpochs; omega)
  have E2 : r.EpochsBetween (flatEpochs J N (SevenStartEnds.size δ w.1)) t T := epochs_fewer hE (by unfold crestEpochs; omega)
  obtain ⟨sink, -⟩ := SevenLastHomeJoin.at_step O (by omega) hH hN K st first (epochs_fewer hE (by unfold crestEpochs restEpochs SevenLastHomeRest.leaveEpochs; omega))
  have near : ∀ j, Inner w.1.n (plc r α c t j).1 → |gap w.1.col (plc r α c t) X j| ≤ 1 / 4 :=
    (SevenLastHomeStrip.near_of_reads D home home' R).resolve_right fun ⟨i, a, h1, h2, h3, h4, _⟩ => own ⟨i, a, h1, h2, h3, h4⟩
  obtain ⟨s₀, P⟩ := Past.of O hH hN K st first E1
  have tm := P.team D P.le le_rfl
  obtain ⟨one, other⟩ := flat_hues P O n8 hH hN E1 home' inw near F
  obtain ⟨g, g', gg, ⟨hg, hg'⟩, ⟨g0, g0'⟩, cg, cg'⟩ := flat_pair D n8 home home' R F one
  have low := SevenLastHomeInLess.flat_low D n8 home home' near F
  have half : ∀ q, Inner w.1.n (plc r α c t q).1 → w.1.col q ≠ a → Own b (plc r α c t q).1 ∧ ¬ Own b' (plc r α c t q).1 := fun q hq hc => by
    have h : ¬ Own b' (plc r α c t q).1 := fun h => hc (F q (mem_half.2 ⟨hq.foll, h⟩)).1
    exact ⟨(SevenLastHomeFew.own_or (SevenLastHomeWide.bases D.even (D.lead t).1 (D.lead' t).1 D.ne) (plc r α c t q).1).resolve_right h, h⟩
  have up : ∀ j, Inner w.1.n (plc r α c t j).1 → gap w.1.col (tgt r α c t) X j ≤ 1 / 4 := fun j hj => by
    have h1 := (abs_le.1 (near j hj)).2
    have h2 := sink j hj
    unfold gap at h1 ⊢; linarith
  by_cases hq : ∃ q, Inner w.1.n (plc r α c t q).1 ∧ w.1.col q ≠ a ∧ -(1 / 4) ≤ gap w.1.col (tgt r α c t) X q
  swap
  · push Not at hq
    exact .inr ⟨flat_two P O n8 hH hN E1 home' inw near F, one, other, fun q h1 h2 => ⟨(half q h1 h2).1, hq q h1 h2⟩⟩
  left
  by_cases far : ∃ i, Inner w.1.n (plc r α c t i).1 ∧ gap w.1.col (tgt r α c t) X i < -(1 / 4)
  · obtain ⟨q, iq, cq, tq⟩ := hq
    obtain ⟨i, hi, far⟩ := far
    have ceil : ∀ j, Inner w.1.n (plc r α c t j).1 → (plc r α c t j).2 ≤ X - 1 / 2 := fun j hj => by
      have h1 := height w.1.col (plc r α c t) X j
      have h2 : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col j) := by exact_mod_cast rk_pos (mem_palette w.1.col j)
      linarith [(abs_le.1 (near j hj)).2]
    obtain ⟨n1, n2⟩ := abs_le.1 (near q iq)
    refine over_of_fades (g := g) (g' := g') (q := q) (i := i) (X := X) (d := 0) D hF hH hN hJ
      ⟨by norm_num, gg, fun k hk => ?_, fun k hk => ?_, ⟨iq, ⟨by linarith, n2⟩, ⟨by linarith, up q iq⟩⟩, fun k hk => ⟨ceil k hk, (sink k hk).trans (ceil k hk)⟩,
        ⟨by rw [home, offs_base D.b0], aim⟩, .inr ⟨⟨by linarith, by linarith⟩, (half q iq cq).2⟩⟩ hi (by linarith) (epochs_fewer E2 (by unfold flatEpochs fallEpochs; omega))
    · rcases hk with rfl | rfl
      exacts [fun h => cq (h.symm.trans cg), fun h => cq (h.symm.trans cg')]
    · rcases hk with rfl | rfl
      · rw [hg.2, g0]; exact ⟨hg.1, by norm_num, by norm_num⟩
      · rw [hg'.2, g0']; exact ⟨hg'.1, by norm_num, by norm_num⟩
  · push Not at far
    obtain ⟨h, mh, ch⟩ := one
    obtain ⟨q, mq, cq⟩ := other
    exact over_of_level D n8 hF hH hN hJ home home' (fun i hi => ⟨near i hi, abs_le.2 ⟨far i hi, up i hi⟩⟩) gg hg hg' g0 g0' ⟨h, q, mh, mq, fun h => cq (h.symm.trans ch)⟩ aim ⟨by linarith, by linarith⟩ E2

/-! ## 5. The smaller residual -/

/-- **What is left with the target of `l'` strictly inside**: `InFlat`, and one of three.  A foreign colour is read, as in `InFlat`.  Or none is read, `n = 8` and `Crest`, as in `InFlat`.  Or none is read, `Flat`, the target of `l` not strictly inside, and `Few`. -/
structure InFew (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop where
  old : InFlat r α c b b' l l' X t
  why : (Foreign r α c X t ∧ Kept r α c b b' l l' X t ∧ (w.1.n = 8 ∨ (∃ a, Flat r α c b' l' a t) ∨ ForeignIn r α c b' X t)) ∨
    (¬ Foreign r α c X t ∧ w.1.n = 8 ∧ Crest r α c b' l' X t ∧ (FarAims r α c X t ∨ ¬ Mixed (plc r α c t) w.1.col b ∨ HighAim r α c b l X t ∨ TooHigh r α c l l' X t)) ∨
    (¬ Foreign r α c X t ∧ 0 ≤ offs b (tgt r α c t l).1 ∧ ∃ a, Flat r α c b' l' a t ∧ Few r α c b a X t)

/-- `InFlat` at the first last step: over in time or `InFew`. -/
theorem over_or_inFew (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (crestEpochs J N (SevenStartEnds.size δ w.1)) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) (h : InFlat r α c b b' l l' X t) : (∃ v ≤ T, Over r α c v) ∨ InFew r α c b b' l l' X t := by
  have k := h.old.old.old.old
  rcases h.why with h1 | h1 | ⟨own, ⟨a, F⟩, aim, -⟩
  · exact .inr ⟨h, .inl h1⟩
  · exact .inr ⟨h, .inr (.inl h1)⟩
  · exact (over_or_few D n8 hF hH hN hJ K st first hE home home' R own k.inw k.down.le aim F).imp id fun f => ⟨h, .inr (.inr ⟨own, aim, a, F, f⟩)⟩

/-- **The residual of this file**, for the leader `l'` whose target is off its base column. -/
def HomeFew (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (OutRest r α c b b' l l' X t ∨ InFew r α c b b' l l' X t)

/-- It is part of `HomeFlat`. -/
theorem HomeFew.flat (h : HomeFew r α c b b' l l' t) : HomeFlat r α c b b' l l' t := by
  obtain ⟨X, R, h | h⟩ := h
  exacts [⟨X, R, .inl h⟩, ⟨X, R, .inr h.old⟩]

/-- **Case B with both leaders home, the residual with `InFew` for `InFlat`.** -/
theorem over_or_homeFew (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (crestEpochs J N (SevenStartEnds.size δ w.1)) t T) : (∃ v ≤ T, Over r α c v) ∨ HomeFew r α c b b' l l' t ∨ HomeFew r α c b' b l' l t := by
  have K' := SevenLastHomeInside.rooted_symm K
  rcases SevenLastHomeInCrest.over_or_homeFlat D n8 hF hH hN hJ K st first St home home' off hE with h | ⟨X, R, h | h⟩ | ⟨X, R, h | h⟩
  · exact .inl h
  · exact .inr (.inl ⟨X, R, .inl h⟩)
  · exact (over_or_inFew D n8 hF hH hN hJ K st first hE home home' R h).imp id fun h => .inl ⟨X, R, .inr h⟩
  · exact .inr (.inr ⟨X, R, .inl h⟩)
  · exact (over_or_inFew D.symm n8 hF hH.symm hN hJ K' st first hE home' home R h).imp id fun h => .inr ⟨X, R, .inr h⟩

end time

end SevenLastHomeInFlat

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
