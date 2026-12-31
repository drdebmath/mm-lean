module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutServed

@[expose] public section

/-!
# Even teams, `n ≥ 8`, case B with both leaders home, the target of `l'` outside: `Swing` is closed, and `GoodOld` comes within five epochs

Hub task 7889, after 7876 (`SevenLastHomeOutServed.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the
printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result**: item (1) of the task, `Swing`, is no residual any more; item (2), `GoodOld`, is reduced to `SoonOld`, which is not closed.

The words of `SevenLastHomeOutMeets.lean` and `SevenLastHomeOutServed.lean` are used.  A **homecoming** (`HomeX`) on `H` has all followers on `H` and each leader on its *home line*, not both at their *ends* `(b, H)`, `(b', H)`.  *Beneath* the home line: not inside and not
above it; *Below*: `Beneath`, and strictly under the line or more than `2/5` outside.  An *old target* is one from a look before the present state.  A *good view* (`Snd`) is a view of a service or of a final phase.  `Firm`: the followers at rest on `H` show two colours to
every robot; `Split`: a half holds `H` with two colours; `HalfHolds`: a half holds `H`, with any colours.  `GoodOld`: a leader looks and reads a service on `H` while some robot has an old target; `Swing`: a homecoming on `H` while some follower has a target off `H`, at most `1/4` away.

## Results

1. **`firm_soon`**: both leaders are `Beneath` their home lines, place and target, and `Firm` holds at `s`.  Then the start is over in time, or **`SoonOld`** comes at some `σ`: `GoodOld`, and
   * fewer than five epochs have passed since `s`, and `σ` is the first time from `s` on that a leader has a good view;
   * the target of each leader is its end, where it is, or it is `Below` the home line and then the half of this leader does not hold `H` with two colours.
2. **`swing_soon`**, item (1): after `Swing` the start is over in time, or `SoonOld` comes.  So `Swing` is left out of the residual.
3. **`Guard.dark_ends`**: under the same hypotheses a run in which no leader ever has a good view is over in time, whatever homecomings it has.
4. **`Guard.late`**: under the same hypotheses the first good view does not come after five epochs or more, else the start is over in time.
5. **The residual** (`over_or_homeSoon` for case B with both leaders home): `HomeServed` with `SoonOld` in place of "`GoodOld` or `Swing`".  Each new residual is contained in the old one.

## Why

* **Who can still move** (`Guard.sort`).  While no leader has a good view, a follower that sees two colours by `H` without itself stays whenever it looks, so it rests after one epoch.  Only the follower `q` of a half that holds `H` with the followers `g`, `k` of another colour
  may not see them; and if a further follower on `H` has another colour than `g`, then `q` rests after the second epoch.
* **What `q` reads** (`q_look`).  It takes the colour of `g` for its own, and it goes towards `H`; or it goes to a place beside `H`, and then it is the closest follower to a base, and some leader has the colour of `g`.
* **`q` with its target off `H`** at a homecoming (`dark_one`, `single_home`): its last look was of the second sort.  If both leaders come to their base columns, either both rested, and `SevenLastHomeOutBack.lone_ends` ends the start; or the leader of the other half went
  down, and `SevenLastHomeOutServed.sunk_of` says that the leaders are `Apart`, against the colour of `g`.  If they never are there at one time, `q` reads nothing more, it stays off `H`, and `SevenLastHomeAlone.blind_over` ends the start.
* **A late good view with an old target of a leader** (`Calm.no_old`).  At its last look before, the leader was at its end.  If the followers were where they are at `σ`, it saw a service, or a homecoming, and no old target `Below` comes from either.  If some follower was off `H`,
  the leader had such a view one look earlier too, and had left its end.

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`).  *Eight* is `n8 : 8 ≤ n`.  *Low* is `hB : Low` (at the start no leader
is more than `B` over a robot), `hN`, `hJ` (lower bounds for `N`, `J`); *Bounds* is Low and `hF : IsFrame`.  *Rooted* is `K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from `s` on before `t`).  *Home* is `home`, `home'` (both leaders exactly on their base
columns at `t`).  *Under both* is `p`, `z`, `p'`, `z'` (places and targets of both leaders are `Beneath` at `s`), as one structure `Both`.  *Guard* is `G : Guard … T K`, `K0 : K s`, `B0 : Both` at `s`.  *Dark* is `dk : Dark r α c s v`: no leader has a good view from `s` on before `v`.
*Three* is `C : Pick r α c b' g k q` and `F : Holds`: `g`, `k`, `q` of the half of `l'` hold `H`, and `q` has a colour of its own.  *Good at σ* is `hp`, `hS` (a leader has a good view), `en`, `en'` (both leaders at their ends).  `hE` gives the number of epochs in the last column;
`E`, `E₁`, …, `E₅` are single epochs one after another.  "Contradiction" means: over in time, as the run is open.

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_or_homeSoon`** | Duo, Eight, Bounds, Rooted, `St : LastStep` at `t`, Home, `off` (the target of a leader is off its base column), `hE` | PROVED: over in time, or `HomeSoon` for one of the two leaders; `wholeEpochs` |
| `outSoon_of`; `follSoon_of` | Open, Eight, Low, `h : OutServed`, or `h : FollServed`, up to `T₁`, `hE` from `T₁` on | PROVED: `OutSoon`; `FollSoon`; `joinEpochs` |
| `meetsSoon_of` | Open, Eight, Low, `hH : HomeX` at `s`, `h : Meets`, `hE` from `τ` on | PROVED: `MeetsSoon`; `joinEpochs` |
| `endSoon_of` | Open, Eight, Low, `h : EndLeft` at `τ`, `hE` | PROVED: `EndSoon`; `closeEpochs` |
| `HomeSoon.homeServed`; `OutSoon.outServed`; `FollSoon.follServed`; `MeetsSoon.meetsServed`; `EndSoon.endServed` | `h`, the smaller residual | PROVED: the residual of 7876 |
| **`firm_soon`** | Open, Eight, Low, `F : Firm` at `s`, Under both, `hE` | PROVED: `SoonOld`; `soonEpochs` |
| **`swing_soon`** | `h : Swing` at `t`, Open, Eight, Low, `hE` from `t` on | PROVED: `SoonOld` after `t`; `soonEpochs` |
| **`Guard.dark_ends`** | Guard, Open, Eight, Low, Dark up to `T`, `hE` | PROVED: contradiction; `darkEpochs` |
| **`Guard.late`** | Guard, Open, Eight, Low, Dark before `σ`, `hE₀` (five epochs from `s` to `σ`), Good at `σ`, `rows` (each follower is on `H` or on its own row under `H`), `hE` from `σ` on | PROVED: contradiction; `shutEpochs` |
| `late_one` | Open, Eight, Low, `P : Both`, Dark, Three (all from `u₁` to `σ`), `rest`, `one` (the other followers rest, and those on `H` have the colour of `g`), `E₂`, …, `E₅`, `h5` (these epochs end before `σ`), Good at `σ`, `rows`, `hE` | PROVED: contradiction; `shutEpochs` |
| `dark_one` | Open, Eight, Low, `P : Both`, Dark, Three, `rest`, `one` as before, from `u₁` to `T`, `E₂`, `ut : u₂ ≤ t`, `hH : HomeX` at `t`, `old` (the target of `q` is off `H`), `hE₁`, `hE` | PROVED: contradiction; `1 + (J + (N + 2 + 1) + 1)` and `shutEpochs` |
| `single_home` | Open, Eight, Low, `S : Single`, Three, `P : Both`, Dark from `t` to `T₁`, `hH : HomeX` at `t`, `nb` (`q` is next to a base), `old`, `hE₁`, `hE` | PROVED: contradiction; as before |
| `Single.ends` | `S : Single`, Open, Eight, Low, Three, `nb`, `qH` (`q` is on `H`), `old`, `P : Both`, `h`, `h'` (both leaders at their ends), `hE` | PROVED: contradiction; `shutEpochs` |
| `Single.low` | `S : Single`, Open, Eight, Low, `hg : Fo g`, `oq` (`q` is in the half of `l'`), `h' : AtEnd` for `l'`, `h : Sinks` for `l`, `hE` | PROVED: contradiction; `goneEpochs + keptEpochs` |
| `Single.half` | `S : Single`, Duo, Eight, `oq` | PROVED: the other half holds `H` |
| `Calm.ends` | `h : Calm` from `u` to `σ`, Open, Low, `hE`, `E₃`, `E₄`, `E₅`, `h5`, `M : Mark`, Good at `σ`, `rest` (all followers rest at `σ`) | PROVED: contradiction; `goneEpochs` |
| `Calm.no_old` | `h : Calm`, Open, Low, `hE`, `E₃`, `E₄`, `E₅`, `h5`, `hS` (every robot has a good view at `σ`), `en`, `en'`, `z` (the target of `l'` is `Below`) | PROVED: contradiction; `goneEpochs` |
| `Calm.kinds`; `Calm.lo`; `Calm.out`; `Calm.on` | `h : Calm`, Open, Low, `hE`, one epoch `E`; `h : Calm`, Open, `σT`, `a`, `h0` (`Below`, place and target, at `t`); `h : Calm`, Open, Low, `hE`, `a`, `h0` (at rest outside at `t`), `hv`, `off` (not all followers on `H` before `v`); `h : Calm`, `a`, `ht` | PROVED: one of the four kinds from the end of `E` on; these states last |
| `kind_look` | Open, Low, `hl : Looks`, `P : Beneath` (place of `l'`), `hg`, `gH`, `gH'` (a follower rests on `H` at `t` and `t + 1`), `hS` (no good view), `hE` | PROVED: one of the four kinds; `goneEpochs` |
| `past_half` | Open, Low, `S : HalfHolds` for the half of `l'`, `p : Beneath` (its place), `z : Past` (its target), `hE` | PROVED: contradiction; `1 + goneEpochs` |
| `snd_any` | Duo, `M : Mark`, `hp : Leads`, `hS : Snd` | PROVED: every robot has a good view |
| `end_tgt` | Open, `ht : t ≤ T`, `hp` (`l'` is at its end), `hz : Beneath` (its target) | PROVED: the target is the end, or `Below` |
| `q_look`; `row_exact` | Open, `ht`, Three, `h0` (`l'` is not inside), `hl : Looks`, `rows`, `one`; Duo, Three, `V : Views` | PROVED: what `q` reads |
| `guard_of`; `Guard.run`; `Guard.sort` | Open, `F : Firm`; Guard, Open, `hv : v ≤ T`, Dark; `G : Guard`, Open, `hv`, `run` (`K` and `Both` from `s` to `v`), `E₁`, `E₂` | PROVED: a `Guard`; `K` and `Both` last; all followers rest, or all but `q` |
| `look_first`, `look_last`, `rest_from`, `const_from`, `aim_col`, `own_not` | Duo; an epoch, or that the robot stays or rests; a follower | PROVED: one robot over several events |
| `way_way`, `way_self`, `end_not_below`, `below_or_line`, `Line.not_below`, `Line.end_of`, `past_of_below`, `leave`, `back_to`; `Both.symm`, `Dark.mono`, `Single.symm`, `Calm.symm` | only what they state | PROVED: numbers and symmetry |
| `Both`, `Dark`, `Pick`, `Guard`, `Single`, `AllOn`, `Kind`, `Calm`, `SoonOld`, `EndSoon`, `MeetsSoon`, `FollSoon`, `OutSoon`, `HomeSoon`, `shutEpochs`, `darkEpochs`, `soonEpochs`, `closeEpochs`, `joinEpochs`, `wholeEpochs` | | DEFINED |

No theorem is only stated.  No search and no simulation was run for this file; everything above is a proof.  `guard_of` and `row_exact` follow parts of the proofs of `SevenLastHomeOutServed.firm_looks` and `SevenLastHomeOutCalled.Holds.next`, which do not give these statements by themselves.

**Not covered here.**

* **`SoonOld`**: a service on `H` is read within five epochs after `s` while a follower or a leader has an old target.  Nothing is proved from there on; neither a run that reaches it is given, nor a proof that there is none.  It is a condition on the run from `s` to `σ`, not on the
  state at `σ` alone.
* **`Dip`**: a leader looks below `H` and reads a final phase beside its half that holds `H` with one colour.  Leaders that are `Apart` in a `Level` state.
* **`HalfServed`**, with `l` anywhere: taken over as it is.
* **`Meets` with too few followers at rest on `H`**, both leaders at rest at their ends or not:
  * two colours or more among the followers, and neither `Split` for the half of `l'` nor `Firm` holds.  This includes halves that hold `H` with one colour each, the same one, and the case that only one or two followers rest on `H`;
  * one colour, and there is no `Pair`.
* **`Meets` with the other leader `l` inside, with its place or its target, or above `H` on its base column, or with a target above `H`**: if the half of `l'` is `Split`, only `HalfServed` is reached; if it is not, nothing is proved, but for one colour with a `Pair` and `l` not
  inside (`pair_ends`).
* **`Meets` with `l` going down on its base column** or outside: if its half does not hold `H`, and neither `Firm` nor `pair_ends` applies, and the half of `l'` is not `Split`, nothing is proved; if its half holds `H` with one colour, only `Dip` is reached, but for a `Level` state
  whose leaders are not `Apart`.
* **`Back`** with no follower at rest on `H`; **`Ended`**: `Arrived`, and a false start (`SomeFalse`) of either leader; **`OldLead`**; **`Falsely`** if all followers of the half of `l` have one colour.  Each is taken over as it is.
* Whether `MeetsSoon` occurs at a first last step: neither a run with it is given, nor a proof that there is none.  That the new residuals are strictly smaller is not proved.
* **The target of `l'` strictly inside**: `InLess` is taken over from `SevenLastHomeInRest.lean`.  If the targets of both leaders are off their base columns, `HomeSoon` is stated for one only.
* **A leader off its base column at `t`**, and case C (both targets on the base columns); **`n = 6`**, odd teams, case A2.1.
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

namespace SevenLastHomeOutSwing

open SevenSpan (plc tgt)
open SevenOver (HomeX)
open SevenMixed (Snd Duo)
open SevenLooseBreak (Low Opn)
open SevenLooseInner (LastStep)
open SevenLastOutsideOld (RestRooted)
open SevenRowGroups (offs_base)
open SevenReturns (offs_mix offs_inj)
open SevenLastFalls (Views rk_close)
open SevenLastHomeStrip (Reads)
open SevenLastHomeOutFar (OutLess)
open SevenLooseReturn (LastRise)
open SevenLastHomeOutLess (Fo Hues one_hue)
open SevenLastHomeOutBack (Past Falsely Lone goneEpochs dropEpochs loneEpochs look_out look_home gone_ends came lone_ends)
open SevenLastHeld (NextToBase)
open SevenLastHomeOutCalled
open SevenLastHomeOutFoll
open SevenLastHomeOutMeets
open SevenLastHomeOutHalfway (Apart keptEpochs)
open SevenLastHomeOutServed

section numbers

variable {b H β γ : ℝ} {p z : ℝ × ℝ}

/-- Two parts of one way. -/
theorem way_way (p z : ℝ × ℝ) (β γ : ℝ) : partWay (partWay p z β) z γ = partWay p z (β + γ * (1 - β)) := by
  unfold partWay; exact Prod.ext (by simp only; ring) (by simp only; ring)

theorem way_self (p : ℝ × ℝ) (β : ℝ) : partWay p p β = p := mix_self p β

/-- A place exactly at the end of the home line is not `Below` it. -/
theorem end_not_below (hb : b ≠ 0) : ¬ Below b H (b, H) := fun h => lt_irrefl H (h.lt (offs_base hb))

/-- A point `Beneath` the home line is `Below` it or on it. -/
theorem below_or_line (h : Beneath b H z) : Below b H z ∨ SevenMixed.Line b H z := by
  rcases h.2.lt_or_eq with k | k
  · exact .inl ⟨h.1, .inl k⟩
  rcases le_or_gt (offs b z.1) (2 / 5) with m | m
  · rw [min_eq_right m] at k; exact .inr ⟨⟨h.1, m⟩, k⟩
  · rw [min_eq_left m.le] at k; exact .inl ⟨h.1, .inr ⟨m, by linarith⟩⟩

theorem Line.not_below (h : SevenMixed.Line b H z) : ¬ Below b H z := by
  rintro ⟨-, k | ⟨k, -⟩⟩
  · rw [min_eq_right h.1.2, h.2] at k; exact lt_irrefl _ k
  · exact absurd h.1.2 (not_le.2 k)

/-- On the home line at the base column is its end. -/
theorem Line.end_of (hb : b ≠ 0) (h : SevenMixed.Line b H z) (h0 : offs b z.1 = 0) : z = (b, H) :=
  Prod.ext (offs_inj hb (h0.trans (offs_base hb).symm)) (by rw [h.2, h0]; ring)

/-- `Below` and outside is `Past`. -/
theorem past_of_below (h : Below b H z) (h0 : 0 < offs b z.1) : Past b H z := ⟨h0, h.2⟩

/-- **A leader that leaves the end of its home line for a target `Below` it** is at the end or `Below` the line. -/
theorem leave (hb : b ≠ 0) (hz : Below b H z) (b0 : 0 ≤ β) (b1 : β ≤ 1) : partWay (b, H) z β = (b, H) ∨ Below b H (partWay (b, H) z β) := by
  rcases b0.eq_or_lt with h | h
  · left; rw [← h]; unfold partWay; exact Prod.ext (by simp) (by simp)
  right
  have o : offs b (partWay (b, H) z β).1 = β * offs b z.1 := by
    show offs b (b + β * (z.1 - b)) = _
    rw [offs_mix hb, offs_base hb]; ring
  have y : (partWay (b, H) z β).2 = H + β * (z.2 - H) := rfl
  refine ⟨by rw [o]; exact mul_nonneg b0 hz.1, ?_⟩
  rw [o, y]
  have z0 := hz.1
  rcases hz.2 with k | ⟨k, k'⟩
  · left
    have m : β * min (2 / 5) (offs b z.1) ≤ min (2 / 5) (β * offs b z.1) :=
      le_min (by nlinarith [min_le_left (2 / 5 : ℝ) (offs b z.1)]) (mul_le_mul_of_nonneg_left (min_le_right _ _) b0)
    nlinarith
  · rcases le_or_gt (β * offs b z.1) (2 / 5) with m | m
    · left; rw [min_eq_right m]; nlinarith
    · right; exact ⟨m, by nlinarith⟩

/-- On the way towards `H` one is on `H` only at the end of the way. -/
theorem back_to {y : ℝ} (g1 : γ ≤ 1) (b0 : 0 ≤ β) (b1 : β ≤ 1) (h : y + γ * (y + β * (H - y) - y) = H) : y + β * (H - y) = H := by
  by_cases e : y = H
  · rw [e]; ring
  have h1 : (γ * β - 1) * (H - y) = 0 := by linarith
  have h2 : γ * β = 1 := by
    rcases mul_eq_zero.1 h1 with k | k
    · linarith
    · exact absurd (by linarith) e
  have : β = 1 := le_antisymm b1 (by nlinarith)
  rw [this]; ring

end numbers

section time

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g k q f i j x y p : Fin w.1.n}
  {s t u v u₁ u₂ u₃ u₄ u₅ σ T T₁ T₂ N J τ : ℕ} {H B X β : ℝ}

/-! ## 1. One robot over several events -/

/-- **The first look of the epoch**: until then the robot is on the way that it had. -/
theorem look_first (D : Duo r α c e b b' l l') (E : r.Epoch s u) (i : Fin w.1.n) : ∃ v, s ≤ v ∧ v < u ∧ r.Looks v i ∧ plc r α c v i = tgt r α c s i ∧ tgt r α c v i = tgt r α c s i ∧
    ∀ τ, s ≤ τ → τ ≤ v → ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ plc r α c τ i = partWay (plc r α c s i) (tgt r α c s i) β := by
  obtain ⟨q, q1, q2, q3, -⟩ := SevenLooseCut.next_look D E i
  have hex : ∃ v, s ≤ v ∧ r.Looks v i := ⟨q, q1, q3⟩
  obtain ⟨g1, g2⟩ := Nat.find_spec hex
  have hle : Nat.find hex ≤ q := Nat.find_min' hex ⟨q1, q3⟩
  have key : ∀ τ, s ≤ τ → τ ≤ Nat.find hex → tgt r α c τ i = tgt r α c s i ∧ ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ plc r α c τ i = partWay (plc r α c s i) (tgt r α c s i) β := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨rfl, 0, le_rfl, zero_le_one, by unfold partWay; exact Prod.ext (by simp) (by simp)⟩
    | succ τ hτ ih =>
      intro h
      obtain ⟨i1, β, b0, b1, i2⟩ := ih (by omega)
      rcases D.one τ i with ⟨γ, c0, c1, e1, e2⟩ | ⟨hl, -⟩
      · refine ⟨e2.trans i1, β + γ * (1 - β), by nlinarith [mul_nonneg c0 (sub_nonneg.2 b1)], by nlinarith [mul_nonneg (sub_nonneg.2 c1) (sub_nonneg.2 b1)], ?_⟩
        rw [e1, i1, i2, way_way]
      · exact absurd ⟨hτ, hl⟩ (Nat.find_min hex (by omega))
  obtain ⟨k1, -⟩ := key _ g1 le_rfl
  exact ⟨_, g1, by omega, g2, (D.look g2).1.symm.trans k1, k1, fun τ a1 a2 => (key τ a1 a2).2⟩

/-- **The last look before `σ`**: since then the robot is on one way. -/
theorem look_last (D : Duo r α c e b b' l l') (E : r.Epoch s u) (hu : u ≤ σ) (i : Fin w.1.n) : ∃ v, s ≤ v ∧ v < σ ∧ r.Looks v i ∧ tgt r α c (v + 1) i = tgt r α c σ i ∧
    ∃ γ, 0 ≤ γ ∧ γ ≤ 1 ∧ plc r α c σ i = partWay (plc r α c v i) (tgt r α c σ i) γ := by
  obtain ⟨q, q1, q2, q3, -⟩ := SevenLooseCut.next_look D E i
  have start : ∀ {v}, r.Looks v i → ∃ γ, 0 ≤ γ ∧ γ ≤ 1 ∧ plc r α c (v + 1) i = partWay (plc r α c v i) (tgt r α c (v + 1) i) γ := fun {v} hl =>
    ⟨0, le_rfl, zero_le_one, by rw [(D.look hl).2.1]; unfold partWay; exact Prod.ext (by simp) (by simp)⟩
  have key : ∀ σ, q + 1 ≤ σ → ∃ v, s ≤ v ∧ v < σ ∧ r.Looks v i ∧ tgt r α c (v + 1) i = tgt r α c σ i ∧
      ∃ γ, 0 ≤ γ ∧ γ ≤ 1 ∧ plc r α c σ i = partWay (plc r α c v i) (tgt r α c σ i) γ := by
    intro σ hσ
    induction σ, hσ using Nat.le_induction with
    | base => exact ⟨q, q1, by omega, q3, rfl, start q3⟩
    | succ σ hσ ih =>
      obtain ⟨v, v1, v2, v3, v4, γ, g0, g1, v5⟩ := ih
      rcases D.one σ i with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -⟩
      · refine ⟨v, v1, by omega, v3, v4.trans e2.symm, γ + β * (1 - γ), by nlinarith [mul_nonneg b0 (sub_nonneg.2 g1)], by nlinarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 g1)], ?_⟩
        rw [e1, e2, v5, way_way]
      · exact ⟨σ, by omega, by omega, hl, rfl, start hl⟩
  exact key σ (by omega)

/-- **Who stays whenever it looks rests after one epoch.** -/
theorem rest_from (D : Duo r α c e b b' l l') (E : r.Epoch s u) (stay : ∀ τ, s ≤ τ → τ < v → r.Looks τ i → tgt r α c (τ + 1) i = plc r α c τ i) :
    ∀ τ, u ≤ τ → τ ≤ v → tgt r α c τ i = plc r α c τ i := by
  intro τ a1 a2
  obtain ⟨m, m1, m2, m3, m4, γ, -, -, m5⟩ := look_last D E a1 i
  have h := m4.symm.trans (stay m m1 (by omega) m3)
  rw [h, way_self] at m5
  rw [h, m5]

/-- Who rests stays at its place. -/
theorem const_from (D : Duo r α c e b b' l l') (rest : ∀ τ, u ≤ τ → τ ≤ v → tgt r α c τ i = plc r α c τ i) : ∀ τ, u ≤ τ → τ ≤ v → plc r α c τ i = plc r α c u i := by
  intro τ hτ
  induction τ, hτ using Nat.le_induction with
  | base => exact fun _ => rfl
  | succ τ hτ ih =>
    intro h
    rcases D.one τ i with ⟨β, -, -, e1, -⟩ | ⟨-, -, e1, -⟩
    · rw [e1, rest τ hτ (by omega), way_self]; exact ih (by omega)
    · rw [e1]; exact ih (by omega)

/-- The target of a follower is on its column. -/
theorem aim_col (D : Duo r α c e b b' l l') (t : ℕ) (hi : Fo r α c i) : (tgt r α c t i).1 = (plc r α c t i).1 := by
  have hc' : Settle.Cells (tgt r α c t) e := fun j => ((D.stay t).2 j).2
  have hi' := D.inner t hi
  rw [Settle.inner_at D.n5 hc' (Settle.same_inner D.n5 (D.cells t) hc' hi'), Settle.inner_at D.n5 (D.cells t) hi']

/-- No follower is in both halves. -/
theorem own_not (D : Duo r α c e b b' l l') (hi : Fo r α c i) (h : Own b (plc r α c 0 i).1) (h' : Own b' (plc r α c 0 i).1) : False :=
  D.ne (own_unique (D.lead 0).1 (D.lead' 0).1 ⟨e i, (e i).2, Settle.inner_at D.n5 (D.cells 0) hi⟩ h h')

/-! ## 2. The state while no leader has a good view -/

/-- Both leaders are `Beneath` their home lines, place and target. -/
structure Both (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  p : Beneath b H (plc r α c t l)
  z : Beneath b H (tgt r α c t l)
  p' : Beneath b' H (plc r α c t l')
  z' : Beneath b' H (tgt r α c t l')

theorem Both.symm (h : Both r α c b b' l l' H t) : Both r α c b' b l' l H t := ⟨h.p', h.z', h.p, h.z⟩

/-- **No leader has a good view** from `s` on before `v`. -/
def Dark (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (s v : ℕ) : Prop :=
  ∀ τ, s ≤ τ → τ < v → ∀ β p, Leads (plc r α c τ) β p → r.Looks τ p → ¬ Snd w.1.col (plc r α c τ) p

theorem Dark.mono (h : Dark r α c s v) (h1 : s ≤ t) (h2 : u ≤ v) : Dark r α c t u := fun τ a1 a2 => h τ (h1.trans a1) (a2.trans_le h2)

/-- **Three followers of one half**, `q` with a colour of its own; with `Holds` this is `Split`, with the names. -/
def Pick (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' : ℝ) (g k q : Fin w.1.n) : Prop := Trio r α c b' g k q ∧ w.1.col q ≠ w.1.col g

/-- **A condition `K` on one state that shows two colours by `H` to every robot**, kept by every event as long as no leader is inside: each follower rests on `H`; or it always sees a `Mark`; or it is the follower `q` of a half that holds `H`. -/
structure Guard (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (T : ℕ) (K : ℕ → Prop) : Prop where
  next : ∀ t, t ≤ T → K t → 0 ≤ offs b (plc r α c t l).1 → 0 ≤ offs b' (plc r α c t l').1 → K (t + 1)
  firm : ∀ t, K t → Firm r α c b b' H t
  rest : ∃ g, Fo r α c g ∧ ∀ t, K t → At r α c H t g
  mark : ∀ t, K t → ∃ x y, Mark r α c t x y
  who : ∀ i, Fo r α c i → (∀ t, K t → At r α c H t i) ∨ (∀ t, K t → ∃ x y, x ≠ i ∧ y ≠ i ∧ Mark r α c t x y) ∨
    ∃ g k, (Pick r α c b g k i ∨ Pick r α c b' g k i) ∧ ∀ t, K t → Holds r α c H g k i t

/-- **`Firm` gives such a condition.** -/
theorem guard_of (O : Opn r α c e b b' l l' T) (F : Firm r α c b b' H s) : ∃ K, K s ∧ Guard r α c b b' l l' H T K := by
  have D := O.duo
  have split : ∀ {γ g k q}, (γ = b ∨ γ = b') → Trio r α c γ g k q → w.1.col q ≠ w.1.col g → ∀ i, Fo r α c i → (∀ t, Holds r α c H g k q t → At r α c H t i) ∨
      (∀ t, Holds r α c H g k q t → ∃ x y, x ≠ i ∧ y ≠ i ∧ Mark r α c t x y) ∨ ∃ g' k', (Pick r α c b g' k' i ∨ Pick r α c b' g' k' i) ∧ ∀ t, Holds r α c H g k q t → Holds r α c H g' k' i t :=
    fun {γ g k q} hγ C ne i _ => by
      by_cases h1 : i = g
      · exact .inl fun t h => h1 ▸ h.1
      by_cases h2 : i = q
      · subst h2
        exact .inr (.inr ⟨g, k, by rcases hγ with rfl | rfl; exacts [.inl ⟨C, ne⟩, .inr ⟨C, ne⟩], fun t h => h⟩)
      exact .inr (.inl fun t h => ⟨q, g, Ne.symm h2, Ne.symm h1, mark_of C h ne⟩)
  rcases F with (⟨g, k, q, C, h, ne⟩ | ⟨g, k, q, C, h, ne⟩) | ⟨g, k, q, g', k', q', ⟨C, h⟩, ⟨C', h'⟩, ne⟩ | all
  · exact ⟨Holds r α c H g k q, h, fun t ht h o _ => h.next C O.symm ht o, fun t h => .inl (.inl ⟨g, k, q, C, h, ne⟩), ⟨g, C.foll.1, fun t h => h.1⟩, fun t h => ⟨q, g, mark_of C h ne⟩,
      split (.inl rfl) C ne⟩
  · exact ⟨Holds r α c H g k q, h, fun t ht h _ o => h.next C O ht o, fun t h => .inl (.inr ⟨g, k, q, C, h, ne⟩), ⟨g, C.foll.1, fun t h => h.1⟩, fun t h => ⟨q, g, mark_of C h ne⟩,
      split (.inr rfl) C ne⟩
  · have M : ∀ t, Holds r α c H g k q t ∧ Holds r α c H g' k' q' t → Mark r α c t g g' := fun t h => ⟨C.foll.1, C'.foll.1, ne, by rw [h.1.1.1, h.2.1.1]; norm_num⟩
    refine ⟨fun t => Holds r α c H g k q t ∧ Holds r α c H g' k' q' t, ⟨h, h'⟩, fun t ht h o o' => ⟨h.1.next C O.symm ht o, h.2.next C' O ht o'⟩,
      fun t h => .inr (.inl ⟨g, k, q, g', k', q', ⟨C, h.1⟩, ⟨C', h.2⟩, ne⟩), ⟨g, C.foll.1, fun t h => h.1.1⟩, fun t h => ⟨g, g', M t h⟩, fun i _ => ?_⟩
    by_cases h1 : i = g
    · exact .inl fun t h => h1 ▸ h.1.1
    by_cases h2 : i = g'
    · exact .inl fun t h => h2 ▸ h.2.1
    exact .inr (.inl fun t h => ⟨g, g', Ne.symm h1, Ne.symm h2, M t h⟩)
  · obtain ⟨g, -, -, -, hg, -⟩ := all l
    have A : ∀ t, (∀ j, Fo r α c j → At r α c H s j → At r α c H t j) →
        ∀ i, ∃ x y, x ≠ i ∧ y ≠ i ∧ (Fo r α c x ∧ At r α c H t x) ∧ (Fo r α c y ∧ At r α c H t y) ∧ w.1.col x ≠ w.1.col y := fun t h i => by
      obtain ⟨x, y, hx, hy, ⟨x1, x2⟩, ⟨y1, y2⟩, ne⟩ := all i
      exact ⟨x, y, hx, hy, ⟨x1, h x x1 x2⟩, ⟨y1, h y y1 y2⟩, ne⟩
    have M : ∀ t, (∀ j, Fo r α c j → At r α c H s j → At r α c H t j) → ∀ i, ∃ x y, x ≠ i ∧ y ≠ i ∧ Mark r α c t x y := fun t h i => by
      obtain ⟨x, y, hx, hy, ⟨x1, x2⟩, ⟨y1, y2⟩, ne⟩ := A t h i
      exact ⟨x, y, hx, hy, x1, y1, ne, by rw [x2.1, y2.1]; norm_num⟩
    refine ⟨fun t => ∀ j, Fo r α c j → At r α c H s j → At r α c H t j, fun _ _ h => h, fun t ht h o o' j hj h0 => ?_, fun t h => .inr (.inr (A t h)),
      ⟨g, hg.1, fun t h => h g hg.1 hg.2⟩, fun t h => by obtain ⟨x, y, -, -, m⟩ := M t h l; exact ⟨x, y, m⟩, fun i _ => .inr (.inl fun t h => M t h i)⟩
    obtain ⟨j1, j2⟩ := h j hj h0
    rcases D.one t j with ⟨β, -, -, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · unfold At
      rw [e1, e2]
      exact ⟨by show (plc r α c t j).2 + β * ((tgt r α c t j).2 - (plc r α c t j).2) = H; rw [j1, j2]; ring, j2⟩
    · obtain ⟨x, y, hx, hy, m⟩ := M t h j
      have := (look_free O ht o o' hj hl).resolve_right fun ⟨a, X, V⟩ => m.no_views D hx hy V
      unfold At
      rw [this, e1]; exact ⟨j1, j1⟩

/-- **The run while no leader has a good view**: `K` and `Both` last, and each follower is on its old way or by `H`. -/
theorem Guard.run {K : ℕ → Prop} (G : Guard r α c b b' l l' H T K) (O : Opn r α c e b b' l l' T) (K0 : K s) (B0 : Both r α c b b' l l' H s) (hv : v ≤ T) (dk : Dark r α c s v) :
    ∀ τ, s ≤ τ → τ ≤ v → (K τ ∧ Both r α c b b' l l' H τ) ∧ ∀ f, Fo r α c f → OnWay r α c s τ f ∨ (By r α c H s f ∧ By r α c H τ f) := by
  have D := O.duo
  obtain ⟨g, hg, rest⟩ := G.rest
  intro τ hτ
  induction τ, hτ using Nat.le_induction with
  | base => exact fun _ => ⟨⟨K0, B0⟩, fun f _ => .inl (way_zero r α c s f)⟩
  | succ τ hτ ih =>
    intro h
    obtain ⟨⟨i1, i2⟩, i4⟩ := ih (by omega)
    have tT : τ ≤ T := by omega
    have c2 := dk τ hτ (by omega)
    have gH := (rest τ i1).1
    have K1 := G.next τ tT i1 i2.p.1 i2.p'.1
    obtain ⟨a1, a2⟩ := beneath_step O.symm tT i2.p i2.z (c2 b l (D.lead τ)) hg gH
    obtain ⟨a3, a4⟩ := beneath_step O tT i2.p' i2.z' (c2 b' l' (D.lead' τ)) hg gH
    refine ⟨⟨K1, a1, a2, a3, a4⟩, fun f hf => ?_⟩
    rcases G.who f hf with h1 | h1 | ⟨g', k', -, h1⟩
    · exact .inr ⟨(h1 s K0).by, (h1 _ K1).by⟩
    · refine (i4 f hf).elim (fun h2 => .inl (way_next D h2 fun hl => ?_)) fun h2 => ?_
      · obtain ⟨x, y, hx, hy, M⟩ := h1 τ i1
        exact (look_free O tT i2.p.1 i2.p'.1 hf hl).resolve_right fun ⟨a, X, V⟩ => M.no_views D hx hy V
      · refine .inr ⟨h2.1, ?_⟩
        rcases D.one τ f with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
        · unfold By
          rw [e1, e2]
          refine ⟨?_, h2.2.2⟩
          show |(plc r α c τ f).2 + β * ((tgt r α c τ f).2 - (plc r α c τ f).2) - H| ≤ 1 / 4
          obtain ⟨a1, a2⟩ := abs_le.1 h2.2.1
          obtain ⟨a3, a4⟩ := abs_le.1 h2.2.2
          exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
        · obtain ⟨x, y, hx, hy, M⟩ := h1 τ i1
          have := (look_free O tT i2.p.1 i2.p'.1 hf hl).resolve_right fun ⟨a, X, V⟩ => M.no_views D hx hy V
          unfold By
          rw [this, e1]; exact ⟨h2.2.1, h2.2.1⟩
    · exact .inr ⟨(h1 s K0).2.2.1, (h1 _ K1).2.2.1⟩

/-- **After two epochs**: all followers rest; or only one follower `q`, of the half that holds `H`, does not, and every other follower on `H` has the colour of `g`. -/
theorem Guard.sort {K : ℕ → Prop} (G : Guard r α c b b' l l' H T K) (O : Opn r α c e b b' l l' T) (hv : v ≤ T) (run : ∀ τ, s ≤ τ → τ ≤ v → K τ ∧ Both r α c b b' l l' H τ)
    (E₁ : r.Epoch s u₁) (E₂ : r.Epoch u₁ u₂) :
    (∀ f, Fo r α c f → ∀ τ, u₂ ≤ τ → τ ≤ v → tgt r α c τ f = plc r α c τ f) ∨
    ∃ g k q, (Pick r α c b g k q ∨ Pick r α c b' g k q) ∧ (∀ τ, s ≤ τ → τ ≤ v → Holds r α c H g k q τ) ∧
      (∀ i, Fo r α c i → i ≠ q → ∀ τ, u₁ ≤ τ → τ ≤ v → tgt r α c τ i = plc r α c τ i) ∧
      ∀ i, Fo r α c i → i ≠ q → ∀ τ, u₁ ≤ τ → τ ≤ v → (plc r α c τ i).2 = H → w.1.col i = w.1.col g := by
  have D := O.duo
  have s1 := E₁.1
  have s2 := E₂.1
  -- who sees a `Mark` stays
  have stay : ∀ {i τ x y}, Fo r α c i → s ≤ τ → τ ≤ v → x ≠ i → y ≠ i → Mark r α c τ x y → r.Looks τ i → tgt r α c (τ + 1) i = plc r α c τ i := fun {i τ x y} hi a1 a2 hx hy M hl =>
    (look_free O (a2.trans hv) (run τ a1 a2).2.p.1 (run τ a1 a2).2.p'.1 hi hl).resolve_right fun ⟨a, X, V⟩ => M.no_views D hx hy V
  have base : ∀ i, Fo r α c i → ((∀ t, K t → At r α c H t i) ∨ (∀ t, K t → ∃ x y, x ≠ i ∧ y ≠ i ∧ Mark r α c t x y)) → ∀ τ, u₁ ≤ τ → τ ≤ v → tgt r α c τ i = plc r α c τ i := fun i hi h => by
    rcases h with h | h
    · exact fun τ a1 a2 => Prod.ext (aim_col D τ hi) (by have := h τ (run τ (by omega) a2).1; rw [this.1, this.2])
    · exact rest_from D E₁ fun τ a1 a2 hl => by
        obtain ⟨x, y, hx, hy, M⟩ := h τ (run τ a1 a2.le).1
        exact stay hi a1 a2.le hx hy M hl
  by_cases h : ∀ i, Fo r α c i → (∀ t, K t → At r α c H t i) ∨ (∀ t, K t → ∃ x y, x ≠ i ∧ y ≠ i ∧ Mark r α c t x y)
  · exact .inl fun f hf τ a1 a2 => base f hf (h f hf) τ (by omega) a2
  push Not at h
  obtain ⟨q, hq, h1, h2⟩ := h
  obtain ⟨g, k, C, F⟩ : ∃ g k, (Pick r α c b g k q ∨ Pick r α c b' g k q) ∧ ∀ t, K t → Holds r α c H g k q t := by
    rcases G.who q hq with h | h | h
    · obtain ⟨t, a1, a2⟩ := h1; exact absurd (h t a1) a2
    · obtain ⟨t, a1, a2⟩ := h2
      obtain ⟨x, y, hx, hy, M⟩ := h t a1
      exact absurd M (a2 x y hx hy)
    · exact h
  have F' : ∀ τ, s ≤ τ → τ ≤ v → Holds r α c H g k q τ := fun τ a1 a2 => F τ (run τ a1 a2).1
  have hg : Fo r α c g := by rcases C with C | C <;> exact C.1.foll.1
  have gq : g ≠ q := by rcases C with C | C <;> exact C.1.ne.2.1.symm
  have mk : ∀ τ, s ≤ τ → τ ≤ v → Mark r α c τ q g := fun τ a1 a2 => by
    rcases C with C | C <;> exact mark_of C.1 (F' τ a1 a2) C.2
  have others : ∀ i, Fo r α c i → i ≠ q → ∀ τ, u₁ ≤ τ → τ ≤ v → tgt r α c τ i = plc r α c τ i := fun i hi iq => by
    by_cases ig : i = g
    · subst ig
      exact fun τ a1 a2 => Prod.ext (aim_col D τ hi) (by have := (F' τ (by omega) a2).1; rw [this.1, this.2])
    · exact rest_from D E₁ fun τ a1 a2 hl => stay hi a1 a2.le (Ne.symm iq) (Ne.symm ig) (mk τ a1 a2.le) hl
  by_cases hx : ∃ x, (Fo r α c x ∧ x ≠ q ∧ w.1.col x ≠ w.1.col g) ∧ ∃ τ, u₁ ≤ τ ∧ τ ≤ v ∧ (plc r α c τ x).2 = H
  · obtain ⟨x, ⟨x1, x2, x3⟩, τ₀, a1, a2, a3⟩ := hx
    have cx := const_from D (others x x1 x2)
    have hq' : ∀ τ, u₂ ≤ τ → τ ≤ v → tgt r α c τ q = plc r α c τ q := rest_from D E₂ fun τ c1 c2 hl => by
      refine stay hq (by omega) c2.le gq x2 (⟨hg, x1, fun h => x3 h.symm, ?_⟩ : Mark r α c τ g x) hl
      rw [(F' τ (by omega) c2.le).1.1, cx τ c1 c2.le, ← cx τ₀ a1 a2, a3]; norm_num
    refine .inl fun f hf τ c1 c2 => ?_
    by_cases fq : f = q
    · rw [fq]; exact hq' τ c1 c2
    · exact others f hf fq τ (by omega) c2
  · push Not at hx
    refine .inr ⟨g, k, q, C, F', others, fun i hi iq τ a1 a2 h => ?_⟩
    by_contra hc
    exact hx i ⟨hi, iq, hc⟩ τ a1 a2 h

/-! ## 3. What `q` reads -/

/-- **`q` reads the row of `g` exactly**, and takes the colour of `g` for its own. -/
theorem row_exact {a : Fin w.1.m} {Z : ℝ} (D : Duo r α c e b b' l l') (C : Pick r α c b' g k q) (F : Holds r α c H g k q t) (V : Views w.1.col (plc r α c t) q a Z) :
    row Z (rk (palette w.1.col) (w.1.col g)) = H ∧ a = w.1.col g := by
  obtain ⟨⟨⟨fg, fk, fq⟩, ⟨og, ok, oq⟩, ⟨gk, qg, qk⟩, kind⟩, ne⟩ := C
  obtain ⟨hg, -, hq, hk'⟩ := F
  have hk := hk' ne
  have Xc : ∀ {i}, Fo r α c i → (plc r α c t i).1 = (plc r α c 0 i).1 := fun hi => D.column t hi
  have Fl : ∀ {i}, Fo r α c i → Foll w.1.n (plc r α c t i).1 := fun hi => (D.inner t hi).foll
  have two : ∀ {β p}, Leads (plc r α c t) β p → β = b ∨ β = b' := fun hp => (D.third hp).imp And.left And.left
  obtain ⟨v1, v2⟩ := V.others g qg.symm (Fl fg)
  obtain ⟨v3, v4⟩ := V.others k qk.symm (Fl fk)
  have hc : w.1.col g = w.1.col k := one_hue v1 v3 (by rw [hg.1, hk.1]; norm_num)
  have eg : gap w.1.col (plc r α c t) Z k = gap w.1.col (plc r α c t) Z g := by unfold gap rowOf; rw [hg.1, hk.1, hc]
  have g0 : gap w.1.col (plc r α c t) Z g = 0 := by
    by_contra hne
    obtain ⟨β₁, p₁, a1, -, a3, a4, -⟩ := v2 hne
    obtain ⟨β₂, p₂, a5, -, a7, a8, -⟩ := v4 (eg ▸ hne)
    have hβ : β₁ = β₂ := by
      have uniq : ∀ {β p i}, Leads (plc r α c t) β p → Fo r α c i → Own b' (plc r α c 0 i).1 → Own β (plc r α c t i).1 → β = b' := fun {β p i} hp hi ho ho' => by
        rcases two hp with rfl | h
        · exact (own_not D hi (by rw [← Xc hi]; exact ho') ho).elim
        · exact h
      have own' : ∀ {i}, Fo r α c i → Own b' (plc r α c 0 i).1 → Own b' (plc r α c t i).1 := fun hi ho => by rw [Xc hi]; exact ho
      rcases a3 with ⟨s1, s2⟩ | ⟨s1, s2⟩ <;> rcases a7 with ⟨s3, s4⟩ | ⟨s3, s4⟩
      · rw [uniq a1 fg og s2, uniq a5 fk ok s4]
      · rw [eg] at s3; linarith
      · rw [eg] at s3; linarith
      · rw [(two a1).resolve_right fun h => s2 (h ▸ own' fg og), (two a5).resolve_right fun h => s4 (h ▸ own' fk ok)]
    subst hβ
    have b1 := a4 k qk.symm (Fl fk) hc.symm
    have b2 := a8 g qg.symm (Fl fg) hc
    rw [Xc fg, Xc fk] at b1 b2
    exact apart D fg fk gk (two a1) (le_antisymm b1 b2)
  have hr : row Z (rk (palette w.1.col) (w.1.col g)) = H := by
    have h1 := hg.1
    unfold gap rowOf at g0; linarith
  refine ⟨hr, ?_⟩
  obtain ⟨a1, a2⟩ := abs_le.1 hq.1
  obtain ⟨a3, a4⟩ := abs_le.1 V.own.1
  unfold row at hr a3 a4
  exact rk_close V.mem (mem_palette w.1.col g) (abs_lt.2 ⟨by linarith, by linarith⟩)

/-- **A look of `q`** beside followers that are on `H` or on their own rows under `H`: it stays; or all others are on `H` with the colour of `g`, and it goes towards `H`, or to a place beside `H`; then it is the closest follower to a base, and some leader has the
colour of `g`. -/
theorem q_look (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (C : Pick r α c b' g k q) (F : Holds r α c H g k q t) (h0 : 0 ≤ offs b' (plc r α c t l').1) (hl : r.Looks t q)
    (rows : ∀ i, Fo r α c i → i ≠ q → (plc r α c t i).2 = H ∨ (plc r α c t i).2 = rowOf w.1.col H i) (one : ∀ i, Fo r α c i → i ≠ q → (plc r α c t i).2 = H → w.1.col i = w.1.col g) :
    tgt r α c (t + 1) q = plc r α c t q ∨ ((∀ i, Fo r α c i → i ≠ q → (plc r α c t i).2 = H ∧ w.1.col i = w.1.col g) ∧
      ∃ β s, 0 ≤ β ∧ β ≤ 1 ∧ (tgt r α c (t + 1) q).2 = (plc r α c t q).2 + β * (H + s - (plc r α c t q).2) ∧
        (s ≠ 0 → NextToBase (plc r α c 0) q ∧ ∃ p, (p = l ∨ p = l') ∧ w.1.col p = w.1.col g)) := by
  have D := O.duo
  refine (look_half O ht h0 C.1.foll.2.2 C.1.own.2.2 hl).imp id fun ⟨a, Z, V, β, s, b0, b1, ez, _, hs⟩ => ?_
  obtain ⟨hr, rfl⟩ := row_exact D C F V
  have all : ∀ i, Fo r α c i → i ≠ q → (plc r α c t i).2 = H ∧ w.1.col i = w.1.col g := fun i hi iq => by
    rcases rows i hi iq with h | h
    · exact ⟨h, one i hi iq h⟩
    exfalso
    obtain ⟨a1, a2⟩ := abs_le.1 (V.others i iq (D.inner t hi).foll).1
    have kg : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col g) := by exact_mod_cast rk_pos (mem_palette w.1.col g)
    unfold gap at a1 a2
    rw [h] at a1 a2
    unfold rowOf row at a1 a2
    unfold row at hr
    linarith
  refine ⟨all, β, s, b0, b1, by rw [ez, hr], fun h => ?_⟩
  obtain ⟨β', p, hp, cp, cl⟩ := hs h
  refine ⟨⟨β', hp.1, fun i iq hi => ?_⟩, p, (D.third hp).imp And.right And.right, cp⟩
  have := cl i iq (D.inner t hi).foll (all i hi iq).2
  rwa [D.column t C.1.foll.2.2, D.column t hi] at this

/-! ## 4. A leader at its end -/

/-- **The target of a leader exactly at its end**, `Beneath` the home line: it is the end, or `Below` the line. -/
theorem end_tgt (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hp : plc r α c t l' = (b', H)) (hz : Beneath b' H (tgt r α c t l')) :
    tgt r α c t l' = (b', H) ∨ Below b' H (tgt r α c t l') := by
  have D := O.duo
  rcases below_or_line hz with h | h
  · exact .inr h
  left
  rcases h.1.1.eq_or_lt with z | z
  · exact Line.end_of D.b0' h z.symm
  exfalso
  obtain ⟨x, γ, ⟨g0, g1, h1⟩, h2⟩ := came O t ht
  have o1 : offs b' x.1 + γ * (offs b' (tgt r α c t l').1 - offs b' x.1) = 0 := by
    rw [← offs_mix D.b0', ← offs_base D.b0']
    exact congrArg (offs b') ((congrArg Prod.fst h1).symm.trans (congrArg Prod.fst hp))
  have o2 : x.2 + γ * ((tgt r α c t l').2 - x.2) = H := (congrArg Prod.snd h1).symm.trans (congrArg Prod.snd hp)
  have c1 := sub_nonneg.2 g1
  have up := h.2
  rcases h2 with ⟨-, h3⟩ | ⟨-, h3⟩ | ⟨H', -, -, h4⟩
  · nlinarith [mul_nonneg c1 (sub_nonneg.2 h3)]
  · linarith
  · nlinarith [mul_nonneg c1 (sub_nonneg.2 h4)]

/-- **A good view of one leader beside a `Mark` is a good view for every robot**: it is a view of a service, which does not depend on the colours of the leaders. -/
theorem snd_any (D : Duo r α c e b b' l l') (M : Mark r α c t x y) (hp : Leads (plc r α c t) β p) (hS : Snd w.1.col (plc r α c t) p) (i : Fin w.1.n) : Snd w.1.col (plc r α c t) i := by
  obtain ⟨z, z'⟩ := SevenLastHomeOld.in_of_snd D hS
  have tm := SevenLastMono.team_in D z z'
  obtain ⟨a, ha, -, Z, hI | hF⟩ := hS
  · have h1 := SevenSeenService.serve_of tm hp hI
    have hC : Service.InOrder w.1.col (plc r α c t) (plc r α c t) Z := ⟨.inl h1, SevenSeenService.serve_notLow tm h1.1⟩
    refine ⟨w.1.col i, mem_palette w.1.col i, ?_⟩
    have h2 := Service.inOrder_sound tm hC
    have h3 : (fun j => (plc r α c t j, if j = i then w.1.col i else w.1.col j)) = fun j => (plc r α c t j, w.1.col j) := by
      funext j
      by_cases h : j = i
      · rw [ite_eq_left h, h]
      · rw [ite_eq_right h]
    rw [h3]; exact h2
  · have near : ∀ {j}, Fo r α c j → |gap w.1.col (plc r α c t) Z j| ≤ 1 / 4 := fun {j} hj => by
      have h1 := SevenSeenInside.final_near hF (D.inner t hj) fun h' => D.inner t hj β hp.1 (h' ▸ hp.2)
      rwa [show SevenSeenInside.lev w.1.col (plc r α c t) j - Z = gap w.1.col (plc r α c t) Z j by unfold SevenSeenInside.lev gap rowOf row; ring] at h1
    exact absurd (one_hue (near M.1) (near M.2.1) M.2.2.2) M.2.2.1

/-- **A leader `Beneath` its home line with its target `Past` it ends the start**, beside a half of its own that holds `H`, with any colours.  Its place may be the end of the line. -/
theorem past_half (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (S : HalfHolds r α c b' H s) (p : Beneath b' H (plc r α c s l')) (z : Past b' H (tgt r α c s l'))
    (hE : r.EpochsBetween (1 + goneEpochs J N) s T) : False := by
  have D := O.duo
  obtain ⟨g, k, q, C, F⟩ := S
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  have uT := epochs_le hE
  obtain ⟨v, v1, v2, hl, e1, e2, way⟩ := look_first D E l'
  have run : ∀ τ, s ≤ τ → τ ≤ v → Holds r α c H g k q τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => F
    | succ τ hτ ih =>
      intro h
      obtain ⟨β, b0, b1, h1⟩ := way τ hτ (by omega)
      exact (ih (by omega)).next C O (by omega) (by rw [h1]; exact (p.mix D.b0' (.of_past z) b0 b1).1)
  unfold goneEpochs at hE
  exact gone_ends O hB hN hJ (by rw [e1]; exact z.edge) (by rw [e2]; exact z) C.foll.1 (run v v1 le_rfl).1 (epochs_earlier (by omega) hE)

/-- **All followers but `q` rest on `H` with the colour of `g`**, `q` is by `H`, and some leader has this colour. -/
structure Single (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l l' : Fin w.1.n) (H : ℝ) (g q : Fin w.1.n) (t : ℕ) : Prop where
  others : ∀ i, Fo r α c i → i ≠ q → At r α c H t i ∧ w.1.col i = w.1.col g
  near : By r α c H t q
  call : ∃ p, (p = l ∨ p = l') ∧ w.1.col p = w.1.col g

theorem Single.symm (S : Single r α c l l' H g q t) : Single r α c l' l H g q t := ⟨S.others, S.near, S.call.imp fun _ h => ⟨h.1.symm, h.2⟩⟩

/-- The half without `q` holds `H`. -/
theorem Single.half (S : Single r α c l l' H g q t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (oq : Own b' (plc r α c 0 q).1) : HalfHolds r α c b H t := by
  obtain ⟨g', k', q', C⟩ := trio_ex D.symm n8
  have ne : ∀ {i}, Fo r α c i → Own b (plc r α c 0 i).1 → At r α c H t i := fun {i} hi ho => (S.others i hi fun h => own_not D hi ho (h ▸ oq)).1
  have h1 := ne C.foll.1 C.own.1
  have h2 := ne C.foll.2.1 C.own.2.1
  have h3 := ne C.foll.2.2 C.own.2.2
  exact ⟨g', k', q', C, h1, h2.by, h3.by, fun _ => h2⟩

/-- **`l'` rests at its end, `q` is in its half, and `l` goes down on its base column**: over in time, since a leader has the colour of a follower, so the leaders are not `Apart`. -/
theorem Single.low (S : Single r α c l l' H g q t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hg : Fo r α c g) (oq : Own b' (plc r α c 0 q).1) (h' : AtEnd r α c b' l' H t) (h : Sinks b H (plc r α c t l) (tgt r α c t l))
    (hE : r.EpochsBetween (goneEpochs J N + keptEpochs J N (SevenStartEnds.size δ w.1)) t T) : False := by
  have D := O.duo
  obtain ⟨⟨o1, o2⟩, o3, o4⟩ := h
  have by' : ∀ j, Fo r α c j → By r α c H t j := fun j hj => by
    by_cases jq : j = q
    · rw [jq]; exact S.near
    · exact (S.others j hj jq).1.by
  have p : Beneath b H (plc r α c t l) := ⟨o1.ge, by rw [o1, min_eq_right (by norm_num)]; linarith⟩
  have z : Below b H (tgt r α c t l) := ⟨o2.ge, .inl (by rw [o2, min_eq_right (by norm_num)]; linarith)⟩
  have oe : offs b' (plc r α c t l').1 = 0 := by rw [h'.1]; exact offs_base D.b0'
  have A := (sunk_of O n8 hB hN hJ hE p z (S.half D n8 oq)).2
    ⟨fun j hj _ => by' j hj, fun j hj => ⟨by linarith [(abs_le.1 (by' j hj).1).2], by linarith [(abs_le.1 (by' j hj).2).2]⟩, ⟨o3, o4⟩, ⟨by rw [h'.1], by rw [h'.2]⟩,
      fun h => absurd o1 h.ne', fun h => absurd oe h.ne'⟩
  obtain ⟨m, rfl | rfl, hm⟩ := S.call
  · exact A.2 g hg hm.symm
  · exact A.2 g hg (hm.symm.trans A.1.symm)

/-- The epochs that every closed case below needs at most. -/
def shutEpochs (n κ : ℕ) (ρ B : ℝ) (J N S : ℕ) : ℕ := dropEpochs J N + loneEpochs n κ ρ B J N S + (goneEpochs J N + keptEpochs J N S) + (1 + goneEpochs J N)

/-- **`Single` with both leaders at their ends**, `q` on `H`: over in time. -/
theorem Single.ends (S : Single r α c l l' H g q t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (C : Pick r α c b' g k q) (F : Holds r α c H g k q t) (nb : NextToBase (plc r α c 0) q) (qH : (plc r α c t q).2 = H)
    (old : (tgt r α c t q).2 ≠ H) (P : Both r α c b b' l l' H t) (h : plc r α c t l = (b, H)) (h' : plc r α c t l' = (b', H))
    (hE : r.EpochsBetween (shutEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T) : False := by
  have D := O.duo
  have tT := epochs_le hE
  rcases end_tgt O tT h' P.z' with e' | e'
  swap
  · exact low_ends O hB hN hJ ⟨g, k, q, C.1, F, C.2⟩ P.p' e' (epochs_fewer hE (by unfold shutEpochs; omega))
  rcases end_tgt O.symm tT h P.z with e | e
  · exact lone_rest O n8 hB hN hJ ⟨h, e⟩ ⟨h', e'⟩ ⟨C.1.foll.2.2, fun i iq hi => (S.others i hi iq).1.2, F.2.2.1.2, nb, w.1.col g, C.2.symm, fun i iq hi => (S.others i hi iq).2⟩ old
      (fun i iq hi => (S.others i hi iq).1.1) (by rw [qH, sub_self, abs_zero]; norm_num) (epochs_fewer hE (by unfold shutEpochs; omega))
  rcases e.1.eq_or_lt with z | z
  · exact S.low O n8 hB hN hJ C.1.foll.1 C.1.own.2.2 ⟨h', e'⟩ ⟨⟨by rw [h]; exact offs_base D.b0, z.symm⟩, by rw [h], e.lt z.symm⟩ (epochs_fewer hE (by unfold shutEpochs; omega))
  · exact past_half O.symm hB.symm hN hJ (S.half D n8 C.1.own.2.2) P.p (past_of_below e z) (epochs_fewer hE (by unfold shutEpochs; omega))

/-- **`Single` at a homecoming, the target of `q` off `H`, and no good view after it**: over in time.  If both leaders are on their base columns at some time, both rested or `l` went down; if they never are, `q` reads nothing more and stays off `H`. -/
theorem single_home (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (S : ∀ τ, t ≤ τ → τ ≤ T₁ → Single r α c l l' H g q τ) (C : Pick r α c b' g k q) (F : ∀ τ, t ≤ τ → τ ≤ T₁ → Holds r α c H g k q τ)
    (P : ∀ τ, t ≤ τ → τ ≤ T₁ → Both r α c b b' l l' H τ) (dk : Dark r α c t (T₁ + 1)) (hH : HomeX (plc r α c t) H) (nb : NextToBase (plc r α c 0) q) (old : (tgt r α c t q).2 ≠ H)
    (hE₁ : r.EpochsBetween (1 + (J + (N + 2 + 1) + 1)) t T₁) (hE : r.EpochsBetween (shutEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) T₁ T) : False := by
  have D := O.duo
  have tT₁ := epochs_le hE₁
  have T₁T := epochs_le hE
  have hEt := epochs_earlier tT₁ hE
  have P0 := P t le_rfl tT₁
  have F0 := F t le_rfl tT₁
  have S0 := S t le_rfl tT₁
  have hg := C.1.foll.1
  have hq := C.1.foll.2.2
  have sp : ∀ τ, t ≤ τ → τ ≤ T₁ → Below b' H (tgt r α c τ l') → False := fun τ a1 a2 h =>
    low_ends O hB hN hJ ⟨g, k, q, C.1, F τ a1 a2, C.2⟩ (P τ a1 a2).p' h (epochs_fewer (epochs_earlier a2 hE) (by unfold shutEpochs; omega))
  have ps : ∀ τ, t ≤ τ → τ ≤ T₁ → Past b H (tgt r α c τ l) → False := fun τ a1 a2 h =>
    past_half O.symm hB.symm hN hJ ((S τ a1 a2).half D n8 C.1.own.2.2) (P τ a1 a2).p h (epochs_fewer (epochs_earlier a2 hE) (by unfold shutEpochs; omega))
  have A' : Along b' H (plc r α c t l') (tgt r α c t l') := by
    rcases lead_kind O (tT₁.trans T₁T) hH P0.z' with k | ⟨k, -⟩ | ⟨k, -⟩
    · exact k
    · exact (sp t le_rfl tT₁ (.of_past k)).elim
    · exact (sp t le_rfl tT₁ ⟨k.1.2.ge, .inl (by rw [k.1.2, min_eq_right (by norm_num)]; linarith [k.2.2])⟩).elim
  have A : Along b H (plc r α c t l) (tgt r α c t l) ∨ Sinks b H (plc r α c t l) (tgt r α c t l) := by
    rcases lead_kind O.symm (tT₁.trans T₁T) hH P0.z with k | ⟨k, -⟩ | ⟨k, -⟩
    · exact .inl k
    · exact (ps t le_rfl tT₁ k).elim
    · exact .inr k
  by_cases hb : ∃ τ, (t ≤ τ ∧ τ ≤ T₁) ∧ (plc r α c τ l).1 = b ∧ (plc r α c τ l').1 = b'
  · rcases A with A | A
    · obtain ⟨τ, -, h1, h2⟩ := hb
      exact lone_ends O n8 hB hN hJ h1 h2 hH ⟨hq, fun i iq hi => (S0.others i hi iq).1.2, F0.2.2.1.2, nb, w.1.col g, C.2.symm, fun i iq hi => (S0.others i hi iq).2⟩ old A.2 A'.2
        (epochs_fewer hEt (by unfold shutEpochs; omega))
    · -- `l` goes down while `l'` comes home: the first time that both are on their base columns
      obtain ⟨⟨a1, a2⟩, h1, h2⟩ := Nat.find_spec hb
      have first := fun τ (h : τ < Nat.find hb) => Nat.find_min hb h
      have run : ∀ τ, t ≤ τ → τ ≤ Nat.find hb → Along b' H (plc r α c τ l') (tgt r α c τ l') ∧ Sinks b H (plc r α c τ l) (tgt r α c τ l) := by
        intro τ hτ
        induction τ, hτ using Nat.le_induction with
        | base => exact fun _ => ⟨A', A⟩
        | succ τ hτ ih =>
          intro h
          obtain ⟨i1, i2⟩ := ih (by omega)
          have τT : τ ≤ T := by omega
          have Pτ := P τ hτ (by omega)
          have gH := (F τ hτ (by omega)).1
          have xb : (plc r α c τ l).1 = b := offs_inj D.b0 (i2.1.1.trans (offs_base D.b0).symm)
          have out : 0 < offs b' (plc r α c τ l').1 := by
            refine Pτ.p'.1.lt_of_ne fun h => first τ (by omega) ⟨⟨hτ, by omega⟩, xb, offs_inj D.b0' (h.symm.trans (offs_base D.b0').symm)⟩
          constructor
          · rcases D.one τ l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
            · rw [e1, e2]; exact i1.mix D.b0' b0 b1
            rw [e1]
            by_cases hh : ∃ H, HomeX (plc r α c τ) H
            · obtain ⟨H', hh⟩ := hh
              obtain rfl : H = H' := gH.1.symm.trans (hh.1 g (D.inner τ hg))
              exact ⟨i1.1, look_home D hl hh⟩
            rcases look_out O τT hl hh (dk τ hτ (by omega) b' l' (D.lead' τ) hl) hg gH.1 Pτ.p'.1 Pτ.p'.2 with k | ⟨-, -, k⟩
            · exact (sp (τ + 1) (by omega) (by omega) (.of_past k)).elim
            · rw [k out]; exact ⟨i1.1, i1.1, le_rfl⟩
          · rcases D.one τ l with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e0, e1, -⟩
            · rw [e1, e2]
              refine ⟨⟨?_, i2.1.2⟩, ?_, i2.2.2⟩
              · show offs b ((plc r α c τ l).1 + β * ((tgt r α c τ l).1 - (plc r α c τ l).1)) = 0
                rw [offs_mix D.b0, i2.1.1, i2.1.2]; ring
              · show (plc r α c τ l).2 + β * ((tgt r α c τ l).2 - (plc r α c τ l).2) ≤ H
                nlinarith [i2.2.1, i2.2.2]
            have lt : (plc r α c τ l).2 < H := by rw [← e0]; exact i2.2.2
            have bl : Below b H (plc r α c τ l) := ⟨i2.1.1.ge, .inl (by rw [i2.1.1, min_eq_right (by norm_num)]; linarith)⟩
            rw [e1]
            rcases look_out O.symm τT hl (bl.no_home D.symm hg gH.1) (dk τ hτ (by omega) b l (D.lead τ) hl) hg gH.1 Pτ.p.1 Pτ.p.2 with k | ⟨k1, k2, -⟩
            · exact (ps (τ + 1) (by omega) (by omega) k).elim
            · exact ⟨⟨i2.1.1, k1.trans i2.1.1⟩, i2.2.1, k2.trans_lt lt⟩
      obtain ⟨r1, r2⟩ := run _ a1 le_rfl
      have o' : offs b' (plc r α c (Nat.find hb) l').1 = 0 := by rw [h2]; exact offs_base D.b0'
      have en : AtEnd r α c b' l' H (Nat.find hb) := ⟨Line.end_of D.b0' r1.1 o', Line.end_of D.b0' r1.2.1 (le_antisymm (r1.2.2.trans o'.le) r1.2.1.1.1)⟩
      exact (S _ a1 a2).low O n8 hB hN hJ hg C.1.own.2.2 en r2 (epochs_fewer (epochs_earlier a2 hE) (by unfold shutEpochs; omega))
  · -- never both on their base columns: `q` reads nothing more
    obtain ⟨u, ⟨u', E, hu⟩, hE₂⟩ := epochs_add 1 hE₁
    have hu : u' ≤ u := hu
    have uT := epochs_le hE₂
    obtain ⟨v, v1, v2, -, e1, e2, -⟩ := look_first D E q
    have stay : ∀ τ, v ≤ τ → τ ≤ T₁ → plc r α c τ q = tgt r α c t q ∧ tgt r α c τ q = tgt r α c t q := by
      intro τ hτ
      induction τ, hτ using Nat.le_induction with
      | base => exact fun _ => ⟨e1, e2⟩
      | succ τ hτ ih =>
        intro h
        obtain ⟨i1, i2⟩ := ih (by omega)
        rcases D.one τ q with ⟨β, -, -, d1, d2⟩ | ⟨hl, -, d1, hT⟩
        · rw [d1, d2, i1, i2, way_self]; exact ⟨rfl, rfl⟩
        have Pτ := P τ (by omega) (by omega)
        have : tgt r α c (τ + 1) q = plc r α c τ q := by
          rcases Pτ.p.1.eq_or_lt with z | z
          · rcases Pτ.p'.1.eq_or_lt with z' | z'
            · exact absurd ⟨τ, ⟨by omega, by omega⟩, offs_inj D.b0 (z.symm.trans (offs_base D.b0).symm), offs_inj D.b0' (z'.symm.trans (offs_base D.b0').symm)⟩ hb
            · exact SevenLastInsideOld.out_still O (by omega) (D.inner τ hq) hT (D.lead' τ) z'
          · exact SevenLastInsideOld.out_still O (by omega) (D.inner τ hq) hT (D.lead τ) z
        rw [this, d1]; exact ⟨i1, i1⟩
    refine SevenLastHomeAlone.blind_over (g := g) (y := H) (v := v) (O.mono T₁T) hB hN hJ hg (fun τ a1 a2 ⟨H', hh⟩ => ?_) (fun τ a1 a2 hl => dk τ (by omega) (by omega) b' l' (D.lead' τ) hl)
      (fun τ a1 a2 => (F τ (by omega) a2).1) (epochs_earlier (by omega) hE₂)
    obtain rfl : H = H' := (F τ (by omega) a2).1.1.symm.trans (hh.1 g (D.inner τ hg))
    exact old (by rw [← (stay τ a1 a2).1]; exact hh.1 q (D.inner τ hq))

/-! ## 5. Where a leader is while followers rest -/

/-- All followers are on `H`. -/
def AllOn (r : SepERun (axesAt δ) program w.1 w.junk) (α c H : ℝ) (t : ℕ) : Prop := ∀ f, Fo r α c f → (plc r α c t f).2 = H

/-- **The four kinds of a leader that has looked** beside a follower at rest on `H`, without a good view: `Below` its home line, place and target; at rest outside while some follower is off `H`; at its end, its target there or `Below`; or along its home line while all
followers are on `H`. -/
def Kind (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' : ℝ) (l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop :=
  (Below b' H (plc r α c t l') ∧ Below b' H (tgt r α c t l')) ∨ (0 < offs b' (plc r α c t l').1 ∧ tgt r α c t l' = plc r α c t l' ∧ ¬ AllOn r α c H t) ∨
    (plc r α c t l' = (b', H) ∧ (tgt r α c t l' = (b', H) ∨ Below b' H (tgt r α c t l'))) ∨ (AllOn r α c H t ∧ Along b' H (plc r α c t l') (tgt r α c t l'))

/-- A look of a leader gives it one of the four kinds. -/
theorem kind_look (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hl : r.Looks t l') (P : Beneath b' H (plc r α c t l')) (hg : Fo r α c g) (gH : At r α c H t g)
    (gH' : At r α c H (t + 1) g) (hS : ¬ Snd w.1.col (plc r α c t) l') (hE : r.EpochsBetween (goneEpochs J N) (t + 1) T) : Kind r α c b' l' H (t + 1) := by
  have D := O.duo
  have ht : t ≤ T := (Nat.le_succ t).trans (epochs_le hE)
  have e1 := (D.look hl).2.1
  have eA : AllOn r α c H (t + 1) ↔ AllOn r α c H t := by unfold AllOn; rw [e1]
  unfold Kind
  rw [eA, e1]
  by_cases hH : ∃ H, HomeX (plc r α c t) H
  · obtain ⟨H', hH⟩ := hH
    obtain rfl : H = H' := gH.1.symm.trans (hH.1 g (D.inner t hg))
    exact .inr (.inr (.inr ⟨fun f hf => hH.1 f (D.inner t hf), hH.2.1 b' l' (D.lead' t), look_home D hl hH⟩))
  rcases P.1.eq_or_lt with z | z
  · rcases (beneath_le P z.symm).lt_or_eq with y | y
    · refine .inl ⟨⟨P.1, .inl (by rw [← z, min_eq_right (by norm_num)]; linarith)⟩, ?_⟩
      rcases look_out O ht hl hH hS hg gH.1 P.1 P.2 with k | ⟨k1, k2, -⟩
      · exact .of_past k
      · exact ⟨by rw [k1]; exact P.1, .inl (by rw [k1, ← z, min_eq_right (by norm_num)]; linarith)⟩
    · have en : plc r α c t l' = (b', H) := Prod.ext (offs_inj D.b0' (z.symm.trans (offs_base D.b0').symm)) y
      exact .inr (.inr (.inl ⟨en, .inr (look_end O ht hl hH hS hg gH.1 en)⟩))
  · rcases look_out O ht hl hH hS hg gH.1 P.1 P.2 with k | ⟨-, -, k⟩
    · exact (gone_ends O hB hN hJ (by rw [e1]; exact ⟨z, P.2⟩) k hg gH' (by unfold goneEpochs at hE; exact hE)).elim
    have k := k z
    rcases below_or_line P with h | h
    · exact .inl ⟨h, by rw [k]; exact h⟩
    by_cases on : AllOn r α c H t
    · exact .inr (.inr (.inr ⟨on, h, by rw [k]; exact h, by rw [k]⟩))
    · exact .inr (.inl ⟨z, k, on⟩)

/-- **What the next lemmas ask of the run from `u` to `σ`**: both leaders are `Beneath` their home lines; no good view before `σ`; a follower rests on `H`; once all followers are on `H` they stay there; and at every time the followers are where they are at `σ`, or
not all of them are on `H` and at `σ` all are. -/
structure Calm (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (u σ : ℕ) : Prop where
  both : ∀ τ, u ≤ τ → τ ≤ σ → Both r α c b b' l l' H τ
  dark : Dark r α c u σ
  rest : ∃ g, Fo r α c g ∧ ∀ τ, u ≤ τ → τ ≤ σ → At r α c H τ g
  mono : ∀ τ, u ≤ τ → τ < σ → AllOn r α c H τ → AllOn r α c H (τ + 1)
  fix : ∀ τ, u ≤ τ → τ ≤ σ → (∀ f, Fo r α c f → plc r α c τ f = plc r α c σ f) ∨ (¬ AllOn r α c H τ ∧ AllOn r α c H σ)

theorem Calm.symm (h : Calm r α c b b' l l' H u σ) : Calm r α c b' b l' l H u σ := ⟨fun τ a1 a2 => (h.both τ a1 a2).symm, h.dark, h.rest, h.mono, h.fix⟩

theorem Calm.on (h : Calm r α c b b' l l' H u σ) (a : u ≤ t) (ht : AllOn r α c H t) : ∀ τ, t ≤ τ → τ ≤ σ → AllOn r α c H τ := by
  intro τ hτ
  induction τ, hτ using Nat.le_induction with
  | base => exact fun _ => ht
  | succ τ hτ ih => exact fun h' => h.mono τ (by omega) (by omega) (ih (by omega))

/-- `Below` its home line a leader stays, place and target. -/
theorem Calm.lo (h : Calm r α c b b' l l' H u σ) (O : Opn r α c e b b' l l' T) (σT : σ ≤ T) (a : u ≤ t) (h0 : Below b' H (plc r α c t l') ∧ Below b' H (tgt r α c t l')) :
    ∀ τ, t ≤ τ → τ ≤ σ → Below b' H (plc r α c τ l') ∧ Below b' H (tgt r α c τ l') := by
  have D := O.duo
  obtain ⟨g, hg, gH⟩ := h.rest
  intro τ hτ
  induction τ, hτ using Nat.le_induction with
  | base => exact fun _ => h0
  | succ τ hτ ih =>
    intro h'
    obtain ⟨i1, i2⟩ := ih (by omega)
    have g1 := (gH τ (by omega) (by omega)).1
    rcases D.one τ l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e1, e2]; exact ⟨i1.mix D.b0' i2 b0 b1, i2⟩
    rw [e1]
    refine ⟨i1, ?_⟩
    rcases look_out O (by omega) hl (i1.no_home D hg g1) (h.dark τ (by omega) (by omega) b' l' (D.lead' τ) hl) hg g1 i1.beneath.1 i1.beneath.2 with k | ⟨k1, k2, k3⟩
    · exact .of_past k
    rcases i1.1.eq_or_lt with z | z
    · have := i1.lt z.symm
      exact ⟨by rw [k1]; exact i1.1, .inl (by rw [k1, ← z, min_eq_right (by norm_num)]; linarith)⟩
    · rw [k3 z]; exact i1

/-- At rest outside while not all followers are on `H` a leader stays. -/
theorem Calm.out (h : Calm r α c b b' l l' H u σ) (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (goneEpochs J N) σ T) (a : u ≤ t)
    (h0 : 0 < offs b' (plc r α c t l').1 ∧ tgt r α c t l' = plc r α c t l') (hv : v ≤ σ) (off : ∀ τ, t ≤ τ → τ < v → ¬ AllOn r α c H τ) :
    ∀ τ, t ≤ τ → τ ≤ v → 0 < offs b' (plc r α c τ l').1 ∧ tgt r α c τ l' = plc r α c τ l' := by
  have D := O.duo
  have σT := epochs_le hE
  obtain ⟨g, hg, gH⟩ := h.rest
  intro τ hτ
  induction τ, hτ using Nat.le_induction with
  | base => exact fun _ => h0
  | succ τ hτ ih =>
    intro h'
    obtain ⟨i1, i2⟩ := ih (by omega)
    have g1 := gH τ (by omega) (by omega)
    have P := (h.both τ (by omega) (by omega)).p'
    rcases D.one τ l' with ⟨β, -, -, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e1, e2, i2, way_self]; exact ⟨i1, rfl⟩
    have nh : ¬ ∃ H, HomeX (plc r α c τ) H := fun ⟨H', hh⟩ => by
      obtain rfl : H = H' := g1.1.symm.trans (hh.1 g (D.inner τ hg))
      exact off τ hτ (by omega) fun f hf => hh.1 f (D.inner τ hf)
    rcases look_out O (by omega) hl nh (h.dark τ (by omega) (by omega) b' l' (D.lead' τ) hl) hg g1.1 P.1 P.2 with k | ⟨-, -, k⟩
    · have hE' := epochs_earlier (show τ + 1 ≤ σ by omega) hE
      unfold goneEpochs at hE'
      exact (gone_ends O hB hN hJ (by rw [e1]; exact ⟨i1, P.2⟩) k hg (gH (τ + 1) (by omega) (by omega)) hE').elim
    · rw [e1]; exact ⟨i1, k i1⟩

/-- **After one epoch a leader has one of the four kinds**, up to `σ`. -/
theorem Calm.kinds (h : Calm r α c b b' l l' H u σ) (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (goneEpochs J N) σ T) (E : r.Epoch u v) : ∀ τ, v ≤ τ → τ ≤ σ → Kind r α c b' l' H τ := by
  have D := O.duo
  have σT := epochs_le hE
  obtain ⟨g, hg, gH⟩ := h.rest
  obtain ⟨m, m1, m2, hm, -⟩ := look_first D E l'
  have look : ∀ τ, u ≤ τ → τ < σ → r.Looks τ l' → Kind r α c b' l' H (τ + 1) := fun τ a1 a2 hl =>
    kind_look O hB hN hJ hl (h.both τ a1 a2.le).p' hg (gH τ a1 a2.le) (gH _ (by omega) (by omega)) (h.dark τ a1 a2 b' l' (D.lead' τ) hl) (epochs_earlier (by omega) hE)
  have key : ∀ τ, m + 1 ≤ τ → τ ≤ σ → Kind r α c b' l' H τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun h' => look m m1 (by omega) hm
    | succ τ hτ ih =>
      intro h'
      have mo := h.mono τ (by omega) (by omega)
      have P := (h.both τ (by omega) (by omega)).p'
      rcases D.one τ l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -⟩
      swap
      · exact look τ (by omega) (by omega) hl
      rcases ih (by omega) with ⟨k1, k2⟩ | ⟨k1, k2, k3⟩ | ⟨k1, k2⟩ | ⟨k1, k2⟩
      · exact .inl (by rw [e1, e2]; exact ⟨k1.mix D.b0' k2 b0 b1, k2⟩)
      · have e3 : plc r α c (τ + 1) l' = plc r α c τ l' := by rw [e1, k2, way_self]
        have e4 : tgt r α c (τ + 1) l' = plc r α c τ l' := e2.trans k2
        by_cases on : AllOn r α c H (τ + 1)
        · rcases below_or_line P with q | q
          · exact .inl (by rw [e3, e4]; exact ⟨q, q⟩)
          · exact .inr (.inr (.inr ⟨on, by rw [e3, e4]; exact ⟨q, q, le_rfl⟩⟩))
        · exact .inr (.inl ⟨by rw [e3]; exact k1, e4.trans e3.symm, on⟩)
      · rcases k2 with k2 | k2
        · exact .inr (.inr (.inl ⟨by rw [e1, k1, k2, way_self], .inl (e2.trans k2)⟩))
        · rcases leave D.b0' k2 b0 b1 with q | q
          · exact .inr (.inr (.inl ⟨by rw [e1, k1]; exact q, .inr (by rw [e2]; exact k2)⟩))
          · exact .inl ⟨by rw [e1, k1]; exact q, by rw [e2]; exact k2⟩
      · exact .inr (.inr (.inr ⟨mo k1, by rw [e1, e2]; exact k2.mix D.b0' b0 b1⟩))
  exact fun τ a1 a2 => key τ (by omega) a2

/-- **No leader has an old target at the first good view, if it comes late.**  Both leaders are at their ends at `σ`, and the target of `l'` is `Below`.  At its last look, before `σ`, `l'` was at its end; the followers were at the same places, so it saw a service, a
homecoming, or some follower off `H`; and in the last case it had left the end since its look before. -/
theorem Calm.no_old (h : Calm r α c b b' l l' H u σ) (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (goneEpochs J N) σ T) (E₃ : r.Epoch u u₃) (E₄ : r.Epoch u₃ u₄) (E₅ : r.Epoch u₄ u₅) (h5 : u₅ ≤ σ)
    (hS : ∀ i, Snd w.1.col (plc r α c σ) i) (en : plc r α c σ l = (b, H)) (en' : plc r α c σ l' = (b', H)) (z : Below b' H (tgt r α c σ l')) : False := by
  have D := O.duo
  have σT := epochs_le hE
  obtain ⟨g, hg, gH⟩ := h.rest
  have s3 := E₃.1
  have s4 := E₄.1
  have s5 := E₅.1
  have o0 : offs b (plc r α c σ l).1 = 0 := by rw [en]; exact offs_base D.b0
  have o0' : offs b' (plc r α c σ l').1 = 0 := by rw [en']; exact offs_base D.b0'
  have nlo : ∀ τ, u ≤ τ → τ ≤ σ → ¬ (Below b H (plc r α c τ l) ∧ Below b H (tgt r α c τ l)) := fun τ a1 a2 k =>
    end_not_below (H := H) D.b0 (by rw [← en]; exact (h.symm.lo O.symm σT a1 k σ a2 le_rfl).1)
  have nlo' : ∀ τ, u ≤ τ → τ ≤ σ → ¬ (Below b' H (plc r α c τ l') ∧ Below b' H (tgt r α c τ l')) := fun τ a1 a2 k =>
    end_not_below (H := H) D.b0' (by rw [← en']; exact (h.lo O σT a1 k σ a2 le_rfl).1)
  -- both at their ends and the followers at the same places: a good view
  have bad : ∀ τ, u ≤ τ → τ < σ → r.Looks τ l' → (∀ f, Fo r α c f → plc r α c τ f = plc r α c σ f) → plc r α c τ l = (b, H) → plc r α c τ l' = (b', H) → False := fun τ a1 a2 hl hf h1 h2 => by
    have eq : plc r α c τ = plc r α c σ := funext fun j => by
      rcases SevenLastLeft.foll_or_lead D 0 j with hj | rfl | rfl
      · exact hf j hj
      · rw [h1, en]
      · rw [h2, en']
    exact h.dark τ a1 a2 b' l' (D.lead' τ) hl (by rw [eq]; exact hS l')
  obtain ⟨v, v1, v2, hl, e1, γ, -, -, e2⟩ := look_last D E₅ h5 l'
  have K' := h.kinds O hB hN hJ hE E₃ v (by omega) v2.le
  have K := h.symm.kinds O.symm hB.symm hN hJ hE E₃ v (by omega) v2.le
  by_cases on : AllOn r α c H v
  · have L' : SevenMixed.Line b' H (plc r α c v l') := by
      rcases K' with k | ⟨-, -, k⟩ | ⟨k, -⟩ | ⟨-, k⟩
      · exact (nlo' v (by omega) v2.le k).elim
      · exact (k on).elim
      · rw [k]; exact SevenMixed.Line.base b' H
      · exact k.1
    have L : SevenMixed.Line b H (plc r α c v l) := by
      rcases K with k | ⟨-, -, k⟩ | ⟨k, -⟩ | ⟨-, k⟩
      · exact (nlo v (by omega) v2.le k).elim
      · exact (k on).elim
      · rw [k]; exact SevenMixed.Line.base b H
      · exact k.1
    by_cases bb : (plc r α c v l).1 = b ∧ (plc r α c v l').1 = b'
    · refine bad v (by omega) v2 hl ((h.fix v (by omega) v2.le).resolve_right fun k => k.1 on) (Line.end_of D.b0 L (by rw [bb.1]; exact offs_base D.b0)) (Line.end_of D.b0' L' (by rw [bb.2]; exact offs_base D.b0'))
    · have hh : HomeX (plc r α c v) H := by
        refine ⟨fun f hf => on f (D.inner 0 hf), fun β p hp => ?_, ?_⟩
        · rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact L
          · exact L'
        · by_cases k : (plc r α c v l).1 = b
          · exact ⟨b', l', D.lead' v, fun k' => bb ⟨k, k'⟩⟩
          · exact ⟨b, l, D.lead v, k⟩
      have := (look_home D hl hh).1
      rw [e1] at this
      exact Line.not_below this z
  -- some follower was off `H`
  have hv : plc r α c v l' = (b', H) := by
    rcases K' with k | ⟨k1, k2, -⟩ | ⟨k, -⟩ | ⟨k, -⟩
    · exact (nlo' v (by omega) v2.le k).elim
    · exfalso
      have k3 := h.out O hB hN hJ hE (t := v) (v := v + 1) (by omega) ⟨k1, k2⟩ (by omega) (fun τ a1 a2 => by rw [show τ = v by omega]; exact on) (v + 1) (by omega) le_rfl
      have k4 : tgt r α c σ l' = plc r α c v l' := by rw [← e1, k3.2, (D.look hl).2.1]
      rw [k4, way_self] at e2
      rw [e2] at o0'
      exact k1.ne' o0'
    · exact k
    · exact (on k).elim
  by_cases σon : AllOn r α c H σ
  · obtain ⟨m, m1, m2, hm, d1, γ', -, -, d2⟩ := look_last D E₄ v1 l'
    have off : ¬ AllOn r α c H m := fun k => on (h.on (by omega) k v m2.le v2.le)
    have g1 := gH m (by omega) (by omega)
    have nh : ¬ ∃ H, HomeX (plc r α c m) H := fun ⟨H', hh⟩ => by
      obtain rfl : H = H' := g1.1.symm.trans (hh.1 g (D.inner m hg))
      exact off fun f hf => hh.1 f (D.inner m hf)
    have hS' := h.dark m (by omega) (by omega) b' l' (D.lead' m) hm
    have P := (h.both m (by omega) (by omega)).p'
    have tv : tgt r α c (m + 1) l' = (b', H) := by rw [d1, (D.look hl).1, hv]
    have ot : offs b' (tgt r α c (m + 1) l').1 = 0 := by rw [tv]; exact offs_base D.b0'
    rcases look_out O (by omega) hm nh hS' hg g1.1 P.1 P.2 with k | ⟨k1, k2, -⟩
    · exact k.1.ne' ot
    have o1 : offs b' (plc r α c m l').1 = 0 := k1.symm.trans ot
    have y : (plc r α c m l').2 = H := le_antisymm (beneath_le P o1) (by rw [tv] at k2; exact k2)
    have := look_end O (by omega) hm nh hS' hg g1.1 (Prod.ext (offs_inj D.b0' (o1.trans (offs_base D.b0').symm)) y)
    rw [tv] at this
    exact end_not_below D.b0' this
  · rcases K with k | ⟨k1, k2, -⟩ | ⟨k, -⟩ | ⟨k, -⟩
    · exact (nlo v (by omega) v2.le k).elim
    · have := h.symm.out O.symm hB.symm hN hJ hE (t := v) (v := σ) (by omega) ⟨k1, k2⟩ le_rfl (fun τ a1 a2 k => σon (h.on (by omega) k σ a2.le le_rfl)) σ v2.le le_rfl
      exact this.1.ne' o0
    · exact bad v (by omega) v2 hl ((h.fix v (by omega) v2.le).resolve_right fun k' => σon k'.2) k hv
    · exact on k

/-- **A late first good view with all followers at rest ends the start.** -/
theorem Calm.ends (h : Calm r α c b b' l l' H u σ) (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (goneEpochs J N) σ T) (E₃ : r.Epoch u u₃) (E₄ : r.Epoch u₃ u₄) (E₅ : r.Epoch u₄ u₅) (h5 : u₅ ≤ σ)
    (M : Mark r α c σ x y) (hp : Leads (plc r α c σ) β p) (hS : Snd w.1.col (plc r α c σ) p) (en : plc r α c σ l = (b, H)) (en' : plc r α c σ l' = (b', H))
    (rest : ∀ f, Fo r α c f → tgt r α c σ f = plc r α c σ f) : False := by
  have D := O.duo
  have σT := epochs_le hE
  have uσ : u ≤ σ := by have := E₃.1; have := E₄.1; have := E₅.1; omega
  have any := snd_any D M hp hS
  have P := h.both σ uσ le_rfl
  rcases end_tgt O σT en' P.z' with e' | e'
  swap
  · exact h.no_old O hB hN hJ hE E₃ E₄ E₅ h5 any en en' e'
  rcases end_tgt O.symm σT en P.z with e₁ | e₁
  swap
  · exact h.symm.no_old O.symm hB.symm hN hJ hE E₃ E₄ E₅ h5 any en' en e₁
  refine rest_over O σT M hp hS (funext fun j => ?_)
  rcases SevenLastLeft.foll_or_lead D 0 j with hj | rfl | rfl
  · exact rest j hj
  · rw [e₁, en]
  · rw [e', en']

/-! ## 6. Late there is no first good view, and none stays away -/

/-- **The case that `q` alone may have moved**, `q` in the half of `l'`. -/
theorem late_one (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (P : ∀ τ, u₁ ≤ τ → τ ≤ σ → Both r α c b b' l l' H τ) (dk : Dark r α c u₁ σ) (C : Pick r α c b' g k q)
    (F : ∀ τ, u₁ ≤ τ → τ ≤ σ → Holds r α c H g k q τ) (rest : ∀ i, Fo r α c i → i ≠ q → ∀ τ, u₁ ≤ τ → τ ≤ σ → tgt r α c τ i = plc r α c τ i)
    (one : ∀ i, Fo r α c i → i ≠ q → ∀ τ, u₁ ≤ τ → τ ≤ σ → (plc r α c τ i).2 = H → w.1.col i = w.1.col g)
    (E₂ : r.Epoch u₁ u₂) (E₃ : r.Epoch u₂ u₃) (E₄ : r.Epoch u₃ u₄) (E₅ : r.Epoch u₄ u₅) (h5 : u₅ ≤ σ)
    (hp : Leads (plc r α c σ) β p) (hS : Snd w.1.col (plc r α c σ) p) (en : plc r α c σ l = (b, H)) (en' : plc r α c σ l' = (b', H))
    (rows : ∀ f, Fo r α c f → (plc r α c σ f).2 = H ∨ (plc r α c σ f).2 = rowOf w.1.col H f)
    (hE : r.EpochsBetween (shutEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) σ T) : False := by
  have D := O.duo
  have σT := epochs_le hE
  have s2 := E₂.1
  have s3 := E₃.1
  have s4 := E₄.1
  have s5 := E₅.1
  have hEg : r.EpochsBetween (goneEpochs J N) σ T := epochs_fewer hE (by unfold shutEpochs; omega)
  have hq := C.1.foll.2.2
  have Fσ := F σ (by omega) le_rfl
  have M := mark_of C.1 Fσ C.2
  have cst : ∀ i, Fo r α c i → i ≠ q → ∀ τ, u₁ ≤ τ → τ ≤ σ → plc r α c τ i = plc r α c σ i := fun i hi iq τ a1 a2 =>
    (const_from D (rest i hi iq) τ a1 a2).trans (const_from D (rest i hi iq) σ (by omega) le_rfl).symm
  have qH : (plc r α c σ q).2 = H := by
    refine (rows q hq).resolve_right fun h => ?_
    obtain ⟨a1, -⟩ := abs_le.1 Fσ.2.2.1.1
    have kg : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col q) := by exact_mod_cast rk_pos (mem_palette w.1.col q)
    rw [h] at a1; unfold rowOf row at a1; linarith
  have look : ∀ v, u₁ ≤ v → v < σ → r.Looks v q → _ := fun v a1 a2 hl =>
    q_look O (by omega) C (F v a1 a2.le) (P v a1 a2.le).p'.1 hl (fun i hi iq => by rw [cst i hi iq v a1 a2.le]; exact rows i hi) (fun i hi iq => one i hi iq v a1 a2.le)
  have g3 : (∀ f, Fo r α c f → ∀ τ, u₂ ≤ τ → τ ≤ σ → tgt r α c τ f = plc r α c τ f) → False := fun R => by
    have co : ∀ τ, u₂ ≤ τ → τ ≤ σ → ∀ f, Fo r α c f → plc r α c τ f = plc r α c σ f := fun τ a1 a2 f hf =>
      (const_from D (R f hf) τ a1 a2).trans (const_from D (R f hf) σ (by omega) le_rfl).symm
    exact Calm.ends (u := u₂) ⟨fun τ a1 a2 => P τ (by omega) a2, dk.mono s2 le_rfl, ⟨g, C.1.foll.1, fun τ a1 a2 => (F τ (by omega) a2).1⟩,
      fun τ a1 a2 h f hf => by rw [co (τ + 1) (by omega) (by omega) f hf, ← co τ a1 a2.le f hf]; exact h f hf, fun τ a1 a2 => .inl (co τ a1 a2)⟩ O hB hN hJ hEg E₃ E₄ E₅ h5 M hp hS en en'
      fun f hf => R f hf σ (by omega) le_rfl
  by_cases h1 : ∃ v, (u₁ ≤ v ∧ v < σ) ∧ (∀ i, Fo r α c i → i ≠ q → (plc r α c v i).2 = H ∧ w.1.col i = w.1.col g) ∧ NextToBase (plc r α c 0) q ∧ ∃ p, (p = l ∨ p = l') ∧ w.1.col p = w.1.col g
  · -- `q` was once a caller
    obtain ⟨v, ⟨v1, v2⟩, ot, nb, ca⟩ := h1
    have S : Single r α c l l' H g q σ := ⟨fun i hi iq => by
      have h := (ot i hi iq).1
      rw [cst i hi iq v v1 v2.le] at h
      exact ⟨⟨h, by rw [rest i hi iq σ (by omega) le_rfl]; exact h⟩, (ot i hi iq).2⟩, Fσ.2.2.1, ca⟩
    by_cases old : (tgt r α c σ q).2 = H
    swap
    · exact S.ends O n8 hB hN hJ C Fσ nb qH old (P σ (by omega) le_rfl) en en' hE
    -- all followers rest, on `H`
    have Pσ := P σ (by omega) le_rfl
    rcases end_tgt O σT en' Pσ.z' with e' | e'
    swap
    · exact low_ends O hB hN hJ ⟨g, k, q, C.1, Fσ, C.2⟩ Pσ.p' e' hEg
    rcases end_tgt O.symm σT en Pσ.z with e₁ | e₁
    · refine rest_over O σT M hp hS (funext fun j => ?_)
      rcases SevenLastLeft.foll_or_lead D 0 j with hj | rfl | rfl
      · by_cases jq : j = q
        · rw [jq]; exact Prod.ext (aim_col D σ hq) (old.trans qH.symm)
        · exact rest j hj jq σ (by omega) le_rfl
      · rw [e₁, en]
      · rw [e', en']
    rcases e₁.1.eq_or_lt with z | z
    · exact S.low O n8 hB hN hJ C.1.foll.1 C.1.own.2.2 ⟨en', e'⟩ ⟨⟨by rw [en]; exact offs_base D.b0, z.symm⟩, by rw [en], e₁.lt z.symm⟩ (epochs_fewer hE (by unfold shutEpochs; omega))
    · exact past_half O.symm hB.symm hN hJ (S.half D n8 C.1.own.2.2) Pσ.p (past_of_below e₁ z) (epochs_fewer hE (by unfold shutEpochs; omega))
  -- every look of `q` is a stay or a way to `H`
  have look' : ∀ v, u₁ ≤ v → v < σ → r.Looks v q → tgt r α c (v + 1) q = plc r α c v q ∨ ((∀ i, Fo r α c i → i ≠ q → (plc r α c v i).2 = H ∧ w.1.col i = w.1.col g) ∧
      ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ (tgt r α c (v + 1) q).2 = (plc r α c v q).2 + β * (H - (plc r α c v q).2)) := fun v a1 a2 hl => by
    refine (look v a1 a2 hl).imp id fun ⟨ot, β, s, b0, b1, ez, hs⟩ => ⟨ot, β, b0, b1, ?_⟩
    have : s = 0 := by_contra fun h => h1 ⟨v, ⟨a1, a2⟩, ot, hs h⟩
    rw [ez, this, add_zero]
  by_cases h2 : ∃ v, (u₁ ≤ v ∧ v < σ) ∧ ∀ i, Fo r α c i → i ≠ q → (plc r α c v i).2 = H
  · obtain ⟨v, ⟨v1, v2⟩, ot⟩ := h2
    have ot' : ∀ τ, u₁ ≤ τ → τ ≤ σ → ∀ i, Fo r α c i → i ≠ q → (plc r α c τ i).2 = H := fun τ a1 a2 i hi iq => by
      rw [cst i hi iq τ a1 a2, ← cst i hi iq v v1 v2.le]; exact ot i hi iq
    have aim : ∀ τ, u₂ ≤ τ → τ ≤ σ → (plc r α c τ q).2 = H → (tgt r α c τ q).2 = H := fun τ a1 a2 h => by
      obtain ⟨m, m1, m2, hm, d1, γ, g0, g1, d2⟩ := look_last D E₂ a1 q
      rcases look' m m1 (by omega) hm with k | ⟨-, β, b0, b1, k⟩
      · rw [← d1, k, way_self] at d2
        rw [← d1, k, ← d2]; exact h
      · rw [d1] at k
        have d3 : (plc r α c τ q).2 = (plc r α c m q).2 + γ * ((tgt r α c τ q).2 - (plc r α c m q).2) := congrArg Prod.snd d2
        rw [h, k] at d3
        rw [k]; exact back_to g1 b0 b1 d3.symm
    have onσ : AllOn r α c H σ := fun f hf => by
      by_cases fq : f = q
      · rw [fq]; exact qH
      · exact ot' σ (by omega) le_rfl f hf fq
    refine Calm.ends (u := u₂) ⟨fun τ a1 a2 => P τ (by omega) a2, dk.mono s2 le_rfl, ⟨g, C.1.foll.1, fun τ a1 a2 => (F τ (by omega) a2).1⟩, fun τ a1 a2 h f hf => ?_, fun τ a1 a2 => ?_⟩
      O hB hN hJ hEg E₃ E₄ E₅ h5 M hp hS en en' fun f hf => ?_
    · by_cases fq : f = q
      · subst fq
        have k1 := h f hf
        have k2 := aim τ a1 a2.le k1
        rcases D.one τ f with ⟨β, -, -, d1, -⟩ | ⟨-, -, d1, -⟩
        · rw [d1]; show (plc r α c τ f).2 + β * ((tgt r α c τ f).2 - (plc r α c τ f).2) = H; rw [k1, k2]; ring
        · rw [d1]; exact k1
      · exact ot' (τ + 1) (by omega) (by omega) f hf fq
    · by_cases k : (plc r α c τ q).2 = H
      · refine .inl fun f hf => ?_
        by_cases fq : f = q
        · rw [fq]; exact Prod.ext ((D.column τ hq).trans (D.column σ hq).symm) (k.trans qH.symm)
        · exact cst f hf fq τ (by omega) a2
      · exact .inr ⟨fun h => k (h q hq), onσ⟩
    · by_cases fq : f = q
      · rw [fq]; exact Prod.ext (aim_col D σ hq) ((aim σ (by omega) le_rfl qH).trans qH.symm)
      · exact rest f hf fq σ (by omega) le_rfl
  · refine g3 fun f hf => ?_
    by_cases fq : f = q
    · subst fq
      exact rest_from D E₂ fun τ a1 a2 hl => (look' τ a1 a2 hl).resolve_right fun k => h2 ⟨τ, ⟨a1, a2⟩, fun i hi iq => (k.1 i hi iq).1⟩
    · exact fun τ a1 a2 => rest f hf fq τ (by omega) a2

/-- **The first good view of a leader cannot come after five epochs.** -/
theorem Guard.late {K : ℕ → Prop} (G : Guard r α c b b' l l' H T K) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K0 : K s) (B0 : Both r α c b b' l l' H s)
    (dk : Dark r α c s σ) (hE₀ : r.EpochsBetween 5 s σ) (hp : Leads (plc r α c σ) β p) (hS : Snd w.1.col (plc r α c σ) p) (en : plc r α c σ l = (b, H)) (en' : plc r α c σ l' = (b', H))
    (rows : ∀ f, Fo r α c f → (plc r α c σ f).2 = H ∨ (plc r α c σ f).2 = rowOf w.1.col H f)
    (hE : r.EpochsBetween (shutEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) σ T) : False := by
  have D := O.duo
  have σT := epochs_le hE
  obtain ⟨u₁, E₁, u₂, E₂, u₃, E₃, u₄, E₄, u₅, E₅, h5⟩ := hE₀
  have h5 : u₅ ≤ σ := h5
  have s1 := E₁.1
  have s2 := E₂.1
  have s3 := E₃.1
  have s4 := E₄.1
  have s5 := E₅.1
  have run := fun τ a1 a2 => (G.run O K0 B0 σT dk τ a1 a2).1
  rcases G.sort O σT run E₁ E₂ with R | ⟨g, k, q, C, F, rest, one⟩
  · obtain ⟨g, hg, gH⟩ := G.rest
    obtain ⟨x, y, M⟩ := G.mark σ (run σ (by omega) le_rfl).1
    have co : ∀ τ, u₂ ≤ τ → τ ≤ σ → ∀ f, Fo r α c f → plc r α c τ f = plc r α c σ f := fun τ a1 a2 f hf =>
      (const_from D (R f hf) τ a1 a2).trans (const_from D (R f hf) σ (by omega) le_rfl).symm
    exact Calm.ends (u := u₂) ⟨fun τ a1 a2 => (run τ (by omega) a2).2, dk.mono (by omega) le_rfl, ⟨g, hg, fun τ a1 a2 => gH τ (run τ (by omega) a2).1⟩,
      fun τ a1 a2 h f hf => by rw [co (τ + 1) (by omega) (by omega) f hf, ← co τ a1 a2.le f hf]; exact h f hf, fun τ a1 a2 => .inl (co τ a1 a2)⟩ O hB hN hJ (epochs_fewer hE (by unfold shutEpochs; omega))
      E₃ E₄ E₅ h5 M hp hS en en' fun f hf => R f hf σ (by omega) le_rfl
  · rcases C with C | C
    · exact late_one O.symm n8 hB.symm hN hJ (fun τ a1 a2 => (run τ (by omega) a2).2.symm) (dk.mono s1 le_rfl) C (fun τ a1 a2 => F τ (by omega) a2) rest one E₂ E₃ E₄ E₅ h5 hp hS en' en rows hE
    · exact late_one O n8 hB hN hJ (fun τ a1 a2 => (run τ (by omega) a2).2) (dk.mono s1 le_rfl) C (fun τ a1 a2 => F τ (by omega) a2) rest one E₂ E₃ E₄ E₅ h5 hp hS en en' rows hE

/-- The epochs after which a good view has come. -/
def darkEpochs (n κ : ℕ) (ρ B : ℝ) (J N S : ℕ) : ℕ := 2 + ((J + (N + 2 + 1) + 1) + ((1 + (J + (N + 2 + 1) + 1)) + shutEpochs n κ ρ B J N S))

/-- One homecoming at `t` with only `q` under way, `q` in the half of `l'`. -/
theorem dark_one (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (P : ∀ τ, u₁ ≤ τ → τ ≤ T → Both r α c b b' l l' H τ) (dk : Dark r α c u₁ (T + 1)) (C : Pick r α c b' g k q)
    (F : ∀ τ, u₁ ≤ τ → τ ≤ T → Holds r α c H g k q τ) (rest : ∀ i, Fo r α c i → i ≠ q → ∀ τ, u₁ ≤ τ → τ ≤ T → tgt r α c τ i = plc r α c τ i)
    (one : ∀ i, Fo r α c i → i ≠ q → ∀ τ, u₁ ≤ τ → τ ≤ T → (plc r α c τ i).2 = H → w.1.col i = w.1.col g)
    (E₂ : r.Epoch u₁ u₂) (ut : u₂ ≤ t) (hH : HomeX (plc r α c t) H) (old : (tgt r α c t q).2 ≠ H) (hE₁ : r.EpochsBetween (1 + (J + (N + 2 + 1) + 1)) t T₁)
    (hE : r.EpochsBetween (shutEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) T₁ T) : False := by
  have D := O.duo
  have tT₁ := epochs_le hE₁
  have T₁T := epochs_le hE
  have s2 := E₂.1
  have hq := C.1.foll.2.2
  have on : ∀ τ, u₁ ≤ τ → τ ≤ T → ∀ i, Fo r α c i → i ≠ q → (plc r α c τ i).2 = H := fun τ a1 a2 i hi iq => by
    rw [const_from D (rest i hi iq) τ a1 a2, ← const_from D (rest i hi iq) t (by omega) (by omega)]; exact hH.1 i (D.inner t hi)
  obtain ⟨m, m1, m2, hm, d1, γ, g0, g1, d2⟩ := look_last D E₂ ut q
  have qH := hH.1 q (D.inner t hq)
  obtain ⟨nb, ca⟩ : NextToBase (plc r α c 0) q ∧ ∃ p, (p = l ∨ p = l') ∧ w.1.col p = w.1.col g := by
    rcases q_look O (by omega) C (F m m1 (by omega)) (P m m1 (by omega)).p'.1 hm (fun i hi iq => .inl (on m m1 (by omega) i hi iq)) (fun i hi iq => one i hi iq m m1 (by omega)) with
      k | ⟨-, β, s, b0, b1, k, ks⟩
    · rw [← d1, k, way_self] at d2
      exact absurd (by rw [← d1, k, ← d2]; exact qH) old
    · refine ks fun s0 => old ?_
      rw [d1, s0, add_zero] at k
      have d3 : (plc r α c t q).2 = (plc r α c m q).2 + γ * ((tgt r α c t q).2 - (plc r α c m q).2) := congrArg Prod.snd d2
      rw [qH, k] at d3
      rw [k]; exact back_to g1 b0 b1 d3.symm
  refine single_home O n8 hB hN hJ (fun τ a1 a2 => ⟨fun i hi iq => ?_, (F τ (by omega) (by omega)).2.2.1, ca⟩) C (fun τ a1 a2 => F τ (by omega) (by omega)) (fun τ a1 a2 => P τ (by omega) (by omega))
    (dk.mono (by omega) (by omega)) hH nb old hE₁ hE
  have h := on τ (by omega) (by omega) i hi iq
  exact ⟨⟨h, by rw [rest i hi iq τ (by omega) (by omega)]; exact h⟩, one i hi iq τ (by omega) (by omega) h⟩

/-- **A run without a good view is over in time**, homecomings or not. -/
theorem Guard.dark_ends {K : ℕ → Prop} (G : Guard r α c b b' l l' H T K) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K0 : K s) (B0 : Both r α c b b' l l' H s)
    (dk : Dark r α c s (T + 1)) (hE : r.EpochsBetween (darkEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) s T) : False := by
  have D := O.duo
  unfold darkEpochs at hE
  obtain ⟨u₂, ⟨u₁, E₁, u₂', E₂, h2⟩, hE⟩ := epochs_add 2 hE
  have h2 : u₂' ≤ u₂ := h2
  obtain ⟨T₁, hE₁, hE⟩ := epochs_add _ hE
  have uT₁ := epochs_le hE₁
  have T₁T := epochs_le hE
  have s1 := E₁.1
  have s2 := E₂.1
  have run := fun τ a1 a2 => (G.run O K0 B0 le_rfl (dk.mono le_rfl (Nat.le_succ T)) τ a1 a2).1
  obtain ⟨g₀, hg₀, gH⟩ := G.rest
  by_cases hh : ∃ τ, u₂ ≤ τ ∧ τ ≤ T₁ ∧ ∃ H, HomeX (plc r α c τ) H
  swap
  · exact SevenLastHomeAlone.blind_over (g := g₀) (y := H) (v := u₂) (O.mono T₁T) hB hN hJ hg₀ (fun τ a1 a2 h => hh ⟨τ, a1, a2, h⟩)
      (fun τ a1 a2 hl => dk τ (by omega) (by omega) b' l' (D.lead' τ) hl) (fun τ a1 a2 => gH τ (run τ (by omega) (by omega)).1) hE₁
  obtain ⟨τ, a1, a2, H', hH⟩ := hh
  have τT : τ ≤ T := by omega
  obtain ⟨i1, P⟩ := run τ (by omega) τT
  obtain rfl : H = H' := (gH τ i1).1.symm.trans (hH.1 g₀ (D.inner τ hg₀))
  have hEτ := epochs_earlier a2 hE
  have pl : ∀ f, Fo r α c f → (plc r α c τ f).2 = H := fun f hf => hH.1 f (D.inner τ hf)
  have all : AllAt r α c H τ → False := fun A => by
    have some : ¬ (Sinks b H (plc r α c τ l) (tgt r α c τ l) ∧ Sinks b' H (plc r α c τ l') (tgt r α c τ l')) := fun ⟨h, h'⟩ => by
      obtain ⟨β, m, hm, off⟩ := hH.2.2
      rcases D.third hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact off (offs_inj D.b0 (h.1.1.trans (offs_base D.b0).symm))
      · exact off (offs_inj D.b0' (h'.1.1.trans (offs_base D.b0').symm))
    obtain ⟨v, v1, v2, h | h⟩ := meet O n8 hB hN hJ A P.p P.p' ((lead_kind O.symm τT hH P.z).imp id (Or.imp And.left And.left)) ((lead_kind O τT hH P.z').imp id (Or.imp And.left And.left)) some
      (epochs_fewer hEτ (by unfold shutEpochs; omega) : r.EpochsBetween (dropEpochs J N) τ T)
    · exact dk v (by omega) (by omega) b' l' (D.lead' v) h.1.1 h.1.2
    · exact dk v (by omega) (by omega) b l (D.lead v) h.1.1 h.1.2
  rcases G.sort O le_rfl run E₁ E₂ with R | ⟨g, k, q, C, F, rest, one⟩
  · exact all fun f hf => ⟨pl f hf, by rw [R f hf τ (by omega) τT]; exact pl f hf⟩
  by_cases old : (tgt r α c τ q).2 = H
  · refine all fun f hf => ⟨pl f hf, ?_⟩
    by_cases fq : f = q
    · rw [fq]; exact old
    · rw [rest f hf fq τ (by omega) τT]; exact pl f hf
  obtain ⟨T₂, hE₂, hE₃⟩ := epochs_add _ hEτ
  rcases C with C | C
  · exact dark_one O.symm n8 hB.symm hN hJ (fun τ a1 a2 => (run τ (by omega) a2).2.symm) (dk.mono s1 le_rfl) C (fun τ a1 a2 => F τ (by omega) a2) rest one E₂ (by omega) hH old hE₂ hE₃
  · exact dark_one O n8 hB hN hJ (fun τ a1 a2 => (run τ (by omega) a2).2) (dk.mono s1 le_rfl) C (fun τ a1 a2 => F τ (by omega) a2) rest one E₂ (by omega) hH old hE₂ hE₃

/-! ## 7. Both leaders `Beneath` their home lines -/

/-- **`GoodOld` within five epochs after `s`**, and `σ` is the first time that a leader has a good view.  The target of each leader is the end of its home line, where it is; or it is `Below` the line, and then its half does not hold `H` with two colours. -/
structure SoonOld (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (s σ : ℕ) : Prop where
  good : GoodOld r α c b b' l l' H s σ
  soon : ¬ r.EpochsBetween 5 s σ
  first : Dark r α c s σ
  lead : tgt r α c σ l = (b, H) ∨ (Below b H (tgt r α c σ l) ∧ ¬ Split r α c b H σ)
  lead' : tgt r α c σ l' = (b', H) ∨ (Below b' H (tgt r α c σ l') ∧ ¬ Split r α c b' H σ)

/-- The epochs of `firm_soon`. -/
def soonEpochs (n κ : ℕ) (ρ B : ℝ) (J N S : ℕ) : ℕ := darkEpochs n κ ρ B J N S + shutEpochs n κ ρ B J N S

/-- **Both leaders `Beneath` their home lines, and `Firm`**: over in time, or `SoonOld`.  So `Swing` is left out, and an old target can meet a service only within five epochs. -/
theorem firm_soon (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (F : Firm r α c b b' H s)
    (p : Beneath b H (plc r α c s l)) (z : Beneath b H (tgt r α c s l)) (p' : Beneath b' H (plc r α c s l')) (z' : Beneath b' H (tgt r α c s l'))
    (hE : r.EpochsBetween (soonEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) s T) : ∃ σ ≤ T, SoonOld r α c b b' l l' H s σ := by
  have D := O.duo
  unfold soonEpochs at hE
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  have T₁T := epochs_le hE₂
  have O₁ := O.mono T₁T
  obtain ⟨K, K0, G⟩ := guard_of O₁ F
  have B0 : Both r α c b b' l l' H s := ⟨p, z, p', z'⟩
  by_cases hex : ∃ σ, (s ≤ σ ∧ σ ≤ T₁) ∧ ∃ β p, Leads (plc r α c σ) β p ∧ r.Looks σ p ∧ Snd w.1.col (plc r α c σ) p
  swap
  · exact (G.dark_ends O₁ n8 hB hN hJ K0 B0 (fun τ a1 a2 β p h1 h2 h3 => hex ⟨τ, ⟨a1, by omega⟩, β, p, h1, h2, h3⟩) hE₁).elim
  obtain ⟨⟨a1, a2⟩, β, m, hm, hl, hS⟩ := Nat.find_spec hex
  have first := fun τ (h : τ < Nat.find hex) => Nat.find_min hex h
  generalize Nat.find hex = σ at *
  have dk : Dark r α c s σ := fun τ c1 c2 β p h1 h2 h3 => first τ c2 ⟨⟨c1, by omega⟩, β, p, h1, h2, h3⟩
  obtain ⟨⟨Kσ, P⟩, way⟩ := G.run O₁ K0 B0 a2 dk σ a1 le_rfl
  obtain ⟨g, hg, gH⟩ := G.rest
  obtain ⟨x, y, M⟩ := G.mark σ Kσ
  obtain ⟨m1, m2⟩ := M.level D.symm hm hS hg (gH σ Kσ).1 P.p
  obtain ⟨m3, m4⟩ := M.level D hm hS hg (gH σ Kσ).1 P.p'
  have rows : ∀ f, Fo r α c f → (plc r α c σ f).2 = H ∨ (plc r α c σ f).2 = rowOf w.1.col H f := fun f hf => (SevenLastCaseOne.half_own D (plc r α c 0 f).1).elim (m2 f hf) (m4 f hf)
  have σT := a2.trans T₁T
  have hE₃ := epochs_earlier a2 hE₂
  have hEg : r.EpochsBetween (goneEpochs J N) σ T := epochs_fewer hE₃ (by unfold shutEpochs; omega)
  refine ⟨σ, σT, ⟨⟨a1, G.firm σ Kσ, ⟨P.p, P.p'⟩, ⟨P.z, P.z'⟩, way⟩, ⟨m1, m3⟩, ⟨β, m, hm, hl, hS⟩, rows, ?_⟩, fun h => ?_, dk, ?_, ?_⟩
  · by_contra h
    push Not at h
    exact rest_over O σT M hm hS (funext h)
  · obtain ⟨K', K0', G'⟩ := guard_of O F
    exact G'.late O n8 hB hN hJ K0' B0 dk h hm hS m1 m3 rows hE₃
  · exact (end_tgt O.symm σT m1 P.z).imp id fun k => ⟨k, fun S => low_ends O.symm hB.symm hN hJ S P.p k hEg⟩
  · exact (end_tgt O σT m3 P.z').imp id fun k => ⟨k, fun S => low_ends O hB hN hJ S P.p' k hEg⟩

/-- **After `Swing` the start is over in time, or `SoonOld` comes**: `Swing` is no residual of its own. -/
theorem swing_soon (h : Swing r α c b b' l l' H s t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hE : r.EpochsBetween (soonEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T) : ∃ σ ≤ T, SoonOld r α c b b' l l' H t σ :=
  firm_soon O n8 hB hN hJ h.under.firm h.under.place.1 h.under.aim.1 h.under.place.2 h.under.aim.2 hE

/-! ## 8. What is left of `EndServed`, and of case B with both leaders home -/

/-- **`EndServed`, with `SoonOld` in place of `GoodOld` or `Swing`.** -/
structure EndSoon (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (τ T : ℕ) : Prop where
  left : EndLeft r α c b b' l l' H τ T
  sunk : Sunk r α c b b' l l' H τ T
  both : Beneath b H (plc r α c τ l) → Beneath b H (tgt r α c τ l) → Firm r α c b b' H τ →
    ∃ σ ≤ T, SoonOld r α c b b' l l' H τ σ ∧ Sunk r α c b b' l l' H σ T ∧ Sunk r α c b' b l' l H σ T

/-- **`EndSoon` is contained in `EndServed`.** -/
theorem EndSoon.endServed (h : EndSoon r α c b b' l l' H τ T) : EndServed r α c b b' l l' H τ T :=
  ⟨h.left, h.sunk, fun p z F => (h.both p z F).imp fun _ k => ⟨k.1, .inl k.2.1.good, k.2.2⟩⟩

/-- The epochs of `endSoon_of`. -/
def closeEpochs (n κ : ℕ) (ρ B : ℝ) (J N S : ℕ) : ℕ := soonEpochs n κ ρ B J N S + (goneEpochs J N + keptEpochs J N S)

/-- `EndLeft` at `τ`, and `closeEpochs` from `τ` on: over in time, or `EndSoon`. -/
theorem endSoon_of (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : EndLeft r α c b b' l l' H τ T)
    (hE : r.EpochsBetween (closeEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) τ T) : EndSoon r α c b b' l l' H τ T := by
  have D := O.duo
  unfold closeEpochs at hE
  refine ⟨h, sunk_of O n8 hB hN hJ (epochs_fewer hE (Nat.le_add_left _ _)), fun p z F => ?_⟩
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  have TT := epochs_le hE₂
  have P' : Beneath b' H (plc r α c τ l') ∧ Beneath b' H (tgt r α c τ l') := by rw [h.home.1, h.home.2]; exact ⟨beneath_end b' H D.b0', beneath_end b' H D.b0'⟩
  obtain ⟨σ, h1, h2⟩ := firm_soon (O.mono TT) n8 hB hN hJ F p z P'.1 P'.2 hE₁
  have hE₃ := epochs_earlier h1 hE₂
  exact ⟨σ, h1.trans TT, h2, sunk_of O n8 hB hN hJ hE₃, sunk_of O.symm n8 hB.symm hN hJ hE₃⟩

/-- **What is left of `MeetsServed`.** -/
structure MeetsSoon (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (s τ T : ℕ) : Prop where
  meets : Meets r α c b b' l l' H s τ
  ends : EndSoon r α c b b' l l' H τ T ∨ EndSoon r α c b' b l' l H τ T

/-- **`MeetsSoon` is contained in `MeetsServed`.** -/
theorem MeetsSoon.meetsServed (h : MeetsSoon r α c b b' l l' H s τ T) : MeetsServed r α c b b' l l' H s τ T := ⟨h.meets, h.ends.imp EndSoon.endServed EndSoon.endServed⟩

/-- The epochs of `meetsSoon_of`. -/
def joinEpochs (n κ : ℕ) (ρ B : ℝ) (J N S : ℕ) : ℕ := meetEpochs n κ ρ B J N S + closeEpochs n κ ρ B J N S

/-- **`Meets`: over in time, or `MeetsSoon`.** -/
theorem meetsSoon_of (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hH : HomeX (plc r α c s) H) (h : Meets r α c b b' l l' H s τ)
    (hE : r.EpochsBetween (joinEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) τ T) : MeetsSoon r α c b b' l l' H s τ T := by
  unfold joinEpochs at hE
  have hE₂ := epochs_fewer hE (Nat.le_add_left _ _)
  exact ⟨h, (meets_left O n8 hB hN hJ hH h (epochs_fewer hE (Nat.le_add_right _ _))).ends.imp (fun k => endSoon_of O n8 hB hN hJ k hE₂) fun k => endSoon_of O.symm n8 hB.symm hN hJ k hE₂⟩

/-- **What is left of `FollServed`**: the same, with `MeetsSoon`. -/
structure FollSoon (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (s T : ℕ) : Prop where
  old : OldFoll r α c b b' l l' H s
  aim : Past b H (tgt r α c s l) → ¬ HalfHolds r α c b H s
  why : Ended r α c b b' l l' s T ∨ ∃ τ ≤ T, ((∃ g, Fo r α c g ∧ (tgt r α c s g).2 = H) ∧ MeetsSoon r α c b b' l l' H s τ T) ∨
    ((∀ f, Fo r α c f → (tgt r α c s f).2 ≠ H) ∧ Back r α c b b' l l' s τ)

/-- **`FollSoon` is contained in `FollServed`.** -/
theorem FollSoon.follServed (h : FollSoon r α c b b' l l' H s T) : FollServed r α c b b' l l' H s T :=
  ⟨h.old, h.aim, h.why.imp id fun ⟨τ, h1, h2⟩ => ⟨τ, h1, h2.imp (fun h => ⟨h.1, h.2.meetsServed⟩) id⟩⟩

/-- `FollServed` up to `T₁`, and `joinEpochs` more: over in time, or `FollSoon`. -/
theorem follSoon_of (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : FollServed r α c b b' l l' H s T₁)
    (hE : r.EpochsBetween (joinEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) T₁ T) : FollSoon r α c b b' l l' H s T := by
  have h1 := epochs_le hE
  refine ⟨h.old, h.aim, h.why.imp (fun h => h.mono le_rfl h1) fun ⟨τ, a1, a2⟩ => ⟨τ, a1.trans h1, a2.imp (fun a => ⟨a.1, ?_⟩) id⟩⟩
  exact meetsSoon_of O n8 hB hN hJ h.old.1.home a.2.meets (epochs_earlier a1 hE)

/-- **What is left of `OutServed`**: the same, with `FollSoon`. -/
structure OutSoon (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t T : ℕ) : Prop where
  old : OutLess r α c b b' l l' X t
  back : ∃ u σ, (t ≤ u ∧ u < σ ∧ σ ≤ T) ∧ LastRise r α c u ∧
    ((∃ H, FollSoon r α c b b' l l' H σ T ∨ OldLead r α c b b' l l' H σ T) ∧ (∀ v, t ≤ v → v < σ → r.Looks v l' → ¬ ∃ H, HomeX (plc r α c v) H) ∧ ¬ r.EpochsBetween 3 t σ ∨
      Falsely r α c b b' l l' σ T ∧ ¬ TwoIn r α c b)

/-- **`OutSoon` is contained in `OutServed`.** -/
theorem OutSoon.outServed (h : OutSoon r α c b b' l l' X t T) : OutServed r α c b b' l l' X t T := by
  obtain ⟨u, σ, h1, h2, h3⟩ := h.back
  exact ⟨h.old, u, σ, h1, h2, h3.imp (fun ⟨⟨H, h3⟩, h4⟩ => ⟨⟨H, h3.imp (fun h => h.follServed) id⟩, h4⟩) id⟩

/-- `OutServed` up to `T₁`, and `joinEpochs` more: over in time, or `OutSoon`. -/
theorem outSoon_of (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : OutServed r α c b b' l l' X t T₁)
    (hE : r.EpochsBetween (joinEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) T₁ T) : OutSoon r α c b b' l l' X t T := by
  have hT := epochs_le hE
  obtain ⟨u, σ, ⟨h1, h2, h3⟩, h4, h5⟩ := h.back
  refine ⟨h.old, u, σ, ⟨h1, h2, h3.trans hT⟩, h4, ?_⟩
  rcases h5 with ⟨⟨H, h5⟩, h6⟩ | ⟨⟨H, h5, h6, τ, h7, h8, h9⟩, h10⟩
  · exact .inl ⟨⟨H, h5.imp (fun h => follSoon_of O n8 hB hN hJ h hE) fun h => oldLead_mono h hT⟩, h6⟩
  · exact .inr ⟨⟨H, h5, h6, τ, h7, h8.trans hT, h9⟩, h10⟩

/-- **The residual of case B with both leaders home**, for the leader `l'` whose target is off its base column: `OutSoon`, or `InLess` as it is. -/
def HomeSoon (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t T : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (OutSoon r α c b b' l l' X t T ∨ SevenLastHomeInRest.InLess r α c b b' l l' X t)

/-- **`HomeSoon` is contained in `HomeServed`.** -/
theorem HomeSoon.homeServed (h : HomeSoon r α c b b' l l' t T) : HomeServed r α c b b' l l' t T := by
  obtain ⟨X, R, h⟩ := h
  exact ⟨X, R, h.imp OutSoon.outServed id⟩

/-- The epochs of `over_or_homeSoon`. -/
def wholeEpochs (n κ : ℕ) (ρ B : ℝ) (J N S : ℕ) : ℕ := allEpochs n κ ρ B J N S + joinEpochs n κ ρ B J N S

/-- **Case B with both leaders home**, even `n ≥ 8`, any colours: over in time, or `HomeSoon` for one of the leaders. -/
theorem over_or_homeSoon (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (wholeEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T) :
    (∃ v ≤ T, Over r α c v) ∨ HomeSoon r α c b b' l l' t T ∨ HomeSoon r α c b' b l' l t T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  unfold wholeEpochs at hE
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  rcases over_or_homeServed D n8 hF hB hN hJ K st first St home home' off hE₁ with ⟨v, hv, h⟩ | ⟨X, R, h⟩ | ⟨X, R, h⟩
  · exact .inl ⟨v, hv.trans (epochs_le hE₂), h⟩
  · exact .inr (.inl ⟨X, R, h.imp (fun h => outSoon_of O n8 hB hN hJ h hE₂) id⟩)
  · exact .inr (.inr ⟨X, R, h.imp (fun h => outSoon_of O.symm n8 hB.symm hN hJ h hE₂) id⟩)

end time
end SevenLastHomeOutSwing
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
