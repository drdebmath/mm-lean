module

public import MobilityMatters.Survey.Separation.Async.SevenLastBareCloseJoin

@[expose] public section

/-!
# Even teams, two colours: `BareCloseJoinOut` as a condition on one state

Hub task 8047, after 8010 (`SevenLastBareCloseJoin.lean`) and 8031 (`SevenLastBareCloseIn.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the
asynchronous scheduler (ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result**: item (1) of the task is done; items (2) and (3) are open.  The residual is not shown to end, and no run
that is never over is given.

**The state.**  At the first last step `t` after a rest both leaders are exactly on their base columns, and the target of `l'` is outside; `X` is a level that is read at `t`.  `BareCloseJoinOut` says this, and that later a last signal lifts a follower and `l'` is called
home at a *homecoming* (`HomeX`: all followers at one height, the leaders on their home lines, not both at their ends).

**Base.**  Only `SevenLastBareCloseJoin.lean` is imported.  `SevenLastBareCloseIn.lean` would exceed the closure of the task; of its facts only `bareCloseIn_twins` is needed, and it is proved again (`bareCloseOut_exact`).

## Results

1. **A condition on one state** (`bareCloseOut_iff`).  In an open run with enough epochs to come, `BareCloseJoinOut` at a first last step `t` holds if and only if `BareCloseOutLeft` holds, a condition on places and targets at `t` alone: `OutLess`, no two followers are
   `BareApart` (these two are `BareCloseOutState`), and not `BareCloseOutStuck`.
2. **`BareCloseOutStuck` is over in time** (`over_of_bareCloseOutStuck`), any number of colours.  *Twins* at `h` are two free followers of the half of `l'`, of one colour, that rest at `h`.  *Stuck*: there are twins, and some follower has place and target both more than
   `1/4` below `h`, or it is in the half of `l'` and has both more than `1/4` above `h`.
3. **With twins at `t`** the homecoming is at their height, they still rest there, and `l` goes in along its home line or is exactly at its end (`bareCloseOut_met`).  The case of `Called` in which every follower has an old target is gone.
4. **For `n ≥ 16` there are always twins** (`bareCloseOut_sixteen`), at `X - 3/2` or at `X - 5/2`, the two rows under `X`, and `l'` is at most `3/4` above them.  A follower of the half of `l'` that is more than `1/4` above the twins then has only followers strictly
   under the twins between its column and the base (`bareCloseOut_under`).
5. **`BareClose` is over in time or `BareCloseOut`** (`over_or_bareCloseOut`), in which every condition is one on the state at `t`; it is contained in `BareCloseJoin`, or the start is over (`BareCloseOut.join`).

**What is smaller.**  As a condition on a state `BareCloseOutLeft` has one more clause than `BareCloseOutState`, and what the clause takes out is over in time.  Inside an open run with these epochs the two conditions and `BareCloseJoinOut` agree at `t`, by result 1.  It is not
shown that a run reaches a `BareCloseOutStuck` state that is otherwise in the residual.

## Why

* **Twins rest as long as `l'` is not inside** (`BareCloseOutTwins.keeps`).  A twin that reads a final phase sees the other one exactly on its row, because that one is free.  So it reads its own colour, and as it is free too, it is exactly on its row and stays.  Signals for the
  half of `l'` need `l'` inside.
* **The twins fix the level.**  Any third robot sees them exactly on their row (`bareCloseOut_exact`), so it reads the one level for which `h` is the row of their colour.  A follower within `1/4` of the row of another colour is `3/4` or more from `h`, and it goes to at most `1/4` from
  that row.  So it does not change its side of `h` (`BareCloseOutSide.next`).
* **No old target behind a high follower** (`bareCloseOut_rests`).  At the last call of a follower each nearer one was on its row, and since then it is more than `3/4` under `l'`.  In the residual `l'` is at `X - 3/4` or lower.
* **One follower of the first colour** (`bareCloseOut_first`).  Of two free ones on their rows in the half of `l'` the farther one rests, and a follower of the second colour near its row makes this pair `BareApart`.
* **Sixteen.**  At least `n - 5` followers are free and on their rows, so at least four in the half of `l'`.  Either three of them have the second colour, and the two farther ones rest by `bareCloseJoin_aim`; or all have the first colour, and the farther ones rest by
  `bareCloseOut_rests`.

## Status table

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases).  *Open* is `O : Opn … T` (*Duo*, a frame at the start, not over up to `T`), with *Now* `ht : t ≤ T`.  *Eight* is `n8 : 8 ≤ n`.  *Two* is `card`
(exactly two colours).  *Frame* is `hF`.  *Low* is `hH : Low` and `hN : H + 6 κ + 9 + 2 δ/α ≤ N δ/α`, `κ` the number of colours; *Bounds* is *Low* and `hJ : H + 8 κ + 10 ≤ J δ/α`.  *Rooted* is `K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from `s` on
before `t`).  *Home* is `home`, `home'` (both leaders on their base columns at `t`).  *Read* is `R : Reads r α c t X`.  *Past* is `P : Past` (from the last rest to `t`).  *Team* is `h` or `tm : Team` (one state).  *Side* is `o` (`l'` is not inside at `t`), *Out* is `o'` or
`out'` (the target of `l'` is outside at `t`).  *Twins* is `W : BareCloseOutTwins` at `t`.  `hE`, `hE'`, `hE''` are numbers of epochs, named in the last column.

| Statement | Hypotheses | Status |
|---|---|---|
| `bareCloseOut_exact` | *Team*, `ho` (`n` even), `n6 : 6 ≤ n`, `hb` (a base), `V : Views` of `i`, `hg`, `hh`, `gh`, `gi`, `hi'` (two others of one half), `hc` (one colour), `eq` (one height over the row) | PROVED, one view; it repeats `bareCloseIn_twins` |
| `bareCloseOut_half` | *Team*, `ho`, `hn : 2 k + 2 ≤ n`, `hb` | PROVED, a count |
| `bareCloseOut_mix` | `s0`, `s1`, `h1`, `h2` | PROVED, numbers |
| `bareCloseOut_look` | *Open*, *Now*, *Side*, `hj` (`j` is a follower), `hl` (it looks) | PROVED, one look, also at a homecoming |
| `BareCloseOutTwins.symm` | *Twins* | PROVED |
| `BareCloseOutTwins.seen` | *Twins*, *Duo*, *Eight*, *Team*, `V : Views` of `j`, `jf`, `jg` (`j` is no twin) | PROVED, one view |
| **`BareCloseOutTwins.keeps`** | *Twins*, *Open*, *Now*, *Side*, `hl` (`f` looks) | PROVED, one look, any colours |
| `BareCloseOutTwins.stays`; `BareCloseOutTwins.next` | *Twins*, *Open*, *Now*, *Side* | PROVED, one event |
| `bareCloseOut_lead` | *Open*, *Side*, *Out*, `no` (`l'` does not look at a homecoming at `t`) | PROVED, one event |
| `BareCloseOutTwins.lasts` | *Twins*, *Open*, *Side*, *Out*; for each `σ ≤ T`: `l'` does not look at a homecoming before `σ` | PROVED, over time, any colours |
| **`BareCloseOutSide.next`** | `S : BareCloseOutSide` of `j`, *Twins*, *Open*, *Eight*, *Now*, *Side*, `hj` | PROVED, one event, any colours |
| `BareCloseOutSide.no_home` | `S`, *Twins*, `hj` | PROVED, one state |
| `BareCloseOutStuck.lasts` | `S : BareCloseOutStuck`, *Open*, *Eight*, *Side*, *Out* | PROVED, over time, any colours |
| **`over_of_bareCloseOutStuck`** | *Duo*, *Eight*, *Frame*, *Bounds*, *Home*, *Out*, `S : BareCloseOutStuck`, `hE`; not *Two*, not *Rooted*, no last step at `t` | PROVED: over in time; `SevenLastHomeOutBack.outEpochs` |
| `bareCloseOut_state` | `h : BareCloseJoinOut` | PROVED: `BareCloseOutState` |
| **`BareCloseOutState.join`** | `h : BareCloseOutState`, *Duo*, *Eight*, *Frame*, *Bounds*, *Two*, *Rooted*, `hE`, `hE'`, *Home*, *Read* | PROVED: over in time or `BareCloseJoinOut`; `lateEpochs` from `t` to `T₁`, `fallEpochs` from `T₁` to `T` |
| **`bareCloseOut_iff`** | *Open*, *Eight*, *Bounds*, *Two*, *Rooted*, `hE`, `hE'`, `hE''`, *Home*, *Read* | PROVED: `BareCloseJoinOut ↔ BareCloseOutLeft`; as before, and `outEpochs` from `t` to `T` |
| **`bareCloseOut_met`** | *Open*, `home'`, `M : OutMet`, *Twins* | PROVED, over time, any colours |
| **`bareCloseOut_rests`** | *Past*, *Open*, *Eight*, *Low*, `hE`, `hf`, `hg`, `nr` (`f`, `g` in the half of `l'`, `g` nearer), `lv` (`l'` is at most `3/4` above `g`) | PROVED, over time, any colours; `SevenLooseReturn.outEpochs` |
| `bareCloseOut_first` | *Past*, *Open*, *Eight*, *Low*, `hE`, `L : BareCloseOutState`, `hf`, `hg` (`OnRow`), `of`, `og` (in the half of `l'`), `rf`, `rg` (rank 1), `hk`, `rk1`, `yk` (`k` of a higher rank, at most `1/4` above its row) | PROVED: `f = g`; the same |
| `bareCloseOut_low` | `L : OutLeft`, `hf`, `hg` (`OnRow`), `fg`, `hc` (one colour) | PROVED, one state |
| `bareCloseOut_under` | *Past*, *Open*, *Eight*, *Low*, `hE`, `no : ¬ BareCloseOutStuck`, *Twins*, `lv` (`l'` at most `3/4` above them), `hj`, `hi`, `nr` (`i` nearer than `j`), `up` (`j` more than `1/4` above them) | PROVED: `i` is under the twins; the same |
| **`bareCloseOut_sixteen`** | *Past*, *Open*, `n16 : 16 ≤ n`, *Low*, `hE`, *Two*, *Home*, *Read*, `L : BareCloseOutState` | PROVED; the same |
| **`over_or_bareCloseOut`** | *Duo*, *Eight*, *Frame*, *Bounds*, *Two*, `h : BareClose` up to `T₁`, `hE` from `T₁` to `T` | PROVED, over time; `bareCloseOutEpochs`; `BareCloseOut` is OPEN |
| **`BareCloseOut.join`** | `h : BareCloseOut`, *Duo*, *Eight*, *Frame*, *Bounds*, *Two*, `hE` from `T₁` to `T₂`, `hE'` from `T₂` to `T` | PROVED: over in time, or `BareCloseJoin`; `lateEpochs`, `fallEpochs` |
| `BareCloseOutTwins`, `BareCloseOutSide`, `BareCloseOutStuck`, `BareCloseOutState`, `BareCloseOutLeft`, `BareCloseOut`, `bareCloseOutEpochs` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.

**Not covered here.**

* **`BareCloseOutLeft`**, two colours, every even `n ≥ 8`: not shown to end, nor to be impossible, and no run with it is given.  This is item (2).
* For `n` from 8 to 14 twins need not exist, and nothing is said of the states without them beyond `BareCloseOutState`.  For `n ≥ 16` there are twins, and what follows their homecoming is open.
* No run is given that reaches `BareCloseOutStuck`, so it is not known whether that clause takes out a state that occurs.
* **`BareCloseJoinIn`** is still named in `BareCloseOut`.  `SevenLastBareCloseIn.bareCloseIn_not` refutes it in open runs, but the two theorems are not joined here, because of the closure.
* **The composed statement from a start**, item (3): `SevenLastBareAstray.start_or_bareClose` leads to `BareClose` and `over_or_bareCloseOut` goes on from there, but importing that file too gives a closure of more than 245.
* `OutNext` of `SevenLastHomeOutStaleStart.lean`, which also goes on from `OutCalled`, is not joined, for the same reason.
* If the targets of both leaders are off their base columns, `BareCloseOut` is stated for one of them only, as `BareClose` is.
* **Three or more colours** for results 1, 4 and 5; a start that is not `RestRooted`; a start with a leader outside; what a run does after the case that is left.
* The numbers of epochs are sums, not claimed to be sharp.
* `n = 4` and `n = 6`; odd teams; what comes after the start is over (`Over` is not separation).
* So the correctness of the program for even teams stays open, and so does the headline row for Theorem 2.  The printed program of the paper is not formalised here.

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

namespace SevenLastBareCloseOut

open SevenSpan (plc tgt)
open SevenSeenService (halfOf mem_half)
open SevenLastFalls (Views)
open SevenOver (HomeX)
open SevenMixed (Duo)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of)
open SevenLooseInner (LastStep)
open SevenLooseReturn (LastRise)
open SevenLastOutsideOld (RestRooted)
open SevenRowGroups (offs_base)
open SevenReturns (offs_mix offs_inj)
open SevenLastHomeStrip (Reads Free)
open SevenLastHomeJoin (OutLeft OnRow)
open SevenLastHomeInRest (Past)
open SevenLastHomeOutLess (Fo)
open SevenLastHomeOutBack (Homeward lateEpochs)
open SevenLastHomeOutDropped (OutMet fallEpochs)
open SevenLastJoined (Stop Astray)
open SevenLastBareAstray (BareApart BareOut BareClose)
open SevenLastBareCloseJoin (BareCloseJoinOut BareCloseJoinIn BareCloseJoin bareCloseJoinEpochs)

/-! ## 1. One view, and the size of a half -/

section view

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {β X : ℝ} {i g h' : Fin n} {a : Fin m}

/-- **Two followers of one half, of one colour and at one height, are exactly on their row in every view of a third robot**: both cannot be the closest one for the same leader.  The statement of `SevenLastBareCloseIn.bareCloseIn_twins`,
proved again because that file cannot be imported here. -/
theorem bareCloseOut_exact (h : Team x col e) (ho : ¬ Odd n) (n6 : 6 ≤ n) (hb : Base n β) (V : Views col x i a X) (hg : g ∈ halfOf x β) (hh : h' ∈ halfOf x β) (gh : g ≠ h') (gi : g ≠ i) (hi' : h' ≠ i)
    (hc : col g = col h') (eq : gap col x X g = gap col x X h') : gap col x X g = 0 := by
  by_contra h0
  obtain ⟨fg, og⟩ := mem_half.1 hg
  obtain ⟨fh, oh⟩ := mem_half.1 hh
  obtain ⟨γ₁, o₁, a1, -, a2, a3, -⟩ := (V.others g gi fg).2 h0
  obtain ⟨γ₂, o₂, b1, -, b2, b3, -⟩ := (V.others h' hi' fh).2 (by rw [← eq]; exact h0)
  have two : ∀ {γ}, Base n γ → γ = β ∨ γ = -β := fun hγ => by
    rcases (base_even ho).1 hb with h1 | h1 <;> rcases (base_even ho).1 hγ with h2 | h2 <;> rw [h1, h2] <;> simp
  have same : γ₁ = γ₂ := by
    rw [← eq] at b2
    rcases a2 with ⟨s1, s2⟩ | ⟨s1, s2⟩ <;> rcases b2 with ⟨t1, t2⟩ | ⟨t1, t2⟩
    · exact (own_unique a1.1 hb (h.onCol fg) s2 og).trans (own_unique b1.1 hb (h.onCol fh) t2 oh).symm
    · exact absurd s1 t1.not_gt
    · exact absurd s1 t1.not_gt
    · rw [(two a1.1).resolve_left fun h => s2 (by rw [h]; exact og), (two b1.1).resolve_left fun h => t2 (by rw [h]; exact oh)]
  rw [← same] at b3
  have eq := le_antisymm (a3 h' hi' fh hc.symm) (b3 g gi fg hc)
  have b0 := SevenRowGroups.ne_zero h.n5 ho hb
  have key : |(x g).1 - β| = |(x h').1 - β| := by
    rcases two a1.1 with h1 | h1
    · rw [h1] at eq; exact eq
    · rw [h1] at eq
      have h3 : 0 ≤ (x g).1 * β := og
      have h4 : 0 ≤ (x h').1 * β := oh
      rcases abs_eq_abs.1 eq with h2 | h2
      · rw [show (x g).1 = (x h').1 by linarith]
      · exfalso
        have h5 : (x g).1 * β + (x h').1 * β = -(2 * (β * β)) := by
          have : (x g).1 = -(2 * β) - (x h').1 := by linarith
          rw [this]; ring
        have := mul_self_pos.2 b0
        linarith
  exact gh ((SevenLooseCut.fan_of h ho n6 hb b0).key g hg h' hh key)

/-- A half has at least `k` followers if `2 k + 2 ≤ n`. -/
theorem bareCloseOut_half (h : Team x col e) (ho : ¬ Odd n) {k : ℕ} (hn : 2 * k + 2 ≤ n) (hb : Base n β) : k ≤ (halfOf x β).card := by
  have hh : half n = ((n : ℝ) - 1) / 2 := rfl
  have hr : 2 * (k : ℝ) + 2 ≤ n := by exact_mod_cast hn
  have key : ∃ g : Fin k → ℕ, Function.Injective g ∧ ∀ j, g j < n ∧ ¬ Base n ((g j : ℝ) - half n) ∧ Own β ((g j : ℝ) - half n) := by
    rcases (base_even ho).1 hb with rfl | rfl
    · refine ⟨fun j => n - (k + 1) + j, fun j j' h1 => Fin.ext (by simp only at h1; omega), fun j => ?_⟩
      obtain ⟨y, hy⟩ : ∃ y, y = n - (k + 1) + (j : ℕ) := ⟨_, rfl⟩
      have hj := j.isLt
      have a1 : n ≤ y + (k + 1) := by omega
      have a2 : y + 2 ≤ n := by omega
      have a1 : (n : ℝ) ≤ y + (k + 1) := by exact_mod_cast a1
      have a2 : (y : ℝ) + 2 ≤ n := by exact_mod_cast a2
      have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      simp only [← hy]
      refine ⟨by omega, ?_, ?_⟩
      · rw [base_even ho, hh]; rintro (e | e) <;> linarith
      · unfold Own; rw [hh]; exact mul_nonneg (by linarith) (by linarith)
    · refine ⟨fun j => 1 + j, fun j j' h1 => Fin.ext (by simp only at h1; omega), fun j => ?_⟩
      obtain ⟨y, hy⟩ : ∃ y, y = 1 + (j : ℕ) := ⟨_, rfl⟩
      have hj := j.isLt
      have a1 : 1 ≤ y := by omega
      have a2 : y ≤ k := by omega
      have a1 : (1 : ℝ) ≤ y := by exact_mod_cast a1
      have a2 : (y : ℝ) ≤ k := by exact_mod_cast a2
      simp only [← hy]
      refine ⟨by omega, ?_, ?_⟩
      · rw [base_even ho, hh]; rintro (e | e) <;> linarith
      · unfold Own; rw [hh]; exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  obtain ⟨g, hg, hi⟩ := key
  choose f hf ef using fun j => h.foll_at (hi j).1 (hi j).2.1
  have inj : Function.Injective f := fun j j' h1 => hg (by
    have := (ef j).symm.trans ((congrArg (fun y => (x y).1) h1).trans (ef j'))
    exact_mod_cast (by linarith : (g j : ℝ) = g j'))
  have := Finset.card_le_card (show Finset.univ.image f ⊆ halfOf x β from fun y hy => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
    exact mem_half.2 ⟨hf j, by rw [ef j]; exact (hi j).2.2⟩)
  rwa [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin] at this

/-- A point between two heights under `μ` is under `μ`. -/
theorem bareCloseOut_mix {y q μ s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) (h1 : y < μ) (h2 : q < μ) : y + s * (q - y) < μ := by
  rcases le_total q y with h | h
  · nlinarith [mul_nonneg s0 (sub_nonneg.2 h)]
  · nlinarith [mul_nonneg (sub_nonneg.2 s1) (sub_nonneg.2 h)]

end view

/-! ## 2. Twins: two resting followers that fix the height of every homecoming -/

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f g i j k : Fin w.1.n} {s s₀ t σ T T₁ T₂ N J : ℕ} {H X h : ℝ}

/-- **Twins at the height `h`**, a condition on places and targets at one time: two free followers of the half of `l'`, of one colour, that rest at `h`. -/
structure BareCloseOutTwins (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' f g : Fin w.1.n) (h : ℝ) (t : ℕ) : Prop where
  ne : f ≠ g
  free : Free (plc r α c t) w.1.col b b' l l' f
  free' : Free (plc r α c t) w.1.col b b' l l' g
  own : Own b' (plc r α c t f).1
  own' : Own b' (plc r α c t g).1
  hue : w.1.col f = w.1.col g
  rest : (plc r α c t f).2 = h ∧ (tgt r α c t f).2 = h
  rest' : (plc r α c t g).2 = h ∧ (tgt r α c t g).2 = h

theorem BareCloseOutTwins.symm (W : BareCloseOutTwins r α c b b' l l' f g h t) : BareCloseOutTwins r α c b b' l l' g f h t :=
  ⟨W.ne.symm, W.free', W.free, W.own', W.own, W.hue.symm, W.rest', W.rest⟩

/-- **The follower `j` stays on one side of `h`**, place and target: both more than `1/4` below, or `j` is in the half of `l'` and both are more than `1/4` above. -/
def BareCloseOutSide (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' : ℝ) (j : Fin w.1.n) (h : ℝ) (t : ℕ) : Prop :=
  ((plc r α c t j).2 < h - 1 / 4 ∧ (tgt r α c t j).2 < h - 1 / 4) ∨ (Own b' (plc r α c t j).1 ∧ h + 1 / 4 < (plc r α c t j).2 ∧ h + 1 / 4 < (tgt r α c t j).2)

/-- **Twins, and a follower that stays on one side of them.**  A condition on one state. -/
def BareCloseOutStuck (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop :=
  ∃ f g h j, BareCloseOutTwins r α c b b' l l' f g h t ∧ Inner w.1.n (plc r α c t j).1 ∧ BareCloseOutSide r α c b' j h t

/-- **One look of a follower while `l'` is not inside**, also at a homecoming: it stays; or no leader is outside and it reads a final phase; or it obeys a signal of `l`. -/
theorem bareCloseOut_look (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (o : 0 ≤ offs b' (plc r α c t l').1) (hj : Inner w.1.n (plc r α c t j).1) (hl : r.Looks t j) :
    tgt r α c (t + 1) j = plc r α c t j ∨
      (Team (plc r α c t) w.1.col e ∧ ∃ a X, Views w.1.col (plc r α c t) j a X ∧ ∃ β s : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ (tgt r α c (t + 1) j).2 = (plc r α c t j).2 + β * (row X (rk (palette w.1.col) a) + s - (plc r α c t j).2) ∧
        |s| ≤ 1 / 4 ∧ (s ≠ 0 → ∃ β p, Leads (plc r α c t) β p ∧ w.1.col p = a ∧ ∀ k, k ≠ j → Foll w.1.n (plc r α c t k).1 → w.1.col k = a → |(plc r α c t j).1 - β| ≤ |(plc r α c t k).1 - β|)) ∨
      (¬ Own b' (plc r α c t j).1 ∧ (tgt r α c (t + 1) j).2 ≤ (plc r α c t j).2) := by
  have D := O.duo
  obtain ⟨-, -, hT⟩ := D.look hl
  rcases lt_or_ge 0 (offs b (plc r α c t l).1) with z | z
  · exact .inl (SevenLastInsideOld.out_still O ht hj hT (D.lead t) z)
  rcases lt_or_ge 0 (offs b' (plc r α c t l').1) with z' | z'
  · exact .inl (SevenLastInsideOld.out_still O ht hj hT (D.lead' t) z')
  have tm := SevenLastMono.team_in D z z'
  have nh : ¬ ∃ H, HomeX (plc r α c t) H := by
    rintro ⟨H, -, h2, β, p, hp, hne⟩
    have h3 := (h2 β p hp).1.1
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne (offs_inj D.b0 ((le_antisymm z h3).trans (offs_base D.b0).symm))
    · exact hne (offs_inj D.b0' ((le_antisymm z' h3).trans (offs_base D.b0').symm))
  exact (SevenLastBareAstray.bare_look O ht nh o hj hl).imp id (Or.imp (fun h => ⟨tm, h⟩) id)

/-- In a view of a third robot the twins are exactly on their row. -/
theorem BareCloseOutTwins.seen (W : BareCloseOutTwins r α c b b' l l' f g h t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (tm : Team (plc r α c t) w.1.col e) {a : Fin w.1.m} (V : Views w.1.col (plc r α c t) j a X)
    (jf : f ≠ j) (jg : g ≠ j) : h = X - ((rk (palette w.1.col) (w.1.col f) : ℝ) + 1 / 2) := by
  have h1 := bareCloseOut_exact tm D.even (by omega) (D.lead' t).1 V (mem_half.2 ⟨W.free.1.foll, W.own⟩) (mem_half.2 ⟨W.free'.1.foll, W.own'⟩) W.ne jf jg W.hue
    (by unfold gap rowOf; rw [W.rest.1, W.rest'.1, W.hue])
  unfold gap rowOf row at h1
  rw [W.rest.1] at h1
  linarith

/-- **A twin keeps its height when it looks**, any number of colours: its twin is free, so exactly on its row; then it reads its own colour, and as a free follower it is exactly on its row too. -/
theorem BareCloseOutTwins.keeps (W : BareCloseOutTwins r α c b b' l l' f g h t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (o : 0 ≤ offs b' (plc r α c t l').1) (hl : r.Looks t f) :
    (tgt r α c (t + 1) f).2 = h := by
  have D := O.duo
  rcases bareCloseOut_look O ht o W.free.1 hl with h1 | ⟨-, a, X, V, β, s, b0, b1, hz, hs, hs'⟩ | ⟨h1, -⟩
  · rw [h1]; exact W.rest.1
  · have low : ∀ {β p}, Leads (plc r α c t) β p → w.1.col f = w.1.col p → ∃ k, Inner w.1.n (plc r α c t k).1 ∧ w.1.col k = w.1.col p ∧ |(plc r α c t k).1 - β| < |(plc r α c t f).1 - β| := fun {β p} hp hc => by
      by_contra h2
      push Not at h2
      rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [W.free.2.1 ⟨hc, h2⟩, W.free.2.2 ⟨hc, h2⟩]
    have g0 : gap w.1.col (plc r α c t) X g = 0 := by
      by_contra h0
      obtain ⟨β, p, hp, hc, -, cl, -⟩ := (V.others g W.ne.symm W.free'.1.foll).2 h0
      obtain ⟨k₀, k1, k2, k3⟩ := low hp (W.hue.trans hc.symm)
      have near : ∀ k, Inner w.1.n (plc r α c t k).1 → w.1.col k = w.1.col p → |(plc r α c t g).1 - β| ≤ |(plc r α c t k).1 - β| := fun k hk hkc => by
        by_cases hkf : k = f
        · rw [hkf]
          exact (cl k₀ (fun h => by rw [h] at k3; exact lt_irrefl _ k3) k1.foll (k2.trans hc)).trans k3.le
        · exact cl k hkf hk.foll (hkc.trans hc)
      rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [W.free'.2.1 ⟨hc.symm, near⟩, W.free'.2.2 ⟨hc.symm, near⟩]
    have ha : a = w.1.col f := by
      have h1 := abs_le.1 V.own.1
      unfold gap rowOf row at g0
      unfold row at h1
      rw [W.rest'.1, ← W.hue] at g0
      rw [W.rest.1] at h1
      exact SevenLastFalls.rk_close V.mem (mem_palette _ _) (abs_lt.2 ⟨by linarith [h1.1, h1.2], by linarith [h1.1, h1.2]⟩)
    subst ha
    have no : ¬ ∃ β p, Leads (plc r α c t) β p ∧ w.1.col p = w.1.col f ∧ ∀ k, k ≠ f → Foll w.1.n (plc r α c t k).1 → w.1.col k = w.1.col f → |(plc r α c t f).1 - β| ≤ |(plc r α c t k).1 - β| := by
      rintro ⟨β, p, hp, hc, cl⟩
      obtain ⟨k₀, k1, k2, k3⟩ := low hp hc.symm
      exact absurd (cl k₀ (fun h => by rw [h] at k3; exact lt_irrefl _ k3) k1.foll (k2.trans hc)) (not_le.2 k3)
    have h1 : (plc r α c t f).2 - row X (rk (palette w.1.col) (w.1.col f)) = 0 := by
      by_contra h0
      obtain ⟨β, p, hp, hc, -, cl⟩ := V.own.2 h0
      exact no ⟨β, p, hp, hc, cl⟩
    have h2 : s = 0 := by
      by_contra h0
      exact no (hs' h0)
    rw [hz, h2, add_zero, show row X (rk (palette w.1.col) (w.1.col f)) - (plc r α c t f).2 = 0 by linarith, mul_zero, add_zero]
    exact W.rest.1
  · exact absurd W.own h1

/-- One event: a twin rests at `h` also after it. -/
theorem BareCloseOutTwins.stays (W : BareCloseOutTwins r α c b b' l l' f g h t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (o : 0 ≤ offs b' (plc r α c t l').1) :
    (plc r α c (t + 1) f).2 = h ∧ (tgt r α c (t + 1) f).2 = h := by
  rcases O.duo.one t f with ⟨β, -, -, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · rw [e1, e2]
    exact ⟨by show (plc r α c t f).2 + β * ((tgt r α c t f).2 - (plc r α c t f).2) = _; rw [W.rest.1, W.rest.2]; ring, W.rest.2⟩
  · rw [e1]; exact ⟨W.rest.1, W.keeps O ht o hl⟩

/-- **One event while `l'` is not inside: twins stay twins**, at the same height. -/
theorem BareCloseOutTwins.next (W : BareCloseOutTwins r α c b b' l l' f g h t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (o : 0 ≤ offs b' (plc r α c t l').1) : BareCloseOutTwins r α c b b' l l' f g h (t + 1) := by
  have D := O.duo
  have fr : ∀ {k}, Free (plc r α c t) w.1.col b b' l l' k → Free (plc r α c (t + 1)) w.1.col b b' l l' k := fun {k} hk =>
    ⟨D.inner (t + 1) hk.1, fun h => hk.2.1 ((SevenLastHomeWide.same D t (t + 1)).nearest hk.1 h), fun h => hk.2.2 ((SevenLastHomeWide.same D t (t + 1)).nearest hk.1 h)⟩
  exact ⟨W.ne, fr W.free, fr W.free', by rw [D.column (t + 1) W.free.1]; exact W.own, by rw [D.column (t + 1) W.free'.1]; exact W.own', W.hue, W.stays O ht o, W.symm.stays O ht o⟩

/-- One event for `l'` on its way out, if it does not look at a homecoming. -/
theorem bareCloseOut_lead (O : Opn r α c e b b' l l' T) (o : 0 ≤ offs b' (plc r α c t l').1) (o' : 0 < offs b' (tgt r α c t l').1) (no : r.Looks t l' → ¬ ∃ H, HomeX (plc r α c t) H) :
    0 ≤ offs b' (plc r α c (t + 1) l').1 ∧ 0 < offs b' (tgt r α c (t + 1) l').1 := by
  have D := O.duo
  rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e0, e1, -⟩
  · rw [e1, e2]
    refine ⟨?_, o'⟩
    show 0 ≤ offs b' (_ + β * (_ - _))
    rw [offs_mix D.b0']
    nlinarith [mul_nonneg b0 o'.le, mul_nonneg (sub_nonneg.2 b1) o]
  · rw [e1]
    rw [e0] at o'
    exact ⟨o, (lt_min (by norm_num) o').trans_le (D.bad_mono hl ⟨no hl, SevenMixed.out_not_snd (D.lead' t) o' D.b0' l'⟩).1⟩

/-- **Twins rest until `l'` looks at a homecoming**, any number of colours. -/
theorem BareCloseOutTwins.lasts (W : BareCloseOutTwins r α c b b' l l' f g h t) (O : Opn r α c e b b' l l' T) (o : 0 ≤ offs b' (plc r α c t l').1) (o' : 0 < offs b' (tgt r α c t l').1) :
    ∀ σ, t ≤ σ → σ ≤ T → (∀ v, t ≤ v → v < σ → r.Looks v l' → ¬ ∃ H, HomeX (plc r α c v) H) →
      BareCloseOutTwins r α c b b' l l' f g h σ ∧ 0 ≤ offs b' (plc r α c σ l').1 ∧ 0 < offs b' (tgt r α c σ l').1 := by
  intro σ hσ
  induction σ, hσ using Nat.le_induction with
  | base => exact fun _ _ => ⟨W, o, o'⟩
  | succ σ hσ ih =>
    intro h1 no
    obtain ⟨h2, h3, h4⟩ := ih (by omega) fun v a b => no v a (by omega)
    exact ⟨h2.next O (by omega) h3, bareCloseOut_lead O h3 h4 (no σ hσ (Nat.lt_succ_self σ))⟩

/-- **One event: the follower `j` stays on its side of the twins**, any number of colours. -/
theorem BareCloseOutSide.next (S : BareCloseOutSide r α c b' j h t) (W : BareCloseOutTwins r α c b b' l l' f g h t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (ht : t ≤ T) (o : 0 ≤ offs b' (plc r α c t l').1)
    (hj : Inner w.1.n (plc r α c t j).1) : BareCloseOutSide r α c b' j h (t + 1) := by
  have D := O.duo
  have cj := D.column (t + 1) hj
  have apart : ∀ {k}, (plc r α c t k).2 = h → k ≠ j := fun hk h1 => by
    rw [h1] at hk
    rcases S with ⟨h2, -⟩ | ⟨-, h2, -⟩ <;> linarith
  unfold BareCloseOutSide
  rw [cj]
  rcases D.one t j with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · have e3 : (plc r α c (t + 1) j).2 = (plc r α c t j).2 + β * ((tgt r α c t j).2 - (plc r α c t j).2) := by rw [e1]; rfl
    rw [e2, e3]
    rcases S with ⟨h1, h2⟩ | ⟨ho, h1, h2⟩
    · exact .inl ⟨bareCloseOut_mix b0 b1 h1 h2, h2⟩
    · refine .inr ⟨ho, ?_, h2⟩
      have := bareCloseOut_mix b0 b1 (neg_lt_neg h1) (neg_lt_neg h2)
      linarith
  rw [e1]
  rcases bareCloseOut_look O ht o hj hl with h1 | ⟨tm, a, X, V, β, s, b0, b1, hz, hs, -⟩ | ⟨h1, h2⟩
  · rw [h1]
    exact S.imp (fun h => ⟨h.1, h.1⟩) fun h => ⟨h.1, h.2.1, h.2.1⟩
  · have eh := W.seen D n8 tm V (apart W.rest.1) (apart W.rest'.1)
    obtain ⟨h1, h2⟩ := abs_le.1 V.own.1
    obtain ⟨s1, s2⟩ := abs_le.1 hs
    unfold row at h1 h2 hz
    have ne : a ≠ w.1.col f := fun h => by
      rw [h] at h1 h2
      rcases S with ⟨h3, -⟩ | ⟨-, h3, -⟩ <;> linarith
    have k := SevenLastBareAstray.bare_rank_gap V.mem (mem_palette w.1.col f) ne
    rw [hz]
    rcases S with ⟨h3, -⟩ | ⟨ho, h3, -⟩
    · have k : (rk (palette w.1.col) (w.1.col f) : ℝ) + 1 ≤ rk (palette w.1.col) a := by
        rcases le_abs.1 k with k | k <;> linarith
      exact .inl ⟨h3, bareCloseOut_mix b0 b1 h3 (by linarith)⟩
    · have k : (rk (palette w.1.col) a : ℝ) + 1 ≤ rk (palette w.1.col) (w.1.col f) := by
        rcases le_abs.1 k with k | k <;> linarith
      refine .inr ⟨ho, h3, ?_⟩
      have := bareCloseOut_mix (q := -(X - ((rk (palette w.1.col) a : ℝ) + 1 / 2) + s)) (μ := -(h + 1 / 4)) b0 b1 (neg_lt_neg h3) (by linarith)
      linarith
  · rcases S with ⟨h3, -⟩ | ⟨h3, -⟩
    · exact .inl ⟨h3, h2.trans_lt h3⟩
    · exact absurd h3 h1

/-- There is no homecoming while a follower is on one side of the twins. -/
theorem BareCloseOutSide.no_home (S : BareCloseOutSide r α c b' j h t) (W : BareCloseOutTwins r α c b b' l l' f g h t) (hj : Inner w.1.n (plc r α c t j).1) : ¬ ∃ H, HomeX (plc r α c t) H := by
  rintro ⟨H, hH⟩
  have h1 := hH.1 f W.free.1
  have h2 := hH.1 j hj
  rw [W.rest.1] at h1
  rcases S with ⟨h3, -⟩ | ⟨-, h3, -⟩ <;> linarith

/-- **`BareCloseOutStuck` lasts as long as the run is open**, any number of colours. -/
theorem BareCloseOutStuck.lasts (S : BareCloseOutStuck r α c b b' l l' t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (o : 0 ≤ offs b' (plc r α c t l').1) (o' : 0 < offs b' (tgt r α c t l').1) :
    ∀ σ, t ≤ σ → σ ≤ T → BareCloseOutStuck r α c b b' l l' σ ∧ 0 ≤ offs b' (plc r α c σ l').1 ∧ 0 < offs b' (tgt r α c σ l').1 := by
  intro σ hσ
  induction σ, hσ using Nat.le_induction with
  | base => exact fun _ => ⟨S, o, o'⟩
  | succ σ hσ ih =>
    intro h1
    obtain ⟨⟨f, g, h, j, W, hj, Q⟩, h3, h4⟩ := ih (by omega)
    exact ⟨⟨f, g, h, j, W.next O (by omega) h3, O.duo.inner (σ + 1) hj, Q.next W O n8 (by omega) h3 hj⟩, bareCloseOut_lead O h3 h4 fun _ => Q.no_home W hj⟩

/-- **The target of `l'` outside, both leaders home, and `BareCloseOutStuck`: over in time**, any number of colours, even `n ≥ 8`, from the state at `t` only. -/
theorem over_of_bareCloseOutStuck (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (out' : 0 < offs b' (tgt r α c t l').1) (S : BareCloseOutStuck r α c b b' l l' t)
    (hE : r.EpochsBetween (SevenLastHomeOutBack.outEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) t T) : ∃ v ≤ T, Over r α c v := by
  by_contra hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  rcases SevenLastHomeOutBack.over_or_called D n8 hF hH hN hJ home home' out' hE with h | ⟨σ, s1, s2, h⟩
  · exact hO h
  · obtain ⟨⟨f, g, h₀, j, W, hj, Q⟩, -⟩ := S.lasts O n8 (by rw [home', offs_base D.b0']) out' σ s1 s2
    refine Q.no_home W hj ?_
    rcases h with ⟨⟨H, h⟩, -⟩ | ⟨H, h, -⟩
    exacts [⟨H, h.home⟩, ⟨H, h.1⟩]

/-! ## 3. `BareCloseJoinOut` as a condition on one state, and a smaller one -/

/-- **`BareCloseJoinOut` at the state `t` alone**: `OutLess`, and no two followers are `BareApart`. -/
def BareCloseOutState (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop :=
  SevenLastHomeOutFar.OutLess r α c b b' l l' X t ∧ ¬ ∃ f g, BareApart r α c b b' l l' t f g

/-- **The residual of this file, a condition on the state at `t` alone**: `BareCloseOutState`, and not `BareCloseOutStuck`. -/
def BareCloseOutLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop :=
  BareCloseOutState r α c b b' l l' X t ∧ ¬ BareCloseOutStuck r α c b b' l l' t

/-- `BareCloseJoinOut` contains the condition on the state at `t`. -/
theorem bareCloseOut_state (h : BareCloseJoinOut r α c b b' l l' X t T₁ T) : BareCloseOutState r α c b b' l l' X t := ⟨h.2.old, h.1.2⟩

/-- **The state at `t` gives `BareCloseJoinOut`, with all it says of later times, or the start is over**: `lateEpochs` up to `T₁`, `fallEpochs` from `T₁` to `T`. -/
theorem BareCloseOutState.join (h : BareCloseOutState r α c b b' l l' X t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (card : (palette w.1.col).card = 2)
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (lateEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) t T₁) (hE' : r.EpochsBetween (fallEpochs J N (SevenStartEnds.size δ w.1)) T₁ T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) : (∃ v ≤ T, Over r α c v) ∨ BareCloseJoinOut r α c b b' l l' X t T₁ T := by
  rcases SevenLastBareAstray.over_or_bareOut D n8 hF hH hN hJ card K st first hE home home' R h.1.old with ⟨v, h1, h2⟩ | h1
  · exact .inl ⟨v, h1.trans (epochs_le hE'), h2⟩
  · exact SevenLastBareCloseJoin.bareCloseJoin_out D n8 hF hH hN hJ h1 hE'

/-- **In an open run `BareCloseJoinOut` at a first last step is exactly the condition `BareCloseOutLeft` on the state at `t`**, two colours, even `n ≥ 8`. -/
theorem bareCloseOut_iff (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (card : (palette w.1.col).card = 2)
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (lateEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) t T₁) (hE' : r.EpochsBetween (fallEpochs J N (SevenStartEnds.size δ w.1)) T₁ T)
    (hE'' : r.EpochsBetween (SevenLastHomeOutBack.outEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) : BareCloseJoinOut r α c b b' l l' X t T₁ T ↔ BareCloseOutLeft r α c b b' l l' X t := by
  have no : ¬ ∃ v ≤ T, Over r α c v := fun ⟨v, h1, h2⟩ => O.opn v h1 h2
  refine ⟨fun h => ⟨bareCloseOut_state h, fun S => no ?_⟩, fun h => (h.1.join O.duo n8 O.frame hH hN hJ card K st first hE hE' home home' R).resolve_left no⟩
  exact over_of_bareCloseOutStuck O.duo n8 O.frame hH hN hJ home home' h.1.far.old.out S hE''

/-- **What `OutMet` says if there are twins at `t`**: the homecoming is at their height `h`; they still rest there; so the case of `Called` in which every follower has an old target is gone, and `l` goes in along its home line, or is exactly at `(b, h)`. -/
theorem bareCloseOut_met (O : Opn r α c e b b' l l' T) (home' : (plc r α c t l').1 = b') (M : OutMet r α c b b' l l' X t T) (W : BareCloseOutTwins r α c b b' l l' f g h t) :
    ∃ u σ, (t ≤ u ∧ u < σ ∧ σ ≤ T) ∧ LastRise r α c u ∧ SevenLastHomeOutBack.Called r α c b b' l l' h σ ∧ BareCloseOutTwins r α c b b' l l' f g h σ ∧
      ((Homeward r α c b l h σ ∧ ∀ k, ¬ SevenLastHomeOutBack.Lone r α c h σ k) ∨ plc r α c σ l = (b, h)) := by
  have D := O.duo
  obtain ⟨u, σ, ⟨h1, h2, h3⟩, hu, ⟨H, C⟩, no, -⟩ := M.back
  have W' := (W.lasts O (by rw [home', offs_base D.b0']) M.old.old.old.out σ (by omega) h3 no).1
  obtain rfl : h = H := W'.rest.1.symm.trans (C.home.1 f W'.free.1)
  refine ⟨u, σ, ⟨h1, h2, h3⟩, hu, C, W', ?_⟩
  rcases C.why with ⟨-, h4 | h4 | h4⟩ | ⟨-, h4, -⟩
  · exact absurd W'.rest.2 (h4 f (D.inner 0 W'.free.1))
  · exact .inl h4
  · exact .inr h4
  · exact .inr h4

/-! ## 4. The state at the first last step -/

/-- **No old target behind a high follower**: if a follower `g` of the half of `l'` is at most `3/4` under `l'`, each farther follower of this half rests.  Any colours. -/
theorem bareCloseOut_rests (P : Past r α c b b' l l' s₀ t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (hf : f ∈ halfOf (plc r α c t) b') (hg : g ∈ halfOf (plc r α c t) b') (nr : |(plc r α c t g).1 - b'| < |(plc r α c t f).1 - b'|)
    (lv : (plc r α c t l').2 ≤ (plc r α c t g).2 + 3 / 4) : (tgt r α c t f).2 = (plc r α c t f).2 := by
  have D := O.duo
  have n6 : 6 ≤ w.1.n := by omega
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have R := SevenLastHomeInside.raw_of (N := N) O n6 (O.rels hH).1 (O.rels hH).2 (by linarith) (epochs_fewer hE (by unfold SevenLooseReturn.outEpochs; omega)) P.le P.rest P.loose P.inn P.first
  obtain ⟨ν, a, V, q, hq⟩ := SevenLooseHalves.nearest_ex (P.team D le_rfl P.le) (D.cells s₀) n6 D.even (D.lead' s₀).1
  have F := R.flow V.mem V.min hq
  have tm := P.team D P.le le_rfl
  have cf := D.column s₀ (inner_of tm (mem_half.1 hf).1)
  have cg := D.column s₀ (inner_of tm (mem_half.1 hg).1)
  have hf₀ : f ∈ halfOf (plc r α c s₀) b' := mem_half.2 (by rw [cf]; exact mem_half.1 hf)
  have hg₀ : g ∈ halfOf (plc r α c s₀) b' := mem_half.2 (by rw [cg]; exact mem_half.1 hg)
  have nr₀ : SevenSeenService.far (plc r α c s₀) b' g < SevenSeenService.far (plc r α c s₀) b' f := by
    show |(plc r α c s₀ g).1 - b'| < |(plc r α c s₀ f).1 - b'|; rw [cf, cg]; exact nr
  by_contra h
  have pend : (tgt r α c t f).2 < (plc r α c t f).2 := lt_of_le_of_ne (F.sink t P.le le_rfl f hf₀) h
  obtain ⟨u, u1, u2, ⟨Z, k, k1, k2, e1, e2, -, near, -, -⟩, -⟩ := F.last hf₀ P.le le_rfl pend
  have fν : f ≠ ν := fun h => by
    subst h
    by_cases h : g = f
    · rw [h] at nr₀; exact lt_irrefl _ nr₀
    · exact lt_asymm nr₀ (F.min g hg₀ h)
  have h1 : (plc r α c t g).2 + 3 / 4 < (plc r α c t l').2 := (F.down_on hg₀ u1 u2.le ((F.at_call hf₀ fν u1 (by omega) k1 k2 e1 e2 near).2.2 g hg₀ (near g hg₀ nr₀)) le_rfl).1
  linarith

/-- **At most one follower of the half of `l'` is free and on its row with the first colour**, if some follower of a higher rank is at most `1/4` above its row: of two such ones the farther one rests, and it is `BareApart` from that follower.  Any colours. -/
theorem bareCloseOut_first (P : Past r α c b b' l l' s₀ t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (L : BareCloseOutState r α c b b' l l' X t) (hf : OnRow r α c b b' l l' X t f) (hg : OnRow r α c b b' l l' X t g) (of : Own b' (plc r α c t f).1)
    (og : Own b' (plc r α c t g).1) (rf : rk (palette w.1.col) (w.1.col f) = 1) (rg : rk (palette w.1.col) (w.1.col g) = 1) (hk : Inner w.1.n (plc r α c t k).1) (rk1 : 1 < rk (palette w.1.col) (w.1.col k))
    (yk : gap w.1.col (plc r α c t) X k ≤ 1 / 4) : f = g := by
  have D := O.duo
  have tm := P.team D P.le le_rfl
  have key : ∀ {f g}, OnRow r α c b b' l l' X t f → OnRow r α c b b' l l' X t g → Own b' (plc r α c t f).1 → Own b' (plc r α c t g).1 → rk (palette w.1.col) (w.1.col f) = 1 → rk (palette w.1.col) (w.1.col g) = 1 →
      ¬ |(plc r α c t g).1 - b'| < |(plc r α c t f).1 - b'| := fun {f g} hf hg of og rf rg nr => by
    have y1 := hf.2
    have y2 := hg.2
    unfold gap rowOf row at y1 y2 yk
    rw [rf] at y1
    rw [rg] at y2
    push_cast at y1 y2
    have lo := L.1.old.old.low
    have rest := bareCloseOut_rests P O n8 hH hN hE (mem_half.2 ⟨hf.1.1.foll, of⟩) (mem_half.2 ⟨hg.1.1.foll, og⟩) nr (by linarith)
    have h2 : (2 : ℝ) ≤ rk (palette w.1.col) (w.1.col k) := by exact_mod_cast rk1
    have h3 : (plc r α c t k).2 ≤ (plc r α c t f).2 - 3 / 4 := by linarith
    exact L.2 ⟨f, k, hf.1, of, rest, hk, fun h => by rw [h, rf] at rk1; exact lt_irrefl _ rk1, .inl ⟨h3, ((P.loose t P.le le_rfl).sink k hk).trans h3⟩⟩
  exact (SevenLooseCut.fan_of tm D.even (by omega) (D.lead' t).1 D.b0').key f (mem_half.2 ⟨hf.1.1.foll, of⟩) g (mem_half.2 ⟨hg.1.1.foll, og⟩) (le_antisymm (not_lt.1 (key hf hg of og rf rg)) (not_lt.1 (key hg hf og of rg rf)))

/-- **With twins on their row, `l'` is at most `3/4` above them**, whatever the other followers do: a consequence of `OutLeft.few`. -/
theorem bareCloseOut_low (L : OutLeft r α c b b' l l' X t) (hf : OnRow r α c b b' l l' X t f) (hg : OnRow r α c b b' l l' X t g) (fg : f ≠ g) (hc : w.1.col f = w.1.col g) :
    (plc r α c t l').2 ≤ (plc r α c t f).2 + 3 / 4 := by
  by_contra h
  have h1 := hf.2
  have h2 := hg.2
  unfold gap at h1 h2
  have h3 : rowOf w.1.col X f = rowOf w.1.col X g := by unfold rowOf; rw [hc]
  refine L.few ⟨f, g, fg, ?_⟩
  rintro j (rfl | rfl)
  · exact ⟨hf, .inr (by linarith [not_le.1 h])⟩
  · exact ⟨hg, .inr (by linarith [not_le.1 h])⟩

/-- **A follower `j` of the half of `l'` above the twins**, in the residual: if `l'` is at most `3/4` above them, every nearer follower of this half is strictly under them.  Any colours. -/
theorem bareCloseOut_under (P : Past r α c b b' l l' s₀ t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (no : ¬ BareCloseOutStuck r α c b b' l l' t) (W : BareCloseOutTwins r α c b b' l l' f g h t) (lv : (plc r α c t l').2 ≤ h + 3 / 4)
    (hj : j ∈ halfOf (plc r α c t) b') (hi : i ∈ halfOf (plc r α c t) b') (nr : |(plc r α c t i).1 - b'| < |(plc r α c t j).1 - b'|) (up : h + 1 / 4 < (plc r α c t j).2) : (plc r α c t i).2 < h := by
  by_contra h1
  have rest := bareCloseOut_rests P O n8 hH hN hE hj hi nr (by linarith [not_lt.1 h1])
  exact no ⟨f, g, h, j, W, inner_of (P.team O.duo P.le le_rfl) (mem_half.1 hj).1, .inr ⟨(mem_half.1 hj).2, up, by rw [rest]; exact up⟩⟩

/-- **With sixteen robots or more there are twins**, two colours: at the first last step two followers rest exactly on the row of one colour under `X`, at `X - 3/2` or `X - 5/2`, and `l'` is at most `3/4` above them. -/
theorem bareCloseOut_sixteen (P : Past r α c b b' l l' s₀ t) (O : Opn r α c e b b' l l' T) (n16 : 16 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (card : (palette w.1.col).card = 2) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X)
    (L : BareCloseOutState r α c b b' l l' X t) : ∃ f g h, BareCloseOutTwins r α c b b' l l' f g h t ∧ (h = X - 3 / 2 ∨ h = X - 5 / 2) ∧ (plc r α c t l').2 ≤ h + 3 / 4 := by
  have D := O.duo
  have n8 : 8 ≤ w.1.n := by omega
  have tm := P.team D P.le le_rfl
  obtain ⟨A, hA⟩ : ∃ A, A = Finset.univ.filter (OnRow r α c b b' l l' X t) := ⟨_, rfl⟩
  have c0 : w.1.n ≤ A.card + 5 := by rw [hA]; exact SevenLastHomeJoin.many_on D home home' R
  have on : ∀ {j}, j ∈ A → OnRow r α c b b' l l' X t j := fun h => by rw [hA] at h; exact (Finset.mem_filter.1 h).2
  -- at least four of them are in the half of `l'`
  have four : 4 ≤ (A ∩ halfOf (plc r α c t) b').card := by
    obtain ⟨m, hm⟩ : ∃ m, w.1.n = 2 * m := (Nat.not_odd_iff_even.1 D.even).imp fun m h => by omega
    have h1 : m - 1 ≤ (halfOf (plc r α c t) b').card := bareCloseOut_half tm D.even (by omega) (D.lead' t).1
    have dis : Disjoint (halfOf (plc r α c t) b) (halfOf (plc r α c t) b') := Finset.disjoint_left.2 fun j h2 h3 =>
      D.ne (own_unique (D.lead t).1 (D.lead' t).1 (tm.onCol (mem_half.1 h2).1) (mem_half.1 h2).2 (mem_half.1 h3).2)
    have ll : l ≠ l' := fun h => D.ne (by rw [← home, ← home', h])
    have sub : halfOf (plc r α c t) b ∪ halfOf (plc r α c t) b' ⊆ Finset.univ \ {l, l'} := fun j hj => by
      refine Finset.mem_sdiff.2 ⟨Finset.mem_univ _, fun h => ?_⟩
      have fj : Foll w.1.n (plc r α c t j).1 := (Finset.mem_union.1 hj).elim (fun h => (mem_half.1 h).1) fun h => (mem_half.1 h).1
      rcases Finset.mem_insert.1 h with h | h
      · exact SevenLooseHalt.ne_of tm fj (D.lead t) h
      · exact SevenLooseHalt.ne_of tm fj (D.lead' t) (Finset.mem_singleton.1 h)
    have h2 := Finset.card_le_card sub
    rw [Finset.card_union_of_disjoint dis, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, Finset.card_pair ll] at h2
    have cov : A ⊆ (A ∩ halfOf (plc r α c t) b') ∪ halfOf (plc r α c t) b := fun j hj => by
      rcases SevenLastCaseOne.half_own D (plc r α c t j).1 with h | h
      · exact Finset.mem_union_right _ (mem_half.2 ⟨(on hj).1.1.foll, h⟩)
      · exact Finset.mem_union_left _ (Finset.mem_inter.2 ⟨hj, mem_half.2 ⟨(on hj).1.1.foll, h⟩⟩)
    have h3 := (Finset.card_le_card cov).trans (Finset.card_union_le _ _)
    omega
  have rank : ∀ j, rk (palette w.1.col) (w.1.col j) = 1 ∨ rk (palette w.1.col) (w.1.col j) = 2 := fun j => by
    have h1 := rk_pos (mem_palette w.1.col j)
    have h2 := rk_le (palette w.1.col) (w.1.col j)
    omega
  have hue : ∀ {j k}, rk (palette w.1.col) (w.1.col j) = rk (palette w.1.col) (w.1.col k) → w.1.col j = w.1.col k := fun {j k} h =>
    SevenLastFalls.rk_close (mem_palette _ _) (mem_palette _ _) (by rw [h]; simp)
  -- among three of one rank two are farther than a third one
  have pick : ∀ B ⊆ A ∩ halfOf (plc r α c t) b', 3 ≤ B.card → ∃ q ∈ B, ∃ f ∈ B, ∃ g ∈ B, f ≠ g ∧ |(plc r α c t q).1 - b'| < |(plc r α c t f).1 - b'| ∧ |(plc r α c t q).1 - b'| < |(plc r α c t g).1 - b'| := fun B hB h3 => by
    obtain ⟨q, hq, hm⟩ := Finset.exists_min_image B (fun j => |(plc r α c t j).1 - b'|) (Finset.card_pos.1 (by omega))
    have h4 := Finset.pred_card_le_card_erase (s := B) (a := q)
    obtain ⟨f, hf, g, hg, fg⟩ := Finset.one_lt_card.1 (by omega : 1 < (B.erase q).card)
    have lt : ∀ j ∈ B.erase q, |(plc r α c t q).1 - b'| < |(plc r α c t j).1 - b'| := fun j hj => by
      obtain ⟨jq, hj⟩ := Finset.mem_erase.1 hj
      exact lt_of_le_of_ne (hm j hj) fun h =>
        jq ((SevenLooseCut.fan_of tm D.even (by omega) (D.lead' t).1 D.b0').key q (Finset.mem_inter.1 (hB hq)).2 j (Finset.mem_inter.1 (hB hj)).2 h).symm
    exact ⟨q, hq, f, (Finset.mem_erase.1 hf).2, g, (Finset.mem_erase.1 hg).2, fg, lt f hf, lt g hg⟩
  have row1 : ∀ {j}, OnRow r α c b b' l l' X t j → (plc r α c t j).2 = X - ((rk (palette w.1.col) (w.1.col j) : ℝ) + 1 / 2) := fun h => sub_eq_zero.1 h.2
  by_cases top : ∃ k, Inner w.1.n (plc r α c t k).1 ∧ 1 < rk (palette w.1.col) (w.1.col k) ∧ gap w.1.col (plc r α c t) X k ≤ 1 / 4
  · obtain ⟨k, hk, k1, k2⟩ := top
    obtain ⟨B, hB⟩ : ∃ B, B = (A ∩ halfOf (plc r α c t) b').filter fun j => rk (palette w.1.col) (w.1.col j) = 2 := ⟨_, rfl⟩
    have one : ((A ∩ halfOf (plc r α c t) b').filter fun j => ¬ rk (palette w.1.col) (w.1.col j) = 2).card ≤ 1 := Finset.card_le_one.2 fun f hf g hg => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hf
      obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hg
      exact bareCloseOut_first P O n8 hH hN hE L (on (Finset.mem_inter.1 h1).1) (on (Finset.mem_inter.1 h3).1) (mem_half.1 (Finset.mem_inter.1 h1).2).2 (mem_half.1 (Finset.mem_inter.1 h3).2).2
        ((rank f).resolve_right h2) ((rank g).resolve_right h4) hk k1 k2
    have sum := Finset.card_filter_add_card_filter_not (s := A ∩ halfOf (plc r α c t) b') (fun j => rk (palette w.1.col) (w.1.col j) = 2)
    have sB : B ⊆ A ∩ halfOf (plc r α c t) b' := by rw [hB]; exact Finset.filter_subset _ _
    obtain ⟨q, hq, f, hf, g, hg, fg, qf, qg⟩ := pick B sB (by rw [hB]; omega)
    have r2 : ∀ {j}, j ∈ B → rk (palette w.1.col) (w.1.col j) = 2 := fun h => by rw [hB] at h; exact (Finset.mem_filter.1 h).2
    have nice : ∀ {j}, j ∈ B → OnRow r α c b b' l l' X t j ∧ j ∈ halfOf (plc r α c t) b' ∧ (plc r α c t j).2 = X - 5 / 2 := fun {j} h => by
      have h1 := on (Finset.mem_inter.1 (sB h)).1
      refine ⟨h1, (Finset.mem_inter.1 (sB h)).2, ?_⟩
      rw [row1 h1, r2 h]; norm_num
    have rest : ∀ {j}, j ∈ B → |(plc r α c t q).1 - b'| < |(plc r α c t j).1 - b'| → (tgt r α c t j).2 = X - 5 / 2 := fun {j} h nr => by
      obtain ⟨h1, h2, h3⟩ := nice h
      obtain ⟨h4, h5, h6⟩ := nice hq
      have h7 := SevenLastBareCloseJoin.bareCloseJoin_aim (X := X) P O n8 hH hN hE h2 h5 nr (by rw [r2 h, card]) (by have := h1.2; unfold gap at this; linarith) (by have := h4.2; unfold gap at this; linarith)
      have h8 := (P.loose t P.le le_rfl).sink j h1.1.1
      have h9 := h1.2
      unfold gap at h9
      linarith
    obtain ⟨f1, f2, f3⟩ := nice hf
    obtain ⟨g1, g2, g3⟩ := nice hg
    have hc := hue ((r2 hf).trans (r2 hg).symm)
    exact ⟨f, g, X - 5 / 2, ⟨fg, f1.1, g1.1, (mem_half.1 f2).2, (mem_half.1 g2).2, hc, ⟨f3, rest hf qf⟩, ⟨g3, rest hg qg⟩⟩, .inr rfl, by rw [← f3]; exact bareCloseOut_low L.1.old.old f1 g1 fg hc⟩
  · push Not at top
    obtain ⟨q, hq, f, hf, g, hg, fg, qf, qg⟩ := pick _ subset_rfl (by omega)
    have nice : ∀ {j}, j ∈ A ∩ halfOf (plc r α c t) b' → OnRow r α c b b' l l' X t j ∧ j ∈ halfOf (plc r α c t) b' ∧ rk (palette w.1.col) (w.1.col j) = 1 ∧ (plc r α c t j).2 = X - 3 / 2 := fun {j} h => by
      have h1 := on (Finset.mem_inter.1 h).1
      have h2 : rk (palette w.1.col) (w.1.col j) = 1 := (rank j).resolve_right fun h3 => by
        have := top j h1.1.1 (by omega)
        rw [h1.2] at this
        norm_num at this
      refine ⟨h1, (Finset.mem_inter.1 h).2, h2, ?_⟩
      rw [row1 h1, h2]; norm_num
    have lo := L.1.old.old.low
    have rest : ∀ {j}, j ∈ A ∩ halfOf (plc r α c t) b' → |(plc r α c t q).1 - b'| < |(plc r α c t j).1 - b'| → (tgt r α c t j).2 = X - 3 / 2 := fun {j} h nr => by
      rw [← (nice h).2.2.2]
      exact bareCloseOut_rests P O n8 hH hN hE (nice h).2.1 (nice hq).2.1 nr (by rw [(nice hq).2.2.2]; linarith)
    obtain ⟨f1, f2, f4, f3⟩ := nice hf
    obtain ⟨g1, g2, g4, g3⟩ := nice hg
    exact ⟨f, g, X - 3 / 2, ⟨fg, f1.1, g1.1, (mem_half.1 f2).2, (mem_half.1 g2).2, hue (f4.trans g4.symm), ⟨f3, rest hf qf⟩, ⟨g3, rest hg qg⟩⟩, .inl rfl, by linarith⟩

/-! ## 5. What is left of `BareClose` -/

/-- **The residual of `BareClose`, two colours, with conditions on the state at the first last step `t` only**: `BareCloseOutLeft` for one of the leaders; or `BareCloseJoinIn`, which `SevenLastBareCloseIn.bareCloseIn_not` refutes in open runs
(that file cannot be imported here). -/
def BareCloseOut (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (s T₁ : ℕ) : Prop :=
  ∃ s₀ t, t ≤ T₁ ∧ Stop r α c b b' l l' s₀ s t ∧ Astray r α c s₀ t ∧ ∃ X, Reads r α c t X ∧
    ((BareCloseOutLeft r α c b b' l l' X t ∨ BareCloseJoinIn r α c b b' l l' X t) ∨ (BareCloseOutLeft r α c b' b l' l X t ∨ BareCloseJoinIn r α c b' b l' l X t))

/-- The epochs of `over_or_bareCloseOut`. -/
def bareCloseOutEpochs (n κ : ℕ) (ρ B : ℝ) (J N S : ℕ) : ℕ := bareCloseJoinEpochs J N S + SevenLastHomeOutBack.outEpochs n κ ρ B J N S

/-- **`BareClose` leads in time to the end of the start, or it is `BareCloseOut`**, two colours, even `n ≥ 8`. -/
theorem over_or_bareCloseOut (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (card : (palette w.1.col).card = 2)
    (h : BareClose r α c b b' l l' s T₁) (hE : r.EpochsBetween (bareCloseOutEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) T₁ T) :
    (∃ v ≤ T, Over r α c v) ∨ BareCloseOut r α c b b' l l' s T₁ := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  unfold bareCloseOutEpochs at hE
  obtain ⟨s₀, t, tT, S, A, h⟩ := (SevenLastBareCloseJoin.over_or_bareCloseJoin D n8 hF hH hN hJ card h (epochs_fewer hE (Nat.le_add_right _ _))).resolve_left hO
  have E := epochs_earlier tT (epochs_fewer hE (Nat.le_add_left _ _))
  have home := A.home _ _ (D.lead t)
  have home' := A.home _ _ (D.lead' t)
  refine .inr ⟨s₀, t, tT, S, A, ?_⟩
  rcases h with ⟨X, R, h | h⟩ | ⟨X, R, h | h⟩
  · exact ⟨X, R, .inl (.inl ⟨bareCloseOut_state h, fun Q => hO (over_of_bareCloseOutStuck D n8 hF hH hN hJ home home' h.1.far.old.out Q E)⟩)⟩
  · exact ⟨X, R, .inl (.inr h)⟩
  · exact ⟨X, R, .inr (.inl ⟨bareCloseOut_state h, fun Q => hO (over_of_bareCloseOutStuck D.symm n8 hF hH.symm hN hJ home' home h.1.far.old.out Q E)⟩)⟩
  · exact ⟨X, R, .inr (.inr h)⟩

/-- **`BareCloseOut` is contained in `BareCloseJoin`, or the start is over**: `lateEpochs` from `T₁` to `T₂`, `fallEpochs` from `T₂` to `T`. -/
theorem BareCloseOut.join (h : BareCloseOut r α c b b' l l' s T₁) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (card : (palette w.1.col).card = 2)
    (hE : r.EpochsBetween (lateEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) T₁ T₂) (hE' : r.EpochsBetween (fallEpochs J N (SevenStartEnds.size δ w.1)) T₂ T) :
    (∃ v ≤ T, Over r α c v) ∨ BareCloseJoin r α c b b' l l' s T₂ T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  obtain ⟨s₀, t, tT, S, A, X, R, h⟩ := h
  have K : RestRooted r α c b b' l l' s₀ := ⟨s₀, le_rfl, S.begins, S.rest, fun v h1 h2 => absurd h2 (not_lt.2 h1)⟩
  have st := S.root.trans S.late
  have E := epochs_earlier tT hE
  have home := A.home _ _ (D.lead t)
  have home' := A.home _ _ (D.lead' t)
  refine .inr ⟨s₀, t, tT.trans (epochs_le hE), S, A, ?_⟩
  rcases h with (h | h) | (h | h)
  · exact .inl ⟨X, R, .inl ((h.1.join D n8 hF hH hN hJ card K st S.first E hE' home home' R).resolve_left hO)⟩
  · exact .inl ⟨X, R, .inr h⟩
  · exact .inr ⟨X, R, .inl ((h.1.join D.symm n8 hF hH.symm hN hJ card (SevenLastHomeInside.rooted_symm K) st S.first E hE' home' home R).resolve_left hO)⟩
  · exact .inr ⟨X, R, .inr h⟩

end SevenLastBareCloseOut
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
