module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutRest
public import MobilityMatters.Survey.Separation.Async.SevenLastHomeInRest

@[expose] public section

/-!
# Even teams, `n ≥ 8`, case B with both leaders home at a rooted first last step, the target of `l'` outside: `OutFar`, made smaller

Hub task 7817, after 7815 (`SevenLastHomeOutRest.lean`) and 7816 (`SevenLastHomeInRest.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the
asynchronous scheduler (ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result** on the residual `OutFar`: a smaller residual `OutLess`, which is not shown to end, nor
shown to be impossible.

**Case B, both leaders home**: at the first last step `t` after a rest both leaders are exactly on their base columns, and the target of one of them, `l'`, is off its base column; here it is outside (`OutLeft`).  `X` is the height that the robot
reads which looks at `t` (`Reads`), and `h` the height of `l'`.  A follower is *free* (`Free`) if it is the closest one of the colour of no leader.  It is *snug* (`Snug`) if it is free, on its row under `X`, with its target less than `1/4` below.
A follower is *beyond* a row (`Beyond`) if its place and its target are both more than `1/4` above this row, or both at least `1/2` below it.

## Results

1. **`over_of_foreign` closes nothing here** (`no_foreign`): in `OutFar` one of its hypotheses fails, for `l'` as for `l`, as `Thin` gives `Sparse`, and `Tight` gives `Lean` with the target of `l` strictly inside.
2. **A new criterion on the state at `t`** (`over_of_aside`, `over_of_beyond`), even `n ≥ 6`, any colours: two snug followers, one follower `v` beyond the row of the first, and `Guard`.  Nothing is asked of the other followers; a foreign colour may be
   read, and old targets may be far.
3. **The residual** (`over_or_outLess`), even `n ≥ 8`: `OutLeft` at the first last step gives over in time, or `OutLess`: `OutFar`, and one of
   * at most one follower is snug; this needs far old targets (`two_snug`);
   * the target of `l` is not strictly inside, all snug followers have one colour, and no follower is beyond their row, or `l'` is `Level` with them;
   * the target of `l` is strictly inside, and `Pinned`; if some follower is beyond the row of `g`, then `h` is on the way of one of any two snug `g`, `g'` (`Pinned.level`).
4. **Item (1), a foreign colour is read**, the target of `l` not strictly inside: with two snug followers the foreign colour is the one of all snug followers (`OutLess.foreign`).  Without far old targets one shape is left (`OutLess.shape`): all followers
   but the one that misreads have the colour `a` that it takes for its own, all followers are within `1/4` of the row of `a`, and `l'` is between `1/2` and `3/4` above this row.
5. **Item (2), far old targets and no foreign colour**, the target of `l` not strictly inside, two snug followers, none beyond their row (`lowest`): their colour has the lowest row, `l'` is between `1/2` and `3/4` above it, and each follower of another
   colour has a target at most `1/4` above this row, from a place at least `3/4` above it.
6. **Case B with both leaders home** (`over_or_homeLast`): over in time, or `OutLess` or `InLess` for one of the leaders.

## Why

* **No homecoming.**  A homecoming needs all followers at one height.  `g` keeps the height of its target, less than `1/4` below its row, and `v` stays beyond this row: while both leaders are home its *Look* sees `g` or `g'` on its row (`on_row`), so it
  reads a height between `X - 1/4` and `X`, and it goes to within `1/4` of a row that it is within `1/4` of already, which is not the one of `g` (`far_look`).
* **No service while `l'` is home.**  Its reading would be `h`, and each follower that no leader calls would be at `h` or on its row under `h`.  A *witness* (`Wit`) never is: `g` or `g'` if `h` is beside its way; or `v`, if `h` is near the row of `g`
  and the row of `v` under `h` is beside the way of `v`.  This lasts, as such a row is half way between the rows (`half_way`).
* **So the followers keep their heights while `l` is off its base column** (`still_by`), if beside each follower of the half of `l` there is a witness; and with one witness `l` does not go inside from its base column (`look_by`).
* **Then `l'` leaves within one epoch and is blind for ever**: `SevenLastHomeAlone.blind_over` ends the start.

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`), with `ht : t ≤ T`.  *Bounds* are `hF : IsFrame`,
`hH : Low` (at the start no leader is more than `H` over a robot), `hN`, `hJ` (lower bounds for `N`, `J`).  *Rooted* is `K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from `s` on before `t`).  *Home* is `home`, `home'` (both leaders
exactly on their base columns at `t`).  *Read* is `R : Reads r α c t X`.  *Sink* is `sink` (at `t` no target of a follower is above its place; `SevenLastHomeJoin.at_step` gives it under Rooted).  *Short* is `hE` with `leaveEpochs J N` epochs from `t`
to `T`, *Long* with `restEpochs`.  *Aim* is `aim` (the target of `l` is not strictly inside).  *Two* is `gg`, `hg`, `hg'` (`g ≠ g'` are snug).

`Aside` at `t`, in full: `d < 1/4` (`small`); `g ≠ g'` (`gg`), free, places and targets at most `d` below their rows and not above (`pair`); `h ≤ X - 3/4` (`low`); `v` is a follower (`hv`), beyond the row of `g` (`far`); the target of `l'` is outside,
and `l'` is outside too, or exactly at home at `h` with `Guard` (`way`).  `Guard`: `l` and its target are not strictly inside, and there is a witness; or beside each follower of the half of `l` there is one.

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_or_homeLast`** | Duo, `8 ≤ n`, Bounds, Rooted, `St : LastStep` at `t`, Home, `off` (the target of a leader is off its base column), Long | PROVED: over in time, or `HomeLast` for one of the two leaders |
| **`over_or_outLess`** (items 1, 2) | Duo, `8 ≤ n`, Bounds, Rooted, Home, Long, Read, `h : OutLeft` | PROVED: over in time, or `OutLess` |
| **`over_of_beyond`** | Duo, `6 ≤ n`, Bounds, `home'` (`l'` home), Sink, `h : OutLeft`, Two, `hv`, `B` (`v` is a follower beyond the row of `g`), `G : Guard`, Short | PROVED, over time |
| **`over_of_aside`** | Duo, `6 ≤ n`, Bounds, `A : Aside` at `t`, Short | PROVED, over time |
| `OutLess.foreign` (item 1) | `h : OutLess`, Duo, Aim, `two` (two snug followers), `hc`, `V` (`i` is called and takes the colour `a`) | PROVED, one state |
| **`OutLess.shape`** (item 1) | `h : OutLess`, Duo, Home, Read, Sink, Aim, `hf : Foreign`, `far` (not `FarAims`) | PROVED, one state |
| `lowest` (item 2) | `h : OutLeft`, Sink, `near` (places within `1/4` of the rows), Two, `hc` (one colour), `no` (no follower beyond the row of `g`) | PROVED, one state |
| `Pinned.level` | `P : Pinned`, Sink, Two, `hv`, `B` | PROVED, one state |
| `two_snug` | Duo, Home, Read, `far` (not `FarAims`) | PROVED, one state |
| `no_foreign` | `h : OutFar` | PROVED, one state |
| `Snug.at` | `h : Snug` | PROVED, one state |
| `Aside.next` | `A : Aside`, Open, `6 ≤ n` | PROVED, one event |
| `Aside.pair_next`, `Aside.wit_next` | the same, `hk` (`k` is `g` or `g'`; `k` is a witness) | PROVED, one event |
| `Aside.far_next` | the same as for `Aside.next` | PROVED, one event |
| `Aside.guard_next` | the same, `k1`, `k2` (`l'` at home at `h`), `G : Guard` | PROVED, one event |
| `Aside.turn` | the same, `hj`, `hT` (a follower and its look) | PROVED, one look |
| `Aside.no_home`, `Aside.room`, `Aside.wit` | `A : Aside`; for `room` also Duo, `z`, `z'` (both leaders at home); for `wit` `hk` (a witness) | PROVED, one state |
| `far_look` | `C : Room`, `hi`, `B` (a follower beyond the row of `g`), `hT` (its look) | PROVED, one look |
| `on_row` | `C : Room`, `hi`, `ng` (`i` is a follower, not `g` or `g'`), `V` (what `i` reads) | PROVED, one view |
| `look_by` | `C : Room`, `6 ≤ n`, `Cells`, `hv`, `v1`, `v2` (a follower neither at the height of `l'` nor on its row under it), `hT` (the look of `l`), `hW` (no `WaitX`), `hS` (a good view) | PROVED, one look |
| `still_by` | `Team`, `6 ≤ n`, `n` even, `lead`, `lead'`, `ne`, `two` (the leaders are `l`, `l'`, on two bases), `away` (`l` off its base column), `home'`, `low` (`l'` at `X - 3/4` or lower), `d < 1/4`, `hH`, `hW` (no `HomeX`, no `WaitX`), `hi`, `hT` (a follower and its look), `hg` (a follower beside it at most `d` below its row and not above), `hv` (if it is in the half of `l`: one beside it neither at the height of `l'` nor on its row under it) | PROVED, one look |
| `Wit.off` | `w : Wit`, `d < 1/4`, `low` (`h ≤ X - 3/4`), `hp` (`g`, `g'` at most `d` below their rows), `B` (`v` beyond the row of `g`) | PROVED, one state |
| `rows_apart`, `half_way`, `side_near`, `beyond_near`, `between`, `Beyond.mix`, `OneSide.mix` | as stated | PROVED: numbers |
| `Beyond`, `OneSide`, `Wit`, `Guard`, `Aside`, `Snug`, `Level`, `Pinned`, `OutLess`, `HomeLast` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.  No run that is never over was found, so the revision is not refuted here.  `on_row` has the argument of `SevenLastHomeInRest.Fog.on_row`, and `Aside.next` and `over_of_aside`
follow `SevenLastHomeOutRest.Parts.next` and `over_of_parts`.

**Not covered here.**

* **What follows `OutLess`**, and whether it occurs at a first last step (item (3) of the task: neither a state nor a proof that there is none; not attempted).  In full its cases are, all with `OutFar`:
  * *at most one snug follower*, with far old targets, a foreign colour read or not, the target of `l` anywhere;
  * *the target of `l` not strictly inside, all snug followers of one colour, no follower beyond their row*: with a foreign colour and no far old targets the shape of `OutLess.shape`; with far old targets and no foreign colour the one of `lowest`;
    with both only what `OutLess.foreign` says;
  * *the same with `Level`*: `h` is on the way of each snug follower, and each follower beyond their row has its own row under `h` on its way;
  * *the target of `l` strictly inside, and `Pinned`*, with a foreign colour or far old targets; also when no follower is beyond the row of a snug one.
* So item (2), `FarAims` without `Foreign`, is open in all four cases, and item (1) in all of them too.
* The cases are not shown to be disjoint, no run or state with `Aside` or `OutLess` is given, and `OutLess` is not shown to be strictly smaller than `OutFar`.  If the targets of both leaders are off their base columns, `HomeLast` is stated for one only.
* **The target of `l'` strictly inside**: `InLess` is taken over from `SevenLastHomeInRest.lean` as it is; it is its own task.
* **A leader off its base column at `t`**, but for `over_of_aside`, which asks for the state only; and case C (both targets on the base columns).
* **`n = 6`** in the theorems at the first last step (`over_of_aside` and `over_of_beyond` hold there), odd teams, case A2.1.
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

namespace SevenLastHomeOutFar

open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenMixed (Turn Snd Duo)
open Settle (Cells)
open SevenSeenInside (seenBy)
open SevenLooseBreak (Low Opn)
open SevenLooseInner (LastStep)
open SevenLastOutsideOld (RestRooted)
open SevenRowGroups (offs_base)
open SevenReturns (offs_mix offs_inj)
open SevenLastFalls (Views rk_close)
open SevenLastHomeOld (not_out in_of_snd)
open SevenLastHomeWide (height)
open SevenLastHomeFew (hull)
open SevenLastHomeStrip (Free Reads)
open SevenLastHomeJoin (OnRow Foreign FarAims OutLeft)
open SevenLastHomeRest (Win Room Sparse Lean leaveEpochs restEpochs)
open SevenLastHomeOutRest (OutFar serve_top still_off)
open SevenLastHomeInRest (Held InLess)

/-! ## 1. Heights -/

/-- The heights `y`, `z` are both more than `1/4` above `R`, or both at least `1/2` below it. -/
def Beyond (R y z : ℝ) : Prop := (R + 1 / 4 < y ∧ R + 1 / 4 < z) ∨ (y ≤ R - 1 / 2 ∧ z ≤ R - 1 / 2)

/-- The heights `y`, `z` are strictly on one side of `a`. -/
def OneSide (a y z : ℝ) : Prop := (a < y ∧ a < z) ∨ (y < a ∧ z < a)

theorem Beyond.mix {R y z β : ℝ} (h : Beyond R y z) (b0 : 0 ≤ β) (b1 : β ≤ 1) : Beyond R (y + β * (z - y)) z := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact .inl ⟨(lt_min h1 h2).trans_le (hull (min_le_left y z) (le_max_left y z) (min_le_right y z) (le_max_right y z) b0 b1).1, h2⟩
  · exact .inr ⟨(hull (min_le_left y z) h1 (min_le_right y z) h2 b0 b1).2, h2⟩

theorem OneSide.mix {a y z β : ℝ} (h : OneSide a y z) (b0 : 0 ≤ β) (b1 : β ≤ 1) : OneSide a (y + β * (z - y)) z := by
  have k := hull (min_le_left y z) (le_max_left y z) (min_le_right y z) (le_max_right y z) b0 b1
  exact h.imp (fun ⟨h1, h2⟩ => ⟨(lt_min h1 h2).trans_le k.1, h2⟩) fun ⟨h1, h2⟩ => ⟨k.2.trans_lt (max_lt h1 h2), h2⟩

/-- Two heights within `1/4` of `y₀` are on one side of each `a` that is farther from `y₀`. -/
theorem side_near {a y z y₀ : ℝ} (h1 : |y - y₀| ≤ 1 / 4) (h2 : |z - y₀| ≤ 1 / 4) (h : 1 / 4 < |a - y₀|) : OneSide a y z := by
  obtain ⟨a1, a2⟩ := abs_le.1 h1
  obtain ⟨a3, a4⟩ := abs_le.1 h2
  rcases lt_abs.1 h with h | h
  · exact .inr ⟨by linarith, by linarith⟩
  · exact .inl ⟨by linarith, by linarith⟩

theorem beyond_near {R y z y₀ : ℝ} (h1 : |y - y₀| ≤ 1 / 4) (h2 : |z - y₀| ≤ 1 / 4) (h : R + 3 / 4 ≤ y₀ ∨ y₀ ≤ R - 1) : Beyond R y z := by
  obtain ⟨a1, a2⟩ := abs_le.1 h1
  obtain ⟨a3, a4⟩ := abs_le.1 h2
  exact h.imp (fun h => ⟨by linarith, by linarith⟩) fun h => ⟨by linarith, by linarith⟩

/-- A height that is not beside a falling way is on it. -/
theorem between {a y z : ℝ} (h : ¬ OneSide a y z) (hz : z ≤ y) : z ≤ a ∧ a ≤ y :=
  ⟨not_lt.1 fun k => h (.inl ⟨k.trans_le hz, k⟩), not_lt.1 fun k => h (.inr ⟨k, hz.trans_lt k⟩)⟩

section static

variable {n m : ℕ} {x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b b' ρ X Z h d : ℝ} {l l' i g g' v k : Fin n} {z : ℝ × ℝ} {a c : Fin m}

/-- **Rows of two colours**, the one of `a` under a reading `Z`, the one of `c` under `X`. -/
theorem rows_apart (ha : a ∈ palette col) (hc : c ∈ palette col) (ne : a ≠ c) (h2 : Z ≤ X) :
    row X (rk (palette col) c) + 1 - (X - Z) ≤ row Z (rk (palette col) a) ∨ row Z (rk (palette col) a) ≤ row X (rk (palette col) c) - 1 := by
  unfold row
  rcases Nat.lt_trichotomy (rk (palette col) a) (rk (palette col) c) with h | h | h
  · have : (rk (palette col) a : ℝ) + 1 ≤ rk (palette col) c := by exact_mod_cast h
    left; linarith
  · exact absurd (rk_close ha hc (by rw [h, sub_self, abs_zero]; norm_num)) ne
  · have : (rk (palette col) c : ℝ) + 1 ≤ rk (palette col) a := by exact_mod_cast h
    right; linarith

/-- **Rows under a height that is itself near a row** are half way between the rows: more than `1/4` from each of them. -/
theorem half_way (p q j : ℕ) (z1 : X - 1 / 4 < Z) (z2 : Z ≤ X) (h1 : row X p - 1 / 4 < h) (h2 : h ≤ row X p) : 1 / 4 < |row h j - row Z q| := by
  unfold row at h1 h2 ⊢
  rcases Nat.lt_or_ge (j + p) q with k | k
  · have : ((j : ℝ) + p) + 1 ≤ q := by exact_mod_cast k
    exact lt_abs.2 (.inl (by linarith))
  · have : (q : ℝ) ≤ j + p := by exact_mod_cast k
    exact lt_abs.2 (.inr (by linarith))

/-- **A witness against a service at the height `h`**: `g` or `g'`, with `h` beside its way; or `v`, if `h` is less than `1/4` below the row of `g` or on it, with its own row under `h` beside its way.  `x` are the places, `y` the targets. -/
def Wit (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (X h : ℝ) (g g' v k : Fin n) : Prop :=
  ((k = g ∨ k = g') ∧ OneSide h (x k).2 (y k).2) ∨ (k = v ∧ (rowOf col X g - 1 / 4 < h ∧ h ≤ rowOf col X g) ∧ OneSide (rowOf col h v) (x v).2 (y v).2)

/-- It is neither at `h` nor on its row under `h`. -/
theorem Wit.off (w : Wit col x y X h g g' v k) (hd : d < 1 / 4) (low : h ≤ X - 3 / 4) (hp : ∀ i, i = g ∨ i = g' → -d ≤ gap col x X i) (B : Beyond (rowOf col X g) (x v).2 (y v).2) :
    (x k).2 ≠ h ∧ (x k).2 ≠ rowOf col h k := by
  rcases w with ⟨hk, w⟩ | ⟨rfl, ⟨h1, h2⟩, w⟩
  · refine ⟨fun h' => ?_, fun h' => ?_⟩
    · rcases w with ⟨w, -⟩ | ⟨w, -⟩ <;> linarith
    · have h1 := hp k hk
      have h2 := height col x X k
      unfold rowOf row at h'
      linarith
  · refine ⟨fun h' => ?_, fun h' => ?_⟩
    · rcases B with ⟨B, -⟩ | ⟨B, -⟩ <;> linarith
    · rcases w with ⟨w, -⟩ | ⟨w, -⟩ <;> linarith

/-! ## 2. One look -/

/-- **While `l` is off its base column a *Look* of a follower keeps its height**, if `l'` is exactly at home and, for a follower `i` of the half of `l`, some follower beside `i` is neither at the height of `l'` nor on its row under it.  In a service
this one would be at the reading, the height of `l'`, or on its row; in a final phase it is on its row, and `SevenLastHomeOutRest.still_off` applies. -/
theorem still_by (tm : Team x col e) (n6 : 6 ≤ n) (even : ¬ Odd n) (lead : Leads x b l) (lead' : Leads x b' l') (ne : b ≠ b') (two : ∀ β p, Leads x β p → (β = b ∧ p = l) ∨ (β = b' ∧ p = l'))
    (away : (x l).1 ≠ b) (home' : (x l').1 = b') (low : (x l').2 ≤ X - 3 / 4) (hd : d < 1 / 4) (hH : ¬ ∃ H, HomeX x H) (hW : ¬ ∃ H, WaitX x H) (hi : Inner n (x i).1) (hT : Turn col x i ρ z)
    (hg : ∃ g₀, g₀ ≠ i ∧ Inner n (x g₀).1 ∧ -d ≤ gap col x X g₀ ∧ gap col x X g₀ ≤ 0)
    (hv : Own b (x i).1 → ∃ v, v ≠ i ∧ Inner n (x v).1 ∧ (x v).2 ≠ (x l').2 ∧ (x v).2 ≠ rowOf col (x l').2 v) : z.2 = (x i).2 := by
  by_contra hz
  obtain ⟨β, q, Ξ, k, R, -, -⟩ := SevenLateSignals.gate_both tm n6 even hW hH hi.foll hT (fun h => hz (by rw [h])) ⟨b, l, lead, away⟩
  obtain ⟨rfl, rfl⟩ : β = b ∧ q = l := (two β q R.lead).resolve_right fun ⟨h1, h2⟩ => by
    subst h1 h2
    exact SevenMixed.sig_off lead'.1 (tm.onCol hi.foll) R.own hi.foll R.k1 R.k2 ((congrArg Prod.fst R.point).symm.trans home')
  obtain ⟨v, vi, mv, v1, v2⟩ := hv R.own
  have sigb : ∀ {f Y}, Foll n (x f).1 → Own b' (x f).1 → (signalFor col x b' Y f).1 ≠ b' := fun {f Y} hf ho =>
    SevenMixed.sig_off lead'.1 (tm.onCol hf) ho hf (rk_pos (mem_palette col f)) (rk_le _ _)
  rcases R.leads b' l' lead' ne.symm with ⟨f, hf, ho, s, -, -, ex⟩ | ⟨-, rows⟩
  · have hs : s = 0 := by
      have h6 : (x l').1 = b' + s * ((signalFor col x b' Ξ f).1 - b') := congrArg Prod.fst ex
      exact (mul_eq_zero.1 (by linarith : s * ((signalFor col x b' Ξ f).1 - b') = 0)).resolve_right (sub_ne_zero.2 (sigb hf ho))
    have top : (x l').2 = Ξ := by rw [ex, hs]; unfold onWay; simp
    rcases R.other v mv.foll vi with (h | h) | ⟨-, -, γ, p, hp, ho', hne, h⟩
    · exact v1 (h.trans top.symm)
    · exact v2 (by rw [top]; exact h)
    · rcases two γ p hp with ⟨h1, -⟩ | ⟨h1, h2⟩
      · exact absurd h1 hne
      · subst h1 h2
        exact absurd ((congrArg Prod.fst h).symm.trans home') (sigb mv.foll ho')
  · obtain ⟨g₀, gi, mg, g1, g2⟩ := hg
    have eg : gap col x Ξ g₀ = 0 := sub_eq_zero.2 (rows g₀ mg.foll gi)
    have ev : gap col x Ξ v = 0 := sub_eq_zero.2 (rows v mv.foll vi)
    rw [SevenLastHomeFew.gap_shift (X := X)] at eg ev
    exact hz (still_off tm n6 even lead lead' ne two away home' low hd hH hW hi hT ⟨g₀, gi, mg, g1, g2⟩ fun _ => .inr ⟨v, vi, mv, ⟨by linarith, by linarith⟩, v1⟩)

/-- **A good view of `l` with both leaders at home leaves it on its base column**, if some follower is neither at the height of `l'` nor on its row under it. -/
theorem look_by (C : Room x col e b b' l l' g g' X d) (n6 : 6 ≤ n) (hc : Cells x e) (hv : Inner n (x v).1) (v1 : (x v).2 ≠ (x l').2) (v2 : (x v).2 ≠ rowOf col (x l').2 v)
    (hT : Turn col x l ρ z) (hW : ¬ ∃ H, WaitX x H) (hS : Snd col x l) : z.1 = b := by
  obtain ⟨c, hcK, -, Ξ, hI | hF⟩ := hS
  · exfalso
    have top := (serve_top C.tm C.lead hI C.lead' C.home').1
    obtain ⟨S, -⟩ := SevenSeenService.serve_of C.tm C.lead hI
    rcases (S.foll v hv.foll).2 with ⟨-, h1 | h1⟩ | ⟨-, -, -, ρ, q, hq, ho, h1, -⟩
    · exact v1 (h1.trans top.symm)
    · exact v2 (by rw [top]; exact h1)
    · exact absurd ((congrArg Prod.fst h1).symm.trans (C.homes ρ q hq)) (SevenMixed.sig_off hq.1 (C.tm.onCol hv.foll) ho hv.foll (rk_pos (mem_palette col v)) (rk_le _ _))
  have hH : ¬ ∃ H, HomeX x H := fun ⟨H, hH⟩ => by
    obtain ⟨β, p, hp, h⟩ := hH.2.2
    exact h (C.homes β p hp)
  obtain ⟨zt, β, -, -, ez, -, h⟩ := SevenSeenOver.lead_go C.tm C.even C.lead hT hH hW C.inn hcK hF (SevenLooseInner.row_ex C.tm hc n6 C.even C.lead hF)
  have h1 : zt.1 = b := by
    rcases h with ⟨-, h⟩ | ⟨-, h, -⟩
    · rw [h]
    · exact h
  rw [ez]; unfold partWay; simp only [h1, C.home]; ring

/-- **In the view of `i` one of `g`, `g'` is on its row**, both leaders on their base columns; `SevenLastHomeInRest.Fog.on_row` has the same argument for places with a follower in a foreign band. -/
theorem on_row (C : Room x col e b b' l l' g g' X d) (hi : Inner n (x i).1) (ng : ∀ k, k = g ∨ k = g' → k ≠ i) (V : Views col x i a Z) : ∃ f, (f = g ∨ f = g') ∧ gap col x Z f = 0 := by
  by_contra hn
  push Not at hn
  have off : ∀ f, f = g ∨ f = g' → ∃ β p, Leads x β p ∧ (∀ k, k ≠ i → Inner n (x k).1 → col k = col f → |(x f).1 - β| ≤ |(x k).1 - β|) ∧ col i = col f ∧ |(x i).1 - β| < |(x f).1 - β| := fun f hf => by
    obtain ⟨β, p, hp, hc, -, H, -⟩ := (V.others f (ng f hf) (C.free f hf).1.1.foll).2 (hn f hf)
    have h : ¬ (col i = col f → |(x f).1 - β| ≤ |(x i).1 - β|) := fun hle => C.no (C.free f hf).1 hp ⟨hc.symm, fun k hk hkc => by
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
  have h1 := H₁ g' (ng g' (.inr rfl)) mg' cc
  have h2 := H₂ g (ng g (.inl rfl)) mg cc.symm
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

/-- **A *Look* of a follower `v` away from the row of `g`**, both leaders on their base columns: it keeps its height; or its place and its new target are within `1/4` of one height `y₀`, a row of another colour than that of `g`, and so also more
than `1/4` from its own row under each `h` that is near the row of `g`. -/
theorem far_look (C : Room x col e b b' l l' g g' X d) (hi : Inner n (x v).1) {s : ℝ} (B : Beyond (rowOf col X g) (x v).2 s) (hT : Turn col x v ρ z) :
    z.2 = (x v).2 ∨ ∃ y₀, |(x v).2 - y₀| ≤ 1 / 4 ∧ |z.2 - y₀| ≤ 1 / 4 ∧ (rowOf col X g + 3 / 4 ≤ y₀ ∨ y₀ ≤ rowOf col X g - 1) ∧
      ∀ h, rowOf col X g - 1 / 4 < h → h ≤ rowOf col X g → 1 / 4 < |rowOf col h v - y₀| := by
  have sm := C.small
  by_cases hvg : v = g ∨ v = g'
  · obtain ⟨hf, h1, h2⟩ := C.free v hvg
    exact .inl ((C.foll hi ⟨by linarith, by linarith⟩ hT).2 hf)
  rcases SevenLastFalls.look_read C.tm C.even hi.foll hT C.homes with h | ⟨a, Z, V, β, s, b0, b1, ez, hs, -⟩
  · exact .inl (by rw [h])
  right
  obtain ⟨f, hf, e0⟩ := on_row C hi (fun k hk h => hvg (h ▸ hk)) V
  obtain ⟨-, g1, g2⟩ := C.free f hf
  rw [SevenLastHomeFew.gap_shift (X := X)] at e0
  have own := V.own.1
  obtain ⟨o1, o2⟩ := abs_le.1 own
  obtain ⟨s1, s2⟩ := abs_le.1 hs
  have ne : a ≠ col g := fun h => by
    rw [h] at o1 o2
    unfold Beyond rowOf at B
    unfold row at o1 o2 B
    rcases B with ⟨B, -⟩ | ⟨B, -⟩ <;> linarith
  refine ⟨row Z (rk (palette col) a), own, ?_, ?_, fun h h1 h2 => half_way _ _ _ (by linarith) (by linarith) h1 h2⟩
  · have e1 : z.2 - row Z (rk (palette col) a) = ((x v).2 - row Z (rk (palette col) a)) + β * (s - ((x v).2 - row Z (rk (palette col) a))) := by rw [ez]; ring
    rw [e1]
    exact abs_le.2 (hull o1 o2 s1 s2 b0 b1)
  · exact (rows_apart V.mem (mem_palette col g) ne (by linarith : Z ≤ X)).imp (fun h => by unfold rowOf; linarith) fun h => h

end static

/-! ## 3. A state that lasts -/

section time

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g g' i j v k : Fin w.1.n} {a : Fin w.1.m} {s t T N J : ℕ} {H X d h : ℝ}

/-- **What is asked while `l'` is still at home at the height `h`**: `l` and its target are not strictly inside, and there is a witness (`Wit`); or beside each follower of the half of `l` there is one. -/
def Guard (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (l g g' v : Fin w.1.n) (X h : ℝ) (t : ℕ) : Prop :=
  (Held r α c b l t ∧ ∃ k, Wit w.1.col (plc r α c t) (tgt r α c t) X h g g' v k) ∨
    ∀ i, Inner w.1.n (plc r α c t i).1 → Own b (plc r α c t i).1 → ∃ k, k ≠ i ∧ Wit w.1.col (plc r α c t) (tgt r α c t) X h g g' v k

/-- **The state**, places and targets.  Two free followers `g`, `g'` at most `d < 1/4` below their rows under `X` and not above (`pair`); a follower `v` whose place and target are `Beyond` the row of `g` (`far`); the target of `l'` is outside, and
`l'` is outside too, or exactly at home at `h ≤ X - 3/4`, and then `Guard` (`way`).  Nothing is asked of the other followers. -/
structure Aside (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' g g' v : Fin w.1.n) (X d h : ℝ) (t : ℕ) : Prop where
  small : d < 1 / 4
  gg : g ≠ g'
  low : h ≤ X - 3 / 4
  pair : ∀ i, i = g ∨ i = g' → Free (plc r α c t) w.1.col b b' l l' i ∧ (-d ≤ gap w.1.col (plc r α c t) X i ∧ gap w.1.col (plc r α c t) X i ≤ 0) ∧
    (-d ≤ gap w.1.col (tgt r α c t) X i ∧ gap w.1.col (tgt r α c t) X i ≤ 0)
  hv : Inner w.1.n (plc r α c t v).1
  far : Beyond (rowOf w.1.col X g) (plc r α c t v).2 (tgt r α c t v).2
  way : 0 < offs b' (tgt r α c t l').1 ∧ (0 < offs b' (plc r α c t l').1 ∨ ((plc r α c t l').1 = b' ∧ (plc r α c t l').2 = h ∧ Guard r α c b l g g' v X h t))

namespace Aside

/-- **No homecoming**: `g` and `v` have different heights. -/
theorem no_home (A : Aside r α c b b' l l' g g' v X d h t) : ¬ ∃ H, HomeX (plc r α c t) H := fun ⟨H, hH⟩ => by
  obtain ⟨hf, ⟨h1, h2⟩, -⟩ := A.pair g (.inl rfl)
  have h3 := hH.1 g hf.1
  have h4 := hH.1 v A.hv
  have sm := A.small
  unfold gap at h1 h2
  rcases A.far with ⟨B, -⟩ | ⟨B, -⟩ <;> linarith

/-- While both leaders are on their base columns the places are those of `Room`. -/
theorem room (A : Aside r α c b b' l l' g g' v X d h t) (D : Duo r α c e b b' l l') (z : (plc r α c t l).1 = b) (z' : (plc r α c t l').1 = b') : Room (plc r α c t) w.1.col e b b' l l' g g' X d := by
  have z0 : offs b (plc r α c t l).1 ≤ 0 := by rw [z, offs_base D.b0]
  have z0' : offs b' (plc r α c t l').1 ≤ 0 := by rw [z', offs_base D.b0']
  refine ⟨SevenLastMono.team_in D z0 z0', D.even, D.lead t, D.lead' t, fun β p hp => D.third hp, fun β p hp => ?_, z, z', A.small, A.gg, fun i hi => ⟨(A.pair i hi).1, (A.pair i hi).2.1⟩⟩
  rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [not_out D.b0 z0, not_out D.b0' z0']

/-- A witness is a follower neither at `h` nor on its row under `h`. -/
theorem wit (A : Aside r α c b b' l l' g g' v X d h t) (hk : Wit w.1.col (plc r α c t) (tgt r α c t) X h g g' v k) :
    Inner w.1.n (plc r α c t k).1 ∧ (plc r α c t k).2 ≠ h ∧ (plc r α c t k).2 ≠ rowOf w.1.col h k := by
  refine ⟨?_, hk.off A.small A.low (fun i hi => (A.pair i hi).2.1.1) A.far⟩
  rcases hk with ⟨hk, -⟩ | ⟨rfl, -⟩
  exacts [(A.pair k hk).1.1, A.hv]

/-- **A look of a follower keeps its height, or both leaders are on their base columns.** -/
theorem turn (A : Aside r α c b b' l l' g g' v X d h t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n6 : 6 ≤ w.1.n) (hj : Inner w.1.n (plc r α c t j).1)
    (hT : Turn w.1.col (plc r α c t) j (δ / α) (tgt r α c (t + 1) j)) : (tgt r α c (t + 1) j).2 = (plc r α c t j).2 ∨ ((plc r α c t l).1 = b ∧ (plc r α c t l').1 = b') := by
  have D := O.duo
  rcases lt_or_ge 0 (offs b' (plc r α c t l').1) with z' | z'
  · exact .inl (by rw [SevenLastInsideOld.out_still O ht hj hT (D.lead' t) z'])
  obtain ⟨k1, k2, G⟩ := A.way.2.resolve_left (not_lt.2 z')
  rcases lt_or_ge 0 (offs b (plc r α c t l).1) with z | z
  · exact .inl (by rw [SevenLastInsideOld.out_still O ht hj hT (D.lead t) z])
  by_cases hl : (plc r α c t l).1 = b
  · exact .inr ⟨hl, k1⟩
  refine .inl (still_by (SevenLastMono.team_in D z z') n6 D.even (D.lead t) (D.lead' t) D.ne (fun β p hp => D.third hp) hl k1 (k2.trans_le A.low) A.small A.no_home (O.no_wait ht) hj hT ?_ fun ho => ?_)
  · by_cases h : g = j
    · exact ⟨g', fun h' => A.gg (h.trans h'.symm), (A.pair g' (.inr rfl)).1.1, (A.pair g' (.inr rfl)).2.1⟩
    · exact ⟨g, h, (A.pair g (.inl rfl)).1.1, (A.pair g (.inl rfl)).2.1⟩
  · rcases G with ⟨G, -⟩ | G
    · exact absurd (offs_inj D.b0 ((le_antisymm z G.1).trans (offs_base D.b0).symm)) hl
    · obtain ⟨k, kj, hk⟩ := G j hj ho
      rw [k2]
      exact ⟨k, kj, A.wit hk⟩

/-- **One event for `g` and `g'`**: the target keeps its height, the place goes towards it. -/
theorem pair_next (A : Aside r α c b b' l l' g g' v X d h t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n6 : 6 ≤ w.1.n) (hk : k = g ∨ k = g') :
    (tgt r α c (t + 1) k).2 = (tgt r α c t k).2 ∧ ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ (plc r α c (t + 1) k).2 = (plc r α c t k).2 + β * ((tgt r α c t k).2 - (plc r α c t k).2) := by
  have D := O.duo
  have sm := A.small
  obtain ⟨hf, ⟨h1, h2⟩, -⟩ := A.pair k hk
  rcases D.one t k with ⟨β, b0, b1, e1, e2⟩ | ⟨-, e0, e1, hT⟩
  · exact ⟨by rw [e2], β, b0, b1, by rw [e1]; rfl⟩
  · refine ⟨?_, 0, le_rfl, zero_le_one, by rw [e1]; ring⟩
    rw [e0]
    rcases A.turn O ht n6 hf.1 hT with h | ⟨z, z'⟩
    · exact h
    · exact ((A.room D z z').foll hf.1 ⟨by linarith, by linarith⟩ hT).2 hf

/-- **One event for `v`**: it stays `Beyond`, and on its side of its row under each height near the row of `g`. -/
theorem far_next (A : Aside r α c b b' l l' g g' v X d h t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n6 : 6 ≤ w.1.n) :
    Beyond (rowOf w.1.col X g) (plc r α c (t + 1) v).2 (tgt r α c (t + 1) v).2 ∧ ∀ y, rowOf w.1.col X g - 1 / 4 < y → y ≤ rowOf w.1.col X g →
      OneSide (rowOf w.1.col y v) (plc r α c t v).2 (tgt r α c t v).2 → OneSide (rowOf w.1.col y v) (plc r α c (t + 1) v).2 (tgt r α c (t + 1) v).2 := by
  have D := O.duo
  rcases D.one t v with ⟨β, b0, b1, e1, e2⟩ | ⟨-, e0, e1, hT⟩
  · rw [e1, e2]
    exact ⟨A.far.mix b0 b1, fun y _ _ S => S.mix b0 b1⟩
  · have B := A.far
    rw [e0] at B ⊢
    rw [e1]
    have stay : (tgt r α c (t + 1) v).2 = (plc r α c t v).2 → Beyond (rowOf w.1.col X g) (plc r α c t v).2 (tgt r α c (t + 1) v).2 ∧ ∀ y, rowOf w.1.col X g - 1 / 4 < y → y ≤ rowOf w.1.col X g →
        OneSide (rowOf w.1.col y v) (plc r α c t v).2 (plc r α c t v).2 → OneSide (rowOf w.1.col y v) (plc r α c t v).2 (tgt r α c (t + 1) v).2 := fun h => by
      rw [h]; exact ⟨B, fun _ _ _ S => S⟩
    rcases A.turn O ht n6 A.hv hT with h | ⟨z, z'⟩
    · exact stay h
    rcases far_look (A.room D z z') A.hv B hT with h | ⟨y₀, h1, h2, h3, h4⟩
    · exact stay h
    · exact ⟨beyond_near h1 h2 h3, fun y y1 y2 _ => side_near h1 h2 (h4 y y1 y2)⟩

/-- A witness stays one. -/
theorem wit_next (A : Aside r α c b b' l l' g g' v X d h t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n6 : 6 ≤ w.1.n) (hk : Wit w.1.col (plc r α c t) (tgt r α c t) X h g g' v k) :
    Wit w.1.col (plc r α c (t + 1)) (tgt r α c (t + 1)) X h g g' v k := by
  rcases hk with ⟨hk, S⟩ | ⟨rfl, ⟨h1, h2⟩, S⟩
  · obtain ⟨e1, β, b0, b1, e2⟩ := A.pair_next O ht n6 hk
    exact .inl ⟨hk, by rw [e1, e2]; exact S.mix b0 b1⟩
  · exact .inr ⟨rfl, ⟨h1, h2⟩, (A.far_next O ht n6).2 h h1 h2 S⟩

/-- **`Guard` lasts** while `l'` is at home. -/
theorem guard_next (A : Aside r α c b b' l l' g g' v X d h t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n6 : 6 ≤ w.1.n) (k1 : (plc r α c t l').1 = b') (k2 : (plc r α c t l').2 = h)
    (G : Guard r α c b l g g' v X h t) : Guard r α c b l g g' v X h (t + 1) := by
  have D := O.duo
  rcases G with ⟨⟨s1, s2⟩, k, hk⟩ | G
  · refine .inl ⟨?_, k, A.wit_next O ht n6 hk⟩
    rcases D.one t l with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · unfold Held
      rw [e1, e2]
      refine ⟨?_, s2⟩
      show 0 ≤ offs b (_ + β * (_ - _))
      rw [offs_mix D.b0]
      nlinarith [mul_nonneg b0 s2, mul_nonneg (sub_nonneg.2 b1) s1]
    · refine ⟨by rw [e1]; exact s1, ?_⟩
      by_cases hS : Snd w.1.col (plc r α c t) l
      · obtain ⟨z, -⟩ := in_of_snd D hS
        obtain ⟨m1, m2, m3⟩ := A.wit hk
        have := look_by (A.room D (offs_inj D.b0 ((le_antisymm z s1).trans (offs_base D.b0).symm)) k1) n6 (D.cells t) m1 (by rw [k2]; exact m2) (by rw [k2]; exact m3) (D.look hl).2.2 (O.no_wait ht) hS
        rw [this, offs_base D.b0]
      · exact (le_min (by norm_num) s1).trans (D.symm.bad_mono hl ⟨A.no_home, hS⟩).1
  · refine .inr fun i hi ho => ?_
    have hi' := D.inner t hi
    rw [D.column (t + 1) hi'] at ho
    obtain ⟨k, ki, hk⟩ := G i hi' ho
    exact ⟨k, ki, A.wit_next O ht n6 hk⟩

/-- **The state lasts**, while the start is open. -/
theorem next (A : Aside r α c b b' l l' g g' v X d h t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n6 : 6 ≤ w.1.n) : Aside r α c b b' l l' g g' v X d h (t + 1) := by
  have D := O.duo
  refine ⟨A.small, A.gg, A.low, fun i hi => ?_, D.inner (t + 1) A.hv, (A.far_next O ht n6).1, ?_⟩
  · obtain ⟨hf, ⟨a1, a2⟩, a3, a4⟩ := A.pair i hi
    obtain ⟨h2, β, b0, b1, h3⟩ := A.pair_next O ht n6 hi
    have h4 : gap w.1.col (tgt r α c (t + 1)) X i = gap w.1.col (tgt r α c t) X i := by unfold gap; rw [h2]
    have h5 : gap w.1.col (plc r α c (t + 1)) X i = gap w.1.col (plc r α c t) X i + β * (gap w.1.col (tgt r α c t) X i - gap w.1.col (plc r α c t) X i) := by unfold gap; rw [h3]; ring
    rw [h4, h5]
    exact ⟨SevenLastHomeFar.free_same D (t + 1) hf, hull a1 a2 a3 a4 b0 b1, a3, a4⟩
  · obtain ⟨o1, o2⟩ := A.way
    rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e0, e1, -⟩
    · rw [e1, e2]
      refine ⟨o1, ?_⟩
      rcases b0.eq_or_lt with rfl | b0
      · rw [show partWay (plc r α c t l') (tgt r α c t l') 0 = plc r α c t l' from SevenRowGroups.part_zero]
        exact o2.imp id fun ⟨k1, k2, G⟩ => ⟨k1, k2, A.guard_next O ht n6 k1 k2 G⟩
      · left
        show 0 < offs b' (_ + β * (_ - _))
        rw [offs_mix D.b0']
        have h0 : 0 ≤ offs b' (plc r α c t l').1 := by
          rcases o2 with h | ⟨h, -⟩
          · exact h.le
          · rw [h, offs_base D.b0']
        nlinarith [mul_pos b0 o1, mul_nonneg (sub_nonneg.2 b1) h0]
    · have h1 : 0 < offs b' (plc r α c t l').1 := by rw [← e0]; exact o1
      have hS := SevenMixed.out_not_snd (col := w.1.col) (D.lead' t) h1 D.b0' l'
      rw [e1]
      exact ⟨(lt_min (by norm_num) h1).trans_le (D.bad_mono hl ⟨A.no_home, hS⟩).1, .inl h1⟩

end Aside

/-- **The start is over in time from `Aside`**, a statement on the state at `t` only, whatever the scheduler does after `t`: `l'` leaves within one epoch and never comes back, so no view is good, and there is no homecoming. -/
theorem over_of_aside (D : Duo r α c e b b' l l') (n6 : 6 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (A : Aside r α c b b' l l' g g' v X d h t) (hE : r.EpochsBetween (leaveEpochs J N) t T) : ∃ v ≤ T, Over r α c v := by
  by_contra hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  obtain ⟨t₁, ⟨t₁', E₁, h1⟩, hE⟩ := epochs_add 1 hE
  have h1 : t₁' ≤ t₁ := h1
  obtain ⟨t₂, ⟨t₂', E₂, h2⟩, hE⟩ := epochs_add 1 hE
  have h2 : t₂' ≤ t₂ := h2
  have h3 := epochs_le hE
  have h4 : t₁ ≤ t₂' := E₂.1
  have all : ∀ τ, t ≤ τ → τ ≤ T → Aside r α c b b' l l' g g' v X d h τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => A
    | succ τ hτ ih => exact fun h => (ih (by omega)).next O (by omega) n6
  obtain ⟨u, v1, v2, -, v3, -⟩ := SevenLooseCut.next_look D E₁ l'
  have out : ∀ τ, u ≤ τ → τ ≤ T → 0 < offs b' (plc r α c τ l').1 := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => intro _; rw [v3]; exact A.way.1
    | succ τ hτ ih =>
      intro h
      have h0 := ih (by omega)
      rcases D.one τ l' with ⟨β, b0, b1, e1, -⟩ | ⟨-, -, e1, -⟩
      · rw [e1]
        show 0 < offs b' (_ + β * (_ - _))
        rw [offs_mix D.b0']
        have := SevenLastBadInside.mix_lt b0 b1 (neg_lt_zero.2 h0) (neg_lt_zero.2 (all τ (by omega) (by omega)).way.1)
        linarith
      · rw [e1]; exact h0
  have mg := (A.pair g (.inl rfl)).1.1
  obtain ⟨q, q1, q2, -, q3, q4⟩ := SevenLooseCut.next_look D E₂ g
  have rest : ∀ τ, q ≤ τ → τ ≤ T → (plc r α c τ g).2 = (plc r α c q g).2 ∧ (tgt r α c τ g).2 = (plc r α c q g).2 := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨rfl, by rw [q4, q3]⟩
    | succ τ hτ ih =>
      intro h
      obtain ⟨i1, i2⟩ := ih (by omega)
      obtain ⟨e1, β, -, -, e2⟩ := (all τ (by omega) (by omega)).pair_next O (by omega) n6 (.inl rfl)
      exact ⟨by rw [e2, i1, i2]; ring, e1.trans i2⟩
  exact SevenLastHomeAlone.blind_over (g := g) (y := (plc r α c q g).2) (v := q) O hH hN hJ (D.inner 0 mg) (fun τ a1 a2 => (all τ (by omega) a2).no_home)
    (fun τ a1 a2 _ => SevenMixed.out_not_snd (D.lead' τ) (out τ (by omega) a2) D.b0' l') rest (epochs_earlier (by omega) hE)

/-! ## 4. At the first last step -/

/-- The follower `k` is free and on its row under `X`, with its target less than `1/4` below. -/
def Snug (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t : ℕ) (k : Fin w.1.n) : Prop :=
  OnRow r α c b b' l l' X t k ∧ -(1 / 4) < gap w.1.col (tgt r α c t) X k

/-- Its place is its row; its target is less than `1/4` lower. -/
theorem Snug.at (h : Snug r α c b b' l l' X t k) : (plc r α c t k).2 = rowOf w.1.col X k ∧ rowOf w.1.col X k - 1 / 4 < (tgt r α c t k).2 := by
  obtain ⟨⟨-, h1⟩, h2⟩ := h
  unfold gap at h1 h2
  exact ⟨by linarith, by linarith⟩

/-- **`OutLeft` with a follower beyond the row of `g`**: over in time, if `g`, `g'` are `Snug`, the place and the target of `v` are `Beyond` the row of `g`, and `Guard` holds.  A foreign colour may be read, and old targets may be far.  `sink` is what
`at_step` gives. -/
theorem over_of_beyond (D : Duo r α c e b b' l l') (n6 : 6 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (home' : (plc r α c t l').1 = b')
    (sink : ∀ j, Inner w.1.n (plc r α c t j).1 → (tgt r α c t j).2 ≤ (plc r α c t j).2) (h : OutLeft r α c b b' l l' X t) (gg : g ≠ g') (hg : Snug r α c b b' l l' X t g) (hg' : Snug r α c b b' l l' X t g')
    (hv : Inner w.1.n (plc r α c t v).1) (B : Beyond (rowOf w.1.col X g) (plc r α c t v).2 (tgt r α c t v).2) (G : Guard r α c b l g g' v X (plc r α c t l').2 t)
    (hE : r.EpochsBetween (leaveEpochs J N) t T) : ∃ v ≤ T, Over r α c v := by
  have le0 : ∀ {k}, Snug r α c b b' l l' X t k → gap w.1.col (tgt r α c t) X k ≤ 0 := fun {k} hk => by
    have h3 := sink k hk.1.1.1
    have h4 := hk.at.1
    unfold gap; linarith
  obtain ⟨d, hd⟩ : ∃ d, d = max (-gap w.1.col (tgt r α c t) X g) (-gap w.1.col (tgt r α c t) X g') := ⟨_, rfl⟩
  have d1 : -gap w.1.col (tgt r α c t) X g ≤ d := hd ▸ le_max_left _ _
  have d2 : -gap w.1.col (tgt r α c t) X g' ≤ d := hd ▸ le_max_right _ _
  have d0 : 0 ≤ d := by linarith [le0 hg]
  refine over_of_aside (g := g) (g' := g') (v := v) (X := X) (d := d) (h := (plc r α c t l').2) D n6 hF hH hN hJ ⟨?_, gg, h.low, fun i hi => ?_, hv, B, h.out, .inr ⟨home', rfl, G⟩⟩ hE
  · rw [hd]; exact max_lt (by linarith [hg.2]) (by linarith [hg'.2])
  · rcases hi with rfl | rfl
    · exact ⟨hg.1.1, by rw [hg.1.2]; exact ⟨by linarith, le_rfl⟩, by linarith, le0 hg⟩
    · exact ⟨hg'.1.1, by rw [hg'.1.2]; exact ⟨by linarith, le_rfl⟩, by linarith, le0 hg'⟩

/-- **`l'` is level with the `Snug` followers**: its height is on the way of each of them; and each follower beyond their row has its own row under this height on its way. -/
def Level (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop :=
  ∀ k, Snug r α c b b' l l' X t k → ((tgt r α c t k).2 ≤ (plc r α c t l').2 ∧ (plc r α c t l').2 ≤ (plc r α c t k).2) ∧
    ∀ v, Inner w.1.n (plc r α c t v).1 → Beyond (rowOf w.1.col X k) (plc r α c t v).2 (tgt r α c t v).2 →
      (tgt r α c t v).2 ≤ rowOf w.1.col (plc r α c t l').2 v ∧ rowOf w.1.col (plc r α c t l').2 v ≤ (plc r α c t v).2

/-- **The target of `l` strictly inside, and too few witnesses**: for two `Snug` followers and one beyond the row of the first, some follower of the half of `l` has no witness beside it. -/
def Pinned (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop :=
  offs b (tgt r α c t l).1 < 0 ∧ ∀ g g' v, g ≠ g' → Snug r α c b b' l l' X t g → Snug r α c b b' l l' X t g' → Inner w.1.n (plc r α c t v).1 →
    Beyond (rowOf w.1.col X g) (plc r α c t v).2 (tgt r α c t v).2 → ∃ i, (Inner w.1.n (plc r α c t i).1 ∧ Own b (plc r α c t i).1) ∧
      ∀ k, k ≠ i → ¬ Wit w.1.col (plc r α c t) (tgt r α c t) X (plc r α c t l').2 g g' v k

/-- **In `Pinned` the height of `l'` is on the way of `g` or `g'`**: two `Snug` followers with `h` beside their ways are witnesses beside every follower. -/
theorem Pinned.level (P : Pinned r α c b b' l l' X t) (sink : ∀ j, Inner w.1.n (plc r α c t j).1 → (tgt r α c t j).2 ≤ (plc r α c t j).2) (gg : g ≠ g') (hg : Snug r α c b b' l l' X t g)
    (hg' : Snug r α c b b' l l' X t g') (hv : Inner w.1.n (plc r α c t v).1) (B : Beyond (rowOf w.1.col X g) (plc r α c t v).2 (tgt r α c t v).2) :
    ∃ k, (k = g ∨ k = g') ∧ (tgt r α c t k).2 ≤ (plc r α c t l').2 ∧ (plc r α c t l').2 ≤ (plc r α c t k).2 := by
  obtain ⟨i, -, no⟩ := P.2 g g' v gg hg hg' hv B
  by_cases h : g = i
  · exact ⟨g', .inr rfl, between (fun S => no g' (fun h' => gg (h.trans h'.symm)) (.inl ⟨.inr rfl, S⟩)) (sink g' hg'.1.1.1)⟩
  · exact ⟨g, .inl rfl, between (fun S => no g h (.inl ⟨.inl rfl, S⟩)) (sink g hg.1.1.1)⟩

/-- **What is left with the target of `l'` outside**: `OutFar`; and at most one follower is `Snug`; or the target of `l` is not strictly inside, all `Snug` followers have one colour, and no follower is beyond their row, or `Level`; or `Pinned`. -/
structure OutLess (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop where
  old : OutFar r α c b b' l l' X t
  why : (∀ g g', Snug r α c b b' l l' X t g → Snug r α c b b' l l' X t g' → g = g') ∨
    (0 ≤ offs b (tgt r α c t l).1 ∧ (∀ g g', Snug r α c b b' l l' X t g → Snug r α c b b' l l' X t g' → w.1.col g = w.1.col g') ∧
      ((∀ g v, Snug r α c b b' l l' X t g → Inner w.1.n (plc r α c t v).1 → ¬ Beyond (rowOf w.1.col X g) (plc r α c t v).2 (tgt r α c t v).2) ∨ Level r α c b b' l l' X t)) ∨
    Pinned r α c b b' l l' X t

/-- **`SevenLastHomeInRest.over_of_foreign` closes no part of `OutFar`**: one of its hypotheses fails there, for `l'` as for `l`. -/
theorem no_foreign (h : OutFar r α c b b' l l' X t) : Sparse r α c b b' l l' X t ∨ (offs b (tgt r α c t l).1 < 0 ∧ Lean r α c X t ∧ SevenLastHomeInRest.Lean2 r α c X t) :=
  h.rest.why.imp id fun ⟨h1, i, h2⟩ => ⟨h1, ⟨i, h2⟩, i, i, fun v v' k k' => h2 v v' k.1 k'.1⟩

/-- **`OutLeft` at the first last step: over in time or `OutLess`**, any even `n ≥ 8`, any colours. -/
theorem over_or_outLess (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (restEpochs J N (SevenStartEnds.size δ w.1)) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) (h : OutLeft r α c b b' l l' X t) : (∃ v ≤ T, Over r α c v) ∨ OutLess r α c b b' l l' X t := by
  rcases SevenLastHomeOutRest.over_or_outFar D n8 hF hH hN hJ K st first hE home home' R h with hO | far
  · exact .inl hO
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  obtain ⟨sink, -⟩ := SevenLastHomeJoin.at_step O (by omega) hH hN K st first (epochs_fewer hE (by unfold restEpochs leaveEpochs; omega))
  have ends : ∀ {g g' v}, g ≠ g' → Snug r α c b b' l l' X t g → Snug r α c b b' l l' X t g' → Inner w.1.n (plc r α c t v).1 → Beyond (rowOf w.1.col X g) (plc r α c t v).2 (tgt r α c t v).2 →
      ¬ Guard r α c b l g g' v X (plc r α c t l').2 t := fun gg hg hg' hv B G =>
    hO (over_of_beyond D (by omega) hF hH hN hJ home' sink h gg hg hg' hv B G (epochs_fewer hE (by unfold restEpochs; omega)))
  refine .inr ⟨far, ?_⟩
  by_cases one : ∀ g g', Snug r α c b b' l l' X t g → Snug r α c b b' l l' X t g' → g = g'
  · exact .inl one
  right
  push Not at one
  obtain ⟨g, g', hg, hg', gg⟩ := one
  rcases lt_or_ge (offs b (tgt r α c t l).1) 0 with aim | aim
  · refine .inr ⟨aim, fun g g' v gg hg hg' hv B => ?_⟩
    have := ends gg hg hg' hv B
    unfold Guard at this
    obtain ⟨-, this⟩ := not_or.1 this
    push Not at this
    obtain ⟨i, h1, h2, h3⟩ := this
    exact ⟨i, ⟨h1, h2⟩, h3⟩
  left
  have held : Held r α c b l t := ⟨by rw [home, offs_base D.b0], aim⟩
  have none : ∀ {g g' v}, g ≠ g' → Snug r α c b b' l l' X t g → Snug r α c b b' l l' X t g' → Inner w.1.n (plc r α c t v).1 → Beyond (rowOf w.1.col X g) (plc r α c t v).2 (tgt r α c t v).2 →
      ∀ k, ¬ Wit w.1.col (plc r α c t) (tgt r α c t) X (plc r α c t l').2 g g' v k := fun gg hg hg' hv B k hk => ends gg hg hg' hv B (.inl ⟨held, k, hk⟩)
  have fall : ∀ {k}, Snug r α c b b' l l' X t k → (tgt r α c t k).2 ≤ (plc r α c t k).2 := fun hk => sink _ hk.1.1.1
  have hue : ∀ g g', Snug r α c b b' l l' X t g → Snug r α c b b' l l' X t g' → w.1.col g = w.1.col g' := fun g g' hg hg' => by
    by_contra hc
    obtain ⟨p1, p2⟩ := hg.at
    obtain ⟨p3, p4⟩ := hg'.at
    have f1 := fall hg
    have f2 := fall hg'
    have ap := rows_apart (mem_palette w.1.col g') (mem_palette w.1.col g) (Ne.symm hc) (le_refl X)
    change rowOf w.1.col X g + 1 - (X - X) ≤ rowOf w.1.col X g' ∨ rowOf w.1.col X g' ≤ rowOf w.1.col X g - 1 at ap
    have B : Beyond (rowOf w.1.col X g) (plc r α c t g').2 (tgt r α c t g').2 := ap.imp (fun h => ⟨by linarith, by linarith⟩) fun h => ⟨by linarith, by linarith⟩
    have no := none (fun h => hc (by rw [h])) hg hg' hg'.1.1.1 B
    obtain ⟨u1, u2⟩ := between (fun S => no g (.inl ⟨.inl rfl, S⟩)) f1
    obtain ⟨u3, u4⟩ := between (fun S => no g' (.inl ⟨.inr rfl, S⟩)) f2
    rcases ap with h | h <;> linarith
  refine ⟨aim, hue, ?_⟩
  by_cases nb : ∀ g v, Snug r α c b b' l l' X t g → Inner w.1.n (plc r α c t v).1 → ¬ Beyond (rowOf w.1.col X g) (plc r α c t v).2 (tgt r α c t v).2
  · exact .inl nb
  right
  push Not at nb
  obtain ⟨k₀, v₀, hk₀, hv₀, B₀⟩ := nb
  intro k hk
  obtain ⟨k', kk, hk'⟩ : ∃ k', k ≠ k' ∧ Snug r α c b b' l l' X t k' := by
    by_cases h : k = g
    · exact ⟨g', fun h' => gg (h.symm.trans h'), hg'⟩
    · exact ⟨g, h, hg⟩
  have er : rowOf w.1.col X k₀ = rowOf w.1.col X k := by unfold rowOf; rw [hue k₀ k hk₀ hk]
  rw [er] at B₀
  have lev := between (fun S => none kk hk hk' hv₀ B₀ k (.inl ⟨.inl rfl, S⟩)) (fall hk)
  obtain ⟨p1, p2⟩ := hk.at
  exact ⟨lev, fun v hv B => between (fun S => none kk hk hk' hv B v (.inr ⟨rfl, ⟨by linarith, by linarith⟩, S⟩)) (sink v hv)⟩

/-- **A foreign colour in the residual**, the target of `l` not strictly inside, two `Snug` followers: the colour that the follower takes for its own is the one of all `Snug` followers.  With any other colour the start is over in time. -/
theorem OutLess.foreign (h : OutLess r α c b b' l l' X t) (D : Duo r α c e b b' l l') (aim : 0 ≤ offs b (tgt r α c t l).1) (two : ∃ g g', g ≠ g' ∧ Snug r α c b b' l l' X t g ∧ Snug r α c b b' l l' X t g')
    (hc : SevenLooseCut.Called r α c t i) (V : Views w.1.col (plc r α c t) i a X) : ∀ k, Snug r α c b b' l l' X t k → w.1.col k = a := fun k hk => by
  by_contra ne
  have own := V.own.1
  have e0 : tgt r α c t i = plc r α c t i := (D.look hc.2.1).1
  have B : Beyond (rowOf w.1.col X k) (plc r α c t i).2 (tgt r α c t i).2 := by
    rw [e0]
    exact beyond_near own own ((rows_apart V.mem (mem_palette w.1.col k) (Ne.symm ne) (le_refl X)).imp (fun h => by unfold rowOf; linarith) fun h => h)
  rcases h.why with h | ⟨-, -, h | h⟩ | h
  · obtain ⟨g, g', gg, hg, hg'⟩ := two
    exact gg (h g g' hg hg')
  · exact h k i hk hc.1 B
  · obtain ⟨⟨h1, h2⟩, h3⟩ := h k hk
    obtain ⟨p1, p2⟩ := hk.at
    obtain ⟨h4, h5⟩ := h3 i hc.1 B
    rw [e0] at h4
    have S := side_near own own (half_way (X := X) (Z := X) (h := (plc r α c t l').2) (rk (palette w.1.col) (w.1.col k)) _ (rk (palette w.1.col) (w.1.col i)) (by linarith) le_rfl (by unfold rowOf at p2; linarith) (by unfold rowOf at p1; linarith))
    unfold rowOf at h4 h5
    rcases S with ⟨S, -⟩ | ⟨S, -⟩ <;> linarith
  · exact absurd h.1 (not_lt.2 aim)

/-- **No follower beyond the row, no foreign colour read**: two `Snug` followers `g`, `g'` of one colour, all places near their rows.  Then this colour has the lowest row; each follower of another colour is at least `3/4` above the row with its target
at most `1/4` above it, so on a way of at least `1/2`; and `l'` is between `1/2` and `3/4` above the row. -/
theorem lowest (h : OutLeft r α c b b' l l' X t) (sink : ∀ j, Inner w.1.n (plc r α c t j).1 → (tgt r α c t j).2 ≤ (plc r α c t j).2)
    (near : ∀ j, Inner w.1.n (plc r α c t j).1 → |gap w.1.col (plc r α c t) X j| ≤ 1 / 4) (gg : g ≠ g') (hg : Snug r α c b b' l l' X t g) (hg' : Snug r α c b b' l l' X t g') (hc : w.1.col g = w.1.col g')
    (no : ∀ v, Inner w.1.n (plc r α c t v).1 → ¬ Beyond (rowOf w.1.col X g) (plc r α c t v).2 (tgt r α c t v).2) :
    (∀ v, Inner w.1.n (plc r α c t v).1 → w.1.col v ≠ w.1.col g → rowOf w.1.col X g + 3 / 4 ≤ (plc r α c t v).2 ∧ (tgt r α c t v).2 ≤ rowOf w.1.col X g + 1 / 4) ∧
      rowOf w.1.col X g + 1 / 2 < (plc r α c t l').2 ∧ (plc r α c t l').2 ≤ rowOf w.1.col X g + 3 / 4 := by
  have others : ∀ v, Inner w.1.n (plc r α c t v).1 → w.1.col v ≠ w.1.col g → rowOf w.1.col X g + 3 / 4 ≤ (plc r α c t v).2 ∧ (tgt r α c t v).2 ≤ rowOf w.1.col X g + 1 / 4 := fun v hv ne => by
    obtain ⟨n1, n2⟩ := abs_le.1 (near v hv)
    have s1 := sink v hv
    have ap := rows_apart (mem_palette w.1.col v) (mem_palette w.1.col g) ne (le_refl X)
    change rowOf w.1.col X g + 1 - (X - X) ≤ rowOf w.1.col X v ∨ rowOf w.1.col X v ≤ rowOf w.1.col X g - 1 at ap
    unfold gap at n1 n2
    rcases ap with ap | ap
    · exact ⟨by linarith, not_lt.1 fun h => no v hv (.inl ⟨by linarith, h⟩)⟩
    · exact absurd (.inr ⟨by linarith, by linarith⟩) (no v hv)
  have top : (plc r α c t l').2 ≤ rowOf w.1.col X g + 3 / 4 := not_lt.1 fun hh => h.few ⟨g, g', gg, fun j hj => by
    rcases hj with rfl | rfl
    · exact ⟨hg.1, .inr hh⟩
    · exact ⟨hg'.1, .inr (by unfold rowOf at hh ⊢; rw [← hc]; exact hh)⟩⟩
  refine ⟨others, ?_, top⟩
  obtain ⟨g₀, i₀, deep⟩ := h.deep
  by_cases c0 : w.1.col g₀ = w.1.col g
  · have n1 := (abs_le.1 (near g₀ i₀)).1
    unfold gap rowOf at n1
    rw [c0] at n1
    unfold rowOf; linarith
  · linarith [(others g₀ i₀ c0).1]

/-- **Without far old targets two followers are `Snug`**; so the first case of `OutLess` needs `FarAims`. -/
theorem two_snug (D : Duo r α c e b b' l l') (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) (far : ¬ FarAims r α c X t) :
    ∃ g g', g ≠ g' ∧ Snug r α c b b' l l' X t g ∧ Snug r α c b b' l l' X t g' := by
  obtain ⟨g, g', gg, ⟨hg, hg'⟩, h1, h2⟩ := SevenLastHomeJoin.two_on D home home' R far
  exact ⟨g, g', gg, ⟨hg, h1.trans_le h2⟩, hg', h1⟩

/-- **The residual with a foreign colour and no far old targets**, the target of `l` not strictly inside, has one shape: a follower `i` takes the colour `a` for its own; all other followers have the colour `a`; all followers, `i` too, are within `1/4`
of the row of `a`; and `l'` is between `1/2` and `3/4` above this row. -/
theorem OutLess.shape (h : OutLess r α c b b' l l' X t) (D : Duo r α c e b b' l l') (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X)
    (sink : ∀ j, Inner w.1.n (plc r α c t j).1 → (tgt r α c t j).2 ≤ (plc r α c t j).2) (aim : 0 ≤ offs b (tgt r α c t l).1) (hf : Foreign r α c X t) (far : ¬ FarAims r α c X t) :
    ∃ i a, SevenLooseCut.Called r α c t i ∧ Views w.1.col (plc r α c t) i a X ∧ a ≠ w.1.col i ∧ (∀ j, j ≠ i → Inner w.1.n (plc r α c t j).1 → w.1.col j = a) ∧
      (∀ j, Inner w.1.n (plc r α c t j).1 → |(plc r α c t j).2 - row X (rk (palette w.1.col) a)| ≤ 1 / 4) ∧
      row X (rk (palette w.1.col) a) + 1 / 2 < (plc r α c t l').2 ∧ (plc r α c t l').2 ≤ row X (rk (palette w.1.col) a) + 3 / 4 := by
  obtain ⟨i, a, hc, V, ne, -⟩ := hf
  obtain ⟨g, g', gg, hg, hg'⟩ := two_snug D home home' R far
  have hue := h.foreign D aim ⟨g, g', gg, hg, hg'⟩ hc V
  have cg := hue g hg
  have cg' := hue g' hg'
  have tl : ∀ j, Inner w.1.n (plc r α c t j).1 → -(1 / 4) ≤ gap w.1.col (tgt r α c t) X j := fun j hj => not_lt.1 fun k => far (.inl ⟨j, hj, k⟩)
  have one : ∀ j, j ≠ i → Inner w.1.n (plc r α c t j).1 → w.1.col j = a := fun j ji hj => by
    by_contra nj
    have p := (V.others j ji hj.foll).1
    have q : |gap w.1.col (tgt r α c t) X j| ≤ 1 / 4 := abs_le.2 ⟨tl j hj, by
      have h1 := sink j hj
      have h2 := (abs_le.1 p).2
      unfold gap at h2 ⊢; linarith⟩
    unfold gap at p q
    have B : Beyond (rowOf w.1.col X g) (plc r α c t j).2 (tgt r α c t j).2 :=
      beyond_near p q ((rows_apart (mem_palette w.1.col j) (mem_palette w.1.col g) (fun h => nj (h.trans cg)) (le_refl X)).imp (fun h => by unfold rowOf; linarith) fun h => h)
    rcases h.why with h | ⟨-, -, h | h⟩ | h
    · exact gg (h g g' hg hg')
    · exact h g j hg hj B
    · obtain ⟨⟨h1, h2⟩, h3⟩ := h g hg
      obtain ⟨p1, p2⟩ := hg.at
      obtain ⟨h4, h5⟩ := h3 j hj B
      have S : OneSide (rowOf w.1.col (plc r α c t l').2 j) (plc r α c t j).2 (tgt r α c t j).2 :=
        side_near p q (half_way (X := X) (Z := X) (h := (plc r α c t l').2) (rk (palette w.1.col) (w.1.col g)) _ _ (by linarith) le_rfl (by unfold rowOf at p2; linarith) (by unfold rowOf at p1; linarith))
      rcases S with ⟨-, S⟩ | ⟨S, -⟩ <;> linarith
    · exact absurd h.1 (not_lt.2 aim)
  have near : ∀ j, Inner w.1.n (plc r α c t j).1 → |(plc r α c t j).2 - row X (rk (palette w.1.col) a)| ≤ 1 / 4 := fun j hj => by
    by_cases ji : j = i
    · rw [ji]; exact V.own.1
    · have p := (V.others j ji hj.foll).1
      unfold gap rowOf at p
      rwa [one j ji hj] at p
  refine ⟨i, a, hc, V, ne, one, near, ?_, not_lt.1 fun hh => h.old.old.few ⟨g, g', gg, fun j hj => ?_⟩⟩
  · obtain ⟨g₀, i₀, deep⟩ := h.old.old.deep
    linarith [(abs_le.1 (near g₀ i₀)).1]
  · rcases hj with rfl | rfl
    · exact ⟨hg.1, .inr (by unfold rowOf; rw [cg]; exact hh)⟩
    · exact ⟨hg'.1, .inr (by unfold rowOf; rw [cg']; exact hh)⟩

/-- **The residual of case B with both leaders home**, for the leader `l'` whose target is off its base column. -/
def HomeLast (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (OutLess r α c b b' l l' X t ∨ InLess r α c b b' l l' X t)

/-- **Case B with both leaders home**, even `n ≥ 8`, any colours: at the first last step `t` after a rest the target of a leader is off its base column.  Then the start is over in time, or `HomeLast` holds at `t` for one of the leaders. -/
theorem over_or_homeLast (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (restEpochs J N (SevenStartEnds.size δ w.1)) t T) : (∃ v ≤ T, Over r α c v) ∨ HomeLast r α c b b' l l' t ∨ HomeLast r α c b' b l' l t := by
  have K' := SevenLastHomeInside.rooted_symm K
  rcases SevenLastHomeOutRest.over_or_homeFar D n8 hF hH hN hJ K st first St home home' off hE with h | ⟨X, R, h | h⟩ | ⟨X, R, h | h⟩
  · exact .inl h
  · exact (over_or_outLess D n8 hF hH hN hJ K st first hE home home' R h.old).imp id fun h => .inl ⟨X, R, .inl h⟩
  · exact (SevenLastHomeInRest.over_or_inLess D n8 hF hH hN hJ K st first hE home home' R h).imp id fun h => .inl ⟨X, R, .inr h⟩
  · exact (over_or_outLess D.symm n8 hF hH.symm hN hJ K' st first hE home' home R h.old).imp id fun h => .inr ⟨X, R, .inl h⟩
  · exact (SevenLastHomeInRest.over_or_inLess D.symm n8 hF hH.symm hN hJ K' st first hE home' home R h).imp id fun h => .inr ⟨X, R, .inr h⟩

end time

end SevenLastHomeOutFar

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
