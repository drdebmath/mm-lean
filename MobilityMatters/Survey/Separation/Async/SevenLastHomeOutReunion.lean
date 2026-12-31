module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutHalf

/-!
# Even teams, `n ≥ 8`, case B with both leaders home, the target of `l'` outside: `Reunion`

Hub task 7905, after 7890 (`SevenLastHomeOutHalf.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed program.  Nothing here says that
the paper is right or wrong, and no survey row is booked.  **Partial result**: item (1) of the task, `Reunion`, is closed if the followers have one colour, so for every team with two colours; for more colours it is reduced to a smaller condition on one state, `Rejoin`.
Item (2), a leader inside, is closed only beside a half that is `Mixed`.  Item (3), a `Dip` of another origin: no progress.

The words of `SevenLastHomeOutHalf.lean` are used: *homecoming* (`HomeX`), *home line*, *good view* (`Snd`), *final view* (`SeesFinal`), *service*, `Beneath`, `Below`, `HalfHolds`, `Split`, `Dip`.  The leaders are **`Apart`** if they share a colour that no follower has.
*Inside* is the side of a base column towards the other base.  `Free`: no leader is inside, neither with its place nor with its target.  `Hues`: two followers have different colours.

## Results

1. **`plain_ends`**: the leaders are `Apart` and `Free`, and every good view of a leader is a final view (`Plain`).  Then the start is over in time.  `apart_ends` of 7890 asked also that there is no homecoming; homecomings are now passed.
2. **`one_ends`**, **`two_ends`**: the leaders are `Apart` and `Free`, and all followers have one colour (so if there are two colours in all).  Then the start is over in time, and nothing is left of `Reunion`.  **`sunk_ends`**: with two colours, a leader with its target `Below` its home line
   beside a half that holds `H`, the other leader not inside, is over in time.
3. **`mixed_ends`**: the leaders are `Apart`; a leader is `Beneath` its home line for `X` with its target `Below`; in its half one follower rests on `X` and another on its own row under `X`.  Then the start is over in time.  The other leader may be inside.
4. **`apart_rejoin`**: the leaders are `Apart` and `Free`.  Then the start is over in time, or a **`Rejoin`** comes: a service view of `Reunion`, with two colours among the followers, where the half beside a leader with its target `Below` its home line is neither `Mixed` nor `Split`.
   `Rejoin.reunion` is the containment in `Reunion`, and `Rejoin.no_home` says that no homecoming is a `Rejoin`.
5. **The residual** (`over_or_homeReunion`, for case B with both leaders home): `HomeReunion` is `HomeHalf` of 7890 (a field, so it is not larger) with 4 added at every state up to `T₁`.  In it, with one colour of followers, leaders that are `Apart` are never `Free` up to `T₁` (`HomeReunion.one`, `HomeReunion.two`).

## Why

* **One colour of followers: no leader reads a service** (`final_of_one`), since the first clause of `InService` asks for two followers of different colours.  So every such run is `Plain`.
* **All followers at rest, and a homecoming on `H`** (`rest_over`).  All followers are on `H` all the time.  With two colours no leader has a good view there, both leaders come to their home lines or outside, and `meet` of `SevenLastHomeOutCalled.lean` gives a false start, which needs a good view.
  With one colour `still_ends` of that file leaves a false start, closed by `quiet_ends`, or a leader on its base column above `H` with its target outside.
* **That leader** (`high_ends`) went out level from more than `3/4` above `H` (`Sharp`).  It stays off its home line (`High`), but for one case: at exactly `2/5` outside it goes down if the other leader also stands at exactly `2/5` (`break_high`).  Then both leaders are outside,
  and at the next homecoming `meet` applies.  With no homecoming the leader outside is blind and the start is over.
* **`Apart` and `Plain`** (`plain_ends`): the proof of `apart_ends`, with `rest_over` for `still_ends`.  A follower that takes the colour of the leaders for its own stays within `1/4` of their row, so off its own row, and there is no homecoming (`wrong_over`).
* **`Mixed`**: each follower that looks sees the others exactly on their rows, so the two followers fix two different heights and stay; and no final view and no service fits both of them and a leader below `X`.

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`).  *Eight* is `n8 : 8 ≤ n`.  *Low* is `hB : Low` (at the start no leader is more
than `B` over a robot), `hN`, `hJ` (lower bounds for `N`, `J`); *Bounds* is Low and `hF : IsFrame`.  *Rooted* is `K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from `s` on before `t`).  *Home* is `home`, `home'` (both leaders exactly on their base columns
at `t`).  *Apart* is `A : Apart`, *Free* is `F : Free` at `s`, *Plain* is `K : Plain` from `s` to `T`.  *Two* is `h2`: at most two colours.  `hE` gives the number of epochs in the last column.  "Contradiction" means: over in time, as the run is open.

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_or_homeReunion`** | Duo, Eight, Bounds, Rooted, `St : LastStep` at `t`, Home, `off` (the target of a leader is off its base column), `hE₁` (from `t` to `T₁`), `hE₂` (from `T₁` to `T`) | PROVED: over in time, or `HomeReunion` for one of the two leaders; `allEpochs`, then `reunionEpochs` |
| **`apart_rejoin`** | Open, Eight, Low, Apart, Free, `hE` | PROVED: a `Rejoin`; `rejoinEpochs` |
| **`one_ends`** | Open, Eight, Low, `h1` (not `Hues`), Apart, Free, `hE` | PROVED: contradiction; `plainEpochs` |
| **`two_ends`** | Open, Eight, Low, Two, Apart, Free, `hE` | PROVED: contradiction; `plainEpochs` |
| `sunk_ends` | Open, Eight, Low, Two, `S : HalfHolds` (half of `l`), `hp : Beneath` (place of `l`), `hz : Below` (target of `l`), `hp'`, `hz'` (place and target of `l'` not inside), all at `s`, `hE` | PROVED: contradiction; `sunkEpochs` |
| **`plain_ends`** | Open, Eight, Low, Apart, Free, Plain, `hE` | PROVED: contradiction; `plainEpochs` |
| **`mixed_ends`** | Open, Low, Apart, `S : Mixed` (half of `l'`), `hp : Beneath` (place of `l'`), `hz : Below` (target of `l'`), all at `s`, `hE` | PROVED: contradiction; `goneEpochs` |
| `rest_over` | Open, Eight, Low, Apart, `Fr : Free` at `s`, Plain, `R` (each follower rests at one height from `s` to `T`), `hE` | PROVED: contradiction; `restEpochs` |
| `high_ends` | Open, Eight, `h1` (not `Hues`), Low, Apart, `NN` (`Free` from `s` to `T`), `F` (all followers at rest on `H` from `s` to `T`), `k`, `k'` (`Kind` of both leaders at `s`), `h : High` (`l'` at `s`), `o` (if `l` is outside at `s`, so is its target), `hE` | PROVED: contradiction; `highEpochs` |
| `wrong_over` | Open, Eight, Low, Apart, Free, Plain, `hi` (`i` is a follower), `oth` (all other followers rest on their rows under `X`), `own` (`i` is within `1/4` of the row of the leaders, place and target), `hE` | PROVED: contradiction; `blindEpochs` |
| `HomeReunion.one`, `.two` | `h : HomeReunion`, `h1` (not `Hues`) or Two, Apart, `hs : s ≤ T₁` | PROVED: not `Free` at `s` |
| `Rejoin.reunion` | `h : Rejoin` | PROVED: `Reunion` |
| `Rejoin.no_home` | `h : Rejoin`, Duo | PROVED: no homecoming |
| `one_of_two` | Apart, Two | PROVED: not `Hues` |
| the other theorems | as in their statements | PROVED: helpers |
| `Rejoin`, `HomeReunion`, `Mixed`, `Plain`, `High`, `Kind`, `Sharp`, `highEpochs`, `levelEpochs`, `restEpochs`, `plainEpochs`, `sunkEpochs`, `rejoinEpochs`, `reunionEpochs` | | DEFINED |

No theorem is only stated.  No search and no simulation was run for this file; everything above is a proof.  The proofs of `wrong_over`, `plain_ends` and `mixed_ends` follow `wrong_ends`, `apart_ends` (7890) and `dip_of` (7876); the accepted files are not changed.

**Not covered here.**

* **`Rejoin`**, what is left of `Reunion`, with three colours or more in all: nothing is proved from there on, and it is not shown that it occurs, nor that it does not come again and again.  Left are a service with a leader whose target is not `Below` its home line, or whose half is
  neither `Mixed` nor `Split` (as all of it on `X` in one colour, or all of it on its rows, or followers with old targets).
* **Leaders that are `Apart` with one of them inside**, item (2): closed only by `mixed_ends` (and by `low_ends` of `SevenLastHomeOutMeets.lean`), so also for two colours open.
* **Whether a `Dip` occurs at all**, item (3): not settled, and a `Dip` that does not come from `HalfHolds`, `Beneath` and `Below` is not treated by itself.
* **`HalfServed`** (another task): taken over as it is.
* **`GoodOld`** and **`Swing`**: taken over; the results here apply at such a state only if their hypotheses hold there.
* **`Meets` with too few followers at rest on `H`**: two colours or more, and neither `Split` for the half of `l'` nor `Firm` holds; or one colour without a `Pair`.
* **`Meets` with the leader `l` inside, or above `H`, or with a target above `H`**, but for what `pair_ends` closes.
* **`Meets` with `l` going down on its base column, or outside**, if its half does not hold `H`, and neither `Firm` nor `pair_ends` applies, and the half of `l'` is not `Split`.
* **`Back`** with no follower at rest on `H`; **`Ended`** (`Arrived`, and a false start of either leader); **`OldLead`**; **`Falsely`** if all followers of the half of `l` have one colour.  Each is taken over as it is; `rest_over` closes `Arrived` and a false start only for `Apart`, `Free` leaders.
* **The target of `l'` strictly inside**: `InLess` is taken over.  If the targets of both leaders are off their base columns, `HomeReunion` is stated for one only.
* **A leader off its base column at `t`**, and case C (both targets on the base columns); **`n = 6`**, odd teams, case A2.1.
* Whether `Rejoin` or `HomeReunion` occurs, and whether they are strictly smaller than `Reunion` and `HomeHalf` (a run that reaches one of the states taken out), is not proved.
* So `SevenLastOutsideOld.OutsideLeft` is not removed as a case of the reduction, and the correctness of the program for even teams stays open; so does the headline row.

## Source

* [Flocchini2025Separation] P. Flocchini, N. Santoro, Y. Sudo, K. Wada, pp. 186-189 (Theorem 2 and its program; the bases of the leaders on p. 187, the rows, the signals and the last signals on p. 188), of which this is a revision.
-/

@[expose] public section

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

namespace SevenLastHomeOutReunion

open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenMixed (Snd Duo Turn)
open SevenSeenInside (seenBy)
open SevenSeenService (SeesFinal)
open SevenLooseBreak (Low Opn)
open SevenLooseInner (LastStep)
open SevenLastOutsideOld (RestRooted)
open SevenRowGroups (offs_base)
open SevenReturns (offs_mix offs_inj)
open SevenLastHomeOld (not_out in_of_snd)
open SevenLastHomeOutLess (Fo Hues one_hue FalseStart)
open SevenLastHomeOutBack (goneEpochs dropEpochs look_out look_home)
open SevenLastHomeOutCalled
open SevenLastHomeOutFoll
open SevenLastHomeOutMeets
open SevenLastHomeOutHalfway (InHalf Apart out_mix)
open SevenLastHomeOutServed
open SevenLastHomeOutHalf (Free Dark Reunion HomeHalf leadRow Errs look_apart view_exact third_foll rowOf_sub leadRow_far off_one near_final rest_next rest_after blindEpochs stillEpochs halfEpochs lowEpochs abs_mix
  apart_symm reunion_of sunkHalf_of steepMoves)

section numbers

variable {b H β : ℝ} {p z : ℝ × ℝ} {U : Prop}

/-! ## 1. The ways of a leader beside followers at rest on one height -/

/-- **A way out from the base column above `H` is level, and more than `3/4` above `H`.** -/
def Sharp (b H : ℝ) (p z : ℝ × ℝ) : Prop := offs b p.1 ≤ 0 → 0 < offs b z.1 → H < p.2 → z.2 = p.2 ∧ H + 3 / 4 < p.2

/-- **The way of a leader that has looked beside followers at rest on `H`**, not from inside: `Tame`, or, if `U` holds, on its base column; and `Sharp`. -/
def Kind (U : Prop) (b H : ℝ) (p z : ℝ × ℝ) : Prop := (Tame b H p z ∨ (U ∧ offs b p.1 = 0 ∧ offs b z.1 = 0)) ∧ Sharp b H p z

theorem Kind.mix (hb : b ≠ 0) (h : Kind U b H p z) (p0 : 0 ≤ offs b p.1) (b0 : 0 ≤ β) (b1 : β ≤ 1) : Kind U b H (partWay p z β) z := by
  have e1 : offs b (partWay p z β).1 = offs b p.1 + β * (offs b z.1 - offs b p.1) := offs_mix hb _ _ _
  refine ⟨h.1.imp (fun h => h.mix hb b0 b1) fun ⟨u, h1, h2⟩ => ⟨u, by rw [e1, h1, h2]; ring, h2⟩, fun h1 h2 h3 => ?_⟩
  rw [e1] at h1
  have k1 := mul_nonneg (sub_nonneg.2 b1) p0
  have k2 := mul_nonneg b0 h2.le
  have k3 : β * offs b z.1 = 0 := by nlinarith
  obtain rfl : β = 0 := (mul_eq_zero.1 k3).resolve_right h2.ne'
  rw [SevenRowGroups.part_zero] at h3 ⊢
  exact h.2 (by nlinarith) h2 h3

/-- **A leader that is out and does not come by its home line for `H`**: level, more than `3/4` above `H`, to a target outside; or more than `2/5` outside; or outside below `H`. -/
def High (b H : ℝ) (p z : ℝ × ℝ) : Prop :=
  (z.2 = p.2 ∧ H + 3 / 4 < p.2 ∧ 0 ≤ offs b p.1 ∧ 0 < offs b z.1) ∨ (2 / 5 < offs b p.1 ∧ 2 / 5 < offs b z.1) ∨ ((p.2 < H ∧ z.2 < H) ∧ 0 < offs b p.1 ∧ 0 < offs b z.1)

theorem High.out (h : High b H p z) : 0 < offs b z.1 := by
  rcases h with ⟨-, -, -, h⟩ | ⟨-, h⟩ | ⟨-, -, h⟩
  exacts [h, by linarith, h]

theorem pos_mix {u v : ℝ} (b0 : 0 ≤ β) (b1 : β ≤ 1) {d : ℝ} (h : d < u) (h' : d < v) : d < u + β * (v - u) := by
  rcases b0.eq_or_lt with rfl | b0
  · linarith
  · nlinarith [mul_pos b0 (sub_pos.2 h'), mul_nonneg (sub_nonneg.2 b1) (sub_pos.2 h).le]

theorem High.mix (hb : b ≠ 0) (h : High b H p z) (b0 : 0 ≤ β) (b1 : β ≤ 1) : High b H (partWay p z β) z := by
  have e1 : offs b (partWay p z β).1 = offs b p.1 + β * (offs b z.1 - offs b p.1) := offs_mix hb _ _ _
  have e2 : (partWay p z β).2 = p.2 + β * (z.2 - p.2) := rfl
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2⟩ | ⟨⟨h1, h2⟩, h3, h4⟩
  · have e3 : (partWay p z β).2 = p.2 := by rw [e2, h1]; ring
    exact .inl ⟨h1.trans e3.symm, by rw [e3]; exact h2, by rw [e1]; nlinarith [mul_nonneg b0 h4.le, mul_nonneg (sub_nonneg.2 b1) h3], h4⟩
  · exact .inr (.inl ⟨by rw [e1]; exact pos_mix b0 b1 h1 h2, h2⟩)
  · refine .inr (.inr ⟨⟨?_, h2⟩, by rw [e1]; exact pos_mix b0 b1 h3 h4, h4⟩)
    have := pos_mix b0 b1 (neg_lt_neg h1) (neg_lt_neg h2)
    rw [e2]; linarith

end numbers

section look

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {i : Fin n} {b H ρ : ℝ} {z : ℝ × ℝ}

/-- **One bad look of a leader above `H`, all followers on `H`**, with what `SevenCalledBack.Aim` does not say: at exactly `2/5` it goes down only if the other leader stands at `2/5` too; and from less than `2/5` it goes out
only if it is more than `3/4` above `H`. -/
theorem break_high (hn : 5 ≤ n) (hl : Leads x b i) (hb : b ≠ 0) (hT : Turn col x i ρ z) (hH : ¬ ∃ H, HomeX x H) (hWt : ¬ ∃ h, WaitX x h) (hS : ¬ Snd col x i)
    (all : ∀ g, Inner n (x g).1 → (x g).2 = H) (hi : H < (x i).2) :
    (offs b (x i).1 = 2 / 5 ∧ ((∃ b' q, Leads x b' q ∧ b' ≠ b ∧ offs b' (x q).1 = 2 / 5) ∨ (2 / 5 ≤ offs b z.1 ∧ z.2 = (x i).2))) ∨
      (offs b (x i).1 ≠ 2 / 5 ∧ ((offs b (x i).1 < 2 / 5 ∧ H + 3 / 4 < (x i).2 ∧ z.2 = (x i).2 ∧ offs b (x i).1 ≤ offs b z.1) ∨
        (z.1 = (x i).1 ∧ (offs b (x i).1 < 2 / 5 → (x i).2 ≤ H + 3 / 4)))) := by
  obtain ⟨Q, σ, β, t, hσ, hQ, hs, b0, b1, hz, -⟩ := hT
  have hA := SevenSpan.pts_iff hQ
  rcases hs with ⟨-, H, hH', -⟩ | ⟨-, ⟨-, h, hW', -⟩ | ⟨-, hs⟩⟩
  · exact absurd ⟨_, (SevenOver.homeAt_iff hA).1 hH'⟩ hH
  · exact absurd ⟨_, (SevenOver.waitAt_iff hA).1 hW'⟩ hWt
  rcases hs with ⟨hu, -⟩ | ⟨-, b', hb', hw', hs⟩
  · exact absurd hl.2 (hu b hl.1)
  obtain rfl := wide_unique hn hb' hl.1 hw' hl.2
  have back : ∀ S : GridView m, Length.down (-(x i).2) (Length.down (x i).2 S) = S := fun S => by
    unfold Length.down
    rw [Finset.image_image]
    refine (Finset.image_congr fun q _ => ?_).trans Finset.image_id
    show (((q.1.1, q.1.2 - (x i).2 - -(x i).2), q.2) : (ℝ × ℝ) × Fin m) = q
    rw [sub_neg_eq_add, sub_add_cancel]
  rcases hs with ⟨⟨c, hcK, hS'⟩, -⟩ | ⟨-, w, ⟨⟨q, hq, hqf, hqw⟩, hlow⟩, hB⟩
  · refine absurd ⟨c, hcK, ?_⟩ hS
    rw [Length.sight_insert _ hQ rfl] at hS'
    have h := Length.sound_down (-(x i).2) hS'
    rwa [back] at h
  have hwW : w + (x i).2 = H := by
    obtain ⟨h1, h2⟩ := tidy_inner hn hq hqf
    obtain ⟨j, -, rfl⟩ := (hQ q).1 h1
    have h3 := all j h2
    have h4 : (x j).2 - (x i).2 = w := hqw
    linarith
  have e1 : offs b' z.1 = offs b' (x i).1 + β * (offs b' t.1 - offs b' (x i).1) := by
    rw [hz]; unfold partWay; simp only; exact offs_mix hb _ _ _
  have e2 : z.2 = (x i).2 + β * (t.2 + (x i).2 - (x i).2) := by rw [hz]; rfl
  have half : offs b' (b' + outward σ b' (x i).1 / 2) = 1 / 2 := SevenReturns.offs_half hb
  rcases hB with ⟨h, ⟨-, l, hlQ, ⟨b'', hb'', hne, hw'', ho, h3, h4⟩, rfl⟩ | ⟨-, ⟨h5, rfl⟩ | ⟨h5, rfl⟩⟩⟩ |
    ⟨h, ⟨h5, rfl⟩ | ⟨h5, ⟨h6, rfl⟩ | ⟨h6, rfl⟩⟩⟩
  · obtain ⟨j, -, rfl⟩ := (hQ l).1 hlQ
    exact .inl ⟨h, .inl ⟨b'', j, ⟨hb'', hw''⟩, hne, ho⟩⟩
  · exact .inl ⟨h, .inr ⟨by rw [e1, h]; linarith, by rw [e2]; simp⟩⟩
  · exact .inl ⟨h, .inr ⟨by rw [e1, half, h]; linarith, by rw [e2]; simp⟩⟩
  · have : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
    linarith
  · exact .inr ⟨h, .inl ⟨h6.1, by linarith [h6.2], by rw [e2]; simp, by rw [e1, half]; nlinarith [h6.1]⟩⟩
  · refine .inr ⟨h, .inr ⟨by rw [hz]; unfold partWay; simp, fun h7 => ?_⟩⟩
    by_contra h8
    exact h6 ⟨h7, by linarith [not_le.1 h8]⟩

end look

section time

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g k q f i j x y p : Fin w.1.n}
  {s t u v σ T T₁ N J τ : ℕ} {H B X Z β M : ℝ} {a : Fin w.1.m}

/-! ## 2. Runs in which every good view of a leader is a final view -/

/-- **From `s` to `T` every good view of a leader is a final view.**  Homecomings are allowed, unlike in `SevenLastHomeOutHalf.Dark`. -/
def Plain (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (s T : ℕ) : Prop :=
  ∀ τ, s ≤ τ → τ ≤ T → ∀ β p, Leads (plc r α c τ) β p → r.Looks τ p → Snd w.1.col (plc r α c τ) p → SeesFinal r α c τ p

theorem Plain.mono (h : Plain r α c s T) (a : s ≤ u) (b : T₁ ≤ T) : Plain r α c u T₁ := fun τ h1 h2 => h τ (a.trans h1) (h2.trans b)

/-- **Followers of one colour: no leader reads a service**, since a service needs two colours among the followers. -/
theorem final_of_one (D : Duo r α c e b b' l l') (h1 : ¬ Hues r α c) (hp : Leads (plc r α c t) β p) (hS : Snd w.1.col (plc r α c t) p) : SeesFinal r α c t p := by
  obtain ⟨z, z'⟩ := in_of_snd D hS
  have tm := SevenLastMono.team_in D z z'
  obtain ⟨a, ha, -, X, ⟨⟨q, hq, q', hq', f, f', ne⟩, -⟩ | hF⟩ := hS
  swap
  · exact ⟨a, ha, X, hF⟩
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
  obtain ⟨j', -, rfl⟩ := Finset.mem_image.1 hq'
  have n1 : j ≠ p := fun h => tm.not_foll hp (h ▸ f)
  have n2 : j' ≠ p := fun h => tm.not_foll hp (h ▸ f')
  simp only [n1, n2, ↓reduceIte] at ne
  exact absurd ⟨j, j', D.inner 0 (SevenLooseHalt.inner_of tm f), D.inner 0 (SevenLooseHalt.inner_of tm f'), ne⟩ h1

theorem plain_of_one (D : Duo r α c e b b' l l') (h1 : ¬ Hues r α c) : Plain r α c s T := fun _ _ _ _ _ hp _ hS => final_of_one D h1 hp hS

/-- **All followers on one height with two colours: no leader has a final view.** -/
theorem one_of_final (D : Duo r α c e b b' l l') (F : AllAt r α c H t) (hp : Leads (plc r α c t) β p) (hF : SeesFinal r α c t p) : ¬ Hues r α c := by
  rintro ⟨f, f', hf, hf', ne⟩
  obtain ⟨a, -, X, hF⟩ := hF
  exact ne (one_hue (SevenLastHomeOutFalse.gap_final D hp hF hf) (SevenLastHomeOutFalse.gap_final D hp hF hf') (by rw [(F f hf).1, (F f' hf').1, sub_self, abs_zero]; norm_num))

/-- **A final view of a leader that is not inside** leaves it on its base column. -/
theorem look_column (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (A : Apart r α c l l') (N : Free r α c b b' l l' t) (hl : r.Looks t l') (hS : Snd w.1.col (plc r α c t) l')
    (hF : SeesFinal r α c t l') : (plc r α c t l').1 = b' ∧ (tgt r α c (t + 1) l').1 = b' := by
  have D := O.duo
  obtain ⟨z, z'⟩ := in_of_snd D hS
  have tm := SevenLastMono.team_in D z z'
  obtain ⟨a, ha, X, hF⟩ := hF
  have home : (plc r α c t l').1 = b' := offs_inj D.b0' ((le_antisymm z' N.2.1).trans (offs_base D.b0').symm)
  have hH : ¬ ∃ H, HomeX (plc r α c t) H := by
    rintro ⟨H, hH⟩
    obtain ⟨β, p, hp, hne⟩ := hH.2.2
    have h1 := (hH.2.1 β p hp).1.1
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne (offs_inj D.b0 ((le_antisymm z h1).trans (offs_base D.b0).symm))
    · exact hne home
  have h0 : ∃ f, Foll w.1.n (plc r α c t f).1 ∧ gap w.1.col (plc r α c t) X f = 0 := by
    obtain ⟨f, hf, fl, -⟩ := third_foll D n8 l l
    by_cases h : (plc r α c t f).2 = rowOf w.1.col X f
    · exact ⟨f, (D.inner t hf).foll, sub_eq_zero.2 h⟩
    obtain ⟨j, hj, jf, -⟩ := third_foll D n8 f f
    refine ⟨j, (D.inner t hj).foll, sub_eq_zero.2 ?_⟩
    by_contra h'
    exact jf (off_one D A tm (D.lead' t) hF hj h' hf h)
  obtain ⟨zt, s, -, -, ez, -, h⟩ := SevenSeenOver.lead_go tm D.even (D.lead' t) (D.look hl).2.2 hH (O.no_wait ht) (fun γ q hq => by
    rcases D.third hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [not_out D.b0 z, not_out D.b0' z']) ha hF h0
  have h1 : zt.1 = b' := by rcases h with ⟨-, h⟩ | ⟨-, h, -⟩ <;> [rw [h]; exact h]
  refine ⟨home, ?_⟩
  rw [ez]; show (plc r α c t l').1 + s * (zt.1 - (plc r α c t l').1) = b'
  rw [h1, home]; ring

/-- One event: no leader gets inside, also at a homecoming. -/
theorem free_next (N : Free r α c b b' l l' t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (A : Apart r α c l l') (K : Plain r α c t t) :
    Free r α c b b' l l' (t + 1) := by
  have key : ∀ {b b' : ℝ} {l l' : Fin w.1.n}, Opn r α c e b b' l l' T → Apart r α c l l' → Free r α c b b' l l' t → 0 ≤ offs b' (plc r α c (t + 1) l').1 ∧ 0 ≤ offs b' (tgt r α c (t + 1) l').1 := by
    intro b b' l l' O A N
    have D := O.duo
    obtain ⟨-, p1, p2⟩ := id N
    rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e2, e1]
      refine ⟨?_, p2⟩
      show 0 ≤ offs b' ((plc r α c t l').1 + β * ((tgt r α c t l').1 - (plc r α c t l').1))
      rw [offs_mix D.b0']; nlinarith [mul_nonneg b0 p2, mul_nonneg (sub_nonneg.2 b1) p1]
    rw [e1]
    refine ⟨p1, ?_⟩
    by_cases hH : ∃ H, HomeX (plc r α c t) H
    · obtain ⟨H, hH⟩ := hH
      exact (look_home D hl hH).1.1.1
    by_cases hS : Snd w.1.col (plc r α c t) l'
    · rw [(look_column O ht n8 A N hl hS (K t le_rfl le_rfl b' l' (D.lead' t) hl hS)).2, offs_base D.b0']
    · exact (le_min (by norm_num) p1).trans (D.bad_mono hl ⟨hH, hS⟩).1
  exact ⟨key O.symm (apart_symm A) N.symm, key O A N⟩

theorem free_lasts (N : Free r α c b b' l l' s) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (A : Apart r α c l l') (K : Plain r α c s T) :
    ∀ t, s ≤ t → t ≤ T → Free r α c b b' l l' t := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact fun _ => N
  | succ t ht ih => exact fun h => free_next (ih (by omega)) O (by omega) n8 A (K.mono ht (by omega))

/-! ## 3. All followers at rest on `H`: the kinds of a leader -/

/-- **One look of a leader** beside followers at rest on `H`. -/
theorem kind_look (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (A : Apart r α c l l') (N : Free r α c b b' l l' t) (F : AllAt r α c H t) (hl : r.Looks t l')
    (K : Plain r α c t t) : Kind (¬ Hues r α c) b' H (plc r α c t l') (tgt r α c (t + 1) l') := by
  have D := O.duo
  have p0 := N.2.1
  by_cases hH : ∃ H, HomeX (plc r α c t) H
  · have h := F.home D hH
    obtain ⟨h1, h2⟩ := look_home D hl h
    exact ⟨.inl (.inl ⟨h.2.1 b' l' (D.lead' t), h1, h2⟩), fun k1 k2 _ => absurd (k2.trans_le (h2.trans k1)) (lt_irrefl _)⟩
  by_cases hS : Snd w.1.col (plc r α c t) l'
  · have hF := K t le_rfl le_rfl b' l' (D.lead' t) hl hS
    obtain ⟨h1, h2⟩ := look_column O ht n8 A N hl hS hF
    have o2 : offs b' (tgt r α c (t + 1) l').1 = 0 := by rw [h2, offs_base D.b0']
    exact ⟨.inr ⟨one_of_final D F (D.lead' t) hF, by rw [h1, offs_base D.b0'], o2⟩, fun _ k _ => absurd k (by rw [o2]; exact lt_irrefl _)⟩
  obtain ⟨g, hg⟩ := SevenSpan.inner_ex D.n5 (D.cells t)
  constructor
  · left
    obtain ⟨W, -, hW, o₁, h₁, β, b0, b1, hA, e1, e2, -⟩ := O.bad_look ht hl hH hS
    have WH : W ≤ H := (hW g hg).trans_eq (F g (D.inner 0 hg)).1
    have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
    rcases hA with ⟨-, k2, k3, -⟩ | ⟨k1, -, k2, k3⟩ | ⟨k1, k2, k3⟩ | ⟨-, k2, k3, k4⟩
    · exact .inr (.inl ⟨by rw [e1, k2]; ring, by rw [e2]; nlinarith⟩)
    · exact .inr (.inr (.inl ⟨by rw [e2, k3]; ring, .inl (by rw [e1, k2]; nlinarith)⟩))
    · refine .inr (.inr (.inl ⟨by rw [e2, k3]; ring, ?_⟩))
      rcases le_total (offs b' (plc r α c t l').1) (2 / 5) with h | h
      · exact .inl (by rw [e1, k2]; nlinarith)
      · exact .inr ⟨by rw [e1, k2]; nlinarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h)], by linarith⟩
    · exact .inr (.inl ⟨by rw [e1, k3]; ring, by rw [e2, k4]; nlinarith⟩)
  · intro k1 k2 k3
    rcases break_high D.n5 (D.lead' t) D.b0' (D.look hl).2.2 hH (O.no_wait ht) hS (fun f hf => (F f (D.inner 0 hf)).1) k3 with ⟨h, -⟩ | ⟨-, ⟨-, h1, h2, -⟩ | ⟨h1, -⟩⟩
    · linarith
    · exact ⟨h2, h1⟩
    · rw [h1] at k2; exact absurd k2 (not_lt.2 k1)

/-- The kind lasts. -/
theorem kind_next (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (A : Apart r α c l l') (N : Free r α c b b' l l' t) (F : AllAt r α c H t)
    (K : Plain r α c t t) (h : Kind (¬ Hues r α c) b' H (plc r α c t l') (tgt r α c t l')) : Kind (¬ Hues r α c) b' H (plc r α c (t + 1) l') (tgt r α c (t + 1) l') := by
  rcases O.duo.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · rw [e1, e2]; exact h.mix O.duo.b0' N.2.1 b0 b1
  · rw [e1]; exact kind_look O ht n8 A N F hl K

theorem kind_on (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (A : Apart r α c l l') (N : ∀ t, s ≤ t → t ≤ T → Free r α c b b' l l' t) (F : ∀ t, s ≤ t → t ≤ T → AllAt r α c H t)
    (K : Plain r α c s T) (h : Kind (¬ Hues r α c) b' H (plc r α c s l') (tgt r α c s l')) :
    ∀ t, s ≤ t → t ≤ T → Kind (¬ Hues r α c) b' H (plc r α c t l') (tgt r α c t l') := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact fun _ => h
  | succ t ht ih => exact fun k => kind_next O (by omega) n8 A (N t ht (by omega)) (F t ht (by omega)) (K.mono ht (by omega)) (ih (by omega))

/-- After one epoch each leader has its kind. -/
theorem kind_after (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (A : Apart r α c l l') (N : ∀ t, s ≤ t → t ≤ T → Free r α c b b' l l' t) (F : ∀ t, s ≤ t → t ≤ T → AllAt r α c H t)
    (K : Plain r α c s T) (E : r.EpochsBetween 1 s u) : ∀ t, u ≤ t → t ≤ T → Kind (¬ Hues r α c) b' H (plc r α c t l') (tgt r α c t l') := by
  intro t h1 h2
  obtain ⟨u', E, hu⟩ := E
  have hu : u' ≤ u := hu
  obtain ⟨v, v1, v2, hl, -⟩ := SevenLooseCut.next_look O.duo E l'
  refine kind_on (s := v + 1) O n8 A (fun t a => N t (by omega)) (fun t a => F t (by omega)) (K.mono (by omega) le_rfl) ?_ t (by omega) h2
  rw [(O.duo.look hl).2.1]
  exact kind_look O (by omega) n8 A (N v v1 (by omega)) (F v v1 (by omega)) hl (K.mono v1 (by omega))

/-! ## 4. A leader that goes out high beside followers of one colour -/

theorem High.no_home (h : High b H (plc r α c t l) (tgt r α c t l)) (D : Duo r α c e b b' l l') (F : AllAt r α c H t) : ¬ ∃ H, HomeX (plc r α c t) H := fun hH => by
  obtain ⟨⟨h1, h2⟩, h3⟩ := (F.home D hH).2.1 b l (D.lead t)
  rcases h with ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨⟨h, -⟩, -⟩ <;> linarith

/-- **One look of a leader that is out high**: it stays so, or the other leader stands at exactly `2/5`. -/
theorem High.look (h : High b' H (plc r α c t l') (tgt r α c t l')) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (F : AllAt r α c H t) (hl : r.Looks t l') :
    High b' H (plc r α c t l') (tgt r α c (t + 1) l') ∨ offs b (plc r α c t l).1 = 2 / 5 := by
  have D := O.duo
  have e0 := (D.look hl).1
  have hH := h.no_home D.symm F
  have o := h.out
  rw [e0] at h o
  have hS : ¬ Snd w.1.col (plc r α c t) l' := SevenMixed.out_not_snd (D.lead' t) o D.b0' l'
  obtain ⟨g, hg⟩ := SevenSpan.inner_ex D.n5 (D.cells t)
  obtain ⟨m1, m2⟩ := D.bad_mono hl ⟨hH, hS⟩
  have low : (plc r α c t l').2 < H → High b' H (plc r α c t l') (tgt r α c (t + 1) l') := fun h => .inr (.inr ⟨⟨h, m2.trans_lt h⟩, o, (lt_min (by norm_num) o).trans_le m1⟩)
  rcases le_or_gt (plc r α c t l').2 H with hi | hi
  · rcases h with ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨⟨h, -⟩, -⟩
    · linarith
    · obtain ⟨W, ⟨f, hf, eW⟩, -, o₁, h₁, β, b0, b1, hA, e1, e2, -⟩ := O.bad_look ht hl hH hS
      have hW : W = H := eW.symm.trans (F f (D.inner 0 hf)).1
      have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
      rcases hA with ⟨k1, -⟩ | ⟨k1, -⟩ | ⟨k1, -⟩ | ⟨-, -, k3, -⟩
      · linarith
      · linarith
      · exact .inl (low (by linarith))
      · exact .inl (.inr (.inl ⟨h, by rw [e1, k3]; linarith⟩))
    · exact .inl (low h)
  · rcases break_high D.n5 (D.lead' t) D.b0' (D.look hl).2.2 hH (O.no_wait ht) hS (fun f hf => (F f (D.inner 0 hf)).1) hi with
      ⟨h1, ⟨β, q, hq, ne, h2⟩ | ⟨h2, h3⟩⟩ | ⟨h1, ⟨h2, h3, h4, h5⟩ | ⟨h2, h3⟩⟩
    · rcases D.third hq with ⟨rfl, rfl⟩ | ⟨rfl, -⟩
      · exact .inr h2
      · exact absurd rfl ne
    · rcases h with ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨⟨h, -⟩, -⟩
      · exact .inl (.inl ⟨h3, h, o.le, by linarith⟩)
      · linarith
      · linarith
    · exact .inl (.inl ⟨h4, h3, o.le, o.trans_le h5⟩)
    · rcases lt_or_gt_of_ne h1 with k | k
      · rcases h with ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨⟨h, -⟩, -⟩
        · linarith [h3 k]
        · linarith
        · linarith
      · exact .inl (.inr (.inl ⟨k, by rw [h2]; exact k⟩))

/-- A false start with followers of one colour is over in time. -/
theorem false_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (h1 : ¬ Hues r α c) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (F : ∀ t, s ≤ t → t ≤ T → AllAt r α c H t) (h : SomeFalse r α c b b' l l' H s T₁) (h2 : T₁ ≤ T)
    (hE : r.EpochsBetween (dropEpochs J N) T₁ T) : False := by
  have D := O.duo
  obtain ⟨τ, t1, t2, ⟨⟨hl, -⟩, -, p, p', z, -⟩ | ⟨⟨hl, -⟩, -, p, p', z, -⟩⟩ := h
  · exact quiet_ends O n8 h1 hB hN hJ (F τ t1 (by omega)) (congrArg Prod.fst p) z (congrArg Prod.fst p') (by rw [(D.look hl).1]; exact congrArg Prod.fst p') (epochs_earlier t2 hE)
  · exact quiet_ends O.symm n8 h1 hB.symm hN hJ (F τ t1 (by omega)) (congrArg Prod.fst p) z (congrArg Prod.fst p') (by rw [(D.look hl).1]; exact congrArg Prod.fst p') (epochs_earlier t2 hE)

/-- At a homecoming with both leaders `Tame`, `SevenLastHomeOutCalled.meet` applies. -/
theorem home_meets (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (F : AllAt r α c H s) (hH : HomeX (plc r α c s) H) (h : Tame b H (plc r α c s l) (tgt r α c s l))
    (h' : Tame b' H (plc r α c s l') (tgt r α c s l')) (hE : r.EpochsBetween (dropEpochs J N) s T) : SomeFalse r α c b b' l l' H s T := by
  have D := O.duo
  have p := Beneath.of_line (hH.2.1 b l (D.lead s))
  have p' := Beneath.of_line (hH.2.1 b' l' (D.lead' s))
  refine meet O n8 hB hN hJ F p p' (h.cases D.b0 p) (h'.cases D.b0' p') (fun ⟨h1, h2⟩ => ?_) hE
  obtain ⟨β, q, hq, ne⟩ := hH.2.2
  rcases D.third hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ne (offs_inj D.b0 (h1.1.1.trans (offs_base D.b0).symm))
  · exact ne (offs_inj D.b0' (h2.1.1.trans (offs_base D.b0').symm))

/-- The epochs of `high_ends`. -/
def highEpochs (J N : ℕ) : ℕ := 1 + ((J + (N + 2 + 1) + 1) + (dropEpochs J N + dropEpochs J N))

/-- **A leader that goes out high, beside followers of one colour at rest**: over in time.  It comes back to its home line only by going down at exactly `2/5` while the other leader stands at `2/5`; then both are outside at
the next homecoming, and `SevenLastHomeOutCalled.meet` applies. -/
theorem high_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (h1 : ¬ Hues r α c) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (NN : ∀ t, s ≤ t → t ≤ T → Free r α c b b' l l' t) (F : ∀ t, s ≤ t → t ≤ T → AllAt r α c H t)
    (k : Kind (¬ Hues r α c) b H (plc r α c s l) (tgt r α c s l)) (k' : Kind (¬ Hues r α c) b' H (plc r α c s l') (tgt r α c s l'))
    (h : High b' H (plc r α c s l') (tgt r α c s l')) (o : 0 < offs b (plc r α c s l).1 → 0 < offs b (tgt r α c s l).1) (hE : r.EpochsBetween (highEpochs J N) s T) : False := by
  have D := O.duo
  have K : Plain r α c s T := plain_of_one D h1
  have K1 := kind_on O.symm n8 (apart_symm A) (fun t a a' => (NN t a a').symm) F K k
  have K2 := kind_on O n8 A NN F K k'
  unfold highEpochs at hE
  obtain ⟨T₁, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ T₁ := hu
  obtain ⟨T₂, E₂, hE⟩ := epochs_add _ hE
  obtain ⟨T₃, E₃, E₄⟩ := epochs_add _ hE
  have t2 := epochs_le E₂
  have t3 := epochs_le E₃
  have t4 := epochs_le E₄
  obtain ⟨v, v1, v2, -, v3, -⟩ := SevenLooseCut.next_look D E l'
  -- until the first homecoming
  have run : ∀ τ, s ≤ τ → τ ≤ T → (∀ x, s ≤ x → x < τ → ¬ ∃ H, HomeX (plc r α c x) H) →
      (High b' H (plc r α c τ l') (tgt r α c τ l') ∧ (0 < offs b (plc r α c τ l).1 → 0 < offs b (tgt r α c τ l).1)) ∨
        ((0 < offs b' (plc r α c τ l').1 ∧ 0 < offs b' (tgt r α c τ l').1) ∧ 0 < offs b (plc r α c τ l).1 ∧ 0 < offs b (tgt r α c τ l).1) := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ _ => .inl ⟨h, o⟩
    | succ τ hτ ih =>
      intro hh hx
      have nh := hx τ hτ (by omega)
      have mv : ∀ {b b' : ℝ} {l l' : Fin w.1.n}, Duo r α c e b b' l l' → (0 < offs b (plc r α c τ l).1 → 0 < offs b (tgt r α c τ l).1) →
          0 < offs b (plc r α c (τ + 1) l).1 → 0 < offs b (tgt r α c (τ + 1) l).1 := fun {b b' l l'} D o => by
        rcases D.one τ l with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
        · rw [e2, e1]; exact out_mix D.b0 b0 b1 o
        · rw [e1]; intro o'
          exact (lt_min (by norm_num) o').trans_le (D.symm.bad_mono hl ⟨nh, SevenMixed.out_not_snd (D.lead τ) o' D.b0 l⟩).1
      have pl : ∀ {b b' : ℝ} {l l' : Fin w.1.n}, Duo r α c e b b' l l' → 0 < offs b (plc r α c τ l).1 → 0 < offs b (tgt r α c τ l).1 → 0 < offs b (plc r α c (τ + 1) l).1 := fun {b b' l l'} D o o' => by
        rcases D.one τ l with ⟨β, b0, b1, e1, -⟩ | ⟨-, -, e1, -⟩
        · rw [e1]; show 0 < offs b (_ + β * (_ - _)); rw [offs_mix D.b0]; exact pos_mix b0 b1 o o'
        · rw [e1]; exact o
      have both : 0 < offs b' (plc r α c τ l').1 → 0 < offs b' (tgt r α c τ l').1 → 0 < offs b (plc r α c τ l).1 → 0 < offs b (tgt r α c τ l).1 →
          (0 < offs b' (plc r α c (τ + 1) l').1 ∧ 0 < offs b' (tgt r α c (τ + 1) l').1) ∧ 0 < offs b (plc r α c (τ + 1) l).1 ∧ 0 < offs b (tgt r α c (τ + 1) l).1 := fun a1 a2 a3 a4 =>
        ⟨⟨pl D.symm a1 a2, mv D.symm (fun _ => a2) (pl D.symm a1 a2)⟩, pl D a3 a4, mv D (fun _ => a4) (pl D a3 a4)⟩
      rcases ih (by omega) fun x a1 a2 => hx x a1 (by omega) with ⟨i1, i2⟩ | ⟨⟨i1, i2⟩, i3, i4⟩
      · rcases D.one τ l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e0, e1, -⟩
        · exact .inl ⟨by rw [e1, e2]; exact i1.mix D.b0' b0 b1, mv D i2⟩
        rcases i1.look O (by omega) (F τ hτ (by omega)) hl with h | h
        · exact .inl ⟨by rw [e1]; exact h, mv D i2⟩
        · have o1 : 0 < offs b (plc r α c τ l).1 := by rw [h]; norm_num
          exact .inr (both (by rw [← e0]; exact i1.out) i1.out o1 (i2 o1))
      · exact .inr (both i1 i2 i3 i4)
  have out : ∀ τ, v ≤ τ → τ ≤ T → (∀ x, s ≤ x → x < τ → ¬ ∃ H, HomeX (plc r α c x) H) → 0 < offs b' (plc r α c τ l').1 := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => intro _ _; rw [v3]; exact h.out
    | succ τ hτ ih =>
      intro hh hx
      have i1 := ih (by omega) fun x a1 a2 => hx x a1 (by omega)
      have i2 : 0 < offs b' (tgt r α c τ l').1 := (run τ (by omega) (by omega) fun x a1 a2 => hx x a1 (by omega)).elim (fun h => h.1.out) fun h => h.1.2
      rcases D.one τ l' with ⟨β, b0, b1, e1, -⟩ | ⟨-, -, e1, -⟩
      · rw [e1]; show 0 < offs b' (_ + β * (_ - _)); rw [offs_mix D.b0']; exact pos_mix b0 b1 i1 i2
      · rw [e1]; exact i1
  by_cases hh : ∃ σ, s ≤ σ ∧ σ ≤ T₂ ∧ ∃ H, HomeX (plc r α c σ) H
  · obtain ⟨σ, hσ⟩ : ∃ σ, σ = Nat.find hh := ⟨_, rfl⟩
    obtain ⟨s1, s2, hH⟩ : s ≤ σ ∧ σ ≤ T₂ ∧ ∃ H, HomeX (plc r α c σ) H := hσ ▸ Nat.find_spec hh
    have before : ∀ x, s ≤ x → x < σ → ¬ ∃ H, HomeX (plc r α c x) H := fun x a1 a2 h => Nat.find_min hh (hσ ▸ a2) ⟨a1, by omega, h⟩
    have Fσ := F σ s1 (by omega)
    rcases run σ s1 (by omega) before with ⟨i1, -⟩ | ⟨⟨i1, -⟩, i3, -⟩
    · exact i1.no_home D.symm Fσ hH
    · refine false_ends (T₁ := T₃) O n8 h1 hB hN hJ (fun t a a' => F t (by omega) a') (home_meets (O.mono (by omega)) n8 hB hN hJ Fσ (Fσ.home D hH)
        ((K1 σ s1 (by omega)).1.resolve_right fun h => i3.ne' h.2.1) ((K2 σ s1 (by omega)).1.resolve_right fun h => i1.ne' h.2.1) (epochs_earlier s2 E₃)) (by omega) E₄
  · push Not at hh
    obtain ⟨g, hg⟩ := SevenSpan.inner_ex D.n5 (D.cells 0)
    refine SevenLastHomeAlone.blind_over (g := g) (y := H) (v := v) (T := T₂) (O.mono (by omega)) hB hN hJ hg (fun τ a1 a2 ⟨H, h⟩ => hh τ (by omega) a2 H h)
      (fun τ a1 a2 _ => SevenMixed.out_not_snd (D.lead' τ) (out τ a1 (by omega) fun x a3 a4 ⟨H, h⟩ => hh x a3 (by omega) H h) D.b0' l')
      (fun τ a1 a2 => F τ (by omega) (by omega) g hg) (epochs_earlier (by omega) E₂)

/-! ## 5. All followers at rest: homecomings are passed -/

/-- The epochs from a homecoming on, all followers at rest. -/
def levelEpochs (J N : ℕ) : ℕ := homeEpochs J N + highEpochs J N

/-- The epochs of `rest_over`. -/
def restEpochs (J N S : ℕ) : ℕ := 1 + (stillEpochs J N S + levelEpochs J N)

/-- **All followers rest, at any heights, the leaders are `Apart` and neither is inside**: over in time, if every good view of a leader is a final one.  Homecomings are allowed, unlike in `SevenLastHomeOutHalf.still_ends`. -/
theorem rest_over (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (Fr : Free r α c b b' l l' s) (K : Plain r α c s T)
    (R : ∀ f, Fo r α c f → ∃ y, ∀ τ, s ≤ τ → τ ≤ T → At r α c y τ f) (hE : r.EpochsBetween (restEpochs J N (SevenStartEnds.size δ w.1)) s T) : False := by
  have D := O.duo
  have FF := free_lasts Fr O n8 A K
  unfold restEpochs at hE
  obtain ⟨u, E, hE⟩ := epochs_add 1 hE
  obtain ⟨T₁, E₁, E₂⟩ := epochs_add _ hE
  have t1 := epochs_le E
  have t2 := epochs_le E₁
  have t3 := epochs_le E₂
  by_cases hh : ∃ σ, u ≤ σ ∧ σ ≤ T₁ ∧ ∃ H, HomeX (plc r α c σ) H
  swap
  · exact SevenLastHomeOutHalf.still_ends (O.mono t3) n8 hB hN hJ A (FF u t1 (by omega)) ⟨fun τ a1 a2 h => hh ⟨τ, a1, a2, h⟩, K.mono t1 t3⟩
      (fun f hf => (R f hf).imp fun y h τ a1 a2 => h τ (by omega) (by omega)) E₁
  obtain ⟨σ, s1, s2, H, hH⟩ := hh
  have F : ∀ t, s ≤ t → t ≤ T → AllAt r α c H t := fun t a1 a2 f hf => by
    obtain ⟨y, hy⟩ := R f hf
    obtain rfl : y = H := (hy σ (by omega) (by omega)).1.symm.trans (hH.1 f (D.inner σ hf))
    exact hy t a1 a2
  have K2 := kind_after O n8 A FF F K E
  have K1 := kind_after O.symm n8 (apart_symm A) (fun t a a' => (FF t a a').symm) F K E
  have E₂ := epochs_earlier s2 E₂
  have Fσ := F σ (by omega) (by omega)
  by_cases hu : Hues r α c
  · have E₃ : r.EpochsBetween (dropEpochs J N) σ T := epochs_fewer E₂ (by unfold levelEpochs highEpochs; omega)
    have no : ∀ {β p τ}, σ ≤ τ → τ ≤ T → Leads (plc r α c τ) β p → r.Looks τ p → ¬ Snd w.1.col (plc r α c τ) p := fun {β p τ} a1 a2 hp hl hS =>
      one_of_final D (F τ (by omega) a2) hp (K τ (by omega) a2 β p hp hl hS) hu
    obtain ⟨τ, a1, a2, ⟨⟨hl, hS⟩, -⟩ | ⟨⟨hl, hS⟩, -⟩⟩ := home_meets O n8 hB hN hJ Fσ hH ((K1 σ s1 (by omega)).1.resolve_right fun h => h.1 hu)
      ((K2 σ s1 (by omega)).1.resolve_right fun h => h.1 hu) E₃
    · exact no a1 a2 (D.lead' τ) hl hS
    · exact no a1 a2 (D.lead τ) hl hS
  unfold levelEpochs at E₂
  obtain ⟨T₂, E₃, E₄⟩ := epochs_add _ E₂
  have t4 := epochs_le E₄
  have t5 := epochs_le E₃
  -- a leader has come home, and the other one is above `H` on its base column with its target outside
  have arr : ∀ {b b' : ℝ} {l l' : Fin w.1.n} {τ : ℕ}, Opn r α c e b b' l l' T → Low r α c B l l' → Apart r α c l l' → (∀ t, s ≤ t → t ≤ T → Free r α c b b' l l' t) →
      Kind (¬ Hues r α c) b H (plc r α c τ l) (tgt r α c τ l) → Kind (¬ Hues r α c) b' H (plc r α c τ l') (tgt r α c τ l') → σ ≤ τ → τ ≤ T₂ → ¬ Arrived r α c b b' l l' H τ := by
    intro b b' l l' τ O hB A FF k k' a1 a2 S
    have D := O.duo
    obtain ⟨⟨p1, p2⟩, p3, p4⟩ := FF τ (by omega) (by omega)
    rcases S.why with (h | h) | ⟨h0, ⟨h1, h2 | h2⟩ | ⟨h1, -⟩⟩
    · linarith
    · linarith
    · exact hu h2
    · obtain ⟨k1, k2⟩ := k.2 S.not_out h2 h1
      refine high_ends O.symm n8 hu hB.symm hN hJ (apart_symm A) (fun t a a' => (FF t (by omega) a').symm) (fun t a a' => F t (by omega) a') k' k (.inl ⟨k1, k2, p1, h2⟩) (fun h => ?_)
        (epochs_earlier a2 E₄)
      rw [S.home.1, offs_base D.b0'] at h
      exact absurd h (lt_irrefl _)
    · exact hu h1
  rcases SevenLastHomeOutCalled.still_ends (O.mono t4) n8 hB hN hJ hH (fun f hf => (Fσ f hf).2) E₃ with h | ⟨τ, a1, a2, h | h⟩
  · exact false_ends (T₁ := T₂) O n8 hu hB hN hJ (fun t a a' => F t (by omega) a') h t4 (epochs_fewer E₄ (by unfold highEpochs; omega))
  · exact arr O hB A FF (K1 τ (by omega) (by omega)) (K2 τ (by omega) (by omega)) a1 a2 h
  · exact arr O.symm hB.symm (apart_symm A) (fun t a a' => (FF t a a').symm) (K2 τ (by omega) (by omega)) (K1 τ (by omega) (by omega)) a1 a2 h

/-! ## 6. One follower takes the colour of the leaders for its own -/

/-- `SevenLastHomeOutHalf.wrong_ends` with homecomings allowed: there is none here, since the wrong follower stays by the row of the leaders, at least `3/4` from its own row. -/
theorem wrong_over (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (F : Free r α c b b' l l' s) (K : Plain r α c s T) (hi : Fo r α c i)
    (oth : ∀ j, Fo r α c j → j ≠ i → At r α c (rowOf w.1.col X j) s j) (own : |(plc r α c s i).2 - leadRow w l X| ≤ 1 / 4 ∧ |(tgt r α c s i).2 - leadRow w l X| ≤ 1 / 4)
    (hE : r.EpochsBetween (blindEpochs J N) s T) : False := by
  have D := O.duo
  have FF := free_lasts F O n8 A K
  have far := leadRow_far A hi X
  have run : ∀ t, s ≤ t → t ≤ T → (∀ j, Fo r α c j → j ≠ i → At r α c (rowOf w.1.col X j) t j) ∧ |(plc r α c t i).2 - leadRow w l X| ≤ 1 / 4 ∧ |(tgt r α c t i).2 - leadRow w l X| ≤ 1 / 4 := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => ⟨oth, own⟩
    | succ t ht ih =>
      intro h
      obtain ⟨h1, h2, h3⟩ := ih (by omega)
      have LA := fun {j} (hj : Fo r α c j) hl => look_apart O (by omega : t ≤ T) A (FF t ht (by omega)) hj hl
      refine ⟨fun j hj ji => rest_next D (h1 j hj ji) fun hl => (LA hj hl).resolve_right ?_, ?_⟩
      · rintro ⟨X', ⟨-, -, V⟩, -⟩
        obtain ⟨f, hf, fi, fj⟩ := third_foll D n8 i j
        have e1 := view_exact D A V hf fj
        rw [(h1 f hf fi).1] at e1
        have e2 := rowOf_sub (w := w) X X' f
        obtain rfl : X = X' := by linarith
        have e3 := view_exact D A V hi (Ne.symm ji)
        rw [e3] at h2
        linarith
      · rcases D.one t i with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
        · rw [e2, e1]
          refine ⟨?_, h3⟩
          obtain ⟨a1, a2⟩ := abs_le.1 h2
          obtain ⟨a3, a4⟩ := abs_le.1 h3
          have := SevenLastHomeFew.hull a1 a2 a3 a4 b0 b1
          show |(plc r α c t i).2 + β * ((tgt r α c t i).2 - (plc r α c t i).2) - _| ≤ 1 / 4
          rw [show (plc r α c t i).2 + β * ((tgt r α c t i).2 - (plc r α c t i).2) - leadRow w l X =
            ((plc r α c t i).2 - leadRow w l X) + β * (((tgt r α c t i).2 - leadRow w l X) - ((plc r α c t i).2 - leadRow w l X)) by ring]
          exact abs_le.2 this
        · rw [e1]
          refine ⟨h2, ?_⟩
          rcases LA hi hl with h | ⟨X', ⟨-, -, V⟩, -, h⟩
          · rw [h]; exact h2
          · obtain ⟨f, hf, fi, -⟩ := third_foll D n8 i i
            have e1 := view_exact D A V hf fi
            rw [(h1 f hf fi).1] at e1
            have e2 := rowOf_sub (w := w) X X' f
            obtain rfl : X = X' := by linarith
            exact h
  refine SevenLastHomeOutHalf.wrong_ends O n8 hB hN hJ A F ⟨fun τ a1 a2 ⟨H, hH⟩ => ?_, K⟩ hi oth own hE
  obtain ⟨g, hg, gi, -⟩ := third_foll D n8 i i
  obtain ⟨h1, h2, -⟩ := run τ a1 a2
  have e1 := hH.1 g (D.inner τ hg)
  rw [(h1 g hg gi).1] at e1
  rw [hH.1 i (D.inner τ hi), ← e1] at h2
  linarith [leadRow_far A hg X]

/-! ## 7. Leaders that are `Apart`, every good view a final view -/

/-- The epochs of `plain_ends`. -/
def plainEpochs (J N S : ℕ) : ℕ := 1 + (1 + (restEpochs J N S + (1 + (1 + (1 + (restEpochs J N S + blindEpochs J N))))))

/-- **Leaders that are `Apart`, neither inside, every good view of a leader a final view: over in time.**  Homecomings are allowed, unlike in `SevenLastHomeOutHalf.apart_ends`; nothing is asked of the heights nor of old targets. -/
theorem plain_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (F : Free r α c b b' l l' s) (K : Plain r α c s T)
    (hE : r.EpochsBetween (plainEpochs J N (SevenStartEnds.size δ w.1)) s T) : False := by
  have D := O.duo
  unfold plainEpochs at hE
  obtain ⟨T₀, E₀, hE⟩ := epochs_add 1 hE
  obtain ⟨T₁, E₁, hE⟩ := epochs_add 1 hE
  obtain ⟨T₂, E₂, hE⟩ := epochs_add _ hE
  obtain ⟨T₃, E₃, hE⟩ := epochs_add 1 hE
  obtain ⟨T₄, E₄, hE⟩ := epochs_add 1 hE
  obtain ⟨T₆, E₇, hE⟩ := epochs_add 1 hE
  obtain ⟨T₅, E₅, E₆⟩ := epochs_add _ hE
  have l0 := epochs_le E₀
  have l1 := epochs_le E₁
  have l2 := epochs_le E₂
  have l3 := epochs_le E₃
  have l4 := epochs_le E₄
  have l7 := epochs_le E₇
  have l5 := epochs_le E₅
  have l6 := epochs_le E₆
  have FF := free_lasts F O n8 A K
  have LA := fun {t j} (h1 : s ≤ t) (h2 : t ≤ T) (hj : Fo r α c j) hl => look_apart O h2 A (FF t h1 h2) hj hl
  -- a stretch without a mistake
  have quiet : ∀ {u v m}, s ≤ u → m ≤ T → r.EpochsBetween 1 u v → r.EpochsBetween (restEpochs J N (SevenStartEnds.size δ w.1)) v m →
      ∃ t i X, u ≤ t ∧ t ≤ m ∧ Errs r α c l i t X := by
    intro u v m h1 h2 E E'
    by_contra no
    push Not at no
    have uv := epochs_le E
    have vm := epochs_le E'
    refine rest_over (O.mono h2) n8 hB hN hJ A (FF v (by omega) (by omega)) (K.mono (by omega) h2) (fun f hf => ?_) E'
    exact rest_after D E fun τ a1 a2 hl => (LA (by omega) (by omega) hf hl).resolve_right fun ⟨X, h, _⟩ => no τ f X a1 a2 h
  -- after one epoch no follower is far from its target
  have near : ∀ t, T₀ ≤ t → t ≤ T → ∀ j, Fo r α c j → |(tgt r α c t j).2 - (plc r α c t j).2| ≤ 1 / 2 := by
    intro t ht tT j hj
    obtain ⟨u', E, hu⟩ := E₀
    have hu : u' ≤ T₀ := hu
    obtain ⟨v, v1, v2, v3, -⟩ := SevenLooseCut.next_look D E j
    have look : ∀ τ, s ≤ τ → τ ≤ T → r.Looks τ j → |(tgt r α c (τ + 1) j).2 - (plc r α c (τ + 1) j).2| ≤ 1 / 2 := fun τ a1 a2 hl => by
      rw [(D.look hl).2.1]
      rcases LA a1 a2 hj hl with h | ⟨X, -, h1, h2⟩
      · rw [h, sub_self, abs_zero]; norm_num
      · obtain ⟨c1, c2⟩ := abs_le.1 h1
        obtain ⟨c3, c4⟩ := abs_le.1 h2
        exact abs_le.2 ⟨by linarith, by linarith⟩
    have all : ∀ τ, v + 1 ≤ τ → τ ≤ T → |(tgt r α c τ j).2 - (plc r α c τ j).2| ≤ 1 / 2 := by
      intro τ hτ
      induction τ, hτ using Nat.le_induction with
      | base => exact fun _ => look v v1 (by omega) v3
      | succ τ hτ ih =>
        intro h
        have i1 := ih (by omega)
        rcases D.one τ j with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -⟩
        · have e3 : (tgt r α c τ j).2 - (plc r α c (τ + 1) j).2 = ((tgt r α c τ j).2 - (plc r α c τ j).2) + β * (0 - ((tgt r α c τ j).2 - (plc r α c τ j).2)) := by
            rw [e1]; show _ - ((plc r α c τ j).2 + β * ((tgt r α c τ j).2 - (plc r α c τ j).2)) = _; ring
          rw [e2, e3]
          exact abs_mix i1 (by rw [abs_zero]; norm_num) b0 b1
        · exact look τ (by omega) (by omega) hl
    exact all t (by omega) tT
  -- the first mistake
  obtain ⟨t₁, i, X₁, a1, a2, h1⟩ := quiet l0 (by omega : T₂ ≤ T) E₁ E₂
  have t1T : t₁ ≤ T := by omega
  have hi := h1.1
  have own := h1.2.2.own.1
  have S₁ : ∃ X, SevenLastHomeOutHalf.After r α c l i (t₁ + 1) X := by
    have hl := h1.2.1
    have pi : (plc r α c (t₁ + 1) i) = plc r α c t₁ i := by rw [(D.look hl).2.1]
    refine ⟨X₁, ⟨by rw [pi]; exact own, ?_⟩, fun j hj ji => ?_⟩
    · rcases LA (by omega) t1T hi hl with h | ⟨X, h, -, h3⟩
      · rw [h]; exact own
      · obtain ⟨f, hf, fi, -⟩ := third_foll D n8 i i
        have e1 := view_exact D A h1.2.2 hf fi
        have e2 := view_exact D A h.2.2 hf fi
        have e3 := rowOf_sub (w := w) X₁ X f
        obtain rfl : X₁ = X := by linarith
        exact h3
    · have e1 := view_exact D A h1.2.2 hj ji
      have e4 := near t₁ a1 t1T j hj
      have ne : ¬ r.Looks t₁ j := fun h => ji (SevenNoSink.looks_same h hl)
      obtain ⟨β, b0, b1, e2, e3⟩ := (D.one t₁ j).resolve_right fun h => ne h.1
      have p1 : (plc r α c (t₁ + 1) j).2 = (plc r α c t₁ j).2 + β * ((tgt r α c t₁ j).2 - (plc r α c t₁ j).2) := by rw [e2]; rfl
      have q0 : |(0 : ℝ)| ≤ 1 / 2 := by rw [abs_zero]; norm_num
      rw [e1] at e4 p1
      refine ⟨?_, by rw [e3]; exact e4, ?_⟩
      · have := abs_mix (β := β) q0 e4 b0 b1
        rw [p1]; convert this using 2; ring
      · have := abs_mix (β := β) e4 q0 b0 b1
        rw [e3, p1]; convert this using 2; ring
  have after : ∀ t, t₁ + 1 ≤ t → t ≤ T → ∃ X, SevenLastHomeOutHalf.After r α c l i t X := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => S₁
    | succ t ht ih =>
      intro h
      obtain ⟨X, S⟩ := ih (by omega)
      exact S.next O (by omega) n8 A (FF t (by omega) (by omega)) hi
  have t12 : t₁ < T₃ := by
    obtain ⟨u', E, hu⟩ := E₃
    have hu : u' ≤ T₃ := hu
    obtain ⟨v, v1, v2, -⟩ := SevenLooseCut.next_look D E l
    omega
  have only : ∀ t, t₁ + 1 ≤ t → t ≤ T → ∀ j X, Errs r α c l j t X → j = i := fun t h2 h3 j X h => by
    obtain ⟨Y, S⟩ := after t h2 h3
    exact S.only D n8 A hi h
  -- one more mistake, of the same follower, after all others have come to rest
  have rest : ∀ j, Fo r α c j → j ≠ i → ∃ y, ∀ τ, T₄ ≤ τ → τ ≤ T → At r α c y τ j := fun j hj ji =>
    rest_after D E₄ fun τ b1 b2 hl => (LA (by omega) b2 hj hl).resolve_right fun ⟨X, h, _⟩ => ji (only τ (by omega) b2 j X h)
  obtain ⟨t₂, i', X₂, c1, c2, h2⟩ := quiet (by omega : s ≤ T₄) (by omega : T₅ ≤ T) E₇ E₅
  obtain rfl := only t₂ (by omega) (by omega) i' X₂ h2
  have hl := h2.2.1
  refine wrong_over O n8 hB hN hJ A (FF t₂ (by omega) (by omega)) (K.mono (by omega) le_rfl) hi (X := X₂) (fun j hj ji => ?_) ⟨h2.2.2.own.1, ?_⟩ (epochs_earlier c2 E₆)
  · obtain ⟨y, hy⟩ := rest j hj ji
    have h3 := hy t₂ c1 (by omega)
    rwa [← view_exact D A h2.2.2 hj ji, h3.1]
  · rw [(D.look hl).1]; exact h2.2.2.own.1

/-- **Leaders that are `Apart`, neither inside, followers of one colour: over in time.**  So a `Reunion` with followers of one colour is over in time too. -/
theorem one_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h1 : ¬ Hues r α c) (A : Apart r α c l l') (F : Free r α c b b' l l' s)
    (hE : r.EpochsBetween (plainEpochs J N (SevenStartEnds.size δ w.1)) s T) : False :=
  plain_ends O n8 hB hN hJ A F (plain_of_one O.duo h1) hE

/-- With at most two colours, leaders that are `Apart` leave one colour for the followers. -/
theorem one_of_two (A : Apart r α c l l') (h2 : (palette w.1.col).card ≤ 2) : ¬ Hues r α c := by
  rintro ⟨f, f', hf, hf', ne⟩
  have h3 : ({w.1.col f, w.1.col f', w.1.col l} : Finset (Fin w.1.m)).card = 3 := Finset.card_eq_three.2 ⟨_, _, _, ne, A.2 f hf, A.2 f' hf', rfl⟩
  have h4 : ({w.1.col f, w.1.col f', w.1.col l} : Finset (Fin w.1.m)) ⊆ palette w.1.col := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> exact mem_palette _ _
  have := Finset.card_le_card h4
  omega

/-- **Two colours: leaders that are `Apart`, neither inside, are over in time.** -/
theorem two_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h2 : (palette w.1.col).card ≤ 2) (A : Apart r α c l l') (F : Free r α c b b' l l' s)
    (hE : r.EpochsBetween (plainEpochs J N (SevenStartEnds.size δ w.1)) s T) : False :=
  one_ends O n8 hB hN hJ (one_of_two A h2) A F hE

/-- The epochs of `sunk_ends`. -/
def sunkEpochs (J N S m : ℕ) : ℕ := (goneEpochs J N + lowEpochs J N S m) + plainEpochs J N S

/-- **Two colours, a leader with its target `Below` its home line beside a half that holds `H`, the other leader not inside: over in time.** -/
theorem sunk_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h2 : (palette w.1.col).card ≤ 2) (S : HalfHolds r α c b H s) (hp : Beneath b H (plc r α c s l)) (hz : Below b H (tgt r α c s l))
    (hp' : 0 ≤ offs b' (plc r α c s l').1) (hz' : 0 ≤ offs b' (tgt r α c s l').1)
    (hE : r.EpochsBetween (sunkEpochs J N (SevenStartEnds.size δ w.1) (steepMoves w.1.n (palette w.1.col).card (δ / α))) s T) : False :=
  two_ends O n8 hB hN hJ h2 (SevenLastHomeOutHalf.dip_apart O n8 hB hN hJ S hp hz (epochs_fewer hE (Nat.le_add_right _ _))).1 ⟨⟨hp.1, hz.1⟩, hp', hz'⟩
    (epochs_fewer hE (Nat.le_add_left _ _))

/-! ## 8. A half with one follower on `X` and one on its row under `X` -/

/-- **The half of `b'` is mixed under `X`**: a follower of it is at rest on `X`, and one is at rest on its row under `X`. -/
def Mixed (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' X : ℝ) (t : ℕ) : Prop :=
  ∃ g k, (Fo r α c g ∧ Own b' (plc r α c 0 g).1 ∧ At r α c X t g) ∧ (Fo r α c k ∧ Own b' (plc r α c 0 k).1 ∧ At r α c (rowOf w.1.col X k) t k)

/-- One look of `g` or `k` in a mixed half: it stays. -/
theorem mixed_look (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Apart r α c l l') (h0 : 0 ≤ offs b' (plc r α c t l').1) (hg : Fo r α c g) (hk : Fo r α c k)
    (gX : (plc r α c t g).2 = X) (kX : (plc r α c t k).2 = rowOf w.1.col X k) (hi : i = g ∨ i = k) (ho : Own b' (plc r α c 0 i).1) (hl : r.Looks t i) :
    (tgt r α c (t + 1) i).2 = (plc r α c t i).2 := by
  have D := O.duo
  have ne : g ≠ k := fun h => by
    subst h
    have := rowOf_le w.1.col X g
    linarith
  have hi' : Fo r α c i := by rcases hi with rfl | rfl <;> assumption
  rcases look_half O ht h0 hi' ho hl with h | ⟨a, Z, V, -⟩
  · rw [h]
  exfalso
  obtain ⟨o1, o2⟩ := abs_le.1 V.own.1
  rcases hi with rfl | rfl
  · have e1 := view_exact D A V hk ne.symm
    have e2 := rowOf_sub (w := w) X Z k
    obtain rfl : X = Z := by linarith
    rw [gX] at o2
    unfold row at o2
    have : (0 : ℝ) ≤ rk (palette w.1.col) a := Nat.cast_nonneg _
    linarith
  · have e1 := view_exact D A V hg ne
    rw [gX] at e1
    rw [kX] at o1 o2
    unfold rowOf row at e1 o1 o2
    have h1 : ((rk (palette w.1.col) (w.1.col i) + rk (palette w.1.col) (w.1.col g) : ℕ) : ℝ) < (rk (palette w.1.col) a : ℕ) := by push_cast; linarith
    have h2 : ((rk (palette w.1.col) a : ℕ) : ℝ) < (rk (palette w.1.col) (w.1.col i) + rk (palette w.1.col) (w.1.col g) + 1 : ℕ) := by push_cast; linarith
    have h1 := Nat.cast_lt.1 h1
    have h2 := Nat.cast_lt.1 h2
    omega

/-- **A leader `Below` its home line for `X` has no good view** beside a follower on `X` and one on its row under `X`. -/
theorem mixed_blind (D : Duo r α c e b b' l l') (hg : Fo r α c g) (hk : Fo r α c k) (gX : (plc r α c t g).2 = X) (kX : (plc r α c t k).2 = rowOf w.1.col X k)
    (hp : Below b' X (plc r α c t l')) : ¬ Snd w.1.col (plc r α c t) l' := by
  intro hS
  obtain ⟨z, z'⟩ := in_of_snd D hS
  have tm := SevenLastMono.team_in D z z'
  have o := le_antisymm z' hp.1
  have home' : (plc r α c t l').1 = b' := offs_inj D.b0' (o.trans (offs_base D.b0').symm)
  have low := hp.lt o
  have hL := D.lead' t
  obtain ⟨a, ha, -, Z, hI | hF⟩ := hS
  · have top := (SevenLastHomeOutRest.serve_top tm hL hI hL home').1
    obtain ⟨Sv, -⟩ := SevenSeenService.serve_of tm hL hI
    have hrow := rowOf_le w.1.col Z g
    have kg : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col g) := by exact_mod_cast rk_pos (mem_palette w.1.col g)
    have le : X ≤ Z := by rcases (Sv.foll g (D.inner t hg).foll).2 with ⟨-, h1 | h1⟩ | ⟨-, -, h1, -⟩ <;> linarith
    linarith
  · obtain ⟨a1, a2⟩ := abs_le.1 (near_final D hL hF hg)
    obtain ⟨a3, a4⟩ := abs_le.1 (near_final D hL hF hk)
    have := rowOf_le w.1.col Z g
    have := rowOf_sub (w := w) X Z k
    linarith

/-- **A leader with its target `Below` its home line for `X`, beside a mixed half of its own, the leaders `Apart`**: over in time.  Nothing is asked of the other leader, which may be inside, nor of the other followers. -/
theorem mixed_ends (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (S : Mixed r α c b' X s) (hp : Beneath b' X (plc r α c s l')) (hz : Below b' X (tgt r α c s l'))
    (hE : r.EpochsBetween (goneEpochs J N) s T) : False := by
  have D := O.duo
  obtain ⟨g, k, ⟨hg, og, Ag⟩, hk, ok, Ak⟩ := S
  unfold goneEpochs at hE
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  have hT := epochs_le hE
  have run : ∀ τ, s ≤ τ → τ ≤ T → (Beneath b' X (plc r α c τ l') ∧ Below b' X (tgt r α c τ l')) ∧ At r α c X τ g ∧ At r α c (rowOf w.1.col X k) τ k := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨⟨hp, hz⟩, Ag, Ak⟩
    | succ τ hτ ih =>
      intro h
      obtain ⟨⟨i1, i2⟩, i3, i4⟩ := ih (by omega)
      refine ⟨?_, rest_next D i3 fun hl => mixed_look O (by omega) A i1.1 hg hk i3.1 i4.1 (.inl rfl) og hl, rest_next D i4 fun hl => mixed_look O (by omega) A i1.1 hg hk i3.1 i4.1 (.inr rfl) ok hl⟩
      rcases D.one τ l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e0, e1, -⟩
      · rw [e1, e2]; exact ⟨i1.mix D.b0' i2.beneath b0 b1, i2⟩
      · rw [e0] at i2
        rw [e1]
        refine ⟨i1, ?_⟩
        rcases look_out O (by omega) hl (i2.no_home D hg i3.1) (mixed_blind D hg hk i3.1 i4.1 i2) hg i3.1 i1.1 i1.2 with k | ⟨k1, k2, k3⟩
        · exact .of_past k
        · rcases i1.1.eq_or_lt with z | z
          · have := i2.lt z.symm
            refine ⟨by rw [k1]; exact i1.1, .inl ?_⟩
            rw [k1, ← z, min_eq_right (by norm_num)]; linarith
          · rw [k3 z]; exact i2
  obtain ⟨v, v1, v2, -, v3, -⟩ := SevenLooseCut.next_look D E l'
  have low : ∀ τ, v ≤ τ → τ ≤ T → Below b' X (plc r α c τ l') := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => intro _; rw [v3]; exact hz
    | succ τ hτ ih =>
      intro h
      rcases D.one τ l' with ⟨β, b0, b1, e1, -⟩ | ⟨-, -, e1, -⟩
      · rw [e1]; exact (ih (by omega)).mix D.b0' (run τ (by omega) (by omega)).1.2 b0 b1
      · rw [e1]; exact ih (by omega)
  exact SevenLastHomeAlone.blind_over (g := g) (y := X) (v := v) O hB hN hJ hg (fun τ a1 a2 => (low τ a1 a2).no_home D hg (run τ (by omega) a2).2.1.1)
    (fun τ a1 a2 _ => mixed_blind D hg hk (run τ (by omega) a2).2.1.1 (run τ (by omega) a2).2.2.1 (low τ a1 a2)) (fun τ a1 a2 => (run τ (by omega) a2).2.1)
    (epochs_earlier (by omega) hE)

/-! ## 9. The residual -/

/-- **What is left of `Reunion`**, a condition on one state: the followers have two colours; a leader reads a service on `X` that is not a final phase, both leaders exactly at their ends `(b, X)`, `(b', X)`, every follower exactly on `X`
or on its own row under `X`, and not all robots at rest; and beside a leader with its target `Below` its home line the half is neither `Mixed` nor `Split`.  A homecoming is not left. -/
structure Rejoin (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop where
  apart : Apart r α c l l'
  free : Free r α c b b' l l' t
  hues : Hues r α c
  ends : plc r α c t l = (b, X) ∧ plc r α c t l' = (b', X)
  rows : ∀ f, Fo r α c f → (plc r α c t f).2 = X ∨ (plc r α c t f).2 = rowOf w.1.col X f
  view : ∃ β p, Leads (plc r α c t) β p ∧ r.Looks t p ∧ Snd w.1.col (plc r α c t) p ∧ ¬ SeesFinal r α c t p
  moves : ∃ i, tgt r α c t i ≠ plc r α c t i
  half : Below b X (tgt r α c t l) → ¬ Mixed r α c b X t ∧ ¬ Split r α c b X t
  half' : Below b' X (tgt r α c t l') → ¬ Mixed r α c b' X t ∧ ¬ Split r α c b' X t

theorem Rejoin.symm (h : Rejoin r α c b b' l l' X t) : Rejoin r α c b' b l' l X t :=
  ⟨apart_symm h.apart, h.free.symm, h.hues, h.ends.symm, h.rows, h.view, h.moves, h.half', h.half⟩

/-- **Containment**: a `Rejoin` is a `Reunion`. -/
theorem Rejoin.reunion (h : Rejoin r α c b b' l l' X t) : Reunion r α c b b' l l' X t := ⟨h.apart, h.free, .inr ⟨h.ends, h.rows, h.view, h.moves⟩⟩

/-- Both leaders at their bases: no homecoming.  So a `Reunion` by a homecoming is never a `Rejoin`. -/
theorem ends_no_home (D : Duo r α c e b b' l l') (h : (plc r α c t l).1 = b) (h' : (plc r α c t l').1 = b') : ¬ ∃ H, HomeX (plc r α c t) H := by
  rintro ⟨H, hH⟩
  obtain ⟨β, p, hp, ne⟩ := hH.2.2
  rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [ne h, ne h']

theorem Rejoin.no_home (h : Rejoin r α c b b' l l' X t) (D : Duo r α c e b b' l l') : ¬ ∃ H, HomeX (plc r α c t) H :=
  ends_no_home D (congrArg Prod.fst h.ends.1) (congrArg Prod.fst h.ends.2)

/-- The epochs of `apart_rejoin`. -/
def rejoinEpochs (J N S : ℕ) : ℕ := plainEpochs J N S + goneEpochs J N

/-- **Leaders that are `Apart`, neither inside**: over in time, or a `Rejoin`. -/
theorem apart_rejoin (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (F : Free r α c b b' l l' s)
    (hE : r.EpochsBetween (rejoinEpochs J N (SevenStartEnds.size δ w.1)) s T) : ∃ X t, s ≤ t ∧ t ≤ T ∧ Rejoin r α c b b' l l' X t := by
  have D := O.duo
  obtain ⟨T₁, E₁, E₂⟩ := epochs_add _ hE
  have hT := epochs_le E₂
  by_cases hu : Hues r α c
  swap
  · exact (one_ends (O.mono hT) n8 hB hN hJ hu A F E₁).elim
  by_cases h : ∃ t, s ≤ t ∧ t ≤ T₁ ∧ ∃ β p, Leads (plc r α c t) β p ∧ r.Looks t p ∧ Snd w.1.col (plc r α c t) p ∧ ¬ SeesFinal r α c t p
  swap
  · refine (plain_ends (O.mono hT) n8 hB hN hJ A F (fun τ a1 a2 β p hp hl hS => ?_) E₁).elim
    by_contra k
    exact h ⟨τ, a1, a2, β, p, hp, hl, hS, k⟩
  obtain ⟨h1, h2, β, p, hp, hl, hS, hF⟩ := Nat.find_spec h
  have mn := fun τ (k : τ < Nat.find h) => Nat.find_min h k
  generalize Nat.find h = t at h1 h2 hp hl hS hF mn
  have Ft : ∀ τ, s ≤ τ → τ ≤ t → Free r α c b b' l l' τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => F
    | succ τ hτ ih =>
      refine fun k => free_next (ih (by omega)) O (by omega) n8 A fun σ b1 b2 β p hp hl hS => ?_
      by_contra k'
      exact mn σ (by omega) ⟨by omega, by omega, β, p, hp, hl, hS, k'⟩
  obtain ⟨X, R⟩ := reunion_of O (by omega) A (Ft t h1 le_rfl) hp hl hS hF
  obtain ⟨z, z'⟩ := in_of_snd D hS
  have home : (plc r α c t l).1 = b := offs_inj D.b0 ((le_antisymm z R.free.1.1).trans (offs_base D.b0).symm)
  have home' : (plc r α c t l').1 = b' := offs_inj D.b0' ((le_antisymm z' R.free.2.1).trans (offs_base D.b0').symm)
  obtain ⟨en, ro, vi, mo⟩ := R.view.resolve_left fun h => ends_no_home D home home' ⟨X, h⟩
  have E₃ := epochs_earlier h2 E₂
  have under : ∀ {b : ℝ} {l : Fin w.1.n}, b ≠ 0 → plc r α c t l = (b, X) → Beneath b X (plc r α c t l) := fun {b l} b0 h => by
    rw [h]; unfold Beneath; simp only [offs_base b0]; norm_num
  exact ⟨X, t, h1, by omega, A, R.free, hu, en, ro, vi, mo,
    fun h => ⟨fun S => mixed_ends O.symm hB.symm hN hJ (apart_symm A) S (under D.b0 en.1) h E₃, fun S => low_ends O.symm hB.symm hN hJ S (under D.b0 en.1) h E₃⟩,
    fun h => ⟨fun S => mixed_ends O hB hN hJ A S (under D.b0' en.2) h E₃, fun S => low_ends O hB hN hJ S (under D.b0' en.2) h E₃⟩⟩

/-- **The residual of case B with both leaders home**: `HomeHalf`, and from every state up to `T₁` with the leaders `Apart` and neither inside there comes a `Rejoin`. -/
structure HomeReunion (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t T₁ T : ℕ) : Prop where
  half : HomeHalf r α c b b' l l' t T₁ T
  rejoin : ∀ s ≤ T₁, Apart r α c l l' → Free r α c b b' l l' s → ∃ X v, s ≤ v ∧ v ≤ T ∧ Rejoin r α c b b' l l' X v

/-- **In the residual with followers of one colour, leaders that are `Apart` are never both not inside** up to `T₁`. -/
theorem HomeReunion.one (h : HomeReunion r α c b b' l l' t T₁ T) (h1 : ¬ Hues r α c) (A : Apart r α c l l') (hs : s ≤ T₁) : ¬ Free r α c b b' l l' s := fun F => by
  obtain ⟨X, v, -, -, R⟩ := h.rejoin s hs A F
  exact h1 R.hues

/-- The same with two colours. -/
theorem HomeReunion.two (h : HomeReunion r α c b b' l l' t T₁ T) (h2 : (palette w.1.col).card ≤ 2) (A : Apart r α c l l') (hs : s ≤ T₁) : ¬ Free r α c b b' l l' s :=
  h.one (one_of_two A h2) A hs

/-- The epochs of `over_or_homeReunion` after `T₁`. -/
def reunionEpochs (J N S m : ℕ) : ℕ := halfEpochs J N S m + rejoinEpochs J N S

/-- **Case B with both leaders home**, even `n ≥ 8`, any colours: over in time, or `HomeReunion` for one of the leaders. -/
theorem over_or_homeReunion (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE₁ : r.EpochsBetween (allEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T₁)
    (hE₂ : r.EpochsBetween (reunionEpochs J N (SevenStartEnds.size δ w.1) (steepMoves w.1.n (palette w.1.col).card (δ / α))) T₁ T) :
    (∃ v ≤ T, Over r α c v) ∨ HomeReunion r α c b b' l l' t T₁ T ∨ HomeReunion r α c b' b l' l t T₁ T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  have E := epochs_fewer hE₂ (Nat.le_add_left _ _)
  have R : ∀ s ≤ T₁, Apart r α c l l' → Free r α c b b' l l' s → ∃ X v, s ≤ v ∧ v ≤ T ∧ Rejoin r α c b b' l l' X v := fun s hs A F =>
    apart_rejoin O n8 hB hN hJ A F (epochs_earlier hs E)
  rcases SevenLastHomeOutHalf.over_or_homeHalf D n8 hF hB hN hJ K st first St home home' off hE₁ (epochs_fewer hE₂ (Nat.le_add_right _ _)) with h | h | h
  · exact .inl h
  · exact .inr (.inl ⟨h, R⟩)
  · exact .inr (.inr ⟨h, fun s hs A F => (R s hs (apart_symm A) F.symm).imp fun X ⟨v, h1, h2, h3⟩ => ⟨v, h1, h2, h3.symm⟩⟩)

end time

end SevenLastHomeOutReunion

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
