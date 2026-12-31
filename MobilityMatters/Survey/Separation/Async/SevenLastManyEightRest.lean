module

public import MobilityMatters.Survey.Separation.Async.SevenLastManyEight

/-!
# Even teams, `n = 8`, C1 with three or more colours: four states that end the start, whatever level is read

Hub task 7812, after 7808 (`SevenLastManyEight.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous
scheduler (ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result: the second open kind of run of task 7808 (no height separates two followers) is
closed; the first one (both leaders called down early) is closed when one of three further states occurs.  That one of them always occurs is NOT proved.**

## Results, every even `n ≥ 5`, any palette, every scheduler

From each of these states of places and targets the start is over in time (`over_of_ready`).  `l'` is one of the two leaders, `l` the other one.

1. **`Top`**: `l'` is at `(b', X)` and stays there or goes level outwards, and two followers are, with their targets, more than `1/4` under their rows for `X`.  With `l'` at rest this is `over_of_low_pair`, in `N + 4` epochs.
   `SevenLastManyEight.Held` asks in addition for a height that separates two followers and their targets.  Instead there is the weak condition `rim`: `l` does not go inside from `2/5` or farther out.  It holds if `l` is not outside.
2. **`Off`**: `l'` is outside with its target, on the level `X`, and one follower is with its target more than `3/4` under `X`; `rim` as before.
3. **`Sunk`**: `l'` is with its target more than `κ + 1/2` lower than all followers and their targets, `κ` the number of colours.
4. **`Stuck`**: no leader is or goes strictly inside its base column, and for every robot and every level some follower fits neither the level nor its row on its whole way.  The heights of the leaders play no role, so this also
   covers runs in which both leaders were called down.  `none_of_pairs` is a finite test: two disjoint pairs of followers, no level fitting both members of a pair.

**Join** (`over_or_never_ready`), every even `n ≥ 8`, any palette, from a rest: over in time; or `LeaderLeft`, or `EightLeft` with three or more colours, and then none of the four states occurs for either leader while `restEpochs`
epochs are left.  So "over in time or `LeaderLeft`" for `n = 8` with three or more colours is **not** proved.

## The proof

* **`Off`.**  A leader outside makes every view blind, so all followers keep their targets.  Only a home line could change this (`HomeX`: all followers on one height `H`, each leader at `H + offs/4` with `offs ≤ 2/5`).  The way of `l'`
  is followed (`Track`, `rim_in`): level at `X`, too high for a home line; straight down farther out than `2/5`; back to `2/5` only when it is `2κ + 2` lower than all followers, so lower than their targets too (`Opn.drop`).  It
  goes down at `2/5` itself only to the height of the other leader, which waits at `2/5`; then a home line would have both leaders at `2/5` on one height, and this is the waiting line, where the start is over.
* **`Top`.**  As in `SevenLastManyEight` every view is blind, and the first look sends `l'` level outwards; then `Off` holds.
* **`Sunk` and `Stuck`.**  In a service or a final phase under `Ξ` no follower is above `Ξ` (`foll_le`) and no leader is under `Ξ - κ - 1/2` (`lead_ge`), so a sunk leader leaves no level.  In a stuck state each level fails for some
  follower.  Both states last, all views stay blind, and `SevenLastAloneAfter.dark_over` ends the start (`blind_ends`).

## The hand analysis of the 28 failing states of task 7808 (by hand and by simulation, not in Lean)

In all 28 (three colours, ranks `3` for the robots `0`, `3`, `4`, `7`) both leaders rest at the top `X = 0`, four followers of rank `1` or `2` have the target `-7/2`, one of `3`, `4` rests at `-7/2`, and the other one is called to `-15/4`.  So
four followers have low targets and all ways meet the height `-7/2`: they fail only because no height separates two followers.  As soon as two of the four are more than `1/4` under their rows while a leader rests at the top, the state is `Top`.
With four colours the script gives 5944 states, and 72 of them have no separating height.

**The level can sink.**  After the last step a sound view need not read `X`: if the old moves pause at `1/4` under their rows and both leaders pause at `X - 1/4` on their way down, a view under `X - 1/4` is sound.  The simulation found
three such looks, all without a move.  So an invariant "every later view reads `X`" is false in the simulation, and none is used here.

**Simulation, evidence and no proof.**  Random continuations of these C1 states (exact arithmetic, rules of the revision, moves stopped at the special heights and at rows of lower levels): 373856 with three colours and 95064 with four.
All got over, after at most 9 epochs.  All but 18 passed through one of the four states.  In these 18 both leaders are at some time on their base columns with their targets on one height, and all followers have targets at most `1/4` from it.

## Status

*Duo* is `D : Duo`: an admitted run of an even team with the leaders `l`, `l'` on the bases `b`, `b'`.  *Open* is `O : Opn`: Duo, `IsFrame`, and the start is not over up to `T`; so what has it is a step of a proof by contradiction, and
`False` as a conclusion says that the start is over up to `T`.  *Low* is `hH : Low` (`H` bounds the heights of the leaders over the robots at time `0`).  *Sizes* are `hN : H + 6κ + 9 + 2δ/α ≤ Nδ/α` and
`hJ : H + 8κ + 10 ≤ Jδ/α`.  *Blind step* is `hH` (no home line at `t`) and `hS` (no sound view of the leader at `t`).

| Theorem | Hypotheses | Status |
|---|---|---|
| **`over_of_ready`** | Duo, `hF : IsFrame`, Low, Sizes, `S` (one of the four states at `s`, for `l'` or for `l`), `restEpochs` epochs | PROVED here, over time |
| **`over_of_low_pair`** | Duo, `hF : IsFrame`, Low, `hN`, `hp`, `rest` (`l'` rests at `(b', X)`), `rim`, `ne`, `h₁`, `h₂`, `low₁`, `low₂` (two low followers), `N + 4` epochs | PROVED here, over time |
| **`over_or_never_ready`** | Duo, `8 ≤ n`, `hF : IsFrame`, Low, Sizes, `K : RestRooted` at `s`, `statesEpochs + restEpochs` epochs | PROVED here, over time, from `SevenLastManyEight.over_or_left_many`; `LeaderLeft` and `EightLeft` are OPEN |
| `Top.ends` | Open, Low, `hN`, `A : Top` at `s`, `N + 4` epochs | PROVED here, over time |
| `Off.ends` | Open, Low, `hN`, `F : Off` at `s`, `N + 2` epochs | PROVED here, over time |
| `Sunk.ends`, `Stuck.ends` | Open, Low, Sizes, `S` at `s`, `restEpochs` epochs | PROVED here, over time |
| `blind_ends` | Open, Low, Sizes, `B` (no home line and `Blind` from `s` to `T`), `restEpochs` epochs | PROVED here, over time |
| `Top.next`, `Off.next`, `Sunk.next`, `Stuck.next` | Open, `t ≤ T`, the state at `t` | PROVED here, one event |
| `Top.leaves` | Open, `t ≤ T`, `A : Top`, `hl` (`l'` looks) | PROVED here, one look |
| `Top.stay` | Open, `t ≤ T`, `A : Top`, `hk` (a follower) | PROVED here, one event |
| `Blind.stay` | Open, `t ≤ T`, `B : Blind`, `hH` (no home line), `hk` (a follower) | PROVED here, one event |
| `lead_max`, `side_next`, `rim_next`, `far_next` | Duo, Blind step; but for `lead_max` also `h` (the same statement at `t`) | PROVED here, one event |
| `foll_min` | Duo, `keep` (the target is kept) | PROVED here, one event |
| `Top.no_home`, `Sunk.blind`, `Stuck.blind`, `Off.blind`, `Blind.not_snd` | Duo and the state | PROVED here, one state |
| `Off.no_home`, `Top.not_snd` | Open and the state; `Off.no_home` also `t ≤ T`, `Top.not_snd` also `hp` (the robot is not `f₁`) | PROVED here, one state |
| `none_of_pairs` | `hi` (four followers), `d` (the pairs are disjoint), `apart` (no level fits both members of a pair) | PROVED here, one state |
| `rim_in` | `5 ≤ n`, `hl` (a leader), `hb`, `hT` (its look), `hP` (at `2/5` or farther out), `hH`, `hW`, `hS` (no home line, no waiting line, no sound view) | PROVED here, one look |
| `lead_ge`, `foll_le` | a view that fits a level, with colours `c` of the palette (`hc`), and a leader `hq` in a `Team` of even `n`; for `foll_le` only the view and a follower `hf` | PROVED here, one view |
| `shut_sunk`, `shut_apart` | `tm : Team`, `n` even; `hq`, `hg`, `h` (a leader far under a follower); `side` (no leader strictly inside), `h` (some follower fits no level) | PROVED here, one state |
| `Shut.not_snd` | `h : Shut` | PROVED here, one state |
| `row_low`, `rest_ge` | | PROVED here, numbers |
| `Shut`, `Blind`, `Sunk`, `Stuck`, `Track`, `Off`, `Top`, `Ready`, `restEpochs` | | DEFINED |
| From `EightLeft` with three or more colours one of the four states is reached in time | | OPEN |

No run that reaches one of the four states is given in Lean.

## Not covered here

* **`EightLeft` with three or more colours when none of the four states occurs in time**: OPEN.  In the simulation this is one kind of run: both leaders are called down to one height, which is also the target of the followers (up to
  `1/4`).  Then all robots may meet at one height, a service can begin there, and a leader may already be on its way down.  That there is no other kind is not proved.
* So the first open kind of run of task 7808, both leaders called under `X` before two old targets are `1/4` under way, is closed only for runs that come to `Off`, `Sunk` or `Stuck`.
* `Held` with the other leader at `2/5` or farther out and a target nearer than `2/5`: `rim` fails, and `SevenLastManyEight.over_of_held` still needs the separating height.
* **An admitted three-colour run that is never over**, item (4) of the task: none is given, and none was found in the simulation.
* `LeaderLeft`: nothing more is proved about it than that none of the four states occurs.
* Runs that start with a leader outside, or from a state that is not `RestRooted`; odd teams; even teams of 4 robots; what comes after the start is over (`Over` is not separation).
* So neither the whole start of the program nor Theorem 2 for the revision is proved.  The printed program of the paper is not formalised here.

## Source

* [Flocchini2025Separation] P. Flocchini, N. Santoro, Y. Sudo, K. Wada, pp. 186-189 (Theorem 2 and its program), of which this is a revision.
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

namespace SevenLastManyEightRest

open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenReturns (offs_mix)
open SevenMixed (Duo Turn Snd out_not_snd)
open SevenLooseBreak (Low Opn)
open SevenLoosePending (team_le)
open SevenLastBadInside (Shown gate)
open SevenLastMono (out_stay)
open SevenLastOutsideOld (RestRooted)
open SevenLastManyStates (statesEpochs)
open SevenLastManyLeader (LeaderLeft)
open SevenLastManyHuesSmall (EightLeft)
open SevenLastManyEight (top_stay top_not_snd mix_gt mix_lt height_ev)
open SevenLastAloneAfter (darkEpochs dark_over)

/-! ## 1. One state -/

section state

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col c : Fin n → Fin m} {e : Fin n ≃ Fin n} {f g i q : Fin n} {b β v Ξ ρ : ℝ} {z : ℝ × ℝ}

/-- **A blind leader at `2/5` or farther outside.**  `W` is the lowest height of a follower.  At `2/5` it stays level, or the other leader is at `2/5` too; farther out it goes straight up or down, or it stays level and is
`2 κ + 2` lower than all followers. -/
theorem rim_in (hn : 5 ≤ n) (hl : Leads x b i) (hb : b ≠ 0) (hT : Turn col x i ρ z) (hP : 2 / 5 ≤ offs b (x i).1) (hH : ¬ ∃ H, HomeX x H)
    (hW : ¬ ∃ h, WaitX x h) (hS : ¬ Snd col x i) : ∃ W, (∀ g, Inner n (x g).1 → W ≤ (x g).2) ∧
      ((offs b (x i).1 = 2 / 5 ∧ (z.2 = (x i).2 ∨ ∃ b' j, Leads x b' j ∧ b' ≠ b ∧ offs b' (x j).1 = 2 / 5)) ∨
        (2 / 5 < offs b (x i).1 ∧ (z.1 = (x i).1 ∨ (z.2 = (x i).2 ∧ (x i).2 ≤ W - 2 * (palette col).card - 2)))) := by
  obtain ⟨Q, σ, γ, t, hσ, hQ, hs, b0, b1, hz, -⟩ := hT
  have hA := SevenSpan.pts_iff hQ
  rcases hs with ⟨-, H, hH', -⟩ | ⟨-, ⟨-, H, hW', -⟩ | ⟨-, ⟨hu, -⟩ | ⟨-, b', hb', hw', hs⟩⟩⟩
  · exact absurd ⟨_, (SevenOver.homeAt_iff hA).1 hH'⟩ hH
  · exact absurd ⟨_, (SevenOver.waitAt_iff hA).1 hW'⟩ hW
  · exact absurd hl.2 (hu b hl.1)
  obtain rfl := wide_unique hn hb' hl.1 hw' hl.2
  have back : ∀ S : GridView m, Length.down (-(x i).2) (Length.down (x i).2 S) = S := fun S => by
    unfold Length.down
    rw [Finset.image_image]
    refine (Finset.image_congr fun q _ => ?_).trans Finset.image_id
    show (((q.1.1, q.1.2 - (x i).2 - -(x i).2), q.2) : (ℝ × ℝ) × Fin m) = q
    rw [sub_neg_eq_add, sub_add_cancel]
  rcases hs with ⟨⟨c, hcK, hS'⟩, -⟩ | ⟨-, w, ⟨-, hlow⟩, hB⟩
  · refine absurd ⟨c, hcK, ?_⟩ hS
    rw [Length.sight_insert _ hQ rfl] at hS'
    have h := Length.sound_down (-(x i).2) hS'
    rwa [back] at h
  refine ⟨w + (x i).2, fun g hg => ?_, ?_⟩
  · have hgi : g ≠ i := fun h => hg b' hb' (h ▸ hw')
    have := hlow _ (inner_tidy (hQ.mem hgi) hg) hg.foll
    change w ≤ (x g).2 - (x i).2 at this
    linarith
  have flat : ∀ a : ℝ, t = (a, 0) → z.2 = (x i).2 := fun a h => by rw [hz, h]; unfold partWay; simp
  rcases hB with ⟨h, ⟨-, l, hlQ, ⟨b'', hb'', hne, hw'', ho, -, -⟩, -⟩ | ⟨-, ⟨-, h1⟩ | ⟨-, h1⟩⟩⟩ | ⟨h, ⟨h5, h1⟩ | ⟨-, ⟨h6, -⟩ | ⟨-, h1⟩⟩⟩
  · obtain ⟨j, -, rfl⟩ := (hQ l).1 hlQ
    exact .inl ⟨h, .inr ⟨b'', j, ⟨hb'', hw''⟩, hne, ho⟩⟩
  · exact .inl ⟨h, .inl (flat _ h1)⟩
  · exact .inl ⟨h, .inl (flat _ h1)⟩
  · exact .inr ⟨lt_of_le_of_ne hP (Ne.symm h), .inr ⟨flat _ h1, by linarith⟩⟩
  · exact absurd h6.1 (not_lt.2 hP)
  · exact .inr ⟨lt_of_le_of_ne hP (Ne.symm h), .inl (by rw [hz, h1]; unfold partWay; simp)⟩

/-- **No level fits**: in no view with colours of the palette, true for all followers but the one that looks, there is a service or a final phase, under any level. -/
def Shut (x : Fin n → ℝ × ℝ) (col : Fin n → Fin m) : Prop :=
  ∀ (i : Fin n) (c : Fin n → Fin m) (v Ξ : ℝ), (∀ j, c j ∈ palette col) → (∀ f, f ≠ i → Foll n (x f).1 → c f = col f) →
    ¬ (InService n (palette col) (Shown x c v) Ξ ∨ InFinal n (palette col) (Shown x c v) Ξ)

theorem Shut.not_snd (h : Shut x col) (i : Fin n) : ¬ Snd col x i := by
  rintro ⟨a, ha, -, Ξ, h1⟩
  have e1 : Shown x (fun j => if j = i then a else col j) 0 = Finset.univ.image fun j => (x j, if j = i then a else col j) := by
    unfold Shown; simp only [sub_zero]
  rw [← e1] at h1
  refine h i _ 0 Ξ (fun j => ?_) (fun f hf _ => ite_eq_right hf) h1
  show (if j = i then a else col j) ∈ _
  split_ifs
  · exact ha
  · exact Finset.mem_image_of_mem _ (Finset.mem_univ j)

/-- In a service or a final phase under `Ξ` no follower is above `Ξ`. -/
theorem foll_le (hf : Foll n (x f).1) (h : InService n (palette col) (Shown x c v) Ξ ∨ InFinal n (palette col) (Shown x c v) Ξ) : (x f).2 - v ≤ Ξ := by
  have k0 : (0 : ℝ) ≤ rk (palette col) (c f) := Nat.cast_nonneg _
  rcases h with h | h
  · rcases h.2.1 _ (Shown.mem f) hf with (h2 | h2) | ⟨-, -, -, ⟨-, h2⟩, -⟩
    · have h2 : (x f).2 - v = Ξ := h2
      linarith
    · have h2 : (x f).2 - v = Ξ - ((rk (palette col) (c f) : ℝ) + 1 / 2) := h2
      linarith
    · have h2 : (x f).2 - v < Ξ := h2
      linarith
  · have h2 : |(x f).2 - v - (Ξ - ((rk (palette col) (c f) : ℝ) + 1 / 2))| ≤ 1 / 4 := (h.1 _ (Shown.mem f) hf).1
    linarith [(abs_le.1 h2).2]

/-- In a service or a final phase under `Ξ` no leader is under the lowest row. -/
theorem lead_ge (tm : Team x col e) (ho : ¬ Odd n) (hq : Leads x β q) (hc : ∀ j, c j ∈ palette col)
    (h : InService n (palette col) (Shown x c v) Ξ ∨ InFinal n (palette col) (Shown x c v) Ξ) : Ξ - (palette col).card - 1 / 2 ≤ (x q).2 - v := by
  have hκ : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
  have hw : Wide (((x q).1, (x q).2 - v), c q).1.1 β := hq.2
  have ray : Reach n (palette col) (Shown x c v) β Ξ ((x q).1, (x q).2 - v) → Ξ - (palette col).card - 1 / 2 ≤ (x q).2 - v := by
    rintro (h | ⟨q', hq', hf, hw', ⟨s, s0, s1, -, h2⟩, -⟩)
    · have : (x q).2 - v = Ξ := congrArg Prod.snd h
      linarith
    · obtain ⟨j, rfl⟩ := Shown.ex hq'
      have h3 : Ξ - 1 / 3 ≤ (sigOf n (palette col) β Ξ (((x j).1, (x j).2 - v), c j)).2 :=
        (SevenRowGroups.sig_point tm.n5 ho hq.1 (tm.onCol hf) hw' hf (rk_pos (hc j)) (rk_le _ _)).2.2.1
      have h2 : (x q).2 - v - Ξ = s * ((sigOf n (palette col) β Ξ (((x j).1, (x j).2 - v), c j)).2 - Ξ) := h2
      nlinarith
  rcases h with h | h
  · exact ray (h.2.2 β hq.1 _ (Shown.mem q) hw)
  rcases h.2 β hq.1 _ (Shown.mem q) hw with ⟨-, -, h1⟩ | h1 | ⟨-, h1, -⟩ | ⟨-, h1 | ⟨-, -, h1, -⟩⟩
  · have h1 : (x q).2 - v = Ξ - ((rk (palette col) (c q) : ℝ) + 1 / 2) := h1
    have : (rk (palette col) (c q) : ℝ) ≤ (palette col).card := by exact_mod_cast rk_le _ _
    linarith
  · have : (x q).2 - v = Ξ := congrArg Prod.snd h1
    linarith
  · have h1 : Ξ - ((rk (palette col) (c q) : ℝ) + 1 / 2) ≤ (x q).2 - v := h1
    have : (rk (palette col) (c q) : ℝ) ≤ (palette col).card := by exact_mod_cast rk_le _ _
    linarith
  · exact ray h1
  · have h1 : Ξ - (((palette col).card : ℝ) + 1 / 2) ≤ (x q).2 - v := h1
    linarith

/-- A leader lower than the lowest row under a follower: no level fits. -/
theorem shut_sunk (tm : Team x col e) (ho : ¬ Odd n) (hq : Leads x β q) (hg : Foll n (x g).1) (h : (x q).2 < (x g).2 - (palette col).card - 1 / 2) : Shut x col :=
  fun _ _ _ _ hc _ hS => by linarith [foll_le hg hS, lead_ge tm ho hq hc hS]

/-- No leader strictly inside, and for every robot `i` and every level a follower that is neither at the level nor within `1/4` of its row; if this follower is `i` itself, then for every colour of the palette.  No level fits. -/
theorem shut_apart (tm : Team x col e) (ho : ¬ Odd n) (side : ∀ β q, Leads x β q → 0 ≤ offs β (x q).1)
    (h : ∀ i Ξ, ∃ g, Foll n (x g).1 ∧ ∀ a ∈ palette col, (g ≠ i → a = col g) → (x g).2 ≠ Ξ ∧ 1 / 4 < |(x g).2 - row Ξ (rk (palette col) a)|) : Shut x col := by
  intro i c v Ξ hc cf hS
  obtain ⟨g, hg, h0⟩ := h i (Ξ + v)
  obtain ⟨h1, h2⟩ := h0 (c g) (hc g) fun gi => cf g gi hg
  have h2 : 1 / 4 < |(x g).2 - (Ξ + v - ((rk (palette col) (c g) : ℝ) + 1 / 2))| := h2
  rcases hS with hS | hS
  · rcases hS.2.1 _ (Shown.mem g) hg with (h3 | h3) | ⟨b, hb, hw, -, l, hl, hlw, hlp⟩
    · have h3 : (x g).2 - v = Ξ := h3
      exact h1 (by linarith)
    · have h3 : (x g).2 - v = Ξ - ((rk (palette col) (c g) : ℝ) + 1 / 2) := h3
      rw [show (x g).2 - (Ξ + v - ((rk (palette col) (c g) : ℝ) + 1 / 2)) = 0 by linarith, abs_zero] at h2
      norm_num at h2
    · obtain ⟨j, rfl⟩ := Shown.ex hl
      have h4 := (SevenRowGroups.sig_point tm.n5 ho hb (tm.onCol hg) hw hg (rk_pos (hc g)) (rk_le _ _) (Ξ := Ξ)).1
      have h5 : (x j).1 = (sigOf n (palette col) b Ξ (((x g).1, (x g).2 - v), c g)).1 := by
        have h7 := congrArg Prod.fst hlp
        exact h7
      have h6 := side b j ⟨hb, hlw⟩
      rw [h5] at h6
      exact absurd h6 (not_le.2 h4)
  · have h3 : |(x g).2 - v - (Ξ - ((rk (palette col) (c g) : ℝ) + 1 / 2))| ≤ 1 / 4 := (hS.1 _ (Shown.mem g) hg).1
    refine absurd h3 (not_le.2 ?_)
    rwa [show (x g).2 - v - (Ξ - ((rk (palette col) (c g) : ℝ) + 1 / 2)) = (x g).2 - (Ξ + v - ((rk (palette col) (c g) : ℝ) + 1 / 2)) by ring]

end state

/-! ## 2. A run in which every view is blind -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' H X : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f f₁ f₂ k : Fin w.1.n} {s t T N J : ℕ}

/-- Some leader is outside, or no level fits. -/
def Blind (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (t : ℕ) : Prop :=
  (∃ β p, Leads (plc r α c t) β p ∧ 0 < offs β (plc r α c t p).1) ∨ Shut (plc r α c t) w.1.col

theorem Blind.not_snd (D : Duo r α c e b b' l l') (B : Blind r α c t) (i : Fin w.1.n) : ¬ Snd w.1.col (plc r α c t) i := by
  rcases B with ⟨β, p, hp, h⟩ | h
  · exact out_not_snd hp h (SevenRowGroups.ne_zero D.n5 D.even hp.1) i
  · exact h.not_snd i

/-- Every follower that looks stays. -/
theorem Blind.stay (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (B : Blind r α c t) (hH : ¬ ∃ H, HomeX (plc r α c t) H) (hk : Inner w.1.n (plc r α c t k).1) :
    tgt r α c (t + 1) k = tgt r α c t k := by
  have D := O.duo
  rcases D.one t k with ⟨-, -, -, -, e2⟩ | ⟨-, e0, -, hT⟩
  · exact e2
  rw [e0]
  by_cases h : ∃ β p, Leads (plc r α c t) β p ∧ 0 < offs β (plc r α c t p).1
  · obtain ⟨β, p, hp, h⟩ := h
    exact out_stay O ht hk hT hp h
  have tm : Team (plc r α c t) w.1.col e := team_le D fun β p hp => not_lt.1 fun h1 => h ⟨β, p, hp, h1⟩
  refine (gate tm (O.no_wait ht) hH hk.foll hT).resolve_right ?_
  rintro ⟨cc, hc, cf, Ξ, hS⟩
  exact B.resolve_left h k cc _ Ξ hc cf hS

/-- The lower one of place and target of a follower that keeps its target does not sink. -/
theorem foll_min (D : Duo r α c e b b' l l') (keep : tgt r α c (t + 1) k = tgt r α c t k) :
    min (plc r α c t k).2 (tgt r α c t k).2 ≤ min (plc r α c (t + 1) k).2 (tgt r α c (t + 1) k).2 := by
  rw [keep]
  refine le_min ?_ (min_le_right _ _)
  rcases D.one t k with ⟨γ, g0, g1, e1, -⟩ | ⟨-, -, e1, -⟩
  · rw [e1, SevenOver.part_snd]
    nlinarith [min_le_left (plc r α c t k).2 (tgt r α c t k).2, min_le_right (plc r α c t k).2 (tgt r α c t k).2]
  · rw [e1]; exact min_le_left _ _

/-- The higher one of place and target of a blind leader does not rise. -/
theorem lead_max (D : Duo r α c e b b' l l') (hH : ¬ ∃ H, HomeX (plc r α c t) H) (hS : ¬ Snd w.1.col (plc r α c t) l') :
    max (plc r α c (t + 1) l').2 (tgt r α c (t + 1) l').2 ≤ max (plc r α c t l').2 (tgt r α c t l').2 := by
  rcases D.one t l' with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · rw [e2]
    refine max_le ?_ (le_max_right _ _)
    rw [e1, SevenOver.part_snd]
    nlinarith [le_max_left (plc r α c t l').2 (tgt r α c t l').2, le_max_right (plc r α c t l').2 (tgt r α c t l').2]
  · rw [e1]
    exact max_le (le_max_left _ _) ((D.bad_mono hl ⟨hH, hS⟩).2.trans (le_max_left _ _))

/-- The number of epochs that end every state of this file. -/
def restEpochs (J N : ℕ) : ℕ := 1 + darkEpochs J N

/-- **If every view up to `T` is blind and there is no home line, the start does not stay open.** -/
theorem blind_ends (O : Opn r α c e b b' l l' T) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (B : ∀ τ, s ≤ τ → τ ≤ T → (¬ ∃ H, HomeX (plc r α c τ) H) ∧ Blind r α c τ)
    (hE : r.EpochsBetween (restEpochs J N) s T) : False := by
  have D := O.duo
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  have huT := epochs_le hE
  obtain ⟨k, hk⟩ := SevenSpan.inner_ex D.n5 (D.cells 0)
  obtain ⟨v, v1, v2, -, v4, v5⟩ := SevenLooseCut.next_look D E k
  have keep : ∀ {j} τ, v ≤ τ → τ ≤ T → Inner w.1.n (plc r α c τ j).1 → tgt r α c (τ + 1) j = tgt r α c τ j := fun τ h1 h2 hj =>
    (B τ (by omega) h2).2.stay O h2 (B τ (by omega) h2).1 hj
  have rest : ∀ τ, v ≤ τ → τ ≤ T → plc r α c τ k = plc r α c v k ∧ tgt r α c τ k = plc r α c v k := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨rfl, by rw [v4, v5]⟩
    | succ τ hτ ih =>
      intro h
      obtain ⟨i1, i2⟩ := ih (by omega)
      refine ⟨?_, by rw [keep τ hτ (by omega) (D.inner τ hk), i2]⟩
      rcases D.one τ k with ⟨γ, -, -, e1, -⟩ | ⟨-, -, e1, -⟩
      · rw [e1, i1, i2]; exact mix_self _ _
      · rw [e1]; exact i1
  obtain ⟨g, hg, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun g => Inner w.1.n (plc r α c v g).1) (fun g => min (plc r α c v g).2 (tgt r α c v g).2)
    ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ _, D.inner v hk⟩⟩
  have hg := (Finset.mem_filter.1 hg).2
  have low : ∀ i, Inner w.1.n (plc r α c v i).1 → ∀ τ, v ≤ τ → τ ≤ T → min (plc r α c v g).2 (tgt r α c v g).2 ≤ min (plc r α c τ i).2 (tgt r α c τ i).2 := by
    intro i hi τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => hmin i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)
    | succ τ hτ ih => exact fun h => (ih (by omega)).trans (foll_min D (keep τ hτ (by omega) (D.inner τ hi)))
  obtain ⟨-, hrel⟩ := O.rels hH
  obtain ⟨⟨r1, r2⟩, r3, r4⟩ := (hrel v (by omega)).2 g hg
  obtain ⟨u₀, h1, h2⟩ := dark_over (k := k) (y := (plc r α c v k).2) (F := min (plc r α c v g).2 (tgt r α c v g).2) D O.frame hH hN hJ (D.inner 0 hk)
    ⟨fun τ h1 h2 => (B τ (by omega) h2).1, fun τ h1 h2 => (B τ (by omega) h2).2.not_snd D l', fun τ h1 h2 i hi => (low i (D.inner v hi) τ h1 h2).trans (min_le_left _ _),
      fun τ h1 h2 => ⟨congrArg Prod.snd (rest τ h1 h2).1, congrArg Prod.snd (rest τ h1 h2).2⟩⟩
    ⟨by rw [← sub_le_iff_le_add]; exact le_min (by linarith) (by linarith), by rw [← sub_le_iff_le_add]; exact le_min (by linarith) (by linarith)⟩ (epochs_earlier (by omega) hE)
  exact O.opn u₀ h1 h2

/-! ## 3. A sunk leader -/

/-- **`l'` is sunk**: with its target it is more than `κ + 1/2` lower than every follower and its target. -/
def Sunk (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l' : Fin w.1.n) (t : ℕ) : Prop :=
  ∀ g, Inner w.1.n (plc r α c t g).1 → max (plc r α c t l').2 (tgt r α c t l').2 < min (plc r α c t g).2 (tgt r α c t g).2 - (palette w.1.col).card - 1 / 2

theorem Sunk.blind (D : Duo r α c e b b' l l') (S : Sunk r α c l' t) : (¬ ∃ H, HomeX (plc r α c t) H) ∧ Blind r α c t := by
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  obtain ⟨g, hg⟩ := SevenSpan.inner_ex D.n5 (D.cells t)
  have h1 := S g hg
  have h2 := le_max_left (plc r α c t l').2 (tgt r α c t l').2
  have h3 := min_le_left (plc r α c t g).2 (tgt r α c t g).2
  constructor
  · rintro ⟨H', h, h', -⟩
    obtain ⟨⟨h4, -⟩, h5⟩ := h' b' l' (D.lead' t)
    have := h g hg
    linarith
  · by_cases h : ∃ β p, Leads (plc r α c t) β p ∧ 0 < offs β (plc r α c t p).1
    · exact .inl h
    exact .inr (shut_sunk (team_le D fun β p hp => not_lt.1 fun h1 => h ⟨β, p, hp, h1⟩) D.even (D.lead' t) hg.foll (by linarith))

theorem Sunk.next (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (S : Sunk r α c l' t) : Sunk r α c l' (t + 1) := fun g hg => by
  have D := O.duo
  obtain ⟨h1, h2⟩ := S.blind D
  have hg := D.inner t hg
  have := foll_min D (h2.stay O ht h1 hg)
  have := lead_max D h1 (h2.not_snd D l')
  linarith [S g hg]

theorem Sunk.ends (O : Opn r α c e b b' l l' T) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (S : Sunk r α c l' s) (hE : r.EpochsBetween (restEpochs J N) s T) : False := by
  refine blind_ends O hH hN hJ (fun τ h1 h2 => ?_) hE
  suffices h : Sunk r α c l' τ from h.blind O.duo
  induction τ, h1 using Nat.le_induction with
  | base => exact S
  | succ τ h1 ih => exact (ih (by omega)).next O (by omega)

/-! ## 4. Followers that fit no level -/

/-- **Stuck**: no leader is, or goes, strictly inside its base column, and for every robot `i` and every level `Ξ` there is a follower `g` that on its
whole way neither meets `Ξ` nor comes within `1/4` of its row under `Ξ`; if `g` is `i`, which does not know its colour, of the row of any colour. -/
structure Stuck (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop where
  side : 0 ≤ offs b (plc r α c t l).1 ∧ 0 ≤ offs b (tgt r α c t l).1
  side' : 0 ≤ offs b' (plc r α c t l').1 ∧ 0 ≤ offs b' (tgt r α c t l').1
  none : ∀ i Ξ, ∃ g, Inner w.1.n (plc r α c t g).1 ∧ ∀ a ∈ palette w.1.col, (g ≠ i → a = w.1.col g) →
    ∀ y ∈ Set.uIcc (plc r α c t g).2 (tgt r α c t g).2, y ≠ Ξ ∧ 1 / 4 < |y - row Ξ (rk (palette w.1.col) a)|

theorem Stuck.blind (D : Duo r α c e b b' l l') (S : Stuck r α c b b' l l' t) : (¬ ∃ H, HomeX (plc r α c t) H) ∧ Blind r α c t := by
  constructor
  · rintro ⟨H', h, -⟩
    obtain ⟨g, hg, h1⟩ := S.none l H'
    exact (h1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ g)) (fun _ => rfl) _ Set.left_mem_uIcc).1 (h g hg)
  · by_cases h : ∃ β p, Leads (plc r α c t) β p ∧ 0 < offs β (plc r α c t p).1
    · exact .inl h
    refine .inr (shut_apart (team_le D fun β p hp => not_lt.1 fun h1 => h ⟨β, p, hp, h1⟩) D.even (fun β q hq => ?_) fun i Ξ => ?_)
    · rcases D.third hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact S.side.1
      · exact S.side'.1
    · obtain ⟨g, hg, h1⟩ := S.none i Ξ
      exact ⟨g, hg.foll, fun a ha h2 => h1 a ha h2 _ Set.left_mem_uIcc⟩

theorem side_next (D : Duo r α c e b b' l l') (hH : ¬ ∃ H, HomeX (plc r α c t) H) (hS : ¬ Snd w.1.col (plc r α c t) l')
    (h : 0 ≤ offs b' (plc r α c t l').1 ∧ 0 ≤ offs b' (tgt r α c t l').1) : 0 ≤ offs b' (plc r α c (t + 1) l').1 ∧ 0 ≤ offs b' (tgt r α c (t + 1) l').1 := by
  rcases D.one t l' with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · rw [e2, e1]
    refine ⟨?_, h.2⟩
    show 0 ≤ offs b' (_ + γ * (_ - _))
    rw [offs_mix D.b0']
    nlinarith [h.1, h.2, mul_nonneg g0 h.2, mul_nonneg (sub_nonneg.2 g1) h.1]
  · rw [e1]
    exact ⟨h.1, (le_min (by norm_num) h.1).trans (D.bad_mono hl ⟨hH, hS⟩).1⟩

theorem Stuck.next (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (S : Stuck r α c b b' l l' t) : Stuck r α c b b' l l' (t + 1) := by
  have D := O.duo
  obtain ⟨h1, h2⟩ := S.blind D
  refine ⟨side_next D.symm h1 (h2.not_snd D l) S.side, side_next D h1 (h2.not_snd D l') S.side', fun i Ξ => ?_⟩
  obtain ⟨g, hg, h3⟩ := S.none i Ξ
  refine ⟨g, D.inner _ hg, fun a ha h4 y hy => h3 a ha h4 y (Set.uIcc_subset_uIcc ?_ ?_ hy)⟩
  · rcases D.one t g with ⟨γ, g0, g1, e1, -⟩ | ⟨-, -, e1, -⟩
    · rw [e1, SevenOver.part_snd]
      rcases le_total (plc r α c t g).2 (tgt r α c t g).2 with h | h
      · exact Set.mem_uIcc.2 (.inl ⟨by nlinarith [mul_nonneg g0 (sub_nonneg.2 h)], by nlinarith [mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 h)]⟩)
      · exact Set.mem_uIcc.2 (.inr ⟨by nlinarith [mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 h)], by nlinarith [mul_nonneg g0 (sub_nonneg.2 h)]⟩)
    · rw [e1]; exact Set.left_mem_uIcc
  · rw [h2.stay O ht h1 hg]; exact Set.right_mem_uIcc

/-- **A finite test for `none`**: two pairs of followers without a common member, and no level fits both members of a pair on their ways. -/
theorem none_of_pairs {g₁ g₂ g₃ g₄ : Fin w.1.n} (hi : ∀ g, g = g₁ ∨ g = g₂ ∨ g = g₃ ∨ g = g₄ → Inner w.1.n (plc r α c t g).1) (d : g₁ ≠ g₃ ∧ g₁ ≠ g₄ ∧ g₂ ≠ g₃ ∧ g₂ ≠ g₄)
    (apart : ∀ g g', (g = g₁ ∧ g' = g₂) ∨ (g = g₃ ∧ g' = g₄) → ∀ Ξ, (∀ y ∈ Set.uIcc (plc r α c t g).2 (tgt r α c t g).2, y ≠ Ξ ∧ 1 / 4 < |y - rowOf w.1.col Ξ g|) ∨
      ∀ y ∈ Set.uIcc (plc r α c t g').2 (tgt r α c t g').2, y ≠ Ξ ∧ 1 / 4 < |y - rowOf w.1.col Ξ g'|) (i : Fin w.1.n) (Ξ : ℝ) :
    ∃ g, Inner w.1.n (plc r α c t g).1 ∧ ∀ a ∈ palette w.1.col, (g ≠ i → a = w.1.col g) →
      ∀ y ∈ Set.uIcc (plc r α c t g).2 (tgt r α c t g).2, y ≠ Ξ ∧ 1 / 4 < |y - row Ξ (rk (palette w.1.col) a)| := by
  obtain ⟨d1, d2, d3, d4⟩ := d
  by_cases h : g₁ = i ∨ g₂ = i
  · have h3 : g₃ ≠ i := fun h3 => h.elim (fun h => d1 (h.trans h3.symm)) fun h => d3 (h.trans h3.symm)
    have h4 : g₄ ≠ i := fun h4 => h.elim (fun h => d2 (h.trans h4.symm)) fun h => d4 (h.trans h4.symm)
    rcases apart g₃ g₄ (.inr ⟨rfl, rfl⟩) Ξ with h5 | h5
    · exact ⟨g₃, hi _ (.inr (.inr (.inl rfl))), fun a _ ha => by rw [ha h3]; exact h5⟩
    · exact ⟨g₄, hi _ (.inr (.inr (.inr rfl))), fun a _ ha => by rw [ha h4]; exact h5⟩
  · push Not at h
    rcases apart g₁ g₂ (.inl ⟨rfl, rfl⟩) Ξ with h5 | h5
    · exact ⟨g₁, hi _ (.inl rfl), fun a _ ha => by rw [ha h.1]; exact h5⟩
    · exact ⟨g₂, hi _ (.inr (.inl rfl)), fun a _ ha => by rw [ha h.2]; exact h5⟩

theorem Stuck.ends (O : Opn r α c e b b' l l' T) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (S : Stuck r α c b b' l l' s) (hE : r.EpochsBetween (restEpochs J N) s T) : False := by
  refine blind_ends O hH hN hJ (fun τ h1 h2 => ?_) hE
  suffices h : Stuck r α c b b' l l' τ from h.blind O.duo
  induction τ, h1 using Nat.le_induction with
  | base => exact S
  | succ τ h1 ih => exact (ih (by omega)).next O (by omega)

/-! ## 5. A leader outside, above some follower -/

/-- The way of the leader `l'` once it is outside: level at the height `X`; or straight up or down farther out than `2/5`; or both leaders are at `2/5` or farther out; or it is lower than all followers and their targets. -/
def Track (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' X : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop :=
  ((plc r α c t l').2 = X ∧ (tgt r α c t l').2 = X) ∨
  (2 / 5 < offs b' (plc r α c t l').1 ∧ offs b' (tgt r α c t l').1 = offs b' (plc r α c t l').1) ∨
  ((2 / 5 ≤ offs b' (plc r α c t l').1 ∧ 2 / 5 ≤ offs b' (tgt r α c t l').1) ∧ 2 / 5 ≤ offs b (plc r α c t l).1 ∧ 2 / 5 ≤ offs b (tgt r α c t l).1) ∨
  ∀ g, Inner w.1.n (plc r α c t g).1 → max (plc r α c t l').2 (tgt r α c t l').2 < min (plc r α c t g).2 (tgt r α c t g).2

/-- **`l'` is outside with its target, and it came there level at `X`**, more than `3/4` above the follower `f` and its target.  `rim`: `l` does not go inside from `2/5` or farther out. -/
structure Off (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' X : ℝ) (l l' f : Fin w.1.n) (t : ℕ) : Prop where
  out : 0 < offs b' (plc r α c t l').1 ∧ 0 < offs b' (tgt r α c t l').1
  rim : 2 / 5 ≤ offs b (plc r α c t l).1 → 2 / 5 ≤ offs b (tgt r α c t l).1
  inn : Inner w.1.n (plc r α c t f).1
  low : (plc r α c t f).2 < X - 3 / 4 ∧ (tgt r α c t f).2 < X - 3 / 4
  way : Track r α c b b' X l l' t

theorem Off.no_home (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (F : Off r α c b b' X l l' f t) : ¬ ∃ H, HomeX (plc r α c t) H := by
  have D := O.duo
  rintro ⟨H', h, h', -⟩
  have hf := h f F.inn
  have h1 := F.low.1
  obtain ⟨⟨a0, a1⟩, a2⟩ := h' b' l' (D.lead' t)
  rcases F.way with ⟨h2, -⟩ | ⟨h2, -⟩ | ⟨⟨h2, -⟩, h3, -⟩ | h2
  · linarith
  · linarith
  · obtain ⟨⟨-, c1⟩, c2⟩ := h' b l (D.lead t)
    have e1 : offs b' (plc r α c t l').1 = 2 / 5 := le_antisymm a1 h2
    have e2 : offs b (plc r α c t l).1 = 2 / 5 := le_antisymm c1 h3
    refine O.no_wait ht ⟨H' + 1 / 10, fun β p hp => ?_, fun g hg => by rw [h g hg]; linarith⟩
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨e2, by rw [c2, e2]; ring⟩
    · exact ⟨e1, by rw [a2, e1]; ring⟩
  · have := (le_max_left _ _).trans_lt ((h2 f F.inn).trans_le (min_le_left _ _))
    linarith

theorem Off.blind (D : Duo r α c e b b' l l') (F : Off r α c b b' X l l' f t) : Blind r α c t := .inl ⟨b', l', D.lead' t, F.out.1⟩

theorem rim_next (D : Duo r α c e b b' l l') (hH : ¬ ∃ H, HomeX (plc r α c t) H) (hS : ¬ Snd w.1.col (plc r α c t) l')
    (h : 2 / 5 ≤ offs b' (plc r α c t l').1 → 2 / 5 ≤ offs b' (tgt r α c t l').1) : 2 / 5 ≤ offs b' (plc r α c (t + 1) l').1 → 2 / 5 ≤ offs b' (tgt r α c (t + 1) l').1 := by
  rcases D.one t l' with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · rw [e2, e1]
    intro h1
    by_contra h2
    have h3 : offs b' (plc r α c t l').1 < 2 / 5 := not_le.1 fun h3 => h2 (h h3)
    have h1 : 2 / 5 ≤ offs b' ((plc r α c t l').1 + γ * ((tgt r α c t l').1 - (plc r α c t l').1)) := h1
    rw [offs_mix D.b0'] at h1
    exact absurd h1 (not_le.2 (mix_lt g0 g1 h3 (not_le.1 h2)))
  · rw [e1]
    exact fun h1 => (le_min le_rfl h1).trans (D.bad_mono hl ⟨hH, hS⟩).1

/-- A blind leader at `2/5` or farther out with its target stays there. -/
theorem far_next (D : Duo r α c e b b' l l') (hH : ¬ ∃ H, HomeX (plc r α c t) H) (hS : ¬ Snd w.1.col (plc r α c t) l')
    (h : 2 / 5 ≤ offs b' (plc r α c t l').1 ∧ 2 / 5 ≤ offs b' (tgt r α c t l').1) : 2 / 5 ≤ offs b' (plc r α c (t + 1) l').1 ∧ 2 / 5 ≤ offs b' (tgt r α c (t + 1) l').1 := by
  have h1 : 2 / 5 ≤ offs b' (plc r α c (t + 1) l').1 := by
    rcases D.one t l' with ⟨γ, g0, g1, e1, -⟩ | ⟨-, -, e1, -⟩
    · rw [e1]
      show 2 / 5 ≤ offs b' (_ + γ * (_ - _))
      rw [offs_mix D.b0']
      nlinarith [mul_nonneg g0 (sub_nonneg.2 h.2), mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 h.1)]
    · rw [e1]; exact h.1
  exact ⟨h1, rim_next D hH hS (fun _ => h.2) h1⟩

/-- **One event with the leader outside.** -/
theorem Off.next (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (F : Off r α c b b' X l l' f t) : Off r α c b b' X l l' f (t + 1) := by
  have D := O.duo
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have home := F.no_home O ht
  have B := F.blind D
  have keep : ∀ {k}, Inner w.1.n (plc r α c t k).1 → tgt r α c (t + 1) k = tgt r α c t k := fun hk => B.stay O ht home hk
  have rim := rim_next D.symm home (B.not_snd D l) F.rim
  refine ⟨?_, rim, D.inner _ F.inn, height_ev D (· < X - 3 / 4) (fun _ _ _ g0 g1 h1 h2 => mix_lt g0 g1 h1 h2) (keep F.inn) F.low, ?_⟩
  · rcases D.one t l' with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e2, e1]
      refine ⟨?_, F.out.2⟩
      show 0 < offs b' (_ + γ * (_ - _))
      rw [offs_mix D.b0']; exact mix_gt g0 g1 F.out.1 F.out.2
    · rw [e1]
      exact ⟨F.out.1, (lt_min (by norm_num) F.out.1).trans_le (D.bad_mono hl ⟨home, B.not_snd D l'⟩).1⟩
  have low4 : (∀ g, Inner w.1.n (plc r α c t g).1 → max (plc r α c t l').2 (tgt r α c t l').2 < min (plc r α c t g).2 (tgt r α c t g).2) → Track r α c b b' X l l' (t + 1) :=
    fun h => .inr (.inr (.inr fun g hg => by
      have hg := D.inner t hg
      exact ((lead_max D home (B.not_snd D l')).trans_lt (h g hg)).trans_le (foll_min D (keep hg))))
  rcases F.way with h | h | ⟨h, h'⟩ | h
  · rcases D.one t l' with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, -, e1, hT⟩
    · refine .inl ⟨?_, by rw [e2]; exact h.2⟩
      rw [e1, SevenOver.part_snd, h.1, h.2]; ring
    rcases lt_or_ge (offs b' (plc r α c t l').1) (2 / 5) with h5 | h5
    · obtain ⟨W, ⟨-, hm⟩, h1⟩ := SevenLooseHalves.break_in D.n5 (D.lead' t) D.b0' hT h5 home (O.no_wait ht) (B.not_snd D l')
      have := hm f F.inn
      have := F.low.1
      rcases h1 with h1 | ⟨h1, -⟩ | ⟨-, -, h1⟩
      · linarith [h.1]
      · exact .inl ⟨by rw [e1]; exact h.1, h1.trans h.1⟩
      · linarith [h.1]
    · obtain ⟨W, hm, h1⟩ := rim_in D.n5 (D.lead' t) D.b0' hT h5 home (O.no_wait ht) (B.not_snd D l')
      have := hm f F.inn
      have := F.low.1
      rcases h1 with ⟨-, h1 | ⟨b₁, j, hj, hb, h1⟩⟩ | ⟨h6, h1 | ⟨-, h1⟩⟩
      · exact .inl ⟨by rw [e1]; exact h.1, h1.trans h.1⟩
      · rcases D.third hj with ⟨rfl, rfl⟩ | ⟨rfl, -⟩
        · refine .inr (.inr (.inl ⟨⟨by rw [e1]; exact h5, (le_min le_rfl h5).trans (D.bad_mono hl ⟨home, B.not_snd D l'⟩).1⟩, ?_⟩))
          have h7 : 2 / 5 ≤ offs b₁ (plc r α c (t + 1) j).1 := by rw [e1]; exact h1.ge
          exact ⟨h7, rim h7⟩
        · exact absurd rfl hb
      · exact .inr (.inl ⟨by rw [e1]; exact h6, by rw [e1, h1]⟩)
      · linarith [h.1]
  · rcases D.one t l' with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, e0, e1, hT⟩
    · have e3 : offs b' (plc r α c (t + 1) l').1 = offs b' (plc r α c t l').1 := by
        rw [e1]
        show offs b' (_ + γ * (_ - _)) = _
        rw [offs_mix D.b0', h.2]; ring
      exact .inr (.inl ⟨by rw [e3]; exact h.1, by rw [e3, e2]; exact h.2⟩)
    · obtain ⟨W, hm, h1⟩ := rim_in D.n5 (D.lead' t) D.b0' hT h.1.le home (O.no_wait ht) (B.not_snd D l')
      rcases h1 with ⟨h1, -⟩ | ⟨h6, h1 | ⟨h1, h2⟩⟩
      · linarith [h.1]
      · exact .inr (.inl ⟨by rw [e1]; exact h6, by rw [e1, h1]⟩)
      · refine low4 fun g hg => ?_
        have h3 := hm g hg
        have h4 := O.drop t ht g hg
        rw [e0, max_self]
        exact lt_min (by linarith) (by linarith)
  · exact .inr (.inr (.inl ⟨far_next D home (B.not_snd D l') h, far_next D.symm home (B.not_snd D l) h'⟩))
  · exact low4 h

theorem Off.ends (O : Opn r α c e b b' l l' T) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (F : Off r α c b b' X l l' f s) (hE : r.EpochsBetween (N + 2) s T) : False := by
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  obtain ⟨hB, hR⟩ := O.rels hH
  refine O.outside_end hB hR (N := N) F.out (fun τ h1 h2 => ?_) (by linarith) hE
  suffices h : Off r α c b b' X l l' f τ from h.no_home O h2
  induction τ, h1 using Nat.le_induction with
  | base => exact F
  | succ τ h1 ih => exact (ih (by omega)).next O (by omega)

/-! ## 6. A leader at the top and two low followers -/

/-- **`l'` is at `(b', X)`, where it stays or from where it goes level outwards, and two followers are, with their targets, more than `1/4` under their rows for `X`.**  No height has to separate two followers. -/
structure Top (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' X : ℝ) (l l' f₁ f₂ : Fin w.1.n) (t : ℕ) : Prop where
  at_top : plc r α c t l' = (b', X)
  aim : tgt r α c t l' = (b', X) ∨ (0 < offs b' (tgt r α c t l').1 ∧ (tgt r α c t l').2 = X)
  rim : 2 / 5 ≤ offs b (plc r α c t l).1 → 2 / 5 ≤ offs b (tgt r α c t l).1
  ne : f₁ ≠ f₂
  foll₁ : Inner w.1.n (plc r α c t f₁).1
  foll₂ : Inner w.1.n (plc r α c t f₂).1
  low₁ : (plc r α c t f₁).2 < rowOf w.1.col X f₁ - 1 / 4 ∧ (tgt r α c t f₁).2 < rowOf w.1.col X f₁ - 1 / 4
  low₂ : (plc r α c t f₂).2 < rowOf w.1.col X f₂ - 1 / 4 ∧ (tgt r α c t f₂).2 < rowOf w.1.col X f₂ - 1 / 4

theorem row_low (X : ℝ) (i : Fin w.1.n) : rowOf w.1.col X i ≤ X - 3 / 2 := by
  have k0 : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col i) := by exact_mod_cast rk_pos (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  show X - ((rk (palette w.1.col) (w.1.col i) : ℝ) + 1 / 2) ≤ _
  linarith

theorem Top.no_home (D : Duo r α c e b b' l l') (A : Top r α c b b' X l l' f₁ f₂ t) : ¬ ∃ H, HomeX (plc r α c t) H := by
  rintro ⟨H', h, h', -⟩
  obtain ⟨⟨h1, -⟩, h2⟩ := h' b' l' (D.lead' t)
  have h3 := h f₁ A.foll₁
  rw [A.at_top, SevenOver.offs_self] at h2
  have h2 : X = H' + 0 / 4 := h2
  linarith [A.low₁.1, row_low X f₁]

theorem Top.not_snd (O : Opn r α c e b b' l l' T) (A : Top r α c b b' X l l' f₁ f₂ t) {p : Fin w.1.n} (hp : f₁ ≠ p) : ¬ Snd w.1.col (plc r α c t) p := by
  have D := O.duo
  by_cases h : 0 < offs b (plc r α c t l).1
  · exact out_not_snd (D.lead t) h D.b0 p
  have tm : Team (plc r α c t) w.1.col e := team_le D fun γ q hq => by
    rcases D.third hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact not_lt.1 h
    · rw [A.at_top, SevenOver.offs_self]
  exact top_not_snd tm D.even (D.lead' t) A.at_top A.foll₁.foll hp A.low₁.1

theorem Top.stay (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Top r α c b b' X l l' f₁ f₂ t) (hk : Inner w.1.n (plc r α c t k).1) :
    tgt r α c (t + 1) k = tgt r α c t k := by
  have D := O.duo
  rcases D.one t k with ⟨-, -, -, -, e2⟩ | ⟨-, e0, -, hT⟩
  · exact e2
  rw [e0]
  by_cases h : 0 < offs b (plc r α c t l).1
  · exact out_stay O ht hk hT (D.lead t) h
  have tm : Team (plc r α c t) w.1.col e := team_le D fun γ q hq => by
    rcases D.third hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact not_lt.1 h
    · rw [A.at_top, SevenOver.offs_self]
  exact top_stay tm D.even (D.lead' t) A.at_top A.foll₁.foll A.foll₂.foll A.ne A.low₁.1 A.low₂.1 (O.no_wait ht) (A.no_home D) hk.foll hT

/-- **A look of the leader sends it level outwards.** -/
theorem Top.leaves (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Top r α c b b' X l l' f₁ f₂ t) (hl : r.Looks t l') :
    0 < offs b' (tgt r α c (t + 1) l').1 ∧ (tgt r α c (t + 1) l').2 = X := by
  have D := O.duo
  obtain ⟨-, -, hT⟩ := D.look hl
  have hS := A.not_snd O (O.no_leader A.foll₁)
  have o0 : offs b' (plc r α c t l').1 = 0 := by rw [A.at_top]; exact SevenOver.offs_self b'
  have hX : (plc r α c t l').2 = X := by rw [A.at_top]
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have low := A.low₁.1
  have row := row_low X f₁
  have level : (tgt r α c (t + 1) l').2 = X := by
    obtain ⟨W, ⟨-, hm⟩, h1⟩ := SevenLooseHalves.break_in D.n5 (D.lead' t) D.b0' hT (by rw [o0]; norm_num) (A.no_home D) (O.no_wait ht) hS
    have := hm f₁ A.foll₁
    rcases h1 with h1 | ⟨h1, -⟩ | ⟨-, -, h1⟩
    · linarith
    · rw [h1, hX]
    · linarith
  refine ⟨?_, level⟩
  have hρ := D.step_pos
  rcases SevenMixed.rule_lead D.n5 (D.cells t) (D.lead' t) D.b0' hT with ⟨H', hH, -⟩ | ⟨hW, -⟩ | ⟨h1, -⟩ | ⟨-, -, W, -, hm, t', γ, g0, g1, hz, hd, hG⟩
  · exact absurd ⟨H', hH⟩ (A.no_home D)
  · exact absurd hW (O.no_wait ht)
  · exact absurd h1 hS
  have := hm f₁ A.foll₁
  rcases SevenMixed.goes_far D.b0' hρ hG g0 g1 o0.le hz hd with ⟨h1, -⟩ | ⟨-, -, h1⟩ | ⟨-, h1⟩
  · linarith
  · rw [o0, hX, level] at h1; linarith
  · linarith

/-- **One event with the leader at the top**: it is still there, or it is outside. -/
theorem Top.next (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Top r α c b b' X l l' f₁ f₂ t) :
    Top r α c b b' X l l' f₁ f₂ (t + 1) ∨ Off r α c b b' X l l' f₁ (t + 1) := by
  have D := O.duo
  have rim := rim_next D.symm (A.no_home D) (A.not_snd O (O.symm.no_leader A.foll₁)) A.rim
  have lt : ∀ {k y}, Inner w.1.n (plc r α c t k).1 → (plc r α c t k).2 < y ∧ (tgt r α c t k).2 < y → (plc r α c (t + 1) k).2 < y ∧ (tgt r α c (t + 1) k).2 < y :=
    fun {k y} hk h => height_ev D (· < y) (fun _ _ _ g0 g1 h1 h2 => mix_lt g0 g1 h1 h2) (A.stay O ht hk) h
  have top : plc r α c (t + 1) l' = (b', X) → (tgt r α c (t + 1) l' = (b', X) ∨ (0 < offs b' (tgt r α c (t + 1) l').1 ∧ (tgt r α c (t + 1) l').2 = X)) →
      Top r α c b b' X l l' f₁ f₂ (t + 1) := fun h1 h2 => ⟨h1, h2, rim, A.ne, D.inner _ A.foll₁, D.inner _ A.foll₂, lt A.foll₁ A.low₁, lt A.foll₂ A.low₂⟩
  rcases D.one t l' with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · rcases A.aim with h | ⟨h1, h2⟩
    · exact .inl (top (by rw [e1, A.at_top, h]; exact mix_self _ _) (.inl (e2.trans h)))
    rcases g0.eq_or_lt with rfl | g0
    · refine .inl (top ?_ (.inr (by rw [e2]; exact ⟨h1, h2⟩)))
      rw [e1, A.at_top]; unfold partWay; simp
    · obtain ⟨h3, h4⟩ := lt A.foll₁ A.low₁
      have row := row_low X f₁
      refine .inr ⟨⟨?_, by rw [e2]; exact h1⟩, rim, D.inner _ A.foll₁, ⟨by linarith, by linarith⟩, .inl ⟨?_, by rw [e2]; exact h2⟩⟩
      · rw [e1, A.at_top]
        show 0 < offs b' (b' + γ * (_ - b'))
        rw [offs_mix D.b0', SevenOver.offs_self, zero_add, sub_zero]
        exact mul_pos g0 h1
      · rw [e1, SevenOver.part_snd, h2, A.at_top]
        show X + γ * (X - X) = X
        ring
  · exact .inl (top (by rw [e1]; exact A.at_top) (.inr (A.leaves O ht hl)))

theorem Top.ends (O : Opn r α c e b b' l l' T) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (A : Top r α c b b' X l l' f₁ f₂ s) (hE : r.EpochsBetween (N + 2 + 1 + 1) s T) : False := by
  have D := O.duo
  obtain ⟨u, E₁, u', E₂, E₃⟩ := hE
  have t2 := epochs_le E₃
  have t1 : u ≤ u' := E₂.1
  have run : ∀ t, s ≤ t → t ≤ T → Top r α c b b' X l l' f₁ f₂ t ∨ Off r α c b b' X l l' f₁ t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => .inl A
    | succ t ht ih =>
      intro hT
      rcases ih (by omega) with h | h
      · exact h.next O (by omega)
      · exact .inr (h.next O (by omega))
  have sent : ∀ t, s ≤ t → t + 1 ≤ T → r.Looks t l' → 0 < offs b' (tgt r α c (t + 1) l').1 := fun t h1 h2 hl => by
    rcases run t h1 (by omega) with h | h
    · exact (h.leaves O (by omega) hl).1
    · exact (h.next O (by omega)).out.2
  obtain ⟨v, v1, v2, v3, -, -⟩ := SevenLooseCut.next_look D E₁ l'
  have out : ∀ t, v + 1 ≤ t → t ≤ T → 0 < offs b' (tgt r α c t l').1 := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun hT => sent v v1 hT v3
    | succ t ht ih =>
      intro hT
      rcases D.one t l' with ⟨-, -, -, -, e2⟩ | ⟨hl, -⟩
      · rw [e2]; exact ih (by omega)
      · exact sent t (by omega) hT hl
  obtain ⟨v', w1, w2, -, w4, -⟩ := SevenLooseCut.next_look D E₂ l'
  have hv : s ≤ v' := E₁.1.trans w1
  rcases run v' hv (by omega) with h | h
  · have h1 := out u (by omega) (by omega)
    rw [← w4, h.at_top] at h1
    have h1 : 0 < offs b' b' := h1
    rw [SevenOver.offs_self] at h1
    exact absurd h1 (lt_irrefl _)
  · exact h.ends O hH hN (epochs_earlier w2.le E₃)

/-! ## 7. The start is over in time -/

/-- **From a leader at rest at the top `X` of its base column and two followers more than `1/4` under their rows for `X`, with their targets, the start is over in `N + 4` epochs.**  `SevenLastManyEight.over_of_held` needs in
addition a height that separates two followers and their targets. -/
theorem over_of_low_pair (D : Duo r α c e b b' l l') (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hp : plc r α c s l' = (b', X)) (rest : tgt r α c s l' = plc r α c s l')
    (rim : 2 / 5 ≤ offs b (plc r α c s l).1 → 2 / 5 ≤ offs b (tgt r α c s l).1) (ne : f₁ ≠ f₂) (h₁ : Inner w.1.n (plc r α c s f₁).1) (h₂ : Inner w.1.n (plc r α c s f₂).1)
    (low₁ : (plc r α c s f₁).2 < rowOf w.1.col X f₁ - 1 / 4 ∧ (tgt r α c s f₁).2 < rowOf w.1.col X f₁ - 1 / 4)
    (low₂ : (plc r α c s f₂).2 < rowOf w.1.col X f₂ - 1 / 4 ∧ (tgt r α c s f₂).2 < rowOf w.1.col X f₂ - 1 / 4) (hE : r.EpochsBetween (N + 4) s T) : ∃ u ≤ T, Over r α c u := by
  by_contra hO
  push Not at hO
  exact Top.ends ⟨D, hF, hO⟩ hH hN ⟨hp, .inl (rest.trans hp), rim, ne, h₁, h₂, low₁, low₂⟩ hE

/-- One of the four states of this file, for the leader `l'`. -/
def Ready (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop :=
  (∃ X f₁ f₂, Top r α c b b' X l l' f₁ f₂ t) ∨ (∃ X f, Off r α c b b' X l l' f t) ∨ Sunk r α c l' t ∨ Stuck r α c b b' l l' t

theorem rest_ge (J N : ℕ) : N + 4 ≤ restEpochs J N := by unfold restEpochs darkEpochs; omega

/-- **From each of the four states the start is over in time**: every even `n ≥ 5`, any palette. -/
theorem over_of_ready (D : Duo r α c e b b' l l') (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (S : Ready r α c b b' l l' s ∨ Ready r α c b' b l' l s) (hE : r.EpochsBetween (restEpochs J N) s T) : ∃ u ≤ T, Over r α c u := by
  by_contra hO
  push Not at hO
  have key : ∀ {b b' l l'}, Opn r α c e b b' l l' T → Low r α c H l l' → Ready r α c b b' l l' s → False := by
    rintro b b' l l' O hH (⟨X, f₁, f₂, A⟩ | ⟨X, f, F⟩ | S | S)
    · exact A.ends O hH hN (epochs_fewer hE (rest_ge J N))
    · exact F.ends O hH hN (epochs_fewer hE (by have := rest_ge J N; omega))
    · exact S.ends O hH hN hJ hE
    · exact S.ends O hH hN hJ hE
  have O : Opn r α c e b b' l l' T := ⟨D, hF, hO⟩
  rcases S with S | S
  · exact key O hH S
  · exact key O.symm hH.symm S

/-- **From a rest, every even `n ≥ 8`, any palette**: over in time; or `LeaderLeft`, or `EightLeft` with three or more colours, and then none of the four states occurs, for either leader, at any time with `restEpochs` epochs left. -/
theorem over_or_never_ready (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : RestRooted r α c b b' l l' s)
    (hE : r.EpochsBetween (statesEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) + restEpochs J N) s T) :
    (∃ u ≤ T, Over r α c u) ∨ ((∀ τ, r.EpochsBetween (restEpochs J N) τ T → ¬ Ready r α c b b' l l' τ ∧ ¬ Ready r α c b' b l' l τ) ∧
      ∃ T', r.EpochsBetween (restEpochs J N) T' T ∧ (LeaderLeft r α c s T' ∨ (3 ≤ (palette w.1.col).card ∧ EightLeft r α c l l' s T'))) := by
  by_cases hO : ∃ u ≤ T, Over r α c u
  · exact .inl hO
  refine .inr ⟨fun τ h1 => ⟨fun h2 => hO (over_of_ready D hF hH hN hJ (.inl h2) h1), fun h2 => hO (over_of_ready D hF hH hN hJ (.inr h2) h1)⟩, ?_⟩
  obtain ⟨T', h1, h2⟩ := epochs_add _ hE
  refine ⟨T', h2, (SevenLastManyEight.over_or_left_many D n8 hF hH hN hJ K h1).resolve_left ?_⟩
  rintro ⟨u, h3, h4⟩
  exact hO ⟨u, h3.trans (epochs_le h2), h4⟩

end runs

end SevenLastManyEightRest

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
