module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeInFitLooseOne

@[expose] public section


/-!
# Even teams, case B with both leaders on their base columns, the target of `l'` strictly inside: all followers without an old target have one colour, an old target of another colour

Hub task 8160, after 8144 (`SevenLastHomeInFitLooseOne.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed program.
Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result**: of the state `FitLooseOneAll` that 8144 left open (item 1 of the task), the part in which some old target of another colour is *clear* (below) is settled: the start is over in time.  The part in which every old target of another colour is *deep* stays open.

**The state.**  *At the call*, at a time `v`: `l'` is at the signal point of the misreader `i` under the level `X`, `i` is at its target and `3/4` or more above its row, every other follower is exactly on its row for `X`.  A follower beside `i` can have an *old target*, under its row; `K` is the set of those.  In `FitLooseOneAll` all followers outside `K`, `i` too, have one colour.  Let `R` be the row of this colour for `X`.  With two follower colours, some `g` in `K` has another colour (`FitLooseOneAll.old`).

**Clear and deep.**  The old target of such a `g` is *clear* (`FitLooseAllClear`) if it is above `R + 1/4` when the row of `g` is above `R`, and above the row of `g` for the *level* `R` when the row of `g` is under `R`.  Otherwise it is *deep*.

## Results

1. **After the call** (`fitLooseAll_call`), every even `n ≥ 8`, any number of colours, every scheduler.  Let `K` have at least one and **at most `n - 7`** followers (one for `n = 8`), in any half; let `l` be at rest or aim outwards; let all followers outside `K` have one colour; and let **one** old target of another colour be clear.  **Then the start is over in time**, within `fitLooseSeenEpochs` epochs, whatever a robot sees.
2. **The residual** (`over_or_homeFitLooseAll`): `FitLooseAllState` in place of `FitLooseOneState`.  It is `FitLooseOneState`, and at a call with such a `K` and `l`: `FitLooseAllDeep`, **every old target of another colour than `i` is deep**, a condition on the state at `v` alone.  A deep target is `3/4` or more under the row of its robot (`FitLooseAllDeep.down`), and there is one (`FitLooseAllState.old`).
   `FitLooseAllState.one`, `FitLooseAllLeft.one`, `FitLooseAllNoose.one`, `InFitLooseAll.one` and `HomeFitLooseAll.one` give the containment in the old ones.  What is taken out is result 1.

## Why

* **What has to be excluded.**  If the resting followers are all on the one row `R`, a view could also show a homecoming to `R`, or a service of level `R`.  In both, every follower of another colour is on `R`, or near its own row for `R`.  One follower `g` that is clear is on neither (`FitLooseAllSunk.no_home`, `.no_serve`).
* **Clear is kept.**  `g` moves between clear points (`FitLooseAllClear.mix`); a look leaves it where it is, sends it towards its row for `X` (`.between`), or towards a row for `X` that it reads, and near its own row it reads its own colour (`.read`).
* **No wrong signal.**  A leader strictly inside is on the ray of a true signal, at `X - 1/3` or higher, and passes quiet points only (`fitLooseAll_ray`, `FitLooseAllLead`).  So `g` can be the first old target `k` itself, which `n = 8` needs.
* **The end.**  With every good view a final phase for `X`, `k` either has a target that no leader serves (`FitLooseAllSunk.bad`), or all followers fit and `i` is late (`FitLooseAllWait.ends`, `fitLooseAll_calm`).

## Status

PROVED: proved here in full.  DEFINED: a definition.

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`).  *Eight* is `n8 : 8 ≤ n`.  *In time* is `ht : t ≤ T`.  *Bounds* are `hH : Low` (at the start no leader is more than `H` over a robot), `hN` (a lower bound for `N`) and `hJ` (one for `J`).
*Sunk* is `S : FitLooseAllSunk` at `t` for `k`, a set `G` and `g`.  *Team* is `tm₀` (the team at `v`).  *Mute* is `mute` (no member of `G` calls a leader at `v`; in `fitLooseAll_calm` and `FitLooseAllWait.ends` also: it is a follower at `v`).  *Quiet* is `hG` (Mute, or `k` does not call the leader of its half at `v`).
*Hues* is `hue` (two followers of different colours).  *Few* is `few : FitLooseCallFew` (the old targets are those of `K`, one or more and at most `n - 7`, and `l` is at rest or aims outwards).  *More* is `hE` with `fitLooseSeenEpochs` epochs from `T₁` to `T`.

| Statement | Hypotheses | Status |
|---|---|---|
| **`fitLooseAll_call`** | `S : FitLooseRestSet` at `v`, Open, Eight, Bounds, Hues at `v`, `at_` (`l'` at its target), `hi` (`i` at its target), Few, `one : FitLooseOneAll`, `clr` (a member of `K` with a clear old target, so of another colour than `i`), `hE` (`fitLooseSeenEpochs` epochs from `v`) | PROVED: contradiction |
| **`over_or_homeFitLooseAll`** | Duo, Eight, `hF : IsFrame`, Bounds, `K : RestRooted` at `s`, `st : s ≤ t`, `first` (no last step from `s` on before `t`), `St : LastStep` at `t`, `home`, `home'` (both leaders on their base columns), `off` (the target of a leader is off its base column), `hE` (`crestEpochs`, twice `lostEpochs J N + 1`, twice `fitLooseSeenEpochs` and once `fitLooseOneEpochs` epochs) | PROVED: over in time, or `HomeFitLooseAll` for one of the two leaders |
| `fitLooseAll_state` | `h : FitLooseOneState` at `v` up to `T₁`, `vT : v ≤ T₁`, Open, Eight, Bounds, Hues at `v`, More | PROVED: `FitLooseAllState` up to `T` |
| `fitLooseAll_noose`, `fitLooseAll_inFit` | `h` (`FitLooseOneNoose`, `InFitLooseOne`, up to `T₁`), Open, Eight, Bounds, More | PROVED: `FitLooseAllNoose`, `InFitLooseAll`, up to `T` |
| `FitLooseAllState.one`, `FitLooseAllLeft.one`, `FitLooseAllNoose.one`, `InFitLooseAll.one`, `HomeFitLooseAll.one` | `h`, the state named | PROVED: `FitLooseOneState`, `FitLooseOneLeft`, `FitLooseOneNoose`, `InFitLooseOne`, `HomeFitLooseOne` |
| `FitLooseAllState.old` | `h : FitLooseAllState` at `v`, `at_` (`l'` at its target), Few, `iK` (`i` is a follower outside `K`), Hues at `v` | PROVED: a member of `K` of another colour has its old target `3/4` or more under its row |
| `FitLooseAllDeep.down` | `h : FitLooseAllDeep`, `gK` (`g` is in `K`), `hc` (it has another colour than `i`) | PROVED: its target is `3/4` or more under its row |
| `fitLooseAll_notDeep` | `h` (not `FitLooseAllDeep`), `old` (no target of a member of `K` is above its row) | PROVED: a member of `K` has a clear target |
| **`FitLooseAllWait.ends`** | `S : FitLooseAllWait` at `t`, Open, Team, Mute, `ki` (`k` is not `i`), `mem` (`i` is a follower of the half of `l'` at `v`), Eight, Bounds, `hE` (twice `lostEpochs`, `haltEpochs` and 2 epochs) | PROVED: contradiction |
| `fitLooseAll_calm` | Open, Team, Mute, `card` (`G` has three members or more), `hj` (`j` is in `G`), `hg` (`g` is a follower at `v`), `cl` (place and target of `g` are clear for `j`), Eight, Bounds, `hP : Present`, `home : FitLooseSeenHome` (both leaders home), `h1`, `h2` (`Rim` for both leaders), `fits` (`FitLooseSeenFits` for all followers), `hE` (`haltEpochs`, `lostEpochs` and 2 epochs) | PROVED: contradiction |
| `FitLooseAllSunk.bad` | Sunk, Open, Eight, Bounds, Team, Quiet, `bad` (the target of `k` is not served at `v`), `hE` (`lostEpochs J N + 1` epochs) | PROVED: contradiction |
| `FitLooseAllSunk.ends_own` | Open, Bounds, Team, `own` (`k` is in the half of `l` at `v`), `all` (Sunk at every time from `t` to `T`, and `k` does not call at `v` or is more than `1/4` under its row), `hE` (`lostEpochs J N` epochs) | PROVED: contradiction |
| `FitLooseAllSunk.next` | Sunk, Open, Eight, Team, In time, Quiet, `sunk` (if `k` looks, its new target is under its row) | PROVED: Sunk after one event |
| `FitLooseAllSunk.lead_next` | Sunk, Open, In time | PROVED: `FitLooseAllLead` for `l'` after one event |
| `FitLooseAllSunk.still` | Sunk, Open, Eight, Team, In time, Quiet, `hl`, `hj` (`j` in `G` looks) | PROVED: `j` stays |
| `FitLooseAllSunk.look` | Sunk, Open, Eight, In time, `hl`, `hf` (the follower `f` looks) | PROVED: it stays, goes down to its row at most, or both leaders are home and it goes towards a row for `X` |
| `FitLooseAllSunk.dive` | as `.look`, and `y1`, `y2` (`y` is its row or up to `1/4` less), `low` (`f` is under `y`) | PROVED: its new target is under `y`, or both leaders are home and it reads its colour |
| `FitLooseAllSunk.foll` | Sunk, Open, Eight, Team, In time, Mute, `hl`, `hf` (the follower `f` looks), `fit` (its height is allowed) | PROVED: so is its new target |
| `FitLooseAllSunk.late_next` | Sunk, Open, Eight, Team, In time, `hi` (`i` is a follower), `h : FitLooseSeenLate`, `no` (if both leaders are home, `i` is not at an allowed height) | PROVED: `FitLooseSeenLate` after one event |
| `FitLooseAllSunk.sight` | Sunk, Duo, `hp` (`p` is a leader), `hS` (it has a good view) | PROVED: the team is on its columns, both leaders are on their base columns, the view is a final phase for `X` |
| `FitLooseAllSunk.seen` | as `.sight`, and `hf` (`f` is a follower), `off` (it is not on its row) | PROVED: `f` is within `1/4` of its row, towards the leader's side or at an allowed height |
| `FitLooseAllSunk.no_home` | Sunk | PROVED: no homecoming is seen |
| `FitLooseAllSunk.no_serve` | Sunk, Duo, `tm` (the team at `t`), `hp` (`p` is a leader), `hc` (the colours are present), `cf` (those of the followers are the true ones) | PROVED: it sees no service |
| `FitLooseAllSunk.symm`; `.rows`; `.ne`; `.leads` | Sunk; for `.ne` also `hj` (`j` is in `G`); for `.leads` also Duo, `hp` (`p` is a leader) | PROVED: Sunk with the leaders exchanged; `G` is on its rows; `j` is not `k`; `FitLooseAllLead` for `p` |
| `fitLooseAll_ray` | Duo, `tm` (the team at `t`), `hp` (`p` is a leader), `hf`, `own` (`f` is a follower of its half), `s0`, `s1`, `s0'`, `s1'` (`s`, `s'` are in `[0, 1]`), `e1`, `e2` (place and target of `p` are at `s` and `s'` on the ray to the signal point of `f`) | PROVED: only quiet points between them, both at `X - 1/3` or higher |
| `fitLooseAll_clear` | none | PROVED: `FitLooseAllClear` in numbers |
| `FitLooseAllClear.near` | `h` (`g` and `j` have different colours), `hy` (`y` is within `1/4` of the row of `g`) | PROVED: `y` is clear |
| `FitLooseAllClear.mix` | `hy`, `hz` (`y`, `z` are clear), `g0`, `g1` (`γ` is in `[0, 1]`) | PROVED: so is the point between them |
| `FitLooseAllClear.between` | `hy` (`y` is clear), `h1`, `h2` (`z` is from the row of `g` to `y`) | PROVED: `z` is clear |
| `FitLooseAllClear.read` | `hy` (`y` is clear), `own` (`y` is within `1/4` of the row read), `hs` (the shift is at most `1/4`), `g0`, `g1` | PROVED: the points on the way from `y` to the shifted row are clear |
| `FitLooseAllClear.hue` | `hy` (`y` is clear for `j`), `h` (`j'` has the colour of `j`) | PROVED: `y` is clear for `j'` |
| `FitLooseAllClear`, `FitLooseAllLead`, `FitLooseAllSunk`, `FitLooseAllWait`, `FitLooseAllDeep`, `FitLooseAllState`, `FitLooseAllLeft`, `FitLooseAllNoose`, `InFitLooseAll`, `HomeFitLooseAll` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.

**Not covered here.**

* **What follows `InFitLooseAll`**, and which of its cases occur at a first last step.  In full they are, all with the fields of `InFitLooseRest`:
  * *case (1), `Ready`, `CanFit` and `FitLooseAllLeft`*: a misread colour, `Crest`, the misreader is `j` itself, two follower colours, `l` at `(b, X)` with its target strictly inside (b) or at rest beside a follower under way (c), **and** one of these:
    * `FitLooseRestHigh` (item 4 of the task): a follower of the half of `l` is above its row for `X` at `t`.  Nothing new here;
    * at the call, one or more and at most `n - 7` old targets, `l` at rest or aiming outwards, `FitLooseOneAll`, and **`FitLooseAllDeep`** (the rest of item 1 of the task): every old target of another colour is deep, with `FitLooseCallShallow` or `FitLooseCallDown` later, as in 8092.  A new service on the row of the common colour, or a homecoming to it, is not excluded there;
    * at the call, **more than `n - 7` old targets** (two or more for `n = 8`; item 2 of the task): as in 8073, with `FitLooseLateMany` at the call or `FitLooseLateHome` later;
    * at the call, **`l` under way inwards** (only case (b); item 3 of the task), with or without old targets of followers: as in 8073, with `FitLooseLateMany` at the call or `FitLooseLateHome` later;
    * *too early* (only case (b)): `l` is at its target strictly inside and `l'` has not arrived.  Nothing new here.
  * *case (2), `Ready` for `l`*: as in `SevenLastHomeInFit.lean`, with `Shallow` or a later state `Fallen`, and two follower colours.  Nothing new here.
  * *no misread colour, `Perch`* with at least three colours and `PerchLeft`.  Nothing new here.
  None of them is shown to end, nor to be impossible, and no run with one of them is given.  No run that reaches the hypotheses of `fitLooseAll_call` is given either.
* `FitLooseAllDeep` is a condition on the state at the call, but `FitLooseAllState` still holds the later states of `FitLooseCallState`, so it depends on the run up to `T`.
* **The target of `l'` outside** (`OutRest`): not treated, and kept in `HomeFitLooseAll` as it is, for every even `n ≥ 8`.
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

namespace SevenLastHomeInFitLooseAll

/-! ## 1. Clear heights -/

section clear

variable {n m : ℕ} {col : Fin n → Fin m} {j g : Fin n} {X y z γ s : ℝ} {p : ℕ}

/-- **The height `y` of `g` is clear beside the row `R` of `j`**: `g` has another colour, it is at most `1/4` above its row for `X`; and it is above its row for the level `R`, if its row for `X` is under `R`,
or more than `1/4` above `R`, if its row for `X` is above `R`. -/
def FitLooseAllClear (col : Fin n → Fin m) (X : ℝ) (j g : Fin n) (y : ℝ) : Prop :=
  col g ≠ col j ∧ y ≤ rowOf col X g + 1 / 4 ∧ (rowOf col X g < rowOf col X j → rowOf col (rowOf col X j) g < y) ∧ (rowOf col X j < rowOf col X g → rowOf col X j + 1 / 4 < y)

/-- The same in numbers. -/
theorem fitLooseAll_clear : FitLooseAllClear col X j g y ↔ y ≤ X - rk (palette col) (col g) - 1 / 4 ∧
    (((rk (palette col) (col j) : ℝ) + 1 ≤ rk (palette col) (col g) ∧ X - rk (palette col) (col j) - rk (palette col) (col g) - 1 < y) ∨
      ((rk (palette col) (col g) : ℝ) + 1 ≤ rk (palette col) (col j) ∧ X - rk (palette col) (col j) - 1 / 4 < y)) := by
  unfold FitLooseAllClear rowOf row
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨by linarith, ?_⟩
    have hr : rk (palette col) (col g) ≠ rk (palette col) (col j) := fun h => h1 (rk_eq_of_mem (mem_palette _ _) (mem_palette _ _) h)
    rcases Nat.lt_or_gt_of_ne hr with h | h
    · have h : (rk (palette col) (col g) : ℝ) + 1 ≤ rk (palette col) (col j) := by exact_mod_cast h
      exact .inr ⟨h, by linarith [h4 (by linarith)]⟩
    · have h : (rk (palette col) (col j) : ℝ) + 1 ≤ rk (palette col) (col g) := by exact_mod_cast h
      exact .inl ⟨h, by linarith [h3 (by linarith)]⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun h => ?_, by linarith, fun h => ?_, fun h => ?_⟩
    · rw [h] at h2; rcases h2 with h2 | h2 <;> linarith [h2.1]
    · rcases h2 with h2 | h2 <;> linarith [h2.1, h2.2]
    · rcases h2 with h2 | h2 <;> linarith [h2.1, h2.2]

/-- At most `1/4` off the row is clear. -/
theorem FitLooseAllClear.near (h : col g ≠ col j) (hy : |y - rowOf col X g| ≤ 1 / 4) : FitLooseAllClear col X j g y := by
  obtain ⟨h1, h2⟩ := abs_le.1 hy
  have hr : rk (palette col) (col g) ≠ rk (palette col) (col j) := fun h' => h (rk_eq_of_mem (mem_palette _ _) (mem_palette _ _) h')
  have p1 : (1 : ℝ) ≤ rk (palette col) (col j) := by exact_mod_cast rk_pos (mem_palette col j)
  unfold rowOf row at h1 h2
  refine fitLooseAll_clear.2 ⟨by linarith, ?_⟩
  rcases Nat.lt_or_gt_of_ne hr with h | h
  · have h : (rk (palette col) (col g) : ℝ) + 1 ≤ rk (palette col) (col j) := by exact_mod_cast h
    exact .inr ⟨h, by linarith⟩
  · have h : (rk (palette col) (col j) : ℝ) + 1 ≤ rk (palette col) (col g) := by exact_mod_cast h
    exact .inl ⟨h, by linarith⟩

theorem FitLooseAllClear.mix (hy : FitLooseAllClear col X j g y) (hz : FitLooseAllClear col X j g z) (g0 : 0 ≤ γ) (g1 : γ ≤ 1) : FitLooseAllClear col X j g (y + γ * (z - y)) := by
  rw [fitLooseAll_clear] at hy hz ⊢
  obtain ⟨h1, h2⟩ := hy
  obtain ⟨h3, h4⟩ := hz
  have lo : ∀ {A}, A < y → A < z → A < y + γ * (z - y) := fun {A} a1 a2 => by
    rcases g0.eq_or_lt with rfl | g0
    · linarith
    · nlinarith [mul_pos g0 (sub_pos.2 a2), mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 a1.le)]
  refine ⟨by nlinarith [mul_nonneg g0 (sub_nonneg.2 h3), mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 h1)], ?_⟩
  rcases h2 with h2 | h2 <;> rcases h4 with h4 | h4
  · exact .inl ⟨h2.1, lo h2.2 h4.2⟩
  · linarith [h2.1, h4.1]
  · linarith [h2.1, h4.1]
  · exact .inr ⟨h2.1, lo h2.2 h4.2⟩

/-- Between the row and a clear height all is clear. -/
theorem FitLooseAllClear.between (hy : FitLooseAllClear col X j g y) (h1 : rowOf col X g ≤ z) (h2 : z ≤ y) : FitLooseAllClear col X j g z := by
  have h := fitLooseAll_clear.1 (FitLooseAllClear.near (X := X) (y := rowOf col X g) hy.1 (by rw [sub_self, abs_zero]; norm_num))
  rw [fitLooseAll_clear] at hy ⊢
  exact ⟨h2.trans hy.1, h.2.imp (fun h => ⟨h.1, h.2.trans_le h1⟩) fun h => ⟨h.1, h.2.trans_le h1⟩⟩

/-- **A reader of `X` that is clear gets a clear target**, whatever colour it takes for its own. -/
theorem FitLooseAllClear.read (hy : FitLooseAllClear col X j g y) (own : |y - row X p| ≤ 1 / 4) (hs : |s| ≤ 1 / 4) (g0 : 0 ≤ γ) (g1 : γ ≤ 1) : FitLooseAllClear col X j g (y + γ * (row X p + s - y)) := by
  refine hy.mix ?_ g0 g1
  rw [fitLooseAll_clear] at hy ⊢
  obtain ⟨h1, h2⟩ := hy
  obtain ⟨o1, o2⟩ := abs_le.1 own
  obtain ⟨s1, s2⟩ := abs_le.1 hs
  unfold row at o1 o2 ⊢
  have a1 : rk (palette col) (col g) ≤ p := by
    have : (rk (palette col) (col g) : ℝ) < p + 1 := by linarith
    have : rk (palette col) (col g) < p + 1 := by exact_mod_cast this
    omega
  have a1 : (rk (palette col) (col g) : ℝ) ≤ p := by exact_mod_cast a1
  refine ⟨by linarith, h2.imp (fun h => ⟨h.1, ?_⟩) fun h => ⟨h.1, ?_⟩⟩
  · have : (p : ℝ) < rk (palette col) (col j) + rk (palette col) (col g) + 1 := by linarith [h.2]
    have : p < rk (palette col) (col j) + rk (palette col) (col g) + 1 := by exact_mod_cast this
    have : (p : ℝ) ≤ rk (palette col) (col j) + rk (palette col) (col g) := by exact_mod_cast Nat.lt_succ_iff.1 this
    linarith
  · have : (p : ℝ) < rk (palette col) (col j) := by linarith [h.2]
    have : p < rk (palette col) (col j) := by exact_mod_cast this
    have : (p : ℝ) + 1 ≤ rk (palette col) (col j) := by exact_mod_cast this
    linarith

end clear

/-! ## 2. A follower is under its row, and an old target of another colour is clear -/

section state

open SevenSpan (plc tgt)
open SevenOver (HomeX)
open SevenMixed (Duo Snd)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of)
open SevenLastBadInside (Shown)
open SevenLastManyEight (mix_lt)
open SevenReturns (offs_mix)
open SevenRowGroups (offs_base ne_zero Calm calm_out sig_point)
open SevenSeenInside (seenBy)
open SevenLastFalls (Views)
open SevenHaltSix (Fit Rim haltEpochs)
open SevenLastPending (Present)
open SevenLastHomeInStray (le_next ge_next)
open SevenLastHomeInCrestEight (lostEpochs)
open SevenLastHomeInFitLooseCall (fitLooseCall_serve fitLooseCall_final fitLooseCall_side)
open SevenLastHomeInFitLooseFalse
open SevenLastHomeInFitLooseSeen

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' H X β y : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' k j p i g f : Fin w.1.n} {t v T N J : ℕ} {G : Finset (Fin w.1.n)}

/-- **The leader `p` of the base `b` gives no wrong signal**: if it is not strictly inside it does not aim inwards (`FitLooseSeenOut`); if it is strictly inside, its whole way has only quiet points for `X`
(`SevenRowGroups.Calm`: none is a wrong signal point), at `X - 1/3` or higher. -/
def FitLooseAllLead (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b X : ℝ) (p : Fin w.1.n) (t : ℕ) : Prop :=
  FitLooseSeenOut r α c b p t ∧ (offs b (plc r α c t p).1 < 0 → Calm e w.1.col b X (plc r α c t p) (tgt r α c t p) ∧ X - 1 / 3 ≤ (plc r α c t p).2 ∧ X - 1 / 3 ≤ (tgt r α c t p).2)

/-- **The follower `k` is under its row for `X` with its target**; three or more followers in `G` rest exactly on theirs; the place and the target of `g`, `k` itself or another follower, are clear beside the row of a member of `G`;
and no leader gives a wrong signal. -/
structure FitLooseAllSunk (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' X : ℝ) (l l' k : Fin w.1.n) (G : Finset (Fin w.1.n)) (g : Fin w.1.n) (t : ℕ) : Prop where
  inn : Inner w.1.n (plc r α c t k).1
  low : (plc r α c t k).2 < rowOf w.1.col X k ∧ (tgt r α c t k).2 < rowOf w.1.col X k
  rest : ∀ j ∈ G, Inner w.1.n (plc r α c t j).1 ∧ (plc r α c t j).2 = rowOf w.1.col X j ∧ tgt r α c t j = plc r α c t j
  card : 3 ≤ G.card
  gin : Inner w.1.n (plc r α c t g).1
  clear : ∃ j ∈ G, FitLooseAllClear w.1.col X j g (plc r α c t g).2 ∧ FitLooseAllClear w.1.col X j g (tgt r α c t g).2
  lead : FitLooseAllLead r α c e b X l t
  lead' : FitLooseAllLead r α c e b' X l' t

namespace FitLooseAllSunk

theorem symm (S : FitLooseAllSunk r α c e b b' X l l' k G g t) : FitLooseAllSunk r α c e b' b X l' l k G g t := ⟨S.inn, S.low, S.rest, S.card, S.gin, S.clear, S.lead', S.lead⟩

theorem ne (S : FitLooseAllSunk r α c e b b' X l l' k G g t) (hj : j ∈ G) : k ≠ j := fun h => by
  subst h
  exact S.low.1.ne (S.rest k hj).2.1

theorem rows (S : FitLooseAllSunk r α c e b b' X l l' k G g t) : ∀ j ∈ G, Foll w.1.n (plc r α c t j).1 ∧ (plc r α c t j).2 = rowOf w.1.col X j := fun j hj => ⟨(S.rest j hj).1.foll, (S.rest j hj).2.1⟩

/-- `FitLooseAllLead` for any leader. -/
theorem leads (S : FitLooseAllSunk r α c e b b' X l l' k G g t) (D : Duo r α c e b b' l l') (hp : Leads (plc r α c t) β p) : FitLooseAllLead r α c e β X p t := by
  rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [S.lead, S.lead']

/-- There is no home line: `g` is not on the row of `j`. -/
theorem no_home (S : FitLooseAllSunk r α c e b b' X l l' k G g t) : ¬ ∃ H, HomeX (plc r α c t) H := by
  rintro ⟨H, h, -⟩
  obtain ⟨j, hj, h1, -⟩ := S.clear
  obtain ⟨u1, u2, -⟩ := S.rest j hj
  rw [h j u1] at u2
  rw [h g S.gin, u2, fitLooseAll_clear] at h1
  unfold rowOf row at h1
  rcases h1 with ⟨h1, h2 | h2⟩ <;> linarith [h2.1, h2.2]

/-- **No leader sees a service.** -/
theorem no_serve (S : FitLooseAllSunk r α c e b b' X l l' k G g t) (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) (hp : Leads (plc r α c t) β p) {c' : Fin w.1.n → Fin w.1.m} {h Ξ : ℝ}
    (hc : ∀ j, c' j ∈ palette w.1.col) (cf : ∀ f, Foll w.1.n (plc r α c t f).1 → c' f = w.1.col f) : ¬ InService w.1.n (palette w.1.col) (Shown (plc r α c t) c' h) Ξ := fun hS => by
  have np : ∀ {f}, Foll w.1.n (plc r α c t f).1 → p ≠ f := fun hf h => by subst h; exact tm.not_foll hp hf
  obtain ⟨u₁, hu₁, u₂, hu₂, u₃, hu₃, n1, n2, n3⟩ := Finset.two_lt_card.1 (show 2 < G.card from S.card)
  have r1 := S.rows u₁ hu₁
  have r2 := S.rows u₂ hu₂
  have r3 := S.rows u₃ hu₃
  have notin : ∀ {β P}, Leads (plc r α c t) β P → ¬ offs β (plc r α c t P).1 < 0 := fun hP neg =>
    fitLooseCall_serve (l₀ := l) tm D.even (D.lead t).1 (D.lead' t).1 D.ne hP ((S.leads D hP).2 neg).2.1 hc (fun f _ hf => cf f hf) S.inn.foll (np S.inn.foll) S.low.1 r1.1 r2.1 n1 (np r1.1) (np r2.1) r1.2 r2.2
      (.inr ⟨u₃, ⟨n2, n3, np r3.1⟩, r3⟩) hS
  have good : ∀ f, Foll w.1.n (plc r α c t f).1 → (plc r α c t f).2 = Ξ + h ∨ (plc r α c t f).2 = Ξ + h - ((rk (palette w.1.col) (w.1.col f) : ℝ) + 1 / 2) := fun f hf => by
    rw [← cf f hf]
    rcases hS.2.1 _ (Shown.mem f) hf with (h3 | h3) | ⟨β, hβ, hown, -, l₁, hl₁, hw, hpt⟩
    · have h3 : (plc r α c t f).2 - h = Ξ := h3
      exact .inl (by linarith)
    · have h3 : (plc r α c t f).2 - h = Ξ - ((rk (palette w.1.col) (c' f) : ℝ) + 1 / 2) := h3
      exact .inr (by linarith)
    · exfalso
      obtain ⟨P, rfl⟩ := Shown.ex hl₁
      have h4 : offs β (sigOf w.1.n (palette w.1.col) β Ξ (((plc r α c t f).1, (plc r α c t f).2 - h), c' f)).1 < 0 := (sig_point tm.n5 D.even hβ (tm.onCol hf) hown hf (rk_pos (hc f)) (rk_le _ _)).1
      have hpt : ((plc r α c t P).1, (plc r α c t P).2 - h) = sigOf w.1.n (palette w.1.col) β Ξ (((plc r α c t f).1, (plc r α c t f).2 - h), c' f) := hpt
      rw [← hpt] at h4
      exact notin ⟨hβ, hw⟩ h4
  obtain ⟨j, hj, h1, -⟩ := S.clear
  obtain ⟨j1, j2⟩ := S.rows j hj
  have p0 : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col k) := by exact_mod_cast rk_pos (mem_palette w.1.col k)
  have p1 : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col j) := by exact_mod_cast rk_pos (mem_palette w.1.col j)
  have ek := good k S.inn.foll
  have ej := good j j1
  have eg := good g S.gin.foll
  have low := S.low.1
  rw [j2] at ej
  rw [fitLooseAll_clear] at h1
  unfold rowOf row at low ej
  obtain ⟨h1, h2⟩ := h1
  have lev : Ξ + h = X - (rk (palette w.1.col) (w.1.col j) + 1 / 2) := by
    rcases ej with h3 | h3
    · exact h3.symm
    · exfalso; rcases ek with h4 | h4 <;> linarith
  rw [lev] at eg
  rcases eg with h3 | h3 <;> rcases h2 with h2 | h2 <;> linarith [h2.1, h2.2]

/-- **A good view of a leader `p`** is that of a final phase for `X`, with both leaders on their base columns. -/
theorem sight (S : FitLooseAllSunk r α c e b b' X l l' k G g t) (D : Duo r α c e b b' l l') (hp : Leads (plc r α c t) β p) (hS : Snd w.1.col (plc r α c t) p) :
    Team (plc r α c t) w.1.col e ∧ (∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) ∧ ∃ a ∈ palette w.1.col, InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) X := by
  have inn := SevenLastHomeOld.in_of_snd D hS
  have tm : Team (plc r α c t) w.1.col e := SevenLastMono.team_in D inn.1 inn.2
  have fl : ∀ {f}, Foll w.1.n (plc r α c t f).1 → f ≠ p := fun hf h => by subst h; exact tm.not_foll hp hf
  obtain ⟨a, ha, -, Ξ, h1⟩ := hS
  have e1 : Shown (plc r α c t) (fun j => if j = p then a else w.1.col j) 0 = seenBy w.1.col (plc r α c t) p a := by
    unfold Shown; simp only [sub_zero]
  have hc : ∀ j, (fun j => if j = p then a else w.1.col j) j ∈ palette w.1.col := fun j => by
    show (if j = p then a else w.1.col j) ∈ _
    split_ifs
    · exact ha
    · exact mem_palette _ j
  have cf : ∀ f, Foll w.1.n (plc r α c t f).1 → (fun j => if j = p then a else w.1.col j) f = w.1.col f := fun f hf => ite_eq_right (fl hf)
  have h1 : InService w.1.n (palette w.1.col) (Shown (plc r α c t) (fun j => if j = p then a else w.1.col j) 0) Ξ ∨ InFinal w.1.n (palette w.1.col) (Shown (plc r α c t) (fun j => if j = p then a else w.1.col j) 0) Ξ := by
    rw [e1]; exact h1
  rcases h1 with h1 | h1
  · exact absurd h1 (S.no_serve D tm hp hc cf)
  obtain ⟨u₁, hu₁, u₂, hu₂, u₃, hu₃, n1, n2, n3⟩ := Finset.two_lt_card.1 (show 2 < G.card from S.card)
  have hh := (fitLooseCall_final tm D.even (D.lead t).1 (D.lead' t).1 D.ne S.inn.foll (fl S.inn.foll).symm S.low.1 (S.rows u₁ hu₁).1 (S.rows u₂ hu₂).1 n1 (fl (S.rows u₁ hu₁).1).symm (fl (S.rows u₂ hu₂).1).symm
    (S.rows u₁ hu₁).2 (S.rows u₂ hu₂).2 (fun f _ hf => cf f hf) h1).1.2
  have gp : ∀ {u}, u ∈ G → gap w.1.col (plc r α c t) (Ξ + 0) u = X - Ξ := fun hu => by unfold gap; rw [(S.rows _ hu).2]; unfold rowOf row; ring
  obtain rfl : Ξ = X := by
    by_contra hne
    have L0 : X - Ξ ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
    have mem : ∀ {u}, u = u₁ ∨ u = u₂ ∨ u = u₃ → u ∈ G := by rintro u (rfl | rfl | rfl) <;> assumption
    refine fitLooseFalse_level (κ := fun j => if j = p then a else w.1.col j) (L := X - Ξ) tm D.even (D.lead t).1 (D.lead' t).1 D.ne n1 n2 n3 fun u hu => ⟨(S.rows u (mem hu)).1, ?_⟩
    obtain ⟨-, -, ⟨β, P, h2, h3, h4, h5⟩, -⟩ := SevenLastHomeInTop.calls_of cf h1 (S.rows u (mem hu)).1 (by rw [gp (mem hu)]; exact L0)
    rw [gp (mem hu)] at h5
    exact ⟨β, P, h2, h3, h5, fun v hv => h4 v (S.rows v (mem hv)).1⟩
  exact ⟨tm, hh, a, ha, by rw [← e1]; exact h1⟩

/-- **Who is seen off its row in a good view of `p`** is at most `1/4` off, and it calls `p` or, as a true caller, the other leader. -/
theorem seen (S : FitLooseAllSunk r α c e b b' X l l' k G g t) (D : Duo r α c e b b' l l') (hp : Leads (plc r α c t) β p) (hS : Snd w.1.col (plc r α c t) p) (hf : Inner w.1.n (plc r α c t f).1) (off : gap w.1.col (plc r α c t) X f ≠ 0) :
    |gap w.1.col (plc r α c t) X f| ≤ 1 / 4 ∧ (Towards (plc r α c t) β f (gap w.1.col (plc r α c t) X f) ∨ Fit w.1.col (plc r α c t) f (gap w.1.col (plc r α c t) X f)) := by
  obtain ⟨tm, -, a, ha, hI⟩ := S.sight D hp hS
  have e1 : Shown (plc r α c t) (fun j => if j = p then a else w.1.col j) 0 = seenBy w.1.col (plc r α c t) p a := by
    unfold Shown; simp only [sub_zero]
  have cf : ∀ f, Foll w.1.n (plc r α c t f).1 → (fun j => if j = p then a else w.1.col j) f = w.1.col f := fun f hf => ite_eq_right fun h => by subst h; exact tm.not_foll hp hf
  obtain ⟨h2, -, ⟨β₁, p₁, hp₁, cp, cl, tp⟩, -⟩ := SevenLastHomeInTop.calls_of cf (by rw [e1]; exact hI) hf.foll (by rw [add_zero]; exact off)
  rw [add_zero] at h2 tp
  refine ⟨h2, ?_⟩
  by_cases pp : p₁ = p
  · subst pp
    obtain rfl := tm.lead_base hp₁ hp
    exact .inl tp
  · have cp : w.1.col p₁ = w.1.col f := (ite_eq_right pp).symm.trans cp
    exact .inr ⟨h2, fun _ => ⟨β₁, p₁, hp₁, ⟨hf.foll, cp.symm, fun f' hf' hc => cl f' hf' (hc.trans cp)⟩, tp⟩⟩

/-- **A look of any follower `f`**: it stays; or it goes towards its true row from above; or both leaders are on their base columns and it reads `X`. -/
theorem look (S : FitLooseAllSunk r α c e b b' X l l' k G g t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (ht : t ≤ T) (hl : r.Looks t f) (hf : Inner w.1.n (plc r α c t f).1) :
    tgt r α c (t + 1) f = plc r α c t f ∨ (rowOf w.1.col X f ≤ (tgt r α c (t + 1) f).2 ∧ (tgt r α c (t + 1) f).2 ≤ (plc r α c t f).2) ∨
      (FitLooseSeenHome r α c b b' l l' t ∧ ∃ a, Views w.1.col (plc r α c t) f a X ∧ (|gap w.1.col (plc r α c t) X f| ≤ 1 / 4 → a = w.1.col f) ∧
      ∃ γ s : ℝ, 0 ≤ γ ∧ γ ≤ 1 ∧ (tgt r α c (t + 1) f).2 = (plc r α c t f).2 + γ * (row X (rk (palette w.1.col) a) + s - (plc r α c t f).2) ∧
        ((s = -(1 / 4) ∧ ∃ β p, Leads (plc r α c t) β p ∧ w.1.col p = a ∧ Own β (plc r α c t f).1 ∧ SevenLastDown.Closest (plc r α c t) w.1.col a f β) ∨
          (s = 1 / 4 ∧ ∃ β p, Leads (plc r α c t) β p ∧ w.1.col p = a ∧ ¬ Own β (plc r α c t f).1 ∧ SevenLastDown.Closest (plc r α c t) w.1.col a f β) ∨ s = 0)) := by
  have D := O.duo
  obtain ⟨-, -, hT⟩ := D.look hl
  by_cases hz : tgt r α c (t + 1) f = plc r α c t f
  · exact .inl hz
  right
  have out : ¬ ∃ β p, Leads (plc r α c t) β p ∧ 0 < offs β (plc r α c t p).1 := fun ⟨β, p, hp, h⟩ => hz (SevenLastInsideOld.out_still O ht hf hT hp h)
  have tm := FitLooseFalseHeld.team D out
  have hc := Finset.pred_card_le_card_erase (s := G) (a := f)
  have h3 := S.card
  obtain ⟨u, hu, u', hu', uv⟩ := Finset.one_lt_card.1 (show 1 < (G.erase f).card by omega)
  obtain ⟨u1, u2⟩ := S.rows u (Finset.mem_of_mem_erase hu)
  obtain ⟨v1, v2⟩ := S.rows u' (Finset.mem_of_mem_erase hu')
  by_cases hh : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β
  swap
  · left
    push Not at hh
    obtain ⟨β, L, Ξ, κ, R, z1, z2⟩ := SevenLateSignals.gate_both tm (by omega) D.even (O.no_wait ht) S.no_home hf.foll hT hz hh
    obtain ⟨s1, s2, -, -⟩ := sig_point (Ξ := Ξ) D.n5 D.even R.lead.1 (tm.onCol hf.foll) R.own hf.foll R.k1 R.k2
    have pt := R.point
    rw [← pt] at s1 s2
    obtain ⟨-, q⟩ := S.leads D R.lead
    obtain ⟨q1, q2, -⟩ := q s1
    -- the level is `X`
    have lev : ∀ {j}, (plc r α c t j).2 = rowOf w.1.col X j → ((plc r α c t j).2 = Ξ ∨ (plc r α c t j).2 = rowOf w.1.col Ξ j) → Ξ = X := fun {j} e1 h => by
      rcases h with h | h
      · have := rowOf_le w.1.col X j
        linarith
      · rw [e1] at h; unfold rowOf row at h; linarith
    obtain rfl : Ξ = X := by
      rcases R.other u u1 (Finset.ne_of_mem_erase hu) with h | ⟨-, -, β₁, P₁, a1, a2, a3, a4⟩
      · exact lev u2 h
      rcases R.other u' v1 (Finset.ne_of_mem_erase hu') with h | ⟨-, -, β₂, P₂, c1, c2, c3, c4⟩
      · exact lev v2 h
      exfalso
      have bb : β₁ = β₂ := by
        rcases D.third R.lead with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rcases D.third a1 with ⟨h2, -⟩ | ⟨h2, -⟩ <;> rcases D.third c1 with ⟨h3, -⟩ | ⟨h3, -⟩ <;> first
          | exact h2.trans h3.symm
          | exact absurd (h2.trans h1.symm) a3
          | exact absurd (h3.trans h1.symm) c3
      subst bb
      obtain rfl := tm.lead_one a1 c1
      exact uv (tm.signal_inj (Ξ := Ξ) a1.1 u1 a2 v1 c2 zero_le_one le_rfl (by rw [← c4, a4]; unfold onWay; ext <;> simp)).2
    have ef : (plc r α c t f).1 = SevenRowGroups.colOf e f := Settle.inner_at D.n5 (D.cells t) hf
    have k0 := SevenRowGroups.Quiet.right D.n5 D.even R.lead.1 ((SevenRowGroups.fol_iff D.n5 (D.cells t)).2 hf) (by rw [← ef]; exact R.own) R.k1 R.k2 (by rw [← ef, ← pt]; exact q1.start)
    subst k0
    exact ⟨z1, z2⟩
  right
  rcases SevenLastDown.look_why tm D.even hf.foll hT hh with h | ⟨a, Ξ, V, γ, s, g0, g1, ez, hs⟩
  · exact absurd h hz
  have aj : |gap w.1.col (plc r α c t) X f| ≤ 1 / 4 → a = w.1.col f := fun near => by
    obtain ⟨n1, n2⟩ := abs_le.1 near
    obtain ⟨m1, m2⟩ := abs_le.1 (V.others u (Finset.ne_of_mem_erase hu) u1).1
    obtain ⟨o1, o2⟩ := abs_le.1 V.own.1
    unfold gap at m1 m2 n1 n2
    rw [u2] at m1 m2
    unfold rowOf row at m1 m2 n1 n2
    unfold row at o1 o2
    exact rk_eq_of_mem V.mem (mem_palette _ f) (fitLooseFalse_rank (by linarith) (by linarith))
  obtain rfl := fitLooseFalse_views tm D.even (D.lead t).1 (D.lead' t).1 D.ne V S.card S.rows fun h => aj (by unfold gap; rw [(S.rows f h).2, sub_self, abs_zero]; norm_num)
  refine ⟨⟨hh b l (D.lead t), hh b' l' (D.lead' t)⟩, a, V, aj, γ, s, g0, g1, ez, ?_⟩
  rcases hs with ⟨h, ⟨β, p, h1, h2, h3, -, h4⟩, -⟩ | ⟨h, h1⟩ | ⟨h, -⟩
  · exact .inl ⟨h, β, p, h1, h2, h3, h4⟩
  · exact .inr (.inl ⟨h, h1⟩)
  · exact .inr (.inr h)

/-- **A follower under `y`**, its row or up to `1/4` less, that looks gets a target under `y`; or both leaders are on their base columns and it reads `X` with its true colour. -/
theorem dive (S : FitLooseAllSunk r α c e b b' X l l' k G g t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (ht : t ≤ T) (hl : r.Looks t f) (hf : Inner w.1.n (plc r α c t f).1)
    (y1 : rowOf w.1.col X f - 1 / 4 ≤ y) (y2 : y ≤ rowOf w.1.col X f) (low : (plc r α c t f).2 < y) :
    (tgt r α c (t + 1) f).2 < y ∨ (FitLooseSeenHome r α c b b' l l' t ∧ Views w.1.col (plc r α c t) f (w.1.col f) X) := by
  rcases S.look O n8 ht hl hf with h | ⟨h1, h2⟩ | ⟨hh, a, V, -, γ, s, g0, g1, ez, hs⟩
  · rw [h]; exact .inl low
  · exfalso; linarith
  by_cases ha : a = w.1.col f
  · subst ha; exact .inr ⟨hh, V⟩
  left
  have own := abs_le.1 V.own.1
  have s4 : s ≤ 1 / 4 := by rcases hs with ⟨h, -⟩ | ⟨h, -⟩ | h <;> linarith
  have hr : rk (palette w.1.col) a ≠ rk (palette w.1.col) (w.1.col f) := fun h => ha (rk_eq_of_mem V.mem (mem_palette _ _) h)
  unfold rowOf at y1 y2
  unfold row at y1 y2 own ez
  rcases Nat.lt_or_gt_of_ne hr with h | h
  · have h : (rk (palette w.1.col) a : ℝ) + 1 ≤ rk (palette w.1.col) (w.1.col f) := by exact_mod_cast h
    linarith [own.1]
  · have h : (rk (palette w.1.col) (w.1.col f) : ℝ) + 1 ≤ rk (palette w.1.col) a := by exact_mod_cast h
    rw [ez]
    exact mix_lt g0 g1 low (by linarith)

/-- `FitLooseAllLead` for `l'` after one event. -/
theorem lead_next (S : FitLooseAllSunk r α c e b b' X l l' k G g t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) : FitLooseAllLead r α c e b' X l' (t + 1) := by
  have D := O.duo
  obtain ⟨⟨h1, h2⟩, h3⟩ := S.lead'
  rcases D.one t l' with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, e0, e1, hT⟩
  · have e3 : offs b' (plc r α c (t + 1) l').1 = (1 - γ) * offs b' (plc r α c t l').1 + γ * offs b' (tgt r α c t l').1 := by
      rw [e1, SevenOver.part_fst, offs_mix D.b0']; ring
    have g2 := sub_nonneg.2 g1
    refine ⟨?_, fun neg => ?_⟩
    · unfold FitLooseSeenOut
      rw [e2, e3]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · by_contra h3
        have h4 := not_le.1 fun h4 => h3 (h1 h4)
        rcases g0.eq_or_lt with rfl | g0
        · linarith
        · nlinarith [mul_pos_of_neg_of_neg (neg_neg_of_pos g0) (not_le.1 h3), mul_nonneg g2 (neg_nonneg.2 h4.le)]
      · by_contra h3
        have h4 := not_lt.1 fun h4 => h3 (h2 h4)
        nlinarith [mul_nonneg g0 (neg_nonneg.2 (not_lt.1 h3)), mul_nonneg g2 (neg_nonneg.2 h4)]
    · have old : offs b' (plc r α c t l').1 < 0 := by
        by_contra h
        have h := not_lt.1 h
        rw [e3] at neg
        nlinarith [mul_nonneg g0 (h1 h), mul_nonneg g2 h]
      obtain ⟨a1, a2, a3⟩ := h3 old
      exact ⟨by rw [e1, e2]; exact a1.move g0 g1, ge_next D a2 a3, by rw [e2]; exact a3⟩
  · obtain ⟨u, hu⟩ := Finset.card_pos.1 (lt_of_lt_of_le (by norm_num) S.card)
    obtain ⟨u1, u2⟩ := S.rows u hu
    unfold FitLooseAllLead FitLooseSeenOut
    rw [e1]
    by_cases hS : Snd w.1.col (plc r α c t) l'
    · obtain ⟨tm, hh, a, ha, hI⟩ := S.sight D (D.lead' t) hS
      have z : offs b' (plc r α c t l').1 = 0 := by rw [hh b' l' (D.lead' t), offs_base D.b0']
      rw [(SevenHaltSix.final_look tm D.even (D.lead' t) hh hT (O.no_wait ht) ha hI ⟨u, u1, by unfold gap; rw [u2, sub_self]⟩).1, z, offs_base D.b0']
      exact ⟨⟨id, id⟩, fun h => absurd h (lt_irrefl _)⟩
    · have m := (D.bad_mono hl ⟨S.no_home, hS⟩).1
      refine ⟨⟨fun h => (le_min (by norm_num) h).trans m, fun h => (lt_min (by norm_num) h).trans_le m⟩, fun neg => ?_⟩
      obtain ⟨a1, a2, -⟩ := h3 neg
      obtain ⟨W, ⟨-, hW⟩, h⟩ := SevenLooseHalves.break_in D.n5 (D.lead' t) D.b0' hT (by linarith) S.no_home (O.no_wait ht) hS
      have h4 := hW u (S.rest u hu).1
      have h5 := rowOf_le w.1.col X u
      have h6 : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
      have lev : (tgt r α c (t + 1) l').2 = (plc r α c t l').2 := by
        rcases h with h | ⟨h, -⟩ | ⟨-, -, h⟩
        · exfalso; linarith
        · exact h
        · exfalso; linarith
      exact ⟨calm_out D.b0' a1.start m fun _ => .inl lev, a2, by rw [lev]; exact a2⟩

/-- **A member of `G` that looks stays**, if `G` is mute or `k` does not call the leader of its half. -/
theorem still (S : FitLooseAllSunk r α c e b b' X l l' k G g t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (tm₀ : Team (plc r α c v) w.1.col e) (ht : t ≤ T)
    (hG : (∀ j ∈ G, ∀ β p, Leads (plc r α c v) β p → ¬ Caller w.1.col (plc r α c v) β p j) ∨ ¬ FitLooseSeenDue r α c k v) (hl : r.Looks t j) (hj : j ∈ G) : tgt r α c (t + 1) j = plc r α c t j := by
  have D := O.duo
  obtain ⟨h1, h2, -⟩ := S.rest j hj
  have fst : (tgt r α c (t + 1) j).1 = (plc r α c t j).1 := by rw [SevenLastInsideOld.tgt_fst D (D.inner (t + 1) h1), D.column (t + 1) h1]
  rcases S.look O n8 ht hl h1 with h | ⟨h3, h4⟩ | ⟨hh, a, V, ha, γ, s, g0, g1, ez, hs⟩
  · exact h
  · exact Prod.ext fst (by linarith)
  obtain rfl := ha (by unfold gap; rw [h2, sub_self, abs_zero]; norm_num)
  have tm := hh.team D
  rcases hG with hG | hG
  swap
  · exfalso
    obtain ⟨β, p, a1, a2, a3⟩ := (fitLooseSeen_fit V (S.ne hj) S.inn.foll).2 (sub_neg.2 S.low.1).ne
    exact hG ⟨β, p, (tm.same_lead tm₀).2 a1, tm.same_caller tm₀ a2, by rw [D.column v S.inn]; exact a3.elim And.right fun h => absurd h.1 (sub_neg.2 S.low.1).not_gt⟩
  have call : ∀ β p, Leads (plc r α c t) β p → w.1.col p = w.1.col j → SevenLastDown.Closest (plc r α c t) w.1.col (w.1.col j) j β → False := fun β p hp cp hC =>
    hG j hj β p ((tm.same_lead tm₀).2 hp) (tm.same_caller tm₀ ⟨h1.foll, cp.symm, fun f hf hc => by
      by_cases fj : f = j
      · rw [fj]
      · exact hC f fj hf (hc.trans cp)⟩)
  have s0 : s = 0 := by
    rcases hs with ⟨-, β, p, a1, a2, -, a4⟩ | ⟨-, β, p, a1, a2, -, a4⟩ | h
    · exact (call β p a1 a2 a4).elim
    · exact (call β p a1 a2 a4).elim
    · exact h
  refine Prod.ext fst ?_
  rw [ez, s0, h2]; unfold rowOf; ring

/-- **One event keeps the state, whatever is seen**, if a look of `k` leaves it under its row. -/
theorem next (S : FitLooseAllSunk r α c e b b' X l l' k G g t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (tm₀ : Team (plc r α c v) w.1.col e) (ht : t ≤ T)
    (hG : (∀ j ∈ G, ∀ β p, Leads (plc r α c v) β p → ¬ Caller w.1.col (plc r α c v) β p j) ∨ ¬ FitLooseSeenDue r α c k v) (sunk : r.Looks t k → (tgt r α c (t + 1) k).2 < rowOf w.1.col X k) :
    FitLooseAllSunk r α c e b b' X l l' k G g (t + 1) := by
  have D := O.duo
  refine ⟨D.inner _ S.inn, ?_, fun j hj => ?_, S.card, D.inner _ S.gin, ?_, S.symm.lead_next O.symm ht, S.lead_next O ht⟩
  · rcases D.one t k with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · refine ⟨?_, by rw [e2]; exact S.low.2⟩
      rw [e1, SevenOver.part_snd]
      exact mix_lt g0 g1 S.low.1 S.low.2
    · exact ⟨by rw [e1]; exact S.low.1, sunk hl⟩
  · obtain ⟨h1, h2, h3⟩ := S.rest j hj
    rcases D.one t j with ⟨γ, -, -, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · have h4 : plc r α c (t + 1) j = plc r α c t j := by rw [e1, h3, mix_self]
      exact ⟨D.inner _ h1, by rw [h4]; exact h2, by rw [e2, h4, h3]⟩
    · exact ⟨D.inner _ h1, by rw [e1]; exact h2, by rw [e1]; exact S.still O n8 tm₀ ht hG hl hj⟩
  · obtain ⟨j, hj, h1, h2⟩ := S.clear
    refine ⟨j, hj, ?_⟩
    rcases D.one t g with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e2, e1, SevenOver.part_snd]
      exact ⟨h1.mix h2 g0 g1, h2⟩
    · rw [e1]
      refine ⟨h1, ?_⟩
      rcases S.look O n8 ht hl S.gin with h | ⟨h3, h4⟩ | ⟨-, a, V, -, γ, s, g0, g1, ez, hs⟩
      · rw [h]; exact h1
      · exact h1.between h3 h4
      · rw [ez]
        exact h1.read V.own.1 (by rcases hs with ⟨h, -⟩ | ⟨h, -⟩ | h <;> rw [h] <;> norm_num [abs_of_pos]) g0 g1

/-- The end, for `k` in the half of `l`: it does not call `l`, or it stays more than `1/4` under its row; then `l'` is blind. -/
theorem ends_own (O : Opn r α c e b b' l l' T) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (tm₀ : Team (plc r α c v) w.1.col e) (own : Own b (plc r α c v k).1) (all : ∀ τ, t ≤ τ → τ ≤ T → FitLooseAllSunk r α c e b b' X l l' k G g τ ∧ (¬ FitLooseSeenDue r α c k v ∨ (plc r α c τ k).2 < rowOf w.1.col X k - 1 / 4))
    (hE : r.EpochsBetween (lostEpochs J N) t T) : False := by
  have D := O.duo
  have S := (all t le_rfl (epochs_le hE)).1
  obtain ⟨u, hu⟩ := Finset.card_pos.1 (lt_of_lt_of_le (by norm_num) S.card)
  refine SevenLastHomeAlone.blind_over (g := u) (v := t) (y := rowOf w.1.col X u) O hH hN hJ (D.inner 0 (S.rest u hu).1) (fun τ h1 h2 => (all τ h1 h2).1.no_home) (fun τ h1 h2 hl hS => ?_) (fun τ h1 h2 => ?_)
    (epochs_fewer hE (by unfold lostEpochs SevenLastAloneAfter.darkEpochs; omega))
  · obtain ⟨S, h⟩ := all τ h1 h2
    have neg : gap w.1.col (plc r α c τ) X k < 0 := sub_neg.2 S.low.1
    obtain ⟨tm, -⟩ := S.sight D (D.lead' τ) hS
    obtain ⟨h3, h4⟩ := S.seen D (D.lead' τ) hS S.inn neg.ne
    rcases h with h | h
    swap
    · have := (abs_le.1 h3).1
      unfold gap at this
      linarith
    rcases h4 with h4 | h4
    · refine D.ne (own_unique (D.lead τ).1 (D.lead' τ).1 (tm.onCol S.inn.foll) ?_ (h4.elim And.right fun h => absurd h.1 neg.not_gt))
      rw [D.column τ (D.inner v S.inn)]; exact own
    · obtain ⟨β, p, a1, a2, a3⟩ := h4.2 neg.ne
      exact h ⟨β, p, (tm.same_lead tm₀).2 a1, tm.same_caller tm₀ a2, by rw [D.column v S.inn]; exact a3.elim And.right fun h => absurd h.1 neg.not_gt⟩
  · obtain ⟨-, h3, h4⟩ := (all τ h1 h2).1.rest u hu
    exact ⟨h3, by rw [h4]; exact h3⟩

/-- **A follower `k` under its row whose target is not allowed ends the start**, whatever is seen: it does not call the leader of its half, or it goes more than `1/4` under its row, and never comes back. -/
theorem bad (S : FitLooseAllSunk r α c e b b' X l l' k G g t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (tm₀ : Team (plc r α c v) w.1.col e)
    (hG : (∀ j ∈ G, ∀ β p, Leads (plc r α c v) β p → ¬ Caller w.1.col (plc r α c v) β p j) ∨ ¬ FitLooseSeenDue r α c k v)
    (bad : ¬ Fit w.1.col (plc r α c v) k ((tgt r α c t k).2 - rowOf w.1.col X k)) (hE : r.EpochsBetween (lostEpochs J N + 1) t T) : False := by
  have D := O.duo
  have hk := S.inn
  have deep : ¬ FitLooseSeenDue r α c k v ∨ (tgt r α c t k).2 < rowOf w.1.col X k - 1 / 4 := by
    by_contra h
    push Not at h
    obtain ⟨⟨β, p, hp, hc, own⟩, h⟩ := h
    have h1 := S.low.2
    exact bad ⟨abs_le.2 ⟨by linarith, by linarith⟩, fun _ => ⟨β, p, hp, hc, .inl ⟨by linarith, own⟩⟩⟩
  have all : ∀ τ, t ≤ τ → τ ≤ T → FitLooseAllSunk r α c e b b' X l l' k G g τ ∧ (¬ FitLooseSeenDue r α c k v ∨ (tgt r α c τ k).2 < rowOf w.1.col X k - 1 / 4) := fun τ hτ => by
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨S, deep⟩
    | succ τ hτ ih =>
      intro h
      obtain ⟨S, h2⟩ := ih (by omega)
      have h3 : r.Looks τ k → (tgt r α c (τ + 1) k).2 < rowOf w.1.col X k ∧ (¬ FitLooseSeenDue r α c k v ∨ (tgt r α c (τ + 1) k).2 < rowOf w.1.col X k - 1 / 4) := fun hl => by
        rcases h2 with h2 | h2
        · refine ⟨(S.dive O n8 (by omega) hl S.inn (by linarith) le_rfl S.low.1).resolve_right fun ⟨hh, V⟩ => h2 ?_, .inl h2⟩
          have neg : (plc r α c τ k).2 - row X (rk (palette w.1.col) (w.1.col k)) < 0 := sub_neg.2 S.low.1
          obtain ⟨β, p, a1, a2, a3, a4⟩ := V.own.2 neg.ne
          have tm := hh.team D
          refine ⟨β, p, (tm.same_lead tm₀).2 a1, tm.same_caller tm₀ ⟨S.inn.foll, a2.symm, fun f hf hc => ?_⟩, by rw [D.column v S.inn]; exact a3.elim And.right fun h => absurd h.1 neg.not_gt⟩
          by_cases fk : f = k
          · rw [fk]
          · exact a4 f fk hf (hc.trans a2)
        · have h1 : (plc r α c τ k).2 < rowOf w.1.col X k - 1 / 4 := by rw [← (D.look hl).1]; exact h2
          have h4 := (S.dive O n8 (by omega) hl S.inn le_rfl (by linarith) h1).resolve_right fun ⟨_, V⟩ => by
            have h2 := (abs_le.1 V.own.1).1
            unfold rowOf at h1
            linarith
          exact ⟨h4.trans (by linarith), .inr h4⟩
      refine ⟨S.next O n8 tm₀ (by omega) hG fun hl => (h3 hl).1, ?_⟩
      rcases D.one τ k with ⟨-, -, -, -, e2⟩ | ⟨hl, -⟩
      · rw [e2]; exact h2
      · exact (h3 hl).2
  rw [add_comm] at hE
  obtain ⟨u, E₁, E₂⟩ := epochs_add 1 hE
  obtain ⟨u', Ep, h0⟩ := E₁
  have h0 : u' ≤ u := h0
  have uT := epochs_le E₂
  obtain ⟨q, q1, q2, -, q4, -⟩ := SevenLooseCut.next_look D Ep k
  have low : ∀ τ, q ≤ τ → τ ≤ T → FitLooseAllSunk r α c e b b' X l l' k G g τ ∧ (¬ FitLooseSeenDue r α c k v ∨ (plc r α c τ k).2 < rowOf w.1.col X k - 1 / 4) := fun τ hτ => by
    induction τ, hτ using Nat.le_induction with
    | base => exact fun h => ⟨(all q q1 h).1, by rw [q4]; exact deep⟩
    | succ τ hτ ih =>
      intro h
      refine ⟨(all (τ + 1) (by omega) h).1, ?_⟩
      rcases (ih (by omega)).2 with h1 | h1
      · exact .inl h1
      rcases (all τ (by omega) (by omega)).2 with h2 | h2
      · exact .inl h2
      right
      rcases D.one τ k with ⟨γ, g0, g1, e1, -⟩ | ⟨-, -, e1, -⟩
      · rw [e1, SevenOver.part_snd]
        exact mix_lt g0 g1 h1 h2
      · rw [e1]; exact h1
  have E₃ := epochs_earlier (show q ≤ u by omega) E₂
  rcases fitLooseCall_side (x := plc r α c v) (D.lead v).1 (D.lead' v).1 D.ne k with h | h
  · exact ends_own O hH hN hJ tm₀ h low E₃
  · exact ends_own O.symm hH.symm hN hJ tm₀ h (fun τ h1 h2 => ⟨(low τ h1 h2).1.symm, (low τ h1 h2).2⟩) E₃

/-- A follower with an allowed height that looks gets an allowed target, if `G` is mute. -/
theorem foll (S : FitLooseAllSunk r α c e b b' X l l' k G g t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (tm₀ : Team (plc r α c v) w.1.col e) (ht : t ≤ T)
    (mute : ∀ j ∈ G, ∀ β p, Leads (plc r α c v) β p → ¬ Caller w.1.col (plc r α c v) β p j) (hl : r.Looks t f) (hf : Inner w.1.n (plc r α c t f).1)
    (fit : Fit w.1.col (plc r α c v) f (gap w.1.col (plc r α c t) X f)) : Fit w.1.col (plc r α c v) f ((tgt r α c (t + 1) f).2 - rowOf w.1.col X f) := by
  have D := O.duo
  rcases S.look O n8 ht hl hf with h | ⟨h1, h2⟩ | ⟨h, -⟩
  · rw [h]; exact fit
  · have h1 : 0 ≤ (tgt r α c (t + 1) f).2 - rowOf w.1.col X f := by linarith
    have h2 : (tgt r α c (t + 1) f).2 - rowOf w.1.col X f ≤ gap w.1.col (plc r α c t) X f := by unfold gap; linarith
    rcases h1.eq_or_lt with h3 | h3
    · rw [← h3]; exact .zero
    · have h4 := h3.trans_le h2
      have := Fit.zero.mix fit (s := ((tgt r α c (t + 1) f).2 - rowOf w.1.col X f) / gap w.1.col (plc r α c t) X f) (by positivity) ((div_le_one h4).2 h2)
      rwa [sub_zero, zero_add, div_mul_cancel₀ _ h4.ne'] at this
  have tm := h.team D
  obtain ⟨u, hu⟩ := Finset.card_pos.1 (show 0 < (G.erase f).card by
    have := Finset.pred_card_le_card_erase (s := G) (a := f)
    have := S.card
    omega)
  have uG := Finset.mem_of_mem_erase hu
  obtain ⟨u1, u2⟩ := S.rows u uG
  exact (SevenHaltSix.fit_look tm D.even hf.foll (D.look hl).2.2 (h.all D) (fit.same tm₀ tm)
    ⟨u, Finset.ne_of_mem_erase hu, u1, by unfold gap; rw [u2, sub_self], fun β p hp hc => mute u uG β p ((tm₀.same_lead tm).1 hp) (tm.same_caller tm₀ hc)⟩).same tm tm₀

/-- One event for the misreader `i`, if its place is not allowed while both leaders are on their base columns. -/
theorem late_next (S : FitLooseAllSunk r α c e b b' X l l' k G g t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (tm₀ : Team (plc r α c v) w.1.col e) (ht : t ≤ T) (hi : Inner w.1.n (plc r α c t i).1)
    (h : FitLooseSeenLate r α c X v i t) (no : FitLooseSeenHome r α c b b' l l' t → ¬ Fit w.1.col (plc r α c v) i (gap w.1.col (plc r α c t) X i)) : FitLooseSeenLate r α c X v i (t + 1) := by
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
  have eg : (tgt r α c t i).2 - rowOf w.1.col X i = gap w.1.col (plc r α c t) X i := by rw [e0]; rfl
  rw [e1]
  rw [FitLooseSeenLate, eg] at h
  rcases S.look O n8 ht hl hi with h1 | ⟨h1, h2⟩ | ⟨hh, a, V, ha, γ, s, g0, g1, ez, hs⟩
  · rw [h1]; exact h
  · exact .inr (.inl ⟨by linarith, by unfold gap; linarith⟩)
  have no := no hh
  have pos : 0 < gap w.1.col (plc r α c t) X i := FitLooseSeenLate.above (by rw [FitLooseSeenLate, eg]; exact h) no
  have tm := hh.team D
  obtain ⟨o1, o2⟩ := abs_le.1 V.own.1
  have g2 := sub_nonneg.2 g1
  by_cases near : |gap w.1.col (plc r α c t) X i| ≤ 1 / 4
  · obtain rfl := ha near
    have ez : (tgt r α c (t + 1) i).2 - rowOf w.1.col X i = gap w.1.col (plc r α c t) X i + γ * (s - gap w.1.col (plc r α c t) X i) := by unfold gap; rw [ez]; unfold rowOf; ring
    rw [ez]
    have cl : ∀ {β p}, Leads (plc r α c t) β p → w.1.col p = w.1.col i → SevenLastDown.Closest (plc r α c t) w.1.col (w.1.col i) i β → Leads (plc r α c v) β p ∧ Caller w.1.col (plc r α c v) β p i := fun hp cp hC =>
      ⟨(tm.same_lead tm₀).2 hp, tm.same_caller tm₀ ⟨hi.foll, cp.symm, fun f hf hc => by
        by_cases fi : f = i
        · rw [fi]
        · exact hC f fi hf (hc.trans cp)⟩⟩
    rcases hs with ⟨rfl, β, p, hp, cp, own, hC⟩ | ⟨rfl, β, p, hp, cp, own, hC⟩ | rfl
    · by_cases h3 : gap w.1.col (plc r α c t) X i + γ * (-(1 / 4) - gap w.1.col (plc r α c t) X i) < 0
      · obtain ⟨c1, c2⟩ := cl hp cp hC
        refine .inl ⟨⟨abs_le.2 ⟨by nlinarith [mul_nonneg g2 pos.le], by linarith⟩, fun _ => ⟨β, p, c1, c2, .inl ⟨h3, by rw [D.column v hi]; exact own⟩⟩⟩, .inr pos.le⟩
      · exact .inr (.inl ⟨not_lt.1 h3, by nlinarith⟩)
    · obtain ⟨c1, c2⟩ := cl hp cp hC
      exact absurd ⟨near, fun _ => ⟨β, p, c1, c2, .inr ⟨pos, by rw [D.column v hi]; exact own⟩⟩⟩ no
    · exact .inr (.inl ⟨by nlinarith [mul_nonneg g2 pos.le], by nlinarith⟩)
  · have far : 1 / 4 < gap w.1.col (plc r α c t) X i := by
      by_contra h5
      exact near (abs_le.2 ⟨by linarith, not_lt.1 h5⟩)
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

end FitLooseAllSunk

/-- **True callers, and old targets that wait**: both leaders are on their base columns and do not aim inwards, every follower is as in `FitLooseSeenFits`, `g` is clear, and followers have the colours of both leaders.  The start ends in time.
The proof follows `fitLooseSeen_calm`, where `g` is within `1/4` of its row and does not wait. -/
theorem fitLooseAll_calm (O : Opn r α c e b b' l l' T) (tm₀ : Team (plc r α c v) w.1.col e) (mute : ∀ j ∈ G, Inner w.1.n (plc r α c v j).1 ∧ ∀ β p, Leads (plc r α c v) β p → ¬ Caller w.1.col (plc r α c v) β p j) (card : 3 ≤ G.card)
    (hj : j ∈ G) (hg : Inner w.1.n (plc r α c v g).1) (cl : FitLooseAllClear w.1.col X j g (plc r α c t g).2 ∧ FitLooseAllClear w.1.col X j g (tgt r α c t g).2) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hP : Present r α c l l') (home : FitLooseSeenHome r α c b b' l l' t)
    (h1 : Rim r α c b l t) (h2 : Rim r α c b' l' t) (fits : ∀ f, Inner w.1.n (plc r α c t f).1 → FitLooseSeenFits r α c X G i v f t)
    (hE : r.EpochsBetween (haltEpochs J N (SevenStartEnds.size δ w.1) + lostEpochs J N + 2) t T) : False := by
  have D := O.duo
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have tm := home.team D
  have rest : ∀ {τ}, (∀ f, Inner w.1.n (plc r α c τ f).1 → FitLooseSeenFits r α c X G i v f τ) → ∀ j ∈ G, Inner w.1.n (plc r α c τ j).1 ∧ (plc r α c τ j).2 = rowOf w.1.col X j ∧ tgt r α c τ j = plc r α c τ j := fun {τ} fits j hj => by
    obtain ⟨m1, m2⟩ := mute j hj
    have hi := D.inner τ m1
    have h := fits j hi
    have h1 := h.1.free m2
    have h2 := (h.2.resolve_right fun h => h.1.1 hj).free m2
    unfold gap at h1
    exact ⟨hi, by linarith, Prod.ext (SevenLastInsideOld.tgt_fst D hi) (by linarith)⟩
  by_cases all : ∀ f, Inner w.1.n (plc r α c t f).1 → Fit w.1.col (plc r α c v) f ((tgt r α c t f).2 - rowOf w.1.col X f)
  · obtain ⟨-, hR⟩ := O.rels hH
    obtain ⟨a1, a2, -⟩ := rest fits j hj
    have k3 := rowOf_le w.1.col X j
    have k4 := hR t (epochs_le hE)
    exact SevenLastServedAfter.over_of_fit_rim (J := J) (R := X) (K := H + 4 * (palette w.1.col).card + 5) O (by omega) hH hN (by linarith) hP tm h1 h2 (by linarith [(k4.1 j a1).2.1]) (by linarith [(k4.2 j a1).2.1])
      (fun f hf => ⟨(fits f hf).1.same tm₀ tm, (all f hf).same tm₀ tm⟩) (epochs_fewer hE (by omega))
  push Not at all
  obtain ⟨f, hf, bad⟩ := all
  have V : SevenHaltSix.Held w.1.col e X (Fit w.1.col (plc r α c v)) := SevenHaltSix.held_fit tm₀ (D.cells v) (by omega) D.even ⟨g, j, hg.foll, (mute j hj).1.foll, cl.1.1⟩
  obtain ⟨u, Ep, E₂⟩ : ∃ u, r.Epoch t u ∧ r.EpochsBetween (lostEpochs J N + 1) u T := epochs_fewer hE (show lostEpochs J N + 1 + 1 ≤ _ by omega)
  have uT := epochs_le E₂
  obtain ⟨q, q1, q2, -, q4, -⟩ := SevenLooseCut.next_look D Ep f
  have main : ∀ τ, t ≤ τ → τ ≤ q → ((Rim r α c b l τ ∧ Rim r α c b' l' τ) ∧ FitLooseAllClear w.1.col X j g (plc r α c τ g).2 ∧ FitLooseAllClear w.1.col X j g (tgt r α c τ g).2) ∧
      ∀ f, Inner w.1.n (plc r α c τ f).1 → FitLooseSeenFits r α c X G i v f τ := fun τ hτ => by
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨⟨⟨h1, h2⟩, cl⟩, fits⟩
    | succ τ hτ ih =>
      intro hq
      obtain ⟨⟨⟨a1, a2⟩, c1, c2⟩, a3⟩ := ih (by omega)
      have P := fun f hf => (a3 f hf).1
      have R1 := fitLooseSeen_rim O.symm V (show τ ≤ T by omega) P a2 a1
      have R2 := fitLooseSeen_rim O V (show τ ≤ T by omega) P a1 a2
      have lk := fun f (hf : Inner w.1.n (plc r α c τ f).1) => fitLooseSeen_look O V (show τ ≤ T by omega) P a1 a2 hf
      have st := fun f (hf : Inner w.1.n (plc r α c τ f).1) => (a3 f hf).step D (lk f hf)
      have cl' : FitLooseAllClear w.1.col X j g (plc r α c (τ + 1) g).2 ∧ FitLooseAllClear w.1.col X j g (tgt r α c (τ + 1) g).2 := by
        rcases D.one τ g with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, -, e1, -⟩
        · rw [e2, e1, SevenOver.part_snd]
          exact ⟨c1.mix c2 g0 g1, c2⟩
        · rw [e1]
          exact ⟨c1, .near c1.1 (lk g (D.inner τ hg) hl).1⟩
      have rest' : ∀ j ∈ G, Inner w.1.n (plc r α c (τ + 1) j).1 ∧ (plc r α c (τ + 1) j).2 = rowOf w.1.col X j ∧ tgt r α c (τ + 1) j = plc r α c (τ + 1) j := fun j hj => by
        obtain ⟨m1, m2, m3⟩ := rest a3 j hj
        have hi := D.inner (τ + 1) m1
        have h := (st j m1).resolve_right fun h => h.1.1 hj
        have h1 := h.1.free (mute j hj).2
        have h2 := (h.2.resolve_right fun h => h.1.1 hj).free (mute j hj).2
        unfold gap at h1
        exact ⟨hi, by linarith, Prod.ext (SevenLastInsideOld.tgt_fst D hi) (by linarith)⟩
      refine ⟨⟨⟨R1, R2⟩, cl'⟩, fun f hf => (st f (D.inner τ hf)).resolve_right fun ⟨_, low, no⟩ => ?_⟩
      have S : FitLooseAllSunk r α c e b b' X l l' f G g (τ + 1) :=
        ⟨hf, low, rest', card, D.inner _ hg, ⟨j, hj, cl'⟩, ⟨⟨fun _ => R1.2.1, R1.2.2⟩, fun h => absurd R1.1 (not_le.2 h)⟩, ⟨⟨fun _ => R2.2.1, R2.2.2⟩, fun h => absurd R2.1 (not_le.2 h)⟩⟩
      exact S.bad O n8 hH hN hJ tm₀ (.inl fun j hj => (mute j hj).2) no (epochs_earlier (by omega) E₂)
  have h3 := ((main q q1 le_rfl).2 f (D.inner q hf)).1
  unfold gap at h3
  rw [q4] at h3
  exact bad h3

/-- **The state after the first move of an old target**: `k` is under its row, all followers but the misreader `i` are as in `FitLooseSeenFits`, and `i` is as in `FitLooseSeenLate`.  The clear follower `g` can be `k`, or still wait. -/
structure FitLooseAllWait (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' X : ℝ) (l l' k i : Fin w.1.n) (G : Finset (Fin w.1.n)) (g : Fin w.1.n) (v t : ℕ) : Prop where
  sunk : FitLooseAllSunk r α c e b b' X l l' k G g t
  fits : ∀ f, f ≠ i → Inner w.1.n (plc r α c t f).1 → FitLooseSeenFits r α c X G i v f t
  late : FitLooseSeenLate r α c X v i t

/-- **It ends in time.** -/
theorem FitLooseAllWait.ends (S : FitLooseAllWait r α c e b b' X l l' k i G g v t) (O : Opn r α c e b b' l l' T) (tm₀ : Team (plc r α c v) w.1.col e)
    (mute : ∀ j ∈ G, Inner w.1.n (plc r α c v j).1 ∧ ∀ β p, Leads (plc r α c v) β p → ¬ Caller w.1.col (plc r α c v) β p j) (ki : k ≠ i) (mem : Inner w.1.n (plc r α c v i).1 ∧ Own b' (plc r α c v i).1) (n8 : 8 ≤ w.1.n)
    (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hE : r.EpochsBetween (lostEpochs J N + (haltEpochs J N (SevenStartEnds.size δ w.1) + lostEpochs J N + 2)) t T) : False := by
  have D := O.duo
  obtain ⟨T₁, E₁, E₂⟩ := epochs_add _ hE
  have TT := epochs_le E₂
  have mu : ∀ j ∈ G, ∀ β p, Leads (plc r α c v) β p → ¬ Caller w.1.col (plc r α c v) β p j := fun j hj => (mute j hj).2
  -- with both leaders at home and `i` at an allowed height the end is near
  have exit : ∀ τ, τ ≤ T₁ → FitLooseAllWait r α c e b b' X l l' k i G g v τ → FitLooseSeenHome r α c b b' l l' τ → ¬ Fit w.1.col (plc r α c v) i (gap w.1.col (plc r α c τ) X i) := fun τ hτ S home fi => by
    have S' := S.sunk
    have z1 : offs b (plc r α c τ l).1 = 0 := by rw [home.1, offs_base D.b0]
    have z2 : offs b' (plc r α c τ l').1 = 0 := by rw [home.2, offs_base D.b0']
    have hP : Present r α c l l' := by
      by_contra hP
      obtain ⟨β, p, hp, hc, -⟩ := (S.fits k ki S'.inn).1.2 (sub_neg.2 S'.low.1).ne
      exact SevenHaltSix.absent_both D tm₀ hP β p hp k hc.1 hc.2.1
    obtain ⟨j, hj, cl⟩ := S'.clear
    refine fitLooseAll_calm (X := X) (i := i) O tm₀ mute S'.card hj (D.inner v S'.gin) cl n8 hH hN hJ hP home ⟨z1.ge, S'.lead.1.1 z1.ge, fun h => absurd z1 h.ne'⟩ ⟨z2.ge, S'.lead'.1.1 z2.ge, fun h => absurd z2 h.ne'⟩ (fun f hf => ?_) (epochs_earlier hτ E₂)
    by_cases h : f = i
    · subst h; exact ⟨fi, .inl (S.late.fit fi)⟩
    · exact S.fits f h hf
  have all : ∀ τ, t ≤ τ → τ ≤ T₁ → FitLooseAllWait r α c e b b' X l l' k i G g v τ := fun τ hτ => by
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => S
    | succ τ hτ ih =>
      intro h
      have S := ih (by omega)
      have ht : τ ≤ T := by omega
      have E₃ : r.EpochsBetween (lostEpochs J N + 1) (τ + 1) T := epochs_earlier h (epochs_fewer E₂ (by omega))
      have S' := S.sunk
      have hk := S'.inn
      have down : r.Looks τ k → (tgt r α c (τ + 1) k).2 < rowOf w.1.col X k := fun hl => by
        refine (S'.dive O n8 ht hl hk (by linarith) le_rfl S'.low.1).resolve_right fun ⟨home, V⟩ => exit τ (by omega) S home ?_
        exact (fitLooseSeen_fit V ki.symm (D.inner τ mem.1).foll).same (home.team D) tm₀
      have N := S'.next O n8 tm₀ ht (.inl mu) down
      have worse : ∀ f, Inner w.1.n (plc r α c (τ + 1) f).1 → (plc r α c (τ + 1) f).2 < rowOf w.1.col X f ∧ (tgt r α c (τ + 1) f).2 < rowOf w.1.col X f → Fit w.1.col (plc r α c v) f ((tgt r α c (τ + 1) f).2 - rowOf w.1.col X f) := fun f hf low => by
        by_contra bad
        have h1 : FitLooseAllSunk r α c e b b' X l l' f G g (τ + 1) := ⟨hf, low, N.rest, N.card, N.gin, N.clear, N.lead, N.lead'⟩
        exact h1.bad O n8 hH hN hJ tm₀ (.inl mu) bad E₃
      refine ⟨N, fun f fi hf => ?_, S'.late_next O n8 tm₀ ht (D.inner τ mem.1) S.late (exit τ (by omega) S)⟩
      have hf' := D.inner τ hf
      have St := S.fits f fi hf'
      exact (St.step D fun hl => S'.foll O n8 tm₀ ht mu hl hf' St.1).resolve_right fun h => h.2.2 (worse f hf h.2.1)
  obtain ⟨u, hu⟩ := Finset.card_pos.1 (lt_of_lt_of_le (by norm_num) S.sunk.card)
  have O₁ : Opn r α c e b b' l l' T₁ := ⟨D, O.frame, fun τ hτ => O.opn τ (by omega)⟩
  refine SevenLastHomeAlone.blind_over (g := u) (v := t) (y := rowOf w.1.col X u) O₁ hH hN hJ (D.inner 0 (mute u hu).1) (fun τ h1 h2 => (all τ h1 h2).sunk.no_home) (fun τ h1 h2 _ hS => ?_) (fun τ h1 h2 => ?_)
    (epochs_fewer E₁ (by unfold lostEpochs SevenLastAloneAfter.darkEpochs; omega))
  · have S := all τ h1 h2
    obtain ⟨tm, hh, -⟩ := S.sunk.sight D (D.lead' τ) hS
    refine exit τ h2 S ⟨hh b l (D.lead τ), hh b' l' (D.lead' τ)⟩ (by_contra fun h => h ?_)
    have pos := S.late.above h
    have hi := D.inner τ mem.1
    refine ((S.sunk.seen D (D.lead' τ) hS hi pos.ne').2.resolve_left fun h => ?_).same tm tm₀
    exact h.elim (fun h => absurd h.1 pos.not_gt) fun h => h.2 (by rw [D.column τ mem.1]; exact mem.2)
  · obtain ⟨-, h3, h4⟩ := (all τ h1 h2).sunk.rest u hu
    exact ⟨h3, by rw [h4]; exact h3⟩

end state

/-! ## 3. After the call -/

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
open SevenLastHomeInFitLooseOne (FitLooseOneAll)
open SevenLastHomeInFitLooseLate (fitLooseLateGhost FitLooseLateHold fitLooseLate_split)
open SevenLastHomeInPerchThree (Held)
open SevenLastHomeInFitLooseCall (fitLooseCallGhost fitLooseCall_in fitLooseCall_out fitLooseCall_wait fitLooseCall_part fitLooseCall_keep fitLooseCall_flat fitLooseCall_lead fitLooseCall_rest fitLooseCall_count fitLooseCall_ray FitLooseCallFew)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' H X : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' i k : Fin w.1.n} {t v T N J : ℕ} {A : Prop} {W : Fin w.1.n → Prop} {K : Finset (Fin w.1.n)}

theorem FitLooseAllClear.hue {n m : ℕ} {col : Fin n → Fin m} {j j' g : Fin n} {y : ℝ} (hy : FitLooseAllClear col X j g y) (h : col j' = col j) : FitLooseAllClear col X j' g y := by
  unfold FitLooseAllClear rowOf at hy ⊢
  rw [h]; exact hy

/-- **A leader on a ray of its half**, place and target, has only quiet points on its way, at `X - 1/3` or higher. -/
theorem fitLooseAll_ray (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) {β : ℝ} {p f : Fin w.1.n} (hp : Leads (plc r α c t) β p) (hf : Foll w.1.n (plc r α c t f).1) (own : Own β (plc r α c t f).1) {s s' : ℝ}
    (s0 : 0 ≤ s) (s1 : s ≤ 1) (s0' : 0 ≤ s') (s1' : s' ≤ 1) (e1 : plc r α c t p = onWay β X (signalFor w.1.col (plc r α c t) β X f) s) (e2 : tgt r α c t p = onWay β X (signalFor w.1.col (plc r α c t) β X f) s') :
    SevenRowGroups.Calm e w.1.col β X (plc r α c t p) (tgt r α c t p) ∧ X - 1 / 3 ≤ (plc r α c t p).2 ∧ X - 1 / 3 ≤ (tgt r α c t p).2 := by
  refine ⟨fun γ g0 g1 => ?_, by rw [e1]; exact (fitLooseCall_ray tm D.even hp.1 hf own s0 s1).2, by rw [e2]; exact (fitLooseCall_ray tm D.even hp.1 hf own s0' s1').2⟩
  have ef : (plc r α c t f).1 = SevenRowGroups.colOf e f := Settle.inner_at D.n5 (D.cells t) (inner_of tm hf)
  have es : signalFor w.1.col (plc r α c t) β X f = SevenRowGroups.sg e w.1.col β X f := by unfold signalFor SevenRowGroups.sg; rw [ef]
  have g2 := sub_nonneg.2 g1
  have h := (SevenRowGroups.quiet_ray (col := w.1.col) (Ξ := X) D.n5 D.even hp.1 ((SevenRowGroups.fol_iff D.n5 (D.cells t)).2 (inner_of tm hf)) (by rw [← ef]; exact own) (t := s + γ * (s' - s))
    (by nlinarith [mul_nonneg g0 s0', mul_nonneg g2 s0]) (by nlinarith [mul_nonneg g0 (sub_nonneg.2 s1'), mul_nonneg g2 (sub_nonneg.2 s1)])).1
  rw [← es] at h
  rw [e1, e2]
  have e3 : partWay (onWay β X (signalFor w.1.col (plc r α c t) β X f) s) (onWay β X (signalFor w.1.col (plc r α c t) β X f) s') γ = partWay (β, X) (signalFor w.1.col (plc r α c t) β X f) (s + γ * (s' - s)) := by
    unfold partWay onWay; refine Prod.ext ?_ ?_ <;> simp only <;> ring
  rw [e3]; exact h

/-- **What follows the right call with at most `n - 7` old targets**, `l` at rest or aiming outwards, if all followers without an old target have the colour of `i` and an old target of another colour is clear: **the start is over in time**, whatever is seen.
The induction up to the first move of an old target is that of `fitLooseSeen_call`. -/
theorem fitLooseAll_call (S : FitLooseRestSet r α c b b' X A l l' i v) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hue : ∃ f f', Inner w.1.n (plc r α c v f).1 ∧ Inner w.1.n (plc r α c v f').1 ∧ w.1.col f ≠ w.1.col f')
    (at_ : plc r α c v l' = tgt r α c v l') (hi : tgt r α c v i = plc r α c v i) (few : FitLooseCallFew r α c b l i K v)
    (one : FitLooseOneAll r α c K v) (clr : ∃ g ∈ K, FitLooseAllClear w.1.col X i g (tgt r α c v g).2)
    (hE : r.EpochsBetween (fitLooseSeenEpochs J N (SevenStartEnds.size δ w.1)) v T) : False := by
  have D := O.duo
  have tm := S.team D
  have tm₀ := tm
  obtain ⟨⟨⟨k₀, hk₀⟩, card⟩, olds, new, hl⟩ := few
  have il' : i ≠ l' := fun h => S.mem.1 b' (D.lead' v).1 (by rw [h]; exact (D.lead' v).2)
  have nl : ∀ {k}, k ∈ K → k ≠ l := fun h h' => (olds _ h).2.1 b (D.lead v).1 (by rw [h']; exact (D.lead v).2)
  have nl' : ∀ {k}, k ∈ K → k ≠ l' := fun h h' => (olds _ h).2.1 b' (D.lead' v).1 (by rw [h']; exact (D.lead' v).2)
  have ll : l' ≠ l := fun h => D.ne (tm.lead_base (D.lead v) (by have h1 := D.lead' v; rwa [h] at h1))
  have hE : r.EpochsBetween (lostEpochs J N + (haltEpochs J N (SevenStartEnds.size δ w.1) + lostEpochs J N + 2) + 1) v T := epochs_fewer hE (by unfold fitLooseSeenEpochs; omega)
  obtain ⟨g, gK, clg⟩ := clr
  obtain ⟨u, Ep, hE⟩ := hE
  have uT := epochs_le hE
  have E2 : r.EpochsBetween (N + 2) u T := epochs_fewer (show r.EpochsBetween (lostEpochs J N + (haltEpochs J N (SevenStartEnds.size δ w.1) + lostEpochs J N + 2)) u T from hE) (by unfold lostEpochs; omega)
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
        obtain ⟨B, B3, all⟩ : ∃ B : Finset (Fin w.1.n), 3 ≤ B.card ∧ ∀ f ∈ B, f ∉ K ∧ Inner w.1.n (plc r α c τ f).1 ∧ (plc r α c τ f).2 = rowOf w.1.col X f ∧ tgt r α c τ f = plc r α c τ f := by
          rcases ph with Q | F
          · obtain ⟨B, B5, all⟩ := fitLooseCall_count tm (fun β p hp => (D.third hp).imp And.right And.right) (insert i K)
            have h1 := Finset.card_insert_le i K
            refine ⟨B, by omega, fun f hf => ?_⟩
            obtain ⟨h2, h3⟩ := all f hf
            simp only [Finset.mem_insert, not_or] at h2
            have h3 := inner_of tm h3
            exact ⟨h2.2, h3, (Q.rows f (Ne.symm h2.1) h3).1, (Q.rest f (by rw [hEd]; exact ⟨⟨Ne.symm h2.1, h2.2⟩, D.inner v h3⟩)).2⟩
          · obtain ⟨B, ⟨B3, -⟩, all⟩ := fitLooseCall_rest tm D.even F (fun β p hp => D.third hp) K
            refine ⟨B, by omega, fun f hf => ?_⟩
            obtain ⟨h1, h2, h3, h4⟩ := all f hf
            have wf : ¬ W f := fun h => by
              rcases onlyW f h with h | h
              · exact h1 h
              · subst h; exact tm.not_foll (D.lead τ) h2
            rw [fitLooseCall_out wf] at h4
            exact ⟨h1, inner_of tm h2, h3, h4⟩
        -- no leader gives a wrong signal
        have inside : ∀ β p, β ≠ 0 → Leads (plc r α c τ) β p → offs β (plc r α c τ p).1 < 0 → SevenRowGroups.Calm e w.1.col β X (plc r α c τ p) (tgt r α c τ p) ∧ X - 1 / 3 ≤ (plc r α c τ p).2 ∧ X - 1 / 3 ≤ (tgt r α c τ p).2 := fun β p b0 hp neg => by
          have off : (plc r α c τ p).1 ≠ β := fun h => by rw [h, offs_base b0] at neg; exact lt_irrefl _ neg
          rcases ph with Q | F
          · rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rcases Q.top with ⟨f, hf, s, s', ⟨s0, s1⟩, ⟨s0', s1'⟩, h3, h4⟩ | ⟨h3, -⟩
              · exact fitLooseAll_ray D tm hp hf.1.foll hf.2 s0 s1 s0' s1' h3 h4
              · exact absurd (by rw [h3]) off
            · obtain ⟨f, hf, s, s', ⟨s0, s1⟩, ⟨s0', s1'⟩, h3, h4⟩ := Q.way D
              exact fitLooseAll_ray D tm hp hf.1.foll hf.2 s0 s1 s0' s1' h3 h4
          · have wp : ¬ W p := fun wp => by
              rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact off (by rw [(l1 wp).1])
              · exact wl' wp
            rcases F.lead β p hp with ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, ⟨f, hf, of, s, s', s0', ss, s1, e1, e2⟩ | ⟨-, h, -⟩⟩
            · exact absurd (by rw [h]) off
            · exact absurd (by rw [h]) off
            · exact absurd h off
            · rw [fitLooseCall_out wp] at e2
              exact fitLooseAll_ray D tm hp hf of (s0'.trans ss) s1 s0' (ss.trans s1) e1 e2
            · exact absurd h off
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
        have hE₁ : r.EpochsBetween (lostEpochs J N + (haltEpochs J N (SevenStartEnds.size δ w.1) + lostEpochs J N + 2)) (τ + 1) T := epochs_earlier (by omega) hE
        have ki : k ≠ i := fun h => iK (h ▸ kK)
        have late' : FitLooseSeenLate r α c X v i (τ + 1) := by
          unfold FitLooseSeenLate gap at late ⊢
          rw [(hj i ki.symm).1, (hj i ki.symm).2]; exact late
        have O1' : FitLooseSeenOut r α c b l (τ + 1) := by
          unfold FitLooseSeenOut at O1 ⊢
          rw [el.1, el.2]; exact O1
        have O2' : FitLooseSeenOut r α c b' l' (τ + 1) := by
          unfold FitLooseSeenOut at O2 ⊢
          rw [el'.1, el'.2]; exact O2
        have LL : FitLooseAllLead r α c e b X l (τ + 1) := ⟨O1', by rw [el.1, el.2]; exact inside b l D.b0 (D.lead τ)⟩
        have LL' : FitLooseAllLead r α c e b' X l' (τ + 1) := ⟨O2', by rw [el'.1, el'.2]; exact inside b' l' D.b0' (D.lead' τ)⟩
        -- `g` is clear
        have cg : FitLooseAllClear w.1.col X i g (plc r α c (τ + 1) g).2 ∧ FitLooseAllClear w.1.col X i g (tgt r α c (τ + 1) g).2 := by
          have h1 : FitLooseAllClear w.1.col X i g (plc r α c τ g).2 := .near clg.1 (by rw [(ks g gK).2, sub_self, abs_zero]; norm_num)
          have h2 : FitLooseAllClear w.1.col X i g (tgt r α c τ g).2 := by rw [(ks g gK).1]; exact clg
          have h3 : tgt r α c (τ + 1) g = tgt r α c τ g := by
            by_cases gk : g = k
            · rw [gk]; exact k5
            · exact (hj g gk).2
          rw [h3]
          refine ⟨?_, h2⟩
          rcases D.one τ g with ⟨γ, g0, g1, e1, -⟩ | ⟨-, -, e1, -⟩
          · rw [e1, SevenOver.part_snd]; exact h1.mix h2 g0 g1
          · rw [e1]; exact h1
        have mk : ∀ G : Finset (Fin w.1.n), 3 ≤ G.card → (∀ f ∈ G, f ∉ K ∧ Inner w.1.n (plc r α c τ f).1 ∧ (plc r α c τ f).2 = rowOf w.1.col X f ∧ tgt r α c τ f = plc r α c τ f) → FitLooseAllSunk r α c e b b' X l l' k G g (τ + 1) := fun G G3 all => by
          obtain ⟨u, hu⟩ := Finset.card_pos.1 (lt_of_lt_of_le (by norm_num) G3)
          obtain ⟨u1, u2, -⟩ := all u hu
          have cu : w.1.col u = w.1.col i := one u i ⟨u1, D.inner v u2⟩ ⟨iK, S.mem.1⟩
          refine ⟨D.inner _ hk, low, fun f hf => ?_, G3, D.inner _ (inn gK), ⟨u, hu, cg.1.hue cu, cg.2.hue cu⟩, LL, LL'⟩
          obtain ⟨h1, h2, h3, h4⟩ := all f hf
          have fk : f ≠ k := fun h => h1 (h ▸ kK)
          rw [(hj f fk).1, (hj f fk).2]
          exact ⟨h2, h3, h4⟩
        by_cases due : FitLooseSeenDue r α c k v
        swap
        · refine (mk B B3 all).bad O n8 hH hN hJ tm₀ (.inr due) (fun h => due ?_) (epochs_fewer hE₁ (by omega))
          have neg := sub_neg.2 low.2
          obtain ⟨β, p, a1, a2, a3⟩ := h.2 neg.ne
          exact ⟨β, p, a1, a2, a3.elim And.right fun h => absurd h.1 neg.not_gt⟩
        obtain ⟨β, p, hp, hc, -⟩ := due
        obtain ⟨Z, ⟨KZ, Z1⟩, callers⟩ := fitLooseSeen_callers tm₀ D.even (fun β p hp => D.third hp) kK hp hc
        obtain ⟨G, G3, Gall⟩ := fitLooseCall_count tm₀ (fun β p hp => (D.third hp).imp And.right And.right) (insert i Z)
        have Z2 := Finset.card_insert_le i Z
        have G3 : 3 ≤ G.card := by omega
        have Gall : ∀ j ∈ G, (i ≠ j ∧ j ∉ K) ∧ Inner w.1.n (plc r α c v j).1 ∧ ∀ β p, Leads (plc r α c v) β p → ¬ Caller w.1.col (plc r α c v) β p j := fun j hj => by
          obtain ⟨h1, h2⟩ := Gall j hj
          simp only [Finset.mem_insert, not_or] at h1
          exact ⟨⟨Ne.symm h1.1, fun h => h1.2 (KZ h)⟩, inner_of tm₀ h2, fun β p hp hc => h1.2 (callers j β p hp hc)⟩
        have mute : ∀ j ∈ G, Inner w.1.n (plc r α c v j).1 ∧ ∀ β p, Leads (plc r α c v) β p → ¬ Caller w.1.col (plc r α c v) β p j := fun j hj => (Gall j hj).2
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
        have Grest : ∀ f ∈ G, f ∉ K ∧ Inner w.1.n (plc r α c τ f).1 ∧ (plc r α c τ f).2 = rowOf w.1.col X f ∧ tgt r α c τ f = plc r α c τ f := fun f hf => by
          obtain ⟨⟨h1, h2⟩, h3, h4⟩ := Gall f hf
          have hi := D.inner τ h3
          have h := fits f (Ne.symm h1) hi
          have a1 := h.1.free h4
          have a2 := (h.2.resolve_right fun h => h.1.1 hf).free h4
          unfold gap at a1
          exact ⟨h2, hi, by linarith, Prod.ext (SevenLastInsideOld.tgt_fst D hi) (by linarith)⟩
        have Sk := mk G G3 Grest
        rcases own with h | ⟨-, -, bad⟩
        swap
        · exact Sk.bad O n8 hH hN hJ tm₀ (.inl fun j hj => (mute j hj).2) bad (epochs_fewer hE₁ (by omega))
        refine FitLooseAllWait.ends ⟨Sk, fun f fi hf => ?_, late'⟩ O tm₀ mute ki S.mem n8 hH hN hJ hE₁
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
/-! ## 4. The joined statements -/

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
open SevenLastHomeInFitLooseOne

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' i : Fin w.1.n} {s t v T T₁ N J : ℕ} {H X : ℝ} {A : Prop}

/-- **Every old target of another colour than `i` is deep.**  `R` is the row of the colour of `i`.  If the row of `g` is above `R`, its old target is at `R + 1/4` or lower; if it is under `R`, its old target is at its row for the level `R` or lower. -/
def FitLooseAllDeep (r : SepERun (axesAt δ) program w.1 w.junk) (α c X : ℝ) (i : Fin w.1.n) (K : Finset (Fin w.1.n)) (v : ℕ) : Prop :=
  ∀ g ∈ K, w.1.col g ≠ w.1.col i → (rowOf w.1.col X i < rowOf w.1.col X g ∧ (tgt r α c v g).2 ≤ rowOf w.1.col X i + 1 / 4) ∨
    (rowOf w.1.col X g < rowOf w.1.col X i ∧ (tgt r α c v g).2 ≤ rowOf w.1.col (rowOf w.1.col X i) g)

/-- Such a target is `3/4` or more under the row of `g`. -/
theorem FitLooseAllDeep.down {K : Finset (Fin w.1.n)} {g : Fin w.1.n} (h : FitLooseAllDeep r α c X i K v) (gK : g ∈ K) (hc : w.1.col g ≠ w.1.col i) : (tgt r α c v g).2 ≤ rowOf w.1.col X g - 3 / 4 := by
  have p1 : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col i) := by exact_mod_cast rk_pos (mem_palette w.1.col i)
  rcases h g gK hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · unfold rowOf row at h1 h2 ⊢
    have h3 : (rk (palette w.1.col) (w.1.col g) : ℝ) < rk (palette w.1.col) (w.1.col i) := by linarith
    have h3 : rk (palette w.1.col) (w.1.col g) < rk (palette w.1.col) (w.1.col i) := by exact_mod_cast h3
    have h3 : (rk (palette w.1.col) (w.1.col g) : ℝ) + 1 ≤ rk (palette w.1.col) (w.1.col i) := by exact_mod_cast h3
    linarith
  · unfold rowOf row at h1 h2 ⊢
    linarith

/-- An old target of another colour that is not deep is clear. -/
theorem fitLooseAll_notDeep {K : Finset (Fin w.1.n)} (h : ¬ FitLooseAllDeep r α c X i K v) (old : ∀ g ∈ K, (tgt r α c v g).2 ≤ rowOf w.1.col X g) : ∃ g ∈ K, FitLooseAllClear w.1.col X i g (tgt r α c v g).2 := by
  unfold FitLooseAllDeep at h
  push Not at h
  obtain ⟨g, gK, hc, h1, h2⟩ := h
  exact ⟨g, gK, hc, by linarith [old g gK], h2, h1⟩

/-- **What is left of `FitLooseOneState`** at `v`: `FitLooseOneState`, and at the call, if at most `n - 7` followers beside `i` have old targets and `l` is at rest or aims outwards, every old target of another colour than `i` is deep.  This last part is a condition on the state at `v` alone. -/
def FitLooseAllState (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' X : ℝ) (A : Prop) (l l' i : Fin w.1.n) (T v : ℕ) : Prop :=
  FitLooseOneState r α c b b' X A l l' i T v ∧ (plc r α c v l' = tgt r α c v l' → ∀ K, FitLooseCallFew r α c b l i K v → FitLooseAllDeep r α c X i K v)

/-- It is a part of `FitLooseOneState`. -/
theorem FitLooseAllState.one (h : FitLooseAllState r α c b b' X A l l' i T v) : FitLooseOneState r α c b b' X A l l' i T v := h.1

/-- At such a call some old target of another colour than `i` is `3/4` or more under the row of its robot. -/
theorem FitLooseAllState.old {K : Finset (Fin w.1.n)} (h : FitLooseAllState r α c b b' X A l l' i T v) (at_ : plc r α c v l' = tgt r α c v l') (few : FitLooseCallFew r α c b l i K v) (iK : i ∉ K ∧ Inner w.1.n (plc r α c v i).1)
    (hue : ∃ f f', Inner w.1.n (plc r α c v f).1 ∧ Inner w.1.n (plc r α c v f').1 ∧ w.1.col f ≠ w.1.col f') : ∃ g ∈ K, w.1.col g ≠ w.1.col i ∧ (tgt r α c v g).2 ≤ rowOf w.1.col X g - 3 / 4 := by
  by_contra no
  push Not at no
  have same : ∀ f, Inner w.1.n (plc r α c v f).1 → w.1.col f = w.1.col i := fun f hf => by
    by_cases fK : f ∈ K
    · by_contra hc
      exact absurd ((h.2 at_ K few).down fK hc) (no f fK hc).not_ge
    · exact h.1.2 at_ K few f i ⟨fK, hf⟩ iK
  obtain ⟨f, f', hf, hf', hc⟩ := hue
  exact hc ((same f hf).trans (same f' hf').symm)

/-- **`FitLooseOneState` is `FitLooseAllState`** in a run that stays open for `fitLooseSeenEpochs` epochs more. -/
theorem fitLooseAll_state (h : FitLooseOneState r α c b b' X A l l' i T₁ v) (vT : v ≤ T₁) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hue : ∃ f f', Inner w.1.n (plc r α c v f).1 ∧ Inner w.1.n (plc r α c v f').1 ∧ w.1.col f ≠ w.1.col f') (hE : r.EpochsBetween (fitLooseSeenEpochs J N (SevenStartEnds.size δ w.1)) T₁ T) :
    FitLooseAllState r α c b b' X A l l' i T v := by
  have tT := epochs_le hE
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨⟨⟨⟨h1, fun at_ => (h2 at_).imp id fun ⟨τ, a1, a2, a3⟩ => ⟨τ, a1, a2.trans tT, a3⟩⟩, fun at_ K few => ?_⟩, h4⟩, fun at_ K few => ?_⟩
  · obtain ⟨k, kK, τ, a1, a2, a3⟩ := h3 at_ K few
    exact ⟨k, kK, τ, a1, a2.trans tT, a3⟩
  have hi : tgt r α c v i = plc r α c v i := by
    rcases h1.2 with ⟨⟨-, h1⟩, -⟩ | ⟨-, h1, -⟩
    exacts [h1, absurd at_ h1]
  by_contra no
  refine fitLooseAll_call h1.1 O n8 hH hN hJ hue at_ hi few (h4 at_ K few) (fitLooseAll_notDeep no fun g gK => ?_) (epochs_earlier vT hE)
  obtain ⟨g1, g2, -⟩ := few.2.1 g gK
  exact (h1.1.rows g g1 g2).2

/-- `FitLooseOneLeft` with `FitLooseAllState` in place of `FitLooseOneState`. -/
def FitLooseAllLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' i : Fin w.1.n) (X : ℝ) (T t : ℕ) : Prop :=
  FitLooseRestLeft r α c b b' l l' i X t ∧ (FitLooseRestHigh r α c b l X t ∨ ∃ v, t ≤ v ∧ v ≤ T ∧ FitLooseAllState r α c b b' X (tgt r α c t l = plc r α c t l) l l' i T v)

theorem FitLooseAllLeft.one (h : FitLooseAllLeft r α c b b' l l' i X T t) : FitLooseOneLeft r α c b b' l l' i X T t :=
  ⟨h.1, h.2.imp id fun ⟨v, h1, h2, h3⟩ => ⟨v, h1, h2, h3.one⟩⟩

/-- `FitLooseOneNoose` with `FitLooseAllLeft` in place of `FitLooseOneLeft` in case (1); case (2) is untouched. -/
def FitLooseAllNoose (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (T t : ℕ) : Prop :=
  FitLooseHues r α c t ∧
  ∃ i a j, SevenLooseCut.Called r α c t i ∧ Views w.1.col (plc r α c t) i a X ∧ a ≠ w.1.col i ∧ j ∈ halfOf (plc r α c t) b' ∧ 0 < gap w.1.col (plc r α c t) (plc r α c t l').2 j ∧
    (∀ f ∈ halfOf (plc r α c t) b', f ≠ j → gap w.1.col (plc r α c t) (plc r α c t l').2 f = 0) ∧ 3 / 4 ≤ gap w.1.col (plc r α c t) X i ∧ (plc r α c t l').2 = X ∧
    ((i = j ∧ SevenLastHomeInLure.Ready r α c b' b l' l i X t ∧ CanFit r α c b l X t ∧ FitLooseAllLeft r α c b b' l l' i X T t) ∨
      (i ∈ halfOf (plc r α c t) b ∧ SevenLastHomeInLure.Ready r α c b b' l l' i X t ∧ offs b (tgt r α c t l).1 < 0 ∧ (plc r α c t l).2 = (plc r α c t l').2 ∧
        (Shallow r α c b' j (plc r α c t l').2 t ∨
          ∃ f g, f ∈ halfOf (plc r α c t) b' ∧ g ∈ halfOf (plc r α c t) b' ∧ f ≠ j ∧ g ≠ j ∧ ∃ u v, r.Epoch t u ∧ t < v ∧ v < u ∧ Fallen r α c b b' l l' j f g (plc r α c t l').2 v)))

/-- It is a part of `FitLooseOneNoose`. -/
theorem FitLooseAllNoose.one (h : FitLooseAllNoose r α c b b' l l' X T t) : FitLooseOneNoose r α c b b' l l' X T t := by
  obtain ⟨h0, i, a, j, h1, h2, h3, h4, h5, h6, h7, h8, h⟩ := h
  exact ⟨h0, i, a, j, h1, h2, h3, h4, h5, h6, h7, h8, h.imp (fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.one⟩) id⟩

/-- **`FitLooseOneNoose` is `FitLooseAllNoose`** in a run that stays open for `fitLooseSeenEpochs` epochs more. -/
theorem fitLooseAll_noose (h : FitLooseOneNoose r α c b b' l l' X T₁ t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (fitLooseSeenEpochs J N (SevenStartEnds.size δ w.1)) T₁ T) : FitLooseAllNoose r α c b b' l l' X T t := by
  have D := O.duo
  obtain ⟨h0, i, a, j, h1, h2, h3, h4, h5, h6, h7, h8, h⟩ := h
  refine ⟨h0, i, a, j, h1, h2, h3, h4, h5, h6, h7, h8, h.imp (fun ⟨ij, Q, C, F, h⟩ => ⟨ij, Q, C, F, h.imp id fun ⟨v, v1, v2, S⟩ => ⟨v, v1, v2.trans (epochs_le hE), ?_⟩⟩) id⟩
  refine fitLooseAll_state S v2 O n8 hH hN hJ ?_ hE
  obtain ⟨f, f', hf, hf', hc⟩ := F.1.1
  exact ⟨f, f', D.inner _ hf, D.inner _ hf', hc⟩

/-- `InFitLooseOne` with `FitLooseAllNoose` in place of `FitLooseOneNoose`. -/
structure InFitLooseAll (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (T t : ℕ) : Prop where
  old : InFitLooseRest r α c b b' l l' X t
  why : (Foreign r α c X t ∧ Crest r α c b' l' X t ∧ FitLooseAllNoose r α c b b' l l' X T t) ∨
    (¬ Foreign r α c X t ∧ 3 ≤ (palette w.1.col).card ∧ ∃ j, Perch r α c b b' l l' j X t ∧ PerchLeft r α c b b' l l' j X t)

/-- It is a part of `InFitLooseOne`. -/
theorem InFitLooseAll.one (h : InFitLooseAll r α c b b' l l' X T t) : InFitLooseOne r α c b b' l l' X T t :=
  ⟨h.old, h.why.imp (fun h => ⟨h.1, h.2.1, h.2.2.one⟩) id⟩

/-- **`InFitLooseOne` is `InFitLooseAll`** in a run that stays open for `fitLooseSeenEpochs` epochs more. -/
theorem fitLooseAll_inFit (h : InFitLooseOne r α c b b' l l' X T₁ t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (fitLooseSeenEpochs J N (SevenStartEnds.size δ w.1)) T₁ T) : InFitLooseAll r α c b b' l l' X T t :=
  ⟨h.old, h.why.imp (fun h => ⟨h.1, h.2.1, fitLooseAll_noose h.2.2 O n8 hH hN hJ hE⟩) id⟩

/-- `HomeFitLooseOne` with its second part cut down to `InFitLooseAll`; `OutRest` is untouched. -/
def HomeFitLooseAll (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (T t : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (OutRest r α c b b' l l' X t ∨ InFitLooseAll r α c b b' l l' X T t)

/-- It is a part of `HomeFitLooseOne`. -/
theorem HomeFitLooseAll.one (h : HomeFitLooseAll r α c b b' l l' T t) : HomeFitLooseOne r α c b b' l l' T t := by
  obtain ⟨X, R, h⟩ := h
  exact ⟨X, R, h.imp id fun h => h.one⟩

/-- **Case B with both leaders on their base columns, at least eight robots: over in time, or `HomeFitLooseAll` for one order of the two leaders.** -/
theorem over_or_homeFitLooseAll (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (crestEpochs J N (SevenStartEnds.size δ w.1) + (lostEpochs J N + 1) + (lostEpochs J N + 1) + fitLooseSeenEpochs J N (SevenStartEnds.size δ w.1) + fitLooseOneEpochs J N (SevenStartEnds.size δ w.1) + fitLooseSeenEpochs J N (SevenStartEnds.size δ w.1)) t T) :
    (∃ v ≤ T, Over r α c v) ∨ HomeFitLooseAll r α c b b' l l' T t ∨ HomeFitLooseAll r α c b' b l' l T t := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  obtain ⟨T₁, E₁, E₂⟩ := epochs_add _ hE
  rcases over_or_homeFitLooseOne D n8 hF hH hN hJ K st first St home home' off E₁ with ⟨v, h1, h2⟩ | ⟨X, R, h⟩ | ⟨X, R, h⟩
  · exact .inl ⟨v, h1.trans (epochs_le E₂), h2⟩
  · exact .inr (.inl ⟨X, R, h.imp id fun h => fitLooseAll_inFit h O n8 hH hN hJ E₂⟩)
  · exact .inr (.inr ⟨X, R, h.imp id fun h => fitLooseAll_inFit h O.symm n8 hH.symm hN hJ E₂⟩)
end time

end SevenLastHomeInFitLooseAll

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
