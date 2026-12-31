module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeInFallen

@[expose] public section

/-!
# Even teams, case B with both leaders on their base columns, the target of `l'` strictly inside: `Perch` with two marks is over in time, whatever the colour of `l`

Hub task 7900, after 7887 (`SevenLastHomeInFallen.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH);
not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result** on case B: of the three states of `PerchBare` one is gone (`l` looks and has not the colour of `j`), and `Fallen` without two marks is left only if there are no two marks **at `t`** either.  `Shallow` stays as it was.

**The state.**  `Perch` (`SevenLastHomeInTop.Perch`) at the first last step `t` after a rest: both leaders are on their base columns, `l'` at the height `X` that is read, with a target strictly inside.  `j` is the farthest follower of the half of `l'`, at most `1/4` above its row for `X`; the others of this half are its *companions*.
The half of `l` is on its rows.  A *mark* (`SevenLastHomeInFallen.Mark`) is a follower `0` to `1/4` above its row for `X`, with its target, that the leader of its own half cannot call down (`Firm`).

## Results, every even `n ≥ 8`, any number of colours, every scheduler

* **`perch_marked_ends`**: `Perch` at `t`, no companion `Shallow`, two marks of different colours at `t`: the start is over in time.
* **`over_or_perchMarks`**: from `Perch` the start is over in time, or `PerchMarks` holds: `Shallow`; or there are no two marks at `t`, **and** at a time `v ≤ T` within one epoch after `t` both leaders have been called down (`Slump`), again without two marks.  The colour of `l` plays no part any more.
* **`unmarked`** says what "no two marks at `t`" means: `l'` can call `j` down; or each follower of the half of `l` still has an old target under its row, unless `l` can call it down.
* **`over_or_homePerchMarks`** puts it into the residual of case B: `InPerchMarks` replaces `InPerchBare`.  `HomePerchMarks.bare`: the new residual is part of the old one.  `Perch` is **not** removed.

## Why

* **The colour of `l` is not needed** (`level_le`, `Reading.low`).  It was used in 7867 and 7887 only to stop `l` from calling a companion across.  Two followers of the half of `l` stay at or under their rows for `X` (`Crew.two`: all but the one that `l'` may call across).  If a level above `X` were read, both would call `l` as the closest
  one of one colour.  So the level is at most `X`, and then a companion more than `7/12` under its row reads a later colour, and even `1/4` above the row of that colour is `3/4` under its own row.
* **Marks last while `l'` is inside** (`look_inside`).  `l` is never strictly inside after `t`, so no follower of its half is called.  `l'` never sinks under the height `φ` of the signal point of `j` under `X` (`aim_floor`, `Rises`).  A mark of the half of `l` and a companion fix the level: it is `X`.  A signal for `j` under `X` for a later rank than its own is
  lower than `φ`; so `j` does not go under its row.
* When `l'` is called down too, the argument of 7887 goes on (`look_mark`, `lead_stays`), now with `Crew`.  After one epoch both companions are sunk, and every view is blind (`Moored.blind`).

**Correction.**  `SevenLastHomeInFallen.lean` says, by hand only, that `l'` may pass the signal point for a wrong rank of `j` on its way inside, so that `j` is no mark any more.  By `look_inside` this does not happen as long as a follower of the half of `l` is `0` to `1/4` above its row for `X`.

## Status

PROVED: proved here in full.  DEFINED: a definition.

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`), and `ht` is `t ≤ T`.  *Bounds'* are `hH : Low` (at the start no leader is more than `H` over a robot) and `hN` (a lower bound for `N`);
*Bounds* are also `hJ` (a lower bound for `J`).  *Rooted* is `K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from `s` on before `t`).  *Home* is `home`, `home'` (both leaders exactly on their base columns at `t`).  *Inside* is `inw` (the target of `l'` is strictly inside).  *Exit* is `hE` with
`SevenLooseReturn.outEpochs N` epochs from `t` to `T`; *Blind time* is `hE'` with `1 + (1 + restEpochs J N)` epochs, *Short time* with `1 + restEpochs J N`.  *Team* is `tm : Team` with `ho` (`n` even); *No lines* are `hW`, `hH` (no waiting line, no home line); *Bases* is `home` (every leader is on its base column); *Look* is `hi`, `hT` (a look of a follower `i`).

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_or_homePerchMarks`** | Duo, `8 ≤ n`, `hF : IsFrame`, Bounds, Rooted, `St : LastStep` at `t`, Home, `off` (the target of a leader is off its base column), `hE` with `crestEpochs` | PROVED: over in time, or `HomePerchMarks` for one of the two leaders |
| **`over_or_perchMarks`** | Duo, `8 ≤ n`, `hF`, Bounds, Rooted, Exit, Blind time, Home, Inside, `h : Perch` | PROVED: over in time, or `PerchMarks` |
| `over_or_marks` | Duo, `8 ≤ n`, `hF`, Bounds, Rooted, Exit, Blind time, Home, `h : HomePerchBare` | PROVED: over in time, or `HomePerchMarks` |
| `PerchMarks.bare`, `HomePerchMarks.bare` | Duo, `8 ≤ n`, Home, the state; for the first `hP : Perch` | PROVED: `PerchBare`, `HomePerchBare` hold |
| **`perch_marked_ends`** | Open, `8 ≤ n`, Bounds, Rooted, Exit, Short time, Home, Inside, `h : Perch`, `sh` (not `Shallow`), `M : Marked` at `t` | PROVED: impossible, so the start is over by `T` |
| `unmarked` | Open, `8 ≤ n`, Bounds', Rooted, Exit, Home, `h : Perch`, `M` (not `Marked` at `t`) | PROVED, the state at `t` |
| `marked_at` | Open, `8 ≤ n`, Bounds', Rooted, Exit, Home, `h : Perch`, `F : Firm` for `j`, `hk` (`k` is in the half of `l`), `Fk : Firm` for `k`, `hz` (the target of `k` is not under its row) | PROVED: `Marked` at `t` |
| `watch_of_perch` | Open, `8 ≤ n`, Bounds', Rooted, Exit, Home, Inside, `h : Perch`, `deep` (not `Shallow`) | PROVED: `Watch` and `OneUp` at `t` for two companions, `l` is `Held` |
| **`aim_floor`** | Open, `8 ≤ n`, Bounds', Rooted, Exit, `home'`, Inside, `hj`, `last` (`j` is the farthest follower of the half of `l'`) | PROVED: the target of `l'` is not lower than the signal point of `j` under the height of `l'` |
| `Watch.falls` | Open, `8 ≤ n`, Bounds, `S : Watch` and `U : OneUp` at `t`, `E` (an epoch from `t` to `u`), `hE` (`restEpochs J N` epochs from `u` to `T`) | PROVED: `Slump` between `t` and `u` |
| **`Slump.ends`** | Open, `8 ≤ n`, Bounds, `F : Slump` and `M : Marked` at `t`, Short time | PROVED: impossible, so the start is over by `T` |
| **`Moored.ends`** | Open, `8 ≤ n`, Bounds, `S : Moored`, Short time | PROVED: the same |
| `keep_low` | Duo, `h1` to `h5` (when `k` arrives, and that its targets are low) | PROVED, one event |
| `Slump.fallen` | `F : Slump`, `R : Trio` | PROVED: `Fallen` |
| `Watch.next` | Open, `8 ≤ n`, `ht`, `S : Watch`, `U : OneUp` | PROVED, one event |
| `Watch.blind`; `Watch.sight` | `S : Watch`, `U` (some leader is up); for the first also Duo, `L : Sunk2` | PROVED, one state |
| **`Moored.next`** | Open, `8 ≤ n`, `ht`, `S : Moored` | PROVED, one event: the state again, or `l'` is outside (`Off`) |
| `Moored.blind`; `Moored.sight` | Duo, `S : Moored`; `L : Sunk2`; `R : Rises` | PROVED, one state |
| `Moored.pair`, `Moored.no_home` | `S : Moored` | PROVED, one state |
| `mark_next` | Duo, `m : Mark`, `look` (after a look the target is `0` to `1/4` above the row) | PROVED, one event |
| `deep_at` | Duo, `hj` (a follower) | PROVED: the depth of a signal point does not change |
| `up_reads` | Open, `8 ≤ n`, `ht`, `hH` (no home line), `ceil` (all followers at `X - 1` or lower), `U` (some leader at `X - 1/3` or higher), `hi`, `hl` (a follower looks) | PROVED, one look: it does not aim higher, or both leaders are home and it reads `X - 1/3` or higher |
| **`Crew.next`** | Duo, `8 ≤ n`, `S : Crew`, `rd` (what `up_reads` gives, for each follower that looks) | PROVED, one event of the followers |
| `Crew.two` | Duo, `tm`, `8 ≤ n`, `S : Crew` | PROVED, one state |
| **`look_inside`** | Team, No lines, `hl`, `hl'` (the two leaders), `held` (`l` is not strictly inside), `hφ`, `high` (`l'` is at `φ ≥ X - 1/3` or higher), `off'` (`l'` is off its base column), `hf`, `fi`, `lf` (another follower of its half, not above its row), Look, `bi` (`i` is `0` to `1/4` above its row), `kin` (`i` is in the half of `l`; or in the other one, `φ` is not lower than its signal point under `X`, and another follower of the half of `l` is `0` to `1/4` above its row) | PROVED, one look |
| `level_ge` | Team, `8 ≤ n`, No lines, Bases, Look, `hq`, `high` (a leader at `X - 1/3` or higher), `ceil` | PROVED, one look: it stays, or each level it can read is at least `X - 1/3` |
| **`level_le`** | Team, `V : Views` at the level `Y`, `hb` (a base), `ne`, `ki`, `ki'`, `hk`, `hk'`, `lk`, `lk'` (two other followers of its half, not above their rows for `X`) | PROVED, one view: `Y ≤ X` |
| `reading_of` | Team, Look, Bases, `lo`, `up` (each level it can read is from `X - 1/3` to `X`) | PROVED, one look: it stays, or `Reading` |
| `Reading.low`, `Reading.sits`, `Reading.ceil` | `R : Reading`, `h` (the place of `i`: more than `7/12` under its row; not above it; at `X - 1` or lower) | PROVED, one look |
| `Reading.mix` | a point of a way between two heights at most `B` | PROVED: numbers |
| `Reading`, `deep`, `Nearest`, `Crew`, `Rises`, `Moored`, `Watch`, `Slump`, `PerchMarks`, `InPerchMarks`, `HomePerchMarks` | | DEFINED |

## Simulation, evidence and no proof (item 1 of the task)

The script of 7867 was run again with a test for marks (floating point, tolerance `1e-9`, `n = 8`, seeds 21, 22, 31 for three colours and 23 for four, about 7 minutes of computing time).  Seeds and time limits are not those of an exact replay: a run of the script stops by the clock.

* **In all runs in which both leaders were called down first there were two marks at that moment**: 2 of 2 (seed 21), 4 of 4 (seed 22), 6 of 6 (seed 31), none with four colours.  Seeds 21 and 22 gave the 6 continuations of 7867.
* Two marks **at `t`**: 131 of the 132 `Perch` states with three colours, 5104 of the 5137 with four.  In the other 1 and 33 states `l'` has the colour of `j`, and `j` is the nearest follower of this colour to it.  No companion was `Shallow`.
* The script builds states in which one follower of the half of `l` is at rest on its row, and `l` has the colour of `j`; other states were not looked for.

## Not covered here

* **No two marks at `t`, then `Slump` without two marks** (`PerchMarks`): not shown to end, nor to be impossible, and no run that is never over is given.  By `unmarked` either `l'` has the colour of `j` and can call it down (seen in the simulation), or the followers of the half of `l` have old targets under their rows, or `l` can call them down (not seen, not excluded).
* **`Shallow`**: not shown to be impossible, and not shown to end; item 3 of the task was not begun in Lean.  By hand only: it seems possible, since the scheduler may stop a companion that was called for a wrong rank on its row for `X`, where it is then at rest.
* No run that reaches `Perch`, or one of these states, is given in Lean.
* **A foreign colour is read** (`Foreign`): not treated, kept as it is in `InPerchMany`.
* **The target of `l'` outside** (`OutRest`): not treated, kept in `HomePerchMarks` as it is.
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

namespace SevenLastHomeInMarks

/-! ## 1. One view -/

section view

open SevenOver (HomeX WaitX)
open SevenMixed (Turn)
open SevenLastFalls (Views)
open SevenLastBadInside (Shown svc_foll)
open SevenLastHomeInside (ptS)
open SevenSeenService (halfOf mem_half)
open SevenLastHomeInFallen (Band)
open SevenLastHomeInPerchThree (lead_le same_level)

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {f i k k' l l' q : Fin n} {a : Fin m} {b b' β X Y φ ρ : ℝ} {z : ℝ × ℝ}

/-- **Two followers of one half that are not above their rows for `X` and do not look: the level that is read is at most `X`.**  Else both would call the leader of their half, as the closest one of its colour. -/
theorem level_le (tm : Team x col e) (ho : ¬ Odd n) (V : Views col x i a Y) (hb : Base n β) (ne : k ≠ k') (ki : k ≠ i) (ki' : k' ≠ i) (hk : Foll n (x k).1 ∧ Own β (x k).1) (hk' : Foll n (x k').1 ∧ Own β (x k').1)
    (lk : (x k).2 ≤ rowOf col X k) (lk' : (x k').2 ≤ rowOf col X k') : Y ≤ X := by
  by_contra hY
  have hY := not_le.1 hY
  have call : ∀ g, g ≠ i → Foll n (x g).1 ∧ Own β (x g).1 → (x g).2 ≤ rowOf col X g → ∃ P, Leads x β P ∧ col P = col g ∧ ∀ g', g' ≠ i → Foll n (x g').1 → col g' = col g → |(x g).1 - β| ≤ |(x g').1 - β| :=
    fun g gi hg lg => by
      have neg : gap col x Y g < 0 := by unfold gap rowOf row; unfold rowOf row at lg; linarith
      obtain ⟨β', P, hP, hPc, hw, cl, -⟩ := (V.others g gi hg.1).2 neg.ne
      rcases hw with ⟨-, hw⟩ | ⟨hw, -⟩
      · obtain rfl := own_unique hb hP.1 (tm.onCol hg.1) hg.2 hw
        exact ⟨P, hP, hPc, cl⟩
      · exact absurd hw (not_lt.2 neg.le)
  obtain ⟨P, hP, h1, h2⟩ := call k ki hk lk
  obtain ⟨P', hP', h1', h2'⟩ := call k' ki' hk' lk'
  obtain rfl := tm.lead_one hP hP'
  exact ne (SevenHaltSix.only_one tm ho hb hk.1 hk'.1 (h2 k' ki' hk'.1 (h1'.symm.trans h1)) (h2' k ki hk.1 (h1.symm.trans h1')))

/-- **A follower `i` has read a level `Y` from `X - 1/3` to `X`** and goes towards the row of the colour `a` that it takes for its own one, or `1/4` above it, and this only if it calls across. -/
def Reading (x : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (i : Fin n) (X : ℝ) (z : ℝ × ℝ) : Prop :=
  ∃ a Y γ s, Views col x i a Y ∧ (X - 1 / 3 ≤ Y ∧ Y ≤ X) ∧ (0 ≤ γ ∧ γ ≤ 1) ∧ z.2 = (x i).2 + γ * (row Y (rk (palette col) a) + s - (x i).2) ∧ s ≤ 1 / 4 ∧
    (0 < s → ∃ β p, Leads x β p ∧ col p = a ∧ ¬ Own β (x i).1 ∧ SevenLastDown.Closest x col a i β)

theorem reading_of (tm : Team x col e) (ho : ¬ Odd n) (hi : Foll n (x i).1) (hT : Turn col x i ρ z) (home : ∀ b l, Leads x b l → (x l).1 = b) (lo : ∀ a Y, Views col x i a Y → X - 1 / 3 ≤ Y)
    (up : ∀ a Y, Views col x i a Y → Y ≤ X) : z = x i ∨ Reading x col i X z := by
  rcases SevenLastDown.look_why tm ho hi hT home with h | ⟨a, Y, V, γ, s, g0, g1, ez, hs⟩
  · exact .inl h
  refine .inr ⟨a, Y, γ, s, V, ⟨lo a Y V, up a Y V⟩, ⟨g0, g1⟩, ez, ?_, fun h => ?_⟩
  · rcases hs with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> linarith
  · rcases hs with ⟨h', -⟩ | ⟨-, h'⟩ | ⟨h', -⟩
    · linarith
    · exact h'
    · linarith

theorem Reading.mix {B : ℝ} {y t γ : ℝ} (g0 : 0 ≤ γ) (g1 : γ ≤ 1) (h1 : y ≤ B) (h2 : t ≤ B) : y + γ * (t - y) ≤ B := by
  nlinarith [mul_nonneg g0 (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 h1)]

/-- The new target is at most `X - 1`, if the place is. -/
theorem Reading.ceil (R : Reading x col i X z) (h : (x i).2 ≤ X - 1) : z.2 ≤ X - 1 := by
  obtain ⟨a, Y, γ, s, V, ⟨-, y2⟩, ⟨g0, g1⟩, ez, s4, -⟩ := R
  have ra : (1 : ℝ) ≤ rk (palette col) a := by exact_mod_cast rk_pos V.mem
  rw [ez]; exact Reading.mix g0 g1 h (by unfold row; linarith)

/-- **A sunk follower stays sunk, whatever it calls**: more than `7/12` under its row it reads a later colour than its own. -/
theorem Reading.low (R : Reading x col i X z) (h : (x i).2 < rowOf col X i - 7 / 12) : z.2 < rowOf col X i - 7 / 12 := by
  obtain ⟨a, Y, γ, s, V, ⟨y1, y2⟩, ⟨g0, g1⟩, ez, s4, -⟩ := R
  have own := (abs_le.1 V.own.1).1
  have rr : (rk (palette col) (col i) : ℝ) + 1 ≤ rk (palette col) a := by
    have : rk (palette col) (col i) < rk (palette col) a := by
      by_contra hcon
      have : (rk (palette col) a : ℝ) ≤ rk (palette col) (col i) := by exact_mod_cast not_lt.1 hcon
      unfold row at own
      unfold rowOf row at h
      linarith
    exact_mod_cast this
  have u : row Y (rk (palette col) a) + s ≤ max (x i).2 (rowOf col X i - 3 / 4) := le_trans (by unfold rowOf row; linarith) (le_max_right _ _)
  rw [ez]; exact (Reading.mix g0 g1 (le_max_left _ _) u).trans_lt (max_lt h (by linarith))

/-- **A follower at or under its row for `X` stays there**, unless it calls across a leader of its own colour. -/
theorem Reading.sits (R : Reading x col i X z) (h : (x i).2 ≤ rowOf col X i) : z.2 ≤ rowOf col X i ∨ ∃ β p, Leads x β p ∧ col p = col i ∧ ¬ Own β (x i).1 ∧ SevenLastDown.Closest x col (col i) i β := by
  obtain ⟨a, Y, γ, s, V, ⟨y1, y2⟩, ⟨g0, g1⟩, ez, s4, hs⟩ := R
  have own := (abs_le.1 V.own.1).1
  have go : row Y (rk (palette col) a) + s ≤ rowOf col X i → z.2 ≤ rowOf col X i := fun u => by rw [ez]; exact Reading.mix g0 g1 h u
  rcases lt_trichotomy (rk (palette col) (col i)) (rk (palette col) a) with hr | hr | hr
  · have hr : (rk (palette col) (col i) : ℝ) + 1 ≤ rk (palette col) a := by exact_mod_cast hr
    exact .inl (go (by unfold rowOf row; linarith))
  · obtain rfl := rk_eq_of_mem (mem_palette col i) V.mem hr
    by_cases s0 : 0 < s
    · exact .inr (hs s0)
    · exact .inl (go (by unfold rowOf row; linarith))
  · have hr : (rk (palette col) a : ℝ) + 1 ≤ rk (palette col) (col i) := by exact_mod_cast hr
    exfalso
    unfold row at own
    unfold rowOf row at h
    linarith

/-- **The level is at least `X - 1/3` while a leader is at `X - 1/3` or higher**, both leaders on their base columns. -/
theorem level_ge (tm : Team x col e) (ho : ¬ Odd n) (n8 : 8 ≤ n) (hW : ¬ ∃ H, WaitX x H) (hH : ¬ ∃ H, HomeX x H) (home : ∀ b l, Leads x b l → (x l).1 = b) (hi : Foll n (x i).1) (hT : Turn col x i ρ z)
    (hq : Leads x b q) (high : X - 1 / 3 ≤ (x q).2) (ceil : ∀ f, Foll n (x f).1 → (x f).2 ≤ X - 1) : z = x i ∨ ∀ a Y, Views col x i a Y → X - 1 / 3 ≤ Y := by
  rcases SevenLastBadInside.gate tm hW hH hi hT with h | ⟨c, hc, cf, Ξ, hS⟩
  · exact .inl h
  refine .inr fun a Y V => ?_
  have h1 := lead_le tm ho hq hc hS
  have hY := same_level tm ho n8 home V hc cf hS fun f hf => by linarith [ceil f hf]
  linarith

/-- The depth of the signal point of `j` for its own rank under the reading. -/
def deep (x : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (b' : ℝ) (j : Fin n) : ℝ := ptS x col b' j (rk (palette col) (col j))

/-- **One look of a mark while `l'` is off its base column and `l` is not strictly inside.**  `l'` is at `φ` or higher; a follower `f` of the half of `l'` is not above its row, and if the mark is of this half too, a follower `q` of the half of `l` is `0` to `1/4` above its row; then the level is `X`.
A mark of the half of `l` is not called.  One of the half of `l'` is not called for a later rank than its own, if `l'` is not lower than its signal point under `X`. -/
theorem look_inside (tm : Team x col e) (ho : ¬ Odd n) (hW : ¬ ∃ H, WaitX x H) (hH : ¬ ∃ H, HomeX x H) (hl : Leads x b l) (hl' : Leads x b' l') (held : 0 ≤ offs b (x l).1) (hφ : φ ≤ (x l').2) (high : X - 1 / 3 ≤ φ)
    (off' : (x l').1 ≠ b') (hf : Foll n (x f).1 ∧ Own b' (x f).1) (fi : f ≠ i) (lf : (x f).2 ≤ rowOf col X f) 
    (hi : Foll n (x i).1) (bi : Band col X i (x i).2) (kin : Own b (x i).1 ∨ (Own b' (x i).1 ∧ X - deep x col b' i ≤ φ ∧ ∃ q, q ≠ i ∧ (Foll n (x q).1 ∧ Own b (x q).1) ∧ Band col X q (x q).2)) (hT : Turn col x i ρ z) : Band col X i z.2 := by
  -- `l` is on no signal point
  have nosig : ∀ {g Ξ k}, Foll n (x g).1 → Own b (x g).1 → 1 ≤ k → k ≤ (palette col).card → x l ≠ sig n (palette col).card b Ξ (x g).1 k := fun {g Ξ k} hg og k1 k2 h => by
    have h1 := (SevenRowGroups.sig_point (Ξ := Ξ) tm.n5 ho hl.1 (tm.onCol hg) og hg k1 k2).1
    rw [← h] at h1
    exact absurd held (not_le.2 h1)
  rcases SevenSeenService.foll_look tm hW hH hi hT with rfl | home | ⟨β, p, hP, hown, Ξ, k, k1, k2, hs, oth, -, z1, z2⟩
  · exact bi
  · exact absurd (home b' l' hl') off'
  rcases kin with oi | ⟨oi, kin, q, qi, hq, bq⟩
  · obtain rfl := own_unique hl.1 hP.1 (tm.onCol hi) oi hown
    obtain rfl := tm.lead_one hl hP
    exact absurd hs (nosig hi oi k1 k2)
  obtain rfl := own_unique hl'.1 hP.1 (tm.onCol hi) oi hown
  obtain rfl := tm.lead_one hl' hP
  rcases SevenLastBadInside.gate tm hW hH hi hT with rfl | ⟨c, hc, cf, Z, hS⟩
  · exact bi
  have l1 := lead_le tm ho hl' hc hS
  have rq := SevenLastBadInside.rank_ge col q
  have rf := SevenLastBadInside.rank_ge col f
  obtain ⟨q1, q2⟩ := bq
  -- the level of the view is `X`
  have both : (x q).2 = rowOf col (Z + (x i).2) q ∧ ((x f).2 = rowOf col (Z + (x i).2) f ∨ rowOf col (Z + (x i).2) f < (x f).2) := by
    rcases hS with hI | hI
    · constructor
      · rcases svc_foll (cf q qi hq.1) hq.1 hI with h | h | ⟨β, p, hp, op, h, -⟩
        · unfold rowOf row at q2; linarith
        · exact h
        · obtain rfl := own_unique hl.1 hp.1 (tm.onCol hq.1) hq.2 op
          obtain rfl := tm.lead_one hl hp
          exact absurd h (nosig hq.1 hq.2 (rk_pos (mem_palette col q)) (rk_le _ _))
      · rcases svc_foll (cf f fi hf.1) hf.1 hI with h | h | ⟨-, -, -, -, -, h, -⟩
        · unfold rowOf row at lf; linarith
        · exact .inl h
        · exact .inr h
    · have all : ∀ q ∈ Shown x c (x i).2, Foll n q.1.1 → Right (palette col) Z q := by
        rcases hI.2 b' hl'.1 _ (Shown.mem l') hl'.2 with ⟨-, h, -⟩ | h | ⟨h, -⟩ | ⟨h, -⟩
        · exact absurd h off'
        · exact absurd (congrArg Prod.fst h) off'
        · exact absurd h off'
        · exact h
      have on : ∀ g, g ≠ i → Foll n (x g).1 → (x g).2 = rowOf col (Z + (x i).2) g := fun g gi fg => by
        have h : (x g).2 - (x i).2 = Z - ((rk (palette col) (c g) : ℝ) + 1 / 2) := all _ (Shown.mem g) fg
        rw [cf g gi fg] at h
        unfold rowOf row; linarith
      exact ⟨on q qi hq.1, .inl (on f fi hf.1)⟩
  obtain ⟨c1, c2⟩ := both
  have c3 : X ≤ Z + (x i).2 := by unfold rowOf row at c1 q1; linarith
  have c4 : (x f).2 = rowOf col X f := by
    unfold rowOf row at c2 lf ⊢
    rcases c2 with h | h <;> linarith
  -- so is the reading of the signal
  obtain ⟨-, s2, -, -⟩ := SevenRowGroups.sig_point (Ξ := Ξ) tm.n5 ho hl'.1 (tm.onCol hi) oi hi k1 k2
  rw [← hs] at s2
  obtain rfl : Ξ = X := by
    rcases oth f hf.1 hf.2 fi with h | h
    · unfold rowOf row at lf; linarith
    · unfold rowOf row at h c4; linarith
  have kr : k ≤ rk (palette col) (col i) := by
    by_contra hk
    have h1 := (SevenLastHomeInside.signs_of tm ho hl'.1).turn i (mem_half.2 ⟨hi, oi⟩) _ k (rk_pos (mem_palette col i)) k2 (not_le.1 hk)
    have h2 : (x l').2 = Ξ - ptS x col b' i k := by
      rw [hs]; unfold ptS sig; simp only; ring
    unfold deep at kin
    linarith
  have kr : (k : ℝ) ≤ rk (palette col) (col i) := by exact_mod_cast kr
  obtain ⟨i1, i2⟩ := bi
  exact ⟨by unfold rowOf row; unfold row at z1; linarith, z2.trans i2⟩

end view

/-! ## 2. One event of the followers -/

section event

open SevenOver (HomeX)
open SevenSpan (plc tgt)
open SevenMixed (Duo Snd)
open SevenLastFalls (Views)
open SevenSeenService (halfOf mem_half)
open SevenLooseBreak (Low Opn)
open SevenLoosePending (team_le)
open SevenLooseHalt (inner_of)
open SevenRowGroups (offs_base)
open SevenLastManyEightRest (Blind Off)
open SevenLastHomeInPerchThree (Up Held Sight3 Aims Sunk2 OneUp row_deep shut_of)
open SevenLastHomeInFallen (Band Firm Pair Mark Marked firm_at held_next lead_stays look_mark read_near shut_marks)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' X φ : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f g i j k p q : Fin w.1.n} {t T : ℕ}

/-- `k` has the colour of `l'` and is the closest follower of this colour to the base `b'` of `l'`. -/
def Nearest (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' : ℝ) (l' k : Fin w.1.n) (t : ℕ) : Prop :=
  w.1.col k = w.1.col l' ∧ ∀ k', k' ≠ k → Inner w.1.n (plc r α c t k').1 → w.1.col k' = w.1.col k → |(plc r α c t k).1 - b'| ≤ |(plc r α c t k').1 - b'|

/-- **The followers that are followed**: the companions `f`, `g` in the half of `l'`, not above their rows for `X`, with targets more than `7/12` under them; no follower or target above `X - 1`; and each follower of the half of `l` at or under its row for `X` with its target,
but for the one that `l'` may call across (`Nearest`).  The colour of `l` is free. -/
structure Crew (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l' f g : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop where
  inf : Inner w.1.n (plc r α c t f).1 ∧ Own b' (plc r α c t f).1
  ing : Inner w.1.n (plc r α c t g).1 ∧ Own b' (plc r α c t g).1
  ne : f ≠ g
  ceil : ∀ k, Inner w.1.n (plc r α c t k).1 → (plc r α c t k).2 ≤ X - 1 ∧ (tgt r α c t k).2 ≤ X - 1
  af : Aims r α c X f t
  ag : Aims r α c X g t
  sits : ∀ k, Inner w.1.n (plc r α c t k).1 → Own b (plc r α c t k).1 → ((plc r α c t k).2 ≤ rowOf w.1.col X k ∧ (tgt r α c t k).2 ≤ rowOf w.1.col X k) ∨ Nearest r α c b' l' k t

/-- Two followers of the half of `l` are not above their rows. -/
theorem Crew.two (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) (n8 : 8 ≤ w.1.n) (S : Crew r α c b b' l' f g X t) :
    ∃ k k', k ≠ k' ∧ (Foll w.1.n (plc r α c t k).1 ∧ Own b (plc r α c t k).1) ∧ (Foll w.1.n (plc r α c t k').1 ∧ Own b (plc r α c t k').1) ∧ (plc r α c t k).2 ≤ rowOf w.1.col X k ∧ (plc r α c t k').2 ≤ rowOf w.1.col X k' := by
  have h3 := SevenLateSignals.half_three tm D.even n8 (D.lead t).1
  obtain ⟨B, hB⟩ : ∃ B, B = (halfOf (plc r α c t) b).filter fun k => ¬ (plc r α c t k).2 ≤ rowOf w.1.col X k := ⟨_, rfl⟩
  have one : B.card ≤ 1 := Finset.card_le_one.2 fun k hk k' hk' => by
    rw [hB] at hk hk'
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hk
    obtain ⟨h1', h2'⟩ := Finset.mem_filter.1 hk'
    obtain ⟨a1, a2⟩ := mem_half.1 h1
    obtain ⟨a1', a2'⟩ := mem_half.1 h1'
    obtain ⟨c1, c2⟩ := (S.sits k (inner_of tm a1) a2).resolve_left fun h => h2 h.1
    obtain ⟨c1', c2'⟩ := (S.sits k' (inner_of tm a1') a2').resolve_left fun h => h2' h.1
    by_contra ne
    exact ne (SevenHaltSix.only_one tm D.even (D.lead' t).1 a1 a1' (c2 k' (Ne.symm ne) (inner_of tm a1') (c1'.trans c1.symm)) (c2' k ne (inner_of tm a1) (c1.trans c1'.symm)))
  have h4 : 1 < (halfOf (plc r α c t) b \ B).card := by
    have := Finset.le_card_sdiff B (halfOf (plc r α c t) b)
    omega
  obtain ⟨k, hk, k', hk', ne⟩ := Finset.one_lt_card.1 h4
  have key : ∀ {k}, k ∈ halfOf (plc r α c t) b \ B → k ∈ halfOf (plc r α c t) b ∧ (plc r α c t k).2 ≤ rowOf w.1.col X k := fun {k} hk => by
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hk
    refine ⟨h1, ?_⟩
    by_contra h
    exact h2 (by rw [hB]; exact Finset.mem_filter.2 ⟨h1, h⟩)
  exact ⟨k, k', ne, mem_half.1 (key hk).1, mem_half.1 (key hk').1, (key hk).2, (key hk').2⟩

/-- **One event of the followers.**  `rd`: a follower that looks does not aim higher than its place; or both leaders are on their base columns and each level that it can read is at least `X - 1/3`. -/
theorem Crew.next (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (S : Crew r α c b b' l' f g X t)
    (rd : ∀ i, Inner w.1.n (plc r α c t i).1 → r.Looks t i → (tgt r α c (t + 1) i).2 ≤ (plc r α c t i).2 ∨
      ((∀ β P, Leads (plc r α c t) β P → (plc r α c t P).1 = β) ∧ Team (plc r α c t) w.1.col e ∧ ∀ a Y, Views w.1.col (plc r α c t) i a Y → X - 1 / 3 ≤ Y)) : Crew r α c b b' l' f g X (t + 1) := by
  have look : ∀ i, Inner w.1.n (plc r α c t i).1 → r.Looks t i → (tgt r α c (t + 1) i).2 ≤ (plc r α c t i).2 ∨ Reading (plc r α c t) w.1.col i X (tgt r α c (t + 1) i) := fun i hi hl => by
    rcases rd i hi hl with h | ⟨home, tm, lo⟩
    · exact .inl h
    refine (reading_of tm D.even hi.foll (D.look hl).2.2 home lo fun a Y V => ?_).imp (fun h => by rw [h]) id
    by_cases h : f = i ∨ g = i
    · obtain ⟨k, k', ne, hk, hk', lk, lk'⟩ := S.two D tm n8
      have oi : Own b' (plc r α c t i).1 := by
        rcases h with rfl | rfl
        exacts [S.inf.2, S.ing.2]
      have ni : ∀ {k}, Foll w.1.n (plc r α c t k).1 ∧ Own b (plc r α c t k).1 → k ≠ i := fun hk h => by
        subst h; exact D.ne (own_unique (D.lead t).1 (D.lead' t).1 (tm.onCol hk.1) hk.2 oi)
      exact level_le tm D.even V (D.lead t).1 ne (ni hk) (ni hk') hk hk' lk lk'
    · obtain ⟨h1, h2⟩ := not_or.1 h
      exact level_le tm D.even V (D.lead' t).1 S.ne h1 h2 ⟨S.inf.1.foll, S.inf.2⟩ ⟨S.ing.1.foll, S.ing.2⟩ S.af.1 S.ag.1
  have aims : ∀ k, Inner w.1.n (plc r α c t k).1 → Aims r α c X k t → Aims r α c X k (t + 1) := fun k hk A => by
    rcases D.one t k with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, e0, e1, -⟩
    · exact ⟨by rw [e1, SevenOver.part_snd]; exact Reading.mix g0 g1 A.1 (by linarith [A.2]), by rw [e2]; exact A.2⟩
    have lk : (plc r α c t k).2 < rowOf w.1.col X k - 7 / 12 := by rw [← e0]; exact A.2
    refine ⟨by rw [e1]; exact A.1, ?_⟩
    rcases look k hk hl with h | h
    · exact h.trans_lt lk
    · exact h.low lk
  have col : ∀ {k}, Inner w.1.n (plc r α c t k).1 → (plc r α c (t + 1) k).1 = (plc r α c t k).1 := fun hk => D.column (t + 1) hk
  refine ⟨⟨D.inner _ S.inf.1, by rw [col S.inf.1]; exact S.inf.2⟩, ⟨D.inner _ S.ing.1, by rw [col S.ing.1]; exact S.ing.2⟩, S.ne, fun k hk => ?_, aims f S.inf.1 S.af, aims g S.ing.1 S.ag, fun k hk ok => ?_⟩
  · have hk := D.inner t hk
    obtain ⟨a1, a2⟩ := S.ceil k hk
    rcases D.one t k with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, e0, e1, -⟩
    · exact ⟨by rw [e1, SevenOver.part_snd]; exact Reading.mix g0 g1 a1 a2, by rw [e2]; exact a2⟩
    refine ⟨by rw [e1]; exact a1, ?_⟩
    rcases look k hk hl with h | h
    · exact h.trans a1
    · exact h.ceil a1
  · have hk := D.inner t hk
    rw [col hk] at ok
    have near : Nearest r α c b' l' k t → Nearest r α c b' l' k (t + 1) := fun ⟨h1, h2⟩ => ⟨h1, fun k' ne hk' hc => by
      have hk' := D.inner t hk'
      rw [col hk, col hk']; exact h2 k' ne hk' hc⟩
    rcases S.sits k hk ok with ⟨a1, a2⟩ | h
    swap
    · exact .inr (near h)
    rcases D.one t k with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, e0, e1, -⟩
    · exact .inl ⟨by rw [e1, SevenOver.part_snd]; exact Reading.mix g0 g1 a1 a2, by rw [e2]; exact a2⟩
    rcases look k hk hl with h | h
    · exact .inl ⟨by rw [e1]; exact a1, h.trans a1⟩
    rcases h.sits a1 with h | ⟨β, P, hP, hc, hw, cl⟩
    · exact .inl ⟨by rw [e1]; exact a1, h⟩
    rcases D.third hP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd ok hw
    · exact .inr (near ⟨hc.symm, fun k' ne hk' hc' => cl k' ne hk'.foll hc'⟩)

/-- **What a follower can read while some leader is at `X - 1/3` or higher.** -/
theorem up_reads (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (ht : t ≤ T) (hH : ¬ ∃ H, HomeX (plc r α c t) H) (ceil : ∀ k, Inner w.1.n (plc r α c t k).1 → (plc r α c t k).2 ≤ X - 1)
    (U : ∃ β q, Leads (plc r α c t) β q ∧ X - 1 / 3 ≤ (plc r α c t q).2) (hi : Inner w.1.n (plc r α c t i).1) (hl : r.Looks t i) : (tgt r α c (t + 1) i).2 ≤ (plc r α c t i).2 ∨
      ((∀ β P, Leads (plc r α c t) β P → (plc r α c t P).1 = β) ∧ Team (plc r α c t) w.1.col e ∧ ∀ a Y, Views w.1.col (plc r α c t) i a Y → X - 1 / 3 ≤ Y) := by
  have D := O.duo
  obtain ⟨β₀, q, hq, high⟩ := U
  obtain ⟨-, -, hT⟩ := D.look hl
  by_cases out : ∃ β p, Leads (plc r α c t) β p ∧ 0 < offs β (plc r α c t p).1
  · obtain ⟨β, p, hp, h⟩ := out
    exact .inl (by rw [SevenLastInsideOld.out_still O ht hi hT hp h])
  have tm := team_le D fun β p hp => not_lt.1 fun h => out ⟨β, p, hp, h⟩
  by_cases hz : tgt r α c (t + 1) i = plc r α c t i
  · exact .inl (by rw [hz])
  by_cases home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β
  · exact .inr ⟨home, tm, (level_ge tm D.even n8 (O.no_wait ht) hH home hi.foll hT hq high (fun f hf => ceil f (inner_of tm hf))).resolve_left hz⟩
  · push Not at home
    obtain ⟨-, -, -, -, -, -, h⟩ := SevenLateSignals.gate_both tm (by omega) D.even (O.no_wait ht) hH hi.foll hT hz home
    exact .inl h

/-! ## 3. Two marks from the start -/

/-- The depth of the signal point does not change. -/
theorem deep_at (D : Duo r α c e b b' l l') (hj : Inner w.1.n (plc r α c t j).1) (t' : ℕ) : deep (plc r α c t') w.1.col b' j = deep (plc r α c t) w.1.col b' j := by
  unfold deep SevenLastHomeInside.ptS; rw [D.column t' hj]

/-- **`l'` is up at `φ`**: at `φ` or higher with its target, `X - 1/3 ≤ φ`; `l` does not go inside from `2/5` or farther out; the mark `q` is in the half of `l`, and `p` is so too, or `φ` is not lower than its signal point under `X`. -/
structure Rises (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' p q : Fin w.1.n) (X φ : ℝ) (t : ℕ) : Prop where
  up : Up r α c b' (φ + 1 / 3) l' t
  high : X - 1 / 3 ≤ φ
  rim : 2 / 5 ≤ offs b (plc r α c t l).1 → 2 / 5 ≤ offs b (tgt r α c t l).1
  oq : Own b (plc r α c t q).1
  op : Own b (plc r α c t p).1 ∨ (Own b' (plc r α c t p).1 ∧ X - deep (plc r α c t) w.1.col b' p ≤ φ)

/-- **The state with two marks `p`, `q` of different colours**: `l` is not strictly inside; `l'` is up at `φ`, or it is not strictly inside either. -/
structure Moored (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' f g p q : Fin w.1.n) (X φ : ℝ) (t : ℕ) : Prop where
  crew : Crew r α c b b' l' f g X t
  held : Held r α c b l t
  lead' : Rises r α c b b' l l' p q X φ t ∨ Held r α c b' l' t
  mp : Mark r α c X p t
  mq : Mark r α c X q t
  ne : w.1.col p ≠ w.1.col q

theorem Moored.pair (S : Moored r α c b b' l l' f g p q X φ t) : Pair (plc r α c t) w.1.col X p q := ⟨S.mp.inn.foll, S.mq.inn.foll, S.ne, S.mp.place, S.mq.place⟩

theorem Moored.no_home (S : Moored r α c b b' l l' f g p q X φ t) : ¬ ∃ H, HomeX (plc r α c t) H := by
  rintro ⟨H, h, -⟩
  exact S.pair.apart ((h p S.mp.inn).trans (h q S.mq.inn).symm)

/-- What the leaders see while `l'` is up at `φ`. -/
theorem Moored.sight (D : Duo r α c e b b' l l') (S : Moored r α c b b' l l' f g p q X φ t) (R : Rises r α c b b' l l' p q X φ t) : Sight3 r α c (φ + 1 / 3) t :=
  ⟨fun k hk => by linarith [(S.crew.ceil k hk).1, R.high], ⟨f, S.crew.inf.1, by linarith [S.crew.af.1, row_deep (w := w) X f, R.high]⟩, ⟨p, q, S.mp.inn, S.mq.inn, S.ne⟩, ⟨b', l', D.lead' t, R.up.high.1, R.up.inn⟩⟩

/-- One event of a mark, from its look. -/
theorem mark_next (D : Duo r α c e b b' l l') (m : Mark r α c X p t) (look : r.Looks t p → Band w.1.col X p (tgt r α c (t + 1) p).2) : Mark r α c X p (t + 1) := by
  have mix' : ∀ {B u v γ : ℝ}, 0 ≤ γ → γ ≤ 1 → B ≤ u → B ≤ v → B ≤ u + γ * (v - u) := fun g0 g1 h1 h2 => by
    nlinarith [mul_nonneg g0 (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 h1)]
  rcases D.one t p with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, e0, e1, hT⟩
  · exact ⟨D.inner _ m.inn, by rw [e1, SevenOver.part_snd]; exact ⟨mix' g0 g1 m.place.1 m.aim.1, Reading.mix g0 g1 m.place.2 m.aim.2⟩, by rw [e2]; exact m.aim, firm_at D m.inn m.firm _⟩
  · exact ⟨D.inner _ m.inn, by rw [e1]; exact m.place, look hl, firm_at D m.inn m.firm _⟩

/-- **One event of the state with two marks**: the state again, or `l'` has left its base outwards. -/
theorem Moored.next (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (ht : t ≤ T) (S : Moored r α c b b' l l' f g p q X φ t) :
    Moored r α c b b' l l' f g p q X φ (t + 1) ∨ ∃ Y, Off r α c b b' Y l l' f (t + 1) := by
  have D := O.duo
  have hH := S.no_home
  have M := S.pair
  have C := S.crew
  have ndist : ∀ {k k'}, Aims r α c X k t → Mark r α c X k' t → k ≠ k' := fun A M h => by
    subst h; linarith [A.2, M.aim.1]
  have col : ∀ {k}, Inner w.1.n (plc r α c t k).1 → (plc r α c (t + 1) k).1 = (plc r α c t k).1 := fun hk => D.column (t + 1) hk
  have tm : ¬ (∃ β P, Leads (plc r α c t) β P ∧ 0 < offs β (plc r α c t P).1) → Team (plc r α c t) w.1.col e := fun out => team_le D fun β P hP => not_lt.1 fun h => out ⟨β, P, hP, h⟩
  have on : ∀ {β P}, Leads (plc r α c t) β P → 0 ≤ offs β (plc r α c t P).1 → ¬ (∃ β P, Leads (plc r α c t) β P ∧ 0 < offs β (plc r α c t P).1) → (plc r α c t P).1 = β := fun {β P} hP h0 out => by
    have hb := SevenRowGroups.ne_zero D.n5 D.even hP.1
    exact SevenReturns.offs_inj hb (by rw [offs_base hb]; exact le_antisymm (not_lt.1 fun h => out ⟨β, P, hP, h⟩) h0)
  -- a mark that looks
  have look : ∀ p q, Mark r α c X p t → Pair (plc r α c t) w.1.col X p q → (¬ (∃ β P, Leads (plc r α c t) β P ∧ 0 < offs β (plc r α c t P).1) → (plc r α c t l').1 ≠ b' → r.Looks t p → Band w.1.col X p (tgt r α c (t + 1) p).2) →
      Mark r α c X p (t + 1) := fun p q m M ins => mark_next D m fun hl => by
    by_cases out : ∃ β P, Leads (plc r α c t) β P ∧ 0 < offs β (plc r α c t P).1
    · obtain ⟨β, P, hP, h⟩ := out
      rw [SevenLastInsideOld.out_still O ht m.inn (D.look hl).2.2 hP h]; exact m.place
    by_cases h' : (plc r α c t l').1 = b'
    · have home : ∀ β P, Leads (plc r α c t) β P → (plc r α c t P).1 = β := fun β P hP => by
        rcases D.third hP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [on hP S.held.1 out, h']
      exact look_mark (tm out) D.even n8 (O.no_wait ht) hH home M m.firm (fun k hk => (C.ceil k (inner_of (tm out) hk)).1) C.ne C.inf.1.foll C.ing.1.foll (D.lead' t).1
        C.inf.2 C.ing.2 (ndist C.af m) (ndist C.ag m) C.af.1 C.ag.1 (D.look hl).2.2
    · exact ins out h' hl
  rcases S.lead' with R | H'
  · -- `l'` is up
    have V := S.sight D R
    obtain ⟨⟨u1, u2⟩, u3, u4⟩ := R.up
    have hφ : φ ≤ (plc r α c t l').2 := by linarith
    have C' := C.next D n8 fun i hi hl => up_reads O n8 ht hH (fun k hk => (C.ceil k hk).1) ⟨b', l', D.lead' t, R.high.trans hφ⟩ hi hl
    have ins : ∀ p, Mark r α c X p t → (Own b (plc r α c t p).1 ∨ (Own b' (plc r α c t p).1 ∧ X - deep (plc r α c t) w.1.col b' p ≤ φ ∧ ∃ q, q ≠ p ∧ (Foll w.1.n (plc r α c t q).1 ∧ Own b (plc r α c t q).1) ∧ Band w.1.col X q (plc r α c t q).2)) →
        ¬ (∃ β P, Leads (plc r α c t) β P ∧ 0 < offs β (plc r α c t P).1) → (plc r α c t l').1 ≠ b' → r.Looks t p → Band w.1.col X p (tgt r α c (t + 1) p).2 := fun p m kin out off' hl =>
      look_inside (tm out) D.even (O.no_wait ht) hH (D.lead t) (D.lead' t) S.held.1 hφ R.high off' ⟨C.inf.1.foll, C.inf.2⟩ (ndist C.af m) C.af.1 m.inn.foll m.place kin (D.look hl).2.2
    have mp := look p q S.mp M (ins p S.mp (R.op.imp id fun ⟨h1, h2⟩ => ⟨h1, h2, q, fun h => S.ne (by rw [h]), ⟨S.mq.inn.foll, R.oq⟩, S.mq.place⟩))
    have mq := look q p S.mq M.symm (ins q S.mq (.inl R.oq))
    have held := S.held.next O.symm ht V
    have rim := V.rim D.symm R.rim
    rcases R.up.next O ht V with h | ⟨a1, a2, a3⟩ | ⟨-, -, h⟩
    · refine .inl ⟨C', held, .inl ⟨h, R.high, rim, by rw [col S.mq.inn]; exact R.oq, ?_⟩, mp, mq, S.ne⟩
      rw [col S.mp.inn, deep_at D S.mp.inn]; exact R.op
    · have := row_deep (w := w) X f
      have := R.high
      exact .inr ⟨_, a1, rim, C'.inf.1, ⟨by linarith [C'.af.1], by linarith [C'.af.2]⟩, .inl ⟨rfl, a3⟩⟩
    · exact .inl ⟨C', held, .inr h, mp, mq, S.ne⟩
  · -- both leaders are home or outside
    have home : ¬ (∃ β P, Leads (plc r α c t) β P ∧ 0 < offs β (plc r α c t P).1) → ∀ β P, Leads (plc r α c t) β P → (plc r α c t P).1 = β := fun out β P hP => by
      rcases D.third hP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [on hP S.held.1 out, on hP H'.1 out]
    have C' := C.next D n8 fun i hi hl => by
      by_cases out : ∃ β P, Leads (plc r α c t) β P ∧ 0 < offs β (plc r α c t P).1
      · obtain ⟨β, P, hP, h⟩ := out
        exact .inl (by rw [SevenLastInsideOld.out_still O ht hi (D.look hl).2.2 hP h])
      · exact .inr ⟨home out, tm out, fun a Y V => by linarith [(read_near M V C.ne C.inf.1.foll C.ing.1.foll C.af.1 C.ag.1).1]⟩
    have no : ∀ p, ¬ (∃ β P, Leads (plc r α c t) β P ∧ 0 < offs β (plc r α c t P).1) → (plc r α c t l').1 ≠ b' → r.Looks t p → Band w.1.col X p (tgt r α c (t + 1) p).2 := fun p out h => absurd (on (D.lead' t) H'.1 out) h
    have good : ∀ {β P}, Leads (plc r α c t) β P → Snd w.1.col (plc r α c t) P → r.Looks t P → (tgt r α c (t + 1) P).1 = β := fun {β P} hP hS hl => by
      have out : ¬ ∃ β P, Leads (plc r α c t) β P ∧ 0 < offs β (plc r α c t P).1 := by
        rintro ⟨β', P', hP', h⟩
        exact SevenMixed.out_not_snd hP' h (SevenRowGroups.ne_zero D.n5 D.even hP'.1) P hS
      exact lead_stays (tm out) D.even (O.no_wait ht) (home out) M (fun k hk => (C.ceil k (inner_of (tm out) hk)).1) hP (D.look hl).2.2 hS
    exact .inl ⟨C', held_next D.symm hH S.held (good (D.lead t)), .inr (held_next D hH H' (good (D.lead' t))), look p q S.mp M (no p), look q p S.mq M.symm (no q), S.ne⟩

/-- **Both companions sunk: every view is blind.** -/
theorem Moored.blind (D : Duo r α c e b b' l l') (S : Moored r α c b b' l l' f g p q X φ t) (L : Sunk2 r α c X f g t) : Blind r α c t := by
  by_cases out : ∃ β P, Leads (plc r α c t) β P ∧ 0 < offs β (plc r α c t P).1
  · exact .inl out
  have tm : Team (plc r α c t) w.1.col e := team_le D fun β P hP => not_lt.1 fun h => out ⟨β, P, hP, h⟩
  have C := S.crew
  rcases S.lead' with R | H'
  · exact .inr (shut_of tm D.even (D.lead' t) (by linarith [R.up.high.1, R.high]) C.ne C.inf.1.foll C.ing.1.foll L.1 L.2)
  refine .inr (shut_marks tm D.even (fun β P hP => ?_) S.pair C.ne C.inf.1.foll C.ing.1.foll L.1 L.2)
  have h1 : offs β (plc r α c t P).1 ≤ 0 := not_lt.1 fun h => out ⟨β, P, hP, h⟩
  rcases D.third hP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact SevenReturns.offs_inj D.b0 (by rw [offs_base D.b0]; exact le_antisymm h1 S.held.1)
  · exact SevenReturns.offs_inj D.b0' (by rw [offs_base D.b0']; exact le_antisymm h1 H'.1)

/-! ## 4. The state without marks -/

/-- **The state that is followed without marks**: `SevenLastHomeInPerchThree.State` with `Crew` for its followers, so that nothing is said of the colour of `l`. -/
structure Watch (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' f g : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop where
  crew : Crew r α c b b' l' f g X t
  hues : ∃ k k', Inner w.1.n (plc r α c t k).1 ∧ Inner w.1.n (plc r α c t k').1 ∧ w.1.col k ≠ w.1.col k'
  rim : 2 / 5 ≤ offs b (plc r α c t l).1 → 2 / 5 ≤ offs b (tgt r α c t l).1
  rim' : 2 / 5 ≤ offs b' (plc r α c t l').1 → 2 / 5 ≤ offs b' (tgt r α c t l').1
  lead : Up r α c b X l t ∨ Held r α c b l t
  lead' : Up r α c b' X l' t ∨ Held r α c b' l' t

theorem Watch.sight (S : Watch r α c b b' l l' f g X t) (U : ∃ β q, Leads (plc r α c t) β q ∧ Up r α c β X q t) : Sight3 r α c X t := by
  obtain ⟨β, q, hq, U⟩ := U
  exact ⟨fun k hk => (S.crew.ceil k hk).1, ⟨f, S.crew.inf.1, S.crew.af.1.trans (row_deep X f)⟩, S.hues, ⟨β, q, hq, U.high.1, U.inn⟩⟩

/-- Both companions sunk and a leader up: every view is blind. -/
theorem Watch.blind (D : Duo r α c e b b' l l') (S : Watch r α c b b' l l' f g X t) (U : ∃ β q, Leads (plc r α c t) β q ∧ Up r α c β X q t) (L : Sunk2 r α c X f g t) : Blind r α c t := by
  by_cases out : ∃ β p, Leads (plc r α c t) β p ∧ 0 < offs β (plc r α c t p).1
  · exact .inl out
  obtain ⟨β, q, hq, U⟩ := U
  exact .inr (shut_of (team_le D fun β p hp => not_lt.1 fun h => out ⟨β, p, hp, h⟩) D.even hq U.high.1 S.crew.ne S.crew.inf.1.foll S.crew.ing.1.foll L.1 L.2)

/-- **One event while a leader is up** (as `SevenLastHomeInPerchThree.State.next`, for any colour of `l`). -/
theorem Watch.next (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (ht : t ≤ T) (S : Watch r α c b b' l l' f g X t) (U : OneUp r α c b b' X l l' t) :
    (Watch r α c b b' l l' f g X (t + 1) ∧ (OneUp r α c b b' X l l' (t + 1) ∨ ¬ Sunk2 r α c X f g (t + 1))) ∨
      (∃ Y, Off r α c b b' Y l l' f (t + 1)) ∨ ∃ Y, Off r α c b' b Y l' l f (t + 1) := by
  have D := O.duo
  have V := S.sight (U.ex D)
  have C' := S.crew.next D n8 fun i hi hl => up_reads O n8 ht V.no_home V.ceil (by obtain ⟨β, q, hq, U⟩ := U.ex D; exact ⟨β, q, hq, U.high.1⟩) hi hl
  have rim := V.rim D.symm S.rim
  have rim' := V.rim D S.rim'
  have hues : ∃ k k', Inner w.1.n (plc r α c (t + 1) k).1 ∧ Inner w.1.n (plc r α c (t + 1) k').1 ∧ w.1.col k ≠ w.1.col k' := by
    obtain ⟨k, k', h1, h2, h3⟩ := S.hues
    exact ⟨k, k', D.inner _ h1, D.inner _ h2, h3⟩
  have low : ∀ {Y}, X - 1 / 3 ≤ Y → (plc r α c (t + 1) f).2 < Y - 3 / 4 ∧ (tgt r α c (t + 1) f).2 < Y - 3 / 4 := fun h => by
    have := row_deep (w := w) X f
    exact ⟨by linarith [C'.af.1], by linarith [C'.af.2]⟩
  have called : ∀ p, Snd w.1.col (plc r α c t) p → plc r α c (t + 1) = plc r α c t → ¬ Sunk2 r α c X f g (t + 1) := fun p hS e1 L => by
    unfold Sunk2 at L
    rw [e1] at L
    exact (S.blind D (U.ex D) L).not_snd D p hS
  have st : ∀ {β β' : ℝ} {p p' : Fin w.1.n}, Opn r α c e β β' p p' T → Up r α c β' X p' t ∨ Held r α c β' p' t → Up r α c β' X p' (t + 1) ∨
      ((0 < offs β' (plc r α c (t + 1) p').1 ∧ 0 < offs β' (tgt r α c (t + 1) p').1) ∧ X - 1 / 3 ≤ (plc r α c (t + 1) p').2 ∧ (tgt r α c (t + 1) p').2 = (plc r α c (t + 1) p').2) ∨
      (Held r α c β' p' (t + 1) ∧ (Up r α c β' X p' t → ¬ Sunk2 r α c X f g (t + 1))) := fun {β β' p p'} O' h => by
    by_cases hU : Up r α c β' X p' t
    · rcases hU.next O' ht V with h | h | ⟨h1, h2, h3⟩
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr ⟨h3, fun _ => called _ h1 h2⟩)
    · exact .inr (.inr ⟨(h.resolve_left hU).next O' ht V, fun h => absurd h hU⟩)
  rcases st O S.lead' with a | ⟨a1, a2, a3⟩ | ⟨a, a'⟩
  · rcases st O.symm S.lead with d | ⟨d1, d2, d3⟩ | ⟨d, -⟩
    · exact .inl ⟨⟨C', hues, rim, rim', .inl d, .inl a⟩, .inl (.inr a)⟩
    · exact .inr (.inr ⟨_, d1, rim', C'.inf.1, low d2, .inl ⟨rfl, d3⟩⟩)
    · exact .inl ⟨⟨C', hues, rim, rim', .inr d, .inl a⟩, .inl (.inr a)⟩
  · exact .inr (.inl ⟨_, a1, rim, C'.inf.1, low a2, .inl ⟨rfl, a3⟩⟩)
  · rcases st O.symm S.lead with d | ⟨d1, d2, d3⟩ | ⟨d, d'⟩
    · exact .inl ⟨⟨C', hues, rim, rim', .inl d, .inr a⟩, .inl (.inl d)⟩
    · exact .inr (.inr ⟨_, d1, rim', C'.inf.1, low d2, .inl ⟨rfl, d3⟩⟩)
    · exact .inl ⟨⟨C', hues, rim, rim', .inr d, .inr a⟩, .inr (U.elim d' a')⟩

/-- **`Fallen` for any colour of `l`**: both leaders called down, neither up, one companion not yet more than `7/12` under its row. -/
structure Slump (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' f g : Fin w.1.n) (X : ℝ) (v : ℕ) : Prop where
  watch : Watch r α c b b' l l' f g X v
  held : Held r α c b l v ∧ Held r α c b' l' v
  down : ¬ OneUp r α c b b' X l l' v
  slow : ¬ Sunk2 r α c X f g v

/-- With `Trio` (which says that `l` has the colour of `j`) it is `Fallen`. -/
theorem Slump.fallen (F : Slump r α c b b' l l' f g X t) (R : SevenLastHomeInPerchThree.Trio r α c b b' l j f g t) : SevenLastHomeInPerchThree.Fallen r α c b b' l l' j f g X t :=
  ⟨⟨R, F.watch.crew.ceil, F.watch.crew.af, F.watch.crew.ag, F.watch.rim, F.watch.rim', F.watch.lead, F.watch.lead'⟩, F.held, F.down, F.slow⟩

end event

/-! ## 5. The run -/

section time

open SevenSpan (plc tgt)
open SevenMixed (Duo)
open SevenSeenService (halfOf mem_half below far)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of)
open SevenLooseInner (LastStep)
open SevenLastOutsideOld (RestRooted)
open SevenRowGroups (offs_base)
open SevenLastHomeStrip (Reads)
open SevenLastHomeJoin (Foreign)
open SevenLastHomeRest (OutRest)
open SevenLastHomeInRest (Past)
open SevenLastHomeInLess (crestEpochs)
open SevenLastHomeInTop (Perch)
open SevenLastHomeInPerch (Early InPerchMany)
open SevenLastManyEight (mix_lt)
open SevenLastManyEightRest (Off blind_ends restEpochs)
open SevenLastHomeInPerchThree (Up Held Aims Sunk2 OneUp Trio Shallow row_deep nearer aim_high)
open SevenLastHomeInFallen (Band Firm Mark Marked PerchBare InPerchBare HomePerchBare firm_other)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' H X φ : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' j f g k p q : Fin w.1.n} {s t u v T N J : ℕ}

/-- A companion stays more than `7/12` under its row from its next look on. -/
theorem keep_low (D : Duo r α c e b b' l l') {k : Fin w.1.n} {v τ : ℕ} (h1 : v ≤ τ + 1) (h2 : plc r α c v k = tgt r α c t k) (h3 : (tgt r α c t k).2 < rowOf w.1.col X k - 7 / 12)
    (h4 : (tgt r α c τ k).2 < rowOf w.1.col X k - 7 / 12) (h5 : v ≤ τ → (plc r α c τ k).2 < rowOf w.1.col X k - 7 / 12) : (plc r α c (τ + 1) k).2 < rowOf w.1.col X k - 7 / 12 := by
  rcases h1.lt_or_eq with h | h
  · rcases D.one τ k with ⟨γ, a0, a1, e1, -⟩ | ⟨-, -, e1, -⟩
    · rw [e1, SevenOver.part_snd]; exact mix_lt a0 a1 (h5 (by omega)) h4
    · rw [e1]; exact h5 (by omega)
  · rw [← h, h2]; exact h3

/-- **The state with two marks does not last**: one epoch and `restEpochs J N` more, and the start is over. -/
theorem Moored.ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (S : Moored r α c b b' l l' f g p q X φ t) (hE : r.EpochsBetween (1 + restEpochs J N) t T) : False := by
  have D := O.duo
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  have hE := epochs_earlier hu hE
  have huT := epochs_le hE
  obtain ⟨vf, f1, f2, -, f4, -⟩ := SevenLooseCut.next_look D E f
  obtain ⟨vg, g1, g2, -, g4, -⟩ := SevenLooseCut.next_look D E g
  have main : ∀ τ, t ≤ τ → τ ≤ T → (Moored r α c b b' l l' f g p q X φ τ ∧ (vf ≤ τ → (plc r α c τ f).2 < rowOf w.1.col X f - 7 / 12) ∧
      (vg ≤ τ → (plc r α c τ g).2 < rowOf w.1.col X g - 7 / 12)) ∨ ∃ Y, Off r α c b b' Y l l' f τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base =>
      refine fun _ => .inl ⟨S, fun h => ?_, fun h => ?_⟩
      · obtain rfl := le_antisymm h f1
        rw [f4]; exact S.crew.af.2
      · obtain rfl := le_antisymm h g1
        rw [g4]; exact S.crew.ag.2
    | succ τ hτ ih =>
      intro hT
      rcases ih (by omega) with ⟨S', l1, l2⟩ | ⟨Y, F⟩
      · exact (S'.next O n8 (by omega)).imp (fun S₁ => ⟨S₁, fun h => keep_low D h f4 S.crew.af.2 S'.crew.af.2 l1, fun h => keep_low D h g4 S.crew.ag.2 S'.crew.ag.2 l2⟩) id
      · exact .inr ⟨Y, F.next O (by omega)⟩
  refine blind_ends O hH hN hJ (fun τ h1 h2 => ?_) hE
  rcases main τ (by omega) h2 with ⟨S', l1, l2⟩ | ⟨Y, F⟩
  · exact ⟨S'.no_home, S'.blind D ⟨l1 (by omega), l2 (by omega)⟩⟩
  · exact ⟨F.no_home O h2, F.blind D⟩

/-- **`Slump` with two marks does not last**, for any colour of `l`. -/
theorem Slump.ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (F : Slump r α c b b' l l' f g X t) (M : Marked r α c X t) (hE : r.EpochsBetween (1 + restEpochs J N) t T) : False := by
  obtain ⟨p, q, hp, hq, ne⟩ := M
  exact Moored.ends (φ := 0) O n8 hH hN hJ ⟨F.watch.crew, F.held.1, .inr F.held.2, hp, hq, ne⟩ hE

/-- **From a state with a leader up, a run that is not over up to `T` passes through `Slump` within one epoch.** -/
theorem Watch.falls (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (S : Watch r α c b b' l l' f g X t) (U : OneUp r α c b b' X l l' t) (E : r.Epoch t u) (hE : r.EpochsBetween (restEpochs J N) u T) :
    ∃ v, t < v ∧ v < u ∧ Slump r α c b b' l l' f g X v := by
  have D := O.duo
  have huT := epochs_le hE
  by_contra no
  obtain ⟨vf, f1, f2, -, f4, -⟩ := SevenLooseCut.next_look D E f
  obtain ⟨vg, g1, g2, -, g4, -⟩ := SevenLooseCut.next_look D E g
  have main : ∀ τ, t ≤ τ → τ ≤ T → (Watch r α c b b' l l' f g X τ ∧ OneUp r α c b b' X l l' τ ∧ (vf ≤ τ → (plc r α c τ f).2 < rowOf w.1.col X f - 7 / 12) ∧
      (vg ≤ τ → (plc r α c τ g).2 < rowOf w.1.col X g - 7 / 12)) ∨ (∃ Y, Off r α c b b' Y l l' f τ) ∨ ∃ Y, Off r α c b' b Y l' l f τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base =>
      refine fun _ => .inl ⟨S, U, fun h => ?_, fun h => ?_⟩
      · obtain rfl := le_antisymm h f1
        rw [f4]; exact S.crew.af.2
      · obtain rfl := le_antisymm h g1
        rw [g4]; exact S.crew.ag.2
    | succ τ hτ ih =>
      intro hT
      have ht : τ ≤ T := by omega
      rcases ih ht with ⟨S', U', l1, l2⟩ | ⟨Y, F⟩ | ⟨Y, F⟩
      · rcases S'.next O n8 ht U' with ⟨S₁, h⟩ | h
        · have k1 : vf ≤ τ + 1 → _ := fun h => keep_low D h f4 S.crew.af.2 S'.crew.af.2 l1
          have k2 : vg ≤ τ + 1 → _ := fun h => keep_low D h g4 S.crew.ag.2 S'.crew.ag.2 l2
          by_cases hU : OneUp r α c b b' X l l' (τ + 1)
          · exact .inl ⟨S₁, hU, k1, k2⟩
          have hs := h.resolve_left hU
          refine absurd ⟨τ + 1, by omega, ?_, S₁, ⟨S₁.lead.resolve_left fun h => hU (.inl h), S₁.lead'.resolve_left fun h => hU (.inr h)⟩, hU, hs⟩ no
          by_contra hv
          exact hs ⟨k1 (by omega), k2 (by omega)⟩
        · exact .inr h
      · exact .inr (.inl ⟨Y, F.next O ht⟩)
      · exact .inr (.inr ⟨Y, F.next O.symm ht⟩)
  refine blind_ends O hH hN hJ (fun τ h1 h2 => ?_) hE
  rcases main τ (by omega) h2 with ⟨S', U', l1, l2⟩ | ⟨Y, F⟩ | ⟨Y, F⟩
  · exact ⟨(S'.sight (U'.ex D)).no_home, S'.blind D (U'.ex D) ⟨l1 (by omega), l2 (by omega)⟩⟩
  · exact ⟨F.no_home O h2, F.blind D⟩
  · exact ⟨F.no_home O.symm h2, F.blind D.symm⟩

/-- **At the first last step `l'` does not aim lower than the signal point of `j` under its own height**, if `j` is the farthest follower of its half (sharper than `SevenLastHomeInPerchThree.aim_high`). -/
theorem aim_floor (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T)
    (home' : (plc r α c t l').1 = b') (inw : offs b' (tgt r α c t l').1 < 0) (hj : j ∈ halfOf (plc r α c t) b') (last : ∀ f ∈ halfOf (plc r α c t) b', f ≠ j → far (plc r α c t) b' f < far (plc r α c t) b' j) :
    (plc r α c t l').2 - deep (plc r α c t) w.1.col b' j ≤ (tgt r α c t l').2 := by
  obtain ⟨s₀, P⟩ := Past.of O hH hN K st first hE
  have D := O.duo
  have n6 : 6 ≤ w.1.n := by omega
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have tm₀ := P.team D le_rfl P.le
  have tmt := P.team D P.le le_rfl
  have hh : ∀ {g}, g ∈ halfOf (plc r α c t) b' ↔ g ∈ halfOf (plc r α c s₀) b' := fun {g} => by rw [SevenSeenService.same_half tm₀ tmt, mem_half]
  have R := SevenLastHomeInside.raw_of (N := N) O n6 (O.rels hH).1 (O.rels hH).2 (by linarith) (epochs_fewer hE (by unfold SevenLooseReturn.outEpochs; omega)) P.le P.rest P.loose P.inn P.first
  obtain ⟨ν, a, V, q, hq⟩ := SevenLooseHalves.nearest_ex tm₀ (D.cells s₀) n6 D.even (D.lead' s₀).1
  have F := R.flow V.mem V.min hq
  have ij : Inner w.1.n (plc r α c t j).1 := inner_of tmt (mem_half.1 hj).1
  -- no signal point of the half for a true rank is deeper than the one of `j`
  have dj : SevenLastHomeInside.ptS (plc r α c s₀) w.1.col b' j (rk (palette w.1.col) (w.1.col j)) = deep (plc r α c t) w.1.col b' j := deep_at D ij s₀
  have deepest : ∀ g ∈ halfOf (plc r α c s₀) b', SevenSeenService.sigD w.1.col (plc r α c s₀) b' g ≤ deep (plc r α c t) w.1.col b' j := fun g hg => by
    rw [(F.sg.own g hg).2, ← dj]
    by_cases gj : g = j
    · rw [gj]
    · have h1 := last g (hh.2 hg) gj
      unfold far at h1
      rw [← D.column s₀ (inner_of tmt (mem_half.1 (hh.2 hg)).1), ← D.column s₀ ij] at h1
      exact (F.sg.far g hg j (hh.1 hj) h1 _ _ (F.sg.rk1 g hg) (F.sg.rkM g hg) (F.sg.rk1 j (hh.1 hj)) (F.sg.rkM j (hh.1 hj))).le
  have pos : 0 < deep (plc r α c t) w.1.col b' j := by rw [← dj]; exact (F.sg.pos j (hh.1 hj) _ (F.sg.rk1 j (hh.1 hj)) (F.sg.rkM j (hh.1 hj))).2.1
  have p0 : -offs b' (plc r α c t l').1 = 0 := by rw [home', offs_base D.b0', neg_zero]
  have p1 : 0 < -offs b' (tgt r α c t l').1 := neg_pos.2 inw
  rcases F.leg P.le le_rfl with ⟨⟨h, -⟩, -⟩ | ⟨w₀, -, w2, -, mv, way⟩
  · have h : -offs b' (tgt r α c t l').1 = -offs b' (plc r α c t l').1 := h
    linarith
  obtain ⟨γ, c0, c1, e1, e2, -⟩ := way t w2.le le_rfl
  rw [p0] at e1
  rcases mv with ⟨h, -⟩ | ⟨X₁, g, hg, σ, σ', s0, s1, s0', s1', ⟨a1, a2⟩, ⟨a3, a4⟩, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
  · rw [h] at e1 p1; linarith
  · obtain ⟨A0, d0, -, -⟩ := F.sg.nums hg
    have dg := deepest g hg
    rw [a1, a3] at e1
    have s2 : 0 < σ' := by
      rw [a3] at p1
      exact pos_of_mul_pos_left p1 A0.le
    have e3 : (1 - γ) * σ + γ * σ' = 0 := by
      have : ((1 - γ) * σ + γ * σ') * SevenLooseCut.inA w.1.col (plc r α c s₀) b' g = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right A0.ne'
    have e4 : γ = 0 := by
      have h1 := mul_nonneg (sub_nonneg.2 c1) s0
      have h2 := mul_nonneg c0 s0'
      have h3 : γ * σ' = 0 := by linarith
      exact (mul_eq_zero.1 h3).resolve_right s2.ne'
    have e5 : σ = 0 := by rw [e4] at e3; linarith
    rw [e4, a2, e5] at e2
    rw [a4, e2]
    have := (mul_le_of_le_one_left d0.le s1').trans dg
    linarith
  · rw [h] at e2 ⊢
    linarith
  · rw [h] at e1 p1; linarith

/-- **What `Perch` gives at the first last step, for any colour of `l`**, if no companion is `Shallow`: the followed state with `l'` up, and `l` not strictly inside. -/
theorem watch_of_perch (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (inw : offs b' (tgt r α c t l').1 < 0) (h : Perch r α c b b' l l' j X t) (deep : ¬ Shallow r α c b' j X t) :
    ∃ f g, f ∈ halfOf (plc r α c t) b' ∧ g ∈ halfOf (plc r α c t) b' ∧ f ≠ j ∧ g ≠ j ∧ Watch r α c b b' l l' f g X t ∧ OneUp r α c b b' X l l' t ∧ Held r α c b l t := by
  have D := O.duo
  have hb := D.lead t
  have hb' := D.lead' t
  have tm : Team (plc r α c t) w.1.col e := SevenLastMono.team_in D (by rw [home, offs_base D.b0]) (by rw [home', offs_base D.b0'])
  have inn : ∀ {β k}, k ∈ halfOf (plc r α c t) β → Inner w.1.n (plc r α c t k).1 := fun hk => inner_of tm (mem_half.1 hk).1
  obtain ⟨sink, -⟩ := SevenLastHomeJoin.at_step O (by omega) hH hN K st first (epochs_fewer hE (by unfold SevenLooseReturn.outEpochs; omega))
  have gp : ∀ (x : Fin w.1.n → ℝ × ℝ) k, gap w.1.col x X k = (x k).2 - rowOf w.1.col X k := fun _ _ => rfl
  obtain ⟨f, hf, g, hg, fg⟩ : ∃ f ∈ (halfOf (plc r α c t) b').erase j, ∃ g ∈ (halfOf (plc r α c t) b').erase j, f ≠ g := by
    have h1 := SevenLateSignals.half_three tm D.even n8 hb'.1
    have h2 := Finset.pred_card_le_card_erase (s := halfOf (plc r α c t) b') (a := j)
    exact Finset.one_lt_card.1 (by omega)
  obtain ⟨fj, hf⟩ := Finset.mem_erase.1 hf
  obtain ⟨gj, hg⟩ := Finset.mem_erase.1 hg
  have low : ∀ k ∈ halfOf (plc r α c t) b', k ≠ j → Aims r α c X k t := fun k hk kj => by
    refine ⟨?_, not_le.1 fun h' => deep ⟨k, hk, kj, h'⟩⟩
    have h1 : gap w.1.col (plc r α c t) X k ≤ 0 := by
      rcases h.mates k hk kj with h1 | ⟨⟨-, h1⟩, -⟩
      · exact h1.le
      · exact h1.le
    rw [gp] at h1; linarith
  have rows : ∀ k ∈ halfOf (plc r α c t) b, (plc r α c t k).2 = rowOf w.1.col X k := fun k hk => by
    have := (h.rows k hk).1
    rw [gp] at this; linarith
  have ceil : ∀ k, Inner w.1.n (plc r α c t k).1 → (plc r α c t k).2 ≤ X - 1 := fun k hk => by
    have h1 := row_deep (w := w) X k
    rcases SevenLastCaseOne.half_own D (plc r α c t k).1 with ho | ho
    · linarith [rows k (mem_half.2 ⟨hk.foll, ho⟩)]
    · by_cases kj : k = j
      · have := h.up.2.2
        rw [gp] at this
        rw [kj] at h1 ⊢; linarith
      · linarith [(low k (mem_half.2 ⟨hk.foll, ho⟩) kj).1]
  obtain ⟨k, hk⟩ := Finset.card_pos.1 (lt_of_lt_of_le (by norm_num) (SevenLateSignals.half_three tm D.even n8 hb.1))
  have o : offs b (plc r α c t l).1 = 0 := by rw [home, offs_base D.b0]
  have o' : offs b' (plc r α c t l').1 = 0 := by rw [home', offs_base D.b0']
  have up : Up r α c b' X l' t := ⟨⟨by rw [h.level]; linarith, by rw [← h.level]; exact aim_high O n8 hH hN K st first hE home' inw⟩, o'.le, .inl inw.le⟩
  refine ⟨f, g, hf, hg, fj, gj, ⟨⟨⟨inn hf, (mem_half.1 hf).2⟩, ⟨inn hg, (mem_half.1 hg).2⟩, fg, fun k hk => ⟨ceil k hk, (sink k hk).trans (ceil k hk)⟩, low f hf fj, low g hg gj, fun k hk ok => .inl ?_⟩,
    ⟨k, j, inn hk, inn h.mem, (h.rows k hk).2⟩, fun h => by linarith, fun h => by linarith, .inr ⟨o.ge, h.aim⟩, .inl up⟩, .inr up, ⟨o.ge, h.aim⟩⟩
  have h1 := rows k (mem_half.2 ⟨hk.foll, ok⟩)
  exact ⟨h1.le, (sink k hk).trans h1.le⟩

/-- **`Perch` with two marks at `t`, no companion `Shallow`: impossible in a run that is not over up to `T`.**  Any colour of `l`. -/
theorem perch_marked_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (hE' : r.EpochsBetween (1 + restEpochs J N) t T) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b')
    (inw : offs b' (tgt r α c t l').1 < 0) (h : Perch r α c b b' l l' j X t) (sh : ¬ Shallow r α c b' j X t) (M : Marked r α c X t) : False := by
  have D := O.duo
  obtain ⟨f, g, -, -, -, -, S, -, held⟩ := watch_of_perch O n8 hH hN K st first hE home home' inw h sh
  have tm : Team (plc r α c t) w.1.col e := SevenLastMono.team_in D (by rw [home, offs_base D.b0]) (by rw [home', offs_base D.b0'])
  obtain ⟨fj, oj⟩ := mem_half.1 h.mem
  have G := SevenLastHomeInside.signs_of tm D.even (D.lead' t).1
  have r1 := rk_pos (mem_palette w.1.col j)
  have r2 := rk_le (palette w.1.col) (w.1.col j)
  have d1 : deep (plc r α c t) w.1.col b' j ≤ 1 / 3 := G.third h.mem r1 r2
  have d0 : 0 < deep (plc r α c t) w.1.col b' j := (G.pos j h.mem _ r1 r2).2.1
  have floor := aim_floor O n8 hH hN K st first hE home' inw h.mem h.last
  rw [h.level] at floor
  -- a mark is `j` or in the half of `l`
  have who : ∀ p, Mark r α c X p t → p = j ∨ Own b (plc r α c t p).1 := fun p m => by
    rcases SevenLastCaseOne.half_own D (plc r α c t p).1 with ho | ho
    · exact .inr ho
    · refine .inl (by_contra fun pj => sh ⟨p, mem_half.2 ⟨m.inn.foll, ho⟩, pj, ?_⟩)
      linarith [m.aim.1]
  have o' : offs b' (plc r α c t l').1 = 0 := by rw [home', offs_base D.b0']
  have up : Up r α c b' (X - deep (plc r α c t) w.1.col b' j + 1 / 3) l' t := ⟨⟨by rw [h.level]; linarith, by linarith⟩, o'.le, .inl inw.le⟩
  have go : ∀ p q, Mark r α c X p t → Mark r α c X q t → w.1.col p ≠ w.1.col q → Own b (plc r α c t q).1 → False := fun p q hp hq ne oq =>
    Moored.ends (φ := X - deep (plc r α c t) w.1.col b' j) O n8 hH hN hJ ⟨S.crew, held, .inl ⟨up, by linarith, S.rim, oq, by
      rcases who p hp with rfl | ho
      · exact .inr ⟨oj, le_rfl⟩
      · exact .inl ho⟩, hp, hq, ne⟩ hE'
  obtain ⟨p, q, hp, hq, ne⟩ := M
  rcases who q hq with rfl | oq
  · exact go q p hq hp ne.symm ((who p hp).resolve_left fun h => ne (by rw [h]))
  · exact go p q hp hq ne oq

/-- **Two marks at `t` from `Perch`**: `j`, if the leader of its own half cannot call it down, and a follower `k` of the half of `l` that `l` cannot call down and that has its target on its row. -/
theorem marked_at (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (h : Perch r α c b b' l l' j X t) (F : Firm (plc r α c t) w.1.col j)
    (hk : k ∈ halfOf (plc r α c t) b) (Fk : Firm (plc r α c t) w.1.col k) (hz : rowOf w.1.col X k ≤ (tgt r α c t k).2) : Marked r α c X t := by
  have D := O.duo
  have tm : Team (plc r α c t) w.1.col e := SevenLastMono.team_in D (by rw [home, offs_base D.b0]) (by rw [home', offs_base D.b0'])
  obtain ⟨sink, -⟩ := SevenLastHomeJoin.at_step O (by omega) hH hN K st first (epochs_fewer hE (by unfold SevenLooseReturn.outEpochs; omega))
  have gp : ∀ (x : Fin w.1.n → ℝ × ℝ) k, gap w.1.col x X k = (x k).2 - rowOf w.1.col X k := fun _ _ => rfl
  obtain ⟨a1, a2, a3⟩ := h.up
  obtain ⟨c1, c2⟩ := h.rows k hk
  rw [gp] at a1 a2 a3 c1
  rw [gp] at a2
  have ik := inner_of tm (mem_half.1 hk).1
  have := sink k ik
  exact ⟨j, k, ⟨inner_of tm (mem_half.1 h.mem).1, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, F⟩, ⟨ik, ⟨by linarith, by linarith⟩, ⟨hz, by linarith⟩, Fk⟩, c2.symm⟩

/-- **No two marks at `t`, in words**: `l'` can call `j` down; or each follower of the half of `l` still has an old target under its row, unless `l` can call it down. -/
theorem unmarked (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (h : Perch r α c b b' l l' j X t) (M : ¬ Marked r α c X t) :
    ¬ Firm (plc r α c t) w.1.col j ∨ ∀ k ∈ halfOf (plc r α c t) b, (tgt r α c t k).2 < rowOf w.1.col X k ∨ ¬ Firm (plc r α c t) w.1.col k := by
  by_cases F : Firm (plc r α c t) w.1.col j
  · refine .inr fun k hk => ?_
    by_contra no
    obtain ⟨h1, h2⟩ := not_or.1 no
    exact M (marked_at O n8 hH hN K st first hE home home' h F hk (not_not.1 h2) (not_lt.1 h1))
  · exact .inl F

/-! ## 6. What is left of `Perch` -/

/-- **What is left of `Perch` at `t`**: `Shallow`; or there are **no two marks at `t`**, and at a time `v ≤ T` within one epoch after `t`, the run being not over up to `v`, `Slump` holds for two companions of `j`, again without two marks.  Nothing depends on the colour of `l`. -/
def PerchMarks (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' j : Fin w.1.n) (X : ℝ) (t T : ℕ) : Prop :=
  Shallow r α c b' j X t ∨ (¬ Marked r α c X t ∧
    ∃ f g, f ∈ halfOf (plc r α c t) b' ∧ g ∈ halfOf (plc r α c t) b' ∧ f ≠ j ∧ g ≠ j ∧ ∃ u v, r.Epoch t u ∧ t < v ∧ v < u ∧ v ≤ T ∧ (∀ v' ≤ v, ¬ Over r α c v') ∧
      Slump r α c b b' l l' f g X v ∧ ¬ Marked r α c X v)

/-- It is part of `PerchBare`. -/
theorem PerchMarks.bare (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (hP : Perch r α c b b' l l' j X t)
    (h : PerchMarks r α c b b' l l' j X t T) : PerchBare r α c b b' l l' j X t T := by
  rcases h with h | ⟨-, f, g, hf, hg, fj, gj, u, v, h5, h6, h7, h8, h9, F, M⟩
  · exact .inl h
  by_cases hue : w.1.col l = w.1.col j
  swap
  · exact .inr (.inl ⟨hue, hP.hue.resolve_left hue⟩)
  have tm : Team (plc r α c t) w.1.col e := SevenLastMono.team_in D (by rw [home, offs_base D.b0]) (by rw [home', offs_base D.b0'])
  have inn : ∀ {β k}, k ∈ halfOf (plc r α c t) β → Inner w.1.n (plc r α c t k).1 := fun hk => inner_of tm (mem_half.1 hk).1
  have near : ∀ k ∈ halfOf (plc r α c t) b', k ≠ j → |(plc r α c t j).1 - b| < |(plc r α c t k).1 - b| := fun k hk kj =>
    nearer D.even (D.lead t).1 (D.lead' t).1 D.ne (tm.onCol (mem_half.1 hk).1) (tm.onCol (mem_half.1 hP.mem).1) (hP.last k hk kj)
  obtain ⟨k, hk⟩ := Finset.card_pos.1 (lt_of_lt_of_le (by norm_num) (SevenLateSignals.half_three tm D.even n8 (D.lead t).1))
  have R : Trio r α c b b' l j f g t := ⟨inn hP.mem, ⟨inn hf, (mem_half.1 hf).2, near f hf fj⟩, ⟨inn hg, (mem_half.1 hg).2, near g hg gj⟩, F.watch.crew.ne, hue, k, inn hk, (hP.rows k hk).2⟩
  exact .inr (.inr ⟨f, g, hf, hg, fj, gj, u, v, h5, h6, h7, h8, h9, F.fallen (R.at D v), M⟩)

/-- **`Perch` at a first last step: over in time or `PerchMarks`**, every even `n ≥ 8`, any number of colours, any colour of `l`. -/
theorem over_or_perchMarks (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (hE' : r.EpochsBetween (1 + (1 + restEpochs J N)) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (inw : offs b' (tgt r α c t l').1 < 0) (h : Perch r α c b b' l l' j X t) :
    (∃ v ≤ T, Over r α c v) ∨ PerchMarks r α c b b' l l' j X t T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  refine .inr ?_
  by_cases sh : Shallow r α c b' j X t
  · exact .inl sh
  have M0 : ¬ Marked r α c X t := fun M => perch_marked_ends O n8 hH hN hJ K st first hE (epochs_fewer hE' (by omega)) home home' inw h sh M
  obtain ⟨f, g, hf, hg, fj, gj, S, U, -⟩ := watch_of_perch O n8 hH hN K st first hE home home' inw h sh
  obtain ⟨u, ⟨u', E, hu⟩, hE'⟩ := epochs_add 1 hE'
  have hu : u' ≤ u := hu
  have hE' := epochs_earlier hu hE'
  have huT := epochs_le hE'
  obtain ⟨v, v1, v2, F⟩ := S.falls O n8 hH hN hJ U E (epochs_fewer hE' (by omega))
  exact .inr ⟨M0, f, g, hf, hg, fj, gj, u', v, E, v1, v2, by omega, fun v' h' hv => hO ⟨v', by omega, hv⟩, F, fun M => F.ends O n8 hH hN hJ M (epochs_earlier v2.le hE')⟩

/-- **What is left with the target of `l'` strictly inside**: a foreign colour is read; or none is read, `n = 8`, there are three colours or more, and the state is `Perch` with `PerchMarks`. -/
structure InPerchMarks (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t T : ℕ) : Prop where
  old : InPerchMany r α c b b' l l' X t
  why : Foreign r α c X t ∨ (¬ Foreign r α c X t ∧ w.1.n = 8 ∧ 3 ≤ (palette w.1.col).card ∧ Early r α c b b' t ∧ ∃ j, Perch r α c b b' l l' j X t ∧ PerchMarks r α c b b' l l' j X t T)

/-- **The residual of this file**, for the leader `l'` whose target is off its base column. -/
def HomePerchMarks (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t T : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (OutRest r α c b b' l l' X t ∨ InPerchMarks r α c b b' l l' X t T)

/-- It is part of `HomePerchBare`. -/
theorem HomePerchMarks.bare (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (h : HomePerchMarks r α c b b' l l' t T) :
    HomePerchBare r α c b b' l l' t T := by
  obtain ⟨X, R, h | ⟨h, h1 | ⟨h1, h2, h3, h4, j, h5, h6⟩⟩⟩ := h
  exacts [⟨X, R, .inl h⟩, ⟨X, R, .inr ⟨h, .inl h1⟩⟩, ⟨X, R, .inr ⟨h, .inr ⟨h1, h2, h3, h4, j, h5, h6.bare D n8 home home' h5⟩⟩⟩]

/-- `HomePerchBare` at the first last step: over in time or `HomePerchMarks`. -/
theorem over_or_marks (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (hE' : r.EpochsBetween (1 + (1 + restEpochs J N)) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (h : HomePerchBare r α c b b' l l' t T) : (∃ v ≤ T, Over r α c v) ∨ HomePerchMarks r α c b b' l l' t T := by
  obtain ⟨X, R, h | ⟨h, h1 | ⟨h1, h2, h3, h4, j, hP, -⟩⟩⟩ := h
  · exact .inr ⟨X, R, .inl h⟩
  · exact .inr ⟨X, R, .inr ⟨h, .inl h1⟩⟩
  · exact (over_or_perchMarks D n8 hF hH hN hJ K st first hE hE' home home' h.old.old.old.old.old.old.old.old.old.inw hP).imp id fun h5 => ⟨X, R, .inr ⟨h, .inr ⟨h1, h2, h3, h4, j, hP, h5⟩⟩⟩

/-- **Case B with both leaders home, the residual with `InPerchMarks` for `InPerchBare`.** -/
theorem over_or_homePerchMarks (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (crestEpochs J N (SevenStartEnds.size δ w.1)) t T) : (∃ v ≤ T, Over r α c v) ∨ HomePerchMarks r α c b b' l l' t T ∨ HomePerchMarks r α c b' b l' l t T := by
  have E1 : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T := epochs_fewer hE (by unfold crestEpochs SevenLastHomeRest.restEpochs SevenLastHomeJoin.homeEpochs; omega)
  have E2 : r.EpochsBetween (1 + (1 + restEpochs J N)) t T :=
    epochs_fewer hE (by unfold crestEpochs SevenLastHomeRest.restEpochs SevenLastHomeJoin.homeEpochs SevenLastHomeFar.outEpochs restEpochs; omega)
  rcases SevenLastHomeInFallen.over_or_homePerchBare D n8 hF hH hN hJ K st first St home home' off hE with h | h | h
  · exact .inl h
  · exact (over_or_marks D n8 hF hH hN hJ K st first E1 E2 home home' h).imp id .inl
  · exact (over_or_marks D.symm n8 hF hH.symm hN hJ (SevenLastHomeInside.rooted_symm K) st first E1 E2 home' home h).imp id .inr

end time

end SevenLastHomeInMarks

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
