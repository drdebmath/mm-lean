module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeInMarks

@[expose] public section

/-!
# Even teams, case B with both leaders on their base columns, the target of `l'` strictly inside: `Perch` is over in time if one follower of the half of `l` has its target on its row

Hub task 7917, after 7900 (`SevenLastHomeInMarks.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH);
not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result** on case B: of the three ways in which `Perch` can have no two marks at `t` (`SevenLastHomeInMarks.unmarked`) two are closed, and one is left.

**The state.**  `Perch` (`SevenLastHomeInTop.Perch`) at the first last step `t` after a rest: both leaders are on their base columns, `l'` at the height `X` that is read, with a target strictly inside.  `j` is the farthest follower of the half of `l'`, at most `1/4` above its row for `X`; the others of this half are its *companions*.
The half of `l` is on its rows.  A follower is *firm* (`SevenLastHomeInFallen.Firm`) if the leader of its own half cannot call it down.

## Results, every even `n ≥ 8`, any number of colours, every scheduler

* **`perch_rest_ends`**: `Perch` at `t`, no companion `Shallow`, and **one** follower of the half of `l` has its target on its row: the start is over in time.  Nothing is assumed on colours, nor on who can be called.
* So these two cases of the task are **closed**, whenever there is such a follower: (1) `l'` has the colour of `j` and can call it down; (3) `l` can call down followers of its half.
* **`over_or_perchOld`**: from `Perch` the start is over in time, or `PerchOld` holds: `Shallow`; or **every** follower of the half of `l` has at `t` an old target under its row (`AllOld`, a condition on the state at `t`), and `Slump` without two marks comes within one epoch, as before.  This is case (2) of the task, and it stays open.
* **`over_or_homePerchOld`** puts it into the residual of case B: `InPerchOld` replaces `InPerchMarks`.  `PerchOld.marks`, `HomePerchOld.marks`: the new residual is part of the old one.  `Perch` is **not** removed.

## Why

Let `k` be a follower of the half of `l` with its target on its row; so it is at rest there.

* **One firm follower is enough, if the leader of the other half has not its colour** (`Brace`).  If `j` and `k` are both firm, there are two marks, and 7900 applies.  If `j` is not firm, `l'` has its colour, and `j` is the only follower of this colour; then `l` has it too (`hues_of_not_firm`), so `k` is firm and `l'` has not its colour.
  If `k` is not firm, `l` has the colour of `k`, which is not the one of `j`; and `j` is firm.  In both cases one of the two, `p`, is firm and the leader of the other half has not its colour.  The other one, `q`, may be called, and may be up to `1/4` above or under its row.
* **The level is `X`** (`Brace.level_ge`).  Under a lower level `p` would be above its row, so it would call the leader of the other half, which has not its colour.  Under a higher one both companions would call `l'` (`SevenLastHomeInMarks.level_le`).  So `p` only sinks to its row (`Brace.look_firm`), and `q` stays within `1/4` of its row
  (`Brace.look_free`).  `q` leaves its row only when `p` is exactly on its own one (`tight`); without this a view could show a level more than `1/3` under `X` (`Brace.any_ge`).
* **A leader on its base column stays on it** (`Brace.lead_stays`).  While `l'` is inside, `k` is not called (`look_beside`), and `j` is not called for a later rank than its own (`look_called`), also when `k` is a little under its row.
* After one epoch both companions are more than `7/12` under their rows, and no level fits any view (`Brace.shut`, `Braced.blind`).  `SevenLastManyEightRest.blind_ends` ends the start.

## Status

PROVED: proved here in full.  DEFINED: a definition.

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`), and `ht` is `t ≤ T`.  *Bounds* are `hH : Low` (at the start no leader is more than `H` over a robot), `hN` and `hJ` (lower bounds for `N` and `J`).
*Rooted* is `K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from `s` on before `t`).  *Home* is `home`, `home'` (both leaders exactly on their base columns at `t`).  *Inside* is `inw` (the target of `l'` is strictly inside).  *Exit* is `hE` with `SevenLooseReturn.outEpochs N` epochs from `t` to `T`;
*Blind time* is `hE'` with `1 + (1 + restEpochs J N)` epochs, *Short time* with `1 + restEpochs J N`.  *Team* is `tm : Team` with `ho` (`n` even); *No lines* are `hW`, `hH` (no waiting line, no home line); *Bases* is `home` (every leader is on its base column); *Two* is `M : Brace` (for `p` and `q`, in one state);
*View* is `hc` (only colours of the team are shown) with `cf` (each follower but `i` is shown with its colour); *Look* is `hT` (a look of the robot named).

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_or_homePerchOld`** | Duo, `8 ≤ n`, `hF : IsFrame`, Bounds, Rooted, `St : LastStep` at `t`, Home, `off` (the target of a leader is off its base column), `hE` with `crestEpochs` | PROVED: over in time, or `HomePerchOld` for one of the two leaders |
| **`over_or_perchOld`** | Duo, `8 ≤ n`, `hF`, Bounds, Rooted, Exit, Blind time, Home, Inside, `h : Perch` | PROVED: over in time, or `PerchOld` |
| `over_or_old` | Duo, `8 ≤ n`, `hF`, Bounds, Rooted, Exit, Blind time, Home, `h : HomePerchMarks` | PROVED: over in time, or `HomePerchOld` |
| `PerchOld.marks`, `HomePerchOld.marks` | Duo, the state | PROVED: `PerchMarks`, `HomePerchMarks` hold |
| `AllOld.unmarked` | Duo, `A : AllOld`, `sh` (not `Shallow`) | PROVED: not `Marked` at `t` |
| **`perch_rest_ends`** | Open, `8 ≤ n`, Bounds, Rooted, Exit, Short time, Home, Inside, `h : Perch`, `sh` (not `Shallow`), `hk` (`k` is in the half of `l`), `hz` (the target of `k` is not under its row) | PROVED: impossible, so the start is over by `T` |
| `hues_of_not_firm` | Duo, `tm`, `h : Perch`, `F` (`j` is not firm) | PROVED: both leaders have the colour of `j`, and no other follower has it |
| **`Braced.ends`** | Open, `8 ≤ n`, Bounds, `S : Braced`, Short time | PROVED: impossible, so the start is over by `T` |
| **`Braced.next`** | Open, `8 ≤ n`, `ht`, `S : Braced` | PROVED, one event: the state again, or `l'` is outside (`Off`) |
| `Braced.blind`; `Braced.sight` | Duo, `S : Braced`; `L : Sunk2`; `U : Up` | PROVED, one state |
| `Braced.pair`, `Braced.no_home` | `S : Braced` | PROVED, one state |
| `Tied.next` | Duo, `S : Tied`, `lp`, `lq` (the new targets of `p` and of `q` after a look) | PROVED, one event |
| `Tied.brace` | `S : Tied` | PROVED |
| `opp_at` | Duo, `hp` (a follower), `h` (at `t` the leader of the other half has not its colour) | PROVED: the same at each time |
| **`look_called`** | Team, No lines, `hl`, `hl'` (the two leaders), `held` (`l` is not strictly inside), `hφ`, `high` (`l'` is at `φ ≥ X - 1/3` or higher), `off'` (`l'` is off its base column), `hf`, `fj`, `lf` (another follower of its half, not above its row), `hj`, `kin` (`φ` is not lower than the signal point of `j` under `X`), `hk`, `kj`, `sk` (a follower of the half of `l` within `1/4` of its row), Look of `j` | PROVED, one look |
| `look_beside` | Team, No lines, `hl`, `hl'`, `held`, `off'`, `hk` (a follower of the half of `l`), Look of `k` | PROVED, one look: it stays |
| `Brace.lead_stays` | Team, `hW`, Bases, Two, `ceil` (all followers at `X - 1` or lower), `hP`, Look of a leader, `hS` (its view is good) | PROVED, one look |
| **`Brace.shut`** | Team, Bases, Two, `fg`, `hf`, `hg`, `lf`, `lg` (two followers more than `7/12` under their rows) | PROVED, one state: no level fits any view |
| `Brace.any_ge`; `Brace.serve_ge` | Team, Bases, Two, View, `h` (a level fits); for the second `cp`, `cq` in place of `cf` (`p` and `q` are shown with their colours), a service | PROVED, one view: the level is at least `X - 1/4`; at least `X` |
| `Brace.look_firm`, `Brace.look_free` | Team, Bases, Two, `up` (no level above `X` is read), Look of `p`, of `q` | PROVED, one look |
| **`Brace.level_ge`**; `Brace.not_above` | Two, `V : Views` at the level `Y`; for the second `pi` (`p` does not look) | PROVED, one view: `X ≤ Y`; `p` is not above its row for `Y` |
| `Brace.ranks`, `Brace.diff`, `Brace.apart`; `Brace.no_home` | Two; for the last also `tm` | PROVED, one state |
| `own_colour` | `ha` (a colour of the team), `s` (`i` is within `1/4` of its row), `h` (and of the row of the colour `a`) | PROVED: it is its own colour |
| `int_half` | `h1`, `h2`, `h`: a number from `-1/4` to `1/4` that is an integer and a half | PROVED: there is none |
| `Strip`, `Brace`, `Tied`, `Braced`, `AllOld`, `PerchOld`, `InPerchOld`, `HomePerchOld` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.

## Not covered here

* **`AllOld`** (case (2) of the task): every follower of the half of `l` has at `t` an old target under its row, and then `Slump` without two marks comes.  Not shown to end, nor to be impossible, and no run that is never over is given.  This includes the runs in which `l'` can call `j` down, or `l` a follower of its half, if all targets of the half of `l` are old.
* **`Shallow`**: not treated, kept as it is.
* No run that reaches `Perch`, or one of these states, is given in Lean; that the new residual is strictly smaller than the old one is not proved.
* **A foreign colour is read** (`Foreign`): not treated, kept as it is in `InPerchMany`.
* **The target of `l'` outside** (`OutRest`): not treated, kept in `HomePerchOld` as it is.  `Drift` is not treated either.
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

namespace SevenLastHomeInUnmarked

/-! ## 1. One view -/

section view

open SevenOver (HomeX WaitX)
open SevenMixed (Turn Snd)
open SevenLastFalls (Views)
open SevenLastBadInside (Shown svc_foll)
open SevenLastManyEightRest (Shut)
open SevenLastHomeInside (ptS ptC)
open SevenSeenService (halfOf mem_half far)
open SevenLastHomeInPerchThree (foll_ge lead_look lead_le)
open SevenLastHomeInFallen (Band Firm serve_good)
open SevenLastHomeInMarks (deep)

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col c : Fin n → Fin m} {e : Fin n ≃ Fin n} {a : Fin m} {f g i j k l l' p q P : Fin n} {b b' β v X Y Ξ φ ρ : ℝ} {z : ℝ × ℝ}

/-- The height `y` is within `1/4` of the row of `p` for `X`. -/
def Strip (col : Fin n → Fin m) (X : ℝ) (p : Fin n) (y : ℝ) : Prop := rowOf col X p - 1 / 4 ≤ y ∧ y ≤ rowOf col X p + 1 / 4

/-- **One firm follower `p` and one other follower `q`**, of different colours, in one state.  `p` is `0` to `1/4` above its row for `X`; the leader of its own half cannot call it down (`Firm`), and the leader of the other half has not its colour (`opp`).  `q` is within `1/4` of its row, and
may be called.  One of the two is exactly on its row. -/
structure Brace (x : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (X : ℝ) (p q : Fin n) : Prop where
  fp : Foll n (x p).1
  fq : Foll n (x q).1
  ne : col p ≠ col q
  firm : Firm x col p
  opp : ∀ β P, Leads x β P → ¬ Own β (x p).1 → col P ≠ col p
  bp : Band col X p (x p).2
  sq : Strip col X q (x q).2
  tight : (x p).2 = rowOf col X p ∨ (x q).2 = rowOf col X q

theorem int_half {d : ℤ} {u : ℝ} (h1 : -(1 / 4) ≤ u) (h2 : u ≤ 1 / 4) (h : u = d + 1 / 2) : False := by
  have a : (d : ℝ) < 0 := by linarith
  have b : (-1 : ℝ) < d := by linarith
  have a : d < 0 := by exact_mod_cast a
  have b : -1 < d := by exact_mod_cast b
  omega

theorem Brace.ranks (M : Brace x col X p q) : (rk (palette col) (col p) : ℝ) + 1 ≤ rk (palette col) (col q) ∨ (rk (palette col) (col q) : ℝ) + 1 ≤ rk (palette col) (col p) := by
  rcases lt_or_gt_of_ne (SevenLastHomeInFallen.rk_ne M.ne) with h | h
  · exact .inl (by exact_mod_cast h)
  · exact .inr (by exact_mod_cast h)

/-- The distances to the rows differ by at most `1/4`. -/
theorem Brace.diff (M : Brace x col X p q) : -(1 / 4) ≤ ((x p).2 - rowOf col X p) - ((x q).2 - rowOf col X q) ∧ ((x p).2 - rowOf col X p) - ((x q).2 - rowOf col X q) ≤ 1 / 4 := by
  obtain ⟨p1, p2⟩ := M.bp
  obtain ⟨q1, q2⟩ := M.sq
  rcases M.tight with h | h <;> constructor <;> linarith

/-- The two stand at different heights. -/
theorem Brace.apart (M : Brace x col X p q) : (x p).2 ≠ (x q).2 := fun h => by
  obtain ⟨d1, d2⟩ := M.diff
  unfold rowOf row at d1 d2
  rcases M.ranks with h' | h' <;> linarith

theorem Brace.no_home (tm : Team x col e) (M : Brace x col X p q) : ¬ ∃ H, HomeX x H := by
  rintro ⟨H, h, -⟩
  exact M.apart ((h p (SevenLooseHalt.inner_of tm M.fp)).trans (h q (SevenLooseHalt.inner_of tm M.fq)).symm)

/-- A colour read for the own one under the level `X`, within `1/4` of the row, is the own one. -/
theorem own_colour (ha : a ∈ palette col) (s : Strip col X i (x i).2) (h : |(x i).2 - row X (rk (palette col) a)| ≤ 1 / 4) : a = col i := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  obtain ⟨s1, s2⟩ := s
  unfold rowOf row at s1 s2
  unfold row at h1 h2
  refine rk_eq_of_mem ha (mem_palette col i) ?_
  have u1 : (rk (palette col) a : ℝ) < rk (palette col) (col i) + 1 := by linarith
  have u2 : (rk (palette col) (col i) : ℝ) < rk (palette col) a + 1 := by linarith
  have u1 : rk (palette col) a < rk (palette col) (col i) + 1 := by exact_mod_cast u1
  have u2 : rk (palette col) (col i) < rk (palette col) a + 1 := by exact_mod_cast u2
  omega

/-- `p` is not above its row in a view of another robot. -/
theorem Brace.not_above (M : Brace x col X p q) (V : Views col x i a Y) (pi : p ≠ i) : (x p).2 ≤ rowOf col Y p := by
  by_contra h
  have pos : 0 < gap col x Y p := by unfold gap; linarith [not_le.1 h]
  obtain ⟨β, P, hP, hPc, tw, -⟩ := (V.others p pi M.fp).2 pos.ne'
  rcases tw with ⟨h, -⟩ | ⟨-, h⟩
  · linarith
  · exact M.opp β P hP h hPc

/-- **No level under `X` can be read by a robot that moves.**  Else `p` would be above its row and call the leader of the other half, which has not its colour. -/
theorem Brace.level_ge (M : Brace x col X p q) (V : Views col x i a Y) : X ≤ Y := by
  obtain ⟨p1, p2⟩ := M.bp
  by_cases pi : p = i
  swap
  · have := M.not_above V pi
    unfold rowOf row at this p1; linarith
  subst pi
  by_contra hY
  have hY := not_le.1 hY
  have q0 := (abs_le.1 (V.others q (fun h => M.ne (by rw [h])) M.fq).1).2
  obtain ⟨h1, h2⟩ := abs_le.1 V.own.1
  obtain ⟨d1, d2⟩ := M.diff
  have q1 := M.sq.1
  have u : ((x p).2 - rowOf col X p) + (X - Y) ≤ 1 / 2 := by
    unfold gap at q0
    rcases M.tight with h | h <;> unfold rowOf row at * <;> linarith
  have ea : a = col p := by
    refine rk_eq_of_mem V.mem (mem_palette col p) ?_
    unfold rowOf row at *
    have u1 : (rk (palette col) a : ℝ) < rk (palette col) (col p) + 1 := by linarith
    have u2 : (rk (palette col) (col p) : ℝ) < rk (palette col) a + 1 := by linarith
    have u1 : rk (palette col) a < rk (palette col) (col p) + 1 := by exact_mod_cast u1
    have u2 : rk (palette col) (col p) < rk (palette col) a + 1 := by exact_mod_cast u2
    omega
  subst ea
  have pos : 0 < (x p).2 - row Y (rk (palette col) (col p)) := by unfold rowOf row at p1; unfold row; linarith
  obtain ⟨β, P, hP, hPc, tw, -⟩ := V.own.2 pos.ne'
  rcases tw with ⟨h, -⟩ | ⟨-, h⟩
  · linarith
  · exact M.opp β P hP h hPc

/-- **One look of `p`**, both leaders on their base columns, no level above `X` read: it only sinks towards its row. -/
theorem Brace.look_firm (tm : Team x col e) (ho : ¬ Odd n) (home : ∀ b l, Leads x b l → (x l).1 = b) (M : Brace x col X p q) (up : ∀ a Y, Views col x p a Y → Y ≤ X) (hT : Turn col x p ρ z) :
    rowOf col X p ≤ z.2 ∧ z.2 ≤ (x p).2 := by
  obtain ⟨p1, p2⟩ := M.bp
  rcases SevenLastDown.look_why tm ho M.fp hT home with rfl | ⟨a, Y, V, γ, s, g0, g1, ez, hs⟩
  · exact ⟨p1, le_rfl⟩
  obtain rfl : Y = X := le_antisymm (up a Y V) (M.level_ge V)
  obtain rfl := own_colour V.mem ⟨by linarith, p2⟩ V.own.1
  have s0 : s = 0 := by
    rcases hs with ⟨-, ⟨β, P, hP, hPc, hw, -, cl⟩, -⟩ | ⟨-, β, P, hP, hPc, hw, -⟩ | ⟨h, -⟩
    · obtain ⟨k, k1, k2, k3⟩ := M.firm β P hP hPc hw
      exact absurd (cl k (fun h => by rw [h] at k3; exact lt_irrefl _ k3) k1.foll k2) (not_le.2 k3)
    · exact absurd hPc (M.opp β P hP hw)
    · exact h
  have ez : z.2 = (x p).2 + γ * (rowOf col Y p + s - (x p).2) := ez
  rw [s0] at ez
  constructor
  · rw [ez]; nlinarith [mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 p1)]
  · rw [ez]; nlinarith [mul_nonneg g0 (sub_nonneg.2 p1)]

/-- **One look of `q`**: it stays, or `p` is exactly on its row and the new target of `q` is within `1/4` of its row. -/
theorem Brace.look_free (tm : Team x col e) (ho : ¬ Odd n) (home : ∀ b l, Leads x b l → (x l).1 = b) (M : Brace x col X p q) (up : ∀ a Y, Views col x q a Y → Y ≤ X) (hT : Turn col x q ρ z) :
    z = x q ∨ ((x p).2 = rowOf col X p ∧ Strip col X q z.2) := by
  obtain ⟨q1, q2⟩ := M.sq
  rcases SevenLastDown.look_why tm ho M.fq hT home with h | ⟨a, Y, V, γ, s, g0, g1, ez, hs⟩
  · exact .inl h
  obtain rfl : Y = X := le_antisymm (up a Y V) (M.level_ge V)
  obtain rfl := own_colour V.mem M.sq V.own.1
  refine .inr ⟨le_antisymm (M.not_above V fun h => M.ne (by rw [h])) M.bp.1, ?_⟩
  have s1 : -(1 / 4) ≤ s ∧ s ≤ 1 / 4 := by rcases hs with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> constructor <;> linarith
  have ez : z.2 = (x q).2 + γ * (rowOf col Y q + s - (x q).2) := ez
  constructor
  · rw [ez]; nlinarith [mul_nonneg g0 (by linarith [s1.1] : 0 ≤ s + 1 / 4), mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 q1)]
  · rw [ez]; nlinarith [mul_nonneg g0 (sub_nonneg.2 s1.2), mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 q2)]

/-- The level of a service that a robot other than `p` sees, both leaders on their base columns, is `X` or higher. -/
theorem Brace.serve_ge (tm : Team x col e) (ho : ¬ Odd n) (home : ∀ b l, Leads x b l → (x l).1 = b) (M : Brace x col X p q) (hc : ∀ j, c j ∈ palette col) (cp : c p = col p) (cq : c q = col q)
    (h : InService n (palette col) (Shown x c v) Ξ) : X ≤ Ξ + v := by
  obtain ⟨d1, d2⟩ := M.diff
  have p1 := M.bp.1
  rcases serve_good tm ho home hc h M.fp with h1 | h1
  · exfalso
    rcases serve_good tm ho home hc h M.fq with h2 | h2
    · exact M.apart (by linarith)
    · rw [cq] at h2
      refine int_half (d := (rk (palette col) (col p) : ℤ)) d1 d2 ?_
      unfold rowOf row; push_cast; linarith
  · rw [cp] at h1
    unfold rowOf row at p1; linarith

/-- **The level of any view, whatever colours it gives to the leaders and to the robot that looks, is at least `X - 1/4`**, both leaders on their base columns. -/
theorem Brace.any_ge (tm : Team x col e) (ho : ¬ Odd n) (home : ∀ b l, Leads x b l → (x l).1 = b) (M : Brace x col X p q) (hc : ∀ j, c j ∈ palette col)
    (cf : ∀ f, f ≠ i → Foll n (x f).1 → c f = col f) (h : InService n (palette col) (Shown x c v) Ξ ∨ InFinal n (palette col) (Shown x c v) Ξ) : X - 1 / 4 ≤ Ξ + v := by
  obtain ⟨d1, d2⟩ := M.diff
  have p1 := M.bp.1
  obtain ⟨q1, q2⟩ := M.sq
  have near : InFinal n (palette col) (Shown x c v) Ξ → ∀ f, Foll n (x f).1 → |(x f).2 - v - (Ξ - ((rk (palette col) (c f) : ℝ) + 1 / 2))| ≤ 1 / 4 := fun h f hf => (h.1 _ (Shown.mem f) hf).1
  by_cases pi : p = i
  · have cq := cf q (fun h => M.ne (by rw [pi, h])) M.fq
    rcases h with h | h
    · rcases serve_good tm ho home hc h M.fq with h2 | h2
      · exfalso
        rcases serve_good tm ho home hc h M.fp with h1 | h1
        · exact M.apart (by linarith)
        · refine int_half (d := (rk (palette col) (col p) : ℤ) - rk (palette col) (col q) - rk (palette col) (c p) - 1) d1 d2 ?_
          unfold rowOf row; push_cast; linarith
      · rw [cq] at h2; unfold rowOf row at q1; linarith
    · have h2 := near h q M.fq
      rw [cq] at h2
      obtain ⟨a1, a2⟩ := abs_le.1 h2
      rcases M.tight with t | t
      · by_contra hL
        have hL := not_le.1 hL
        obtain ⟨b1, b2⟩ := abs_le.1 (near h p M.fp)
        unfold rowOf row at t q1
        have u1 : (rk (palette col) (c p) : ℝ) < rk (palette col) (col p) := by linarith
        have u2 : (rk (palette col) (col p) : ℝ) < rk (palette col) (c p) + 1 := by linarith
        have u1 : rk (palette col) (c p) < rk (palette col) (col p) := by exact_mod_cast u1
        have u2 : rk (palette col) (col p) < rk (palette col) (c p) + 1 := by exact_mod_cast u2
        omega
      · unfold rowOf row at t; linarith
  · have cp := cf p pi M.fp
    rcases h with h | h
    · rcases serve_good tm ho home hc h M.fp with h1 | h1
      · exfalso
        rcases serve_good tm ho home hc h M.fq with h2 | h2
        · exact M.apart (by linarith)
        · refine int_half (d := (rk (palette col) (col p) : ℤ) - rk (palette col) (col q) + rk (palette col) (c q)) d1 d2 ?_
          unfold rowOf row; push_cast; linarith
      · rw [cp] at h1; unfold rowOf row at p1; linarith
    · have h2 := near h p M.fp
      rw [cp] at h2
      unfold rowOf row at p1
      linarith [(abs_le.1 h2).2]

/-- **Two followers more than `7/12` under their rows: no level fits any view.** -/
theorem Brace.shut (tm : Team x col e) (ho : ¬ Odd n) (home : ∀ b l, Leads x b l → (x l).1 = b) (M : Brace x col X p q) (fg : f ≠ g) (hf : Foll n (x f).1) (hg : Foll n (x g).1)
    (lf : (x f).2 < rowOf col X f - 7 / 12) (lg : (x g).2 < rowOf col X g - 7 / 12) : Shut x col := by
  intro i c v Ξ hc cf hS
  have h3 := M.any_ge tm ho home hc cf hS
  have key : ∀ k, k ≠ i → Foll n (x k).1 → ¬ (x k).2 < rowOf col X k - 7 / 12 := fun k ki hk hl => by
    have h4 := foll_ge hk hS
    rw [cf k ki hk] at h4
    unfold rowOf row at hl
    linarith
  by_cases h : f = i
  · exact key g (fun h' => fg (h.trans h'.symm)) hg lg
  · exact key f h hf lf

/-- **One look of a leader on its base column in a good view**: it stays on the column. -/
theorem Brace.lead_stays (tm : Team x col e) (ho : ¬ Odd n) (hW : ¬ ∃ H, WaitX x H) (home : ∀ b l, Leads x b l → (x l).1 = b) (M : Brace x col X p q)
    (ceil : ∀ k, Foll n (x k).1 → (x k).2 ≤ X - 1) (hP : Leads x β P) (hT : Turn col x P ρ z) (hS : Snd col x P) : z.1 = β := by
  have hn := tm.n5
  have hH := M.no_home tm
  have ne : ∀ {f}, Foll n (x f).1 → f ≠ P := fun hf h => tm.not_foll hP (h ▸ hf)
  obtain ⟨d, hd, hN, Ξ, hI⟩ := id hS
  have eS : SevenSeenInside.seenBy col x P d = Shown x (fun j => if j = P then d else col j) 0 := by
    unfold Shown
    refine Finset.image_congr fun j _ => ?_
    simp only [sub_zero]
  have hc : ∀ j, (if j = P then d else col j) ∈ palette col := fun j => by split_ifs; exacts [hd, mem_palette col j]
  have hI : InService n (palette col) (SevenSeenInside.seenBy col x P d) Ξ ∨ InFinal n (palette col) (SevenSeenInside.seenBy col x P d) Ξ := hI
  rcases hI with hI | hI
  · have hI' := hI
    rw [eS] at hI'
    have l1 := M.serve_ge (v := 0) (Ξ := Ξ) tm ho home hc (ite_eq_right (ne M.fp)) (ite_eq_right (ne M.fq)) hI'
    have top : (x P).2 = Ξ := by
      rcases hI'.2.2 β hP.1 _ (Shown.mem P) hP.2 with h | ⟨k, hk, hf, hw, ⟨s, s0, s1, h1, h2⟩, -⟩
      · have : (x P).2 - 0 = Ξ := congrArg Prod.snd h
        linarith
      · obtain ⟨j, rfl⟩ := Shown.ex hk
        have h4 := (SevenRowGroups.sig_point hn ho hP.1 (tm.onCol hf) hw hf (rk_pos (hc j)) (rk_le _ _) (Ξ := Ξ)).1
        have h1 : (x P).1 - β = s * ((sig n (palette col).card β Ξ (x j).1 (rk (palette col) (if j = P then d else col j))).1 - β) := h1
        rw [home β P hP, sub_self] at h1
        rcases mul_eq_zero.1 h1.symm with h5 | h5
        · have h2 : (x P).2 - 0 - Ξ = s * _ := h2
          rw [h5, zero_mul] at h2; linarith
        · rw [sub_eq_zero.1 h5, SevenOver.offs_self] at h4
          exact absurd h4 (lt_irrefl _)
    rcases lead_look tm ho hP hT hH hW hS hP (fun k hk => by linarith [ceil k hk]) M.fp M.fq M.ne with ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · exact absurd (home β P hP) h
  · have hex : ∃ k, Foll n (x k).1 ∧ gap col x Ξ k = 0 := by
      by_contra no
      push Not at no
      exact M.ne (((hI.1 _ (SevenSeenInside.mem_seenBy (ne M.fq)) M.fq).2 (no q M.fq)).1 _ (SevenSeenInside.mem_seenBy (ne M.fp)) M.fp (no p M.fp))
    obtain ⟨zt, γ, -, -, ez, -, h⟩ := SevenSeenOver.lead_go tm ho hP hT hH hW (fun b l hl => (hN b hl.1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ l)) hl.2).2) hd hI hex
    have z1 : zt.1 = β := by
      rcases h with ⟨-, h⟩ | ⟨-, h, -⟩
      · rw [h]
      · exact h
    rw [ez, SevenOver.part_fst, z1, home β P hP]; ring

/-- **A look of a follower of the half of `l` while `l` is not strictly inside and `l'` is off its base column: it stays.** -/
theorem look_beside (tm : Team x col e) (ho : ¬ Odd n) (hW : ¬ ∃ H, WaitX x H) (hH : ¬ ∃ H, HomeX x H) (hl : Leads x b l) (hl' : Leads x b' l') (held : 0 ≤ offs b (x l).1) (off' : (x l').1 ≠ b')
    (hk : Foll n (x k).1 ∧ Own b (x k).1) (hT : Turn col x k ρ z) : z = x k := by
  rcases SevenSeenService.foll_look tm hW hH hk.1 hT with h | home | ⟨β, P, hP, hown, Ξ, d, k1, k2, hs, -⟩
  · exact h
  · exact absurd (home b' l' hl') off'
  · exfalso
    obtain rfl := own_unique hl.1 hP.1 (tm.onCol hk.1) hk.2 hown
    obtain rfl := tm.lead_one hl hP
    have h1 := (SevenRowGroups.sig_point (Ξ := Ξ) tm.n5 ho hl.1 (tm.onCol hk.1) hown hk.1 k1 k2).1
    rw [← hs] at h1
    exact absurd held (not_le.2 h1)

/-- **A look of a follower `j` of the half of `l'` while `l'` is off its base column**, not lower than the signal point of `j` under `X`, and `l` is not strictly inside.  A follower `k` of the half of `l` is within `1/4` of its row for `X`, and another one, `f`, of the half of `l'` is not above
its row.  Then `j` stays, or sinks, but not under its row for `X`: it is not called for a later rank than its own. -/
theorem look_called (tm : Team x col e) (ho : ¬ Odd n) (hW : ¬ ∃ H, WaitX x H) (hH : ¬ ∃ H, HomeX x H) (hl : Leads x b l) (hl' : Leads x b' l') (held : 0 ≤ offs b (x l).1) (hφ : φ ≤ (x l').2) (high : X - 1 / 3 ≤ φ)
    (off' : (x l').1 ≠ b') (hf : Foll n (x f).1 ∧ Own b' (x f).1) (fj : f ≠ j) (lf : (x f).2 ≤ rowOf col X f) (hj : Foll n (x j).1 ∧ Own b' (x j).1) (kin : X - deep x col b' j ≤ φ)
    (hk : Foll n (x k).1 ∧ Own b (x k).1) (kj : k ≠ j) (sk : Strip col X k (x k).2) (hT : Turn col x j ρ z) : z = x j ∨ (rowOf col X j ≤ z.2 ∧ z.2 ≤ (x j).2) := by
  rcases SevenSeenService.foll_look tm hW hH hj.1 hT with h | home | ⟨β, P, hP, hown, Ξ, d, k1, k2, hs, oth, -, z1, z2⟩
  · exact .inl h
  · exact absurd (home b' l' hl') off'
  obtain rfl := own_unique hl'.1 hP.1 (tm.onCol hj.1) hj.2 hown
  obtain rfl := tm.lead_one hl' hP
  rcases SevenLastBadInside.gate tm hW hH hj.1 hT with h | ⟨c, hc, cf, Z, hS⟩
  · exact .inl h
  have l1 := lead_le tm ho hl' hc hS
  have rq := SevenLastBadInside.rank_ge col k
  have rf := SevenLastBadInside.rank_ge col f
  obtain ⟨q1, q2⟩ := sk
  have G := SevenLastHomeInside.signs_of tm ho hl'.1
  have mj : j ∈ halfOf x b' := mem_half.2 hj
  have mf : f ∈ halfOf x b' := mem_half.2 hf
  obtain ⟨-, s2, -, -⟩ := SevenRowGroups.sig_point (Ξ := Ξ) tm.n5 ho hl'.1 (tm.onCol hj.1) hj.2 hj.1 k1 k2
  rw [← hs] at s2
  have e2 : (x l').2 = Ξ - ptS x col b' j d := by
    rw [hs]; unfold ptS sig; simp only; ring
  -- `l'` is on no signal point of `f`
  have nof : ∀ Λ, x l' ≠ signalFor col x b' Λ f := fun Λ h => by
    have e3 : ptC x col b' j d = ptC x col b' f (rk (palette col) (col f)) := by
      have h1 := congrArg Prod.fst (hs.symm.trans h)
      unfold ptC
      exact congrArg (fun u => -offs b' u) h1
    obtain ⟨-, a2, a3⟩ := G.pos j mj d k1 k2
    obtain ⟨-, b2, b3⟩ := G.pos f mf _ (rk_pos (mem_palette col f)) (rk_le _ _)
    have e4 : ptS x col b' j d = ptS x col b' f (rk (palette col) (col f)) := by
      rw [e3] at a3
      nlinarith
    rcases lt_trichotomy (far x b' f) (far x b' j) with h | h | h
    · exact (G.far f mf j mj h _ _ (rk_pos (mem_palette col f)) (rk_le _ _) k1 k2).ne e4.symm
    · exact fj (SevenHaltSix.only_one tm ho hl'.1 hf.1 hj.1 h.le h.ge)
    · exact (G.far j mj f mf h _ _ k1 k2 (rk_pos (mem_palette col f)) (rk_le _ _)).ne e4
  -- the followers `k` and `f` are on their rows for the level of the view
  have both : (x k).2 = rowOf col (Z + (x j).2) k ∧ (x f).2 = rowOf col (Z + (x j).2) f := by
    rcases hS with hI | hI
    · constructor
      · rcases svc_foll (cf k kj hk.1) hk.1 hI with h | h | ⟨β, p, hp, op, h, -⟩
        · unfold rowOf row at q2; linarith
        · exact h
        · exfalso
          obtain rfl := own_unique hl.1 hp.1 (tm.onCol hk.1) hk.2 op
          obtain rfl := tm.lead_one hl hp
          have h1 := (SevenRowGroups.sig_point (Ξ := Z + (x j).2) tm.n5 ho hl.1 (tm.onCol hk.1) op hk.1 (rk_pos (mem_palette col k)) (rk_le _ _)).1
          have h : x l = sig n (palette col).card b (Z + (x j).2) (x k).1 (rk (palette col) (col k)) := h
          rw [← h] at h1
          exact absurd held (not_le.2 h1)
      · rcases svc_foll (cf f fj hf.1) hf.1 hI with h | h | ⟨β, p, hp, op, h, -⟩
        · unfold rowOf row at lf; linarith
        · exact h
        · exfalso
          obtain rfl := own_unique hl'.1 hp.1 (tm.onCol hf.1) hf.2 op
          obtain rfl := tm.lead_one hl' hp
          exact nof _ h
    · have all : ∀ q ∈ Shown x c (x j).2, Foll n q.1.1 → Right (palette col) Z q := by
        rcases hI.2 b' hl'.1 _ (Shown.mem l') hl'.2 with ⟨-, h, -⟩ | h | ⟨h, -⟩ | ⟨h, -⟩
        · exact absurd h off'
        · exact absurd (congrArg Prod.fst h) off'
        · exact absurd h off'
        · exact h
      have on : ∀ g, g ≠ j → Foll n (x g).1 → (x g).2 = rowOf col (Z + (x j).2) g := fun g gi fg => by
        have h : (x g).2 - (x j).2 = Z - ((rk (palette col) (c g) : ℝ) + 1 / 2) := all _ (Shown.mem g) fg
        rw [cf g gi fg] at h
        unfold rowOf row; linarith
      exact ⟨on k kj hk.1, on f fj hf.1⟩
  obtain ⟨c1, c2⟩ := both
  have eΞ : Ξ = Z + (x j).2 := by
    rcases oth f hf.1 hf.2 fj with h | h
    · unfold rowOf row at lf; linarith
    · unfold rowOf row at h c2; linarith
  have c3 : Ξ ≤ X := by unfold rowOf row at c2 lf; linarith
  have c4 : X - 1 / 4 ≤ Ξ := by unfold rowOf row at c1 q1; linarith
  refine .inr ⟨?_, z2⟩
  unfold deep at kin
  rcases lt_trichotomy d (rk (palette col) (col j)) with h | h | h
  · have h : (d : ℝ) + 1 ≤ rk (palette col) (col j) := by exact_mod_cast h
    unfold rowOf row; unfold row at z1; linarith
  · subst h
    have : X ≤ Ξ := by linarith
    unfold rowOf row; unfold row at z1; linarith
  · have := G.turn j mj _ d (rk_pos (mem_palette col j)) k2 h
    linarith

end view

/-! ## 2. One event -/

section event

open SevenOver (HomeX)
open SevenSpan (plc tgt)
open SevenMixed (Duo Snd)
open SevenLastFalls (Views)
open SevenLooseBreak (Low Opn)
open SevenLoosePending (team_le)
open SevenLooseHalt (inner_of)
open SevenRowGroups (offs_base)
open SevenLastManyEightRest (Blind Off)
open SevenLastHomeInPerchThree (Up Held Sight3 Aims Sunk2 row_deep shut_of)
open SevenLastHomeInFallen (Band Firm firm_at held_next)
open SevenLastHomeInMarks (Crew deep deep_at up_reads level_le Reading.mix)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' X φ : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f g i j k p q : Fin w.1.n} {t T : ℕ}

/-- **`Brace` in a run, with the targets**: `p` sinks towards its row and not under it, `q` is within `1/4` of its row with its target; and `p` is exactly on its row, or `q` is at rest exactly on its row. -/
structure Tied (r : SepERun (axesAt δ) program w.1 w.junk) (α c X : ℝ) (p q : Fin w.1.n) (t : ℕ) : Prop where
  ip : Inner w.1.n (plc r α c t p).1
  iq : Inner w.1.n (plc r α c t q).1
  ne : w.1.col p ≠ w.1.col q
  firm : Firm (plc r α c t) w.1.col p
  opp : ∀ β P, Leads (plc r α c t) β P → ¬ Own β (plc r α c t p).1 → w.1.col P ≠ w.1.col p
  top : (plc r α c t p).2 ≤ rowOf w.1.col X p + 1 / 4
  aim : rowOf w.1.col X p ≤ (tgt r α c t p).2 ∧ (tgt r α c t p).2 ≤ (plc r α c t p).2
  sq : Strip w.1.col X q (plc r α c t q).2 ∧ Strip w.1.col X q (tgt r α c t q).2
  tight : (plc r α c t p).2 = rowOf w.1.col X p ∨ ((plc r α c t q).2 = rowOf w.1.col X q ∧ (tgt r α c t q).2 = rowOf w.1.col X q)

theorem Tied.brace (S : Tied r α c X p q t) : Brace (plc r α c t) w.1.col X p q :=
  ⟨S.ip.foll, S.iq.foll, S.ne, S.firm, S.opp, ⟨S.aim.1.trans S.aim.2, S.top⟩, S.sq.1, S.tight.imp id And.left⟩

/-- Leaders and columns do not change. -/
theorem opp_at (D : Duo r α c e b b' l l') (hp : Inner w.1.n (plc r α c t p).1) (h : ∀ β P, Leads (plc r α c t) β P → ¬ Own β (plc r α c t p).1 → w.1.col P ≠ w.1.col p) (t' : ℕ) :
    ∀ β P, Leads (plc r α c t') β P → ¬ Own β (plc r α c t' p).1 → w.1.col P ≠ w.1.col p := fun β P hP h1 => by
  have hP' : Leads (plc r α c t) β P := by
    rcases D.third hP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [D.lead t, D.lead' t]
  rw [D.column t' hp] at h1
  exact h β P hP' h1

/-- **One event of the two followers**, from their looks. -/
theorem Tied.next (D : Duo r α c e b b' l l') (S : Tied r α c X p q t) (lp : r.Looks t p → rowOf w.1.col X p ≤ (tgt r α c (t + 1) p).2 ∧ (tgt r α c (t + 1) p).2 ≤ (plc r α c t p).2)
    (lq : r.Looks t q → (tgt r α c (t + 1) q).2 = (plc r α c t q).2 ∨ ((plc r α c t p).2 = rowOf w.1.col X p ∧ Strip w.1.col X q (tgt r α c (t + 1) q).2)) : Tied r α c X p q (t + 1) := by
  obtain ⟨a1, a2⟩ := S.aim
  have mix' : ∀ {B u v γ : ℝ}, 0 ≤ γ → γ ≤ 1 → B ≤ u → B ≤ v → B ≤ u + γ * (v - u) := fun g0 g1 h1 h2 => by
    nlinarith [mul_nonneg g0 (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 h1)]
  have P1 : (plc r α c (t + 1) p).2 ≤ (plc r α c t p).2 ∧ rowOf w.1.col X p ≤ (tgt r α c (t + 1) p).2 ∧ (tgt r α c (t + 1) p).2 ≤ (plc r α c (t + 1) p).2 := by
    rcases D.one t p with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e1, e2, SevenOver.part_snd]
      exact ⟨Reading.mix g0 g1 le_rfl a2, a1, mix' g0 g1 a2 le_rfl⟩
    · rw [e1]; exact ⟨le_rfl, lp hl⟩
  have Q1 : (Strip w.1.col X q (plc r α c (t + 1) q).2 ∧ Strip w.1.col X q (tgt r α c (t + 1) q).2) ∧ ((plc r α c t p).2 = rowOf w.1.col X p ∨
      ((plc r α c (t + 1) q).2 = rowOf w.1.col X q ∧ (tgt r α c (t + 1) q).2 = rowOf w.1.col X q)) := by
    obtain ⟨⟨s1, s2⟩, s3, s4⟩ := S.sq
    rcases D.one t q with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e1, e2, SevenOver.part_snd]
      refine ⟨⟨⟨mix' g0 g1 s1 s3, Reading.mix g0 g1 s2 s4⟩, s3, s4⟩, S.tight.imp id fun ⟨h1, h2⟩ => ⟨?_, h2⟩⟩
      rw [h1, h2]; ring
    · rw [e1]
      rcases lq hl with h | ⟨h1, h2⟩
      · rw [h]; exact ⟨⟨⟨s1, s2⟩, s1, s2⟩, S.tight.imp id fun h => ⟨h.1, h.1⟩⟩
      · exact ⟨⟨⟨s1, s2⟩, h2⟩, .inl h1⟩
  exact ⟨D.inner _ S.ip, D.inner _ S.iq, S.ne, firm_at D S.ip S.firm _, opp_at D S.ip S.opp _, P1.1.trans S.top, P1.2, Q1.1, Q1.2.imp (fun h => le_antisymm (P1.1.trans h.le) (P1.2.1.trans P1.2.2)) id⟩

/-- **The state that is followed**: the companions `f`, `g` of `j` (`Crew`); `l` is not strictly inside; `l'` is up at `φ`, not lower than the signal point of `j` under `X`, or it is not strictly inside either; `j` is in the half of `l'`, `k` in the one of `l`, and they are `Tied` in one order or the
other. -/
structure Braced (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' f g j k : Fin w.1.n) (X φ : ℝ) (t : ℕ) : Prop where
  crew : Crew r α c b b' l' f g X t
  held : Held r α c b l t
  lead' : (Up r α c b' (φ + 1 / 3) l' t ∧ (2 / 5 ≤ offs b (plc r α c t l).1 → 2 / 5 ≤ offs b (tgt r α c t l).1)) ∨ Held r α c b' l' t
  high : X - 1 / 3 ≤ φ
  depth : X - deep (plc r α c t) w.1.col b' j ≤ φ
  oj : Own b' (plc r α c t j).1
  ok : Own b (plc r α c t k).1
  tied : Tied r α c X j k t ∨ Tied r α c X k j t

theorem Braced.pair (S : Braced r α c b b' l l' f g j k X φ t) : (Inner w.1.n (plc r α c t j).1 ∧ Inner w.1.n (plc r α c t k).1 ∧ w.1.col j ≠ w.1.col k ∧ (plc r α c t j).2 ≠ (plc r α c t k).2) ∧
    (Strip w.1.col X j (plc r α c t j).2 ∧ Strip w.1.col X j (tgt r α c t j).2) ∧ Strip w.1.col X k (plc r α c t k).2 := by
  have st : ∀ {p q}, Tied r α c X p q t → Strip w.1.col X p (plc r α c t p).2 ∧ Strip w.1.col X p (tgt r α c t p).2 := fun T => by
    obtain ⟨a1, a2⟩ := T.aim
    have := T.top
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  rcases S.tied with T | T
  · exact ⟨⟨T.ip, T.iq, T.ne, T.brace.apart⟩, st T, T.sq.1⟩
  · exact ⟨⟨T.iq, T.ip, T.ne.symm, T.brace.apart.symm⟩, T.sq, (st T).1⟩

theorem Braced.no_home (S : Braced r α c b b' l l' f g j k X φ t) : ¬ ∃ H, HomeX (plc r α c t) H := by
  rintro ⟨H, h, -⟩
  obtain ⟨⟨h1, h2, -, h3⟩, -⟩ := S.pair
  exact h3 ((h j h1).trans (h k h2).symm)

/-- What the leaders see while `l'` is up at `φ`. -/
theorem Braced.sight (D : Duo r α c e b b' l l') (S : Braced r α c b b' l l' f g j k X φ t) (U : Up r α c b' (φ + 1 / 3) l' t) : Sight3 r α c (φ + 1 / 3) t := by
  obtain ⟨⟨h1, h2, h3, -⟩, -⟩ := S.pair
  exact ⟨fun k hk => by linarith [(S.crew.ceil k hk).1, S.high], ⟨f, S.crew.inf.1, by linarith [S.crew.af.1, row_deep (w := w) X f, S.high]⟩, ⟨j, k, h1, h2, h3⟩, ⟨b', l', D.lead' t, U.high.1, U.inn⟩⟩

/-- **One event of the state**: the state again, or `l'` has left its base outwards. -/
theorem Braced.next (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (ht : t ≤ T) (S : Braced r α c b b' l l' f g j k X φ t) :
    Braced r α c b b' l l' f g j k X φ (t + 1) ∨ ∃ Y, Off r α c b b' Y l l' f (t + 1) := by
  have D := O.duo
  have hH := S.no_home
  have C := S.crew
  obtain ⟨⟨ij, ik, hjk, -⟩, ⟨sj, sj'⟩, sk⟩ := S.pair
  have fj : f ≠ j := fun h => by subst h; linarith [C.af.2, sj'.1]
  have gj : g ≠ j := fun h => by subst h; linarith [C.ag.2, sj'.1]
  have col : ∀ {k}, Inner w.1.n (plc r α c t k).1 → (plc r α c (t + 1) k).1 = (plc r α c t k).1 := fun hk => D.column (t + 1) hk
  have tm : ¬ (∃ β P, Leads (plc r α c t) β P ∧ 0 < offs β (plc r α c t P).1) → Team (plc r α c t) w.1.col e := fun out => team_le D fun β P hP => not_lt.1 fun h => out ⟨β, P, hP, h⟩
  have on : ∀ {β P}, Leads (plc r α c t) β P → 0 ≤ offs β (plc r α c t P).1 → ¬ (∃ β P, Leads (plc r α c t) β P ∧ 0 < offs β (plc r α c t P).1) → (plc r α c t P).1 = β := fun {β P} hP h0 out => by
    have hb := SevenRowGroups.ne_zero D.n5 D.even hP.1
    exact SevenReturns.offs_inj hb (by rw [offs_base hb]; exact le_antisymm (not_lt.1 fun h => out ⟨β, P, hP, h⟩) h0)
  -- the companions are neither `j` nor `k`
  have nk : ∀ {h}, Inner w.1.n (plc r α c t h).1 ∧ Own b' (plc r α c t h).1 → ¬ (∃ β P, Leads (plc r α c t) β P ∧ 0 < offs β (plc r α c t P).1) → h ≠ k := fun hh out h => by
    subst h; exact D.ne (own_unique (D.lead t).1 (D.lead' t).1 ((tm out).onCol hh.1.foll) S.ok hh.2)
  -- the two leaders on their base columns: what `p` and `q` do
  have athome : ∀ {p q}, Tied r α c X p q t → (p = j ∧ q = k ∨ p = k ∧ q = j) → (¬ (∃ β P, Leads (plc r α c t) β P ∧ 0 < offs β (plc r α c t P).1) → (plc r α c t l').1 = b') → Tied r α c X p q (t + 1) := fun {p q} T pq h' => by
    have row : rowOf w.1.col X p ≤ (plc r α c t p).2 := T.aim.1.trans T.aim.2
    by_cases out : ∃ β P, Leads (plc r α c t) β P ∧ 0 < offs β (plc r α c t P).1
    · obtain ⟨β, P, hP, h⟩ := out
      refine T.next D (fun hl => ?_) fun hl => .inl ?_
      · rw [SevenLastInsideOld.out_still O ht T.ip (D.look hl).2.2 hP h]; exact ⟨row, le_rfl⟩
      · rw [SevenLastInsideOld.out_still O ht T.iq (D.look hl).2.2 hP h]
    have home : ∀ β P, Leads (plc r α c t) β P → (plc r α c t P).1 = β := fun β P hP => by
      rcases D.third hP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [on hP S.held.1 out, h' out]
    have up : ∀ i, i = j ∨ i = k → ∀ a Y, Views w.1.col (plc r α c t) i a Y → Y ≤ X := fun i hi a Y V => by
      have n1 : f ≠ i ∧ g ≠ i := by
        rcases hi with rfl | rfl
        exacts [⟨fj, gj⟩, ⟨nk C.inf out, nk C.ing out⟩]
      exact level_le (tm out) D.even V (D.lead' t).1 C.ne n1.1 n1.2 ⟨C.inf.1.foll, C.inf.2⟩ ⟨C.ing.1.foll, C.ing.2⟩ C.af.1 C.ag.1
    refine T.next D (fun hl => ?_) fun hl => ?_
    · exact T.brace.look_firm (tm out) D.even home (up p (by rcases pq with h | h; exacts [.inl h.1, .inr h.1])) (D.look hl).2.2
    · exact (T.brace.look_free (tm out) D.even home (up q (by rcases pq with h | h; exacts [.inr h.2, .inl h.2])) (D.look hl).2.2).imp (fun h => by rw [h]) id
  have depth : X - deep (plc r α c (t + 1)) w.1.col b' j ≤ φ := by
    rw [deep_at D ij]; exact S.depth
  have oj : Own b' (plc r α c (t + 1) j).1 := by rw [col ij]; exact S.oj
  have ok : Own b (plc r α c (t + 1) k).1 := by rw [col ik]; exact S.ok
  rcases S.lead' with ⟨R, rim⟩ | H'
  · -- `l'` is up
    have V := S.sight D R
    obtain ⟨⟨u1, u2⟩, u3, u4⟩ := id R
    have hφ : φ ≤ (plc r α c t l').2 := by linarith
    have C' := C.next D n8 fun i hi hl => up_reads O n8 ht hH (fun k hk => (C.ceil k hk).1) ⟨b', l', D.lead' t, S.high.trans hφ⟩ hi hl
    have tied : Tied r α c X j k (t + 1) ∨ Tied r α c X k j (t + 1) := by
      by_cases h' : (plc r α c t l').1 = b'
      · exact S.tied.imp (fun T => athome T (.inl ⟨rfl, rfl⟩) fun _ => h') fun T => athome T (.inr ⟨rfl, rfl⟩) fun _ => h'
      have lk : r.Looks t k → (tgt r α c (t + 1) k).2 = (plc r α c t k).2 := fun hl => by
        by_cases out : ∃ β P, Leads (plc r α c t) β P ∧ 0 < offs β (plc r α c t P).1
        · obtain ⟨β, P, hP, h⟩ := out
          rw [SevenLastInsideOld.out_still O ht ik (D.look hl).2.2 hP h]
        · rw [look_beside (tm out) D.even (O.no_wait ht) hH (D.lead t) (D.lead' t) S.held.1 h' ⟨ik.foll, S.ok⟩ (D.look hl).2.2]
      have lj : r.Looks t j → (tgt r α c (t + 1) j).2 = (plc r α c t j).2 ∨ (rowOf w.1.col X j ≤ (tgt r α c (t + 1) j).2 ∧ (tgt r α c (t + 1) j).2 ≤ (plc r α c t j).2) := fun hl => by
        by_cases out : ∃ β P, Leads (plc r α c t) β P ∧ 0 < offs β (plc r α c t P).1
        · obtain ⟨β, P, hP, h⟩ := out
          exact .inl (by rw [SevenLastInsideOld.out_still O ht ij (D.look hl).2.2 hP h])
        · exact (look_called (tm out) D.even (O.no_wait ht) hH (D.lead t) (D.lead' t) S.held.1 hφ S.high h' ⟨C.inf.1.foll, C.inf.2⟩ fj C.af.1 ⟨ij.foll, S.oj⟩ S.depth ⟨ik.foll, S.ok⟩
            (fun h => hjk (by rw [h])) sk (D.look hl).2.2).imp (fun h => by rw [h]) id
      rcases S.tied with T | T
      · exact .inl (T.next D (fun hl => (lj hl).elim (fun h => by rw [h]; exact ⟨T.aim.1.trans T.aim.2, le_rfl⟩) id) fun hl => .inl (lk hl))
      · refine .inr (T.next D (fun hl => by rw [lk hl]; exact ⟨T.aim.1.trans T.aim.2, le_rfl⟩) fun hl => ?_)
        rcases lj hl with h | ⟨h1, h2⟩
        · exact .inl h
        · rcases T.tight with h | ⟨h, -⟩
          · exact .inr ⟨h, by linarith, h2.trans sj.2⟩
          · exact .inl (le_antisymm h2 (h.le.trans h1))
    have held := S.held.next O.symm ht V
    have rim := V.rim D.symm rim
    rcases R.next O ht V with h | ⟨a1, a2, a3⟩ | ⟨-, -, h⟩
    · exact .inl ⟨C', held, .inl ⟨h, rim⟩, S.high, depth, oj, ok, tied⟩
    · have := row_deep (w := w) X f
      have := S.high
      exact .inr ⟨_, a1, rim, C'.inf.1, ⟨by linarith [C'.af.1], by linarith [C'.af.2]⟩, .inl ⟨rfl, a3⟩⟩
    · exact .inl ⟨C', held, .inr h, S.high, depth, oj, ok, tied⟩
  · -- both leaders are home or outside
    have home : ¬ (∃ β P, Leads (plc r α c t) β P ∧ 0 < offs β (plc r α c t P).1) → ∀ β P, Leads (plc r α c t) β P → (plc r α c t P).1 = β := fun out β P hP => by
      rcases D.third hP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [on hP S.held.1 out, on hP H'.1 out]
    have C' := C.next D n8 fun i hi hl => by
      by_cases out : ∃ β P, Leads (plc r α c t) β P ∧ 0 < offs β (plc r α c t P).1
      · obtain ⟨β, P, hP, h⟩ := out
        exact .inl (by rw [SevenLastInsideOld.out_still O ht hi (D.look hl).2.2 hP h])
      · exact .inr ⟨home out, tm out, fun a Y V => by
          have : X ≤ Y := S.tied.elim (fun T => T.brace.level_ge V) fun T => T.brace.level_ge V
          linarith⟩
    have good : ∀ {β P}, Leads (plc r α c t) β P → Snd w.1.col (plc r α c t) P → r.Looks t P → (tgt r α c (t + 1) P).1 = β := fun {β P} hP hS hl => by
      have out : ¬ ∃ β P, Leads (plc r α c t) β P ∧ 0 < offs β (plc r α c t P).1 := by
        rintro ⟨β', P', hP', h⟩
        exact SevenMixed.out_not_snd hP' h (SevenRowGroups.ne_zero D.n5 D.even hP'.1) P hS
      have ceil : ∀ k, Foll w.1.n (plc r α c t k).1 → (plc r α c t k).2 ≤ X - 1 := fun k hk => (C.ceil k (inner_of (tm out) hk)).1
      rcases S.tied with T | T
      · exact T.brace.lead_stays (tm out) D.even (O.no_wait ht) (home out) ceil hP (D.look hl).2.2 hS
      · exact T.brace.lead_stays (tm out) D.even (O.no_wait ht) (home out) ceil hP (D.look hl).2.2 hS
    have h' := fun out => home out b' l' (D.lead' t)
    exact .inl ⟨C', held_next D.symm hH S.held (good (D.lead t)), .inr (held_next D hH H' (good (D.lead' t))), S.high, depth, oj, ok,
      S.tied.imp (fun T => athome T (.inl ⟨rfl, rfl⟩) h') fun T => athome T (.inr ⟨rfl, rfl⟩) h'⟩

/-- **Both companions sunk: every view is blind.** -/
theorem Braced.blind (D : Duo r α c e b b' l l') (S : Braced r α c b b' l l' f g j k X φ t) (L : Sunk2 r α c X f g t) : Blind r α c t := by
  by_cases out : ∃ β P, Leads (plc r α c t) β P ∧ 0 < offs β (plc r α c t P).1
  · exact .inl out
  have tm : Team (plc r α c t) w.1.col e := team_le D fun β P hP => not_lt.1 fun h => out ⟨β, P, hP, h⟩
  have C := S.crew
  rcases S.lead' with ⟨R, -⟩ | H'
  · exact .inr (shut_of tm D.even (D.lead' t) (by linarith [R.high.1, S.high]) C.ne C.inf.1.foll C.ing.1.foll L.1 L.2)
  have home : ∀ β P, Leads (plc r α c t) β P → (plc r α c t P).1 = β := fun β P hP => by
    have h1 : offs β (plc r α c t P).1 ≤ 0 := not_lt.1 fun h => out ⟨β, P, hP, h⟩
    rcases D.third hP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact SevenReturns.offs_inj D.b0 (by rw [offs_base D.b0]; exact le_antisymm h1 S.held.1)
    · exact SevenReturns.offs_inj D.b0' (by rw [offs_base D.b0']; exact le_antisymm h1 H'.1)
  exact .inr (S.tied.elim (fun T => T.brace.shut tm D.even home C.ne C.inf.1.foll C.ing.1.foll L.1 L.2) fun T => T.brace.shut tm D.even home C.ne C.inf.1.foll C.ing.1.foll L.1 L.2)

end event

/-! ## 3. The run -/

section time

open SevenSpan (plc tgt)
open SevenMixed (Duo)
open SevenSeenService (halfOf mem_half far)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of)
open SevenLooseInner (LastStep)
open SevenLastOutsideOld (RestRooted)
open SevenRowGroups (offs_base)
open SevenLastHomeStrip (Reads)
open SevenLastHomeJoin (Foreign)
open SevenLastHomeRest (OutRest)
open SevenLastHomeInLess (crestEpochs)
open SevenLastHomeInTop (Perch)
open SevenLastHomeInPerch (Early InPerchMany)
open SevenLastManyEightRest (Off blind_ends restEpochs)
open SevenLastHomeInPerchThree (Up Held Shallow)
open SevenLastHomeInFallen (Band Firm Marked firm_other)
open SevenLastHomeInMarks (deep keep_low aim_floor watch_of_perch perch_marked_ends marked_at Slump PerchMarks InPerchMarks HomePerchMarks over_or_perchMarks over_or_homePerchMarks)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' H X φ : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' j f g k : Fin w.1.n} {s t T N J : ℕ}

/-- **The state `Braced` does not last**: one epoch and `restEpochs J N` more, and the start is over. -/
theorem Braced.ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (S : Braced r α c b b' l l' f g j k X φ t) (hE : r.EpochsBetween (1 + restEpochs J N) t T) : False := by
  have D := O.duo
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  have hE := epochs_earlier hu hE
  have huT := epochs_le hE
  obtain ⟨vf, f1, f2, -, f4, -⟩ := SevenLooseCut.next_look D E f
  obtain ⟨vg, g1, g2, -, g4, -⟩ := SevenLooseCut.next_look D E g
  have main : ∀ τ, t ≤ τ → τ ≤ T → (Braced r α c b b' l l' f g j k X φ τ ∧ (vf ≤ τ → (plc r α c τ f).2 < rowOf w.1.col X f - 7 / 12) ∧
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

/-- **If `l'` can call `j` down at `Perch`**, then `l'` and `l` have the colour of `j`, and no other follower has it. -/
theorem hues_of_not_firm (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) (h : Perch r α c b b' l l' j X t) (F : ¬ Firm (plc r α c t) w.1.col j) :
    w.1.col l' = w.1.col j ∧ w.1.col l = w.1.col j ∧ ∀ g, Foll w.1.n (plc r α c t g).1 → g ≠ j → w.1.col g ≠ w.1.col j := by
  unfold Firm at F
  push Not at F
  obtain ⟨β, P, hP, hc, ho, no⟩ := F
  obtain ⟨fj, oj⟩ := mem_half.1 h.mem
  obtain rfl := own_unique (D.lead' t).1 hP.1 (tm.onCol fj) oj ho
  obtain rfl := tm.lead_one (D.lead' t) hP
  have alone : ∀ g ∈ halfOf (plc r α c t) b', g ≠ j → w.1.col g ≠ w.1.col j := fun g hg gj hc => by
    have h1 := h.last g hg gj
    unfold far at h1
    exact absurd h1 (not_lt.2 (no g (inner_of tm (mem_half.1 hg).1) hc))
  refine ⟨hc, h.hue.resolve_right fun hl => ?_, fun g hg gj => ?_⟩
  · rcases h.turn hl with h1 | ⟨f, hf, fj, hf'⟩
    · rw [hc] at h1; exact lt_irrefl _ h1
    · exact alone f hf fj hf'
  · rcases SevenLastCaseOne.half_own D (plc r α c t g).1 with o | o
    · exact (h.rows g (mem_half.2 ⟨hg, o⟩)).2
    · exact alone g (mem_half.2 ⟨hg, o⟩) gj

/-- **`Perch`, no companion `Shallow`, and one follower `k` of the half of `l` with its target on its row: impossible in a run that is not over up to `T`.**  Nothing is assumed on colours, nor on who can be called. -/
theorem perch_rest_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (hE' : r.EpochsBetween (1 + restEpochs J N) t T) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b')
    (inw : offs b' (tgt r α c t l').1 < 0) (h : Perch r α c b b' l l' j X t) (sh : ¬ Shallow r α c b' j X t) (hk : k ∈ halfOf (plc r α c t) b) (hz : rowOf w.1.col X k ≤ (tgt r α c t k).2) : False := by
  have D := O.duo
  have tm : Team (plc r α c t) w.1.col e := SevenLastMono.team_in D (by rw [home, offs_base D.b0]) (by rw [home', offs_base D.b0'])
  obtain ⟨f, g, -, -, -, -, S, -, held⟩ := watch_of_perch O n8 hH hN K st first hE home home' inw h sh
  obtain ⟨sink, -⟩ := SevenLastHomeJoin.at_step O (by omega) hH hN K st first (epochs_fewer hE (by unfold SevenLooseReturn.outEpochs; omega))
  have gp : ∀ (x : Fin w.1.n → ℝ × ℝ) k, gap w.1.col x X k = (x k).2 - rowOf w.1.col X k := fun _ _ => rfl
  obtain ⟨fj, oj⟩ := mem_half.1 h.mem
  obtain ⟨fk, ok⟩ := mem_half.1 hk
  have ij := inner_of tm fj
  have ik := inner_of tm fk
  obtain ⟨a1, a2, a3⟩ := h.up
  obtain ⟨c1, c2⟩ := h.rows k hk
  rw [gp] at a1 a2 a3 c1
  rw [gp] at a2
  have yk : (plc r α c t k).2 = rowOf w.1.col X k := by linarith
  have zk : (tgt r α c t k).2 = rowOf w.1.col X k := le_antisymm ((sink k ik).trans yk.le) hz
  have G := SevenLastHomeInside.signs_of tm D.even (D.lead' t).1
  have r1 := rk_pos (mem_palette w.1.col j)
  have r2 := rk_le (palette w.1.col) (w.1.col j)
  have d1 : deep (plc r α c t) w.1.col b' j ≤ 1 / 3 := G.third h.mem r1 r2
  have d0 : 0 < deep (plc r α c t) w.1.col b' j := (G.pos j h.mem _ r1 r2).2.1
  have floor := aim_floor O n8 hH hN K st first hE home' inw h.mem h.last
  rw [h.level] at floor
  have o' : offs b' (plc r α c t l').1 = 0 := by rw [home', offs_base D.b0']
  have up : Up r α c b' (X - deep (plc r α c t) w.1.col b' j + 1 / 3) l' t := ⟨⟨by rw [h.level]; linarith, by linarith⟩, o'.le, .inl inw.le⟩
  have go : Tied r α c X j k t ∨ Tied r α c X k j t → False := fun T =>
    Braced.ends (φ := X - deep (plc r α c t) w.1.col b' j) O n8 hH hN hJ ⟨S.crew, held, .inl ⟨up, S.rim⟩, by linarith, le_rfl, oj, ok, T⟩ hE'
  have qk : Strip w.1.col X k (plc r α c t k).2 ∧ Strip w.1.col X k (tgt r α c t k).2 := by
    rw [yk, zk]; exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  by_cases F : Firm (plc r α c t) w.1.col j
  · by_cases Fk : Firm (plc r α c t) w.1.col k
    · exact perch_marked_ends O n8 hH hN hJ K st first hE hE' home home' inw h sh (marked_at O n8 hH hN K st first hE home home' h F hk Fk hz)
    -- `l` has the colour of `k`, so not the one of `j`
    have hc : w.1.col k = w.1.col l := by_contra fun hc => Fk (firm_other D tm fk ok hc)
    refine go (.inl ⟨ij, ik, c2.symm, F, fun β P hP ho => ?_, by linarith, ⟨by linarith, by linarith⟩, qk, .inr ⟨yk, zk⟩⟩)
    rcases D.third hP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [← hc]; exact c2
    · exact absurd oj ho
  · obtain ⟨e1, e2, -⟩ := hues_of_not_firm D tm h F
    refine go (.inr ⟨ik, ij, c2, firm_other D tm fk ok (by rw [e2]; exact c2), fun β P hP ho => ?_, by linarith, ⟨hz, sink k ik⟩, ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, .inl yk⟩)
    rcases D.third hP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd ok ho
    · rw [e1]; exact c2.symm

/-! ## 4. What is left of `Perch` -/

/-- **Every follower of the half of `l` has, at `t`, an old target under its row for `X`.** -/
def AllOld (r : SepERun (axesAt δ) program w.1 w.junk) (α c b X : ℝ) (t : ℕ) : Prop := ∀ k ∈ halfOf (plc r α c t) b, (tgt r α c t k).2 < rowOf w.1.col X k

/-- **What is left of `Perch` at `t`**: `Shallow`; or `AllOld`, and at a time `v ≤ T` within one epoch after `t`, the run being not over up to `v`, `Slump` holds for two companions of `j`, without two marks. -/
def PerchOld (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' j : Fin w.1.n) (X : ℝ) (t T : ℕ) : Prop :=
  Shallow r α c b' j X t ∨ (AllOld r α c b X t ∧
    ∃ f g, f ∈ halfOf (plc r α c t) b' ∧ g ∈ halfOf (plc r α c t) b' ∧ f ≠ j ∧ g ≠ j ∧ ∃ u v, r.Epoch t u ∧ t < v ∧ v < u ∧ v ≤ T ∧ (∀ v' ≤ v, ¬ Over r α c v') ∧
      Slump r α c b b' l l' f g X v ∧ ¬ Marked r α c X v)

/-- `AllOld` and no companion `Shallow`: there are no two marks at `t`, whoever can be called. -/
theorem AllOld.unmarked (D : Duo r α c e b b' l l') (A : AllOld r α c b X t) (sh : ¬ Shallow r α c b' j X t) : ¬ Marked r α c X t := by
  rintro ⟨p, q, hp, hq, ne⟩
  have who : ∀ p, SevenLastHomeInFallen.Mark r α c X p t → p = j := fun p m => by
    rcases SevenLastCaseOne.half_own D (plc r α c t p).1 with ho | ho
    · exact absurd m.aim.1 (not_le.2 (A p (mem_half.2 ⟨m.inn.foll, ho⟩)))
    · exact by_contra fun pj => sh ⟨p, mem_half.2 ⟨m.inn.foll, ho⟩, pj, by linarith [m.aim.1]⟩
  exact ne (by rw [who p hp, who q hq])

/-- It is part of `PerchMarks`. -/
theorem PerchOld.marks (D : Duo r α c e b b' l l') (h : PerchOld r α c b b' l l' j X t T) : PerchMarks r α c b b' l l' j X t T := by
  by_cases sh : Shallow r α c b' j X t
  · exact .inl sh
  · obtain ⟨A, h⟩ := h.resolve_left sh
    exact .inr ⟨A.unmarked D sh, h⟩

/-- **`Perch` at a first last step: over in time or `PerchOld`**, every even `n ≥ 8`, any number of colours. -/
theorem over_or_perchOld (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (hE' : r.EpochsBetween (1 + (1 + restEpochs J N)) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (inw : offs b' (tgt r α c t l').1 < 0) (h : Perch r α c b b' l l' j X t) :
    (∃ v ≤ T, Over r α c v) ∨ PerchOld r α c b b' l l' j X t T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  refine .inr ?_
  by_cases sh : Shallow r α c b' j X t
  · exact .inl sh
  obtain ⟨-, F⟩ := ((over_or_perchMarks D n8 hF hH hN hJ K st first hE hE' home home' inw h).resolve_left hO).resolve_left sh
  exact .inr ⟨fun k hk => not_le.1 fun hz => perch_rest_ends O n8 hH hN hJ K st first hE (epochs_fewer hE' (by omega)) home home' inw h sh hk hz, F⟩

/-- **What is left with the target of `l'` strictly inside**: a foreign colour is read; or none is read, `n = 8`, there are three colours or more, and the state is `Perch` with `PerchOld`. -/
structure InPerchOld (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t T : ℕ) : Prop where
  old : InPerchMany r α c b b' l l' X t
  why : Foreign r α c X t ∨ (¬ Foreign r α c X t ∧ w.1.n = 8 ∧ 3 ≤ (palette w.1.col).card ∧ Early r α c b b' t ∧ ∃ j, Perch r α c b b' l l' j X t ∧ PerchOld r α c b b' l l' j X t T)

/-- **The residual of this file**, for the leader `l'` whose target is off its base column. -/
def HomePerchOld (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t T : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (OutRest r α c b b' l l' X t ∨ InPerchOld r α c b b' l l' X t T)

/-- It is part of `HomePerchMarks`. -/
theorem HomePerchOld.marks (D : Duo r α c e b b' l l') (h : HomePerchOld r α c b b' l l' t T) : HomePerchMarks r α c b b' l l' t T := by
  obtain ⟨X, R, h | ⟨h, h1 | ⟨h1, h2, h3, h4, j, h5, h6⟩⟩⟩ := h
  exacts [⟨X, R, .inl h⟩, ⟨X, R, .inr ⟨h, .inl h1⟩⟩, ⟨X, R, .inr ⟨h, .inr ⟨h1, h2, h3, h4, j, h5, h6.marks D⟩⟩⟩]

/-- `HomePerchMarks` at the first last step: over in time or `HomePerchOld`. -/
theorem over_or_old (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (hE' : r.EpochsBetween (1 + (1 + restEpochs J N)) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (h : HomePerchMarks r α c b b' l l' t T) : (∃ v ≤ T, Over r α c v) ∨ HomePerchOld r α c b b' l l' t T := by
  obtain ⟨X, R, h | ⟨h, h1 | ⟨h1, h2, h3, h4, j, hP, -⟩⟩⟩ := h
  · exact .inr ⟨X, R, .inl h⟩
  · exact .inr ⟨X, R, .inr ⟨h, .inl h1⟩⟩
  · exact (over_or_perchOld D n8 hF hH hN hJ K st first hE hE' home home' h.old.old.old.old.old.old.old.old.old.inw hP).imp id fun h5 => ⟨X, R, .inr ⟨h, .inr ⟨h1, h2, h3, h4, j, hP, h5⟩⟩⟩

/-- **Case B with both leaders home, the residual with `InPerchOld` for `InPerchMarks`.** -/
theorem over_or_homePerchOld (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (crestEpochs J N (SevenStartEnds.size δ w.1)) t T) : (∃ v ≤ T, Over r α c v) ∨ HomePerchOld r α c b b' l l' t T ∨ HomePerchOld r α c b' b l' l t T := by
  have E1 : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T := epochs_fewer hE (by unfold crestEpochs SevenLastHomeRest.restEpochs SevenLastHomeJoin.homeEpochs; omega)
  have E2 : r.EpochsBetween (1 + (1 + restEpochs J N)) t T :=
    epochs_fewer hE (by unfold crestEpochs SevenLastHomeRest.restEpochs SevenLastHomeJoin.homeEpochs SevenLastHomeFar.outEpochs restEpochs; omega)
  rcases over_or_homePerchMarks D n8 hF hH hN hJ K st first St home home' off hE with h | h | h
  · exact .inl h
  · exact (over_or_old D n8 hF hH hN hJ K st first E1 E2 home home' h).imp id .inl
  · exact (over_or_old D.symm n8 hF hH.symm hN hJ (SevenLastHomeInside.rooted_symm K) st first E1 E2 home' home h).imp id .inr

end time

end SevenLastHomeInUnmarked

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
