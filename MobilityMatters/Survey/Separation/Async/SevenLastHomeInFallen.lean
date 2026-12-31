module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeInPerchThree

@[expose] public section

/-!
# Even teams, case B with both leaders on their base columns, the target of `l'` strictly inside: `Fallen` is over in time while two followers mark the level

Hub task 7887, after 7867 (`SevenLastHomeInPerchThree.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH);
not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result** on case B: the third state of `PerchLeft`, `Fallen`, ends the start in time if there are two *marks* at that moment.  `Fallen` without two marks stays open, and so do the two other states.

**The state.**  `Fallen` (`SevenLastHomeInPerchThree.Fallen`) at a time `v` within one epoch after the first last step `t`: no leader is or aims strictly inside, neither is up, and one of two companions `f`, `g` of `j` is not yet more than `7/12` under its row for `X`; both have targets that far down.

**A mark** (`Mark`) is a follower that is `0` to `1/4` above its row for `X`, with its target, and that the leader of its own half cannot call down (`Firm`: if this leader has its colour, another follower of the colour is nearer to the base).  `Marked`: there are two marks of different colours.

## Results, every even `n ≥ 8`, any number of colours, every scheduler

* **`fallen_ends`**: `Fallen` with `Marked` at the same time does not last: after `1 + restEpochs J N` epochs the start is over.
* **`over_or_perchBare`**: from `Perch` at the first last step `t` after a rest the start is over in time, or `PerchBare` holds: `Shallow`; or `l` looks at `t` and has not the colour of `j`; or `Fallen` **without** two marks at a time `v`.  Here `v ≤ T` and the run is not over up to `v`; `PerchLeft` did not say this.
* **`over_or_homePerchBare`** puts it into the residual of case B: `InPerchBare` replaces `InPerchThree`.  `Perch` is **not** removed from the residual.
* `marked_of`: `j` and one follower of the half of `l` of another colour are enough for `Marked`, if they are `0` to `1/4` above their rows with their targets and `j` is firm.

## Why

* **The level cannot sink below `X - 1/4` while there are two marks** (`level_two`).  With both leaders on their base columns a follower in a service is at the level or on its row.  Two marks of different colours have different heights, so one that does not look is on its row, and the level is `X` or higher.  In a final phase a mark
  that does not look is at most `1/4` above its row.
* **The marks stay** (`look_mark`).  A mark that looks reads its own colour.  Above `X` it reads no level: `f` and `g` would both be under their rows, and both the closest one that calls `l'`.  Below `X` neither: both marks would be off their rows, and they have two colours.  So it reads `X`, and as it is firm it goes to its row or up to `1/4` above it.
* **The companions go only lower** (`look_low`), as in 7867: a call across would be one to `l`, which has the colour of `j`, and `j` is nearer to `l`.
* **A leader on its base column stays on it** (`lead_stays`); outside it does not come in.
* After one epoch both companions are sunk, and then no level fits any view (`shut_marks`).  `SevenLastManyEightRest.blind_ends` ends the start.

## Status

PROVED: proved here in full.  DEFINED: a definition.

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`).  *Bounds* are `hH : Low` (at the start no leader is more than `H` over a robot), `hN` and `hJ` (lower bounds for `N` and `J`).
*Rooted* is `K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from `s` on before `t`).  *Home* is `home`, `home'` (both leaders exactly on their base columns at `t`).  *Exit* is `hE` with `SevenLooseReturn.outEpochs N` epochs from `t` to `T`, *Blind time* is `hE'` with `1 + (1 + restEpochs J N)` epochs.
*Team* is `tm : Team` with `ho` (`n` even); *Bases* is `home` (every leader is on its base column); *Two marks* is `M : Pair` (two followers of different colours `0` to `1/4` above their rows, in one state); *View* is `hc`, `cf` (the view shows the followers but `i` with their colours, and only colours of the team);
*Companions* are `fg`, `hf`, `hg` (two followers) with `lf`, `lg` (not above their rows for `X`, unless said otherwise).

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_or_homePerchBare`** | Duo, `8 ≤ n`, `hF : IsFrame`, Bounds, Rooted, `St : LastStep` at `t`, Home, `off` (the target of a leader is off its base column), `hE` with `crestEpochs` | PROVED: over in time, or `HomePerchBare` for one of the two leaders |
| **`over_or_perchBare`** | Duo, `8 ≤ n`, `hF`, Bounds, Rooted, Exit, Blind time, Home, `inw` (the target of `l'` is strictly inside), `h : Perch` | PROVED: over in time, or `PerchBare` |
| `over_or_bare` | Duo, `8 ≤ n`, `hF`, Bounds, Rooted, Exit, Blind time, Home, `h : HomePerchThree` | PROVED: over in time, or `HomePerchBare` |
| `PerchBare.left`, `HomePerchBare.three` | the state | PROVED: `PerchLeft`, `HomePerchThree` hold |
| **`fallen_ends`** | Open, `8 ≤ n`, Bounds, `F : Fallen` and `M : Marked` at `t`, `hE` (`1 + restEpochs J N` epochs from `t` to `T`) | PROVED: impossible, so the start is over by `T` |
| `Fixed.ends` | the same with `S : Fixed` for `F` and `M` | PROVED |
| `Fixed.next` | Open, `8 ≤ n`, `ht : t ≤ T`, `S : Fixed` | PROVED, one event |
| `Fixed.blind` | Duo, `S : Fixed`, `L : Sunk2` | PROVED, one state: every view is blind |
| `Fixed.home`, `Fixed.team` | Duo, `out` (no leader is outside), and for the first `S : Fixed` | PROVED, one state |
| `Fixed.pair`, `Fixed.no_home` | `S : Fixed` | PROVED, one state |
| `held_next` | Duo, `hH` (no home line), `U : Held`, `good` (after a look in a good view the target is on the base column) | PROVED, one event of a leader |
| `marked_of` | Duo, `S : State`, `tm`, `hj`, `hk` (`j` and `k` are `0` to `1/4` above their rows, with their targets), `F : Firm` for `j`, `ik`, `ok` (`k` is a follower of the half of `l`), `ck` (it has not the colour of `j`) | PROVED: `Marked` |
| `firm_other` | Duo, `tm`, `hp`, `ho` (a follower of the half of `l`), `h` (not of the colour of `l`) | PROVED: firm |
| `firm_at` | Duo, `hp` (a follower), `F : Firm` at `t` | PROVED: firm at each time |
| **`shut_marks`** | Team, Bases, Two marks, Companions, here more than `7/12` under their rows | PROVED, one state: no level fits any view |
| **`look_mark`** | Team, `8 ≤ n`, `hW`, `hH` (no waiting line, no home line), Bases, Two marks, `F : Firm` for `p`, `ceil` (all followers at `X - 1` or lower), Companions, `hb`, `wf`, `wg` (both in one half), `fp`, `gp` (neither is `p`), `hT` (a look of `p`) | PROVED, one look |
| `look_low` | Team, Bases, Two marks, Companions, here `f` more than `7/12` under its row, `hT` (a look of `f`), `no` (`f` is not the closest follower of the colour of a leader of the other half to the base of this leader) | PROVED, one look |
| `look_ceil` | Team, Bases, Two marks, Companions, `hi`, `hT` (a look of a follower `i`), `h` (`i` at `X - 1` or lower) | PROVED, one look |
| `lead_stays` | Team, `hW`, Bases, Two marks, `ceil`, `hP`, `hT` (a look of a leader), `hS` (its view is good) | PROVED, one look |
| `read_near` | Two marks, `V : Views` at the level `Y`, Companions | PROVED, one view: `Y` is within `1/4` of `X` |
| `level_one`, `level_two` | Team, Bases, Two marks, View; for the first `qi` (`q` does not look) | PROVED, one view |
| `serve_good` | Team, Bases, `hc`, `h` (a service), `hf` (a follower) | PROVED, one view |
| `Pair.symm`, `Pair.apart` | Two marks | PROVED |
| `Pair.no_home` | `tm`, Two marks | PROVED: no home line |
| `half_int`; `rk_ne` | two numbers from `0` to `1/4` whose difference is an integer and a half; two colours | PROVED |
| `Band`, `Firm`, `Pair`, `Mark`, `Marked`, `Fixed`, `PerchBare`, `InPerchBare`, `HomePerchBare` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.

**By hand only, not in Lean**: that `Fallen` can come without two marks.  After `t`, while `l'` is on its way inside to the signal point of `j`, it may pass the signal point for a wrong rank; if `j` looks then, it gets a low target and is no mark any more.  And `Perch` does not say that the followers of the half of `l`, which are on their
rows at `t`, have their targets there.  No run was built for either, and it was not looked up whether the 6 simulated continuations of 7867 with both leaders called down had two marks.

## Not covered here

* **`Fallen` without two marks of different colours**: not shown to end, nor to be impossible, and no run that is never over is given.  This includes: `j` has got a low target, or is not firm (`l'` has its colour too, and `j` is the nearest one of this colour to `l'`); or the followers of the half of `l` have low targets.
* **`Shallow`**: not shown to be impossible, and not shown to end.  Item 3 of the task was not begun.
* **`l` looks at `t` and has another colour than `j`**: the same.
* No run that reaches `Perch`, `Fallen` or `Fallen` with two marks is given in Lean.
* **A foreign colour is read** (`Foreign`): not treated, kept as it is in `InPerchMany`.
* **The target of `l'` outside** (`OutRest`): not treated, kept in `HomePerchBare` as it is.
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

namespace SevenLastHomeInFallen

/-! ## 1. One view -/

section view

open SevenOver (HomeX WaitX)
open SevenMixed (Turn Snd)
open SevenLastFalls (Views)
open SevenLastBadInside (Shown)
open SevenLastManyEightRest (Shut)
open SevenLastHomeInPerchThree (foll_ge same_level lead_look)

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col c : Fin n → Fin m} {e : Fin n ≃ Fin n} {f g i p q P : Fin n} {b β v X Ξ ρ : ℝ} {z : ℝ × ℝ}

/-- The height `y` is `0` to `1/4` above the row of `p` for `X`. -/
def Band (col : Fin n → Fin m) (X : ℝ) (p : Fin n) (y : ℝ) : Prop := rowOf col X p ≤ y ∧ y ≤ rowOf col X p + 1 / 4

/-- **The leader of its own half cannot call `p` down**: if it has the colour of `p`, a follower of this colour is nearer to its base. -/
def Firm (x : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (p : Fin n) : Prop :=
  ∀ β P, Leads x β P → col P = col p → Own β (x p).1 → ∃ k, Inner n (x k).1 ∧ col k = col p ∧ |(x k).1 - β| < |(x p).1 - β|

/-- **Two marks**: two followers of different colours, each `0` to `1/4` above its row for `X`. -/
structure Pair (x : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (X : ℝ) (p q : Fin n) : Prop where
  fp : Foll n (x p).1
  fq : Foll n (x q).1
  ne : col p ≠ col q
  bp : Band col X p (x p).2
  bq : Band col X q (x q).2

theorem Pair.symm (M : Pair x col X p q) : Pair x col X q p := ⟨M.fq, M.fp, M.ne.symm, M.bq, M.bp⟩

/-- An integer is not a half up to `1/4`. -/
theorem half_int {k : ℤ} {d d' : ℝ} (h0 : 0 ≤ d) (h1 : d ≤ 1 / 4) (h2 : 0 ≤ d') (h3 : d' ≤ 1 / 4) (h : d - d' = k + 1 / 2) : False := by
  have a : (k : ℝ) < 0 := by linarith
  have b : (-1 : ℝ) < k := by linarith
  have a : k < 0 := by exact_mod_cast a
  have b : -1 < k := by exact_mod_cast b
  omega

theorem rk_ne (h : col p ≠ col q) : rk (palette col) (col p) ≠ rk (palette col) (col q) := fun h' => h (rk_eq_of_mem (mem_palette col p) (mem_palette col q) h')

/-- Two marks stand at different heights. -/
theorem Pair.apart (M : Pair x col X p q) : (x p).2 ≠ (x q).2 := fun h => by
  obtain ⟨p1, p2⟩ := M.bp
  obtain ⟨q1, q2⟩ := M.bq
  unfold rowOf row at p1 p2 q1 q2
  rcases lt_or_gt_of_ne (rk_ne M.ne) with h' | h'
  · have : (rk (palette col) (col p) : ℝ) + 1 ≤ rk (palette col) (col q) := by exact_mod_cast h'
    linarith
  · have : (rk (palette col) (col q) : ℝ) + 1 ≤ rk (palette col) (col p) := by exact_mod_cast h'
    linarith

/-- With both leaders on their base columns each follower of a service is at the level or on its row. -/
theorem serve_good (tm : Team x col e) (ho : ¬ Odd n) (home : ∀ b l, Leads x b l → (x l).1 = b) (hc : ∀ j, c j ∈ palette col)
    (h : InService n (palette col) (Shown x c v) Ξ) (hf : Foll n (x f).1) : (x f).2 - v = Ξ ∨ (x f).2 - v = Ξ - ((rk (palette col) (c f) : ℝ) + 1 / 2) := by
  rcases h.2.1 _ (Shown.mem f) hf with (h2 | h2) | ⟨b, hb, hw, -, l, hl, hlw, hlp⟩
  · exact .inl h2
  · exact .inr h2
  · exfalso
    obtain ⟨j, rfl⟩ := Shown.ex hl
    have h4 : offs b (sigOf n (palette col) b Ξ (((x f).1, (x f).2 - v), c f)).1 < 0 :=
      (SevenRowGroups.sig_point tm.n5 ho hb (tm.onCol hf) hw hf (rk_pos (hc f)) (rk_le _ _) (Ξ := Ξ)).1
    have h5 : (x j).1 = (sigOf n (palette col) b Ξ (((x f).1, (x f).2 - v), c f)).1 := by
      have h7 := congrArg Prod.fst hlp
      exact h7
    rw [← h5, home b j ⟨hb, hlw⟩, SevenOver.offs_self] at h4
    exact lt_irrefl _ h4

/-- **The level of a view with two marks**, one of which, `q`, is not the robot that looks: at least `X - 1/4`, and in a service at least `X`. -/
theorem level_one (tm : Team x col e) (ho : ¬ Odd n) (home : ∀ b l, Leads x b l → (x l).1 = b) (M : Pair x col X p q) (hc : ∀ j, c j ∈ palette col)
    (cf : ∀ f, f ≠ i → Foll n (x f).1 → c f = col f) (qi : q ≠ i) :
    (InService n (palette col) (Shown x c v) Ξ → X ≤ Ξ + v) ∧ (InFinal n (palette col) (Shown x c v) Ξ → X - 1 / 4 ≤ Ξ + v) := by
  obtain ⟨p1, p2⟩ := M.bp
  obtain ⟨q1, q2⟩ := M.bq
  have ap := M.apart
  have eq := cf q qi M.fq
  unfold rowOf row at p1 p2 q1 q2
  constructor
  · intro h
    rcases serve_good tm ho home hc h M.fq with h1 | h1
    · exfalso
      rcases serve_good tm ho home hc h M.fp with h2 | h2
      · exact ap (by linarith)
      · refine half_int (k := (rk (palette col) (col p) : ℤ) - rk (palette col) (col q) - rk (palette col) (c p) - 1)
          (d := (x p).2 - (X - ((rk (palette col) (col p) : ℝ) + 1 / 2))) (d' := (x q).2 - (X - ((rk (palette col) (col q) : ℝ) + 1 / 2))) ?_ ?_ ?_ ?_ ?_
        iterate 4 linarith
        push_cast; linarith
    · rw [eq] at h1; linarith
  · intro h
    have h2 : |(x q).2 - v - (Ξ - ((rk (palette col) (c q) : ℝ) + 1 / 2))| ≤ 1 / 4 := (h.1 _ (Shown.mem q) M.fq).1
    rw [eq] at h2
    linarith [(abs_le.1 h2).2]

/-- The same, whoever looks. -/
theorem level_two (tm : Team x col e) (ho : ¬ Odd n) (home : ∀ b l, Leads x b l → (x l).1 = b) (M : Pair x col X p q) (hc : ∀ j, c j ∈ palette col)
    (cf : ∀ f, f ≠ i → Foll n (x f).1 → c f = col f) :
    (InService n (palette col) (Shown x c v) Ξ → X ≤ Ξ + v) ∧ (InFinal n (palette col) (Shown x c v) Ξ → X - 1 / 4 ≤ Ξ + v) := by
  by_cases h : q = i
  · exact level_one tm ho home M.symm hc cf fun h' => M.ne (by rw [h', h])
  · exact level_one tm ho home M hc cf h

/-- **Two marks and two followers more than `7/12` under their rows for `X`, both leaders on their base columns: no level fits any view.** -/
theorem shut_marks (tm : Team x col e) (ho : ¬ Odd n) (home : ∀ b l, Leads x b l → (x l).1 = b) (M : Pair x col X p q) (fg : f ≠ g) (hf : Foll n (x f).1) (hg : Foll n (x g).1)
    (lf : (x f).2 < rowOf col X f - 7 / 12) (lg : (x g).2 < rowOf col X g - 7 / 12) : Shut x col := by
  intro i c v Ξ hc cf hS
  obtain ⟨h1, h2⟩ := level_two (v := v) (Ξ := Ξ) tm ho home M hc cf
  have h3 : X - 1 / 4 ≤ Ξ + v := hS.elim (fun h => by linarith [h1 h]) h2
  have key : ∀ k, k ≠ i → Foll n (x k).1 → ¬ (x k).2 < rowOf col X k - 7 / 12 := fun k ki hk hl => by
    have h4 := foll_ge hk hS
    rw [cf k ki hk] at h4
    unfold rowOf row at hl
    linarith
  by_cases h : f = i
  · exact key g (fun h' => fg (h.trans h'.symm)) hg lg
  · exact key f h hf lf

/-- What a follower reads that moves: a level within `1/4` of `X`. -/
theorem read_near {a : Fin m} {Y : ℝ} (M : Pair x col X p q) (V : Views col x i a Y) (fg : f ≠ g) (hf : Foll n (x f).1) (hg : Foll n (x g).1)
    (lf : (x f).2 ≤ rowOf col X f) (lg : (x g).2 ≤ rowOf col X g) : X - 1 / 4 ≤ Y ∧ Y ≤ X + 1 / 4 := by
  have up : ∀ k, k ≠ i → Foll n (x k).1 → rowOf col X k ≤ (x k).2 → X - 1 / 4 ≤ Y := fun k ki hk h => by
    have := (abs_le.1 (V.others k ki hk).1).2
    unfold gap rowOf row at this
    unfold rowOf row at h
    linarith
  have dn : ∀ k, k ≠ i → Foll n (x k).1 → (x k).2 ≤ rowOf col X k → Y ≤ X + 1 / 4 := fun k ki hk h => by
    have := (abs_le.1 (V.others k ki hk).1).1
    unfold gap rowOf row at this
    unfold rowOf row at h
    linarith
  constructor
  · by_cases h : p = i
    · exact up q (fun h' => M.ne (by rw [h, h'])) M.fq M.bq.1
    · exact up p h M.fp M.bp.1
  · by_cases h : f = i
    · exact dn g (fun h' => fg (h.trans h'.symm)) hg lg
    · exact dn f h hf lf

/-- **One look of a follower**, two marks, two followers `f`, `g` not above their rows, both leaders on their base columns: its new target is at most `X - 1`, if it was not higher. -/
theorem look_ceil (tm : Team x col e) (ho : ¬ Odd n) (home : ∀ b l, Leads x b l → (x l).1 = b) (M : Pair x col X p q) (fg : f ≠ g) (hf : Foll n (x f).1) (hg : Foll n (x g).1)
    (lf : (x f).2 ≤ rowOf col X f) (lg : (x g).2 ≤ rowOf col X g) (hi : Foll n (x i).1) (hT : Turn col x i ρ z) (h : (x i).2 ≤ X - 1) : z.2 ≤ X - 1 := by
  rcases SevenLastDown.look_why tm ho hi hT home with rfl | ⟨a, Y, V, γ, s, g0, g1, ez, hs⟩
  · exact h
  obtain ⟨-, h2⟩ := read_near M V fg hf hg lf lg
  have ra : (1 : ℝ) ≤ rk (palette col) a := by exact_mod_cast rk_pos V.mem
  have s4 : s ≤ 1 / 4 := by rcases hs with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> linarith
  have u2 : row Y (rk (palette col) a) + s ≤ X - 1 := by unfold row; linarith
  rw [ez]; nlinarith [mul_nonneg g0 (sub_nonneg.2 u2), mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 h)]

/-- **One look of a sunk follower `f`**, which no leader of the other half can call: it stays more than `7/12` under its row, with its target. -/
theorem look_low (tm : Team x col e) (ho : ¬ Odd n) (home : ∀ b l, Leads x b l → (x l).1 = b) (M : Pair x col X p q) (fg : f ≠ g) (hf : Foll n (x f).1) (hg : Foll n (x g).1)
    (lf : (x f).2 < rowOf col X f - 7 / 12) (lg : (x g).2 ≤ rowOf col X g) (hT : Turn col x f ρ z)
    (no : ∀ β P, Leads x β P → ¬ Own β (x f).1 → ¬ SevenLastDown.Closest x col (col P) f β) : z.2 < rowOf col X f - 7 / 12 := by
  rcases SevenLastDown.look_why tm ho hf hT home with rfl | ⟨a, Y, V, γ, s, g0, g1, ez, hs⟩
  · exact lf
  obtain ⟨h1, h2⟩ := read_near M V fg hf hg (by linarith) lg
  have s0 : s ≤ 0 := by
    rcases hs with ⟨h', -⟩ | ⟨-, β, P, hP, hc, hw, cl⟩ | ⟨h', -⟩
    · linarith
    · exact absurd (by rw [hc]; exact cl) (no β P hP hw)
    · exact h'.le
  have own := (abs_le.1 V.own.1).1
  have rr : (rk (palette col) (col f) : ℝ) + 1 ≤ rk (palette col) a := by
    have : rk (palette col) (col f) < rk (palette col) a := by
      by_contra hcon
      have : (rk (palette col) a : ℝ) ≤ rk (palette col) (col f) := by exact_mod_cast not_lt.1 hcon
      unfold row at own
      unfold rowOf row at lf
      linarith
    exact_mod_cast this
  have u2 : row Y (rk (palette col) a) + s ≤ rowOf col X f - 3 / 4 := by unfold rowOf row; linarith
  have u1 := le_max_left (x f).2 (rowOf col X f - 3 / 4)
  have u2 := u2.trans (le_max_right (x f).2 (rowOf col X f - 3 / 4))
  refine lt_of_le_of_lt ?_ (max_lt lf (by linarith : rowOf col X f - 3 / 4 < rowOf col X f - 7 / 12))
  rw [ez]; nlinarith [mul_nonneg g0 (sub_nonneg.2 u2), mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 u1)]

/-- **One look of a mark `p`**: it reads its own colour and the level `X`, and its new target is again `0` to `1/4` above its row for `X`. -/
theorem look_mark (tm : Team x col e) (ho : ¬ Odd n) (n8 : 8 ≤ n) (hW : ¬ ∃ H, WaitX x H) (hH : ¬ ∃ H, HomeX x H) (home : ∀ b l, Leads x b l → (x l).1 = b)
    (M : Pair x col X p q) (F : Firm x col p) (ceil : ∀ k, Foll n (x k).1 → (x k).2 ≤ X - 1) (fg : f ≠ g) (hf : Foll n (x f).1) (hg : Foll n (x g).1) (hb : Base n b)
    (wf : Own b (x f).1) (wg : Own b (x g).1) (fp : f ≠ p) (gp : g ≠ p) (lf : (x f).2 ≤ rowOf col X f) (lg : (x g).2 ≤ rowOf col X g) (hT : Turn col x p ρ z) : Band col X p z.2 := by
  rcases SevenLastDown.look_why tm ho M.fp hT home with rfl | ⟨a, Y, V, γ, s, g0, g1, ez, hs⟩
  · exact M.bp
  rcases SevenLastBadInside.gate tm hW hH M.fp hT with rfl | ⟨c, hc, cf, Ξ, hS⟩
  · exact M.bp
  obtain ⟨y1, y2⟩ := read_near M V fg hf hg lf lg
  have qp : q ≠ p := fun h => M.ne (by rw [h])
  obtain ⟨p1, p2⟩ := M.bp
  obtain ⟨q1, q2⟩ := M.bq
  -- a colour read for the own one, under a level near `X`, is the own one
  have own : ∀ {a Y}, a ∈ palette col → X - 1 / 4 ≤ Y → Y ≤ X + 1 / 4 → |(x p).2 - row Y (rk (palette col) a)| ≤ 1 / 4 → a = col p := fun {a Y} ha h1 h2 h => by
    obtain ⟨h3, h4⟩ := abs_le.1 h
    unfold rowOf row at p1 p2
    unfold row at h3 h4
    refine rk_eq_of_mem ha (mem_palette col p) ?_
    have u1 : (rk (palette col) a : ℝ) < rk (palette col) (col p) + 1 := by linarith
    have u2 : (rk (palette col) (col p) : ℝ) < rk (palette col) a + 1 := by linarith
    have u1 : rk (palette col) a < rk (palette col) (col p) + 1 := by exact_mod_cast u1
    have u2 : rk (palette col) (col p) < rk (palette col) a + 1 := by exact_mod_cast u2
    omega
  have ea := own V.mem y1 y2 V.own.1
  -- not above `X`: `f` and `g` would both be the closest caller of the leader of their half
  have hY : Y ≤ X := by
    by_contra hY
    have hY := not_le.1 hY
    have call : ∀ k, k ≠ p → Foll n (x k).1 → Own b (x k).1 → (x k).2 ≤ rowOf col X k → ∃ P, Leads x b P ∧ col P = col k ∧ ∀ k', k' ≠ p → Foll n (x k').1 → col k' = col k → |(x k).1 - b| ≤ |(x k').1 - b| :=
      fun k kp hk wk lk => by
        have neg : gap col x Y k < 0 := by unfold gap rowOf row; unfold rowOf row at lk; linarith
        obtain ⟨β, P, hP, hPc, hw, cl, -⟩ := (V.others k kp hk).2 neg.ne
        rcases hw with ⟨-, hw⟩ | ⟨hw, -⟩
        · obtain rfl := own_unique hb hP.1 (tm.onCol hk) wk hw
          exact ⟨P, hP, hPc, cl⟩
        · exact absurd hw (not_lt.2 neg.le)
    obtain ⟨P, hP, h1, h2⟩ := call f fp hf wf lf
    obtain ⟨P', hP', h1', h2'⟩ := call g gp hg wg lg
    obtain rfl := tm.lead_one hP hP'
    exact fg (SevenHaltSix.only_one tm ho hb hf hg (h2 g gp hg (h1'.symm.trans h1)) (h2' f fp hf (h1.symm.trans h1')))
  -- not under `X`: `p` and `q` would both be off their rows
  have hX : X ≤ Y := by
    by_contra hX
    have hX := not_le.1 hX
    obtain ⟨l1, l2⟩ := level_two (v := (x p).2) (Ξ := Ξ) tm ho home M hc cf
    have l3 : X - 1 / 4 ≤ Ξ + (x p).2 := hS.elim (fun h => by linarith [l1 h]) l2
    have e1 := same_level tm ho n8 home V hc cf hS fun k hk => by linarith [ceil k hk]
    rcases hS with hS | hS
    · linarith [l1 hS]
    have o1 : ∀ k, off (palette col) Ξ (((x k).1, (x k).2 - (x p).2), c k) = (x k).2 - row Y (rk (palette col) (c k)) := fun k => by
      unfold off row; rw [e1]; show (x k).2 - _ - _ = _; ring
    obtain ⟨h1, h2⟩ := hS.1 _ (Shown.mem p) M.fp
    rw [o1] at h1 h2
    have ec := own (hc p) y1 y2 h1
    have h3 := (h2 (by rw [ec]; unfold row; unfold rowOf row at p1; intro h; linarith)).1 _ (Shown.mem q) M.fq
      (by rw [o1, cf q qp M.fq]; unfold row; unfold rowOf row at q1; intro h; linarith)
    have h3 : c q = c p := h3
    rw [ec, cf q qp M.fq] at h3
    exact M.ne h3.symm
  obtain rfl := le_antisymm hY hX
  rw [ea] at ez hs
  have s0 : 0 ≤ s ∧ s ≤ 1 / 4 := by
    rcases hs with ⟨-, ⟨β, P, hP, hPc, hw, -, cl⟩, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · obtain ⟨k, k1, k2, k3⟩ := F β P hP hPc hw
      exact absurd (cl k (fun h => by rw [h] at k3; exact lt_irrefl _ k3) k1.foll k2) (not_le.2 k3)
    · constructor <;> linarith
    · constructor <;> linarith
  have ez : z.2 = (x p).2 + γ * (rowOf col Y p + s - (x p).2) := ez
  constructor
  · rw [ez]; nlinarith [mul_nonneg g0 s0.1, mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 p1)]
  · rw [ez]; nlinarith [mul_nonneg g0 (sub_nonneg.2 s0.2), mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 p2)]

/-- Two marks: the places are no homecoming. -/
theorem Pair.no_home (tm : Team x col e) (M : Pair x col X p q) : ¬ ∃ H, HomeX x H := by
  rintro ⟨H, h, -⟩
  exact M.apart ((h p (SevenLooseHalt.inner_of tm M.fp)).trans (h q (SevenLooseHalt.inner_of tm M.fq)).symm)

/-- **One look of a leader on its base column in a good view**, two marks, both leaders on their base columns: it stays on the column. -/
theorem lead_stays (tm : Team x col e) (ho : ¬ Odd n) (hW : ¬ ∃ H, WaitX x H) (home : ∀ b l, Leads x b l → (x l).1 = b) (M : Pair x col X p q)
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
    have l1 := (level_two (i := P) (v := 0) (Ξ := Ξ) tm ho home M hc fun f hf _ => ite_eq_right hf).1 hI'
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

end view

/-! ## 2. One event -/

section event

open SevenSpan (plc tgt)
open SevenMixed (Duo Snd)
open SevenLooseBreak (Low Opn)
open SevenLoosePending (team_le)
open SevenRowGroups (offs_base)
open SevenReturns (offs_mix)
open SevenLastManyEight (mix_lt)
open SevenLastManyEightRest (Blind blind_ends restEpochs)
open SevenLastHomeInPerchThree (Held Trio Aims State Fallen Sunk2 row_deep)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' H X : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f g j k p q : Fin w.1.n} {t u T N J : ℕ}

/-- **`p` is a mark for `X`**: a follower that is, with its target, `0` to `1/4` above its row for `X`, and that the leader of its own half cannot call down. -/
structure Mark (r : SepERun (axesAt δ) program w.1 w.junk) (α c X : ℝ) (p : Fin w.1.n) (t : ℕ) : Prop where
  inn : Inner w.1.n (plc r α c t p).1
  place : Band w.1.col X p (plc r α c t p).2
  aim : Band w.1.col X p (tgt r α c t p).2
  firm : Firm (plc r α c t) w.1.col p

/-- **Two marks of different colours.** -/
def Marked (r : SepERun (axesAt δ) program w.1 w.junk) (α c X : ℝ) (t : ℕ) : Prop := ∃ p q, Mark r α c X p t ∧ Mark r α c X q t ∧ w.1.col p ≠ w.1.col q

/-- **The state that is followed**: no leader is or aims strictly inside; the companions `f`, `g` are not above their rows for `X`, with targets more than `7/12` under them; `p`, `q` are marks of different colours. -/
structure Fixed (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' j f g p q : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop where
  trio : Trio r α c b b' l j f g t
  ceil : ∀ k, Inner w.1.n (plc r α c t k).1 → (plc r α c t k).2 ≤ X - 1 ∧ (tgt r α c t k).2 ≤ X - 1
  af : Aims r α c X f t
  ag : Aims r α c X g t
  held : Held r α c b l t
  held' : Held r α c b' l' t
  mp : Mark r α c X p t
  mq : Mark r α c X q t
  ne : w.1.col p ≠ w.1.col q

/-- Columns do not change, so a follower stays firm. -/
theorem firm_at (D : Duo r α c e b b' l l') (hp : Inner w.1.n (plc r α c t p).1) (F : Firm (plc r α c t) w.1.col p) (t' : ℕ) : Firm (plc r α c t') w.1.col p := fun β P hP h1 h2 => by
  have hP' : Leads (plc r α c t) β P := by
    rcases D.third hP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [D.lead t, D.lead' t]
  rw [D.column t' hp] at h2 ⊢
  obtain ⟨k, k1, k2, k3⟩ := F β P hP' h1 h2
  exact ⟨k, D.inner _ k1, k2, by rw [D.column t' k1]; exact k3⟩

/-- **A follower of the half of `b` that has not the colour of `l` is firm.** -/
theorem firm_other (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) (hp : Foll w.1.n (plc r α c t p).1) (ho : Own b (plc r α c t p).1) (h : w.1.col p ≠ w.1.col l) :
    Firm (plc r α c t) w.1.col p := fun β P hP h1 h2 => by
  obtain rfl := own_unique (D.lead t).1 hP.1 (tm.onCol hp) ho h2
  obtain rfl := tm.lead_one (D.lead t) hP
  exact absurd h1.symm h

/-- No leader outside: both are on their base columns. -/
theorem Fixed.home (D : Duo r α c e b b' l l') (S : Fixed r α c b b' l l' j f g p q X t) (out : ¬ ∃ β P, Leads (plc r α c t) β P ∧ 0 < offs β (plc r α c t P).1) :
    ∀ β P, Leads (plc r α c t) β P → (plc r α c t P).1 = β := fun β P hP => by
  have h1 : offs β (plc r α c t P).1 ≤ 0 := not_lt.1 fun h => out ⟨β, P, hP, h⟩
  rcases D.third hP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact SevenReturns.offs_inj D.b0 (by rw [offs_base D.b0]; exact le_antisymm h1 S.held.1)
  · exact SevenReturns.offs_inj D.b0' (by rw [offs_base D.b0']; exact le_antisymm h1 S.held'.1)

theorem Fixed.team (D : Duo r α c e b b' l l') (out : ¬ ∃ β P, Leads (plc r α c t) β P ∧ 0 < offs β (plc r α c t P).1) : Team (plc r α c t) w.1.col e :=
  team_le D fun β P hP => not_lt.1 fun h => out ⟨β, P, hP, h⟩

theorem Fixed.pair (S : Fixed r α c b b' l l' j f g p q X t) : Pair (plc r α c t) w.1.col X p q := ⟨S.mp.inn.foll, S.mq.inn.foll, S.ne, S.mp.place, S.mq.place⟩

theorem Fixed.no_home (S : Fixed r α c b b' l l' j f g p q X t) : ¬ ∃ H, SevenOver.HomeX (plc r α c t) H := by
  rintro ⟨H, h, -⟩
  exact S.pair.apart ((h p S.mp.inn).trans (h q S.mq.inn).symm)

/-- One event of a leader. -/
theorem held_next (D : Duo r α c e b b' l l') (hH : ¬ ∃ H, SevenOver.HomeX (plc r α c t) H) (U : Held r α c b' l' t)
    (good : Snd w.1.col (plc r α c t) l' → r.Looks t l' → (tgt r α c (t + 1) l').1 = b') : Held r α c b' l' (t + 1) := by
  obtain ⟨u1, u2⟩ := U
  rcases D.one t l' with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, e0, e1, hT⟩
  · refine ⟨?_, by rw [e2]; exact u2⟩
    rw [e1, SevenOver.part_fst, offs_mix D.b0']
    nlinarith [mul_nonneg (sub_nonneg.2 g1) u1, mul_nonneg g0 u2]
  refine ⟨by rw [e1]; exact u1, ?_⟩
  by_cases hS : Snd w.1.col (plc r α c t) l'
  · rw [good hS hl, offs_base D.b0']
  · exact (le_min (by norm_num) u1).trans (D.bad_mono hl ⟨hH, hS⟩).1

/-- **One event keeps the state.** -/
theorem Fixed.next (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (ht : t ≤ T) (S : Fixed r α c b b' l l' j f g p q X t) : Fixed r α c b b' l l' j f g p q X (t + 1) := by
  have D := O.duo
  have hH := S.no_home
  have T3 := S.trio
  have M := S.pair
  have ndist : ∀ {k k'}, Aims r α c X k t → Mark r α c X k' t → k ≠ k' := fun A M h => by
    subst h; linarith [A.2, M.aim.1]
  have mix : ∀ {B u v γ : ℝ}, 0 ≤ γ → γ ≤ 1 → u ≤ B → v ≤ B → u + γ * (v - u) ≤ B := fun g0 g1 h1 h2 => by
    nlinarith [mul_nonneg g0 (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 h1)]
  have mix' : ∀ {B u v γ : ℝ}, 0 ≤ γ → γ ≤ 1 → B ≤ u → B ≤ v → B ≤ u + γ * (v - u) := fun g0 g1 h1 h2 => by
    nlinarith [mul_nonneg g0 (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 h1)]
  -- a leader outside: a follower that looks stays; else both leaders are on their base columns
  have still : (∃ β P, Leads (plc r α c t) β P ∧ 0 < offs β (plc r α c t P).1) → ∀ k, Inner w.1.n (plc r α c t k).1 → r.Looks t k → tgt r α c (t + 1) k = plc r α c t k := by
    rintro ⟨β, P, hP, h⟩ k hk hl
    exact SevenLastInsideOld.out_still O ht hk (D.look hl).2.2 hP h
  -- the companions
  have aims : ∀ k g', (k = f ∧ g' = g) ∨ (k = g ∧ g' = f) → Aims r α c X k (t + 1) := fun k g' h => by
    obtain ⟨hk, hg, kg, ow, nj, A, lg⟩ : Inner w.1.n (plc r α c t k).1 ∧ Inner w.1.n (plc r α c t g').1 ∧ k ≠ g' ∧ Own b' (plc r α c t k).1 ∧ |(plc r α c t j).1 - b| < |(plc r α c t k).1 - b| ∧
        Aims r α c X k t ∧ (plc r α c t g').2 ≤ rowOf w.1.col X g' := by
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨T3.inf.1, T3.ing.1, T3.ne, T3.inf.2.1, T3.inf.2.2, S.af, S.ag.1⟩
      · exact ⟨T3.ing.1, T3.inf.1, T3.ne.symm, T3.ing.2.1, T3.ing.2.2, S.ag, S.af.1⟩
    rcases D.one t k with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, e0, e1, hT⟩
    · exact ⟨by rw [e1, SevenOver.part_snd]; exact mix g0 g1 A.1 (by linarith [A.2]), by rw [e2]; exact A.2⟩
    have lk : (plc r α c t k).2 < rowOf w.1.col X k - 7 / 12 := by rw [← e0]; exact A.2
    refine ⟨by rw [e1]; exact A.1, ?_⟩
    by_cases out : ∃ β P, Leads (plc r α c t) β P ∧ 0 < offs β (plc r α c t P).1
    · rw [still out k hk hl]; exact lk
    refine look_low (Fixed.team D out) D.even (S.home D out) M kg hk.foll hg.foll lk lg hT fun β P hP hw cl => ?_
    rcases D.third hP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd (cl j (fun h => by rw [h] at nj; exact lt_irrefl _ nj) T3.ij.foll T3.hue.symm) (not_le.2 nj)
    · exact hw ow
  -- the marks
  have marks : ∀ p q, Mark r α c X p t → Pair (plc r α c t) w.1.col X p q → Mark r α c X p (t + 1) := fun p q m M => by
    refine ⟨D.inner _ m.inn, ?_, ?_, firm_at D m.inn m.firm _⟩
    · rcases D.one t p with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, e0, e1, hT⟩
      · rw [e1, SevenOver.part_snd]; exact ⟨mix' g0 g1 m.place.1 m.aim.1, mix g0 g1 m.place.2 m.aim.2⟩
      · rw [e1]; exact m.place
    · rcases D.one t p with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, e0, e1, hT⟩
      · rw [e2]; exact m.aim
      by_cases out : ∃ β P, Leads (plc r α c t) β P ∧ 0 < offs β (plc r α c t P).1
      · rw [still out p m.inn hl]; exact m.place
      have tm := Fixed.team D out
      exact look_mark tm D.even n8 (O.no_wait ht) hH (S.home D out) M m.firm (fun k hk => (S.ceil k (SevenLooseHalt.inner_of tm hk)).1) T3.ne T3.inf.1.foll T3.ing.1.foll (D.lead' t).1
        T3.inf.2.1 T3.ing.2.1 (ndist S.af m) (ndist S.ag m) S.af.1 S.ag.1 hT
  have good : ∀ {β P}, Leads (plc r α c t) β P → Snd w.1.col (plc r α c t) P → r.Looks t P → (tgt r α c (t + 1) P).1 = β := fun {β P} hP hS hl => by
    have out : ¬ ∃ β P, Leads (plc r α c t) β P ∧ 0 < offs β (plc r α c t P).1 := by
      rintro ⟨β', P', hP', h⟩
      exact SevenMixed.out_not_snd hP' h (SevenRowGroups.ne_zero D.n5 D.even hP'.1) P hS
    have tm := Fixed.team D out
    exact lead_stays tm D.even (O.no_wait ht) (S.home D out) M (fun k hk => (S.ceil k (SevenLooseHalt.inner_of tm hk)).1) hP (D.look hl).2.2 hS
  refine ⟨T3.at D _, fun k hk => ?_, aims f g (.inl ⟨rfl, rfl⟩), aims g f (.inr ⟨rfl, rfl⟩), held_next D.symm hH S.held (good (D.lead t)), held_next D hH S.held' (good (D.lead' t)),
    marks p q S.mp M, marks q p S.mq M.symm, S.ne⟩
  have hk := D.inner t hk
  obtain ⟨a1, a2⟩ := S.ceil k hk
  rcases D.one t k with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, e0, e1, hT⟩
  · exact ⟨by rw [e1, SevenOver.part_snd]; exact mix g0 g1 a1 a2, by rw [e2]; exact a2⟩
  refine ⟨by rw [e1]; exact a1, ?_⟩
  by_cases out : ∃ β P, Leads (plc r α c t) β P ∧ 0 < offs β (plc r α c t P).1
  · rw [still out k hk hl]; exact a1
  exact look_ceil (Fixed.team D out) D.even (S.home D out) M T3.ne T3.inf.1.foll T3.ing.1.foll S.af.1 S.ag.1 hk.foll hT a1

/-- **Both companions sunk: every view is blind.** -/
theorem Fixed.blind (D : Duo r α c e b b' l l') (S : Fixed r α c b b' l l' j f g p q X t) (L : Sunk2 r α c X f g t) : Blind r α c t := by
  by_cases out : ∃ β P, Leads (plc r α c t) β P ∧ 0 < offs β (plc r α c t P).1
  · exact .inl out
  · exact .inr (shut_marks (Fixed.team D out) D.even (S.home D out) S.pair S.trio.ne S.trio.inf.1.foll S.trio.ing.1.foll L.1 L.2)

/-- **The state with two marks does not last**: one epoch and `restEpochs J N` more, and the start is over. -/
theorem Fixed.ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (S : Fixed r α c b b' l l' j f g p q X t) (hE : r.EpochsBetween (1 + restEpochs J N) t T) : False := by
  have D := O.duo
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  have hE := epochs_earlier hu hE
  have huT := epochs_le hE
  have htu : t ≤ u' := by
    obtain ⟨v, v1, v2, -⟩ := SevenLooseCut.next_look D E f
    omega
  have main : ∀ τ, t ≤ τ → τ ≤ T → Fixed r α c b b' l l' j f g p q X τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => S
    | succ τ hτ ih => exact fun h => (ih (by omega)).next O n8 (by omega)
  -- a companion is sunk from its next look on
  have low : ∀ k, (∀ τ, t ≤ τ → τ ≤ T → Aims r α c X k τ) → ∀ τ, u' ≤ τ → τ ≤ T → (plc r α c τ k).2 < rowOf w.1.col X k - 7 / 12 := by
    intro k A
    obtain ⟨v, v1, v2, -, v4, -⟩ := SevenLooseCut.next_look D E k
    have : ∀ τ, v ≤ τ → τ ≤ T → (plc r α c τ k).2 < rowOf w.1.col X k - 7 / 12 := by
      intro τ hτ
      induction τ, hτ using Nat.le_induction with
      | base => intro h; rw [v4]; exact (A t le_rfl (by omega)).2
      | succ τ hτ ih =>
        intro h
        have h1 := ih (by omega)
        rcases D.one τ k with ⟨γ, a0, a1, e1, -⟩ | ⟨-, -, e1, -⟩
        · rw [e1, SevenOver.part_snd]; exact mix_lt a0 a1 h1 (A τ (by omega) (by omega)).2
        · rw [e1]; exact h1
    exact fun τ h1 h2 => this τ (by omega) h2
  exact blind_ends O hH hN hJ (fun τ h1 h2 => ⟨(main τ (by omega) h2).no_home,
    (main τ (by omega) h2).blind D ⟨low f (fun τ a b => (main τ a b).af) τ h1 h2, low g (fun τ a b => (main τ a b).ag) τ h1 h2⟩⟩) hE

/-- **`Fallen` with two marks does not last.** -/
theorem fallen_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (F : Fallen r α c b b' l l' j f g X t) (M : Marked r α c X t) (hE : r.EpochsBetween (1 + restEpochs J N) t T) : False := by
  obtain ⟨p, q, hp, hq, ne⟩ := M
  exact Fixed.ends O n8 hH hN hJ ⟨F.state.trio, F.state.ceil, F.state.af, F.state.ag, F.held.1, F.held.2, hp, hq, ne⟩ hE

/-- **Where the marks come from**: `j` and a follower `k` of the half of `l`, with another colour than `j`, both `0` to `1/4` above their rows for `X` with their targets; and the leader `l'` cannot call `j` down.
For `k` the last condition holds by itself, since `l` has the colour of `j`. -/
theorem marked_of (D : Duo r α c e b b' l l') (S : State r α c b b' l l' j f g X t) (tm : Team (plc r α c t) w.1.col e) (hj : Band w.1.col X j (plc r α c t j).2 ∧ Band w.1.col X j (tgt r α c t j).2)
    (F : Firm (plc r α c t) w.1.col j) (ik : Inner w.1.n (plc r α c t k).1) (ok : Own b (plc r α c t k).1) (ck : w.1.col k ≠ w.1.col j)
    (hk : Band w.1.col X k (plc r α c t k).2 ∧ Band w.1.col X k (tgt r α c t k).2) : Marked r α c X t :=
  ⟨j, k, ⟨S.trio.ij, hj.1, hj.2, F⟩, ⟨ik, hk.1, hk.2, firm_other D tm ik.foll ok fun h => ck (h.trans S.trio.hue)⟩, ck.symm⟩

end event

/-! ## 3. What is left of `Perch` -/

section time

open SevenSpan (plc tgt)
open SevenMixed (Duo)
open SevenSeenService (halfOf)
open SevenLooseBreak (Low Opn)
open SevenLooseInner (LastStep)
open SevenLastOutsideOld (RestRooted)
open SevenLastHomeStrip (Reads)
open SevenLastHomeJoin (Foreign)
open SevenLastHomeRest (OutRest)
open SevenLastHomeInLess (crestEpochs)
open SevenLastHomeInTop (Perch)
open SevenLastHomeInPerch (Early InPerchMany)
open SevenLastManyEightRest (restEpochs)
open SevenLastHomeInPerchThree (Fallen Shallow PerchLeft HomePerchThree InPerchThree state_of_perch)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' H X : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' j : Fin w.1.n} {s t T N J : ℕ}

/-- **What is left of `Perch` at `t`**: `Shallow`; or `l` looks at `t` and has not the colour of `j`; or at a time `v ≤ T` within one epoch after `t`, the run being not over up to `v`, `Fallen` holds for two companions of `j`, and there are no two marks of different colours for `X` (`Marked`). -/
def PerchBare (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' j : Fin w.1.n) (X : ℝ) (t T : ℕ) : Prop :=
  Shallow r α c b' j X t ∨ (w.1.col l ≠ w.1.col j ∧ r.Looks t l) ∨
    ∃ f g, f ∈ halfOf (plc r α c t) b' ∧ g ∈ halfOf (plc r α c t) b' ∧ f ≠ j ∧ g ≠ j ∧ ∃ u v, r.Epoch t u ∧ t < v ∧ v < u ∧ v ≤ T ∧ (∀ v' ≤ v, ¬ Over r α c v') ∧
      Fallen r α c b b' l l' j f g X v ∧ ¬ Marked r α c X v

/-- It is part of `PerchLeft`. -/
theorem PerchBare.left (h : PerchBare r α c b b' l l' j X t T) : PerchLeft r α c b b' l l' j X t := by
  rcases h with h | h | ⟨f, g, h1, h2, h3, h4, u, v, h5, h6, h7, -, -, h8, -⟩
  exacts [.inl h, .inr (.inl h), .inr (.inr ⟨f, g, h1, h2, h3, h4, u, v, h5, h6, h7, h8⟩)]

/-- **`Perch` at a first last step: over in time or `PerchBare`**, every even `n ≥ 8` and any number of colours. -/
theorem over_or_perchBare (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (hE' : r.EpochsBetween (1 + (1 + restEpochs J N)) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (inw : offs b' (tgt r α c t l').1 < 0) (h : Perch r α c b b' l l' j X t) :
    (∃ v ≤ T, Over r α c v) ∨ PerchBare r α c b b' l l' j X t T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  refine .inr ?_
  by_cases deep : Shallow r α c b' j X t
  · exact .inl deep
  by_cases hue : w.1.col l = w.1.col j
  swap
  · exact .inr (.inl ⟨hue, h.hue.resolve_left hue⟩)
  obtain ⟨f, g, hf, hg, fj, gj, S, U⟩ := state_of_perch O n8 hH hN K st first hE home home' inw h deep hue
  obtain ⟨u, ⟨u', E, hu⟩, hE'⟩ := epochs_add 1 hE'
  have hu : u' ≤ u := hu
  have hE' := epochs_earlier hu hE'
  have huT := epochs_le hE'
  obtain ⟨v, v1, v2, F⟩ := S.falls O n8 hH hN hJ U E (epochs_fewer hE' (by omega))
  exact .inr (.inr ⟨f, g, hf, hg, fj, gj, u', v, E, v1, v2, by omega, fun v' h' hv => hO ⟨v', by omega, hv⟩, F, fun M => fallen_ends O n8 hH hN hJ F M (epochs_earlier v2.le hE')⟩)

/-- **What is left with the target of `l'` strictly inside**: a foreign colour is read; or none is read, `n = 8`, there are three colours or more, and the state is `Perch` with `PerchBare`. -/
structure InPerchBare (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t T : ℕ) : Prop where
  old : InPerchMany r α c b b' l l' X t
  why : Foreign r α c X t ∨ (¬ Foreign r α c X t ∧ w.1.n = 8 ∧ 3 ≤ (palette w.1.col).card ∧ Early r α c b b' t ∧ ∃ j, Perch r α c b b' l l' j X t ∧ PerchBare r α c b b' l l' j X t T)

/-- **The residual of this file**, for the leader `l'` whose target is off its base column. -/
def HomePerchBare (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t T : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (OutRest r α c b b' l l' X t ∨ InPerchBare r α c b b' l l' X t T)

/-- It is part of `HomePerchThree`. -/
theorem HomePerchBare.three (h : HomePerchBare r α c b b' l l' t T) : HomePerchThree r α c b b' l l' t := by
  obtain ⟨X, R, h | ⟨h, h1 | ⟨h1, h2, h3, h4, j, h5, h6⟩⟩⟩ := h
  exacts [⟨X, R, .inl h⟩, ⟨X, R, .inr ⟨h, .inl h1⟩⟩, ⟨X, R, .inr ⟨h, .inr ⟨h1, h2, h3, h4, j, h5, h6.left⟩⟩⟩]

/-- `HomePerchThree` at the first last step: over in time or `HomePerchBare`. -/
theorem over_or_bare (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (hE' : r.EpochsBetween (1 + (1 + restEpochs J N)) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (h : HomePerchThree r α c b b' l l' t) : (∃ v ≤ T, Over r α c v) ∨ HomePerchBare r α c b b' l l' t T := by
  obtain ⟨X, R, h | ⟨h, h1 | ⟨h1, h2, h3, h4, j, hP, -⟩⟩⟩ := h
  · exact .inr ⟨X, R, .inl h⟩
  · exact .inr ⟨X, R, .inr ⟨h, .inl h1⟩⟩
  · exact (over_or_perchBare D n8 hF hH hN hJ K st first hE hE' home home' h.old.old.old.old.old.old.old.old.old.inw hP).imp id fun h5 => ⟨X, R, .inr ⟨h, .inr ⟨h1, h2, h3, h4, j, hP, h5⟩⟩⟩

/-- **Case B with both leaders home, the residual with `InPerchBare` for `InPerchThree`.** -/
theorem over_or_homePerchBare (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (crestEpochs J N (SevenStartEnds.size δ w.1)) t T) : (∃ v ≤ T, Over r α c v) ∨ HomePerchBare r α c b b' l l' t T ∨ HomePerchBare r α c b' b l' l t T := by
  have E1 : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T := epochs_fewer hE (by unfold crestEpochs SevenLastHomeRest.restEpochs SevenLastHomeJoin.homeEpochs; omega)
  have E2 : r.EpochsBetween (1 + (1 + restEpochs J N)) t T :=
    epochs_fewer hE (by unfold crestEpochs SevenLastHomeRest.restEpochs SevenLastHomeJoin.homeEpochs SevenLastHomeFar.outEpochs restEpochs; omega)
  rcases SevenLastHomeInPerchThree.over_or_homePerchThree D n8 hF hH hN hJ K st first St home home' off hE with h | h | h
  · exact .inl h
  · exact (over_or_bare D n8 hF hH hN hJ K st first E1 E2 home home' h).imp id .inl
  · exact (over_or_bare D.symm n8 hF hH.symm hN hJ (SevenLastHomeInside.rooted_symm K) st first E1 E2 home' home h).imp id .inr

end time

end SevenLastHomeInFallen

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
