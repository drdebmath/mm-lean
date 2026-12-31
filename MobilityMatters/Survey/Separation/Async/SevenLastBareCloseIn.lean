module

public import MobilityMatters.Survey.Separation.Async.SevenLastBareCloseJoin

@[expose] public section


/-!
# Even teams, two colours: `BareIn` is over in time

Hub task 8031, after 8010 (`SevenLastBareCloseJoin.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the
printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result: `BareClose` is not closed**; its half `BareCloseJoinIn` is gone, and `BareCloseJoinOut` is left as it was.

**The state.**  At the first last step `t` after a rest both leaders are exactly on their base columns, and `X` is a level that is read at `t`.  In `BareCloseJoinNoose` a follower `i`, *the misreader*, is called; it takes a colour `a` for its own that is not
its own, and it is `3/4` or more above its row for `X`.  Case (1): `i` is in the half of `l'`, and (a) all other followers are exactly on their rows, or (b) the colours are fixed (`BareCloseJoinHues`).  Case (2): `i` is in the half of `l`, and the colours are fixed.

## Results

1. **`BareCloseJoinNoose` cannot occur** at the first last step of an open run (`bareCloseIn_not`), two colours, every even `n ≥ 8`: cases (1)(a), (1)(b) and (2).
2. **`BareIn` is over in time** (`bareCloseIn_over`); it is a case of `n = 8` only.
3. **`BareClose` leads to the end of the start, or to `BareCloseInOut`** (`over_or_bareCloseInOut`): `BareCloseJoin` with `BareCloseJoinOut` as its only case.  It is contained in `BareCloseJoin` (`BareCloseInOut.join`), and what it takes out cannot occur in an open run.

## Why

* **Two facts of the rule** that `SevenLastFalls.Views` leaves out (`bareCloseIn_look`).  A follower that gets a new target sees every other follower of a colour other than `a` exactly on its row for the level that it reads; and it is the closest one of the colour `a` for a leader of this colour.
* **Two followers of one half, of one colour and at one height, are exactly on their row** in every reading (`bareCloseIn_twins`): both cannot be the closest one for the same leader.
* **Fixed colours** (`bareCloseIn_hues`, cases (1)(b) and (2), one look).  If `i` reads its own colour, another follower of its half is exactly on its row for the level that is read, so this level is at most `X + 1/4`, and `i` is too far above its row.  If not, the
  other half, all of the colour of `i`, is exactly on its row, so at one height, so on its row for `X` too; but one of it is above that row.
* **All others on their rows** (case (1)(a)).  The view at `t` gives (`bareCloseIn_first`): `i` has the second colour and is at `X - 5/4` or lower, and whoever is nearer than `i` to the base of some leader `p` has the second colour.  Now the past.  `l'` rests at `X`
  with a target on the signal point of `i`, so at an earlier time `w` the follower `i` was at `X`, with an old target under `X` (`bareCloseIn_home`).  This target comes from a call of `i` at a time `x < w`, for a level `Z`; `X < Z < X + 3/2`, and `i` is the farthest
  one of its half (`bareCloseIn_outer`).  At `x` the nearer followers of `i` are on their rows for `Z`, and later on those for `X`.
  * If `p = l'`, two nearer followers of the half of `i` have the last colour (`bareCloseIn_twoTops`).
  * If `p = l`, the whole half of `l` is nearer to `l` than `i`, so it has the last colour (`bareCloseIn_threeTops`; its places at `x` from `bareCloseIn_team`).
  Two followers of the last colour, both nearer than a third one of their half, do not sink from their rows for `Z` to those for `X` in time, if `Z - X < 3/2`.  When the nearest one is called for `X`, the other two are exactly at `X`.  But the farthest one came down
  to `X` only after the second one was called for `Z`, and it comes down only while each nearer one is more than `3/4` under the leader (`bareCloseIn_high`); so the second one is not at `X`.

## Status table

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases).  *Open* is `O : Opn … T` (*Duo*, a frame at the start, not over up to `T`).  *Eight* is `n8 : 8 ≤ n`.  *Two* is `card` or `two`
(exactly two colours).  *Frame* is `hF`.  *Low* is `hH : Low` and `hN : H + 6 κ + 9 + 2 δ/α ≤ N δ/α`, `κ` the number of colours; *Bounds* is *Low* and `hJ : H + 8 κ + 10 ≤ J δ/α`.  *Rooted* is `K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from
`s` on before `t`).  *Home* is `home`, `home'` (both leaders on their base columns at `t`).  *Team* is `h : Team` (one state).  *Look* is `hT : Turn`, `hz` (`i` looks and gets a new target).  *Flow* is `F : Flow …`, the events of one half in numbers
(`SevenLastHomeInside.lean`), `ν` its nearest follower.  `hE`, `hE'` are numbers of epochs, named in the last column.

| Statement | Hypotheses | Status |
|---|---|---|
| `bareCloseIn_sunk` | *Flow*, `hq`, `hu`, `ut`, `hi` (`q` above `θ` at `u`), `hw`, `wt`, `lo` (not above `θ` at `w`) | PROVED, numbers |
| `bareCloseIn_level` | `k2 : k ≤ M`, `low`, `h` (bounds on a target) | PROVED, numbers |
| `bareCloseIn_high` | *Flow*, `hi`, `hg`, `gi` (`g` nearer than `i`), `hu`, `ut`, `h1` (`i` above `θ` at `u`), `hw`, `wt`, `h2` (not above `θ` at `w`) | PROVED, numbers |
| `bareCloseIn_pair` | *Flow*, `hg`, `gν`, `hi`, `gi`, `topν`, `topg` (`ν`, `g` of the last colour, nearer than `i`), `hx`, `xw`, `wt`, `XZ : X < Z`, `a1`, `a2` (heights at `x`), `b1`, `b2`, `b3` (heights at `w`), `Z1 : Z < X + 3/2` | PROVED: impossible, numbers |
| **`bareCloseIn_twoTops`** | *Flow*, `hg`, `gν`, `hi`, `gi`, `topν`, `topg`, `hx`, `xt`, `hw`, `wt`, `XZ`, `a1`, `a2` (`ν`, `g` on their rows for `Z` at `x`), `b1`, `b2`, `b3` (on those for `X` at `w`, `i` at `X`), `Z1` | PROVED: impossible, numbers |
| **`bareCloseIn_threeTops`** | *Flow*, `hm`, `mν`, `hf`, `mf` (three followers), `top` (all of the last colour), `hx`, `xt`, `hw`, `wt`, `XZ`, `at_x` (heights at `x`), `low` (all on their rows for `X` at `w`), `Z1` | PROVED: impossible, numbers |
| `bareCloseIn_rise` | *Flow*, `hi`, `hx`, `xw`, `wt`, `k1`, `k2`, `e1`, `e2` (the leader on the signal of `i` for `X` at `x`), `le`, `near`, `yi`, `vw`, `near'` (heights at `x` and `w`) | PROVED: impossible, numbers |
| `bareCloseIn_home` | *Flow*, `st`, `hi`, `P0`, `v0`, `P1`, `v1` (the leader on its base at `X`, its target on the signal of `i`), `lo` (`i` under `X`) | PROVED, numbers |
| `bareCloseIn_outer` | *Flow*, `hi`, `hx`, `xw`, `wt`, `yi`, `vw`, `near'`, `still`, `oth` (the state from `w` to `t`), `k1`, `k2`, `e1`, `e2`, `rest`, `near`, `le` (the call of `i` at `x` for `Z`) | PROVED, numbers |
| **`bareCloseIn_look`** | *Team*, `ho` (`n` even), `hi` (`i` a follower), `hT : Turn`, `home` (the leaders on their base columns) | PROVED, one look, any colours |
| `bareCloseIn_twins` | *Team*, `ho`, `n6 : 6 ≤ n`, `hb` (a base), `V : Views`, `hg`, `hh`, `gh`, `gi`, `hi'` (two others of one half), `hc` (one colour), `eq` (one height over the row) | PROVED, one view, any colours |
| **`bareCloseIn_hues`** | *Team*, `ho`, *Eight*, `hp`, `hq`, `ne` (the two leaders), `home`, *Look*, `hi`, `V : Views`, `high` (`i` is `3/4` or more above its row), `T : BareCloseJoinHues`, `hk`, `up` (`k` in the other half, not on its row) | PROVED: impossible, one look |
| **`bareCloseIn_first`** | *Team*, `ho`, *Eight*, `hb`, *Two*, `home`, *Look*, `hi`, `high`, `all` (all other followers exactly on their rows) | PROVED, one look |
| `bareCloseIn_team` | *Team*, `hn : 6 ≤ n`, `ho`, `hc : Cells`, `H : SevenPoor.Called` (the leader of the half of `i` is on its signal for `X`), *Look*, `hq` (a leader), `hj`, `ji` (`j` another follower of its half) | PROVED, one look, any colours |
| `bareCloseIn_pending` | *Duo*, `rest` (all at rest at `s₀`), `h : s₀ ≤ v` | PROVED, over time |
| **`bareCloseIn_exact`** | `P : Past` (from the last rest to `t`), *Open*, *Eight*, *Low*, `hE`, *Two*, *Home*, `C : Called` and `hi` (`i` is called, in the half of `l'`), `Q : Primed`, `high`, `all` | PROVED: impossible; `outEpochs` |
| **`bareCloseIn_not`** | *Open*, *Eight*, *Low*, *Two*, *Rooted*, `hE`, *Home* | PROVED: not `BareCloseJoinNoose`; `outEpochs` |
| **`bareCloseIn_over`** | *Duo*, *Eight*, *Frame*, *Bounds*, *Two*, *Rooted*, `hE`, `hE'`, *Home*, `h : BareIn` | PROVED: over in time; `crestEpochs` and `1 + (1 + (1 + (N + 2)))` |
| **`BareCloseInOut.join`** | `h : BareCloseInOut` | PROVED: containment in `BareCloseJoin`, same times |
| **`over_or_bareCloseInOut`** | *Duo*, *Eight*, *Frame*, *Bounds*, *Two*, `h : BareClose` up to `T₁`, `hE` from `T₁` to `T` | PROVED, over time; `bareCloseJoinEpochs`; `BareCloseInOut` is OPEN |
| `BareCloseInOut` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.  No run that is never over was found, and none is claimed.

**Not covered here.**

* **`BareCloseJoinOut`**, every even `n ≥ 8`: `BareOut` with `OutMet`.  It is not a condition on one state: `OutMet` speaks of a last rise and a call at later times.  The task also asks for a form of it that is a condition on one state; none is given here.  It is not
  shown to end, nor to be impossible, and no run with it is given.
* If the targets of both leaders are off their base columns, `BareCloseInOut` is stated for one of them only, as `BareClose` is.
* **The way from a start** to `BareClose` is `SevenLastBareAstray.start_or_bareClose`.  The composed statement is not written here: importing that file too gives a closure of more than 245.
* `OutNext` of `SevenLastHomeOutStaleStart.lean`, which also goes on from `OutCalled`, is not joined, for the same reason.
* **Three or more colours**; a start that is not `RestRooted`; a start with a leader outside; what a run does after the case that is left.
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

namespace SevenLastBareCloseIn

/-! ## 1. One half in numbers: how far three followers can sink together -/

section numbers

open SevenLastHomeInside (Cal Flow)

variable {N : ℕ} {H I : Finset (Fin N)} {A d ρ κ : Fin N → ℝ} {rnk : Fin N → ℕ} {M : ℕ} {C S : Fin N → ℕ → ℝ} {ν f g i m q : Fin N} {y z : ℕ → Fin N → ℝ} {P v P' v' : ℕ → ℝ} {s₀ t u w x k : ℕ}
  {X Z θ : ℝ}

/-- **Every fall under a height `θ` comes from a call**: `q` is above `θ` at some time and not above it at `w`; then it was called before `w`, from above `θ`, with a new target not above `θ`. -/
theorem bareCloseIn_sunk (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (hq : q ∈ H) (hu : s₀ ≤ u) (ut : u ≤ t) (hi : θ < y u q) (hw : s₀ ≤ w) (wt : w ≤ t) (lo : y w q ≤ θ) :
    ∃ x z', s₀ ≤ x ∧ x < w ∧ θ < y x q ∧ z' ≤ θ ∧ Cal H ρ κ M C S q (y x) (P x) (v x) z' := by
  replace lo := (F.sink w hw wt q hq).trans lo
  induction w, hw using Nat.le_induction with
  | base =>
    rw [F.root.2 q hq] at lo
    exact absurd (hi.trans_le (F.anti hq le_rfl hu ut)) (not_lt.2 lo)
  | succ w hw ih =>
    by_cases h : z w q ≤ θ
    · obtain ⟨x, z', h1, h2, h3⟩ := ih (by omega) h
      exact ⟨x, z', h1, by omega, h3⟩
    · have h := not_le.1 h
      rcases F.foll w hw wt q hq with h1 | h1
      · rw [h1] at lo; exact absurd h (not_lt.2 lo)
      · exact ⟨w, _, hw, Nat.lt_succ_self w, h.trans_le (F.sink w hw (by omega) q hq), lo, h1⟩

/-- The level of a call is at most `X`, if the new target is not above the lowest row under `X`. -/
theorem bareCloseIn_level {Y z' : ℝ} (k2 : k ≤ M) (low : Y - ((k : ℝ) + 1 / 2) ≤ z') (h : z' ≤ X - ((M : ℝ) + 1 / 2)) : Y ≤ X := by
  have : (k : ℝ) ≤ M := by exact_mod_cast k2
  linarith

/-- **If `i` has come down to `θ` or lower, each nearer follower is more than `3/4` under the leader**: it was on its row at the call of `i`. -/
theorem bareCloseIn_high (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (hi : i ∈ H) (hg : g ∈ H) (gi : κ g < κ i) (hu : s₀ ≤ u) (ut : u ≤ t) (h1 : θ < y u i) (hw : s₀ ≤ w) (wt : w ≤ t)
    (h2 : y w i ≤ θ) : y w g + 3 / 4 < v w := by
  obtain ⟨x, z', x0, xw, -, -, Y, k, k1, k2, e1, e2, -, near, -, -⟩ := bareCloseIn_sunk F hi hu ut h1 hw wt h2
  have iν : i ≠ ν := fun h => by
    subst h
    exact lt_asymm gi (F.min g hg fun h => by rw [h] at gi; exact lt_irrefl _ gi)
  exact (F.down_on hg x0 xw.le ((F.at_call hi iν x0 (by omega) k1 k2 e1 e2 near).2.2 g hg (near g hg gi)) wt).1

/-- **Two followers of the last colour nearer than `i` do not both sink to their rows for `X`**: at `x` the nearest one `ν` and `g` are on their rows for a higher `Z`; at `w` the follower `ν` is on its row for `X`, `g` is still above its
row, and `i` is at `X` or higher. -/
theorem bareCloseIn_pair (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (hg : g ∈ H) (gν : g ≠ ν) (hi : i ∈ H) (gi : κ g < κ i) (topν : ρ ν = (M : ℝ) + 1 / 2) (topg : ρ g = (M : ℝ) + 1 / 2) (hx : s₀ ≤ x)
    (xw : x ≤ w) (wt : w ≤ t) (XZ : X < Z) (a1 : Z - ρ ν ≤ y x ν) (a2 : y x g = Z - ρ g) (b1 : y w ν = X - ρ ν) (b2 : X - ρ g < y w g) (b3 : X ≤ y w i) (Z1 : Z < X + 3 / 2) : False := by
  have rν := (F.sg.nums F.mem).2.2.2
  have rg := (F.sg.nums hg).2.2.2
  have ri := (F.sg.nums hi).2.2.2
  have νi : κ ν < κ i := (F.min g hg gν).trans gi
  have iν : i ≠ ν := fun h => by rw [h] at νi; exact lt_irrefl _ νi
  have ig : i ≠ g := fun h => by rw [h] at gi; exact lt_irrefl _ gi
  -- the call of `ν` for `X`: then `g` and `i` are at `X`
  obtain ⟨x₁, z₁, c0, c1, c2, c3, Y, k, k1, k2, -, e2, rest, -, -, low⟩ := bareCloseIn_sunk F F.mem hx (by omega) (θ := X - ρ ν) (by linarith) (by omega) wt b1.le
  have YX := bareCloseIn_level k2 low (by rw [← topν]; exact c3)
  have i1 := F.anti hi c0 c1.le wt
  have g1 := F.anti hg c0 c1.le wt
  obtain rfl : Y = X := by rcases rest i hi iν with h | h <;> linarith
  have yi : y x₁ i = Y := by rcases rest i hi iν with h | h <;> linarith
  have yg : y x₁ g = Y := by
    rcases rest g hg gν with h | h
    · exact h
    · linarith
  have vX : v x₁ < Y := by linarith [(F.sg.pos ν F.mem k k1 k2).2.1]
  -- the call that brings `g` to its row for `Z`
  obtain ⟨x₂, z₂, d0, d1, -, d3, W, j, j1, j2, -, -, rest', near', -, low'⟩ := bareCloseIn_sunk F hg c0 (by omega) (θ := Z - ρ g) (by linarith) hx (by omega) a2.le
  have WZ := bareCloseIn_level j2 low' (by rw [← topg]; exact d3)
  have n1 := near' ν F.mem (F.min g hg gν)
  have n2 := F.anti F.mem d0 d1.le (by omega)
  have i2 := F.anti hi d0 (d1.le.trans xw) wt
  have yi' : Y < y x₂ i := by rcases rest' i hi ig with h | h <;> linarith
  have := bareCloseIn_high F hi hg gi d0 (by omega) yi' c0 (by omega) yi.le
  linarith

/-- **Two followers `ν`, `g` of the last colour, both nearer than `i`, do not sink** from their rows for `Z` at `x` to those for a lower `X` at `w` while `i` is at `X`. -/
theorem bareCloseIn_twoTops (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (hg : g ∈ H) (gν : g ≠ ν) (hi : i ∈ H) (gi : κ g < κ i) (topν : ρ ν = (M : ℝ) + 1 / 2) (topg : ρ g = (M : ℝ) + 1 / 2) (hx : s₀ ≤ x)
    (xt : x ≤ t) (hw : s₀ ≤ w) (wt : w ≤ t) (XZ : X < Z) (a1 : y x ν = Z - ρ ν) (a2 : y x g = Z - ρ g) (b1 : y w ν = X - ρ ν) (b2 : y w g = X - ρ g) (b3 : y w i = X) (Z1 : Z < X + 3 / 2) : False := by
  have ri := (F.sg.nums hi).2.2.2
  have ig : i ≠ g := fun h => by rw [h] at gi; exact lt_irrefl _ gi
  obtain ⟨x₁, z₁, c0, c1, c2, c3, Y, k, k1, k2, -, -, rest, near, -, low⟩ := bareCloseIn_sunk F hg hx xt (θ := X - ρ g) (by linarith) hw wt b2.le
  have YX := bareCloseIn_level k2 low (by rw [← topg]; exact c3)
  have i1 := F.anti hi c0 c1.le wt
  obtain rfl : Y = X := by rcases rest i hi ig with h | h <;> linarith
  have n1 := near ν F.mem (F.min g hg gν)
  have xx : x ≤ x₁ := by
    by_contra h
    have := F.anti F.mem c0 (not_le.1 h).le xt
    linarith
  exact bareCloseIn_pair F hg gν hi gi topν topg hx xx (by omega) XZ a1.ge a2 n1 c2 (by linarith) Z1

/-- **Three followers of the last colour do not all sink** from a service for `Z`, seen at `x`, to their rows for a lower `X`.  `at_x`: at `x` each of them is at `Z`, or on its row, or between them while the nearer ones are on their rows. -/
theorem bareCloseIn_threeTops (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (hm : m ∈ H) (mν : m ≠ ν) (hf : f ∈ H) (mf : κ m < κ f) (top : ∀ q ∈ H, ρ q = (M : ℝ) + 1 / 2) (hx : s₀ ≤ x) (xt : x ≤ t) (hw : s₀ ≤ w)
    (wt : w ≤ t) (XZ : X < Z) (at_x : ∀ q ∈ H, y x q = Z ∨ y x q = Z - ρ q ∨ (Z - ρ q < y x q ∧ y x q < Z ∧ ∀ g ∈ H, κ g < κ q → y x g = Z - ρ g)) (low : ∀ q ∈ H, y w q = X - ρ q) (Z1 : Z < X + 3 / 2) : False := by
  have rf := (F.sg.nums hf).2.2.2
  have rm := (F.sg.nums hm).2.2.2
  have rν := (F.sg.nums F.mem).2.2.2
  have fm : f ≠ m := fun h => by rw [h] at mf; exact lt_irrefl _ mf
  have νm := F.min m hm mν
  have fν : f ≠ ν := fun h => by rw [h] at mf; exact lt_asymm mf νm
  have ge : ∀ q ∈ H, Z - ρ q ≤ y x q := fun q hq => by
    have := (F.sg.nums hq).2.2.2
    rcases at_x q hq with h | h | h <;> linarith
  -- the call of `f`
  obtain ⟨x₁, z₁, c0, c1, c2, c3, Y, k, k1, k2, -, -, -, near, -, lw⟩ := bareCloseIn_sunk F hf hx xt (θ := X - ρ f) (by linarith [ge f hf]) hw wt (low f hf).le
  have YX := bareCloseIn_level k2 lw (by rw [← top f hf]; exact c3)
  have n1 := near ν F.mem (F.min f hf fν)
  have n2 := near m hm mf
  have n3 := F.anti F.mem c0 c1.le wt
  rw [low ν F.mem] at n3
  obtain rfl : Y = X := le_antisymm YX (by linarith)
  -- the call of `m`
  obtain ⟨x₂, z₂, d0, d1, d2, d3, W, j, j1, j2, -, -, rest, near', -, lw'⟩ := bareCloseIn_sunk F hm hx xt (θ := Y - ρ m) (by linarith [ge m hm]) c0 (by omega) n2.le
  have WY := bareCloseIn_level j2 lw' (by rw [← top m hm]; exact d3)
  have o1 := near' ν F.mem νm
  have o3 := F.anti F.mem d0 (d1.le.trans c1.le) wt
  rw [low ν F.mem] at o3
  obtain rfl : W = Y := le_antisymm WY (by linarith)
  have f1 := F.anti hf d0 d1.le (by omega)
  have yf : y x₂ f = W := (rest f hf fm).resolve_right fun h => by linarith
  have xx : x ≤ x₂ := by
    by_contra h
    have := F.anti F.mem d0 (not_le.1 h).le xt
    linarith [ge ν F.mem]
  have f2 := F.anti hf hx xx (by omega)
  refine bareCloseIn_pair F hm mν hf mf (top ν F.mem) (top m hm) hx xx (by omega) XZ (ge ν F.mem) ?_ o1 d2 yf.ge Z1
  rcases at_x f hf with h | h | h
  · -- `f` at `Z`: it was called before the call of `ν`
    exfalso
    obtain ⟨x₃, z₃, g0, g1, -, g3, V, i, i1, i2, -, e2, rest', -, -, lw''⟩ := bareCloseIn_sunk F F.mem hx xt (θ := W - ρ ν) (by linarith [ge ν F.mem]) d0 (by omega) o1.le
    have VW := bareCloseIn_level i2 lw'' (by rw [← top ν F.mem]; exact g3)
    have f3 := F.anti hf g0 g1.le (by omega)
    have m3 := F.anti hm g0 g1.le (by omega)
    obtain rfl : V = W := by rcases rest' f hf fν with h | h <;> linarith
    have yf3 : y x₃ f = V := by rcases rest' f hf fν with h | h <;> linarith
    have ym3 : y x₃ m = V := (rest' m hm mν).resolve_right fun h => by linarith
    have := bareCloseIn_high F hf hm mf hx xt (θ := V) (by linarith) g0 (by omega) yf3.le
    linarith [(F.sg.pos ν F.mem i i1 i2).2.1]
  · linarith
  · exact h.2.2 m hm mf

/-- **After a call of `i` under `X` the leader does not come back to `X` while `i` is at `X`.** -/
theorem bareCloseIn_rise (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (hi : i ∈ H) (hx : s₀ ≤ x) (xw : x ≤ w) (wt : w ≤ t) (k1 : 1 ≤ k) (k2 : k ≤ M) (e1 : P x = C i k) (e2 : v x = X - S i k)
    (le : y x i ≤ X) (near : ∀ q ∈ H, κ q < κ i → y x q = X - ρ q) (yi : y w i = X) (vw : v w = X) (near' : ∀ q ∈ H, κ q < κ i → y w q = X - ρ q) : False := by
  have Spos := (F.sg.pos i hi k k1 k2).2.1
  have ri := (F.sg.nums hi).2.2.2
  have nd : ∀ u, s₀ ≤ u → u ≤ w → ¬ SevenLastHomeInside.Down y v v' i u := fun u h1 h2 h => by
    have := (F.down_on hi h1 h2 h wt).1
    linarith
  have hy : ∀ u, s₀ ≤ u → u ≤ w → X ≤ y u i := fun u h1 h2 => by rw [← yi]; exact F.anti hi h1 h2 wt
  have base : v' x ≤ v x := by
    rcases F.leg hx (xw.trans wt) with ⟨⟨-, h⟩, -⟩ | ⟨u, u0, u1, ⟨-, u3⟩, mv, way⟩
    · exact h.le
    obtain ⟨γ, g0, g1, p1, p2, -⟩ := way x u1.le le_rfl
    have key : v' x ≤ v u → v' x ≤ v x := fun h => by rw [p2]; nlinarith
    rcases F.look hi u3 (nd u u0 (by omega)) mv with ⟨-, h⟩ | ⟨g, hg, s, s', s0, s1, s0', s1', ⟨a1, a2⟩, ⟨a3, a4⟩, -, -, dir, side⟩ | ⟨h, -⟩ | ⟨-, h, -⟩
    · exact key h.le
    · obtain ⟨-, dp, -, rg⟩ := F.sg.nums hg
      rcases dir with ⟨h, -⟩ | ⟨-, h⟩
      · exact key (by rw [a2, a4]; nlinarith)
      · exfalso
        rcases side with rfl | side
        · linarith
        have h1 := F.anti hg u0 u1.le (by omega)
        rw [near g hg side] at h1
        have := F.sg.cross hg hi side k1 k2 (σ := s + γ * (s' - s)) (X₀ := y u i) (by rw [p1, a1, a3]; ring) (by rw [p2, a2, a4]; ring) e1 e2
        linarith
    · exact key h.le
    · exact key h
  have main : ∀ u, x ≤ u → u ≤ w → v u ≤ X - S i k ∧ v' u ≤ X - S i k := by
    intro u h1
    induction u, h1 using Nat.le_induction with
    | base => exact fun _ => ⟨e2.le, base.trans e2.le⟩
    | succ u h1 ih =>
      intro h2
      obtain ⟨h3, h4⟩ := ih (by omega)
      rcases F.lead u (by omega) (by omega) with ⟨⟨-, a2⟩, β, b0, b1, -, a4⟩ | ⟨⟨-, a2⟩, ⟨-, a3⟩, mv⟩
      · refine ⟨?_, by rw [a2]; exact h4⟩
        rw [a4]; nlinarith [mul_nonneg b0 (sub_nonneg.2 h4), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h3)]
      refine ⟨by rw [a2]; exact h3, ?_⟩
      have eX : y u i = X := le_antisymm ((F.anti hi hx h1 (by omega)).trans le) (hy u (by omega) (by omega))
      rcases F.look hi a3 (nd u (by omega) (by omega)) mv with ⟨-, h⟩ | ⟨g, hg, s, s', s0, s1, s0', s1', ⟨-, c2⟩, ⟨-, c4⟩, -, -, dir, side⟩ | ⟨h, -⟩ | ⟨-, h, -⟩
      · exact h.le.trans h3
      · obtain ⟨-, dp, -, rg⟩ := F.sg.nums hg
        rcases dir with ⟨h, -⟩ | ⟨-, h⟩
        · refine le_trans ?_ h3
          rw [c2, c4]; nlinarith
        · exfalso
          rcases side with rfl | side
          · linarith
          have h5 := F.sg.far g hg i hi side _ _ (F.sg.rk1 g hg) (F.sg.rkM g hg) k1 k2
          rw [← (F.sg.own g hg).2] at h5
          rw [c2, eX] at h3
          nlinarith
      · exact h.le.trans h3
      · exact h.trans h3
  have := (main w xw le_rfl).1
  linarith

/-- **The last look of a leader on its base column at `X` whose target is the signal point of `i`**: at a time `w` it stood there and saw `i` at `X` and the nearer ones on their rows; it has not moved since.  If `i` is lower now, it had an
old target at `w`. -/
theorem bareCloseIn_home (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (st : s₀ ≤ t) (hi : i ∈ H) (P0 : P t = 0) (v0 : v t = X) (P1 : P' t = A i) (v1 : v' t = X - d i) (lo : y t i < X) :
    ∃ w, s₀ ≤ w ∧ w < t ∧ v w = X ∧ y w i = X ∧ (∀ q ∈ H, κ q < κ i → y w q = X - ρ q) ∧ z w i < X ∧ z w i ≤ y t i ∧ ∀ u, w ≤ u → u ≤ t → P u ≤ 0 := by
  have Ai := (F.sg.nums hi).1
  rcases F.leg st le_rfl with ⟨⟨h, -⟩, -⟩ | ⟨w, w0, w1, -, mv, way⟩
  · linarith
  obtain ⟨γ, g0, g1, p1, p2, -⟩ := way t w1.le le_rfl
  rcases mv with ⟨h, -⟩ | ⟨Y, g, hg, s, s', s0, s1, s0', s1', ⟨a1, a2⟩, ⟨a3, a4⟩, -, near, dir⟩ | ⟨-, h, -⟩ | ⟨h, -⟩
  · rw [h, sub_self, mul_zero, add_zero] at p1; linarith
  · obtain ⟨Ag, dg, -⟩ := F.sg.nums hg
    have Pw : 0 ≤ P w := by rw [a1]; exact mul_nonneg s0 Ag.le
    have g2 : γ = 0 := by
      have h1 : (1 - γ) * P w + γ * P' t = 0 := by rw [← P0, p1]; ring
      have h2 := mul_nonneg (sub_nonneg.2 g1) Pw
      have h3 : 0 ≤ γ * P' t := mul_nonneg g0 (by rw [P1]; exact Ai.le)
      rcases mul_eq_zero.1 (le_antisymm (by linarith) h3) with h | h
      · exact h
      · rw [P1] at h; linarith
    rw [g2, zero_mul, add_zero] at p1 p2
    have Pw0 : P w = 0 := by rw [← p1, P0]
    have s00 : s = 0 := by
      rw [a1] at Pw0; exact (mul_eq_zero.1 Pw0).resolve_right Ag.ne'
    have eY : Y = X := by rw [← v0, p2, a2, s00]; ring
    have s'0 : 0 < s' := by
      refine lt_of_le_of_ne s0' fun h => ?_
      rw [← h, zero_mul] at a3; linarith
    obtain ⟨-, rfl⟩ := F.fan.ray (X := Y) (P := P' t) (v := v' t) hg hi s'0 one_pos ⟨a3, a4⟩ ⟨by rw [P1]; ring, by rw [v1, eY]; ring⟩
    have yw : y w g = X := by
      rcases dir with ⟨-, h⟩ | ⟨h, -⟩
      · rw [h, eY]
      · linarith
    have still : ∀ u, w ≤ u → u ≤ t → P u ≤ 0 := fun u h1 h2 => by
      obtain ⟨-, -, -, -, -, h⟩ := way u h1 h2
      rw [← P0]; exact h (by rw [Pw0, P1]; exact Ai.le)
    have no : ∀ u, w ≤ u → u < t → ¬ Cal H ρ κ M C S g (y u) (P u) (v u) (z (u + 1) g) := by
      rintro u h1 h2 ⟨-, k, k1, k2, h, -⟩
      have := (F.sg.pos g hg k k1 k2).1
      linarith [still u h1 h2.le]
    have hz := F.same hg w0 w1.le le_rfl no
    refine ⟨w, w0, w1, by rw [← p2, v0], yw, fun q hq h => by rw [near q hq h, eY], ?_, by rw [← hz]; exact F.sink t st le_rfl g hg, still⟩
    refine lt_of_le_of_ne (by rw [← yw]; exact F.sink w w0 w1.le g hg) fun h => ?_
    have := (F.still hg w0 w1.le (h.trans yw.symm) le_rfl fun u h1 h2 => (F.foll u (by omega) h2 g hg).resolve_right (no u h1 h2)).1
    linarith
  · have h1 : P' t ≤ P t := by rw [p1]; nlinarith
    linarith
  · rw [h, sub_self, mul_zero, add_zero] at p1; linarith

/-- **The old call of `i` was for a higher level, and `i` is the farthest follower of its half**, if all others are on their rows for `X` at `t`. -/
theorem bareCloseIn_outer (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (hi : i ∈ H) (hx : s₀ ≤ x) (xw : x < w) (wt : w ≤ t) (yi : y w i = X) (vw : v w = X) (near' : ∀ q ∈ H, κ q < κ i → y w q = X - ρ q)
    (still : ∀ u, w ≤ u → u ≤ t → P u ≤ 0) (oth : ∀ q ∈ H, q ≠ i → y t q = X - ρ q) (k1 : 1 ≤ k) (k2 : k ≤ M) (e1 : P x = C i k) (e2 : v x = Z - S i k) (rest : ∀ q ∈ H, q ≠ i → y x q = Z ∨ y x q = Z - ρ q)
    (near : ∀ q ∈ H, κ q < κ i → y x q = Z - ρ q) (le : y x i ≤ Z) : X < Z ∧ ∀ q ∈ H, q ≠ i → κ q < κ i := by
  have ge : X ≤ Z := by rw [← yi]; exact (F.anti hi hx xw.le wt).trans le
  have ne : X ≠ Z := fun h => by
    subst h
    exact bareCloseIn_rise F hi hx xw.le wt k1 k2 e1 e2 le near yi vw near'
  refine ⟨lt_of_le_of_ne ge ne, fun q hq qi => ?_⟩
  by_contra h
  have iq : κ i < κ q := lt_of_le_of_ne (not_lt.1 h) fun h => qi (F.fan.key i hi q hq h).symm
  have rq := (F.sg.nums hq).2.2.2
  have h1 := F.anti hq hx (by omega : x ≤ t) le_rfl
  rw [oth q hq qi] at h1
  have h2 : X - ρ q < y x q := by
    refine lt_of_le_of_ne h1 fun h => ?_
    rcases rest q hq qi with h' | h'
    · linarith
    · exact ne (by linarith)
  obtain ⟨u, z', u0, u1, -, -, Y, j, j1, j2, c1, c2, -, nr, -, -⟩ := bareCloseIn_sunk F hq hx (by omega) h2 (by omega) le_rfl (oth q hq qi).le
  have qν : q ≠ ν := fun h => by
    subst h
    exact lt_asymm iq (F.min i hi (Ne.symm qi))
  rcases Nat.lt_or_ge u w with h3 | h3
  · have := (F.down_on hi u0 h3.le ((F.at_call hq qν u0 u1.le j1 j2 c1 c2 nr).2.2 i hi (nr i hi iq)) wt).1
    linarith
  · have := (F.sg.pos q hq j j1 j2).1
    linarith [still u h3 u1.le]

end numbers

/-! ## 2. One look: what a called follower reads -/

section view

open Settle (Cells)
open SevenLooseHalt (inner_of)
open SevenMixed (Turn)
open SevenLastFalls (Views)
open SevenSeenService (halfOf mem_half)
open SevenLastBareCloseJoin (BareCloseJoinHues)

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b β β' X Y ρ : ℝ} {i j k p q g h' : Fin n} {a : Fin m} {z : ℝ × ℝ} {κ₀ : ℕ}

/-- **One look of a follower while the leaders are on their base columns**, with two facts of the rule that `SevenLastFalls.look_read` leaves out: if it gets a new target, every other follower of a colour other than the one that it takes for its own is
exactly on its row, and it is the closest one of this colour for a leader of this colour.  (A last signal is given only if the other colours are exactly on their rows; and at most one colour is off its row in a reading.) -/
theorem bareCloseIn_look (h : Team x col e) (ho : ¬ Odd n) (hi : Foll n (x i).1) (hT : Turn col x i ρ z) (home : ∀ b l, Leads x b l → (x l).1 = b) :
    z = x i ∨ ∃ a X, Views col x i a X ∧ (∀ f, f ≠ i → Foll n (x f).1 → col f ≠ a → gap col x X f = 0) ∧
      ∃ β p, Leads x β p ∧ col p = a ∧ ∀ k, k ≠ i → Foll n (x k).1 → col k = a → |(x i).1 - β| ≤ |(x k).1 - β| := by
  obtain ⟨Q, σ, β, t, hσ, hQ, hs, b0, b1, hz, -⟩ := hT
  have hA := SevenSpan.pts_iff hQ
  have hu : Inner n (x i).1 := inner_of h hi
  have stay : t = ((x i).1, 0) → z = x i := fun h => by
    rw [hz, h]; exact SevenSpan.way_self (x i) β
  obtain ⟨b₀, hb₀⟩ := Team.base_ex n
  obtain ⟨l₀, hl₀⟩ := h.lead_ex hb₀
  rcases hs with ⟨-, H, -, ⟨-, ht⟩ | ⟨hu', -⟩⟩ | ⟨-, ⟨-, H, hW, -⟩ | ⟨-, ⟨-, hs⟩ | ⟨hu', -⟩⟩⟩
  · exact .inl (stay ht)
  · exact absurd hu hu'
  · exfalso
    have := (((SevenOver.waitAt_iff hA).1 hW).1 b₀ l₀ hl₀).1
    rw [home b₀ l₀ hl₀, SevenOver.offs_self] at this
    norm_num at this
  swap
  · exact absurd hu hu'
  rcases hs with ⟨-, ht⟩ | ⟨-, ht⟩
  swap
  · exact .inl (stay ht)
  have h' : Team (lower (x i).2 x) col e := Service.team_shift h _
  have hT : tidy n Q = Q := tidy_eq (h'.sees_near hQ)
  unfold Three.FollowerStep at ht
  rw [hT] at ht
  rcases ht with ⟨⟨t', hO⟩, -⟩ | ⟨-, ⟨-, ht⟩ | ⟨-, ⟨-, a, ha, X, hRd, hS⟩ | ⟨-, ht⟩⟩⟩
  · exfalso
    obtain ⟨b', hb', q, hq, hn, X, k, ⟨hs1, k1, k2, hog, hg, -⟩, -⟩ := hO
    obtain ⟨l', -, rfl⟩ := (hQ q).1 hq
    have h1 := home b' l' ⟨hb', wide_of_near hn⟩
    have hs1 : lower (x i).2 x l' = _ := hs1
    have hs1 := congrArg Prod.fst hs1
    exact SevenMixed.sig_off hb' (h.onCol hg) hog hg k1 k2 (hs1.symm.trans h1)
  · exact .inl (stay ht)
  swap
  · exact .inl (stay ht)
  obtain ⟨W, hWd⟩ : ∃ W : GridView m, W = insert (((x i).1, (0 : ℝ)), a) Q := ⟨_, rfl⟩
  rw [← hWd] at hRd hS
  obtain ⟨⟨⟨-, hP, -⟩, hLone⟩, -, -⟩ := hRd
  have mem : ∀ {f}, f ≠ i → (lower (x i).2 x f, col f) ∈ W := fun hf => by
    rw [hWd]; exact Finset.mem_insert_of_mem (hQ.mem hf)
  have own : (((x i).1, (0 : ℝ)), a) ∈ W := by rw [hWd]; exact Finset.mem_insert_self _ _
  have offs : ∀ f, off (palette col) X (lower (x i).2 x f, col f) = gap col x (X + (x i).2) f := fun f => by
    unfold off gap rowOf row lower; ring
  have offi : off (palette col) X (((x i).1, (0 : ℝ)), a) = (x i).2 - row (X + (x i).2) (rk (palette col) a) := by
    unfold off row; ring
  have needs : ∀ β, Needs n (palette col) W X (x i).1 a β → ∃ β p, Leads x β p ∧ col p = a ∧
      ∀ k, k ≠ i → Foll n (x k).1 → col k = a → |(x i).1 - β| ≤ |(x k).1 - β| := by
    rintro β ⟨hβ, hcl, q, hq, q1, q2, -⟩
    have hq' := hq
    rw [hWd] at hq'
    rcases Finset.mem_insert.1 hq' with rfl | hq'
    · have q1 : (x i).1 = β := q1
      exact absurd (by rw [q1]; unfold Near; rw [sub_self, abs_zero]; norm_num) (hi β hβ)
    · obtain ⟨p, -, rfl⟩ := (hQ q).1 hq'
      have q1 : (x p).1 = β := q1
      exact ⟨β, p, ⟨hβ, by rw [q1]; exact wide_of_near (by unfold Near; rw [sub_self, abs_zero]; norm_num)⟩, q2, fun k hk hf hc => hcl _ (mem hk) hf hc⟩
  rcases hS with ⟨-, ht⟩ | ⟨hLg, hS⟩
  · exact .inl (stay ht)
  have hLg : Legit n (palette col) W X := by_contra fun h => hLg ⟨ho, h⟩
  have V : Views col x i a (X + (x i).2) := by
    refine ⟨ha, fun f hfi hf => ?_, ?_⟩
    · have h1 := hP _ (mem hfi) hf
      rw [offs f] at h1
      refine ⟨h1.1, fun h0 => ?_⟩
      obtain ⟨β, hC⟩ := h1.2 h0
      obtain ⟨p, hp⟩ := h.lead_ex hC.1
      have hpi : p ≠ i := fun e' => h.not_foll hp (e' ▸ hi)
      have hpc : col p = col f := hLg _ (mem hfi) hf β hC _ (mem hpi) (h.lead_near hp)
      have h2 := hC.2.2
      rw [offs f] at h2
      exact ⟨β, p, hp, hpc, h2, fun k hk hkf hc => hC.2.1 _ (mem hk) hkf hc, fun hc => hC.2.1 _ own hi hc⟩
    · have h1 := hP _ own hi
      rw [offi] at h1
      refine ⟨h1.1, fun h0 => ?_⟩
      obtain ⟨β, hC⟩ := h1.2 h0
      obtain ⟨p, hp⟩ := h.lead_ex hC.1
      have hpi : p ≠ i := fun e' => h.not_foll hp (e' ▸ hi)
      have hpc : col p = a := hLg _ own hi β hC _ (mem hpi) (h.lead_near hp)
      have h2 := hC.2.2
      rw [offi] at h2
      exact ⟨β, p, hp, hpc, h2, fun k hk hkf hc => hC.2.1 _ (mem hk) hkf hc⟩
  rcases hS with ⟨⟨⟨β', hN⟩, -⟩, ⟨⟨-, hSt⟩, -⟩ | ⟨-, ht⟩⟩ | ⟨-, ht⟩
  · refine .inr ⟨a, _, V, fun f hf hff hc => ?_, needs β' hN⟩
    rw [← offs f]
    exact sub_eq_zero.2 (hSt _ (mem hf) hff hc)
  · exact .inl (stay ht)
  · by_cases h0 : off (palette col) X (((x i).1, (0 : ℝ)), a) = 0
    · refine .inl (stay (ht.trans (Prod.ext rfl ?_)))
      have h0 : (0 : ℝ) - row X (rk (palette col) a) = 0 := h0
      show row X (rk (palette col) a) = 0
      linarith
    · refine .inr ⟨a, _, V, fun f hf hff hc => ?_, ?_⟩
      · by_contra h1
        exact hc (hLone _ (mem hf) _ own hff hi (by rw [offs f]; exact h1) h0)
      · obtain ⟨β, p, h1, h2, -, h3⟩ := V.own.2 (by rw [← offi]; exact h0)
        exact ⟨β, p, h1, h2, h3⟩

/-- **Two followers of one half and one colour at one height are exactly on their row in every reading**: both cannot be the closest one for the same leader. -/
theorem bareCloseIn_twins (h : Team x col e) (ho : ¬ Odd n) (n6 : 6 ≤ n) (hb : Base n β) (V : Views col x i a X) (hg : g ∈ halfOf x β) (hh : h' ∈ halfOf x β) (gh : g ≠ h') (gi : g ≠ i) (hi' : h' ≠ i) (hc : col g = col h')
    (eq : gap col x X g = gap col x X h') : gap col x X g = 0 := by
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

/-- **With the colours of `BareCloseJoinHues` and a follower `k` of the other half above its row, the misreader is not called**: this is what is left of the cases with fixed colours. -/
theorem bareCloseIn_hues (h : Team x col e) (ho : ¬ Odd n) (n8 : 8 ≤ n) (hp : Leads x β p) (hq : Leads x β' q) (ne : β ≠ β') (home : ∀ b l, Leads x b l → (x l).1 = b) (hT : Turn col x i ρ z) (hz : z ≠ x i)
    (hi : i ∈ halfOf x β) (V : Views col x i a X) (high : 3 / 4 ≤ gap col x X i) (T : BareCloseJoinHues x col β β' p q i) (hk : k ∈ halfOf x β') (up : gap col x X k ≠ 0) : False := by
  have fol : ∀ {γ g}, g ∈ halfOf x γ → Foll n (x g).1 := fun h => (mem_half.1 h).1
  have ne_i : ∀ {g}, g ∈ halfOf x β' → g ≠ i := fun hg h' => by
    subst h'
    exact ne (own_unique hp.1 hq.1 (h.onCol (fol hg)) (mem_half.1 hi).2 (mem_half.1 hg).2)
  obtain ⟨a', X', V', exact', -⟩ := (bareCloseIn_look h ho (fol hi) hT home).resolve_left hz
  by_cases ha : a' = col i
  · obtain ⟨g, hg⟩ : ((halfOf x β).erase i).Nonempty := by
      have h1 := SevenLateSignals.half_three h ho n8 hp.1
      have h2 := Finset.pred_card_le_card_erase (s := halfOf x β) (a := i)
      exact Finset.card_pos.1 (by omega)
    obtain ⟨gi, hg⟩ := Finset.mem_erase.1 hg
    have h1 := exact' g gi (fol hg) (by rw [ha]; exact T.mates g hg gi)
    have h2 := (abs_le.1 (V.others g gi (fol hg)).1)
    have h3 := (abs_le.1 V'.own.1).2
    rw [ha] at h3
    unfold gap rowOf row at h1 h2 high
    unfold row at h3
    linarith [h2.1]
  · obtain ⟨g, hg⟩ : ((halfOf x β').erase k).Nonempty := by
      have h1 := SevenLateSignals.half_three h ho n8 hq.1
      have h2 := Finset.pred_card_le_card_erase (s := halfOf x β') (a := k)
      exact Finset.card_pos.1 (by omega)
    obtain ⟨gk, hg⟩ := Finset.mem_erase.1 hg
    have h1 := exact' g (ne_i hg) (fol hg) (by rw [T.half g hg]; exact Ne.symm ha)
    have h2 := exact' k (ne_i hk) (fol hk) (by rw [T.half k hk]; exact Ne.symm ha)
    have hc : col k = col g := by rw [T.half g hg, T.half k hk]
    refine up (bareCloseIn_twins h ho (by omega) hq.1 V hk hg (Ne.symm gk) (ne_i hk) (ne_i hg) hc ?_)
    unfold gap rowOf at h1 h2 ⊢
    rw [hc] at h2 ⊢
    linarith

/-- **All others exactly on their rows for `X`**, two colours: a called misreader `i` that is `3/4` or more above its row has the second colour and is at `X - 5/4` or lower, and it is the closest one of the first colour for some leader: whoever is
nearer has the second colour. -/
theorem bareCloseIn_first (h : Team x col e) (ho : ¬ Odd n) (n8 : 8 ≤ n) (hb : Base n β) (two : (palette col).card = 2) (home : ∀ b l, Leads x b l → (x l).1 = b) (hT : Turn col x i ρ z) (hz : z ≠ x i)
    (hi : i ∈ halfOf x β) (high : 3 / 4 ≤ gap col x X i) (all : ∀ k, k ≠ i → Foll n (x k).1 → gap col x X k = 0) :
    (x i).2 ≤ X - 5 / 4 ∧ ∃ γ p, Leads x γ p ∧ ∀ k, k ≠ i → Foll n (x k).1 → |(x k).1 - γ| < |(x i).1 - γ| → rk (palette col) (col k) = 2 := by
  have fol : ∀ {γ g}, g ∈ halfOf x γ → Foll n (x g).1 := fun h => (mem_half.1 h).1
  obtain ⟨a, X', V, ex, γ, p, hp, -, cl⟩ := (bareCloseIn_look h ho (fol hi) hT home).resolve_left hz
  obtain ⟨g, hg, h', hh, gh⟩ : ∃ g ∈ (halfOf x β).erase i, ∃ h ∈ (halfOf x β).erase i, g ≠ h := by
    have h1 := SevenLateSignals.half_three h ho n8 hb
    have h2 := Finset.pred_card_le_card_erase (s := halfOf x β) (a := i)
    exact Finset.one_lt_card.1 (by omega)
  obtain ⟨gi, hg⟩ := Finset.mem_erase.1 hg
  obtain ⟨hi', hh⟩ := Finset.mem_erase.1 hh
  have yg := all g gi (fol hg)
  have yh := all h' hi' (fol hh)
  have eX : X' = X := by
    by_cases cg : col g = a
    · by_cases ch : col h' = a
      · have hc := cg.trans ch.symm
        have := bareCloseIn_twins h ho (by omega) hb V hg hh gh gi hi' hc (by unfold gap rowOf row at yg yh ⊢; rw [hc] at yg ⊢; linarith)
        unfold gap rowOf row at yg this; linarith
      · have := ex h' hi' (fol hh) ch
        unfold gap rowOf row at yh this; linarith
    · have := ex g gi (fol hg) cg
      unfold gap rowOf row at yg this; linarith
  subst eX
  obtain ⟨o1, o2⟩ := abs_le.1 V.own.1
  have r1 := rk_pos V.mem
  have r2 := rk_le (palette col) (col i)
  have lt : rk (palette col) a < rk (palette col) (col i) := by
    by_contra h
    have h : (rk (palette col) (col i) : ℝ) ≤ rk (palette col) a := by exact_mod_cast not_lt.1 h
    unfold gap rowOf row at high
    unfold row at o1 o2
    linarith
  have ra : rk (palette col) a = 1 := by omega
  refine ⟨by rw [ra] at o2; unfold row at o2; push_cast at o2; linarith, γ, p, hp, fun k hki hk lt' => ?_⟩
  have k1 := rk_pos (mem_palette col k)
  have k2 := rk_le (palette col) (col k)
  by_contra h2
  have h3 : rk (palette col) (col k) = rk (palette col) a := by omega
  refine (cl k hki hk (SevenLastFalls.rk_close (mem_palette _ _) V.mem ?_)).not_gt lt'
  rw [h3, sub_self, abs_zero]; exact one_pos

/-- **The other half at a call.**  If `i` obeys the signal for `X` of the leader of its half, each other follower `j`, also one of the other half, is at `X`, or on its row, or between them while the nearer ones are on their rows. -/
theorem bareCloseIn_team (h : Team x col e) (hn : 6 ≤ n) (ho : ¬ Odd n) (hc : Cells x e) (H : SevenPoor.Called e col x b i X κ₀) (hT : Turn col x i ρ z) (hz : z ≠ x i) (hq : Leads x β q) (hj : j ∈ halfOf x β) (ji : j ≠ i) :
    (x j).2 = X ∨ (x j).2 = rowOf col X j ∨ (rowOf col X j < (x j).2 ∧ (x j).2 < X ∧ ∀ g ∈ halfOf x β, g ≠ i → |(x g).1 - β| < |(x j).1 - β| → (x g).2 = rowOf col X g) := by
  have h5 : 5 ≤ n := by omega
  obtain ⟨S, Y, hV, hP, hX⟩ := SevenLooseOver.gate_of_move h5 ho hc H hT hz
  obtain rfl := SevenPoor.one_height hn ho hc H hV hP hX
  obtain ⟨l, hl, hlx⟩ := H.lead
  have h0 := SevenLooseOver.called_neg h5 ho H hlx
  have good := (SevenPoor.view_half (SevenRowGroups.ne_zero h5 ho H.base) hl h0 hV hX).2
  have inn : ∀ {g}, g ∈ halfOf x β → Inner n (x g).1 := fun hg => inner_of h (mem_half.1 hg).1
  have hin : ∀ {g}, g ∈ halfOf x β → SevenPoor.In e β g := fun hg => by
    have := (SevenRowGroups.fol_iff h5 hc).2 (inn hg)
    exact ⟨this, by rw [← SevenRowGroups.at_col h5 hc this]; exact (mem_half.1 hg).2⟩
  obtain ⟨c, hcS, hcc⟩ := hV.all j
  obtain rfl := hcc (inn hj) ji
  rcases good _ hcS (mem_half.1 hj).1 with (g1 | g1) | g1
  · have g1 : (x j).2 - (x i).2 = X - (x i).2 := g1
    left; linarith
  · have g1 : (x j).2 - (x i).2 = row (X - (x i).2) (rk (palette col) (col j)) := g1
    right; left; unfold row at g1; unfold rowOf row; linarith
  right; right
  have hs := SevenPoor.desc_sig h5 hc hq (hin hj) hV rfl g1
  have r1 := rk_pos (mem_palette col j)
  have r2 := rk_le (palette col) (col j)
  obtain ⟨-, -, -, ⟨m1, m2⟩, -⟩ := g1
  have m1 : row (X - (x i).2) (rk (palette col) (col j)) < (x j).2 - (x i).2 := m1
  have m2 : (x j).2 - (x i).2 < X - (x i).2 := m2
  refine ⟨by unfold row at m1; unfold rowOf row; linarith, by linarith, fun g hg gi lt => ?_⟩
  -- the leader of this half is on the signal point of `j`, so the ray in the view is that of `j`
  have hβ0 := SevenRowGroups.ne_zero h5 ho hq.1
  obtain ⟨n1, -, -, hnorm⟩ := SevenRowGroups.sig_point (Ξ := X - (x i).2) h5 ho hq.1 (SevenRowGroups.on_col (e := e) j) (hin hj).2 (SevenRowGroups.foll_far (hin hj).1 hq.1) r1 r2
  rw [← hs] at n1 hnorm
  simp only at n1 hnorm
  rcases SevenLooseOver.view_reach hβ0 hq n1 hV hX with h' | ⟨q', hq', hqf, hqo, ⟨s, s0, s1, e1, e2⟩, hcl⟩
  · have : (x q).1 = β := congrArg Prod.fst h'
    rw [this, SevenRowGroups.offs_base hβ0] at n1
    exact (lt_irrefl _ n1).elim
  simp only at e1 e2
  have hdisc : (offs β (sigOf n (palette col) β (X - (x i).2) q').1) ^ 2 + ((sigOf n (palette col) β (X - (x i).2) q').2 - (X - (x i).2)) ^ 2 ≤ 1 / 9 := SevenLooseOver.sig_disc hβ0 ..
  have e3 : offs β (x q).1 = s * offs β (sigOf n (palette col) β (X - (x i).2) q').1 := by rw [SevenReturns.offs_end hβ0, SevenReturns.offs_end hβ0, e1]; ring
  have hs1 : s = 1 := by
    have e4 : s ^ 2 * ((offs β (sigOf n (palette col) β (X - (x i).2) q').1) ^ 2 + ((sigOf n (palette col) β (X - (x i).2) q').2 - (X - (x i).2)) ^ 2) = 1 / 9 := by
      rw [← hnorm, e3]
      have : X - (x i).2 - ((x q).2 - (x i).2) = -(s * ((sigOf n (palette col) β (X - (x i).2) q').2 - (X - (x i).2))) := by rw [← e2]; ring
      rw [this]; ring
    have : 1 ≤ s ^ 2 := by nlinarith [sq_nonneg s]
    nlinarith
  subst hs1
  obtain ⟨j', hj', -⟩ := hV.back q' hq'
  have hq1 : q'.1.1 = (x j').1 := by rw [hj']
  have fj : SevenRowGroups.Fol e j' := (SevenRowGroups.fol_iff h5 hc).2 fun γ hγ hw => h.not_foll ⟨hγ, hw⟩ (by rw [← hq1]; exact hqf)
  have hq2 : q'.1.1 = SevenRowGroups.colOf e j' := hq1.trans (SevenRowGroups.at_col h5 hc fj)
  have hjb : SevenPoor.In e β j' := ⟨fj, by rw [← hq2]; exact hqo⟩
  have hsig : sig n (palette col).card β (X - (x i).2) (SevenRowGroups.colOf e j) (rk (palette col) (col j)) = sig n (palette col).card β (X - (x i).2) (SevenRowGroups.colOf e j') (rk (palette col) q'.2) := by
    rw [← hs, ← hq2]
    unfold sigOf at e1 e2
    exact Prod.ext (by simp only; linarith) (by simp only; linarith)
  obtain ⟨-, rfl, -⟩ := SevenPoor.sig_eq hq.1 (hin hj) hjb ⟨r1, r2⟩ ⟨rk_pos (hP q' hq'), rk_le _ _⟩ hsig
  obtain ⟨c, hcS', hcc'⟩ := hV.all g
  obtain rfl := hcc' (inn hg) gi
  have := hcl _ hcS' (mem_half.1 hg).1 (mem_half.1 hg).2 (by rw [hq1]; exact lt)
  have this : (x g).2 - (x i).2 = row (X - (x i).2) (rk (palette col) (col g)) := this
  unfold row at this
  unfold rowOf row; linarith

end view

/-! ## 3. A run: the misreader with all others on their rows -/

section runs

open SevenSpan (plc tgt)
open SevenSeenService (halfOf mem_half sigD below far)
open SevenLooseCut (inA)
open SevenRowGroups (at_col)
open SevenMixed (Duo)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of)
open SevenLooseInner (LastStep)
open SevenLastOutsideOld (RestRooted)
open SevenLastHomeStrip (Reads)
open SevenLastHomeInRest (Past)
open SevenLastHomeInLess (crestEpochs)
open SevenLastHomeOutDropped (fallEpochs)
open SevenLastJoined (Stop Astray)
open SevenLastBareAstray (BareOut BareIn BareClose)
open SevenLastBareCloseJoin (BareCloseJoinNoose BareCloseJoinOut BareCloseJoin BareCloseJoinHome bareCloseJoinEpochs)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' i : Fin w.1.n} {s s₀ t v T T₁ N J : ℕ} {H X : ℝ}

/-- **A pending target comes from a look**: after a rest at `s₀`, a robot is at its target, or the target is that of an old look at which it was not the place of the robot. -/
theorem bareCloseIn_pending (D : Duo r α c e b b' l l') (rest : tgt r α c s₀ = plc r α c s₀) (i : Fin w.1.n) (h : s₀ ≤ v) :
    tgt r α c v i = plc r α c v i ∨ ∃ x, s₀ ≤ x ∧ x < v ∧ r.Looks x i ∧ tgt r α c (x + 1) i ≠ plc r α c x i ∧ tgt r α c v i = tgt r α c (x + 1) i := by
  induction v, h using Nat.le_induction with
  | base => exact .inl (by rw [rest])
  | succ v hv ih =>
    rcases D.one v i with ⟨β, -, -, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rcases ih with h | ⟨x, x0, x1, hl, ne, h⟩
      · left; rw [e2, e1, h]; unfold partWay; refine Prod.ext ?_ ?_ <;> simp only <;> ring
      · exact .inr ⟨x, x0, by omega, hl, ne, by rw [e2, h]⟩
    · by_cases h : tgt r α c (v + 1) i = plc r α c v i
      · left; rw [h, e1]
      · exact .inr ⟨v, hv, by omega, hl, h, rfl⟩

/-- **The misreader cannot be called while all others are exactly on their rows**, two colours, even `n ≥ 8`: `l'` rests on its base with a target on the signal point of `i` under `X`, `i` is `3/4` or more above its row, and it gets a new target.
Then `i` was called before under a higher level `Z < X + 3/2`, and the nearer followers of one half, all of the last colour, cannot come from their rows for `Z` to those for `X`. -/
theorem bareCloseIn_exact (P : Past r α c b b' l l' s₀ t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (card : (palette w.1.col).card = 2) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (C : SevenLooseCut.Called r α c t i)
    (hi : i ∈ halfOf (plc r α c t) b') (Q : SevenLastHomeInDrift.Primed r α c b' l' i X t) (high : 3 / 4 ≤ gap w.1.col (plc r α c t) X i)
    (all : ∀ k, k ≠ i → Foll w.1.n (plc r α c t k).1 → gap w.1.col (plc r α c t) X k = 0) : False := by
  have D := O.duo
  have n6 : 6 ≤ w.1.n := by omega
  have tT := epochs_le hE
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have eE := epochs_fewer hE (by unfold SevenLooseReturn.outEpochs; omega : N + 2 + 1 ≤ SevenLooseReturn.outEpochs N)
  have tm := P.team D P.le le_rfl
  have tm₀ := P.team D le_rfl P.le
  obtain ⟨low, γ, p, hp, near⟩ := bareCloseIn_first tm D.even n8 (D.lead' t).1 card (SevenLastHomeStrip.homes D home home') (D.look C.2.1).2.2 C.2.2 hi high all
  have fol : ∀ {β g} {x : Fin w.1.n → ℝ × ℝ}, g ∈ halfOf x β → Foll w.1.n (x g).1 := fun h => (mem_half.1 h).1
  have colm : ∀ {β g} u, g ∈ halfOf (plc r α c s₀) β → (plc r α c u g).1 = (plc r α c s₀ g).1 := fun u hg => D.column u (inner_of tm₀ (fol hg))
  have halfs : ∀ {β g} u, s₀ ≤ u → u ≤ t → (g ∈ halfOf (plc r α c u) β ↔ g ∈ halfOf (plc r α c s₀) β) := fun u h1 h2 => by
    rw [SevenSeenService.same_half tm₀ (P.team D h1 h2), mem_half]
  have hi₀ := (halfs t P.le le_rfl).1 hi
  have rows : ∀ {β g}, g ∈ halfOf (plc r α c s₀) β → g ≠ i → (plc r α c t g).2 = X - below w.1.col g := fun hg gi => by
    have := all _ gi (fol ((halfs t P.le le_rfl).2 hg))
    unfold gap rowOf row at this; unfold below; linarith
  -- the half of `l'` in numbers
  have R := SevenLastHomeInside.raw_of (N := N) O n6 (O.rels hH).1 (O.rels hH).2 (by linarith) eE P.le P.rest P.loose P.inn P.first
  obtain ⟨ν, a, V, q, hq⟩ := SevenLooseHalves.nearest_ex tm₀ (D.cells s₀) n6 D.even (D.lead' s₀).1
  have F := R.flow V.mem V.min hq
  have sg := SevenSeenService.signal_at (col := w.1.col) (x := plc r α c t) (b := b') X i
  have num := SevenLoosePending.sigNum_eq (col := w.1.col) (b := b') (colm t hi₀)
  have T1 : tgt r α c t l' = (b' + SevenSeenService.sigA w.1.col (plc r α c t) b' i, X - sigD w.1.col (plc r α c t) b' i) := Q.2.1.trans sg
  obtain ⟨w₀, w0, w1, vw, yw, nw, zw, zt, still⟩ := bareCloseIn_home F P.le hi₀ (X := X) (by simp only [home', SevenRowGroups.offs_base D.b0', neg_zero]) Q.1
    (by simp only [T1]; rw [← num.2]; unfold inA; rw [SevenReturns.offs_end D.b0']; ring) (by simp only [T1]; rw [num.1]) (by show (plc r α c t i).2 < X; linarith)
  -- the old look of `i`
  obtain ⟨x, x0, xw, hl, hz, ez⟩ := (bareCloseIn_pending D P.rest i w0).resolve_left fun h => by
    have zw : (tgt r α c w₀ i).2 < X := zw
    have yw : (plc r α c w₀ i).2 = X := yw
    rw [h, yw] at zw; exact lt_irrefl _ zw
  have xt : x ≤ t := by omega
  have tx := P.team D x0 xt
  have hix := (halfs x x0 xt).2 hi₀
  have ho := (mem_half.1 hix).2
  have hneg := SevenLastHomeInside.call_inside O (by omega) (P.inn x x0 xt) (P.first x x0 (by omega)) (inner_of tx (fol hix)) ho hl hz
  have Be : SevenLooseHalves.Beside r α c b b' l l' x x := fun u h3 h4 => by
    obtain rfl : u = x := by omega
    exact ⟨(P.inn u x0 xt).1, hneg⟩
  obtain ⟨Z, k, hK, hs, m1, m2, -⟩ := (SevenLooseHalves.call_in D Be le_rfl le_rfl hl hix).resolve_left hz
  have hT := (D.look hl).2.2
  have mem : ∀ q ∈ halfOf (plc r α c s₀) b', SevenPoor.In e b' q := fun q hq => (SevenLooseHalves.half_at D Be le_rfl le_rfl ((halfs x x0 xt).2 hq)).2.2.1
  have nx : ∀ q ∈ halfOf (plc r α c s₀) b', far (plc r α c s₀) b' q < far (plc r α c s₀) b' i → (plc r α c x q).2 = Z - below w.1.col q := fun q hq hlt => by
    refine SevenLooseHalves.rows_of_call tx n6 D.even (D.cells x) hK hT hz (mem q hq) ?_
    have c1 := at_col D.n5 (D.cells x) (mem q hq).1
    have c2 := at_col D.n5 (D.cells x) (mem i hi₀).1
    rw [← c1, ← c2, colm x hq, colm x hi₀]; exact hlt
  obtain ⟨j, -, -, hj⟩ := SevenLooseHalves.sig_at D.n5 D.even (D.lead' x).1 (tx.onCol (fol hix)) ho (fol hix)
  obtain ⟨XZ, last⟩ := bareCloseIn_outer F hi₀ x0 xw w1.le yw vw nw still (fun q hq qi => rows hq qi) (Z := Z) hK.pos hK.le
    (by simp only [hs]; unfold SevenLastHomeInside.ptC; rw [(hj _ k Z hK.pos hK.le).2.2.1, ← colm x hi₀, (hj _ k 0 hK.pos hK.le).2.2.1])
    (by simp only [hs]; unfold SevenLastHomeInside.ptS; rw [(hj _ k Z hK.pos hK.le).2.2.2, ← colm x hi₀, (hj _ k 0 hK.pos hK.le).2.2.2]; ring)
    (fun q hq qi => hK.rest q qi (mem q hq)) nx m1
  have Z1 : Z < X + 3 / 2 := by
    have k2 : (k : ℝ) ≤ 2 := by have := hK.le; rw [card] at this; exact_mod_cast this
    have zt : (tgt r α c w₀ i).2 ≤ (plc r α c t i).2 := zt
    rw [ez] at zt
    unfold row at m2
    linarith
  have two : ∀ {g}, rk (palette w.1.col) (w.1.col g) = 2 → below w.1.col g = ((palette w.1.col).card : ℝ) + 1 / 2 := fun h => by unfold below; rw [h, card]
  have three : ∀ {β}, Base w.1.n β → 3 ≤ (halfOf (plc r α c s₀) β).card := fun hb => SevenLateSignals.half_three tm₀ D.even n8 hb
  have pick : ∀ {β} (_ : Base w.1.n β) (f g : Fin w.1.n), ∃ h ∈ halfOf (plc r α c s₀) β, h ≠ f ∧ h ≠ g := fun {β} hb f g => by
    have h1 := three hb
    have h2 := Finset.pred_card_le_card_erase (s := halfOf (plc r α c s₀) β) (a := f)
    have h3 := Finset.pred_card_le_card_erase (s := (halfOf (plc r α c s₀) β).erase f) (a := g)
    obtain ⟨h, hh⟩ := Finset.card_pos.1 (by omega : 0 < (((halfOf (plc r α c s₀) β).erase f).erase g).card)
    obtain ⟨hg, hh⟩ := Finset.mem_erase.1 hh
    obtain ⟨hf, hh⟩ := Finset.mem_erase.1 hh
    exact ⟨h, hh, hf, hg⟩
  rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- `i` is the closest one of the first colour for `l`: the whole half of `l` has the last colour
    have no : ¬ Own γ (plc r α c t i).1 := fun h => D.ne (own_unique (D.lead t).1 (D.lead' t).1 (tm.onCol (fol hi)) h (mem_half.1 hi).2)
    have ne : ∀ {g}, g ∈ halfOf (plc r α c s₀) γ → g ≠ i := fun hg h => no (by rw [← h]; exact (mem_half.1 ((halfs t P.le le_rfl).2 hg)).2)
    have top : ∀ q ∈ halfOf (plc r α c s₀) γ, below w.1.col q = ((palette w.1.col).card : ℝ) + 1 / 2 := fun q hq => by
      have hq' := (halfs t P.le le_rfl).2 hq
      exact two (near q (ne hq) (fol hq') (SevenLastBareCloseJoin.bareCloseJoin_near D.even (D.lead t).1 (tm.onCol (fol hq')) (mem_half.1 hq').2 no))
    have R' := SevenLastHomeInside.raw_of (N := N) O.symm n6 (O.symm.rels hH.symm).1 (O.symm.rels hH.symm).2 (by linarith) eE P.le P.rest P.symm.loose P.symm.inn P.symm.first
    obtain ⟨ν', a', V', q', hq'⟩ := SevenLooseHalves.nearest_ex tm₀ (D.cells s₀) n6 D.even (D.lead s₀).1
    have F' := R'.flow V'.mem V'.min hq'
    obtain ⟨g, hg, g1, g2⟩ := pick (D.lead t).1 ν' q'
    obtain ⟨m, hm, f, hf, mν, mf⟩ : ∃ m ∈ halfOf (plc r α c s₀) γ, ∃ f ∈ halfOf (plc r α c s₀) γ, m ≠ ν' ∧ far (plc r α c s₀) γ m < far (plc r α c s₀) γ f := by
      rcases lt_trichotomy (far (plc r α c s₀) γ g) (far (plc r α c s₀) γ q') with h | h | h
      · exact ⟨g, hg, q', hq'.1, g1, h⟩
      · exact absurd (F'.fan.key g hg q' hq'.1 h) g2
      · exact ⟨q', hq'.1, g, hg, hq'.2, h⟩
    refine bareCloseIn_threeTops F' hm mν hf mf top x0 xt P.le le_rfl XZ (fun q hq => ?_) (fun q hq => rows hq (ne hq)) Z1
    rcases bareCloseIn_team tx n6 D.even (D.cells x) hK hT hz (D.lead x) ((halfs x x0 xt).2 hq) (ne hq) with h | h | ⟨h1, h2, h3⟩
    · exact .inl h
    · exact .inr (.inl h)
    · refine .inr (.inr ⟨h1, h2, fun g hg lt => h3 g ((halfs x x0 xt).2 hg) (ne hg) ?_⟩)
      rw [colm x hg, colm x hq]; exact lt
  · -- it is so for `l'`: the nearer ones of its own half have the last colour
    obtain ⟨g, hg, gν, gi⟩ := pick (D.lead' t).1 ν i
    have νi : ν ≠ i := fun h => by
      have := V.min g hg gν
      rw [h] at this
      exact lt_asymm this (last g hg gi)
    have top : ∀ q ∈ halfOf (plc r α c s₀) γ, q ≠ i → below w.1.col q = ((palette w.1.col).card : ℝ) + 1 / 2 := fun q hq qi =>
      two (near q qi (fol ((halfs t P.le le_rfl).2 hq)) (by rw [colm t hq, colm t hi₀]; exact last q hq qi))
    exact bareCloseIn_twoTops F hg gν hi₀ (last g hg gi) (top ν V.mem νi) (top g hg gi) x0 xt w0 w1.le XZ (nx ν V.mem (last ν V.mem νi)) (nx g hg (last g hg gi)) (nw ν V.mem (last ν V.mem νi)) (nw g hg (last g hg gi)) yw Z1

/-! ## 4. `BareCloseJoinIn` does not occur, and what is left of `BareClose` -/

/-- **`BareCloseJoinNoose` cannot occur at the first last step of an open run**, two colours, every even `n ≥ 8`: cases (1)(a), (1)(b) and (2). -/
theorem bareCloseIn_not (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (card : (palette w.1.col).card = 2)
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') : ¬ BareCloseJoinNoose r α c b b' l l' X t := by
  rintro ⟨-, i, a, j, C, V, -, hj, up, oth, high, lev, h⟩
  have D := O.duo
  obtain ⟨s₀, P⟩ := Past.of O hH hN K st first hE
  have tm := P.team D P.le le_rfl
  have homes := SevenLastHomeStrip.homes D home home'
  have hT := (D.look C.2.1).2.2
  rcases h with ⟨rfl, Q, -, -, h⟩ | ⟨hi, -, -, -, S, -⟩
  · by_cases all : ∀ k, k ≠ i → Foll w.1.n (plc r α c t k).1 → gap w.1.col (plc r α c t) X k = 0
    · exact bareCloseIn_exact P O n8 hH hN hE card home home' C hj Q.1 high all
    push Not at all
    obtain ⟨k, ki, hk, k0⟩ := all
    rcases h with h | ⟨S, -⟩
    · exact k0 (h k ki.symm (inner_of tm hk))
    have hk' : k ∈ halfOf (plc r α c t) b := by
      refine mem_half.2 ⟨hk, (SevenLastCaseOne.half_own D _).resolve_right fun h => k0 ?_⟩
      have := oth k (mem_half.2 ⟨hk, h⟩) ki
      rwa [lev] at this
    exact bareCloseIn_hues tm D.even n8 (D.lead' t) (D.lead t) D.ne.symm homes hT C.2.2 hj V high S hk' k0
  · exact bareCloseIn_hues tm D.even n8 (D.lead t) (D.lead' t) D.ne homes hT C.2.2 hi V high S hj (by rw [← lev]; exact up.ne')

/-- **`BareIn` is over in time**, two colours. -/
theorem bareCloseIn_over (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (card : (palette w.1.col).card = 2)
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (crestEpochs J N (SevenStartEnds.size δ w.1)) t T)
    (hE' : r.EpochsBetween (1 + (1 + (1 + (N + 2)))) t T) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (h : BareIn r α c b b' l l' X t) : ∃ v ≤ T, Over r α c v := by
  by_contra hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  have E1 : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T := epochs_fewer hE (by unfold crestEpochs SevenLastHomeRest.restEpochs SevenLastHomeJoin.homeEpochs; omega)
  exact bareCloseIn_not O n8 hH hN card K st first E1 home home' ((SevenLastBareCloseJoin.bareCloseJoin_in D n8 hF hH hN hJ card K st first hE hE' home home' h).resolve_left hO).2

/-- **What is left of `BareClose`**, two colours: `BareCloseJoin` with `BareCloseJoinOut` as its only case. -/
def BareCloseInOut (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (s T₁ T : ℕ) : Prop :=
  ∃ s₀ t, t ≤ T₁ ∧ Stop r α c b b' l l' s₀ s t ∧ Astray r α c s₀ t ∧ ∃ X, Reads r α c t X ∧ (BareCloseJoinOut r α c b b' l l' X t T₁ T ∨ BareCloseJoinOut r α c b' b l' l X t T₁ T)

/-- **It is contained in `BareCloseJoin`**, with the same times. -/
theorem BareCloseInOut.join (h : BareCloseInOut r α c b b' l l' s T₁ T) : BareCloseJoin r α c b b' l l' s T₁ T := by
  obtain ⟨s₀, t, tT, S, A, X, R, h⟩ := h
  exact ⟨s₀, t, tT, S, A, h.imp (fun h => ⟨X, R, .inl h⟩) fun h => ⟨X, R, .inl h⟩⟩

/-- **`BareClose` leads in time to the end of the start, or it is `BareCloseInOut`**, two colours, even `n ≥ 8`; the epochs are those of `over_or_bareCloseJoin`. -/
theorem over_or_bareCloseInOut (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (card : (palette w.1.col).card = 2)
    (h : BareClose r α c b b' l l' s T₁) (hE : r.EpochsBetween (bareCloseJoinEpochs J N (SevenStartEnds.size δ w.1)) T₁ T) : (∃ v ≤ T, Over r α c v) ∨ BareCloseInOut r α c b b' l l' s T₁ T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  obtain ⟨s₀, t, tT, S, A, h⟩ := (SevenLastBareCloseJoin.over_or_bareCloseJoin D n8 hF hH hN hJ card h hE).resolve_left hO
  have K : RestRooted r α c b b' l l' s₀ := ⟨s₀, le_rfl, S.begins, S.rest, fun v h1 h2 => absurd h2 (not_lt.2 h1)⟩
  have st := S.root.trans S.late
  have E1 : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T :=
    epochs_fewer (epochs_earlier tT hE) (by unfold bareCloseJoinEpochs crestEpochs SevenLastHomeRest.restEpochs SevenLastHomeJoin.homeEpochs; omega)
  have home := A.home _ _ (D.lead t)
  have home' := A.home _ _ (D.lead' t)
  refine .inr ⟨s₀, t, tT, S, A, ?_⟩
  rcases h with ⟨X, R, h | h⟩ | ⟨X, R, h | h⟩
  · exact ⟨X, R, .inl h⟩
  · exact (bareCloseIn_not O n8 hH hN card K st S.first E1 home home' h.2).elim
  · exact ⟨X, R, .inr h⟩
  · exact (bareCloseIn_not O.symm n8 hH.symm hN card (SevenLastHomeInside.rooted_symm K) st S.first E1 home' home h.2).elim

end runs

end SevenLastBareCloseIn
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
