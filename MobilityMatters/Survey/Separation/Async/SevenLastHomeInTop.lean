module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeInRare

@[expose] public section

/-!
# Even teams, case B with both leaders on their base columns, the target of `l'` strictly inside: `Crest` for eight robots is the state `Perch`

Hub task 7849, after 7841 (`SevenLastHomeInRare.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH);
not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result** on case B: a smaller residual `InPerch` for `InTop`.  No case of `InTop` is shown to end, and none is shown to be impossible.

**Case B, both leaders home**: at the first last step `t` after a rest both leaders are exactly on their base columns, and the target of `l'` is off its base column, here strictly inside.  `X` is the height that the robot reads which looks at
`t` (`Reads`).  `Crest`: `l'` is at `X - 1/4` or higher, and exactly one follower of its half is above its row under the height of `l'`.  It was left for `n = 8` only, if no foreign colour is read (`SevenLastHomeInCrest.no_crest`).

## Results

At the first last step after a rest, both leaders home, the target of `l'` strictly inside, no foreign colour read, `Crest` is the state `Perch` (`perch_of_crest`):

1. **The reading is the height of `l'`**: `X` is not only at most `1/4` above it.
2. **The follower `j` above its row is the farthest one of the half of `l'`**, seen from the base of `l'`; it is at most `1/4` above its row, and its target is above this row too.
3. **The half of `l` is exactly on its rows, and none of its followers has the colour of `j`.**  With two colours it has one colour (`Perch.plain`).
4. **The other followers of the half of `l'` are on their rows**, but for at most one, at most `1/4` below; this one has the colour of `j` and is the closest one of this colour to the base of `l'`.
5. **The target of `l` is not strictly inside** (`Perch.no_highAim`).  So the state with both targets strictly inside, which `SevenLastHomeInRest.crest_both` reduced to `Crest` for both halves, does not occur if no foreign colour is read.
6. `j` has the colour of `l`, or `l` is the robot that looks.  `l` is at `X`, or on the row of the colour of `j`, or between them while `j` is exactly `1/4` above its row.  If `l` looks, the colour of `l'` is later than the one of `j`, or another follower of the half of `l'`
   has the colour of `j`.

**Together** (`over_or_inPerch`, `over_or_homePerch`), even `n ≥ 8`: over in time, or `InPerch` in place of `InTop`.

## Why

* **The view** (`perch_level`, `perch_rest`, `perch_no_service`).  Both leaders are home, so the robot that looks sees no service: `j` would be on its row.  It sees a final phase under some `Z`.  If `Z` were higher than `l'`, two followers of the half of `l'` would be below their rows; both would
  call `l'`, but only the closest one of a colour calls, and all callers have one colour.  If `Z` were lower, `l'` would have no place in a final phase, as it is above all rows.  So `Z` is the height of `l'`, and `j` calls `l`.  It is then the closest one of its colour to the base of `l`, so no
  follower of the half of `l` has this colour, and none is off its row.
* **`Z = X`**: at most three followers are off their rows under `X` (`SevenLastHomeStrip.rows_of_reads`).  If `Z` were not `X`, they would be the whole half of `l`, and `j` and the others of its half would be equally far above their rows.
* **`j` is the farthest** (`farthest`): each other follower `f` of the half has sunk since the last call of `j`, so it was called, and at a call of `f` every follower that is not `Down` is farther (`SevenLastHomeInside.Flow.call_at`).

## Status

PROVED: proved here in full.  DEFINED: a definition.

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`).  *Bounds'* are `hH : Low` (at the start no leader is
more than `H` over a robot) and `hN` (a lower bound for `N`); *Bounds* are also `hF : IsFrame` and `hJ` (a lower bound for `J`).  *Rooted* is `K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from `s` on before `t`).  *Home* is `home`,
`home'` (both leaders exactly on their base columns at `t`).  *Read* is `R : Reads r α c t X`, *Own* is `own` (not `Foreign`).  *Inside* is `inw` (the target of `l'` is strictly inside).  *Exit* is `hE` with `SevenLooseReturn.outEpochs N` epochs from `t` to `T`,
*Long* with `crestEpochs`.  *Past* is `P : Past` (`s₀ ≤ t`, all rest at `s₀`; from `s₀` to `t` `Loose` and no leader outside; no last step before `t`).  *Flow* is `F : SevenLastHomeInside.Flow` (one half in numbers from `s₀` to `t`).

*Team* is `tm`, `ho` (a team of even size on its columns).  *Lead'* is `hl'` (`l'` is the leader with the base `b'`).  *Shown* is `hc` (the view shows each follower with its own colour), *Final* is `F : InFinal` of this view under `Z`, for heights lowered by `v`.
*High(Y)* is `mj`, `up`, `oth` (`j` is a follower of the half of `l'` above its row under `Y`, no other follower of this half is).

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_or_homePerch`** | Duo, `8 ≤ n`, Bounds, Rooted, `St : LastStep` at `t`, Home, `off` (the target of a leader is off its base column), Long | PROVED: over in time, or `HomePerch` for one of the two leaders |
| **`over_or_inPerch`** | Duo, `8 ≤ n`, `hF`, Bounds', Rooted, Exit, Home, Read, `h : InTop` | PROVED: over in time, or `InPerch` |
| **`perch_of_crest`** (item 1 of the task, in part) | Open, `8 ≤ n`, Bounds', Rooted, Exit, Home, Read, Own, Inside, `h : Crest` | PROVED: `Perch` for some `j` |
| **`crest_past`** | Past, Open, `8 ≤ n`, Bounds', Exit, `home'` (`l'` home), Inside, `near` (the half of `l'` at most `1/4` from its rows under `X`), `top` (`l'` at `X - 1/4` or higher), `hj`, `up`, `oth` (`j` is the one follower of the half above its row) | PROVED: `j` is the farthest one, its target is above its row |
| `Perch.no_highAim` | `h : Perch` | PROVED, one state |
| `Perch.plain` | `h : Perch`, `two` (exactly two colours) | PROVED, one state |
| `HomePerch.top` | `h : HomePerch` | PROVED: `HomeTop` holds |
| **`farthest`** | Flow; `j`, `f` in the half, `j` is not the nearest one, `f ≠ j`; `s₀ ≤ u ≤ t`; `yu`, `pend` (`j` at the height of the leader at `u`, with a lower target); `rows` (all others on their rows under this height) | PROVED: numbers |
| **`perch_level`** | Team, `8 ≤ n`, Lead', `home'`, Shown, `hK` (all colours shown are present), Final, High(height of `l'`), `high` (`Z + v` is less than `3/2` above `l'`) | PROVED, one view: `l'` is at `Z + v` |
| **`perch_rest`** | Team, `hl` (`l` leads at `b`), Lead', `ne`, `two` (no other leaders), Shown, Final, `lev` (`l'` is at `Z + v`), High(`Z + v`) | PROVED, one view |
| `perch_no_service` | `tm`, `home` (all leaders home), Lead', `hc` (followers beside `i` are shown with their colours), `hK`, `F : InService` of the view, `mj`, `up`, `near`, `top`, `hk`, `ki`, `k0` (a follower beside `i` is exactly on its row under `X`) | PROVED, one view: impossible |
| `calls_of`, `off_shown` | Shown, Final, `hk`, `h` (a follower off its row); `off_shown`: `hc` for one robot | PROVED, one view |
| `Perch`, `InPerch`, `HomePerch` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.

**By hand only, not in Lean**: `Perch` seems to be reached from rest for `n = 8`.  As in `SevenLastManyRoot.root_reached`, `l'` calls the two nearer followers of its half for a wrong rank, in a dive and in a level way outwards, and then calls `j` truly under a height `B`.  All three
sink, and at one moment they are at the height `X = B - sin (θ - θ') / (3 cos θ')`, or on their rows under it, where `θ`, `θ'` are the signal angles of `j` and of the follower next to it; `l'` goes home to the height `X`, and leaves for `j`.  Then `j` lands `B - X` above its row, and this can be
less than `1/4`.  So no attempt was made to show that `Perch` is impossible.  No such run is given, and that the other half can take part at the same time was not checked in every detail.

**Not covered here.**

* **What follows `InPerch`**, and which of its cases occur at a first last step.  In full they are, all with the fields of `InTop`:
  * *no foreign colour, `n = 8`, `Perch`*.  Not shown to end, nor to be impossible, and no run with it is given.  Nothing is said of the old targets of the followers beside `j`: they may be far below their rows;
  * *a foreign colour is read* (`Foreign`), and `Kept`, with `n = 8`, or `Flat`, or this colour read in the half of `l'` (`ForeignIn`).  Items (2) and (3) of the task: not treated, nothing is new here.
* **The target of `l'` outside** (`OutRest`): not treated, and kept in `HomePerch` as it is.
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

namespace SevenLastHomeInTop

/-! ## 1. One half in numbers: the follower that is still high is the farthest one -/

section numbers

open SevenLastHomeInside (Cal Flow)

variable {N : ℕ} {H I : Finset (Fin N)} {A d ρ κ : Fin N → ℝ} {rnk : Fin N → ℕ} {M : ℕ} {C S : Fin N → ℕ → ℝ} {ν f j : Fin N} {y z : ℕ → Fin N → ℝ} {P v P' v' : ℕ → ℝ} {s₀ t : ℕ}

/-- **A pending follower `j`, not the nearest one, at the height of the leader at `u`, while all others of the half are on their rows, is the farthest one of the half.**  Another one, `f`, has sunk since the last call of `j`, so it was called; and at a call of `f` every
follower that is not `Down` is farther (`Flow.call_at`). -/
theorem farthest (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (hj : j ∈ H) (jν : j ≠ ν) (hf : f ∈ H) (fj : f ≠ j) {u : ℕ} (h0 : s₀ ≤ u) (h1 : u ≤ t) (yu : y u j = v u) (pend : z u j < y u j)
    (rows : ∀ q ∈ H, q ≠ j → y u q = v u - ρ q) : κ f < κ j := by
  by_cases fν : f = ν
  · rw [fν]; exact F.min j hj jν
  by_contra hc
  obtain ⟨x, x1, x2, ⟨X, k, k1, k2, e1, e2, oth, near, le, -⟩, -⟩ := F.last hj h0 h1 pend
  have nd : ∀ w, s₀ ≤ w → w ≤ u → ¬ SevenLastHomeInside.Down y v v' j w := fun w a b h => by linarith [(F.down_on hj a b h h1).1]
  have low : ∀ g ∈ H, κ g < κ j → SevenLastHomeInside.Down y v v' g x := fun g hg h => (F.at_call hj jν x1 (by omega) k1 k2 e1 e2 near).2.2 g hg (near g hg h)
  have hX := F.sunk hj h1 nd yu x1 x2 k1 k2 e1 e2 le low
  rw [yu] at hX
  have rf := (F.sg.nums hf).2.2.2
  have yfu := rows f hf fj
  have yfx : v u - ρ f < y x f := by rcases oth f hf fj with h | h <;> linarith
  have nocall : ∀ w, s₀ ≤ w → w < u → ¬ Cal H ρ κ M C S f (y w) (P w) (v w) (z (w + 1) f) := by
    rintro w w1 w2 ⟨X', k', c1, c2, c3, c4, c5, c6, -, -⟩
    exact hc (F.call_at hj hf fν fj w1 (by omega) (nd w w1 w2.le) c1 c2 c3 c4 c5 c6).2
  have a1 := (F.still hf le_rfl h0 (F.root.2 f hf) h1 fun w a b => (F.foll w a (by omega) f hf).resolve_right (nocall w a b)).1
  have a2 := (F.still hf le_rfl x1 (F.root.2 f hf) (by omega) fun w a b => (F.foll w a (by omega) f hf).resolve_right (nocall w a (by omega))).1
  linarith

end numbers

/-! ## 2. One final view while `l'` is on its base column -/

section view

open SevenLastBadInside (Shown)
open SevenSeenService (halfOf mem_half)
open SevenLooseHalt (inner_of)
open SevenLastHomeWide (Mem)
open SevenLastHomeInside (closer)

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col c : Fin n → Fin m} {e : Fin n ≃ Fin n} {b b' v Z : ℝ} {l l' j k : Fin n}

/-- The height above the row, for a robot that is shown with its own colour. -/
theorem off_shown (hc : c k = col k) : off (palette col) Z (((x k).1, (x k).2 - v), c k) = gap col x (Z + v) k := by
  rw [hc]; unfold off gap rowOf row; ring

/-- **Who is off its row in a final view** calls a leader that is shown with its colour, is the closest one of this colour, and all others off their rows have this colour. -/
theorem calls_of (hc : ∀ f, Foll n (x f).1 → c f = col f) (F : InFinal n (palette col) (Shown x c v) Z) (hk : Foll n (x k).1) (h : gap col x (Z + v) k ≠ 0) :
    |gap col x (Z + v) k| ≤ 1 / 4 ∧ (∀ g, Foll n (x g).1 → gap col x (Z + v) g ≠ 0 → col g = col k) ∧
      (∃ β p, Leads x β p ∧ c p = col k ∧ (∀ g, Foll n (x g).1 → col g = col k → |(x k).1 - β| ≤ |(x g).1 - β|) ∧ Towards x β k (gap col x (Z + v) k)) ∧
      InTurn n (palette col) (Shown x c v) Z (((x k).1, (x k).2 - v), c k) := by
  obtain ⟨h1, h2⟩ := F.1 _ (Shown.mem k) hk
  rw [off_shown (hc k hk)] at h1 h2
  obtain ⟨one, ⟨β, q, hq, hw, hcq, hb, hcl, hs⟩, turn⟩ := h2 h
  obtain ⟨p, rfl⟩ := Shown.ex hq
  rw [off_shown (hc k hk)] at hs
  refine ⟨h1, fun g hg hne => ?_, ⟨β, p, ⟨hb, hw⟩, hcq.trans (hc k hk), fun g hg hgc => ?_, hs⟩, turn⟩
  · have := one _ (Shown.mem g) hg (by rw [off_shown (hc g hg)]; exact hne)
    simpa only [hc g hg, hc k hk] using this
  · exact hcl _ (Shown.mem g) hg (by simp only [hc g hg, hc k hk, hgc])

/-- **What the final view shows.**  `l'` is on its base column, `j` is a follower of its half above its row under the height of `l'`, all others of this half are not above theirs, and the view is that of a final phase under `Z + v`, not much higher than `l'`.  Then this
height is that of `l'`. -/
theorem perch_level (tm : Team x col e) (ho : ¬ Odd n) (n8 : 8 ≤ n) (hl' : Leads x b' l') (home' : (x l').1 = b') (hc : ∀ f, Foll n (x f).1 → c f = col f) (hK : ∀ f, c f ∈ palette col)
    (F : InFinal n (palette col) (Shown x c v) Z) (mj : Mem x b' j) (up : 0 < gap col x (x l').2 j) (oth : ∀ f, Mem x b' f → f ≠ j → gap col x (x l').2 f ≤ 0) (high : Z + v - 3 / 2 < (x l').2) : (x l').2 = Z + v := by
  have sh : ∀ k, gap col x (Z + v) k = gap col x (x l').2 k + ((x l').2 - (Z + v)) := fun k => by unfold gap rowOf row; ring
  refine le_antisymm ?_ (not_lt.1 fun lt => ?_)
  · rcases F.2 b' hl'.1 _ (Shown.mem l') hl'.2 with ⟨-, -, h⟩ | h | ⟨-, -, h, -⟩ | ⟨h, -⟩
    · have h1 : (x l').2 - v = Z - ((rk (palette col) (c l') : ℝ) + 1 / 2) := h
      have h2 : (1 : ℝ) ≤ rk (palette col) (c l') := by exact_mod_cast rk_pos (hK l')
      linarith
    · have h1 : (x l').2 - v = Z := congrArg Prod.snd h
      linarith
    · have h1 : (x l').2 - v ≤ Z := h
      linarith
    · have h1 : (x j).2 - v = Z - ((rk (palette col) (c j) : ℝ) + 1 / 2) := h _ (Shown.mem j) mj.1.foll
      rw [hc j mj.1.foll] at h1
      unfold gap rowOf row at up
      linarith
  · -- two followers of this half would be below their rows, and both call `l'`
    obtain ⟨f, f', ff, fj, fj', ⟨h1, h2⟩, h1', h2'⟩ := SevenLastBadInside.others_of tm ho n8 hl'.1 j
    have low : ∀ {f}, Foll n (x f).1 → Own b' (x f).1 → f ≠ j → gap col x (Z + v) f < 0 := fun {f} a1 a2 a3 => by
      rw [sh]; linarith [oth f ⟨inner_of tm a1, a2⟩ a3]
    have cl : ∀ {f}, Foll n (x f).1 → Own b' (x f).1 → f ≠ j → ∀ g, Foll n (x g).1 → col g = col f → |(x f).1 - b'| ≤ |(x g).1 - b'| := fun {f} a1 a2 a3 => by
      obtain ⟨-, -, ⟨β, p, hp, -, hcl, ht⟩, -⟩ := calls_of hc F a1 (low a1 a2 a3).ne
      rcases ht with ⟨-, ht⟩ | ⟨ht, -⟩
      · obtain rfl : β = b' := own_unique hp.1 hl'.1 (tm.onCol a1) ht a2
        exact hcl
      · exact absurd ht (low a1 a2 a3).not_gt
    have hcol := (calls_of hc F h1 (low h1 h2 fj).ne).2.1 f' h1' (low h1' h2' fj').ne
    exact ff (SevenHaltSix.only_one tm ho hl'.1 h1 h1' (cl h1 h2 fj f' h1' hcol) (cl h1' h2' fj' f h1 hcol.symm))

/-- **The rest of what it shows**, with this height: the half of `l` is on its rows and has no follower of the colour of `j`; in the half of `l'` a follower off its row beside `j` is below it, has the colour of `j` and is the closest one; `l` is on this height, or on the
row of the colour of `j`, or between them while `j` is `1/4` above its row; and `l'` is shown with a later colour than `j`, or a follower of the colour of `j` is closer. -/
theorem perch_rest (tm : Team x col e) (ho : ¬ Odd n) (hl : Leads x b l) (hl' : Leads x b' l') (ne : b ≠ b') (two : ∀ β p, Leads x β p → (β = b ∧ p = l) ∨ (β = b' ∧ p = l')) (hc : ∀ f, Foll n (x f).1 → c f = col f)
    (F : InFinal n (palette col) (Shown x c v) Z) (mj : Mem x b' j) (lev : (x l').2 = Z + v) (up : 0 < gap col x (Z + v) j) (oth : ∀ f, Mem x b' f → f ≠ j → gap col x (Z + v) f ≤ 0) :
    gap col x (Z + v) j ≤ 1 / 4 ∧ c l = col j ∧ (∀ k, Mem x b k → gap col x (Z + v) k = 0 ∧ col k ≠ col j) ∧
      (∀ f, Mem x b' f → f ≠ j → gap col x (Z + v) f ≠ 0 → -(1 / 4) ≤ gap col x (Z + v) f ∧ col f = col j ∧ ∀ g, Mem x b' g → col g = col j → |(x f).1 - b'| ≤ |(x g).1 - b'|) ∧
      ((x l).2 = Z + v ∨ (x l).2 = rowOf col (Z + v) j ∨ (gap col x (Z + v) j = 1 / 4 ∧ rowOf col (Z + v) j ≤ (x l).2 ∧ (x l).2 ≤ Z + v)) ∧
      (col j < c l' ∨ ∃ f, Mem x b' f ∧ f ≠ j ∧ col f = col j ∧ |(x f).1 - b'| < |(x j).1 - b'|) := by
  obtain ⟨small, one, ⟨β, p, hp, hcp, hcl, ht⟩, turn⟩ := calls_of hc F mj.1.foll up.ne'
  have nb : ¬ Own β (x j).1 := by
    rcases ht with ⟨h, -⟩ | ⟨-, h⟩
    · exact absurd h up.not_gt
    · exact h
  obtain ⟨rfl, rfl⟩ : β = b ∧ p = l := (two β p hp).resolve_right fun h => nb (h.1 ▸ mj.2)
  have half : ∀ k, Mem x β k → gap col x (Z + v) k = 0 ∧ col k ≠ col j := fun k mk => by
    have hk : col k ≠ col j := fun h => closer tm ho hl'.1 hp.1 ne.symm mj mk (hcl k mk.1.foll h)
    exact ⟨by_contra fun h => hk (one k mk.1.foll h), hk⟩
  have eq : ∀ k, Foll n (x k).1 → (((x k).1, (x k).2 - v), c k).1.2 = (x k).2 - v := fun _ _ => rfl
  refine ⟨(abs_le.1 small).2, hcp, half, fun f mf fj h => ?_, ?_, ?_⟩
  · obtain ⟨s1, -, ⟨β', p', hp', -, hcl', ht'⟩, -⟩ := calls_of hc F mf.1.foll h
    have hf := one f mf.1.foll h
    refine ⟨(abs_le.1 s1).1, hf, fun g mg hg => ?_⟩
    have : β' = b' := by
      rcases ht' with ⟨-, h'⟩ | ⟨h', -⟩
      · exact own_unique hp'.1 hl'.1 (tm.onCol mf.1.foll) h' mf.2
      · exact absurd h' (not_lt.2 (oth f mf fj))
    rw [← this]; exact hcl' g mg.1.foll (hg.trans hf.symm)
  · have rj : rowOf col (Z + v) j = Z + v - ((rk (palette col) (col j) : ℝ) + 1 / 2) := rfl
    rcases F.2 β hp.1 _ (Shown.mem p) hp.2 with ⟨-, -, h⟩ | h | ⟨-, h1, h2, q, hq, hqf, -, hC, hoff⟩ | ⟨h, -⟩
    · have h1 : (x p).2 - v = Z - ((rk (palette col) (c p) : ℝ) + 1 / 2) := h
      rw [hcp] at h1
      exact .inr (.inl (by rw [rj]; linarith))
    · have h1 : (x p).2 - v = Z := congrArg Prod.snd h
      exact .inl (by linarith)
    · obtain ⟨k, rfl⟩ := Shown.ex hq
      have hk : Foll n (x k).1 := hqf
      rw [off_shown (hc k hk)] at hoff
      have hs := hC.2.2
      rw [off_shown (hc k hk)] at hs
      have k0 : gap col x (Z + v) k ≠ 0 := fun h => by rw [h] at hoff; norm_num at hoff
      have nk : ¬ Own β (x k).1 := fun h => k0 (half k ⟨inner_of tm hk, h⟩).1
      have ok : Own b' (x k).1 := (SevenLastHomeFew.own_or (SevenLastHomeWide.bases ho hp.1 hl'.1 ne) _).resolve_left nk
      have pos : 0 < gap col x (Z + v) k := by
        rcases hs with ⟨-, h⟩ | ⟨h, -⟩
        · exact absurd h nk
        · exact h
      have kj : k = j := by_contra fun h => absurd pos (not_lt.2 (oth k ⟨inner_of tm hk, ok⟩ h))
      subst kj
      rw [abs_of_pos pos] at hoff
      have h3 : Z - ((rk (palette col) (c p) : ℝ) + 1 / 2) ≤ (x p).2 - v := h1
      have h4 : (x p).2 - v ≤ Z := h2
      rw [hcp] at h3
      exact .inr (.inr ⟨hoff, by rw [rj]; linarith, by linarith⟩)
    · have h1 : (x j).2 - v = Z - ((rk (palette col) (c j) : ℝ) + 1 / 2) := h _ (Shown.mem j) mj.1.foll
      rw [hc j mj.1.foll] at h1
      unfold gap rowOf row at up
      linarith
  · obtain ⟨t1, t2, -⟩ := turn b' hl'.1 _ (Shown.mem l') hl'.2
    have np : ¬ Placed n (palette col) (Shown x c v) b' Z (((x l').1, (x l').2 - v), c l') := fun ⟨_, _, h⟩ => by
      have h1 : (x l').2 - v = Z - ((rk (palette col) (c l') : ℝ) + 1 / 2) := h
      have h2 : (0 : ℝ) ≤ rk (palette col) (c l') := Nat.cast_nonneg _
      linarith
    have hcj := hc j mj.1.foll
    rcases lt_trichotomy (c l') (col j) with h | h | h
    · exact absurd (t2 (by simpa only [hcj] using h)) np
    · refine .inr (by_contra fun no => np (t1 (by rw [off_shown hcj]; exact up) mj.2 (by simpa only [hcj] using h) fun q hq hqf hqc => ?_))
      obtain ⟨g, rfl⟩ := Shown.ex hq
      have hg : Foll n (x g).1 := hqf
      have hgc : col g = col j := by simpa only [hc g hg, hcj] using hqc
      show |(x j).1 - b'| ≤ |(x g).1 - b'|
      by_contra h'
      have og : Own b' (x g).1 := (SevenLastHomeFew.own_or (SevenLastHomeWide.bases ho hp.1 hl'.1 ne) _).resolve_left fun h => (half g ⟨inner_of tm hg, h⟩).2 hgc
      exact no ⟨g, ⟨inner_of tm hg, og⟩, fun h => h' (by rw [h]), hgc, not_le.1 h'⟩
    · exact .inl h

/-- **No service is seen** while both leaders are on their base columns and `j` is above its row under the height of `l'`, if the followers beside `i` are shown with their colours, all are within `1/4` of their rows under `X`, `l'` is at `X - 1/4` or higher, and a
follower `k` beside `i` is exactly on its row under `X`. -/
theorem perch_no_service {X : ℝ} {i : Fin n} (tm : Team x col e) (home : ∀ β p, Leads x β p → (x p).1 = β) (hl' : Leads x b' l') (hc : ∀ f, f ≠ i → Foll n (x f).1 → c f = col f) (hK : ∀ f, c f ∈ palette col)
    (F : InService n (palette col) (Shown x c v) Z) (mj : Mem x b' j) (up : 0 < gap col x (x l').2 j) (near : ∀ f, Inner n (x f).1 → |gap col x X f| ≤ 1 / 4) (top : X - 1 / 4 ≤ (x l').2)
    (hk : Foll n (x k).1) (ki : k ≠ i) (k0 : gap col x X k = 0) : False := by
  have rp : ∀ a ∈ palette col, (1 : ℝ) ≤ rk (palette col) a := fun a ha => by exact_mod_cast rk_pos ha
  have off1 : ∀ β g Ξ, Base n β → Foll n (x g).1 → Own β (x g).1 → (sigOf n (palette col) β Ξ (((x g).1, (x g).2 - v), c g)).1 ≠ β := fun β g Ξ hb h1 h2 =>
    SevenMixed.sig_off hb (tm.onCol h1) h2 h1 (rk_pos (hK g)) (rk_le _ _)
  have lev : (x l').2 = Z + v := by
    rcases F.2.2 b' hl'.1 _ (Shown.mem l') hl'.2 with h | ⟨q, hq, hqf, hqo, ⟨s, -, -, h1, h2⟩, -⟩
    · have h1 : (x l').2 - v = Z := congrArg Prod.snd h
      linarith
    · obtain ⟨g, rfl⟩ := Shown.ex hq
      have h3 : (x l').1 - b' = s * ((sigOf n (palette col) b' Z (((x g).1, (x g).2 - v), c g)).1 - b') := h1
      rw [home b' l' hl', sub_self] at h3
      have s0 : s = 0 := (mul_eq_zero.1 h3.symm).resolve_right (sub_ne_zero.2 (off1 b' g Z hl'.1 hqf hqo))
      have h4 : (x l').2 - v - Z = s * ((sigOf n (palette col) b' Z (((x g).1, (x g).2 - v), c g)).2 - Z) := h2
      rw [s0, zero_mul] at h4
      linarith
  have row_of : ∀ g, Foll n (x g).1 → (x g).2 = Z + v - ((rk (palette col) (c g) : ℝ) + 1 / 2) := fun g hg => by
    have h1 := (abs_le.1 (near g (inner_of tm hg))).2
    have h2 := rp _ (mem_palette col g)
    unfold gap rowOf row at h1
    rcases F.2.1 _ (Shown.mem g) hg with (h | h) | ⟨β, hb, ho, -, q, hq, hw, h⟩
    · have h3 : (x g).2 - v = Z := h
      linarith
    · have h3 : (x g).2 - v = Z - ((rk (palette col) (c g) : ℝ) + 1 / 2) := h
      linarith
    · obtain ⟨p, rfl⟩ := Shown.ex hq
      have h3 : ((x p).1, (x p).2 - v) = sigOf n (palette col) β Z (((x g).1, (x g).2 - v), c g) := h
      exact absurd ((congrArg Prod.fst h3).symm.trans (home β p ⟨hb, hw⟩)) (off1 β g Z hb hg ho)
  have eX : X = Z + v := by
    have h1 := row_of k hk
    rw [hc k ki hk] at h1
    unfold gap rowOf row at k0
    linarith
  have cj : c j = col j := by
    have h1 := row_of j mj.1.foll
    obtain ⟨h2, h3⟩ := abs_le.1 (near j mj.1)
    unfold gap rowOf row at h2 h3
    exact SevenLastFalls.rk_close (hK j) (mem_palette col j) (abs_lt.2 ⟨by linarith, by linarith⟩)
  have h1 := row_of j mj.1.foll
  rw [cj] at h1
  unfold gap rowOf row at up
  linarith

end view

/-! ## 3. `Crest` at the first last step -/

section time

open SevenSpan (plc tgt)
open SevenMixed (Duo)
open SevenSeenService (halfOf mem_half below far)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of)
open SevenLooseInner (LastStep)
open SevenLastOutsideOld (RestRooted)
open SevenRowGroups (offs_base)
open SevenLastHomeWide (Mem Mixed)
open SevenLastHomeStrip (Reads)
open SevenLastHomeJoin (Foreign HighAim)
open SevenLastHomeRest (OutRest Crest Flat)
open SevenLastHomeInRest (ForeignIn Kept Past)
open SevenLastHomeInLess (crestEpochs)
open SevenLastHomeInRare (InTop HomeTop)
open SevenLastFalls (Views)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' j : Fin w.1.n} {s s₀ t T N J : ℕ} {H X : ℝ}

/-- **The follower that is still high**, at the first last step after a rest, the target of `l'` strictly inside: it is the farthest one of its half, and its target is above its row under the height of `l'` too.  Every even `n ≥ 8`. -/
theorem crest_past (P : Past r α c b b' l l' s₀ t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (home' : (plc r α c t l').1 = b') (inw : offs b' (tgt r α c t l').1 < 0)
    (near : ∀ g ∈ halfOf (plc r α c t) b', |gap w.1.col (plc r α c t) X g| ≤ 1 / 4) (top : X - 1 / 4 ≤ (plc r α c t l').2) (hj : j ∈ halfOf (plc r α c t) b')
    (up : 0 < gap w.1.col (plc r α c t) (plc r α c t l').2 j) (oth : ∀ f ∈ halfOf (plc r α c t) b', f ≠ j → gap w.1.col (plc r α c t) (plc r α c t l').2 f ≤ 0) :
    (∀ f ∈ halfOf (plc r α c t) b', f ≠ j → far (plc r α c t) b' f < far (plc r α c t) b' j) ∧ 0 < gap w.1.col (tgt r α c t) (plc r α c t l').2 j := by
  have D := O.duo
  have n6 : 6 ≤ w.1.n := by omega
  obtain ⟨hB0, hR⟩ := O.rels hH
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have R := SevenLastHomeInside.raw_of (N := N) O n6 hB0 hR (by linarith) (epochs_fewer hE (by unfold SevenLooseReturn.outEpochs; omega)) P.le P.rest P.loose P.inn P.first
  have tm₀ := P.team D le_rfl P.le
  have tmt := P.team D P.le le_rfl
  have hh : halfOf (plc r α c t) b' = halfOf (plc r α c s₀) b' := by
    ext g; rw [SevenSeenService.same_half tm₀ tmt, mem_half]
  obtain ⟨ν, a, V, q, hq⟩ := SevenLooseHalves.nearest_ex tm₀ (D.cells s₀) n6 D.even (D.lead' s₀).1
  have F := R.flow V.mem V.min hq
  obtain ⟨u, u1, u2, u3, Sv⟩ := P.look D n6 home' inw
  have tmu := P.team D u1 u2.le
  have h4 := SevenLateSignals.half_three tm₀ D.even n8 (D.lead' s₀).1
  have hfar : ∀ g ∈ halfOf (plc r α c s₀) b', far (plc r α c t) b' g = far (plc r α c s₀) b' g := fun g hg => by
    unfold far; rw [tm₀.same_abs tmt (mem_half.1 hg).1]
  rw [hh] at hj oth near ⊢
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (plc r α c t l').2 := ⟨_, rfl⟩
  rw [← hY] at top up oth Sv ⊢
  have gp : ∀ (Z : ℝ) g, gap w.1.col (plc r α c t) Z g = (plc r α c t g).2 - (Z - below w.1.col g) := fun Z g => rfl
  simp only [gp] at up oth near
  have vu : (plc r α c u l').2 = Y := by rw [u3 u le_rfl u2.le, ← hY]
  have P0 : ∀ x, u ≤ x → x ≤ t → -offs b' (plc r α c x l').1 = 0 := fun x h h' => by rw [u3 x h h', home', offs_base D.b0', neg_zero]
  have low : ∀ g ∈ halfOf (plc r α c s₀) b', 3 / 2 ≤ below w.1.col g := fun g hg => (F.sg.nums hg).2.2.2
  -- at the last look of `l'` each follower of its half was at `Y` or on its row
  have at_u : ∀ g ∈ halfOf (plc r α c s₀) b', (plc r α c u g).2 = Y ∨ (plc r α c u g).2 = Y - below w.1.col g := fun g hg => by
    obtain ⟨m1, m2⟩ := (SevenSeenService.same_half tm₀ tmu).1 hg
    rcases (Sv.foll g m1).2 with ⟨-, h⟩ | ⟨-, -, -, β, p, hp, ho, h, -⟩
    · exact h
    · exfalso
      obtain rfl : β = b' := own_unique hp.1 (D.lead' u).1 (tmu.onCol m1) ho m2
      obtain rfl := SevenSpan.lead_one D.n5 (D.cells u) hp (D.lead' u)
      exact SevenMixed.sig_off hp.1 (tmu.onCol m1) ho m1 (rk_pos (mem_palette w.1.col g)) (rk_le _ _) ((congrArg Prod.fst h).symm.trans (by rw [u3 u le_rfl u2.le]; exact home'))
  -- from then on nobody of the half is called
  have nocall : ∀ g ∈ halfOf (plc r α c s₀) b', ∀ x, u ≤ x → x < t → (tgt r α c (x + 1) g).2 = (tgt r α c x g).2 := fun g hg x h2 h3 =>
    (F.foll x (by omega) h3 g hg).resolve_right fun ⟨_, k, q1, q2, q3, _⟩ => by
      have h5 := (F.sg.pos g hg k q1 q2).1
      have h6 := P0 x h2 h3.le
      linarith
  have rest : ∀ g ∈ halfOf (plc r α c s₀) b', (tgt r α c u g).2 = (plc r α c u g).2 → (plc r α c t g).2 = (plc r α c u g).2 := fun g hg h =>
    (F.still hg u1 u2.le h le_rfl (nocall g hg)).1
  have fall : ∀ g ∈ halfOf (plc r α c s₀) b', (plc r α c t g).2 ≤ (plc r α c u g).2 := fun g hg => F.anti hg u1 u2.le le_rfl
  have sink : ∀ g ∈ halfOf (plc r α c s₀) b', (tgt r α c u g).2 ≤ (plc r α c u g).2 := fun g hg => F.sink u u1 u2.le g hg
  have yj : (plc r α c u j).2 = Y := (at_u j hj).resolve_right fun h => by linarith [fall j hj]
  have pend : (tgt r α c u j).2 < (plc r α c u j).2 := lt_of_le_of_ne (sink j hj) fun h => by
    have h2 := rest j hj h
    linarith [(abs_le.1 (near j hj)).2, low j hj]
  have rows : ∀ f ∈ halfOf (plc r α c s₀) b', f ≠ j → (plc r α c u f).2 = Y - below w.1.col f := fun f hf fj => (at_u f hf).resolve_left fun h => by
    rcases lt_trichotomy (far (plc r α c s₀) b' f) (far (plc r α c s₀) b' j) with h2 | h2 | h2
    · have h3 : (plc r α c u f).2 < (plc r α c u l').2 := F.nearer hj u1 u2.le pend hf h2
      linarith
    · exact fj (F.fan.key f hf j hj h2)
    · have pf : (tgt r α c u f).2 < (plc r α c u f).2 := lt_of_le_of_ne (sink f hf) fun h' => by
        have h3 := rest f hf h'
        linarith [oth f hf fj, low f hf]
      have h3 : (plc r α c u j).2 < (plc r α c u l').2 := F.nearer hf u1 u2.le pf hj h2
      linarith
  have rows' : ∀ f ∈ halfOf (plc r α c s₀) b', f ≠ j → (plc r α c u f).2 = (plc r α c u l').2 - below w.1.col f := fun f hf fj => by rw [vu]; exact rows f hf fj
  have zj : (tgt r α c t j).2 = (tgt r α c u j).2 := F.same hj u1 u2.le le_rfl fun x h2 h3 ⟨_, k, q1, q2, q3, _⟩ => by
    have h5 := (F.sg.pos j hj k q1 q2).1
    have h6 := P0 x h2 h3.le
    linarith
  -- `j` is not the nearest one: it would land `1` or more above its row
  have jν : j ≠ ν := fun h => by
    subst h
    have h2 : (plc r α c u l').2 - below w.1.col j + 1 ≤ (tgt r α c u j).2 := F.near_lands u1 u2.le (P0 u le_rfl u2.le) (yj.trans vu.symm) pend hq.1 hq.2 (rows' q hq.1 hq.2)
    have h4 : (tgt r α c t j).2 ≤ (plc r α c t j).2 := F.sink t P.le le_rfl j hj
    linarith [(abs_le.1 (near j hj)).2]
  have h5 := Finset.pred_card_le_card_erase (s := halfOf (plc r α c s₀) b') (a := ν)
  have h6 := Finset.pred_card_le_card_erase (s := (halfOf (plc r α c s₀) b').erase ν) (a := j)
  obtain ⟨f, hf⟩ := Finset.card_pos.1 (by omega : 0 < (((halfOf (plc r α c s₀) b').erase ν).erase j).card)
  obtain ⟨fj, hf⟩ := Finset.mem_erase.1 hf
  obtain ⟨fν, hf⟩ := Finset.mem_erase.1 hf
  refine ⟨fun g hg gj => ?_, ?_⟩
  · rw [hfar g hg, hfar j hj]
    exact farthest F hj jν hg gj u1 u2.le (yj.trans vu.symm) pend rows'
  · have h7 : (plc r α c u l').2 - below w.1.col j < (tgt r α c u j).2 := F.far_lands hj jν hf fν fj u1 u2.le (yj.trans vu.symm) pend rows'
    show 0 < (tgt r α c t j).2 - (Y - below w.1.col j)
    linarith

/-- **The state `Perch`**, both leaders home, the target of `l'` strictly inside.  The reading `X` is the height of `l'` (`level`).  One follower `j` of the half of `l'`, the farthest one, is above its row by at most `1/4`, with its target (`up`, `last`).  The other followers
of this half are on their rows, but for at most one, below its row by at most `1/4`: it has the colour of `j` and is the closest one of this colour (`mates`).  The half of `l` is on its rows and has no follower of the colour of `j` (`rows`).  `j` has the colour of `l`, or `l`
is the robot that looks (`hue`).  `l` is at `X`, or on the row of the colour of `j`, or between them while `j` is exactly `1/4` above its row (`lead`); its target is not strictly inside (`aim`).  If `l` looks, the colour of `l'` is later than the one of `j`, or another follower of
the half of `l'` has the colour of `j` (`turn`). -/
structure Perch (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' j : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop where
  mem : j ∈ halfOf (plc r α c t) b'
  level : (plc r α c t l').2 = X
  up : 0 < gap w.1.col (tgt r α c t) X j ∧ gap w.1.col (tgt r α c t) X j ≤ gap w.1.col (plc r α c t) X j ∧ gap w.1.col (plc r α c t) X j ≤ 1 / 4
  last : ∀ f ∈ halfOf (plc r α c t) b', f ≠ j → far (plc r α c t) b' f < far (plc r α c t) b' j
  mates : ∀ f ∈ halfOf (plc r α c t) b', f ≠ j → gap w.1.col (plc r α c t) X f = 0 ∨ ((-(1 / 4) ≤ gap w.1.col (plc r α c t) X f ∧ gap w.1.col (plc r α c t) X f < 0) ∧ w.1.col f = w.1.col j ∧
    ∀ g ∈ halfOf (plc r α c t) b', w.1.col g = w.1.col j → far (plc r α c t) b' f ≤ far (plc r α c t) b' g)
  rows : ∀ k ∈ halfOf (plc r α c t) b, gap w.1.col (plc r α c t) X k = 0 ∧ w.1.col k ≠ w.1.col j
  hue : w.1.col l = w.1.col j ∨ r.Looks t l
  lead : (plc r α c t l).2 = X ∨ (plc r α c t l).2 = rowOf w.1.col X j ∨ (gap w.1.col (plc r α c t) X j = 1 / 4 ∧ rowOf w.1.col X j ≤ (plc r α c t l).2 ∧ (plc r α c t l).2 ≤ X)
  aim : 0 ≤ offs b (tgt r α c t l).1
  turn : r.Looks t l → w.1.col j < w.1.col l' ∨ ∃ f ∈ halfOf (plc r α c t) b', f ≠ j ∧ w.1.col f = w.1.col j

/-- **`Crest` at a first last step is `Perch`**, if no foreign colour is read: every even `n ≥ 8` (for `n ≥ 10` there is none, `SevenLastHomeInCrest.no_crest`). -/
theorem perch_of_crest (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) (own : ¬ Foreign r α c X t) (inw : offs b' (tgt r α c t l').1 < 0) (h : Crest r α c b' l' X t) :
    ∃ j, Perch r α c b b' l l' j X t := by
  have D := O.duo
  obtain ⟨s₀, P⟩ := Past.of O hH hN K st first hE
  have tm := P.team D P.le le_rfl
  have hm := SevenLastHomeStrip.homes D home home'
  have near : ∀ j, Inner w.1.n (plc r α c t j).1 → |gap w.1.col (plc r α c t) X j| ≤ 1 / 4 :=
    (SevenLastHomeStrip.near_of_reads D home home' R).resolve_right fun ⟨i, a, h1, h2, h3, h4, _⟩ => own ⟨i, a, h1, h2, h3, h4⟩
  have mem : ∀ {β g}, g ∈ halfOf (plc r α c t) β ↔ Mem (plc r α c t) β g := fun {β g} => ⟨fun h => ⟨inner_of tm (mem_half.1 h).1, (mem_half.1 h).2⟩, fun h => mem_half.2 ⟨h.1.foll, h.2⟩⟩
  obtain ⟨top, j, hj, up, oth⟩ := h
  have mj := mem.1 hj
  obtain ⟨hlast, land⟩ := crest_past P O n8 hH hN hE home' inw (fun g hg => near g (mem.1 hg).1) top hj up oth
  have oth' : ∀ f, Mem (plc r α c t) b' f → f ≠ j → gap w.1.col (plc r α c t) (plc r α c t l').2 f ≤ 0 := fun f hf => oth f (mem.2 hf)
  -- `l'` does not look
  have nl : ¬ r.Looks t l' := fun hl => by
    rw [(D.look hl).1, home', offs_base D.b0'] at inw; exact lt_irrefl _ inw
  -- three followers of each half
  have h3 := SevenLateSignals.half_three tm D.even n8 (D.lead t).1
  obtain ⟨E, hEc, hEr⟩ := SevenLastHomeStrip.rows_of_reads D home home' R
  have disj : ∀ {g}, Mem (plc r α c t) b g → ¬ Mem (plc r α c t) b' g := fun {g} h1 h2 => D.ne (own_unique (D.lead t).1 (D.lead' t).1 (tm.onCol h1.1.foll) h1.2 h2.2)
  have exact_beside : ∀ i, ∃ k, k ≠ i ∧ Inner w.1.n (plc r α c t k).1 ∧ gap w.1.col (plc r α c t) X k = 0 := fun i => by
    by_contra no
    push Not at no
    have h3' := SevenLateSignals.half_three tm D.even n8 (D.lead' t).1
    have sub : halfOf (plc r α c t) b ∪ halfOf (plc r α c t) b' ⊆ insert i E := fun k hk => by
      have ik : Inner w.1.n (plc r α c t k).1 := by
        rcases Finset.mem_union.1 hk with hk | hk
        exacts [(mem.1 hk).1, (mem.1 hk).1]
      by_contra hn
      obtain ⟨n1, n2⟩ := not_or.1 fun h => hn (Finset.mem_insert.2 h)
      exact no k n1 ik (hEr k n2 ik).1
    have h5 := Finset.card_le_card sub
    rw [Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun g h1 h2 => disj (mem.1 h1) (mem.1 h2))] at h5
    have := Finset.card_insert_le i E
    omega
  -- the view of the robot that looks is a final one, all followers shown with their colours
  obtain ⟨κ, v, Z, hκ, hK, F, close, true'⟩ : ∃ (κ : Fin w.1.n → Fin w.1.m) (v Z : ℝ), (∀ f, Foll w.1.n (plc r α c t f).1 → κ f = w.1.col f) ∧ (∀ f, κ f ∈ palette w.1.col) ∧
      InFinal w.1.n (palette w.1.col) (SevenLastBadInside.Shown (plc r α c t) κ v) Z ∧ |X - (Z + v)| ≤ 1 / 4 ∧ ((∃ i a, SevenLooseCut.Called r α c t i ∧ Views w.1.col (plc r α c t) i a X) ∨ (r.Looks t l ∧ κ l' = w.1.col l')) := by
    rcases R with ⟨i, a, hc, V⟩ | ⟨β, p, a, hp, hl, ha, hI⟩
    · obtain ⟨hi, hl, hne⟩ := hc
      have hW : ¬ ∃ H, SevenOver.WaitX (plc r α c t) H := fun ⟨H, h, _⟩ => by
        have := (h b l (D.lead t)).1
        rw [home, offs_base D.b0] at this; norm_num at this
      have hX : ¬ ∃ H, SevenOver.HomeX (plc r α c t) H := fun ⟨H, _, _, β, p, hp, h⟩ => h (hm β p hp)
      obtain ⟨κ, hK, hκ, Z, hF⟩ := (SevenLastBadInside.gate tm hW hX hi.foll (D.look hl).2.2).resolve_left hne
      obtain ⟨k, ki, ik, k0⟩ := exact_beside i
      have F := hF.resolve_left fun hS => perch_no_service tm hm (D.lead' t) hκ hK hS mj up near top ik.foll ki k0
      have kk : |gap w.1.col (plc r α c t) (Z + (plc r α c t i).2) k| ≤ 1 / 4 := by
        have := (F.1 _ (SevenLastBadInside.Shown.mem k) ik.foll).1
        rwa [off_shown (hκ k ki ik.foll)] at this
      have close : |X - (Z + (plc r α c t i).2)| ≤ 1 / 4 := by
        have h5 : gap w.1.col (plc r α c t) (Z + (plc r α c t i).2) k = X - (Z + (plc r α c t i).2) := by
          unfold gap rowOf row at k0 ⊢; linarith
        rwa [h5] at kk
      have κi : κ i = w.1.col i := by
        have h5 : |(plc r α c t i).2 - (plc r α c t i).2 - (Z - ((rk (palette w.1.col) (κ i) : ℝ) + 1 / 2))| ≤ 1 / 4 := (F.1 _ (SevenLastBadInside.Shown.mem i) hi.foll).1
        obtain ⟨a1, a2⟩ := abs_le.1 h5
        obtain ⟨a3, a4⟩ := abs_le.1 (near i hi)
        obtain ⟨a5, a6⟩ := abs_le.1 close
        unfold gap rowOf row at a3 a4
        exact SevenLastFalls.rk_close (hK i) (mem_palette w.1.col i) (abs_lt.2 ⟨by linarith, by linarith⟩)
      refine ⟨κ, _, Z, fun f hf => ?_, hK, F, close, .inl ⟨i, a, ⟨hi, hl, hne⟩, V⟩⟩
      by_cases fi : f = i
      · rw [fi]; exact κi
      · exact hκ f fi hf
    · obtain ⟨rfl, rfl⟩ : β = b ∧ p = l := (D.third hp).resolve_right fun h => nl (h.2 ▸ hl)
      refine ⟨fun f => if f = p then a else w.1.col f, 0, X, fun f hf => ite_eq_right (SevenLooseHalt.ne_of tm hf hp), fun f => ?_, ?_, by norm_num, .inr ⟨hl, ite_eq_right fun h => ?_⟩⟩
      · dsimp only
        split_ifs
        exacts [ha, mem_palette _ _]
      · rw [SevenLastHomeOld.shown_seen]; exact hI
      · exact D.ne (tm.lead_base (D.lead t) (h ▸ D.lead' t))
  have lev := perch_level tm D.even n8 (D.lead' t) home' hκ hK F mj up oth' (by linarith [(abs_le.1 close).1])
  obtain ⟨v1, -, v3, v4, v5, v6⟩ := perch_rest tm D.even (D.lead t) (D.lead' t) D.ne (fun β p hp => D.third hp) hκ F mj lev (by rw [← lev]; exact up) (by rw [← lev]; exact oth')
  have eX : X = Z + v := by
    by_contra hne'
    have sub : halfOf (plc r α c t) b ⊆ E := fun k hk => by_contra fun hn => hne' (by
      have h5 := (hEr k hn (mem.1 hk).1).1
      have h6 := (v3 k (mem.1 hk)).1
      unfold gap rowOf row at h5 h6; linarith)
    have hs := Finset.eq_of_subset_of_card_le sub (by omega)
    have out : ∀ {f}, Mem (plc r α c t) b' f → f ∉ E := fun {f} hf hn => disj (mem.1 (hs ▸ hn)) hf
    obtain ⟨f, _, _, fj, _, ⟨f1, f2⟩, _⟩ := SevenLastBadInside.others_of tm D.even n8 (D.lead' t).1 j
    have mf : Mem (plc r α c t) b' f := ⟨inner_of tm f1, f2⟩
    have h5 := (hEr j (out mj) mj.1).1
    have h6 := (hEr f (out mf) mf.1).1
    have h7 := oth' f mf fj
    unfold gap rowOf row at h5 h6 h7 up
    linarith
  rw [← eX] at lev v1 v3 v4 v5
  rw [lev] at land up
  -- a follower that looks reads the true colours, and `j` calls `l`; if `l` looks, it sees the true colour of `l'`
  have true : (w.1.col l = w.1.col j ∧ ¬ r.Looks t l) ∨ (r.Looks t l ∧ κ l' = w.1.col l') := by
    refine true'.imp (fun ⟨i, a, ⟨hi, hl, _⟩, V⟩ => ⟨?_, fun h => ?_⟩) id
    · have key : ∀ {β p}, Leads (plc r α c t) β p → Towards (plc r α c t) β j (gap w.1.col (plc r α c t) X j) → p = l := fun {β p} hp ht => by
        rcases ht with ⟨h, -⟩ | ⟨-, h⟩
        · exact absurd h up.not_gt
        · rcases D.third hp with ⟨-, h'⟩ | ⟨h', -⟩
          · exact h'
          · exact absurd (h' ▸ mj.2) h
      by_cases ji : j = i
      · subst ji
        have ea : a = w.1.col j := by
          obtain ⟨a1, a2⟩ := abs_le.1 V.own.1
          obtain ⟨a3, a4⟩ := abs_le.1 (near j hi)
          unfold row at a1 a2
          unfold gap rowOf row at a3 a4
          exact SevenLastFalls.rk_close V.mem (mem_palette w.1.col j) (abs_lt.2 ⟨by linarith, by linarith⟩)
        subst ea
        obtain ⟨β, p, hp, hcp, ht, -⟩ := V.own.2 up.ne'
        rw [← key hp ht]; exact hcp
      · obtain ⟨β, p, hp, hcp, ht, -⟩ := (V.others j ji mj.1.foll).2 up.ne'
        rw [← key hp ht]; exact hcp
    · have := SevenNoSink.looks_same h hl
      subst this
      exact hi b (D.lead t).1 (D.lead t).2
  have sinks := (SevenLastHomeJoin.at_step O (by omega) hH hN K st first (epochs_fewer hE (by unfold SevenLooseReturn.outEpochs; omega))).1 j mj.1
  refine ⟨j, hj, lev, ⟨land, by unfold gap; linarith, v1⟩, hlast, fun f hf fj => ?_, fun k hk => v3 k (mem.1 hk), true.imp And.left And.left, v5, not_lt.1 fun h => ?_, fun hl => ?_⟩
  · by_cases h0 : gap w.1.col (plc r α c t) X f = 0
    · exact .inl h0
    · obtain ⟨a1, a2, a3⟩ := v4 f (mem.1 hf) fj h0
      have a4 := oth f hf fj
      rw [lev] at a4
      exact .inr ⟨⟨a1, lt_of_le_of_ne a4 h0⟩, a2, fun g hg => a3 g (mem.1 hg)⟩
  · -- with the target of `l` strictly inside a follower of its half would be above its row
    obtain ⟨-, -, k, hk, k1, -⟩ := SevenLastHomeInRest.crest_both O n8 hH hN K st first hE home home' h inw near
    rw [P.level D (by omega) home home' h inw, lev, (v3 k (mem.1 hk)).1] at k1
    exact lt_irrefl _ k1
  · have hc := (true.resolve_left fun h => h.2 hl).2
    rcases v6 with h | ⟨f, mf, fj, hf, -⟩
    · exact .inl (hc ▸ h)
    · exact .inr ⟨f, mem.2 mf, fj, hf⟩

/-! ## 4. The smaller residual -/

/-- **What is left with the target of `l'` strictly inside**: a foreign colour is read, as in `InTop`; or none is read, `n = 8`, and the state is `Perch`. -/
structure InPerch (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop where
  old : InTop r α c b b' l l' X t
  why : (Foreign r α c X t ∧ Kept r α c b b' l l' X t ∧ (w.1.n = 8 ∨ (∃ a, Flat r α c b' l' a t) ∨ ForeignIn r α c b' X t)) ∨ (¬ Foreign r α c X t ∧ w.1.n = 8 ∧ ∃ j, Perch r α c b b' l l' j X t)

/-- With `Perch` the half of `l` is on its rows, so `l` is not `HighAim`, and no follower of its half would call `l`. -/
theorem Perch.no_highAim (h : Perch r α c b b' l l' j X t) : ¬ HighAim r α c b l X t := fun k => absurd k.1 (not_lt.2 h.aim)

/-- **With two colours the half of `l` has one colour** in `Perch`. -/
theorem Perch.plain (h : Perch r α c b b' l l' j X t) (two : (palette w.1.col).card = 2) : ¬ Mixed (plc r α c t) w.1.col b := fun ⟨k, k', hk, hk', ne⟩ => by
  have h1 := (h.rows k (mem_half.2 ⟨hk.1.foll, hk.2⟩)).2
  have h2 := (h.rows k' (mem_half.2 ⟨hk'.1.foll, hk'.2⟩)).2
  have h3 : ({w.1.col k, w.1.col k', w.1.col j} : Finset (Fin w.1.m)) ⊆ palette w.1.col := fun a ha => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> exact mem_palette _ _
  have h4 := Finset.card_le_card h3
  rw [Finset.card_eq_three.2 ⟨_, _, _, ne, h1, h2, rfl⟩] at h4
  omega

/-- `InTop` at the first last step: over in time or `InPerch`. -/
theorem over_or_inPerch (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) (h : InTop r α c b b' l l' X t) :
    (∃ v ≤ T, Over r α c v) ∨ InPerch r α c b b' l l' X t := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  refine .inr ⟨h, h.why.imp id fun ⟨own, h8, hC⟩ => ⟨own, h8, ?_⟩⟩
  exact perch_of_crest O n8 hH hN K st first hE home home' R own h.old.old.old.old.old.old.old.inw hC

/-- **The residual of this file**, for the leader `l'` whose target is off its base column. -/
def HomePerch (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (OutRest r α c b b' l l' X t ∨ InPerch r α c b b' l l' X t)

/-- It is part of `HomeTop`. -/
theorem HomePerch.top (h : HomePerch r α c b b' l l' t) : HomeTop r α c b b' l l' t := by
  obtain ⟨X, R, h | h⟩ := h
  exacts [⟨X, R, .inl h⟩, ⟨X, R, .inr h.old⟩]

/-- **Case B with both leaders home, the residual with `InPerch` for `InTop`.** -/
theorem over_or_homePerch (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (crestEpochs J N (SevenStartEnds.size δ w.1)) t T) : (∃ v ≤ T, Over r α c v) ∨ HomePerch r α c b b' l l' t ∨ HomePerch r α c b' b l' l t := by
  have K' := SevenLastHomeInside.rooted_symm K
  have E1 : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T := epochs_fewer hE (by unfold crestEpochs SevenLastHomeRest.restEpochs SevenLastHomeJoin.homeEpochs; omega)
  rcases SevenLastHomeInRare.over_or_homeTop D n8 hF hH hN hJ K st first St home home' off hE with h | ⟨X, R, h | h⟩ | ⟨X, R, h | h⟩
  · exact .inl h
  · exact .inr (.inl ⟨X, R, .inl h⟩)
  · exact (over_or_inPerch D n8 hF hH hN K st first E1 home home' R h).imp id fun h => .inl ⟨X, R, .inr h⟩
  · exact .inr (.inr ⟨X, R, .inl h⟩)
  · exact (over_or_inPerch D.symm n8 hF hH.symm hN K' st first E1 home' home R h).imp id fun h => .inr ⟨X, R, .inr h⟩

end time

end SevenLastHomeInTop

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
