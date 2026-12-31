module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeStrip

@[expose] public section

/-!
# Even teams, a last step with both leaders on their base columns, case B: far old targets occur, and `Calm` is reached

Hub task 7797, after 7784 (`SevenLastHomeStrip.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous
scheduler (ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result**: item (2) of the task is answered for `n = 8` in full, and for `Margin.near` for every even
`n ≥ 8`; item (3) is answered for `Calm`; item (1), the strip of the least depth, is not treated here (`SevenLastHomeStrip.over_of_strip`, task 7806).

**Case B, both leaders home**: at the first last step `t` after a rest both leaders are exactly on their base columns, and the target of one of them is off its base column.  A follower is *free* if it is the closest one of the colour
of no leader.  In all runs here the target of one leader is outside, the robot that looks at `t` reads the height `0`, and all followers are exactly on their rows under it.

## Results

1. **Item (2), eight robots** (`far_eight`): in case B **all four** free followers can have old targets, each `1` below its row.  So `Margin.near` for targets and `Margin.old` both fail in case B, for every set `U` of at most `n - 7`
   robots, and `Margin` fails for all its parameters.  This is what `SevenLastHomeStrip.targets_far` shows for case C.
2. **Item (2), every even `n ≥ 8`, so also `n = 10`** (`far_all`): in case B a free follower can have an old target `1` below its row.  So `Margin.near` for targets fails, and with it `Margin` and `Calm` (`tgts`).  Only one follower is far
   in this run: it does not refute `Margin.old`, as that one may be put into `U`.
3. **Item (3), every even `n ≥ 8`** (`calm_run`): `Calm` is reached at the first last step after a rest, in case B, beside each follower, with `U = ∅` and `d = 0`.  `SevenLastHomeStrip.over_of_rest` then ends this start
   (`calm_ends`), so its hypotheses are not empty.

No run that is never over was found, so the revision is not refuted here.

## The runs

* **`far_eight`** is the run of `SevenLastManyRoot.half_one` and `half_two`, with the colours `1 0 0 1 1 0 0 1`, and one more look.  The right half is served first, and followers `6` and `5` are called for a wrong rank.  When the left leader
  is strictly inside at a point on no ray, the right leader, at rest on its base, looks: its view is bad, so it goes level outwards (`d23`, from `look_out`).  It gets its target outside and does not move until `t`.  The left
  half goes on as before, with followers `1` and `2` called wrongly.
* **`far_all`**: colours `0 1 0 1 …`.  At the start the left leader is at `(-half n, 0)`, the right one at the signal point that shows the second row to `f₁ = n - 2`, whose row is the first; `f₁` is at `0`, all others are on their rows.
  `f₁` obeys and stops on its row, its target one lower.  Both leaders look in this bad view (`blind_wrong`): the left one gets its target outside, the right one goes level outwards and is stopped on the true ray of `f₂ = n - 3`.
  There its view is good, and it goes home (`far_home`).  Then follower `2` calls the left leader: the last step.
* **`calm_run`**: the same colours, all followers on their rows, the right leader at `(half n, 0)`, the left one a quarter inside on its own row.  It is too low for a good view (`blind_apart`), goes level outwards, and is on its base
  column when `n - 3` calls the right leader.

## Status

*Even* is `n8 : 8 ≤ n` and `hodd : ¬ Odd n`.  *Run* is a run `r : Run … δ x₀ h₀` of a team from robots at rest at the places `x₀` in a frame; the theorems on runs give it.  *Cells* is `hc : Cells x`, each robot in its cell.

| Statement | Hypotheses | Status |
|---|---|---|
| **`far_eight`** | `0 < δ ≤ 1/50`; eight robots, colours `hue`, start `first` of `SevenLastManyRoot` | PROVED: a run is given |
| **`far_all`** | Even; colours `alt`, start `far0`; `0 < δ ≤ δ₀` for some `δ₀ > 0` that depends on `n` | PROVED: a run is given |
| `far_state` | as `far_all`; it adds the places `farP` and the targets `farT` at `t` (task 7806) | PROVED: a run is given |
| **`calm_run`** | Even; `0 < δ`; colours `alt`, start `calm0` | PROVED: a run is given |
| **`calm_ends`** | as `calm_run` | PROVED, over time, with `over_of_rest`; no bound on the time is stated |
| `look_out` | `5 ≤ n`, `¬ Odd n`, Cells, `hl` (a leader), `near` (all leaders near their bases), `h0` (it is not outside), `ins` (some leader strictly inside), `low` (a follower more than `3/4` lower), `blind` (its view is not sound) | PROVED, one look |
| `call_last` | `tm : Team`, `hodd`, Cells, `rows` (followers on their rows under `0`), `homes` (each leader at `(β, 0)` or at its base on its row), `less` (leaders of smaller colours on their rows), `hg` (a follower), `hl`, `h0`, `same` (a leader at `(b, 0)` of its colour), `own`, `near` (it is in that half, and the closest of its colour), `gate` | PROVED, one look |
| `gate_rows` | Even, Cells, `hg`, `rows`, `homes` (as before; on its row only with a follower of its colour), `hQ` (the view) | PROVED, one view |
| `blind_apart` | `hb` (`b ≠ 0`), `hl`, `neg` (a leader strictly inside), `hl'`, `far` (another leader more than `2/3` higher), `hV` (the view) | PROVED, one view |
| `blind_wrong` | Even, `tm : Team`, Cells, `hR` (the right leader at the wrong signal point), `h2` (`f₂` at `-5/2`), `hj` (a leader looks), `hV` | PROVED, one view |
| `Stage.open`, `Stage.no_last` | `S : Stage` at a time (at two times), `hl` (there is a leader), `hr` (a look moves nobody and is made by a robot at rest) | PROVED, one state |
| `Via.zero`, `Via.move`, `Via.look`, `Via.last_look` | `Stage` at the start; `a : Via`, and the move or the look with its destination, cell and stop, and `Stage` after it (not for `last_look`) | PROVED, runs are given |
| `Via.reach` | `hodd`, `6 ≤ n`, two colours, `0 < δ`, `a : Via`, `hg`, `hy` (a follower at rest), `hd`, `hcd`, `hne` (its look gives a new target), `home` (leaders on their base columns), `h1`, `h1'`, `h3` (the two leaders) | PROVED: a run is given |
| `goto_ex`, `goto_of`, `read_rows`, `views_rows`, `lead_top`, `foll_inner`, `foul_out`, `foul_place`, `duo_at`, `low_ex` | one state or view, with the hypotheses that the statement names | PROVED |
| `stage_now`, `stage_out`, `stage_last`, `foul_two`, `d23`, `via_comes`, `Via8.*`, `half_two_out`, `lateO_*`, `late_free`, `far_run` | eight robots, states of the run | PROVED |
| `alt_*`, `row2_*`, `up_*`, `cells2`, `leads2`, `lead2`, `offs2`, `team2`, `end_cases`, `col_*`, `wide_*`, `ends_*`, `calm_*`, `onRows_*`, `far_*`, `sig_r`, `heights`, `stage_in`, `fol_f`, `in_f`, `alt_f`, `near_far`, `far0_cells` | Even (or less), places and numbers | PROVED |
| `Goto`, `Stage`, `Via`, `Via8`, `Out`, `lateO`, `alt`, `row2`, `Ends2`, `endl`, `endr`, `onRows`, `calm0`, `calm1`, `calmT`, `callR`, `f₁`, `f₂`, `C₁`, `S₁`, `C₂`, `S₂`, `T₁`, `h₀`, `h₁`, `h₂`, `wrong`, `ray`, `far0`, `farP`, `farT` | | DEFINED |

All of this is proof.  The runs were found by hand; no simulation and no search was run for this file.

**Not covered here.**

* **Item (1), the strip of the least depth**, in full: all free followers beside `U` have old targets, and a target of `l'` on its base column is between `F - ε` and `F`, or a point of its way strictly inside between `M - ε` and `M`, or
  `l'` between `X - 7/12 - ε` and `X - 7/12`.  `far_eight` shows that all free followers can have old targets in case B.  But they are `1` deep there, not less than `1/4`, and the leader with its target outside is at the height read.  So it
  is not shown that the strip occurs.  That a run is over there, if some follower has the colour of `l`, is `SevenLastHomeStrip.over_of_strip` (task 7806).
* **`Margin.old` in case B for even `n ≥ 10`**: `far_all` has one far follower.  For `n = 10` four are needed.
* **What becomes of the starts of `far_eight` and `far_all` after `t`**: not shown here; `SevenLastHomeFar.lean` (tasks 7801 and 7806) shows that they are over in time.  `SevenLastManyAfter.root_ends` is on the run with both targets at home.
* **`far_all` for `δ > δ₀`**, and the size of `δ₀`.
* **`Least` with `ε > 0`**: only `Calm` is reached here, with `d = 0`, so without any old target of a follower.
* **Other colours**: each run has one choice of colours, with two colours.
* **A follower that looks and takes a foreign colour for its own** at a first last step.
* From tasks 7780 and 7784, unchanged: no follower with the colour of `l` while `g` is in the half of `l` (`hue`); the target of `l` strictly inside (`aim`); `l'` at `X - 7/12` or more, or with a way that is not `Gone`; all followers of
  the half of `l` of one colour (`mix`), and, with `F` above the lowest row, a leader whose colour no follower has; a time `t` that is not the first last step after a rest.
* **Case A2.1**, **case C**, `n = 6`, and odd teams.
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

namespace SevenLastHomeLeast

open Settle (Cells)
open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX homeAt_iff waitAt_iff view_pts)
open SevenMixed (Turn Snd Duo)
open SevenRowGroups (ne_zero offs_base half_pos Fol colOf Shows fol_iff at_col on_col shows_lead foll_far sig_point)
open SevenRowsNear (foll_of shown sig_right)
open SevenPoor (In in_right in_left view_half desc_sig called_step)
open SevenNotRich (points framed_points team)
open SevenLooseInner (LastStep)
open SevenLooseRun (Run Norm vis Ext init look_ext move_ext fair_run even_run part_one)
open SevenLastFalls (Views)
open SevenLastManyRoot (Post)
open SevenLastHomeStrip (Free Reads Calm)

/-! ## 1. Runs made of single looks and moves, any even team -/

section general

variable {n m : ℕ} {col : Fin n → Fin m} {x y yl : Fin n → ℝ × ℝ} {b b' : ℝ} {l l' g i : Fin n}

/-- The destination of a look of `i` at the places `x` is `d`. -/
def Goto (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (i : Fin n) (d : ℝ × ℝ) : Prop :=
  ∀ Q s, Sight (lower (x i).2 x) col i Q → GridStep 1 n (palette col) Q (x i).1 s → (s.1, s.2 + (x i).2) = d

/-- **A leader in a bad view goes level outwards**: it is on its base column or strictly inside, some leader is strictly inside, and a follower is more than `3/4` below it. -/
theorem look_out (hn : 5 ≤ n) (hodd : ¬ Odd n) (hc : Cells x (Equiv.refl _)) (hl : Leads x b l) (near : ∀ β p, Leads x β p → Near (x p).1 β) (h0 : offs b (x l).1 ≤ 0)
    (ins : ∃ β p, Leads x β p ∧ offs β (x p).1 < 0) (low : ∃ j, Fol (Equiv.refl _) j ∧ (x j).2 + 3 / 4 < (x l).2)
    (blind : ∀ (v : ℝ) (W : GridView m), Shows col x l v W → ¬ Sound n (palette col) W) : Goto col x l (b + Real.sign b / 2, (x l).2) := fun Q s hQ hs => by
  have hv := view_pts hQ
  have hb := ne_zero hn hodd hl.1
  obtain ⟨j, hj, hlow⟩ := low
  have jl : j ≠ l := fun e => (fol_iff hn hc).1 hj b hl.1 (e ▸ hl.2)
  rcases hs with ⟨⟨H, h⟩, -⟩ | ⟨-, ⟨-, h, hW, -⟩ | ⟨-, ⟨h', -⟩ | ⟨-, b₁, hb₁, hw₁, hs⟩⟩⟩
  · obtain ⟨β, p, hp, hneg⟩ := ins
    have := (((homeAt_iff hv).1 h).2.1 _ _ hp).1.1
    linarith
  · have := (((waitAt_iff hv).1 hW).1 _ _ hl).1
    linarith
  · exact absurd hl.2 (h' _ hl.1)
  obtain rfl := wide_unique hn hb₁ hl.1 hw₁ hl.2
  rcases hs with ⟨⟨k, -, hS⟩, -⟩ | ⟨-, w, ⟨-, hw⟩, hB⟩
  · exact absurd hS (blind _ _ (shows_lead hQ k))
  have hT : tidy n Q = Q := tidy_eq fun q hq b' hb' hw => by
    obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
    exact near b' j ⟨hb', hw⟩
  rw [hT] at hw
  have hw : w ≤ (x j).2 - (x l).2 := hw _ (hQ.mem jl) (foll_of hn hc hj)
  have κ0 : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
  unfold BreakAt at hB
  rcases hB with ⟨h25, -⟩ | ⟨-, ⟨h2, -⟩ | ⟨-, ⟨-, rfl⟩ | ⟨h2, -⟩⟩⟩
  · linarith
  · linarith
  · unfold outward
    rw [ite_eq_right hb]
    exact Prod.ext rfl (zero_add _)
  · exact absurd ⟨by linarith, by linarith⟩ h2

/-- **A state of an open run without a last step.**  No leader is outside; a leader on its base column has its target there exactly at its place, or off the base column; some leader is strictly inside, or all are on their base columns
and the targets of the followers are `yl`; and at some mixture of places and targets the places are not sound. -/
structure Stage (col : Fin n → Fin m) (yl : Fin n → ℝ × ℝ) (q : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ)) : Prop where
  cells : Cells q.1 (Equiv.refl _)
  inn : ∀ β p, Leads q.1 β p → offs β (q.1 p).1 ≤ 0
  quiet : ∀ β p, Leads q.1 β p → (q.1 p).1 = β → q.2 p = q.1 p ∨ (q.2 p).1 ≠ β
  some : (∃ β p, Leads q.1 β p ∧ offs β (q.1 p).1 < 0) ∨ (∀ β p, Leads q.1 β p → (q.1 p).1 = β) ∧ ∀ f, Fol (Equiv.refl _) f → q.2 f = yl f
  foul : ∃ (s : Fin n → ℝ) (j : Fin n), (∀ i, 0 ≤ s i ∧ s i ≤ 1) ∧ ∀ S : GridView m, Shows col (fun i => partWay (q.1 i) (q.2 i) (s i)) j 0 S → ¬ Sound n (palette col) S

theorem foul_out (hn : 5 ≤ n) (hodd : ¬ Odd n) (hl : Leads y b l) (h : 0 < offs b (y l).1) :
    ∃ (s : Fin n → ℝ) (j : Fin n), (∀ i, 0 ≤ s i ∧ s i ≤ 1) ∧ ∀ S : GridView m, Shows col (fun i => partWay (x i) (y i) (s i)) j 0 S → ¬ Sound n (palette col) S := by
  refine ⟨fun _ => 1, l, fun _ => ⟨zero_le_one, le_rfl⟩, fun S hV hS => ?_⟩
  obtain ⟨a, ha, -⟩ := hV.all l
  have ha : (((partWay (x l) (y l) 1).1, (partWay (x l) (y l) 1).2 - 0), a) ∈ S := ha
  rw [part_one] at ha
  refine (hS.1 b hl.1 _ ha hl.2).2 ?_
  unfold offs at h
  unfold Outside
  rw [ite_eq_right (ne_zero hn hodd hl.1)] at h ⊢
  exact h

theorem foul_place {j : Fin n} (h : ∀ S : GridView m, Shows col x j 0 S → ¬ Sound n (palette col) S) :
    ∃ (s : Fin n → ℝ) (j : Fin n), (∀ i, 0 ≤ s i ∧ s i ≤ 1) ∧ ∀ S : GridView m, Shows col (fun i => partWay (x i) (y i) (s i)) j 0 S → ¬ Sound n (palette col) S :=
  ⟨fun _ => 0, j, fun _ => ⟨le_rfl, zero_le_one⟩, fun S hV => h S (by
    rwa [show (fun i => partWay (x i) (y i) 0) = x from funext fun i => SevenLastManyRoot.part_zero (x i) (y i)] at hV)⟩

variable {hn : 5 ≤ n} {ht : ∀ i, ∃ j, j ≠ i ∧ col j = col i} {x₀ : Fin n → ℝ × ℝ} {h₀ : Cells x₀ (Equiv.refl _)} {δ : ℝ} {r : Run hn ht δ x₀ h₀} {t : ℕ}

theorem Stage.open (S : Stage col yl (plc r 1 0 t, tgt r 1 0 t)) (hl : ∃ β p, Leads (plc r 1 0 t) β p) : ¬ Over r 1 0 t := by
  rintro (hC | hS | hH)
  · obtain ⟨s, j, hs, hB⟩ := S.foul
    refine hB _ ?_ (hC.2 s hs)
    have e : ∀ j : Fin n, (((plc r 1 0 t j).1 + s j * ((tgt r 1 0 t j).1 - (plc r 1 0 t j).1), (plc r 1 0 t j).2 + s j * ((tgt r 1 0 t j).2 - (plc r 1 0 t j).2)) : ℝ × ℝ) =
        ((partWay (plc r 1 0 t j) (tgt r 1 0 t j) (s j)).1, (partWay (plc r 1 0 t j) (tgt r 1 0 t j) (s j)).2 - 0) := fun j => by rw [sub_zero]; rfl
    refine ⟨fun q hq => ?_, fun j => ?_⟩
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
      exact ⟨j, e j, fun _ _ => rfl⟩
    · exact ⟨col j, Finset.mem_image.2 ⟨j, Finset.mem_univ j, Prod.ext (e j) rfl⟩, fun _ _ => rfl⟩
  · obtain ⟨β, p, hp⟩ := hl
    have h : offs β (plc r 1 0 t p).1 = 2 / 5 := (hS _ p hp).1.1
    have := S.inn β p hp
    simp only at this
    linarith
  · obtain ⟨H, hA, -, -⟩ := hH
    have hA := (homeAt_iff (x := plc r 1 0 t) (v := 0) (S := Finset.univ.image (plc r 1 0 t)) (fun p => by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, sub_zero]
      exact ⟨fun ⟨j, h⟩ => ⟨j, h.symm⟩, fun ⟨j, h⟩ => ⟨j, h.symm⟩⟩)).1 hA
    rcases S.some with ⟨β, p, hp, h⟩ | ⟨h, -⟩
    · exact absurd (hA.2.1 _ _ hp).1.1 (not_le.2 h)
    · obtain ⟨b, l, hl, hne⟩ := hA.2.2
      exact hne (h b l hl)

theorem Stage.no_last (hr : ∀ i, r.Looks t i → plc r 1 0 (t + 1) = plc r 1 0 t ∧ tgt r 1 0 t i = plc r 1 0 t i) (S : Stage col yl (plc r 1 0 t, tgt r 1 0 t))
    (S' : Stage col yl (plc r 1 0 (t + 1), tgt r 1 0 (t + 1))) : ¬ LastStep r 1 0 t := by
  have key : (∀ β p, Leads (plc r 1 0 t) β p → (plc r 1 0 t p).1 = β) → ∀ q : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ), Stage col yl q → q.1 = plc r 1 0 t →
      ∀ f, Fol (Equiv.refl _) f → q.2 f = yl f := fun home q Sq e => by
    refine (Sq.some.resolve_left ?_).2
    rintro ⟨β, p, hp, h⟩
    rw [e] at hp h
    rw [home β p hp, offs_base (ne_zero hn (fun ho => ?_) hp.1)] at h
    · exact lt_irrefl _ h
    · exact absurd h (not_lt.2 (by
        have : β = 0 := by have := hp.1; unfold Base at this; rwa [ite_eq_left ho] at this
        rw [this]; unfold offs; rw [ite_eq_left rfl]; exact abs_nonneg _))
  rintro (⟨g, ⟨hg, hl, hne⟩, hall⟩ | ⟨β, p, hp, hb, hl, -, hne, ht⟩)
  · obtain ⟨a1, a2⟩ := hr g hl
    have fg : Fol (Equiv.refl _) g := (fol_iff hn S.cells).2 hg
    exact hne (((key hall _ S' a1 g fg).trans (key hall _ S rfl g fg).symm).trans a2)
  · obtain ⟨a1, -⟩ := hr p hl
    have q := S'.quiet β p (by simp only; rw [a1]; exact hp) (by simp only; rw [a1]; exact hb)
    simp only at q
    rw [a1] at q
    exact q.elim hne fun h => h ht

/-- Some run from the start comes to the places `x` with the targets `y`, through states of `Stage`. -/
def Via (hn : 5 ≤ n) (ht : ∀ i, ∃ j, j ≠ i ∧ col j = col i) (δ : ℝ) (x₀ : Fin n → ℝ × ℝ) (h₀ : Cells x₀ (Equiv.refl _)) (yl x y : Fin n → ℝ × ℝ) : Prop :=
  ∃ (r : Run hn ht δ x₀ h₀) (N : ℕ), SevenLooseRun.Good r ∧ (∀ s ≤ N, Stage col yl (vis (r.state s))) ∧ Norm col (r.state N) x y

variable {x' y' : Fin n → ℝ × ℝ} {z d : ℝ × ℝ}

theorem Via.zero (S : Stage col yl (x₀, x₀)) : Via hn ht δ x₀ h₀ yl x₀ x₀ := by
  obtain ⟨r, g, m⟩ := init hn ht δ x₀ h₀
  exact ⟨r, 0, g, fun s hs => by rw [Nat.le_zero.1 hs, m.vis hn]; exact S, m⟩

theorem Via.move (hodd : ¬ Odd n) (a : Via hn ht δ x₀ h₀ yl x y) (i : Fin n) (h : ∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ partWay (x i) (y i) β = z) (hx' : Function.update x i z = x')
    (h1 : Stage col yl (x', y)) : Via hn ht δ x₀ h₀ yl x' y := by
  obtain ⟨r, N, g, ok, m⟩ := a
  obtain ⟨β, b0, b1, rfl⟩ := h
  have h0 : Stage col yl (x, y) := by rw [← m.vis hn]; exact ok N le_rfl
  obtain ⟨r', N', g', E, m'⟩ := move_ext (O := Stage col yl) hodd g m b0 b1 h0 hx' h1.cells h1
  exact ⟨r', N', g', fun s hs => (le_total s N).elim (fun h => by rw [E.old s h]; exact ok s h) fun h => E.ok s h hs, m'⟩

theorem Via.look (hodd : ¬ Odd n) (h2 : ∃ i j, col i ≠ col j) (a : Via hn ht δ x₀ h₀ yl x y) (i : Fin n) (hy : y i = x i) (hd : Goto col x i d) (hcd : FCol n (i : ℕ) d.1)
    (h : ∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ partWay (x i) d β = z ∧ (β = 1 ∨ δ ^ 2 ≤ Service.sqDist (x i) z)) (hy' : Function.update y i z = y')
    (hc : Cells y' (Equiv.refl _)) (h1 : Stage col yl (x, y')) : Via hn ht δ x₀ h₀ yl x y' := by
  obtain ⟨r, N, g, ok, m⟩ := a
  obtain ⟨β, b0, b1, e, far⟩ := h
  have h0 : Stage col yl (x, y) := by rw [← m.vis hn]; exact ok N le_rfl
  obtain ⟨r', N', g', E, m', -⟩ := look_ext (O := Stage col yl) hodd h2 g m hy hd hcd b0 b1 e.symm far hy' hc h0 h1
  exact ⟨r', N', g', fun s hs => (le_total s N).elim (fun h => by rw [E.old s h]; exact ok s h) fun h => E.ok s h hs, m'⟩

/-- The run up to the look of `g`, made fair. -/
theorem Via.last_look (hodd : ¬ Odd n) (h2 : ∃ i j, col i ≠ col j) (a : Via hn ht δ x₀ h₀ yl x y) (hy : y g = x g)
    (hd : Goto col x g d) (hcd : FCol n (g : ℕ) d.1) :
    ∃ (r : Run hn ht δ x₀ h₀) (t : ℕ), EAdmitted (axesAt δ) (team hn col ht x₀ h₀).1 r ∧ r.Looks t g ∧ (∀ s ≤ t, Stage col yl (plc r 1 0 s, tgt r 1 0 s)) ∧
      plc r 1 0 t = x ∧ tgt r 1 0 t = y ∧ tgt r 1 0 (t + 1) g = d := by
  obtain ⟨r₁, N₁, g₁, ok, m₁⟩ := a
  have cy' : Cells (Function.update y g d) (Equiv.refl _) := fun j => by
    by_cases hj : j = g
    · subst hj; rw [Function.update_self]; exact hcd
    · rw [Function.update_of_ne hj]; exact m₁.cy j
  obtain ⟨r₀, N, g₀, E, -, t, t1, t2, hl, vt, vt', hall⟩ := look_ext (O := fun _ => True) hodd h2 g₁ m₁ hy hd hcd zero_le_one le_rfl (part_one _ _).symm (.inl rfl) rfl cy' trivial trivial
  have S : ∀ s ≤ t, Stage col yl (vis (r₀.state s)) := fun s hs => by
    rcases le_total s N₁ with h | h
    · rw [E.old s h]; exact ok s h
    · rw [hall s h hs, ← m₁.vis hn]; exact ok N₁ le_rfl
  obtain ⟨r, hr, hs, he⟩ := fair_run g₀ N
  have V : ∀ s ≤ N, (plc r 1 0 s, tgt r 1 0 s) = vis (r₀.state s) := fun s h => by rw [← hs s h]; rfl
  exact ⟨r, t, hr, ⟨(he _ t2).trans hl.1, by rw [hs _ t2.le]; exact hl.2⟩, fun s h => by rw [V s (by omega)]; exact S s h,
    (congrArg Prod.fst (V t t2.le)).trans (congrArg Prod.fst vt), (congrArg Prod.snd (V t t2.le)).trans (congrArg Prod.snd vt),
    (congrArg (fun q => q.2 g) (V (t + 1) t2)).trans ((congrArg (fun q => q.2 g) vt').trans (Function.update_self ..))⟩

theorem duo_at (hodd : ¬ Odd n) (h2 : ∃ i j, col i ≠ col j) (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) (team hn col ht x₀ h₀).1 r) (xt : plc r 1 0 t = x) (h1 : Leads x b l) (h' : Leads x b' l') (h3 : b ≠ b') :
    Duo r 1 0 (Equiv.refl _) b b' l l' := by
  obtain ⟨b₂, l₂, D₂⟩ := SevenCalledBack.duo_of (even_run hodd h2 hδ hr).1 (s := t) (b' := b') (l' := l') (by show Leads (plc r 1 0 t) _ _; rw [xt]; exact h')
  rcases D₂.third (show Leads (plc r 1 0 t) b l by rw [xt]; exact h1) with ⟨rfl, rfl⟩ | ⟨rfl, -⟩
  · exact D₂
  · exact absurd rfl h3

/-- **From such a run to a first last step**: at the state `(x, y)`, all leaders on their base columns, the follower `g` at rest looks and gets a new target. -/
theorem Via.reach (hodd : ¬ Odd n) (n6 : 6 ≤ n) (h2 : ∃ i j, col i ≠ col j) (hδ : 0 < δ) (a : Via hn ht δ x₀ h₀ yl x y) (hg : Fol (Equiv.refl _) g) (hy : y g = x g)
    (hd : Goto col x g d) (hcd : FCol n (g : ℕ) d.1) (hne : d ≠ x g) (home : ∀ β p, Leads x β p → (x p).1 = β) (h1 : Leads x b l) (h1' : Leads x b' l') (h3 : b ≠ b') :
    ∃ (r : Run hn ht δ x₀ h₀) (t : ℕ), (EAdmitted (axesAt δ) (team hn col ht x₀ h₀).1 r ∧ Duo r 1 0 (Equiv.refl _) b b' l l' ∧ SevenLastOutsideOld.RestRooted r 1 0 b b' l l' 0) ∧
      ((∀ s < t, ¬ LastStep r 1 0 s) ∧ LastStep r 1 0 t ∧ (∀ s ≤ t, ¬ Over r 1 0 s)) ∧ SevenLooseCut.Called r 1 0 t g ∧ plc r 1 0 0 = x₀ ∧ plc r 1 0 t = x ∧ tgt r 1 0 t = y := by
  have cx : Cells x (Equiv.refl _) := by obtain ⟨r₁, N₁, g₁, ok, m₁⟩ := a; exact m₁.cx
  obtain ⟨r, t, hr, L, St, xt, yt, zt⟩ := a.last_look hodd h2 hy hd hcd
  have D := duo_at hodd h2 hδ hr xt h1 h1' h3
  have hF := (framed_points hn h₀).isFrame
  have no : ∀ s ≤ t, ¬ Over r 1 0 s := fun s h => (St s h).open ⟨b, l, D.lead s⟩
  have O : SevenLooseBreak.Opn r 1 0 (Equiv.refl _) b b' l l' 0 := ⟨D, hF, fun s h => no s (h.trans (Nat.zero_le t))⟩
  have f0 : tgt r 1 0 0 = plc r 1 0 0 := O.idle
  have C : SevenLooseCut.Called r 1 0 t g := ⟨by rw [xt]; exact (fol_iff hn cx).1 hg, L, by rw [zt, xt]; exact hne⟩
  have S0 := St 0 (Nat.zero_le t)
  exact ⟨r, t, ⟨hr, D, SevenLastOutsideOld.restRooted_rest D n6 f0 ⟨S0.inn b l (D.lead 0), S0.inn b' l' (D.lead' 0)⟩⟩,
    ⟨fun s h => Stage.no_last (fun i hi => ⟨(D.look hi).2.1, (D.look hi).1⟩) (St s h.le) (St (s + 1) h), .inl ⟨g, C, by rw [xt]; exact home⟩, no⟩, C, (even_run hodd h2 hδ hr).2, xt, yt⟩

end general

/-! ## 2. Eight robots: four far targets in case B -/

section eight

open SevenLastHomeOld (five8 odd8 baseR baseL offs_r offs_l fol8 Ends nums cell_l cell_r s₁ c₁)
open SevenLastManyRoot (hue twice two_hues Side sideR sideL st upd st_ends st_foll cells_st lead_or InL InR ends_of BL BR ends_B inL_pt now_side now_quiet blind_A blind_C first first_cells
  q₀ o₁ in_c endL endR ends_BR near_st near_L near_BR d19 d22 d24 d27 d29 d31 Comes half_one more stops late late' late_cells late_home late_views late_inner late_rows late_two look_last wh' wh wv full full' wf
  cell_1 cell_2 cell_3 cell_4 part_zero now_on two_clean mem8)

variable {δ b : ℝ} {L R L' R' : ℝ × ℝ} {h₁ h₂ h₃ h₄ h₅ h₆ h₁' h₂' h₃' h₄' h₅' h₆' : ℝ} {x y : Fin 8 → ℝ × ℝ} {i : Fin 8}

/-- The target of the right leader, half a unit outside its base. -/
def Out : ℝ × ℝ := SevenLastManyRoot.pt (7 / 2) (-(1 / 2)) 0

theorem out_eq : Out = (4, 0) := by unfold Out; rw [SevenLastManyRoot.pt_R]; exact Prod.ext (by norm_num) rfl

theorem out_ends : 7 / 2 - 1 / 3 < Out.1 ∧ Out.1 ≤ 4 := by rw [out_eq]; constructor <;> norm_num

/-- The targets of the last step: those of `late'`, but the right leader has its target outside. -/
abbrev lateO : Fin 8 → ℝ × ℝ := st BL Out (-(5 / 2)) (-(5 / 2)) (-(5 / 2)) (-(5 / 2)) (-(5 / 2)) (-(5 / 2))

/-- With follower `6` on its way to `-5/2` some mixture of places and targets is not sound (`SevenLastManyRoot.two_clean`, for states). -/
theorem foul_two (hE : Ends L R) (hr : -(1 / 3) ≤ R.2) (h5 : h₅ = 0 ∨ h₅ = -(3 / 2)) (h6 : h₆ = 0 ∨ h₆ = -(3 / 2)) :
    ∃ (s : Fin 8 → ℝ) (j : Fin 8), (∀ i, 0 ≤ s i ∧ s i ≤ 1) ∧ ∀ S : GridView 2,
      Shows hue (fun i => partWay (st L R h₁ h₂ h₃ h₄ h₅ h₆ i) (st L' R' h₁' h₂' h₃' h₄' h₅' (-(5 / 2)) i) (s i)) j 0 S → ¬ Sound 8 (palette hue) S := by
  have hc : Cells (st L R h₁ h₂ h₃ h₄ h₅ (-(9 / 4))) (Equiv.refl _) := cells_st hE
  refine ⟨fun i => if i = 6 then (if h₆ = 0 then 9 / 10 else 3 / 4) else 0, 0, fun i => by dsimp only; split_ifs <;> norm_num, fun S hV => ?_⟩
  refine blind_C sideR hc (sideR.leads hc) rfl h5 hr (.inl rfl) (v := 0) (?_ : Shows hue (st L R h₁ h₂ h₃ h₄ h₅ (-(9 / 4))) 0 0 S)
  convert hV using 1
  funext i
  beta_reduce
  by_cases hi : i = 6
  · subst hi
    rw [ite_eq_left rfl]
    show (5 / 2, -(9 / 4)) = partWay (5 / 2, h₆) (5 / 2, -(5 / 2)) _
    unfold partWay
    rcases h6 with rfl | rfl
    · rw [ite_eq_left rfl]; refine Prod.ext ?_ ?_ <;> norm_num
    · rw [ite_eq_right (by norm_num)]; refine Prod.ext ?_ ?_ <;> norm_num
  · rw [ite_eq_right hi, part_zero, ← (upd (L := L) (R := R) (h₁ := h₁) (h₂ := h₂) (h₃ := h₃) (h₄ := h₄) (h₅ := h₅) (h₆ := h₆) (0, 0) (-(9 / 4))).2.2.2.2, Function.update_of_ne hi]

/-- The states of `SevenLastManyRoot.half_one` and `half_two`. -/
theorem stage_now {q : (Fin 8 → ℝ × ℝ) × (Fin 8 → ℝ × ℝ)} (h : SevenLastManyRoot.Now q) : Stage hue late' q := by
  obtain ⟨-, c0, c1⟩ := nums
  obtain ⟨hc, hs⟩ := now_side h
  obtain ⟨-, k1, k2⟩ := now_quiet h
  have hq : q = (late, late') → ∀ β p, Leads q.1 β p → (q.1 p).1 = β := fun e β p hp => by
    rw [e] at hp ⊢; exact (late_home hp).1
  refine ⟨hc, fun β p hp => ?_, fun β p hp hb => ?_, ?_, ?_⟩
  · rcases hs with ⟨h1, h2⟩ | h1
    · rcases lead_or hc hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [h2, h1.le]
    · rw [hq h1 β p hp, offs_base (ne_zero five8 odd8 hp.1)]
  · rcases lead_or hc hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [.inl (k2 hb), .inl (k1 hb)]
  · rcases hs with ⟨h1, -⟩ | h1
    · exact .inl ⟨_, 0, sideL.leads hc, h1⟩
    · exact .inr ⟨hq h1, fun f _ => by rw [h1]⟩
  · rcases h with ⟨hL, hy⟩ | ⟨hL, hR, hb, hr, h5, h6⟩ | _
    · exact foul_place (j := 0) fun S hV => blind_A sideR hc (sideR.leads hc) rfl (hy.imp_right .inl) rfl (.inl rfl) hV
    · exact foul_two (ends_of hL hR) hr h5 h6
    · exact foul_two ends_B (by unfold BR; norm_num) (.inr rfl) (.inr rfl)

/-- The states after the right leader got its target outside. -/
theorem stage_out (hL : InL L) (h5 : h₅ = 0 ∨ h₅ = -(3 / 2)) (h6 : h₆ = 0 ∨ h₆ = -(3 / 2)) :
    Stage hue late' (st L BR h₁ h₂ h₃ h₄ h₅ h₆, st L' Out h₁' h₂' h₃' h₄' h₅' (-(5 / 2))) := by
  have S := stage_now (now_on (L' := L') (h₁ := h₁) (h₂ := h₂) (h₃ := h₃) (h₄ := h₄) (h₁' := h₁') (h₂' := h₂') (h₃' := h₃') (h₄' := h₄') (h₅' := h₅') hL h5 h6)
  refine ⟨S.cells, S.inn, fun β p hp hb => ?_, .inl ⟨_, 0, sideL.leads S.cells, ?_⟩, foul_two (ends_of hL SevenLastManyRoot.inR_BR) (by unfold BR; norm_num) h5 h6⟩
  · rcases lead_or S.cells hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine .inr ?_
      show Out.1 ≠ 7 / 2
      rw [out_eq]; norm_num
    · exact absurd hb hL.1.ne'
  · rw [offs_l]; exact neg_lt_zero.2 (by have := hL.1; exact neg_lt_iff_pos_add.1 this)

theorem lateO_right : lateO 7 = Out := st_ends.2

theorem lateO_foll {f : Fin 8} (h : f ≠ 0 ∧ f ≠ 7) : lateO f = late' f := by
  have key : ∀ j : Fin 8, j ≠ 0 ∧ j ≠ 7 → j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by decide
  rcases key f h with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [st_foll.1.1.trans st_foll.1.1.symm, st_foll.1.2.1.trans st_foll.1.2.1.symm, st_foll.1.2.2.trans st_foll.1.2.2.symm, st_foll.2.1.trans st_foll.2.1.symm, st_foll.2.2.1.trans st_foll.2.2.1.symm, st_foll.2.2.2.trans st_foll.2.2.2.symm]

/-- The free followers have their targets one below their places in the last state. -/
theorem lateO_down {j : Fin 8} (hj : j = 1 ∨ j = 2 ∨ j = 5 ∨ j = 6) : (lateO j).2 = (late j).2 - 1 := by
  have e : (-(5 / 2) : ℝ) = -(3 / 2) - 1 := by norm_num
  rcases hj with rfl | rfl | rfl | rfl
  · exact (congrArg Prod.snd (show lateO 1 = (_, -(5 / 2)) from st_foll.1.1)).trans (e.trans (congrArg (·.2 - 1) (show late 1 = (_, -(3 / 2)) from st_foll.1.1).symm))
  · exact (congrArg Prod.snd (show lateO 2 = (_, -(5 / 2)) from st_foll.1.2.1)).trans (e.trans (congrArg (·.2 - 1) (show late 2 = (_, -(3 / 2)) from st_foll.1.2.1).symm))
  · exact (congrArg Prod.snd (show lateO 5 = (_, -(5 / 2)) from st_foll.2.2.1)).trans (e.trans (congrArg (·.2 - 1) (show late 5 = (_, -(3 / 2)) from st_foll.2.2.1).symm))
  · exact (congrArg Prod.snd (show lateO 6 = (_, -(5 / 2)) from st_foll.2.2.2)).trans (e.trans (congrArg (·.2 - 1) (show late 6 = (_, -(3 / 2)) from st_foll.2.2.2).symm))

theorem stage_last : Stage hue late' (late, lateO) := by
  have S := stage_now SevenLastManyRoot.Now.last
  refine ⟨S.cells, S.inn, fun β p hp hb => ?_, .inr ⟨fun β p hp => (late_home hp).1, fun f hf => ?_⟩, foul_two ends_B (by unfold BR; norm_num) (.inr rfl) (.inr rfl)⟩
  · rcases lead_or S.cells hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine .inr ?_
      show (lateO 7).1 ≠ 7 / 2
      rw [lateO_right, out_eq]; norm_num
    · refine .inl ?_
      exact (show lateO 0 = BL from st_ends.1).trans (show late 0 = BL from st_ends.1).symm
  · exact lateO_foll (fol8.1 hf)

/-- `Via` for the start of `SevenLastManyRoot`. -/
def Via8 (δ : ℝ) (x y : Fin 8 → ℝ × ℝ) : Prop := Via five8 twice δ first first_cells late' x y

theorem via_comes (h : Comes δ x y) : Via8 δ x y := by
  obtain ⟨r, N, g, ok, m⟩ := h
  exact ⟨r, N, g, fun s hs => stage_now (ok s hs), m⟩

variable {x' y' : Fin 8 → ℝ × ℝ} {z d : ℝ × ℝ}

theorem Via8.move {p g : ℝ × ℝ} (a : Via8 δ x y) (i : Fin 8) (hp : x i = p) (hg : y i = g) (h : ∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ partWay p g β = z) (hx' : Function.update x i z = x')
    (h1 : Stage hue late' (x', y)) : Via8 δ x' y :=
  Via.move odd8 a i (by rw [hp, hg]; exact h) hx' h1

theorem Via8.look {p : ℝ × ℝ} (a : Via8 δ x y) (i : Fin 8) (hp : x i = p) (hy : y i = p) (hd : SevenLastManyRoot.Dest x i d) (hcd : FCol 8 (i : ℕ) d.1)
    (h : ∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ partWay p d β = z ∧ (β = 1 ∨ δ ^ 2 ≤ Service.sqDist p z)) (hy' : Function.update y i z = y')
    (hc : Cells y' (Equiv.refl _)) (h1 : Stage hue late' (x, y')) : Via8 δ x y' :=
  Via.look odd8 two_hues a i (hy.trans hp.symm) hd hcd (by rw [hp]; exact h) hy' hc h1

/-- **The right leader, at rest on its base, looks in a bad view and gets its target outside**: the left leader is strictly inside at the distance `c₁`, on no ray, and follower `1` is on its row. -/
theorem d23 : Goto hue (st (SevenLastManyRoot.pt (-(7 / 2)) c₁ (-q₀)) BR (-(3 / 2)) 0 0 (-(5 / 2)) (-(3 / 2)) (-(3 / 2))) 7 Out := by
  obtain ⟨-, c0, c1⟩ := nums
  have hc : Cells (st (SevenLastManyRoot.pt (-(7 / 2)) c₁ (-q₀)) BR (-(3 / 2)) 0 0 (-(5 / 2)) (-(3 / 2)) (-(3 / 2))) (Equiv.refl _) := cells_st ⟨endL in_c.1, ends_BR⟩
  have h := look_out (col := hue) five8 odd8 hc (sideR.leads hc) (near_st (near_L ⟨by linarith, by linarith⟩) near_BR hc)
    (by show offs (7 / 2) (7 / 2) ≤ 0; rw [offs_r]; norm_num) ⟨_, 0, sideL.leads hc, by show offs _ (SevenLastManyRoot.pt _ _ _).1 < 0; rw [SevenLastManyRoot.offs_pt sideL]; linarith⟩
    ⟨4, fol8.2 (by decide), by show (-(5 / 2) : ℝ) + 3 / 4 < 0; norm_num⟩ (fun v W hV => blind_A sideL hc (sideL.leads hc) rfl (.inr (.inr rfl)) rfl (.inr rfl) hV)
  have e : ((7 / 2 : ℝ) + Real.sign (7 / 2) / 2, (0 : ℝ)) = Out := by rw [out_eq, Real.sign_of_pos (by norm_num)]; exact Prod.ext (by norm_num) rfl
  rw [← e]
  exact h

/-- **The left half with the right leader sent outside**: `SevenLastManyRoot.half_two` with one more look. -/
theorem half_two_out (hδ : 0 < δ) (hδ' : δ ≤ 1 / 50) : Via8 δ late lateO := by
  obtain ⟨⟨s0, s1⟩, c0, c1⟩ := nums
  obtain ⟨-, -, ⟨m6, m7, m8, m9⟩, -, n1, -⟩ := more
  obtain ⟨⟨t0, t1⟩, o0, o1⟩ := stops
  have a0 := half_one hδ hδ'
  have a1 : Comes δ (st (SevenLastManyRoot.pt (-(7 / 2)) c₁ (-s₁)) BR 0 0 0 (-(5 / 2)) (-(3 / 2)) (-(3 / 2))) (st (SevenLastManyRoot.pt (-(7 / 2)) c₁ (-q₀)) BR 0 0 0 (-(5 / 2)) (-(5 / 2)) (-(5 / 2))) :=
    a0.move 0 st_ends.1 st_ends.1 (wv (by linarith) (by linarith) (by linarith)) (upd _ 0).1.1 (cells_st ⟨endL in_c.1, ends_B.2⟩) (now_on (inL_pt (by linarith) (by linarith)) (.inr rfl) (.inr rfl))
  have a2 : Comes δ (st (SevenLastManyRoot.pt (-(7 / 2)) c₁ (-s₁)) BR 0 0 0 (-(5 / 2)) (-(3 / 2)) (-(3 / 2))) (st (SevenLastManyRoot.pt (-(7 / 2)) c₁ (-q₀)) BR (-(5 / 2)) 0 0 (-(5 / 2)) (-(5 / 2)) (-(5 / 2))) :=
    a1.look 1 st_foll.1.1 st_foll.1.1 d19 (cell_1 _) (full' δ _ _) (upd (0, 0) _).2.1.1 (cells_st ⟨endL in_c.1, ends_B.2⟩) (now_on (inL_pt (by linarith) (by linarith)) (.inr rfl) (.inr rfl))
  have a3 : Comes δ (st (SevenLastManyRoot.pt (-(7 / 2)) c₁ (-q₀)) BR 0 0 0 (-(5 / 2)) (-(3 / 2)) (-(3 / 2))) (st (SevenLastManyRoot.pt (-(7 / 2)) c₁ (-q₀)) BR (-(5 / 2)) 0 0 (-(5 / 2)) (-(5 / 2)) (-(5 / 2))) :=
    a2.move 0 st_ends.1 st_ends.1 (full _ _) (upd _ 0).1.1 (cells_st ⟨endL in_c.1, ends_B.2⟩) (now_on (inL_pt (by linarith) (by linarith)) (.inr rfl) (.inr rfl))
  have a4 : Comes δ (st (SevenLastManyRoot.pt (-(7 / 2)) c₁ (-q₀)) BR (-(3 / 2)) 0 0 (-(5 / 2)) (-(3 / 2)) (-(3 / 2))) (st (SevenLastManyRoot.pt (-(7 / 2)) c₁ (-q₀)) BR (-(5 / 2)) 0 0 (-(5 / 2)) (-(5 / 2)) (-(5 / 2))) :=
    a3.move 1 st_foll.1.1 st_foll.1.1 (wf _) (upd (0, 0) _).2.1.1 (cells_st ⟨endL in_c.1, ends_B.2⟩) (now_on (inL_pt (by linarith) (by linarith)) (.inr rfl) (.inr rfl))
  have v4 : Via8 δ (st (SevenLastManyRoot.pt (-(7 / 2)) c₁ (-q₀)) BR (-(3 / 2)) 0 0 (-(5 / 2)) (-(3 / 2)) (-(3 / 2))) (st (SevenLastManyRoot.pt (-(7 / 2)) c₁ (-q₀)) Out (-(5 / 2)) 0 0 (-(5 / 2)) (-(5 / 2)) (-(5 / 2))) :=
    (via_comes a4).look 7 st_ends.2 st_ends.2 d23 (cell_r out_ends) (full' δ _ _) (upd _ 0).1.2 (cells_st ⟨endL in_c.1, out_ends⟩) (stage_out (inL_pt (by linarith) (by linarith)) (.inr rfl) (.inr rfl))
  have a5 : Via8 δ (st (SevenLastManyRoot.pt (-(7 / 2)) c₁ (-q₀)) BR (-(3 / 2)) 0 0 (-(5 / 2)) (-(3 / 2)) (-(3 / 2))) (st (SevenLastManyRoot.pt (-(7 / 2)) o₁ (-q₀)) Out (-(5 / 2)) 0 0 (-(5 / 2)) (-(5 / 2)) (-(5 / 2))) :=
    v4.look 0 st_ends.1 st_ends.1 d22 (cell_l (endL ⟨le_rfl, by norm_num⟩)) (wh' sideL hδ (by linarith) (by linarith) (by linarith)) (upd _ 0).1.1 (cells_st ⟨endL in_c.2.2.2, out_ends⟩) (stage_out (inL_pt (by linarith) (by linarith)) (.inr rfl) (.inr rfl))
  have a6 : Via8 δ (st (SevenLastManyRoot.pt (-(7 / 2)) q₀ (-q₀)) BR (-(3 / 2)) 0 0 (-(5 / 2)) (-(3 / 2)) (-(3 / 2))) (st (SevenLastManyRoot.pt (-(7 / 2)) o₁ (-q₀)) Out (-(5 / 2)) 0 0 (-(5 / 2)) (-(5 / 2)) (-(5 / 2))) :=
    a5.move 0 st_ends.1 st_ends.1 (wh (by linarith) (by linarith) (by linarith)) (upd _ 0).1.1 (stage_out (inL_pt (by linarith) (by linarith)) (.inr rfl) (.inr rfl))
  have a7 : Via8 δ (st (SevenLastManyRoot.pt (-(7 / 2)) q₀ (-q₀)) BR (-(3 / 2)) 0 0 (-(5 / 2)) (-(3 / 2)) (-(3 / 2))) (st (SevenLastManyRoot.pt (-(7 / 2)) o₁ (-q₀)) Out (-(5 / 2)) (-(5 / 2)) 0 (-(5 / 2)) (-(5 / 2)) (-(5 / 2))) :=
    a6.look 2 st_foll.1.2.1 st_foll.1.2.1 d24 (cell_2 _) (full' δ _ _) (upd (0, 0) _).2.1.2.1 (cells_st ⟨endL in_c.2.2.2, out_ends⟩) (stage_out (inL_pt (by linarith) (by linarith)) (.inr rfl) (.inr rfl))
  have a8 : Via8 δ (st (SevenLastManyRoot.pt (-(7 / 2)) o₁ (-q₀)) BR (-(3 / 2)) 0 0 (-(5 / 2)) (-(3 / 2)) (-(3 / 2))) (st (SevenLastManyRoot.pt (-(7 / 2)) o₁ (-q₀)) Out (-(5 / 2)) (-(5 / 2)) 0 (-(5 / 2)) (-(5 / 2)) (-(5 / 2))) :=
    a7.move 0 st_ends.1 st_ends.1 (full _ _) (upd _ 0).1.1 (stage_out (inL_pt (by linarith) (by linarith)) (.inr rfl) (.inr rfl))
  have a9 : Via8 δ (st (SevenLastManyRoot.pt (-(7 / 2)) o₁ (-q₀)) BR (-(3 / 2)) (-(3 / 2)) 0 (-(5 / 2)) (-(3 / 2)) (-(3 / 2))) (st (SevenLastManyRoot.pt (-(7 / 2)) o₁ (-q₀)) Out (-(5 / 2)) (-(5 / 2)) 0 (-(5 / 2)) (-(5 / 2)) (-(5 / 2))) :=
    a8.move 2 st_foll.1.2.1 st_foll.1.2.1 (wf _) (upd (0, 0) _).2.1.2.1 (stage_out (inL_pt (by linarith) (by linarith)) (.inr rfl) (.inr rfl))
  have a10 : Via8 δ (st (SevenLastManyRoot.pt (-(7 / 2)) o₁ (-q₀)) BR (-(3 / 2)) (-(3 / 2)) 0 (-(5 / 2)) (-(3 / 2)) (-(3 / 2))) (st (SevenLastManyRoot.pt (-(7 / 2)) s₁ (-c₁)) Out (-(5 / 2)) (-(5 / 2)) 0 (-(5 / 2)) (-(5 / 2)) (-(5 / 2))) :=
    a9.look 0 st_ends.1 st_ends.1 d27 (cell_l (endL in_c.2.2.1)) (full' δ _ _) (upd _ 0).1.1 (cells_st ⟨endL in_c.2.2.1, out_ends⟩) (stage_out (inL_pt (by linarith) (by linarith)) (.inr rfl) (.inr rfl))
  have a11 : Via8 δ (st (SevenLastManyRoot.pt (-(7 / 2)) s₁ (-c₁)) BR (-(3 / 2)) (-(3 / 2)) 0 (-(5 / 2)) (-(3 / 2)) (-(3 / 2))) (st (SevenLastManyRoot.pt (-(7 / 2)) s₁ (-c₁)) Out (-(5 / 2)) (-(5 / 2)) 0 (-(5 / 2)) (-(5 / 2)) (-(5 / 2))) :=
    a10.move 0 st_ends.1 st_ends.1 (full _ _) (upd _ 0).1.1 (stage_out (inL_pt (by linarith) (by linarith)) (.inr rfl) (.inr rfl))
  have a12 : Via8 δ (st (SevenLastManyRoot.pt (-(7 / 2)) s₁ (-c₁)) BR (-(3 / 2)) (-(3 / 2)) 0 (-(5 / 2)) (-(3 / 2)) (-(3 / 2))) (st (SevenLastManyRoot.pt (-(7 / 2)) s₁ (-c₁)) Out (-(5 / 2)) (-(5 / 2)) (-(5 / 2)) (-(5 / 2)) (-(5 / 2)) (-(5 / 2))) :=
    a11.look 3 st_foll.1.2.2 st_foll.1.2.2 d29 (cell_3 _) (full' δ _ _) (upd (0, 0) _).2.1.2.2 (cells_st ⟨endL in_c.2.2.1, out_ends⟩) (stage_out (inL_pt (by linarith) (by linarith)) (.inr rfl) (.inr rfl))
  have a13 : Via8 δ (st (SevenLastManyRoot.pt (-(7 / 2)) s₁ (-c₁)) BR (-(3 / 2)) (-(3 / 2)) (-(5 / 2)) (-(5 / 2)) (-(3 / 2)) (-(3 / 2))) (st (SevenLastManyRoot.pt (-(7 / 2)) s₁ (-c₁)) Out (-(5 / 2)) (-(5 / 2)) (-(5 / 2)) (-(5 / 2)) (-(5 / 2)) (-(5 / 2))) :=
    a12.move 3 st_foll.1.2.2 st_foll.1.2.2 (full _ _) (upd (0, 0) _).2.1.2.2 (stage_out (inL_pt (by linarith) (by linarith)) (.inr rfl) (.inr rfl))
  have a14 : Via8 δ (st (SevenLastManyRoot.pt (-(7 / 2)) s₁ (-c₁)) BR (-(3 / 2)) (-(3 / 2)) (-(5 / 2)) (-(5 / 2)) (-(3 / 2)) (-(3 / 2))) (st BL Out (-(5 / 2)) (-(5 / 2)) (-(5 / 2)) (-(5 / 2)) (-(5 / 2)) (-(5 / 2))) :=
    a13.look 0 st_ends.1 st_ends.1 d31 (cell_l (ends_B.1)) (full' δ _ _) (upd _ 0).1.1 (cells_st ⟨ends_B.1, out_ends⟩) (stage_out (inL_pt (by linarith) (by linarith)) (.inr rfl) (.inr rfl))
  have a15 : Via8 δ (st BL BR (-(3 / 2)) (-(3 / 2)) (-(5 / 2)) (-(5 / 2)) (-(3 / 2)) (-(3 / 2))) (st BL Out (-(5 / 2)) (-(5 / 2)) (-(5 / 2)) (-(5 / 2)) (-(5 / 2)) (-(5 / 2))) :=
    a14.move 0 st_ends.1 st_ends.1 (full _ _) (upd _ 0).1.1 stage_last
  exact a15

/-- The free followers of the state `late`: all but the two of colour `1`, which are the closest ones of the colour of the leaders. -/
theorem late_free {j : Fin 8} : Free late hue (7 / 2) (-(7 / 2)) 7 0 j ↔ j = 1 ∨ j = 2 ∨ j = 5 ∨ j = 6 := by
  have a : ∀ j : Fin 8, j = 1 ∨ j = 2 ∨ j = 5 ∨ j = 6 → (j ≠ 0 ∧ j ≠ 7) ∧ hue j ≠ hue 7 ∧ hue j ≠ hue 0 := by decide
  constructor
  · rintro ⟨h1, h2, h3⟩
    have h0 := late_inner.1 h1
    have key : ∀ j : Fin 8, j ≠ 0 ∧ j ≠ 7 → (j = 1 ∨ j = 2 ∨ j = 5 ∨ j = 6) ∨ j = 3 ∨ j = 4 := by decide
    have two : ∀ f : Fin 8, f ≠ 0 ∧ f ≠ 7 → hue f = 1 → f = 3 ∨ f = 4 := by decide
    rcases key j h0 with h | rfl | rfl
    · exact h
    · refine absurd ⟨by decide, fun f hf hc => ?_⟩ h3
      rcases two f (late_inner.1 hf) (hc.trans (by decide)) with rfl | rfl
      · exact le_rfl
      · show |(-(1 / 2) : ℝ) - -(7 / 2)| ≤ |(1 / 2 : ℝ) - -(7 / 2)|
        rw [abs_of_pos (by norm_num), abs_of_pos (by norm_num)]; norm_num
    · refine absurd ⟨by decide, fun f hf hc => ?_⟩ h2
      rcases two f (late_inner.1 hf) (hc.trans (by decide)) with rfl | rfl
      · show |(1 / 2 : ℝ) - 7 / 2| ≤ |(-(1 / 2) : ℝ) - 7 / 2|
        rw [abs_of_neg (by norm_num), abs_of_neg (by norm_num)]; norm_num
      · exact le_rfl
  · intro h
    obtain ⟨h0, h1, h2⟩ := a j h
    exact ⟨late_inner.2 h0, fun h => h1 h.1, fun h => h2 h.1⟩

/-- The last step of the run, with the state written out. -/
theorem far_run (hδ : 0 < δ) (hδ' : δ ≤ 1 / 50) : ∃ (r : Run five8 twice δ first first_cells) (t : ℕ),
    (EAdmitted (axesAt δ) (team five8 hue twice first first_cells).1 r ∧ Duo r 1 0 (Equiv.refl _) (7 / 2) (-(7 / 2)) 7 0 ∧ SevenLastOutsideOld.RestRooted r 1 0 (7 / 2) (-(7 / 2)) 7 0 0) ∧
    ((∀ s < t, ¬ LastStep r 1 0 s) ∧ LastStep r 1 0 t ∧ ∀ s ≤ t, ¬ Over r 1 0 s) ∧ SevenLooseCut.Called r 1 0 t 4 ∧ plc r 1 0 t = late ∧ tgt r 1 0 t = lateO := by
  have e4 : lateO 4 = late 4 := (show lateO 4 = (1 / 2, -(5 / 2)) from st_foll.2.1).trans (show late 4 = (1 / 2, -(5 / 2)) from st_foll.2.1).symm
  have ne : ((1 / 2 : ℝ), -(11 / 4 : ℝ)) ≠ late 4 := fun h => by
    have h : (-(11 / 4) : ℝ) = -(5 / 2) := congrArg Prod.snd (h.trans (show late 4 = (1 / 2, -(5 / 2)) from st_foll.2.1))
    norm_num at h
  obtain ⟨r, t, A, B, C, -, xt, yt⟩ := Via.reach odd8 (by norm_num) two_hues hδ (half_two_out hδ hδ') (fol8.2 (by decide)) e4 look_last (cell_4 _) ne
    (fun β p hp => (late_home hp).1) (sideR.leads late_cells) (sideL.leads late_cells) (by norm_num)
  exact ⟨r, t, A, B, C, xt, yt⟩

/-- **Eight robots, case B, all free followers with far old targets.**  For every least move `0 < δ ≤ 1/50` there is an admitted run from a rest in a frame with a first last step at `t`, before which the start is not over, both leaders
exactly on their base columns at `t`, and the target of the leader `7` outside.  The robot that looks reads the height `0`, and all followers are exactly on their rows under it.  The free followers are `1`, `2`, `5`, `6`; each of them has its
target exactly `1` below its row.  So under every `X` with near places, and beside every set `U` of at most `n - 7` robots, a target is `3/4` or more below its row, and `Margin` holds for no parameters, for neither order of the leaders. -/
theorem far_eight (hδ : 0 < δ) (hδ' : δ ≤ 1 / 50) : ∃ (r : Run five8 twice δ first first_cells) (t : ℕ),
    (EAdmitted (axesAt δ) (team five8 hue twice first first_cells).1 r ∧ Duo r 1 0 (Equiv.refl _) (7 / 2) (-(7 / 2)) 7 0 ∧ SevenLastOutsideOld.RestRooted r 1 0 (7 / 2) (-(7 / 2)) 7 0 0) ∧
    ((∀ s < t, ¬ LastStep r 1 0 s) ∧ LastStep r 1 0 t ∧ (∀ s ≤ t, ¬ Over r 1 0 s) ∧ (plc r 1 0 t 7).1 = 7 / 2 ∧ (plc r 1 0 t 0).1 = -(7 / 2) ∧ Reads r 1 0 t 0) ∧
    0 < offs (7 / 2) (tgt r 1 0 t 7).1 ∧
    (∀ j, Inner 8 (plc r 1 0 t j).1 → gap hue (plc r 1 0 t) 0 j = 0) ∧
    (∀ j, Free (plc r 1 0 t) hue (7 / 2) (-(7 / 2)) 7 0 j ↔ j = 1 ∨ j = 2 ∨ j = 5 ∨ j = 6) ∧
    (∀ j, Free (plc r 1 0 t) hue (7 / 2) (-(7 / 2)) 7 0 j → gap hue (tgt r 1 0 t) 0 j = -1) ∧
    (∀ X, (∀ i, Inner 8 (plc r 1 0 t i).1 → |gap hue (plc r 1 0 t) X i| ≤ 1 / 4) → ∀ U : Finset (Fin 8), U.card + 7 ≤ 8 → ∃ j ∉ U, Inner 8 (plc r 1 0 t j).1 ∧ gap hue (tgt r 1 0 t) X j ≤ -(3 / 4)) ∧
    ∀ X d F M, ¬ SevenLastHomeFew.Margin r 1 0 (7 / 2) (-(7 / 2)) 7 0 X d F M t ∧ ¬ SevenLastHomeFew.Margin r 1 0 (-(7 / 2)) (7 / 2) 0 7 X d F M t := by
  obtain ⟨r, t, A, ⟨nl, hL, no⟩, C, xt, yt⟩ := far_run hδ hδ'
  have down : ∀ j : Fin 8, j = 1 ∨ j = 2 ∨ j = 5 ∨ j = 6 → (tgt r 1 0 t j).2 = (plc r 1 0 t j).2 - 1 := fun j hj => by
    rw [xt, yt]; exact lateO_down hj
  have ne : ∀ j : Fin 8, j = 1 ∨ j = 2 ∨ j = 5 ∨ j = 6 → j ≠ 0 ∧ j ≠ 7 := by decide
  have g0 : ∀ j, Inner 8 (plc r 1 0 t j).1 → gap hue (plc r 1 0 t) 0 j = 0 := fun j hj => by
    rw [xt] at hj ⊢
    unfold gap; rw [late_rows j (late_inner.1 hj), sub_self]
  have far : ∀ X, (∀ i, Inner 8 (plc r 1 0 t i).1 → |gap hue (plc r 1 0 t) X i| ≤ 1 / 4) → ∀ j : Fin 8, j = 1 ∨ j = 2 ∨ j = 5 ∨ j = 6 →
      Inner 8 (plc r 1 0 t j).1 ∧ gap hue (tgt r 1 0 t) X j ≤ -(3 / 4) := fun X h j hj => by
    have hi : Inner 8 (plc r 1 0 t j).1 := by rw [xt]; exact late_inner.2 (ne j hj)
    have h1 := (abs_le.1 (h j hi)).2
    have h2 := down j hj
    refine ⟨hi, ?_⟩
    unfold gap at h1 ⊢; linarith
  have two : ∀ X, (∀ i, Inner 8 (plc r 1 0 t i).1 → |gap hue (plc r 1 0 t) X i| ≤ 1 / 4) → ∀ U : Finset (Fin 8), U.card + 7 ≤ 8 → ∃ j ∉ U, Inner 8 (plc r 1 0 t j).1 ∧ gap hue (tgt r 1 0 t) X j ≤ -(3 / 4) := fun X h U hU => by
    by_cases h1 : (1 : Fin 8) ∈ U
    · refine ⟨2, fun h2 => ?_, far X h 2 (.inr (.inl rfl))⟩
      have := Finset.one_lt_card.2 ⟨1, h1, 2, h2, by decide⟩
      omega
    · exact ⟨1, h1, far X h 1 (.inl rfl)⟩
  refine ⟨r, t, A, ⟨nl, hL, no, by rw [xt]; exact (late_home (sideR.leads late_cells)).1, by rw [xt]; exact (late_home (sideL.leads late_cells)).1, .inl ⟨4, 1, C, by rw [xt]; exact late_views⟩⟩, ?_, g0, fun j => by rw [xt]; exact late_free, fun j hj => ?_, two, fun X d F M => ⟨fun S => ?_, fun S => ?_⟩⟩
  · rw [yt, lateO_right, out_eq, offs_r]; norm_num
  · have h1 := g0 j hj.1
    rw [xt] at hj
    have h2 := down j (late_free.1 hj)
    unfold gap at h1 ⊢; linarith
  all_goals
    obtain ⟨j, -, hj, h⟩ := two X (fun i hi => (S.near i hi).1) ∅ (by simp)
    have := (abs_le.1 (S.near j hj).2).1
    have h' : -(1 / 4) ≤ gap hue (tgt r 1 0 t) X j := this
    linarith

end eight

/-! ## 3. A last signal in any even team -/

section calls

variable {n m : ℕ} {col : Fin n → Fin m} {x : Fin n → ℝ × ℝ} {b : ℝ} {l g i : Fin n}

/-- A look has a unique destination, in the cell of the robot. -/
theorem goto_ex (hn : 5 ≤ n) (hc : Cells x (Equiv.refl _)) (i : Fin n) : ∃ d : ℝ × ℝ, Goto col x i d ∧ FCol n (i : ℕ) d.1 ∧ Turn col x i 1 d := by
  have hQ : Sight (lower (x i).2 x) col i ((Finset.univ.erase i).image fun j => (lower (x i).2 x j, col j)) := fun q => by
    simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun ⟨j, h, e⟩ => ⟨j, h, e.symm⟩, fun ⟨j, h, e⟩ => ⟨j, h, e.symm⟩⟩
  have hF := Settle.facts_of (x := lower (x i).2 x) hn hc hQ
  obtain ⟨s₀, h₀, hu⟩ := gridStep_existsUnique (σ := 1) (.inl rfl) hF
  have hd : FCol n (i : ℕ) s₀.1 := gridStep_cell (.inl rfl) hF (hc i) h₀
  refine ⟨(s₀.1, s₀.2 + (x i).2), fun Q s hQ' hs => ?_, hd, ⟨_, 1, 1, s₀, .inl rfl, hQ, h₀, zero_le_one, le_rfl, (part_one _ _).symm, .inl rfl⟩⟩
  obtain rfl : Q = _ := Finset.ext fun q => (hQ' q).trans (hQ q).symm
  rw [hu s hs]

/-- A step in each view gives the destination. -/
theorem goto_of (hn : 5 ≤ n) (hc : Cells x (Equiv.refl _)) {s : ℝ × ℝ} (h : ∀ Q, Sight (lower (x i).2 x) col i Q → GridStep 1 n (palette col) Q (x i).1 s) :
    Goto col x i (s.1, s.2 + (x i).2) := by
  obtain ⟨d, h1, -, ⟨Q, -, -, -, -, hQ, -⟩⟩ := goto_ex (col := col) hn hc i
  have h2 := h1 Q _ hQ (h Q hQ)
  rw [h2]; exact h1

/-- If all followers are on their rows, that height is read, and it is legitimate. -/
theorem read_rows {K : Finset (Fin m)} {W : GridView m} {Ξ : ℝ} (hr : ∀ q ∈ W, Foll n q.1.1 → off K Ξ q = 0) (hne : ∃ q ∈ W, Foll n q.1.1) :
    Reading n K W Ξ ∧ Legit n K W Ξ := by
  have nc : ∀ q ∈ W, Foll n q.1.1 → ∀ b, ¬ Calls n K W Ξ q b := fun q hq hf b hc => by
    rcases hc.2.2 with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [hr q hq hf] at h <;> exact lt_irrefl _ h
  have leg : Legit n K W Ξ := fun q hq hf b hc => absurd hc (nc q hq hf b)
  obtain ⟨q0, hq0, hf0⟩ := hne
  refine ⟨⟨⟨⟨⟨q0, hq0, hf0, sub_eq_zero.1 (hr q0 hq0 hf0)⟩, fun q hq hf => ⟨by rw [hr q hq hf, abs_zero]; norm_num, fun h => absurd (hr q hq hf) h⟩,
    fun q hq q' _ hf _ b hc => absurd hc (nc q hq hf b)⟩, fun q hq q' _ hf _ h => absurd (hr q hq hf) h⟩, .inl leg, ?_⟩, leg⟩
  rintro Ξ' ⟨⟨⟨q, hq, hf, e⟩, -⟩, -⟩ -
  have e1 := hr q hq hf
  have e2 : off K Ξ' q = 0 := sub_eq_zero.2 e
  unfold off row at e1 e2
  linarith

/-- **A last signal.**  All followers are on their rows under `0`, each leader is at `(β, 0)` or on its own row, those of smaller colours than `g` on their rows.  The leader `l` at `(b, 0)` has the colour of `g`, which is the closest
follower of its colour, in the half of `b`.  If its gate is open, `g` goes `1/4` below its row. -/
theorem call_last (tm : Team x col (Equiv.refl _)) (hodd : ¬ Odd n) (hc : Cells x (Equiv.refl _)) (rows : ∀ f, Fol (Equiv.refl _) f → (x f).2 = rowOf col 0 f)
    (homes : ∀ β p, Leads x β p → x p = (β, 0) ∨ x p = (β, rowOf col 0 p)) (less : ∀ β p, Leads x β p → col p < col g → (x p).2 = rowOf col 0 p)
    (hg : Fol (Equiv.refl _) g) (hl : Leads x b l) (h0 : x l = (b, 0)) (same : col l = col g) (own : Own b (x g).1)
    (near : ∀ f, Fol (Equiv.refl _) f → col f = col g → |(x g).1 - b| ≤ |(x f).1 - b|) (gate : ∀ Q, Sight (lower (x g).2 x) col g Q → Gate n (palette col) Q (x g).1) :
    Goto col x g ((x g).1, (x g).2 - 1 / 4) := by
  have hn := tm.n5
  have mg : col g ∈ palette col := mem_palette col g
  have hfg : Foll n (x g).1 := foll_of hn hc hg
  have hx : ∀ β p, Leads x β p → (x p).1 = β := fun β p hp => by rcases homes β p hp with h | h <;> rw [h]
  have key := goto_of (col := col) (i := g) (s := ((x g).1, -(1 / 4))) hn hc fun Q hQ => ?_
  · have e : (((x g).1, -(1 / 4)).1, ((x g).1, -(1 / 4)).2 + (x g).2) = ((x g).1, (x g).2 - 1 / 4) := Prod.ext rfl (by simp only; ring)
    rwa [e] at key
  obtain ⟨v, hv0⟩ : ∃ v, v = (x g).2 := ⟨_, rfl⟩
  have hv := view_pts hQ
  have c1 : ¬ ∃ H, HomeAt n (pts Q (x g).1) H := fun ⟨H, h⟩ => by
    obtain ⟨b, l, hl, hne⟩ := ((homeAt_iff hv).1 h).2.2
    exact hne (hx _ _ hl)
  have c2 : ¬ ∃ h, WaitAt n (pts Q (x g).1) h := fun ⟨H, h⟩ => by
    have := (((waitAt_iff hv).1 h).1 _ _ hl).1
    rw [hx _ _ hl, offs_base (ne_zero hn hodd hl.1)] at this; norm_num at this
  have hT : tidy n Q = Q := tidy_eq fun q hq b' hb' hw => by
    obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
    have hj : Leads x b' j := ⟨hb', hw⟩
    show |(x j).1 - b'| < 1 / 3
    rw [hx _ _ hj, sub_self, abs_zero]; norm_num
  obtain ⟨W, hW⟩ : ∃ W, W = insert (((x g).1, (0 : ℝ)), col g) Q := ⟨_, rfl⟩
  have hI : ∀ q, q ∈ W ↔ ∃ j, q = (((x j).1, (x j).2 - v), col j) := fun q => by
    rw [hW, Finset.mem_insert, hQ q, hv0]
    constructor
    · rintro (rfl | ⟨j, -, rfl⟩)
      · exact ⟨g, by rw [sub_self]⟩
      · exact ⟨j, rfl⟩
    · rintro ⟨j, rfl⟩
      by_cases hj : j = g
      · subst hj; exact .inl (by rw [sub_self])
      · exact .inr ⟨j, hj, rfl⟩
  have m : ∀ j, (((x j).1, (x j).2 - v), col j) ∈ W := fun j => (hI _).2 ⟨j, rfl⟩
  have fol : ∀ j, Foll n (x j).1 → Fol (Equiv.refl _) j := fun j hf => by
    intro hbj
    have hj : Leads x (colOf (Equiv.refl _) j) j := (Settle.lead_iff hn hc).2 ⟨hbj, rfl⟩
    exact tm.not_foll hj hf
  have shift : ∀ k, row (0 - v) k = row 0 k - v := fun k => by unfold row; ring
  have hr : ∀ q ∈ W, Foll n q.1.1 → off (palette col) (0 - v) q = 0 := fun q hq hf => by
    obtain ⟨j, rfl⟩ := (hI q).1 hq
    have h := rows j (fol j hf)
    unfold off
    simp only
    rw [shift, h]; unfold rowOf; ring
  have R := read_rows hr ⟨_, m g, hfg⟩
  have leads : ∀ {b l}, Base n b → l ∈ W → Near l.1.1 b → ∃ j, Leads x b j ∧ l = (((x j).1, (x j).2 - v), col j) := by
    intro b l hb hl hn
    obtain ⟨j, rfl⟩ := (hI l).1 hl
    exact ⟨j, ⟨hb, wide_of_near hn⟩, rfl⟩
  have vg : v = row 0 (rk (palette col) (col g)) := hv0.trans (rows g hg)
  have need : Needs n (palette col) W (0 - v) (x g).1 (col g) b := by
    refine ⟨hl.1, fun q hq hf hcol => ?_, _, m l, by simp only; rw [h0], same, ?_⟩
    · obtain ⟨j, rfl⟩ := (hI q).1 hq
      exact near j (fol j hf) hcol
    · simp only
      rw [shift, h0]
      have : row 0 (rk (palette col) (col g)) < 0 := by unfold row; have : (0 : ℝ) ≤ (rk (palette col) (col g) : ℝ) := Nat.cast_nonneg _; linarith
      intro h
      have h : (0 : ℝ) - v = row 0 (rk (palette col) (col g)) - v := h
      linarith
  have rep : Reply n (palette col) W (x g).1 (col g) (0 - v) ((x g).1, -(1 / 4)) := by
    refine .inr ⟨fun h => h.2 R.2, .inl ⟨⟨⟨_, need⟩, ?_⟩, .inl ⟨⟨fun β hb q hq hw => ?_, fun q hq hf _ => sub_eq_zero.1 (hr q hq hf)⟩,
      .inl ⟨⟨_, need, own⟩, ?_⟩⟩⟩⟩
    · rintro ⟨β, hb, q, hq, hw, hlt, hne⟩
      obtain ⟨j, hj, rfl⟩ := leads hb hq hw
      refine hne ?_
      simp only
      rw [shift, less β j hj hlt]; rfl
    · obtain ⟨j, hj, rfl⟩ := leads hb hq hw
      refine ⟨hx _ _ hj, ?_⟩
      simp only
      rcases homes _ _ hj with h | h
      · exact .inl (by rw [h])
      · exact .inr ⟨rk (palette col) (col j), rk_pos (mem_palette col j), rk_le _ _, by rw [shift, h]; rfl⟩
    · rw [shift, ← vg]; exact Prod.ext rfl (by simp only; ring)
  refine .inr ⟨c1, .inr ⟨c2, .inl ⟨(fol_iff hn hc).1 hg, .inl ⟨gate Q hQ, .inr ⟨?_, .inr ⟨?_, .inl ⟨?_, ?_⟩⟩⟩⟩⟩⟩⟩
  · rw [hT]
    rintro ⟨t', β, hb, q, hq, hw, Ξ, k, ⟨hs, k1, k2, ho, -⟩, -⟩
    obtain ⟨j, hj, rfl⟩ := leads hb (by rw [hW]; exact Finset.mem_insert_of_mem hq) hw
    have h1 := (sig_point (Ξ := Ξ) hn hodd hb (tm.onCol hfg) ho hfg k1 k2).1
    have h2 := congrArg Prod.fst hs
    have h2 : (x j).1 = (sig n (palette col).card β Ξ (x g).1 k).1 := h2
    rw [← h2, hx _ _ hj, offs_base (ne_zero hn hodd hb)] at h1
    exact lt_irrefl _ h1
  · rintro ⟨β, hb, q, hq, hw, hne⟩
    obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
    exact hne (hx _ _ (show Leads x β j from ⟨hb, hw⟩))
  · rw [hT]; exact ⟨col g, mg, _, hW ▸ R.1⟩
  · rw [hT]; exact ⟨col g, mg, 0 - v, hW ▸ R.1, hW ▸ rep⟩

/-- What `g` reads there. -/
theorem views_rows (hn : 5 ≤ n) (hc : Cells x (Equiv.refl _)) (rows : ∀ f, Inner n (x f).1 → (x f).2 = rowOf col 0 f) (nf : ∀ f, Foll n (x f).1 → Inner n (x f).1) (hg : Fol (Equiv.refl _) g) :
    Views col x g (col g) 0 := by
  have z : ∀ f, Foll n (x f).1 → gap col x 0 f = 0 := fun f hf => by unfold gap; rw [rows f (nf f hf), sub_self]
  have o : (x g).2 - row 0 (rk (palette col) (col g)) = 0 := sub_eq_zero.2 (rows g ((fol_iff hn hc).1 hg))
  refine ⟨mem_palette col g, fun f _ hf => ?_, ?_⟩
  · rw [z f hf, abs_zero]; exact ⟨by norm_num, fun h => absurd rfl h⟩
  · rw [o, abs_zero]; exact ⟨by norm_num, fun h => absurd rfl h⟩

end calls

/-! ## 4. Teams with alternating colours -/

section alt

variable {n : ℕ} {L R L' R' : ℝ × ℝ} {h h' : Fin n → ℝ} {b v : ℝ} {i j f : Fin n}

/-- The colours `0 1 0 1 …`, from left to right. -/
def alt (i : Fin n) : Fin 2 := if (i : ℕ) % 2 = 0 then 0 else 1

/-- The places: `L` and `R` for the two leaders, and the height `h f` for the follower `f`. -/
def row2 (L R : ℝ × ℝ) (h : Fin n → ℝ) (i : Fin n) : ℝ × ℝ := if (i : ℕ) = 0 then L else if (i : ℕ) + 1 = n then R else (colOf (Equiv.refl _) i, h i)

theorem alt_zero (h : (i : ℕ) % 2 = 0) : alt i = 0 := ite_eq_left h
theorem alt_one (h : (i : ℕ) % 2 = 1) : alt i = 1 := ite_eq_right (by omega)
theorem alt_iff : alt i = 0 ↔ (i : ℕ) % 2 = 0 := by
  unfold alt; split_ifs with h
  · simp [h]
  · simp [h]

theorem alt_mem (n8 : 8 ≤ n) (a : Fin 2) : a ∈ palette (alt : Fin n → Fin 2) := by
  have h0 := mem_palette (alt : Fin n → Fin 2) ⟨0, by omega⟩
  have h1 := mem_palette (alt : Fin n → Fin 2) ⟨1, by omega⟩
  rw [alt_zero (by rfl)] at h0
  rw [alt_one (by rfl)] at h1
  fin_cases a
  exacts [h0, h1]

theorem alt_pal (n8 : 8 ≤ n) : palette (alt : Fin n → Fin 2) = Finset.univ := Finset.ext fun a => ⟨fun _ => Finset.mem_univ a, fun _ => alt_mem n8 a⟩
theorem alt_card (n8 : 8 ≤ n) : (palette (alt : Fin n → Fin 2)).card = 2 := by rw [alt_pal n8]; rfl
theorem alt_rk0 (n8 : 8 ≤ n) : rk (palette (alt : Fin n → Fin 2)) 0 = 1 := by rw [alt_pal n8]; unfold rk; decide
theorem alt_rk1 (n8 : 8 ≤ n) : rk (palette (alt : Fin n → Fin 2)) 1 = 2 := by rw [alt_pal n8]; unfold rk; decide

theorem alt_two (n8 : 8 ≤ n) : ∃ i j : Fin n, alt i ≠ alt j :=
  ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by rw [alt_zero (by rfl), alt_one (by rfl)]; decide⟩

theorem alt_twice (n8 : 8 ≤ n) (i : Fin n) : ∃ j, j ≠ i ∧ alt j = alt i := by
  have hi := i.isLt
  by_cases h : (i : ℕ) < 2
  · refine ⟨⟨i + 2, by omega⟩, fun e => by have := congrArg Fin.val e; simp only at this; omega, ?_⟩
    unfold alt; simp only [Nat.add_mod_right]
  · refine ⟨⟨i - 2, by omega⟩, fun e => by have := congrArg Fin.val e; simp only at this; omega, ?_⟩
    have : ((i : ℕ) - 2) % 2 = (i : ℕ) % 2 := by omega
    unfold alt; simp only [this]

theorem alt_row (n8 : 8 ≤ n) : ((i : ℕ) % 2 = 0 → rowOf alt 0 i = -(3 / 2)) ∧ ((i : ℕ) % 2 = 1 → rowOf alt 0 i = -(5 / 2)) := by
  constructor <;> intro h
  · show row 0 (rk (palette alt) (alt i)) = _
    rw [alt_zero h, alt_rk0 n8]; unfold row; norm_num
  · show row 0 (rk (palette alt) (alt i)) = _
    rw [alt_one h, alt_rk1 n8]; unfold row; norm_num

variable (n8 : 8 ≤ n) (hodd : ¬ Odd n)

/-- The two end robots. -/
def endl : Fin n := ⟨0, by omega⟩
@[inherit_doc endl] def endr : Fin n := ⟨n - 1, by omega⟩

theorem col_ends : colOf (Equiv.refl _) (endl n8) = -half n ∧ colOf (Equiv.refl _) (endr n8) = half n := by
  constructor
  · show ((0 : ℕ) : ℝ) - half n = _; push_cast; ring
  · show ((n - 1 : ℕ) : ℝ) - half n = _
    rw [Nat.cast_sub (by omega)]; unfold half; push_cast; ring

include n8 in
theorem half_big : 7 / 2 ≤ half n := by
  have : (8 : ℝ) ≤ n := by exact_mod_cast n8
  unfold half; linarith

theorem col_eq : (colOf (Equiv.refl _) i = -half n ↔ (i : ℕ) = 0) ∧ (colOf (Equiv.refl _) i = half n ↔ (i : ℕ) + 1 = n) := by
  have e : colOf (Equiv.refl _) i = (i : ℕ) - ((n : ℝ) - 1) / 2 := rfl
  have e' : half n = ((n : ℝ) - 1) / 2 := rfl
  rw [e, e']
  constructor
  · constructor
    · intro h
      have : ((i : ℕ) : ℝ) = 0 := by linarith
      exact_mod_cast this
    · intro h; rw [h]; push_cast; ring
  · constructor
    · intro h
      have : ((i : ℕ) : ℝ) + 1 = n := by linarith
      exact_mod_cast this
    · intro h
      have : ((i : ℕ) : ℝ) + 1 = n := by exact_mod_cast h
      linarith

include hodd in
theorem fol_alt : Fol (Equiv.refl _) i ↔ (i : ℕ) ≠ 0 ∧ (i : ℕ) + 1 ≠ n := by
  unfold Fol
  rw [base_even hodd, col_eq.1, col_eq.2]
  tauto

theorem row2_l : row2 L R h (endl n8) = L := ite_eq_left rfl
theorem row2_r : row2 L R h (endr n8) = R := by
  have h1 : ((endr n8 : Fin n) : ℕ) = n - 1 := rfl
  unfold row2; rw [h1, ite_eq_right (by omega), ite_eq_left (by omega)]
theorem row2_f (hf : (f : ℕ) ≠ 0 ∧ (f : ℕ) + 1 ≠ n) : row2 L R h f = (colOf (Equiv.refl _) f, h f) := by
  unfold row2; rw [ite_eq_right hf.1, ite_eq_right hf.2]

theorem end_cases (i : Fin n) : i = endl n8 ∨ i = endr n8 ∨ (i : ℕ) ≠ 0 ∧ (i : ℕ) + 1 ≠ n := by
  by_cases h0 : (i : ℕ) = 0
  · exact .inl (Fin.ext h0)
  by_cases h1 : (i : ℕ) + 1 = n
  · exact .inr (.inl (Fin.ext (by show (i : ℕ) = n - 1; omega)))
  · exact .inr (.inr ⟨h0, h1⟩)

theorem up_l {z : ℝ × ℝ} : Function.update (row2 L R h) (endl n8) z = row2 z R h := funext fun i => by
  rcases end_cases n8 i with rfl | rfl | hi
  · rw [Function.update_self, row2_l]
  · rw [Function.update_of_ne (fun e => by have := congrArg Fin.val e; change n - 1 = 0 at this; omega), row2_r, row2_r]
  · rw [Function.update_of_ne (fun e => hi.1 (congrArg Fin.val e)), row2_f hi, row2_f hi]

theorem up_r {z : ℝ × ℝ} : Function.update (row2 L R h) (endr n8) z = row2 L z h := funext fun i => by
  rcases end_cases n8 i with rfl | rfl | hi
  · rw [Function.update_of_ne (fun e => by have := congrArg Fin.val e; change 0 = n - 1 at this; omega), row2_l, row2_l]
  · rw [Function.update_self, row2_r]
  · rw [Function.update_of_ne (fun e => hi.2 (by rw [e]; show n - 1 + 1 = n; omega)), row2_f hi, row2_f hi]

include n8 in
theorem up_f {z : ℝ} (hf : (f : ℕ) ≠ 0 ∧ (f : ℕ) + 1 ≠ n) : Function.update (row2 L R h) f (colOf (Equiv.refl _) f, z) = row2 L R (Function.update h f z) := funext fun i => by
  by_cases e : i = f
  · subst e; rw [Function.update_self, row2_f hf, Function.update_self]
  · rw [Function.update_of_ne e]
    rcases end_cases n8 i with rfl | rfl | hi
    · rw [row2_l, row2_l]
    · rw [row2_r, row2_r]
    · rw [row2_f hi, row2_f hi, Function.update_of_ne e]

/-- The leaders are in their cells. -/
def Ends2 (n : ℕ) (L R : ℝ × ℝ) : Prop := Wide L.1 (-half n) ∧ Wide R.1 (half n)

include n8 in
theorem wide_l {u : ℝ} (h1 : -(1 / 2) ≤ u) (h2 : u < 1 / 3) : Wide (-half n + u) (-half n) :=
  (wide_neg_half (by linarith [half_big n8])).2 ⟨by linarith, by linarith⟩
include n8 in
theorem wide_r {u : ℝ} (h1 : -(1 / 3) < u) (h2 : u ≤ 1 / 2) : Wide (half n + u) (half n) :=
  (wide_half (by linarith [half_big n8])).2 ⟨by linarith, by linarith⟩

include n8 hodd

theorem cells2 (H : Ends2 n L R) : Cells (row2 L R h) (Equiv.refl _) := fun i => by
  rcases end_cases n8 i with rfl | rfl | hi
  · rw [row2_l]
    refine .inl ⟨?_, ?_⟩
    · exact (base_even hodd).2 (.inr (col_ends n8).1)
    · have := (col_ends n8).1; unfold colOf at this; rw [this]; exact H.1
  · rw [row2_r]
    refine .inl ⟨?_, ?_⟩
    · exact (base_even hodd).2 (.inl (col_ends n8).2)
    · have := (col_ends n8).2; unfold colOf at this; rw [this]; exact H.2
  · rw [row2_f hi]
    exact .inr ⟨(fol_alt hodd).2 hi, rfl⟩

omit n8 in
theorem bases : Base n (-half n) ∧ Base n (half n) := ⟨(base_even hodd).2 (.inr rfl), (base_even hodd).2 (.inl rfl)⟩

theorem leads2 {x : Fin n → ℝ × ℝ} (hc : Cells x (Equiv.refl _)) : Leads x (-half n) (endl n8) ∧ Leads x (half n) (endr n8) :=
  ⟨(Settle.lead_iff (by omega) hc).2 ⟨(bases hodd).1, (col_ends n8).1.symm⟩, (Settle.lead_iff (by omega) hc).2 ⟨(bases hodd).2, (col_ends n8).2.symm⟩⟩

theorem lead2 {x : Fin n → ℝ × ℝ} (hc : Cells x (Equiv.refl _)) {β : ℝ} {p : Fin n} (hp : Leads x β p) : (β = -half n ∧ p = endl n8) ∨ (β = half n ∧ p = endr n8) := by
  have L2 := leads2 n8 hodd hc
  rcases (base_even hodd).1 hp.1 with rfl | rfl
  · exact .inr ⟨rfl, Settle.lead_one (by omega) hc hp L2.2⟩
  · exact .inl ⟨rfl, Settle.lead_one (by omega) hc hp L2.1⟩

omit hodd in
theorem offs2 (u : ℝ) : offs (-half n) (-half n + u) = -u ∧ offs (half n) (half n + u) = u := by
  have h0 := half_big n8
  unfold offs
  rw [ite_eq_right (by linarith), ite_eq_right (by linarith), Real.sign_of_neg (by linarith), Real.sign_of_pos (by linarith)]
  constructor <;> ring

theorem team2 (H : Ends2 n L R) (hL : Near L.1 (-half n)) (hR : Near R.1 (half n)) : Team (row2 L R h) alt (Equiv.refl _) := by
  have hc := cells2 (h := h) n8 hodd H
  refine ⟨by omega, fun j => ?_, alt_two n8, alt_twice n8⟩
  rcases hc j with ⟨hb, hw⟩ | h1
  · refine .inl ⟨hb, ?_⟩
    rcases lead2 n8 hodd hc (show Leads _ _ j from ⟨hb, hw⟩) with ⟨e, rfl⟩ | ⟨e, rfl⟩
    · rw [e, row2_l]; exact hL
    · rw [e, row2_r]; exact hR
  · exact .inr h1

omit n8 hodd in
/-- A leader is at most `1/3` above the height of a sound view. -/
theorem lead_top {m : ℕ} {col : Fin n → Fin m} {x : Fin n → ℝ × ℝ} {l : Fin n} {W : GridView m} {Y : ℝ} (hl : Leads x b l) (hV : Shows col x j v W)
    (hX : InService n (palette col) W Y ∨ InFinal n (palette col) W Y) : (x l).2 - v ≤ Y + 1 / 3 := by
  obtain ⟨c, hcS, -⟩ := hV.all l
  have reach : Reach n (palette col) W b Y ((x l).1, (x l).2 - v) → (x l).2 - v ≤ Y + 1 / 3 := by
    rintro (h | ⟨q, -, -, -, ⟨s, s0, s1, -, e2⟩, -⟩)
    · have h : (x l).2 - v = Y := congrArg Prod.snd h
      linarith
    · have e2 : (x l).2 - v - Y = s * ((sigOf n (palette col) b Y q).2 - Y) := e2
      have e3 : (sigOf n (palette col) b Y q).2 - Y = -(Real.sin (ang n (palette col).card b q.1.1 (rk (palette col) q.2)) / 3) := by unfold sigOf sig; ring
      have h1 := Real.neg_one_le_sin (ang n (palette col).card b q.1.1 (rk (palette col) q.2))
      rw [e3] at e2
      nlinarith
  have k0 : ∀ k : ℕ, row Y k ≤ Y := fun k => by unfold row; have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith
  rcases hX with hX | hX
  · exact reach (hX.2.2 b hl.1 _ hcS hl.2)
  · rcases hX.2 b hl.1 _ hcS hl.2 with ⟨-, -, h⟩ | h | ⟨-, -, h, -⟩ | ⟨-, h | ⟨-, -, -, h⟩⟩
    · have h : (x l).2 - v = row Y _ := h
      rw [h]; linarith [k0 (rk (palette col) c)]
    · have h : (x l).2 - v = Y := congrArg Prod.snd h
      linarith
    · have h : (x l).2 - v ≤ Y := h
      linarith
    · exact reach h
    · have h : (x l).2 - v ≤ Y := h
      linarith

omit n8 hodd in
/-- **A leader strictly inside, more than `2/3` lower than another leader**: not sound. -/
theorem blind_apart {m : ℕ} {col : Fin n → Fin m} {x : Fin n → ℝ × ℝ} {b' : ℝ} {l l' : Fin n} {W : GridView m} (hb : b ≠ 0) (hl : Leads x b l) (neg : offs b (x l).1 < 0) (hl' : Leads x b' l')
    (far : (x l).2 + 2 / 3 < (x l').2) (hV : Shows col x j v W) : ¬ Sound n (palette col) W := by
  rintro ⟨-, Y, hX⟩
  have h1 := (abs_le.1 (view_half hb hl neg hV hX).1).1
  have h2 := lead_top hl' hV hX
  linarith

/-- **The gate is open when all followers are on their rows and the leaders on their base columns**, at the height `0`, or on their rows if a follower has their colour. -/
theorem gate_rows {m : ℕ} {col : Fin n → Fin m} {x : Fin n → ℝ × ℝ} {g : Fin n} {Q : GridView m} (hc : Cells x (Equiv.refl _)) (hg : Fol (Equiv.refl _) g)
    (rows : ∀ f, Fol (Equiv.refl _) f → (x f).2 = rowOf col 0 f)
    (homes : ∀ β p, Leads x β p → x p = (β, 0) ∨ x p = (β, rowOf col 0 p) ∧ ∃ f, Fol (Equiv.refl _) f ∧ col f = col p)
    (hQ : Sight (lower (x g).2 x) col g Q) : Gate n (palette col) Q (x g).1 := by
  have hn : 5 ≤ n := by omega
  have shift : ∀ k, row (0 - (x g).2) k = row 0 k - (x g).2 := fun k => by unfold row; ring
  have hx : ∀ β p, Leads x β p → (x p).1 = β := fun β p hp => by rcases homes β p hp with h | ⟨h, -⟩ <;> rw [h]
  set v := (x g).2 with hv
  let F : ℝ × ℝ → Fin m := fun p => if h : ∃ j β, Leads x β j ∧ lower v x j = p then col h.choose else col g
  have hF : ∀ β j, Leads x β j → F (lower v x j) = col j := fun β j hj => by
    have h : ∃ j' β, Leads x β j' ∧ lower v x j' = lower v x j := ⟨j, β, hj, rfl⟩
    have e : F (lower v x j) = col h.choose := dite_eq_left h
    obtain ⟨β', h1, h2⟩ := h.choose_spec
    have h3 := congrArg Prod.fst h2
    have h2 : (x h.choose).1 = (x j).1 := h3
    rw [hx _ _ h1, hx _ _ hj] at h2
    rw [e, Settle.lead_one hn hc (show Leads x β h.choose from h2 ▸ h1) hj]
  have hFm : ∀ p, F p ∈ palette col := fun p => by
    show (dite _ _ _) ∈ _
    split_ifs
    exacts [mem_palette _ _, mem_palette _ _]
  have full : ∀ q, q ∈ Paint n F (insert (((x g).1, (0 : ℝ)), col g) Q) ↔ ∃ j, q = (lower v x j, if Inner n (x j).1 then col j else F (lower v x j)) := fun q => by
    unfold Paint
    rw [Finset.mem_image]
    constructor
    · rintro ⟨p, hp, rfl⟩
      rcases Finset.mem_insert.1 hp with rfl | hp
      · exact ⟨g, by rw [show lower v x g = ((x g).1, 0) from Prod.ext rfl (sub_self _)]⟩
      · obtain ⟨j, -, rfl⟩ := (hQ p).1 hp
        exact ⟨j, rfl⟩
    · rintro ⟨j, rfl⟩
      by_cases hj : j = g
      · subst hj
        exact ⟨_, Finset.mem_insert_self _ _, by rw [show lower v x j = ((x j).1, 0) from Prod.ext rfl (sub_self _)]⟩
      · exact ⟨_, Finset.mem_insert_of_mem (hQ.mem hj), rfl⟩
  have fo : ∀ j, Foll n (x j).1 → Fol (Equiv.refl _) j := fun j hf hbj => by
    have hj : Leads x (colOf (Equiv.refl _) j) j := (Settle.lead_iff hn hc).2 ⟨hbj, rfl⟩
    refine hf _ hbj ?_
    unfold Near; rw [hx _ _ hj, sub_self, abs_zero]; norm_num
  have right : ∀ q ∈ Paint n F (insert (((x g).1, (0 : ℝ)), col g) Q), Foll n q.1.1 → off (palette col) (0 - v) q = 0 := fun q hq hf => by
    obtain ⟨j, rfl⟩ := (full q).1 hq
    have hj := fo j hf
    unfold off
    simp only
    rw [ite_eq_left ((fol_iff hn hc).1 hj), shift]
    show (x j).2 - v - _ = 0
    rw [rows j hj]; unfold rowOf; ring
  refine ⟨col g, mem_palette _ _, F, hFm, fun β hβ q hq hw => ?_, 0 - v, .inr ⟨fun q hq hf => ?_, fun β hβ q hq hw => ?_⟩⟩
  · obtain ⟨j, rfl⟩ := (full q).1 hq
    have e : (x j).1 = β := hx β j ⟨hβ, hw⟩
    show Near (x j).1 β ∧ ¬ Outside β (x j).1
    rw [e]
    refine ⟨by unfold Near; rw [sub_self, abs_zero]; norm_num, ?_⟩
    unfold Outside
    rw [ite_eq_right (ne_zero hn hodd hβ), sub_self, mul_zero]
    exact lt_irrefl _
  · rw [right q hq hf, abs_zero]; exact ⟨by norm_num, fun h => absurd rfl h⟩
  · obtain ⟨j, rfl⟩ := (full q).1 hq
    have hj : Leads x β j := ⟨hβ, hw⟩
    have ni : ¬ Inner n (x j).1 := fun h => h β hβ hw
    rcases homes β j hj with h | ⟨h, f, hf, hfc⟩
    · refine .inr (.inl ?_)
      show ((x j).1, (x j).2 - v) = _
      rw [h]
    · refine .inl ⟨⟨_, (full _).2 ⟨f, rfl⟩, foll_of hn hc hf, ?_⟩, hx β j hj, ?_⟩
      · simp only
        rw [ite_eq_left ((fol_iff hn hc).1 hf), ite_eq_right ni, hF β j hj, hfc]
      · unfold Right
        simp only
        rw [ite_eq_right ni, hF β j hj, shift]
        show (x j).2 - v = _
        rw [h]; rfl

omit n8 hodd in
/-- With all leaders on their base columns a robot that is near no base is no leader. -/
theorem foll_inner {x : Fin n → ℝ × ℝ} (hn : 5 ≤ n) (hc : Cells x (Equiv.refl _)) (home : ∀ β p, Leads x β p → (x p).1 = β) (f : Fin n) (hf : Foll n (x f).1) : Inner n (x f).1 := by
  refine (fol_iff hn hc).1 fun hb => ?_
  have hl : Leads x (colOf (Equiv.refl _) f) f := (Settle.lead_iff hn hc).2 ⟨hb, rfl⟩
  refine hf _ hb ?_
  unfold Near; rw [home _ _ hl, sub_self, abs_zero]; norm_num

end alt

/-! ## 5. Every even team of eight or more robots: `Calm` is reached from a rest -/

section calm

variable {n : ℕ} (n8 : 8 ≤ n) (hodd : ¬ Odd n)

/-- The places with all followers on their rows under `0`. -/
def onRows (L R : ℝ × ℝ) : Fin n → ℝ × ℝ := row2 L R (rowOf alt 0)

theorem onRows_ends {L R : ℝ × ℝ} : onRows L R (endl n8) = L ∧ onRows L R (endr n8) = R := ⟨row2_l n8, row2_r n8⟩

/-- The start: the left leader is a quarter inside, on the row of its colour; the right leader is at `(half n, 0)`. -/
def calm0 (n : ℕ) : Fin n → ℝ × ℝ := onRows (-half n + 1 / 4, -(3 / 2)) (half n, 0)
/-- The places of the last step: the left leader is on its base column. -/
def calm1 (n : ℕ) : Fin n → ℝ × ℝ := onRows (-half n, -(3 / 2)) (half n, 0)
/-- The targets of the last step: the one of the left leader is half a unit outside. -/
def calmT (n : ℕ) : Fin n → ℝ × ℝ := onRows (-half n - 1 / 2, -(3 / 2)) (half n, 0)

/-- The caller of the right leader: the closest follower of its colour. -/
def callR : Fin n := ⟨n - 3, by omega⟩

include n8 hodd

omit hodd in
theorem ends_in {u : ℝ} {y : ℝ} (h1 : -(1 / 2) ≤ u) (h2 : u < 1 / 3) : Ends2 n (-half n + u, y) (half n, 0) :=
  ⟨wide_l n8 h1 h2, by have := wide_r n8 (u := 0) (by norm_num) (by norm_num); rwa [add_zero] at this⟩

omit hodd in
theorem ends_calm : Ends2 n (-half n + 1 / 4, -(3 / 2)) (half n, 0) ∧ Ends2 n (-half n, -(3 / 2)) (half n, 0) ∧ Ends2 n (-half n - 1 / 2, -(3 / 2)) (half n, 0) := by
  refine ⟨ends_in n8 (by norm_num) (by norm_num), ?_, ?_⟩
  · have := ends_in n8 (u := 0) (y := -(3 / 2)) (by norm_num) (by norm_num); rwa [add_zero] at this
  · have := ends_in n8 (u := -(1 / 2)) (y := -(3 / 2)) (by norm_num) (by norm_num); rwa [← sub_eq_add_neg] at this

theorem calm0_cells : Cells (calm0 n) (Equiv.refl _) := cells2 n8 hodd (ends_calm n8).1

omit n8 in
theorem onRows_rows (L R : ℝ × ℝ) (f : Fin n) (hf : Fol (Equiv.refl _) f) : (onRows L R f).2 = rowOf alt 0 f := by
  unfold onRows; rw [row2_f ((fol_alt hodd).1 hf)]

theorem calm_stages : Stage alt (calm0 n) (calm0 n, calm0 n) ∧ Stage alt (calm0 n) (calm0 n, calmT n) ∧ Stage alt (calm0 n) (calm1 n, calmT n) := by
  obtain ⟨E0, E1, ET⟩ := ends_calm n8
  have h0 := half_big n8
  have c0 : Cells (calm0 n) (Equiv.refl _) := cells2 n8 hodd E0
  have c1 : Cells (calm1 n) (Equiv.refl _) := cells2 n8 hodd E1
  have cT : Cells (calmT n) (Equiv.refl _) := cells2 n8 hodd ET
  have L0 := leads2 n8 hodd c0
  have LT := leads2 n8 hodd cT
  have eL0 : calm0 n (endl n8) = (-half n + 1 / 4, -(3 / 2)) := (onRows_ends n8).1
  have eL1 : calm1 n (endl n8) = (-half n, -(3 / 2)) := (onRows_ends n8).1
  have eLT : calmT n (endl n8) = (-half n - 1 / 2, -(3 / 2)) := (onRows_ends n8).1
  have eR0 : calm0 n (endr n8) = (half n, 0) := (onRows_ends n8).2
  have eR1 : calm1 n (endr n8) = (half n, 0) := (onRows_ends n8).2
  have eRT : calmT n (endr n8) = (half n, 0) := (onRows_ends n8).2
  have neg : offs (-half n) (calm0 n (endl n8)).1 < 0 := by rw [eL0, (offs2 n8 _).1]; norm_num
  have out : 0 < offs (-half n) (calmT n (endl n8)).1 := by rw [eLT, sub_eq_add_neg, (offs2 n8 _).1]; norm_num
  have in0 : ∀ β p, Leads (calm0 n) β p → offs β (calm0 n p).1 ≤ 0 := fun β p hp => by
    rcases lead2 n8 hodd c0 hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact neg.le
    · rw [eR0, offs_base (by linarith)]
  refine ⟨⟨c0, in0, fun _ _ _ _ => .inl rfl, .inl ⟨_, _, L0.1, neg⟩, foul_place (j := endl n8) fun S hV => ?_⟩,
    ⟨c0, in0, fun β p hp hb => ?_, .inl ⟨_, _, L0.1, neg⟩, foul_out (by omega) hodd LT.1 out⟩,
    ⟨c1, fun β p hp => ?_, fun β p hp _ => ?_, .inr ⟨fun β p hp => ?_, fun f hf => ?_⟩, foul_out (by omega) hodd LT.1 out⟩⟩
  · exact blind_apart (by linarith) L0.1 neg L0.2 (by rw [eL0, eR0]; norm_num) hV
  · rcases lead2 n8 hodd c0 hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · dsimp only at hb; rw [eL0] at hb; dsimp only at hb; linarith
    · exact .inl (eRT.trans eR0.symm)
  · rcases lead2 n8 hodd c1 hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · dsimp only; rw [eL1, offs_base (by linarith)]
    · dsimp only; rw [eR1, offs_base (by linarith)]
  · rcases lead2 n8 hodd c1 hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine .inr ?_
      dsimp only; rw [eLT]; dsimp only; intro h; linarith
    · exact .inl (eRT.trans eR1.symm)
  · rcases lead2 n8 hodd c1 hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [congrArg Prod.fst eL1, congrArg Prod.fst eR1]
  · have hf := (fol_alt hodd).1 hf
    exact (row2_f hf).trans (row2_f hf).symm

theorem calm_look : Goto alt (calm0 n) (endl n8) (-half n - 1 / 2, -(3 / 2)) := by
  obtain ⟨E0, -, -⟩ := ends_calm n8
  have h0 := half_big n8
  have c0 : Cells (calm0 n) (Equiv.refl _) := cells2 n8 hodd E0
  have L0 := leads2 n8 hodd c0
  have eL0 : calm0 n (endl n8) = (-half n + 1 / 4, -(3 / 2)) := (onRows_ends n8).1
  have eR0 : calm0 n (endr n8) = (half n, 0) := (onRows_ends n8).2
  have neg : offs (-half n) (calm0 n (endl n8)).1 < 0 := by rw [eL0, (offs2 n8 _).1]; norm_num
  have h := look_out (col := alt) (by omega) hodd c0 L0.1 (fun β p hp => ?_) neg.le ⟨_, _, L0.1, neg⟩ ⟨⟨1, by omega⟩, (fol_alt hodd).2 ⟨by simp, by simp only; omega⟩, ?_⟩
    fun v W hV => blind_apart (by linarith) L0.1 neg L0.2 (by rw [eL0, eR0]; norm_num) hV
  · have e : (-half n + Real.sign (-half n) / 2, (calm0 n (endl n8)).2) = (-half n - 1 / 2, -(3 / 2)) := by
      rw [eL0, Real.sign_of_neg (by linarith)]; exact Prod.ext (by simp only; ring) rfl
    rwa [e] at h
  · unfold Near
    rcases lead2 n8 hodd c0 hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [eL0]; simp only; rw [add_sub_cancel_left, abs_of_pos (by norm_num)]; norm_num
    · rw [eR0, sub_self, abs_zero]; norm_num
  · rw [show (calm0 n ⟨1, by omega⟩).2 = _ from onRows_rows hodd _ _ _ ((fol_alt hodd).2 ⟨by simp, by simp only; omega⟩), (alt_row n8).2 (by simp), eL0]
    norm_num

theorem calm_call : Goto alt (calm1 n) (callR n8) ((calm1 n (callR n8)).1, (calm1 n (callR n8)).2 - 1 / 4) := by
  obtain ⟨-, E1, -⟩ := ends_calm n8
  have h0 := half_big n8
  have ev : n % 2 = 0 := Nat.even_iff.1 (Nat.not_odd_iff_even.1 hodd)
  have c1 : Cells (calm1 n) (Equiv.refl _) := cells2 n8 hodd E1
  have L1 := leads2 n8 hodd c1
  have eL1 : calm1 n (endl n8) = (-half n, -(3 / 2)) := (onRows_ends n8).1
  have eR1 : calm1 n (endr n8) = (half n, 0) := (onRows_ends n8).2
  have vg : ((callR n8 : Fin n) : ℕ) = n - 3 := rfl
  have hg : Fol (Equiv.refl _) (callR n8 : Fin n) := (fol_alt hodd).2 ⟨by omega, by omega⟩
  have cg : alt (callR n8 : Fin n) = 1 := alt_one (by omega)
  have cr : alt (endr n8 : Fin n) = 1 := alt_one (by show (n - 1) % 2 = 1; omega)
  have rl : rowOf alt 0 (endl n8 : Fin n) = -(3 / 2) := (alt_row n8).1 rfl
  have tm : Team (calm1 n) alt (Equiv.refl _) := team2 n8 hodd E1 (by unfold Near; simp only; rw [sub_self, abs_zero]; norm_num) (by unfold Near; simp only; rw [sub_self, abs_zero]; norm_num)
  have rows := onRows_rows (n := n) hodd (-half n, -(3 / 2)) (half n, 0)
  have colg : ∀ f, Fol (Equiv.refl _) f → (calm1 n f).1 = ((f : ℕ) : ℝ) - half n := fun f hf => at_col (by omega) c1 hf
  have hh : half n = ((n : ℝ) - 1) / 2 := rfl
  have cn : (((callR n8 : Fin n) : ℕ) : ℝ) = n - 3 := by rw [vg, Nat.cast_sub (by omega)]; norm_num
  refine call_last tm hodd c1 rows (fun β p hp => ?_) (fun β p hp _ => ?_) hg L1.2 eR1 (cr.trans cg.symm) ?_ (fun f hf hc => ?_) fun Q hQ => gate_rows n8 hodd c1 hg rows (fun β p hp => ?_) hQ
  · rcases lead2 n8 hodd c1 hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inr (by rw [eL1, rl])
    · exact .inl eR1
  · rcases lead2 n8 hodd c1 hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [eL1, rl]
    · rename_i h; rw [cr, cg] at h; exact absurd h (lt_irrefl _)
  · rw [colg _ hg, cn]
    exact mul_nonneg (by rw [hh] at h0 ⊢; linarith) (by linarith)
  · have hf' := (fol_alt hodd).1 hf
    have := f.isLt
    have odd : (f : ℕ) % 2 = 1 := by
      by_contra h
      rw [alt_zero (by omega), cg] at hc; exact absurd hc (by decide)
    have le : (f : ℕ) ≤ n - 3 := by omega
    have le' : ((f : ℕ) : ℝ) ≤ n - 3 := by rw [← cn, vg]; exact_mod_cast le
    rw [colg _ hg, colg _ hf, cn, hh, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  · rcases lead2 n8 hodd c1 hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine .inr ⟨by rw [eL1, rl], ⟨2, by omega⟩, (fol_alt hodd).2 ⟨by simp, by simp only; omega⟩, ?_⟩
      rw [alt_zero (by simp), alt_zero (by rfl)]
    · exact .inl eR1

/-- **`Calm` is reached by a run after a rest**, for every even team of eight or more robots (colours `0 1 0 1 …`) and every least move.  The run is admitted, starts at rest in a frame, and has a first last step at `t`, before which the
start is not over.  Both leaders are on their base columns, the target of the left one is outside (case B), and `Calm` holds for every follower `g`, with no exception (`U = ∅`) and with `d = 0`. -/
theorem calm_run {δ : ℝ} (hδ : 0 < δ) : ∃ (r : Run (by omega : 5 ≤ n) (alt_twice n8) δ (calm0 n) (calm0_cells n8 hodd)) (t : ℕ),
    (EAdmitted (axesAt δ) (team (by omega : 5 ≤ n) alt (alt_twice n8) (calm0 n) (calm0_cells n8 hodd)).1 r ∧ Duo r 1 0 (Equiv.refl _) (half n) (-half n) (endr n8) (endl n8) ∧
      SevenLastOutsideOld.RestRooted r 1 0 (half n) (-half n) (endr n8) (endl n8) 0) ∧
    ((∀ s < t, ¬ LastStep r 1 0 s) ∧ LastStep r 1 0 t ∧ (∀ s ≤ t, ¬ Over r 1 0 s) ∧ (plc r 1 0 t (endr n8)).1 = half n ∧ (plc r 1 0 t (endl n8)).1 = -half n ∧ Reads r 1 0 t 0) ∧
    0 < offs (-half n) (tgt r 1 0 t (endl n8)).1 ∧
    ∀ g, Inner n (plc r 1 0 t g).1 → tgt r 1 0 t g = plc r 1 0 t g ∧ Calm r 1 0 (half n) (-half n) (endr n8) (endl n8) g ∅ 0 0 (row 0 2) (-2) t := by
  obtain ⟨S0, S1, S2⟩ := calm_stages n8 hodd
  obtain ⟨-, E1, ET⟩ := ends_calm n8
  have h0 := half_big n8
  have ev : n % 2 = 0 := Nat.even_iff.1 (Nat.not_odd_iff_even.1 hodd)
  have hn : 5 ≤ n := by omega
  have c1 : Cells (calm1 n) (Equiv.refl _) := cells2 n8 hodd E1
  have cT : Cells (calmT n) (Equiv.refl _) := cells2 n8 hodd ET
  have L1 := leads2 n8 hodd c1
  have eL0 : calm0 n (endl n8) = (-half n + 1 / 4, -(3 / 2)) := (onRows_ends n8).1
  have eL1 : calm1 n (endl n8) = (-half n, -(3 / 2)) := (onRows_ends n8).1
  have eLT : calmT n (endl n8) = (-half n - 1 / 2, -(3 / 2)) := (onRows_ends n8).1
  have eR1 : calm1 n (endr n8) = (half n, 0) := (onRows_ends n8).2
  have eRT : calmT n (endr n8) = (half n, 0) := (onRows_ends n8).2
  have fT : ∀ f, Fol (Equiv.refl _) f → calmT n f = calm1 n f := fun f hf => by
    have hf := (fol_alt hodd).1 hf
    exact (row2_f hf).trans (row2_f hf).symm
  have a0 : Via hn (alt_twice n8) δ (calm0 n) (calm0_cells n8 hodd) (calm0 n) (calm0 n) (calm0 n) := Via.zero S0
  have a1 : Via hn (alt_twice n8) δ (calm0 n) (calm0_cells n8 hodd) (calm0 n) (calm0 n) (calmT n) :=
    a0.look hodd (alt_two n8) (endl n8) rfl (calm_look n8 hodd) (by have := cT (endl n8); rwa [eLT] at this) ⟨1, zero_le_one, le_rfl, part_one _ _, .inl rfl⟩ (up_l n8) cT S1
  have a2 : Via hn (alt_twice n8) δ (calm0 n) (calm0_cells n8 hodd) (calm0 n) (calm1 n) (calmT n) :=
    a1.move hodd (endl n8) ⟨1 / 3, by norm_num, by norm_num, by rw [eL0, eLT]; unfold partWay; exact Prod.ext (by simp only; ring) (by simp only; ring)⟩ (up_l n8) S2
  have vg : ((callR n8 : Fin n) : ℕ) = n - 3 := rfl
  have hg : Fol (Equiv.refl _) (callR n8 : Fin n) := (fol_alt hodd).2 ⟨by omega, by omega⟩
  have home : ∀ β p, Leads (calm1 n) β p → (calm1 n p).1 = β := fun β p hp => by
    rcases lead2 n8 hodd c1 hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [congrArg Prod.fst eL1, congrArg Prod.fst eR1]
  obtain ⟨r, t, A, ⟨nl, hL, no⟩, C, -, xt, yt⟩ := a2.reach (b := half n) (b' := -half n) (l := endr n8) (l' := endl n8) hodd (by omega) (alt_two n8) hδ hg (fT _ hg) (calm_call n8 hodd) (c1 _)
    (fun h => by have := congrArg Prod.snd h; simp only at this; linarith) home L1.2 L1.1 (by linarith)
  have rows : ∀ f, Inner n (calm1 n f).1 → (calm1 n f).2 = rowOf alt 0 f := fun f hf => onRows_rows hodd _ _ f ((fol_iff hn c1).2 hf)
  have g0 : ∀ i, Inner n (calm1 n i).1 → gap alt (calm1 n) 0 i = 0 := fun i hi => by unfold gap; rw [rows i hi, sub_self]
  have gT : ∀ i, Inner n (calm1 n i).1 → gap alt (calmT n) 0 i = 0 := fun i hi => by
    have := g0 i hi
    unfold gap at this ⊢; rw [fT i ((fol_iff hn c1).2 hi)]; exact this
  have memR : ∀ f : Fin n, n ≤ 2 * (f : ℕ) ∧ (f : ℕ) + 1 < n → SevenLastHomeWide.Mem (calm1 n) (half n) f := fun f hf => by
    have := (in_right (e := Equiv.refl _) hn hodd).2 hf
    exact ⟨(fol_iff hn c1).1 this.1, by rw [at_col hn c1 this.1]; exact this.2⟩
  refine ⟨r, t, A, ⟨nl, hL, no, by rw [xt, eR1], by rw [xt, eL1], .inl ⟨_, _, C, by rw [xt]; exact views_rows hn c1 rows (foll_inner hn c1 home) hg⟩⟩,
    by rw [yt, eLT, sub_eq_add_neg, (offs2 n8 _).1]; norm_num, fun g hg => ?_⟩
  · rw [xt] at hg
    refine ⟨by rw [xt, yt]; exact fT g ((fol_iff hn c1).2 hg), ⟨by norm_num, fun i hi => ?_, fun i hi => ?_, fun j _ hj => ?_, .inl (by simpa using n8), .inl ⟨callR n8, ?_, ?_⟩, ?_, .inl ?_, fun i hi => ?_, ?_, fun β b0 b1 => .inl ?_, ?_⟩⟩
    · rw [xt] at hi ⊢; show |gap alt (calm1 n) 0 i| ≤ _; rw [g0 i hi, abs_zero]; norm_num
    · rw [xt] at hi; rw [yt]; show _ ≤ gap alt (calmT n) 0 i; rw [gT i hi]; norm_num
    · rw [xt] at hj; rw [yt]; show _ ≤ gap alt (calmT n) 0 j; rw [gT j hj]; norm_num
    · rw [xt]; exact (fol_iff hn c1).1 ‹_›
    · show alt _ = alt _
      rw [alt_one (by omega), alt_one (by show (n - 1) % 2 = 1; omega)]
    · rw [xt]
      refine ⟨callR n8, (⟨n - 2, by omega⟩ : Fin n), memR (callR n8) (by omega), memR (⟨n - 2, by omega⟩ : Fin n) (by simp only; omega), ?_⟩
      show alt _ ≠ alt _
      rw [alt_one (by omega), alt_zero (by simp only; omega)]; decide
    · show _ = row 0 (palette alt).card
      rw [alt_card n8]
    · show _ ≤ rowOf alt 0 i + 1 / 2
      rcases Nat.mod_two_eq_zero_or_one i with h | h
      · rw [(alt_row n8).1 h]; norm_num
      · rw [(alt_row n8).2 h]; norm_num
    · rw [xt, eL1]; norm_num
    · rw [xt, yt, eL1, eLT]
      have e : (partWay ((-half n, -(3 / 2)) : ℝ × ℝ) (-half n - 1 / 2, -(3 / 2)) β).1 = -half n + -(β / 2) := by unfold partWay; simp only; ring
      rw [e, (offs2 n8 _).1]; linarith
    · rw [yt, eRT, offs_base (by linarith)]

omit n8 hodd in
/-- The leaders of a start are at most some `H` above each robot. -/
theorem low_ex {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ} {l l' : Fin w.1.n} : ∃ H : ℝ, SevenLooseBreak.Low r α c H l l' := by
  have h0 : ∀ g, |(plc r α c 0 g).2| ≤ ∑ i, |(plc r α c 0 i).2| := fun g => Finset.single_le_sum (f := fun i => |(plc r α c 0 i).2|) (fun i _ => abs_nonneg _) (Finset.mem_univ g)
  have h1 : 0 ≤ ∑ i, |(plc r α c 0 i).2| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have key : ∀ p g, (plc r α c 0 p).2 ≤ (plc r α c 0 g).2 + 2 * ∑ i, |(plc r α c 0 i).2| := fun p g => by
    have a1 := (abs_le.1 (h0 p)).2
    have a2 := (abs_le.1 (h0 g)).1
    linarith
  exact ⟨2 * ∑ i, |(plc r α c 0 i).2|, by linarith, fun g => ⟨key l g, key l' g⟩⟩

/-- That start is over at some time: `Calm` holds for a follower beside the three exceptions of `SevenLastHomeStrip.over_of_rest`. -/
theorem calm_ends {δ : ℝ} (hδ : 0 < δ) : ∃ (r : Run (by omega : 5 ≤ n) (alt_twice n8) δ (calm0 n) (calm0_cells n8 hodd)) (t u : ℕ),
    EAdmitted (axesAt δ) (team (by omega : 5 ≤ n) alt (alt_twice n8) (calm0 n) (calm0_cells n8 hodd)).1 r ∧ (∀ s < t, ¬ LastStep r 1 0 s) ∧ LastStep r 1 0 t ∧ (∀ s ≤ t, ¬ Over r 1 0 s) ∧ t < u ∧ Over r 1 0 u := by
  obtain ⟨r, t, ⟨hr, D, K⟩, ⟨nl, hL, no, home, home', R⟩, -, S⟩ := calm_run n8 hodd hδ
  have hF := (framed_points (by omega : 5 ≤ n) (calm0_cells n8 hodd)).isFrame
  obtain ⟨H, hH⟩ : ∃ H : ℝ, SevenLooseBreak.Low r 1 0 H (endr n8) (endl n8) := low_ex
  obtain ⟨N, hN⟩ := exists_nat_ge ((H + 6 * (palette (alt : Fin n → Fin 2)).card + 9 + 2 * (δ / 1)) / (δ / 1))
  obtain ⟨J, hJ⟩ := exists_nat_ge ((H + 8 * (palette (alt : Fin n → Fin 2)).card + 10) / (δ / 1))
  have hδ1 : 0 < δ / 1 := by rwa [div_one]
  obtain ⟨T, hE⟩ := epochs_exist hr.2.1 (1 + (J + (N + 2 + 1) + 1)) t
  obtain ⟨E, ⟨hc, -⟩, key⟩ := SevenLastHomeStrip.over_of_rest D hF hH ((div_le_iff₀ hδ1).1 hN) ((div_le_iff₀ hδ1).1 hJ) K (Nat.zero_le t) (fun v _ h => nl v h) home home' hE R
  have hcF : (Finset.univ.filter fun i : Fin n => (i : ℕ) ≠ 0 ∧ (i : ℕ) + 1 ≠ n).card = n - 2 := by
    have e : (Finset.univ.filter fun i : Fin n => (i : ℕ) ≠ 0 ∧ (i : ℕ) + 1 ≠ n) = (Finset.univ.erase (endl n8)).erase (endr n8) := Finset.ext fun i => by
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
      constructor
      · exact fun h => ⟨fun e => h.2 (by rw [e]; show n - 1 + 1 = n; omega), fun e => h.1 (congrArg Fin.val e)⟩
      · exact fun h => ((end_cases n8 i).resolve_left h.2).resolve_left h.1
    rw [e, Finset.card_erase_of_mem, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    · omega
    · refine Finset.mem_erase.2 ⟨fun e => ?_, Finset.mem_univ _⟩
      have := congrArg Fin.val e; change n - 1 = 0 at this; omega
  obtain ⟨g, hg, hgE⟩ : ∃ g ∈ (Finset.univ.filter fun i : Fin n => (i : ℕ) ≠ 0 ∧ (i : ℕ) + 1 ≠ n), g ∉ E := by
    by_contra h
    have h : ∀ g ∈ (Finset.univ.filter fun i : Fin n => (i : ℕ) ≠ 0 ∧ (i : ℕ) + 1 ≠ n), g ∈ E := fun g hg => by
      by_contra h'; exact h ⟨g, hg, h'⟩
    have := Finset.card_le_card (show _ ⊆ E from h)
    rw [hcF] at this
    have hc : E.card ≤ 3 := hc
    omega
  have ig : Inner n (plc r 1 0 t g).1 := (fol_iff (by omega : 5 ≤ n) (D.cells t)).1 ((fol_alt hodd).2 (Finset.mem_filter.1 hg).2)
  obtain ⟨rest, C⟩ := S g ig
  obtain ⟨u, -, hu⟩ := key ∅ g 0 (row 0 2) (-2) hgE (Finset.notMem_empty g) ig rest C
  exact ⟨r, t, u, hr, nl, hL, no, not_le.1 fun h => no u h hu, hu⟩

end calm

/-! ## 6. Every even team of eight or more robots: a far target in case B -/

section far

variable {n : ℕ} (n8 : 8 ≤ n) (hodd : ¬ Odd n)

/-- The signal point of the follower in the column `half n - (i + 1)` for the rank `k`, two colours. -/
theorem sig_r (n8 : 8 ≤ n) (X : ℝ) (i k : ℕ) : sig n 2 (half n) X (half n - ((i : ℝ) + 1)) k =
    (half n - Real.cos ((2 * i + k) * (Real.pi / (2 * n))) / 3, X - Real.sin ((2 * i + k) * (Real.pi / (2 * n))) / 3) := by
  have hi : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  have hn : (n : ℝ) ≠ 0 := by have : (8 : ℝ) ≤ n := by exact_mod_cast n8
                              linarith
  have h1 : |half n - ((i : ℝ) + 1) - half n| = (i : ℝ) + 1 ∧ Real.sign (half n - ((i : ℝ) + 1) - half n) = -1 := by
    rw [show half n - ((i : ℝ) + 1) - half n = -((i : ℝ) + 1) by ring, abs_neg, abs_of_pos hi, Real.sign_of_neg (by linarith)]
    exact ⟨rfl, rfl⟩
  have h2 : ang n 2 (half n) (half n - ((i : ℝ) + 1)) k = (2 * i + k) * (Real.pi / (2 * n)) := by
    unfold ang; rw [h1.1]; push_cast; field_simp; ring
  unfold sig; rw [h2, h1.2]
  exact Prod.ext (by simp only; ring) rfl

/-- The numbers: a third of the cosine and of the sine of `π / n` and of `2 π / n`. -/
def C₁ (n : ℕ) : ℝ := Real.cos (Real.pi / n) / 3
@[inherit_doc C₁] def S₁ (n : ℕ) : ℝ := Real.sin (Real.pi / n) / 3
@[inherit_doc C₁] def C₂ (n : ℕ) : ℝ := Real.cos (2 * (Real.pi / n)) / 3
@[inherit_doc C₁] def S₂ (n : ℕ) : ℝ := Real.sin (2 * (Real.pi / n)) / 3
/-- Where the level through the first signal point crosses the ray to the second one. -/
def T₁ (n : ℕ) : ℝ := 1 / (2 * Real.cos (Real.pi / n))

include n8 in
theorem far_nums : (0 < S₁ n ∧ S₁ n ≤ 1 / 3) ∧ (0 < C₂ n ∧ C₂ n < C₁ n ∧ C₁ n ≤ 1 / 3) ∧ (0 < T₁ n ∧ T₁ n ≤ 1 ∧ T₁ n * S₂ n = S₁ n) ∧ C₁ n ^ 2 + S₁ n ^ 2 = 1 / 9 ∧ C₂ n ^ 2 + S₂ n ^ 2 = 1 / 9 := by
  have p := Real.pi_pos
  have n0 : (8 : ℝ) ≤ n := by exact_mod_cast n8
  have a0 : 0 < Real.pi / n := by positivity
  have a1 : Real.pi / n ≤ Real.pi / 8 := div_le_div_of_nonneg_left p.le (by norm_num) n0
  generalize hA : Real.pi / (n : ℝ) = A at a0 a1
  have e1 : 0 < Real.sin A := Real.sin_pos_of_pos_of_lt_pi a0 (by linarith)
  have e2 : 0 < Real.cos (2 * A) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have e3 : Real.cos (2 * A) < Real.cos A := Real.cos_lt_cos_of_nonneg_of_le_pi a0.le (by linarith) (by linarith)
  have e4 : 1 / 2 ≤ Real.cos A := by rw [← Real.cos_pi_div_three]; exact Real.cos_le_cos_of_nonneg_of_le_pi a0.le (by linarith) (by linarith)
  have e5 := Real.sin_two_mul A
  have e6 := Real.sin_sq_add_cos_sq A
  have e7 := Real.sin_sq_add_cos_sq (2 * A)
  have e8 := Real.cos_le_one A
  have e9 := Real.sin_le_one A
  unfold C₁ S₁ C₂ S₂ T₁
  rw [hA]
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith, by linarith⟩, ⟨by positivity, ?_, ?_⟩, by nlinarith, by nlinarith⟩
  · rw [div_le_one (by linarith)]; linarith
  · rw [e5]; field_simp

/-- The follower that is called wrongly, and the next one of the right half. -/
def f₁ : Fin n := ⟨n - 2, by omega⟩
@[inherit_doc f₁] def f₂ : Fin n := ⟨n - 3, by omega⟩

theorem far_col : colOf (Equiv.refl _) (f₁ n8) = half n - (((0 : ℕ) : ℝ) + 1) ∧ colOf (Equiv.refl _) (f₂ n8) = half n - (((1 : ℕ) : ℝ) + 1) := by
  constructor
  · show ((n - 2 : ℕ) : ℝ) - half n = _
    rw [Nat.cast_sub (by omega)]; unfold half; push_cast; ring
  · show ((n - 3 : ℕ) : ℝ) - half n = _
    rw [Nat.cast_sub (by omega)]; unfold half; push_cast; ring

theorem far_sig (X : ℝ) : sig n 2 (half n) X (colOf (Equiv.refl _) (f₁ n8)) 2 = (half n - C₁ n, X - S₁ n) ∧ sig n 2 (half n) X (colOf (Equiv.refl _) (f₂ n8)) 2 = (half n - C₂ n, X - S₂ n) := by
  have hn : (n : ℝ) ≠ 0 := by have : (8 : ℝ) ≤ n := by exact_mod_cast n8
                              linarith
  rw [(far_col n8).1, (far_col n8).2, sig_r n8, sig_r n8]
  have a1 : (2 * ((0 : ℕ) : ℝ) + ((2 : ℕ) : ℝ)) * (Real.pi / (2 * n)) = Real.pi / n := by push_cast; field_simp; ring
  have a2 : (2 * ((1 : ℕ) : ℝ) + ((2 : ℕ) : ℝ)) * (Real.pi / (2 * n)) = 2 * (Real.pi / n) := by push_cast; field_simp; ring
  rw [a1, a2]
  exact ⟨rfl, rfl⟩

include n8 hodd

theorem fol_f : Fol (Equiv.refl _) (f₁ n8) ∧ Fol (Equiv.refl _) (f₂ n8) :=
  ⟨(fol_alt hodd).2 ⟨by show n - 2 ≠ 0; omega, by show n - 2 + 1 ≠ n; omega⟩, (fol_alt hodd).2 ⟨by show n - 3 ≠ 0; omega, by show n - 3 + 1 ≠ n; omega⟩⟩

theorem in_f : In (Equiv.refl _) (half n) (f₁ n8) ∧ In (Equiv.refl _) (half n) (f₂ n8) :=
  ⟨(in_right (by omega) hodd).2 ⟨by show n ≤ 2 * (n - 2); omega, by show n - 2 + 1 < n; omega⟩, (in_right (by omega) hodd).2 ⟨by show n ≤ 2 * (n - 3); omega, by show n - 3 + 1 < n; omega⟩⟩

theorem alt_f : alt (f₁ n8) = 0 ∧ alt (f₂ n8) = 1 := by
  have ev : n % 2 = 0 := Nat.even_iff.1 (Nat.not_odd_iff_even.1 hodd)
  exact ⟨alt_zero (by show (n - 2) % 2 = 0; omega), alt_one (by show (n - 3) % 2 = 1; omega)⟩

/-- **The right leader at the signal point that sends its first follower to the second row**, while the second follower is on the second row: not sound for the true colours, wherever the first follower is. -/
theorem blind_wrong {x : Fin n → ℝ × ℝ} (tm : Team x alt (Equiv.refl _)) (hc : Cells x (Equiv.refl _)) (hR : x (endr n8) = (half n - C₁ n, -S₁ n)) (h2 : (x (f₂ n8)).2 = -(5 / 2))
    {j : Fin n} (hj : j = endl n8 ∨ j = endr n8) {v : ℝ} {W : GridView 2} (hV : Shows alt x j v W) : ¬ Sound n (palette (alt : Fin n → Fin 2)) W := by
  obtain ⟨⟨s0, s1⟩, ⟨c0, c1, c2⟩, -, n1, n2⟩ := far_nums n8
  have hn : 5 ≤ n := by omega
  have hh := half_big n8
  have hb0 : half n ≠ 0 := by linarith
  have hl := (leads2 n8 hodd hc).2
  have e1 : (x (endr n8)).1 = half n - C₁ n := by rw [hR]
  have e2 : (x (endr n8)).2 = -S₁ n := by rw [hR]
  have neg : offs (half n) (x (endr n8)).1 < 0 := by rw [e1, sub_eq_add_neg, (offs2 n8 _).2]; linarith
  have nj : ∀ f, Fol (Equiv.refl _) f → f ≠ j := fun f hf e => by
    have := (fol_alt hodd).1 hf
    rcases hj with rfl | rfl
    · exact this.1 (by rw [e]; rfl)
    · exact this.2 (by rw [e]; show n - 1 + 1 = n; omega)
  have mm := shown hn hc hV (fol_f n8 hodd).2 (nj _ (fol_f n8 hodd).2)
  have R3 : ∀ Y, row Y (rk (palette (alt : Fin n → Fin 2)) (alt (f₂ n8))) = Y - 5 / 2 := fun Y => by rw [(alt_f n8 hodd).2, alt_rk1 n8]; unfold row; norm_num
  rintro ⟨-, Y, hX⟩
  obtain ⟨h1, h3⟩ := view_half hb0 hl neg hV hX
  rw [e2, abs_le] at h1
  have eY : 0 - v = Y := by
    rcases h3 _ mm (foll_of hn hc (fol_f n8 hodd).2) with (h4 | h4) | h4
    · have h4 : (x (f₂ n8)).2 - v = Y := h4
      rw [h2] at h4; linarith [h1.1, h1.2]
    · have h4 : (x (f₂ n8)).2 - v = row Y (rk (palette (alt : Fin n → Fin 2)) (alt (f₂ n8))) := h4
      rw [R3, h2] at h4; linarith
    · have h5 := desc_sig hn hc hl (in_f n8 hodd).2 hV rfl h4
      have h5 : ((x (endr n8)).1, (x (endr n8)).2 - v) = sig n (palette (alt : Fin n → Fin 2)).card (half n) Y (colOf (Equiv.refl _) (f₂ n8)) (rk (palette (alt : Fin n → Fin 2)) (alt (f₂ n8))) := h5
      rw [(alt_f n8 hodd).2, alt_rk1 n8, alt_card n8, (far_sig n8 Y).2] at h5
      have h6 := congrArg Prod.fst h5
      simp only at h6
      rw [e1] at h6; linarith
  have reach : ¬ Reach n (palette (alt : Fin n → Fin 2)) W (half n) Y ((x (endr n8)).1, (x (endr n8)).2 - v) := by
    rintro (h4 | ⟨q, hq, hf, ho, ⟨s, t0, t1, h4, h5⟩, -⟩)
    · have h4 := congrArg Prod.fst h4
      simp only at h4
      rw [e1] at h4; linarith
    obtain ⟨k, hk, hkc⟩ := hV.back q hq
    have hq1 : q.1.1 = (x k).1 := by rw [hk]
    rw [hq1] at hf ho
    have hkf : Fol (Equiv.refl _) k := fun hbj => tm.not_foll ((Settle.lead_iff hn hc).2 ⟨hbj, rfl⟩) hf
    have hq2 : q.2 = alt k := hkc ((fol_iff hn hc).1 hkf) (nj k hkf)
    rw [at_col hn hc hkf] at ho
    obtain ⟨k1, k2⟩ := (in_right (e := Equiv.refl _) hn hodd).1 ⟨hkf, ho⟩
    have k1 : n ≤ 2 * (k : ℕ) := k1
    have k2 : (k : ℕ) + 1 < n := k2
    obtain ⟨i, hi⟩ : ∃ i : ℕ, (k : ℕ) + (i + 2) = n := ⟨n - k - 2, by omega⟩
    have ck : colOf (Equiv.refl _) k = half n - ((i : ℝ) + 1) := by
      have : ((k : ℕ) : ℝ) + ((i : ℝ) + 2) = n := by exact_mod_cast hi
      show ((k : ℕ) : ℝ) - half n = _
      unfold half; linarith
    obtain ⟨κ, hκ⟩ : ∃ κ, κ = rk (palette (alt : Fin n → Fin 2)) (alt k) := ⟨_, rfl⟩
    have so : sigOf n (palette (alt : Fin n → Fin 2)) (half n) Y q = (half n - Real.cos ((2 * i + κ) * (Real.pi / (2 * n))) / 3, Y - Real.sin ((2 * i + κ) * (Real.pi / (2 * n))) / 3) := by
      unfold sigOf; rw [hq1, hq2, at_col hn hc hkf, alt_card n8, ck, ← hκ, sig_r n8]
    have κ1 : 1 ≤ κ ∧ κ ≤ 2 := by rw [hκ]; exact ⟨rk_pos (mem_palette _ _), (rk_le _ _).trans (alt_card n8).le⟩
    generalize hθ : (2 * (i : ℝ) + κ) * (Real.pi / (2 * n)) = θ at so
    rw [so] at h4 h5
    simp only at h4 h5
    rw [e1] at h4
    rw [e2] at h5
    have h4 : C₁ n = s * (Real.cos θ / 3) := by linarith
    have h5 : S₁ n = s * (Real.sin θ / 3) := by linarith
    have h6 : s ^ 2 = 1 := by
      have := Real.sin_sq_add_cos_sq θ
      rw [h4, h5] at n1
      linear_combination 9 * n1 - s ^ 2 * this
    have h7 : s = 1 := by nlinarith
    rw [h7, one_mul] at h4
    have p := Real.pi_pos
    have n0 : (8 : ℝ) ≤ n := by exact_mod_cast n8
    have h8 : Real.cos (Real.pi / n) = Real.cos θ := by unfold C₁ at h4; linarith
    have q0 : 0 < Real.pi / (2 * n) := by positivity
    have e : Real.pi / n = 2 * (Real.pi / (2 * n)) := by field_simp
    have e' : Real.pi = 2 * n * (Real.pi / (2 * n)) := by field_simp
    have ile : 2 * (i : ℝ) + κ ≤ 2 * n := by
      have : 2 * i + κ ≤ 2 * n := by omega
      exact_mod_cast this
    have h9 := Real.injOn_cos (show Real.pi / n ∈ Set.Icc 0 Real.pi from ⟨by positivity, by rw [e]; nth_rw 2 [e']; exact mul_le_mul_of_nonneg_right (by linarith) q0.le⟩)
      (show θ ∈ Set.Icc 0 Real.pi from ⟨by rw [← hθ]; positivity, by rw [← hθ]; nth_rw 2 [e']; exact mul_le_mul_of_nonneg_right ile q0.le⟩) h8
    rw [e, ← hθ] at h9
    have h10 : (2 : ℝ) = 2 * i + κ := mul_right_cancel₀ q0.ne' h9
    have h11 : 2 = 2 * i + κ := by exact_mod_cast h10
    have i0 : i = 0 := by omega
    have ev : n % 2 = 0 := Nat.even_iff.1 (Nat.not_odd_iff_even.1 hodd)
    have : κ = 1 := by rw [hκ, alt_zero (by omega), alt_rk0 n8]
    omega
  obtain ⟨c, hcS, -⟩ := hV.all (endr n8)
  have ne : (x (endr n8)).1 ≠ half n := by rw [e1]; intro h; linarith
  rcases hX with hX | hX
  · exact reach (hX.2.2 _ hl.1 _ hcS hl.2)
  · rcases hX.2 _ hl.1 _ hcS hl.2 with ⟨-, h, -⟩ | h | ⟨h, -⟩ | ⟨-, h | ⟨-, h, -⟩⟩
    · exact ne h
    · exact ne (congrArg Prod.fst h)
    · exact ne h
    · exact reach h
    · exact ne h

/-- The heights of the followers: all on their rows; the follower `f₁` at `0`; the target of `f₁` one below its row. -/
def h₁ : Fin n → ℝ := rowOf alt 0
@[inherit_doc h₁] def h₀ : Fin n → ℝ := Function.update (rowOf alt 0) (f₁ n8) 0
@[inherit_doc h₁] def h₂ : Fin n → ℝ := Function.update (rowOf alt 0) (f₁ n8) (-(5 / 2))

/-- The places of the right leader: at the wrong signal point, and on the ray of `f₂`. -/
def wrong (n : ℕ) : ℝ × ℝ := (half n - C₁ n, -S₁ n)
@[inherit_doc wrong] def ray (n : ℕ) : ℝ × ℝ := (half n - T₁ n * C₂ n, -S₁ n)

/-- The start of the run. -/
def far0 : Fin n → ℝ × ℝ := row2 (-half n, 0) (wrong n) (h₀ n8)

omit hodd in
theorem far_pos : (0 < T₁ n * C₂ n ∧ T₁ n * C₂ n < C₁ n) ∧ T₁ n * C₂ n < 1 / 3 := by
  obtain ⟨-, ⟨c0, c1, c2⟩, ⟨t0, t1, -⟩, -⟩ := far_nums n8
  have : T₁ n * C₂ n ≤ C₂ n := by nlinarith
  exact ⟨⟨by positivity, by linarith⟩, by linarith⟩

omit hodd in
theorem ends_far {L R : ℝ × ℝ} (hL : L = (-half n, 0) ∨ L = (-half n - 1 / 2, 0)) (hR : R = wrong n ∨ R = ray n ∨ R = (half n, 0)) : Ends2 n L R := by
  obtain ⟨-, ⟨c0, c1, c2⟩, -⟩ := far_nums n8
  obtain ⟨⟨p0, p1⟩, p2⟩ := far_pos n8
  constructor
  · rcases hL with rfl | rfl
    · have := wide_l n8 (u := 0) (by norm_num) (by norm_num); rwa [add_zero] at this
    · have := wide_l n8 (u := -(1 / 2)) (by norm_num) (by norm_num); rwa [← sub_eq_add_neg] at this
  · rcases hR with rfl | rfl | rfl
    · have hS : -(1 / 3 : ℝ) < -C₁ n := by
        obtain ⟨⟨s0, -⟩, -, -, n1, -⟩ := far_nums n8
        nlinarith
      have := wide_r n8 (u := -C₁ n) hS (by linarith); rwa [← sub_eq_add_neg] at this
    · have := wide_r n8 (u := -(T₁ n * C₂ n)) (by linarith) (by linarith); rwa [← sub_eq_add_neg] at this
    · have := wide_r n8 (u := 0) (by norm_num) (by norm_num); rwa [add_zero] at this

omit hodd in
theorem near_far {L R : ℝ × ℝ} (hL : L = (-half n, 0)) (hR : R = wrong n ∨ R = ray n ∨ R = (half n, 0)) : Near L.1 (-half n) ∧ Near R.1 (half n) := by
  have hw := (ends_far n8 (.inl hL) hR).2
  have h0 := half_big n8
  obtain ⟨-, ⟨c0, c1, c2⟩, -⟩ := far_nums n8
  obtain ⟨⟨p0, p1⟩, p2⟩ := far_pos n8
  have hw := (wide_half (by linarith)).1 hw
  refine ⟨by rw [hL]; unfold Near; simp only; rw [sub_self, abs_zero]; norm_num, ?_⟩
  unfold Near
  rw [abs_lt]
  refine ⟨hw.1, ?_⟩
  rcases hR with rfl | rfl | rfl <;> [unfold wrong; unfold ray; skip] <;> simp only <;> linarith

/-- The states of the run while the right leader is strictly inside. -/
theorem stage_in {L' R R' : ℝ × ℝ} {k k' : Fin n → ℝ} {yl : Fin n → ℝ × ℝ} (hL' : L' = (-half n, 0) ∨ L' = (-half n - 1 / 2, 0)) (hR : R = wrong n ∨ R = ray n)
    (hy : Cells (row2 L' R' k') (Equiv.refl _)) (bad : L' = (-half n - 1 / 2, 0) ∨ R = wrong n ∧ k (f₂ n8) = -(5 / 2)) : Stage alt yl (row2 (-half n, 0) R k, row2 L' R' k') := by
  have h0 := half_big n8
  have E := ends_far n8 (.inl rfl) (hR.imp_right .inl)
  have hc := cells2 (h := k) n8 hodd E
  have L0 := leads2 n8 hodd hc
  obtain ⟨-, ⟨c0, c1, c2⟩, -⟩ := far_nums n8
  obtain ⟨⟨p0, p1⟩, p2⟩ := far_pos n8
  have eL : row2 (-half n, 0) R k (endl n8) = (-half n, 0) := row2_l n8
  have eR : row2 (-half n, 0) R k (endr n8) = R := row2_r n8
  have eL' : row2 L' R' k' (endl n8) = L' := row2_l n8
  have neg : offs (half n) (row2 (-half n, 0) R k (endr n8)).1 < 0 := by
    rw [eR]
    rcases hR with rfl | rfl
    · unfold wrong; rw [sub_eq_add_neg, (offs2 n8 _).2]; linarith
    · unfold ray; rw [sub_eq_add_neg, (offs2 n8 _).2]; linarith
  refine ⟨hc, fun β p hp => ?_, fun β p hp hb => ?_, .inl ⟨_, _, L0.2, neg⟩, ?_⟩
  · dsimp only
    rcases lead2 n8 hodd hc hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [eL, offs_base (by linarith)]
    · exact neg.le
  · dsimp only at hb ⊢
    rcases lead2 n8 hodd hc hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [eL, eL']
      refine hL'.imp id fun h => ?_
      rw [h]; dsimp only; intro h; linarith
    · rw [hb, offs_base (by linarith)] at neg; exact absurd neg (lt_irrefl _)
  · rcases bad with rfl | ⟨rfl, h2⟩
    · exact foul_out (by omega) hodd (leads2 n8 hodd hy).1 (by dsimp only; rw [eL', sub_eq_add_neg, (offs2 n8 _).1]; norm_num)
    · have nr := near_far n8 rfl (.inl rfl)
      refine foul_place (j := endr n8) fun S hV => blind_wrong n8 hodd (team2 n8 hodd E nr.1 nr.2) hc eR ?_ (.inr rfl) hV
      rw [row2_f ((fol_alt hodd).1 (fol_f n8 hodd).2)]; exact h2

theorem heights : h₁ (f₁ n8) = -(3 / 2) ∧ h₁ (f₂ n8) = -(5 / 2) ∧ h₀ n8 (f₂ n8) = -(5 / 2) ∧ h₀ n8 (f₁ n8) = 0 ∧ h₂ n8 (f₁ n8) = -(5 / 2) := by
  have ev : n % 2 = 0 := Nat.even_iff.1 (Nat.not_odd_iff_even.1 hodd)
  have ne : f₂ n8 ≠ f₁ n8 := fun e => by have := congrArg Fin.val e; change n - 3 = n - 2 at this; omega
  have a2 : rowOf alt 0 (f₂ n8) = -(5 / 2) := (alt_row n8).2 (by show (n - 3) % 2 = 1; omega)
  refine ⟨(alt_row n8).1 (by show (n - 2) % 2 = 0; omega), a2, ?_, Function.update_self .., Function.update_self ..⟩
  unfold h₀; rw [Function.update_of_ne ne]; exact a2

/-- The follower `f₁` obeys the signal, whatever its own colour is. -/
theorem far_look1 : Goto alt (far0 n8) (f₁ n8) (colOf (Equiv.refl _) (f₁ n8), -(5 / 2)) := fun Q s hQ hG => by
  have hn : 5 ≤ n := by omega
  have E := ends_far n8 (.inl rfl) (.inl rfl)
  have hc : Cells (far0 n8) (Equiv.refl _) := cells2 n8 hodd E
  have L0 := leads2 n8 hodd hc
  have F1 := (fol_alt hodd).1 (fol_f n8 hodd).1
  have e1 : far0 n8 (f₁ n8) = (colOf (Equiv.refl _) (f₁ n8), 0) := (row2_f F1).trans (Prod.ext rfl (heights n8 hodd).2.2.2.1)
  have eR : far0 n8 (endr n8) = wrong n := row2_r n8
  have eL : far0 n8 (endl n8) = (-half n, 0) := row2_l n8
  have other : ∀ f, Fol (Equiv.refl _) f → f ≠ f₁ n8 → (far0 n8 f).2 = rowOf alt 0 f := fun f hf hne => by
    have : far0 n8 f = _ := row2_f ((fol_alt hodd).1 hf)
    rw [this]; exact Function.update_of_ne hne _ _
  let κ : Fin n → Fin 2 := Function.update alt (f₁ n8) 1
  have κ1 : κ (f₁ n8) = 1 := Function.update_self ..
  have κ2 : ∀ j, j ≠ f₁ n8 → κ j = alt j := fun j hj => Function.update_of_ne hj _ _
  have good : ∀ f, Fol (Equiv.refl _) f → (far0 n8 f).2 = 0 ∨ (far0 n8 f).2 = row 0 (rk (palette alt) (κ f)) := fun f hf => by
    by_cases h : f = f₁ n8
    · left; rw [h, e1]
    · right; rw [κ2 f h]; exact other f hf h
  have F1' : (⟨1, by omega⟩ : Fin n) ≠ f₁ n8 := fun e => by have := congrArg Fin.val e; change 1 = n - 2 at this; omega
  have T : Post (Equiv.refl _) alt κ 0 (far0 n8) := by
    refine ⟨hc, fun j => alt_mem n8 _, ⟨⟨2, by omega⟩, f₁ n8, (fol_alt hodd).2 ⟨by simp, by simp only; omega⟩, (fol_f n8 hodd).1, ?_⟩, fun b hb => ?_⟩
    · rw [κ1, κ2 _ (fun e => by have := congrArg Fin.val e; change 2 = n - 2 at this; omega), alt_zero (by simp)]; decide
    · rcases (base_even hodd).1 hb with rfl | rfl
      · refine ⟨endr n8, f₁ n8, 1, L0.2, (in_f n8 hodd).1, zero_le_one, le_rfl, ?_, fun f hf hlt => ?_, fun f hf => good f hf.1⟩
        · rw [eR, κ1, alt_rk1 n8, alt_card n8, (far_sig n8 0).1, zero_sub]
          exact (onWay_one _ _ _).symm
        · have h : f ≠ f₁ n8 := fun e => by rw [e] at hlt; exact lt_irrefl _ hlt
          rw [κ2 f h]; exact other f hf.1 h
      · refine ⟨endl n8, ⟨1, by omega⟩, 0, L0.1, (in_left hn hodd).2 ?_, le_rfl, zero_le_one, ?_, fun f hf _ => ?_, fun f hf => good f hf.1⟩
        · constructor
          · show 0 < 1; norm_num
          · show 2 * 1 < n; omega
        · rw [eL]; exact (onWay_zero _ _ _).symm
        · have h : f ≠ f₁ n8 := fun e => by
            have := ((in_left hn hodd).1 hf).2
            rw [e] at this
            have : 2 * (n - 2) < n := this
            omega
          rw [κ2 f h]; exact other f hf.1 h
  have H : SevenPoor.Called (Equiv.refl _) alt (far0 n8) (half n) (f₁ n8) 0 2 := by
    refine ⟨(bases hodd).2, (in_f n8 hodd).1, by norm_num, by rw [alt_card n8], ⟨endr n8, L0.2, ?_⟩, fun g hg hb => ?_⟩
    · rw [eR, alt_card n8, (far_sig n8 0).1, zero_sub]; rfl
    · have := good g hb.1
      rw [κ2 g hg] at this
      exact this
  have r2 : row 0 2 = -(5 / 2) := by unfold row; norm_num
  rw [called_step hn hodd hc H (by rw [r2, e1]; norm_num) (by rw [e1]) hQ (T.gate hn hodd κ2 hQ) hG, r2, e1]
  exact Prod.ext rfl (by simp only; ring)

/-- The bad views of both leaders when `f₁` has gone to its row. -/
theorem far_out {L : ℝ × ℝ} (_ : L = (-half n, 0)) : Goto alt (row2 L (wrong n) h₁) (endl n8) (-half n - 1 / 2, 0) ∧ Goto alt (row2 L (wrong n) h₁) (endr n8) (half n + 1 / 2, -S₁ n) := by
  subst L
  have h0 := half_big n8
  obtain ⟨⟨s0, s1⟩, ⟨c0, c1, c2⟩, -⟩ := far_nums n8
  have E := ends_far n8 (.inl rfl) (.inl rfl)
  have hc := cells2 (h := h₁) n8 hodd E
  have L0 := leads2 n8 hodd hc
  have nr := near_far n8 rfl (.inl rfl)
  have tm := team2 (h := h₁) n8 hodd E nr.1 nr.2
  have eL : row2 (-half n, 0) (wrong n) h₁ (endl n8) = (-half n, 0) := row2_l n8
  have eR : row2 (-half n, 0) (wrong n) h₁ (endr n8) = wrong n := row2_r n8
  have e2 : (row2 (-half n, 0) (wrong n) h₁ (f₂ n8)).2 = -(5 / 2) := by rw [row2_f ((fol_alt hodd).1 (fol_f n8 hodd).2)]; exact (heights n8 hodd).2.1
  have neg : offs (half n) (row2 (-half n, 0) (wrong n) h₁ (endr n8)).1 < 0 := by rw [eR]; unfold wrong; rw [sub_eq_add_neg, (offs2 n8 _).2]; linarith
  have near : ∀ β p, Leads (row2 (-half n, 0) (wrong n) h₁) β p → Near (row2 (-half n, 0) (wrong n) h₁ p).1 β := fun β p hp => tm.lead_near hp
  have g1 := look_out (col := alt) (by omega) hodd hc L0.1 near (by rw [eL, offs_base (by linarith)]) ⟨_, _, L0.2, neg⟩ ⟨f₂ n8, (fol_f n8 hodd).2, by rw [e2, eL]; norm_num⟩
    fun v W hV => blind_wrong n8 hodd tm hc eR e2 (.inl rfl) hV
  have g2 := look_out (col := alt) (by omega) hodd hc L0.2 near neg.le ⟨_, _, L0.2, neg⟩ ⟨f₂ n8, (fol_f n8 hodd).2, by rw [e2, eR]; unfold wrong; simp only; linarith⟩
    fun v W hV => blind_wrong n8 hodd tm hc eR e2 (.inr rfl) hV
  rw [eL, Real.sign_of_neg (by linarith)] at g1
  rw [eR, Real.sign_of_pos (by linarith)] at g2
  refine ⟨?_, g2⟩
  rwa [show (-half n + -1 / 2, ((-half n, (0 : ℝ)) : ℝ × ℝ).2) = (-half n - 1 / 2, 0) from Prod.ext (by simp only; ring) rfl] at g1

/-- **On the ray of `f₂`, with all followers on their rows, the right leader goes home.** -/
theorem far_home : Goto alt (row2 (-half n, 0) (ray n) h₁) (endr n8) (half n, 0) := by
  have hn : 5 ≤ n := by omega
  have h0 := half_big n8
  obtain ⟨⟨s0, s1⟩, ⟨c0, c1, c2⟩, ⟨t0, t1, t2⟩, n1, n2⟩ := far_nums n8
  obtain ⟨⟨p0, p1⟩, p2⟩ := far_pos n8
  have E := ends_far n8 (.inl rfl) (.inr (.inl rfl))
  have hc := cells2 (h := h₁) n8 hodd E
  have L0 := leads2 n8 hodd hc
  have nr := near_far n8 rfl (.inr (.inl rfl))
  have tm := team2 (h := h₁) n8 hodd E nr.1 nr.2
  have eL : row2 (-half n, 0) (ray n) h₁ (endl n8) = (-half n, 0) := row2_l n8
  have eR : row2 (-half n, 0) (ray n) h₁ (endr n8) = ray n := row2_r n8
  have rows : ∀ f, Fol (Equiv.refl _) f → (row2 (-half n, 0) (ray n) h₁ f).2 = rowOf alt 0 f := fun f hf => by rw [row2_f ((fol_alt hodd).1 hf)]; rfl
  have T : Post (Equiv.refl (Fin n)) alt alt 0 (row2 (-half n, 0) (ray n) h₁) := by
    refine ⟨hc, fun j => mem_palette _ _, ⟨f₁ n8, f₂ n8, (fol_f n8 hodd).1, (fol_f n8 hodd).2, by rw [(alt_f n8 hodd).1, (alt_f n8 hodd).2]; decide⟩, fun b hb => ?_⟩
    rcases (base_even hodd).1 hb with rfl | rfl
    · refine ⟨endr n8, f₂ n8, T₁ n, L0.2, (in_f n8 hodd).2, t0.le, t1, ?_, fun f hf _ => rows f hf.1, fun f hf => .inr (rows f hf.1)⟩
      rw [eR, (alt_f n8 hodd).2, alt_rk1 n8, alt_card n8, (far_sig n8 0).2]
      unfold ray onWay
      exact Prod.ext (by simp only; ring) (by simp only; linear_combination t2)
    · refine ⟨endl n8, ⟨1, by omega⟩, 0, L0.1, (in_left hn hodd).2 ?_, le_rfl, zero_le_one, ?_, fun f hf _ => rows f hf.1, fun f hf => .inr (rows f hf.1)⟩
      · constructor
        · show 0 < 1; norm_num
        · show 2 * 1 < n; omega
      · rw [eL]; exact (onWay_zero _ _ _).symm
  have on : offs (half n) (row2 (-half n, 0) (ray n) h₁ (endr n8)).1 = -(T₁ n * C₂ n) := by rw [eR]; unfold ray; rw [sub_eq_add_neg, (offs2 n8 _).2]
  obtain ⟨d, h1, -, hT⟩ := goto_ex (col := alt) hn hc (endr n8)
  have hW : ¬ ∃ H, WaitX (row2 (-half n, 0) (ray n) (h₁ : Fin n → ℝ)) H := fun ⟨H, h⟩ => by have := (h.1 _ _ L0.2).1; rw [on] at this; linarith
  have hH : ¬ ∃ H, HomeX (row2 (-half n, 0) (ray n) (h₁ : Fin n → ℝ)) H := fun ⟨H, h⟩ => by have := (h.2.1 _ _ L0.2).1.1; rw [on] at this; linarith
  have nl : ∀ j, Fol (Equiv.refl _) j → j ≠ endr n8 := fun j hj e => ((fol_alt hodd).1 hj).2 (by rw [e]; show n - 1 + 1 = n; omega)
  have hI : InService n (palette (alt : Fin n → Fin 2)) (SevenSeenInside.seenBy alt (row2 (-half n, 0) (ray n) h₁) (endr n8) 1) 0 := T.service hn hodd (fun q hq => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
      exact ⟨j, rfl, fun hj => ite_eq_right (nl j hj)⟩)
    fun j => ⟨_, Finset.mem_image.2 ⟨j, Finset.mem_univ j, rfl⟩, fun hj => ite_eq_right (nl j hj)⟩
  have ne : (row2 (-half n, 0) (ray n) h₁ (endr n8)).1 ≠ half n := fun e => by rw [e, offs_base (by linarith)] at on; linarith
  have rows' : ∀ f, Foll n (row2 (-half n, 0) (ray n) h₁ f).1 → (row2 (-half n, 0) (ray n) h₁ f).2 = rowOf alt 0 f := fun f hf =>
    rows f fun hbj => tm.not_foll ((Settle.lead_iff hn hc).2 ⟨hbj, rfl⟩) hf
  have f1 := foll_of hn hc (fol_f n8 hodd).1
  obtain ⟨zt, β, b0, b1, ez, hd, hzt⟩ := SevenSeenOver.lead_go tm hodd L0.2 hT hH hW (fun b l hl => (T.near hn hodd hl).2) (alt_mem n8 1)
    (SevenServiceFirst.final_of_rows tm L0.2 hI rows') ⟨f₁ n8, f1, by unfold gap; rw [rows' _ f1, sub_self]⟩
  have e : zt = (half n, 0) := by
    rcases hzt with ⟨-, h⟩ | ⟨h, -⟩
    exacts [h, absurd h ne]
  have eβ : β = 1 := by
    refine hd.resolve_right fun h' => ?_
    rw [ez, e, eR] at h'
    have h' : (1 : ℝ) ^ 2 ≤ (half n - T₁ n * C₂ n + β * (half n - (half n - T₁ n * C₂ n)) - (half n - T₁ n * C₂ n)) ^ 2 + (-S₁ n + β * (0 - -S₁ n) - -S₁ n) ^ 2 := by
      unfold Service.sqDist partWay ray at h'
      exact h'
    have e2 : (half n - T₁ n * C₂ n + β * (half n - (half n - T₁ n * C₂ n)) - (half n - T₁ n * C₂ n)) ^ 2 + (-S₁ n + β * (0 - -S₁ n) - -S₁ n) ^ 2 = β ^ 2 * ((T₁ n * C₂ n) ^ 2 + S₁ n ^ 2) := by ring
    rw [e2] at h'
    have b2 : β ^ 2 ≤ 1 := pow_le_one₀ b0 b1
    have q1 : (T₁ n * C₂ n) ^ 2 + S₁ n ^ 2 ≤ 2 / 9 := by nlinarith
    have q2 : 0 ≤ (T₁ n * C₂ n) ^ 2 + S₁ n ^ 2 := by positivity
    nlinarith
  rw [ez, eβ, part_one, e] at h1
  exact h1

/-- **The last signal to the left leader** from its closest follower. -/
theorem far_call : Goto alt (row2 (-half n, 0) (half n, 0) h₁) (⟨2, by omega⟩ : Fin n) (colOf (Equiv.refl _) (⟨2, by omega⟩ : Fin n), -(3 / 2) - 1 / 4) := by
  have hn : 5 ≤ n := by omega
  have h0 := half_big n8
  have E := ends_far n8 (.inl rfl) (.inr (.inr rfl))
  have hc := cells2 (h := h₁) n8 hodd E
  have L0 := leads2 n8 hodd hc
  have nr := near_far n8 rfl (.inr (.inr rfl))
  have tm := team2 (h := h₁) n8 hodd E nr.1 nr.2
  have eL : row2 (-half n, 0) (half n, 0) h₁ (endl n8) = (-half n, 0) := row2_l n8
  have eR : row2 (-half n, 0) (half n, 0) h₁ (endr n8) = (half n, 0) := row2_r n8
  have rows : ∀ f, Fol (Equiv.refl _) f → (row2 (-half n, 0) (half n, 0) h₁ f).2 = rowOf alt 0 f := fun f hf => by rw [row2_f ((fol_alt hodd).1 hf)]; rfl
  have hg : Fol (Equiv.refl _) (⟨2, by omega⟩ : Fin n) := (fol_alt hodd).2 ⟨by simp, by simp only; omega⟩
  have cg : alt (⟨2, by omega⟩ : Fin n) = 0 := alt_zero (by simp)
  have homes : ∀ β p, Leads (row2 (-half n, 0) (half n, 0) h₁) β p → row2 (-half n, 0) (half n, 0) h₁ p = (β, 0) := fun β p hp => by
    rcases lead2 n8 hodd hc hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [eL, eR]
  have eg : row2 (-half n, 0) (half n, 0) h₁ (⟨2, by omega⟩ : Fin n) = (colOf (Equiv.refl _) (⟨2, by omega⟩ : Fin n), -(3 / 2)) :=
    (row2_f ((fol_alt hodd).1 hg)).trans (Prod.ext rfl ((alt_row n8).1 (by simp)))
  have col : ∀ f : Fin n, colOf (Equiv.refl _) f - -half n = ((f : ℕ) : ℝ) := fun f => by show ((f : ℕ) : ℝ) - half n - -half n = _; ring
  have key := call_last (g := (⟨2, by omega⟩ : Fin n)) tm hodd hc rows (fun β p hp => .inl (homes β p hp)) (fun β p hp h => ?_) hg L0.1 eL ((alt_zero rfl).trans cg.symm) ?_ (fun f hf hfc => ?_)
    fun Q hQ => gate_rows n8 hodd hc hg rows (fun β p hp => .inl (homes β p hp)) hQ
  · rwa [eg] at key
  · rw [cg] at h; exact absurd h (Fin.not_lt_zero _)
  · rw [eg]
    have : colOf (Equiv.refl _) (⟨2, by omega⟩ : Fin n) = 2 - half n := by show ((2 : ℕ) : ℝ) - half n = _; norm_num
    unfold Own; simp only; rw [this]; nlinarith
  · rw [at_col hn hc hg, at_col hn hc hf, col, col, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
    have hf' := (fol_alt hodd).1 hf
    have : (f : ℕ) % 2 = 0 := alt_iff.1 (hfc.trans cg)
    exact_mod_cast (show 2 ≤ (f : ℕ) by omega)

theorem far0_cells : Cells (far0 n8) (Equiv.refl _) := cells2 n8 hodd (ends_far n8 (.inl rfl) (.inl rfl))

/-- **The state at `t` of the runs of `far_all`**: places, both leaders at their bases on the height `0` and all followers on their rows; targets, the left leader `1/2` outside on its height and the follower `f₁` one below its row. -/
def farP : Fin n → ℝ × ℝ := row2 (-half n, 0) (half n, 0) h₁
@[inherit_doc farP] def farT : Fin n → ℝ × ℝ := row2 (-half n - 1 / 2, 0) (half n, 0) (h₂ n8)

/-- **`far_all` with its state at `t` written out**: the places are `farP` and the targets `farT`. -/
theorem far_state : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∃ (r : Run (by omega : 5 ≤ n) (alt_twice n8) δ (far0 n8) (far0_cells n8 hodd)) (t : ℕ),
    ((EAdmitted (axesAt δ) (team (by omega : 5 ≤ n) alt (alt_twice n8) (far0 n8) (far0_cells n8 hodd)).1 r ∧ Duo r 1 0 (Equiv.refl _) (half n) (-half n) (endr n8) (endl n8) ∧
      SevenLastOutsideOld.RestRooted r 1 0 (half n) (-half n) (endr n8) (endl n8) 0) ∧
    ((∀ s < t, ¬ LastStep r 1 0 s) ∧ LastStep r 1 0 t ∧ (∀ s ≤ t, ¬ Over r 1 0 s) ∧ (plc r 1 0 t (endr n8)).1 = half n ∧ (plc r 1 0 t (endl n8)).1 = -half n ∧ Reads r 1 0 t 0) ∧
    0 < offs (-half n) (tgt r 1 0 t (endl n8)).1 ∧
    (∀ j, Inner n (plc r 1 0 t j).1 → gap alt (plc r 1 0 t) 0 j = 0) ∧
    Free (plc r 1 0 t) alt (half n) (-half n) (endr n8) (endl n8) (f₁ n8) ∧ gap alt (tgt r 1 0 t) 0 (f₁ n8) = -1 ∧
    (∀ X, |gap alt (plc r 1 0 t) X (f₁ n8)| ≤ 1 / 4 → gap alt (tgt r 1 0 t) X (f₁ n8) ≤ -(3 / 4)) ∧
    ∀ X d F M, ¬ SevenLastHomeFew.Margin r 1 0 (half n) (-half n) (endr n8) (endl n8) X d F M t ∧ ¬ SevenLastHomeFew.Margin r 1 0 (-half n) (half n) (endl n8) (endr n8) X d F M t) ∧
    plc r 1 0 t = farP ∧ tgt r 1 0 t = farT n8 := by
  have hn : 5 ≤ n := by omega
  have h0 := half_big n8
  obtain ⟨⟨s0, s1⟩, ⟨c0, c1, c2⟩, -⟩ := far_nums n8
  obtain ⟨⟨p0, p1⟩, p2⟩ := far_pos n8
  obtain ⟨k1, k2, k3, k4, k5⟩ := heights n8 hodd
  have F1 := (fol_alt hodd).1 (fol_f n8 hodd).1
  refine ⟨C₁ n - T₁ n * C₂ n, by linarith, fun δ hδ hδ' => ?_⟩
  obtain ⟨yl, hyl⟩ : ∃ yl, yl = row2 (-half n - 1 / 2, 0) (half n, 0) (h₂ n8) := ⟨_, rfl⟩
  have cel : ∀ {L R : ℝ × ℝ} {k : Fin n → ℝ}, (L = (-half n, 0) ∨ L = (-half n - 1 / 2, 0)) → (R = wrong n ∨ R = ray n ∨ R = (half n, 0)) → Cells (row2 L R k) (Equiv.refl _) :=
    fun hL hR => cells2 n8 hodd (ends_far n8 hL hR)
  have colR : ∀ {R : ℝ × ℝ}, (R = wrong n ∨ R = ray n ∨ R = (half n, 0)) → FCol n ((endr n8 : Fin n) : ℕ) R.1 := fun {R} hR => by
    have := cel (k := h₁) (.inl rfl) hR (endr n8); rwa [row2_r n8] at this
  have colL : FCol n ((endl n8 : Fin n) : ℕ) (-half n - 1 / 2) := by
    have := cel (k := h₁) (.inr rfl) (.inl rfl) (endl n8); rwa [row2_l n8] at this
  have colR' : FCol n ((endr n8 : Fin n) : ℕ) (half n + 1 / 2) := by
    refine .inl ⟨?_, ?_⟩
    · exact (base_even hodd).2 (.inl (col_ends n8).2)
    · have h := (col_ends n8).2
      have h : (((endr n8 : Fin n) : ℕ) : ℝ) - half n = half n := h
      rw [h]; exact wide_r n8 (by norm_num) (by norm_num)
  let V := Via hn (alt_twice n8) δ (far0 n8) (far0_cells n8 hodd) yl
  have e0 : far0 n8 (f₁ n8) = (colOf (Equiv.refl _) (f₁ n8), 0) := (row2_f F1).trans (Prod.ext rfl k4)
  have a0 : V (far0 n8) (far0 n8) := Via.zero (stage_in n8 hodd (.inl rfl) (.inl rfl) (cel (.inl rfl) (.inl rfl)) (.inr ⟨rfl, k3⟩))
  have u1 : Function.update (h₀ n8) (f₁ n8) (-(5 / 2)) = h₂ n8 := Function.update_idem _ _ _
  have u2 : Function.update (h₀ n8) (f₁ n8) (-(3 / 2)) = h₁ := by
    unfold h₀; rw [Function.update_idem, ← k1]; exact Function.update_eq_self _ _
  have a1 : V (far0 n8) (row2 (-half n, 0) (wrong n) (h₂ n8)) :=
    a0.look hodd (alt_two n8) (f₁ n8) rfl (far_look1 n8 hodd) (.inr ⟨(fol_f n8 hodd).1, rfl⟩) ⟨1, zero_le_one, le_rfl, part_one _ _, .inl rfl⟩
      ((up_f n8 F1).trans (by rw [u1])) (cel (.inl rfl) (.inl rfl)) (stage_in n8 hodd (.inl rfl) (.inl rfl) (cel (.inl rfl) (.inl rfl)) (.inr ⟨rfl, k3⟩))
  have a2 : V (row2 (-half n, 0) (wrong n) h₁) (row2 (-half n, 0) (wrong n) (h₂ n8)) :=
    a1.move hodd (f₁ n8) (z := (colOf (Equiv.refl _) (f₁ n8), -(3 / 2))) ⟨3 / 5, by norm_num, by norm_num, by
        rw [e0, row2_f F1, k5]; unfold partWay; exact Prod.ext (by simp only; ring) (by simp only; ring)⟩
      ((up_f n8 F1).trans (by rw [u2])) (stage_in n8 hodd (.inl rfl) (.inl rfl) (cel (.inl rfl) (.inl rfl)) (.inr ⟨rfl, k2⟩))
  have a3 : V (row2 (-half n, 0) (wrong n) h₁) (row2 (-half n - 1 / 2, 0) (wrong n) (h₂ n8)) :=
    a2.look hodd (alt_two n8) (endl n8) ((row2_l n8).trans (row2_l n8).symm) (far_out n8 hodd rfl).1 colL ⟨1, zero_le_one, le_rfl, part_one _ _, .inl rfl⟩ (up_l n8) (cel (.inr rfl) (.inl rfl))
      (stage_in n8 hodd (.inr rfl) (.inl rfl) (cel (.inr rfl) (.inl rfl)) (.inl rfl))
  have a4 : V (row2 (-half n, 0) (wrong n) h₁) (row2 (-half n - 1 / 2, 0) (ray n) (h₂ n8)) := by
    refine a3.look hodd (alt_two n8) (endr n8) ((row2_r n8).trans (row2_r n8).symm) (far_out n8 hodd rfl).2 colR' ⟨(C₁ n - T₁ n * C₂ n) / (C₁ n + 1 / 2), div_nonneg (by linarith) (by linarith), ?_, ?_, .inr ?_⟩
      (up_r n8) (cel (.inr rfl) (.inr (.inl rfl))) (stage_in n8 hodd (.inr rfl) (.inl rfl) (cel (.inr rfl) (.inr (.inl rfl))) (.inl rfl))
    · rw [div_le_one (by linarith)]; linarith
    · rw [row2_r n8]
      have : C₁ n + 1 / 2 ≠ 0 := by linarith
      unfold partWay wrong ray
      refine Prod.ext ?_ (by simp only; ring)
      simp only
      rw [show half n + 1 / 2 - (half n - C₁ n) = C₁ n + 1 / 2 by ring, div_mul_cancel₀ _ this]; ring
    · rw [row2_r n8]
      have : Service.sqDist (wrong n) (ray n) = (C₁ n - T₁ n * C₂ n) ^ 2 := by unfold Service.sqDist wrong ray; simp only; ring
      rw [this]; exact pow_le_pow_left₀ hδ.le hδ' 2
  have a5 : V (row2 (-half n, 0) (ray n) h₁) (row2 (-half n - 1 / 2, 0) (ray n) (h₂ n8)) :=
    a4.move hodd (endr n8) ⟨1, zero_le_one, le_rfl, (part_one _ _).trans (row2_r n8)⟩ (up_r n8) (stage_in n8 hodd (.inr rfl) (.inr rfl) (cel (.inr rfl) (.inr (.inl rfl))) (.inl rfl))
  have a6 : V (row2 (-half n, 0) (ray n) h₁) yl :=
    a5.look hodd (alt_two n8) (endr n8) ((row2_r n8).trans (row2_r n8).symm) (far_home n8 hodd) (colR (.inr (.inr rfl))) ⟨1, zero_le_one, le_rfl, part_one _ _, .inl rfl⟩ ((up_r n8).trans hyl.symm)
      (by rw [hyl]; exact cel (.inr rfl) (.inr (.inr rfl))) (by rw [hyl]; exact stage_in n8 hodd (.inr rfl) (.inr rfl) (cel (.inr rfl) (.inr (.inr rfl))) (.inl rfl))
  have hc : Cells (row2 (-half n, 0) (half n, 0) h₁) (Equiv.refl _) := cel (.inl rfl) (.inr (.inr rfl))
  have L0 := leads2 n8 hodd hc
  have eL : row2 (-half n, 0) (half n, 0) h₁ (endl n8) = (-half n, 0) := row2_l n8
  have eR : row2 (-half n, 0) (half n, 0) h₁ (endr n8) = (half n, 0) := row2_r n8
  have yL : yl (endl n8) = (-half n - 1 / 2, 0) := by rw [hyl]; exact row2_l n8
  have yR : yl (endr n8) = (half n, 0) := by rw [hyl]; exact row2_r n8
  have home : ∀ β p, Leads (row2 (-half n, 0) (half n, 0) h₁) β p → (row2 (-half n, 0) (half n, 0) h₁ p).1 = β := fun β p hp => by
    rcases lead2 n8 hodd hc hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [congrArg Prod.fst eL, congrArg Prod.fst eR]
  have a7 : V (row2 (-half n, 0) (half n, 0) h₁) yl := by
    refine a6.move hodd (endr n8) ⟨1, zero_le_one, le_rfl, (part_one _ _).trans yR⟩ (up_r n8) ⟨hc, fun β p hp => ?_, fun β p hp _ => ?_, .inr ⟨home, fun f _ => rfl⟩, ?_⟩
    · dsimp only; rw [home β p hp, offs_base (ne_zero hn hodd hp.1)]
    · dsimp only
      rcases lead2 n8 hodd hc hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine .inr ?_
        rw [yL]; dsimp only; intro h; linarith
      · exact .inl (yR.trans eR.symm)
    · exact foul_out hn hodd (leads2 n8 hodd (by rw [hyl]; exact cel (.inr rfl) (.inr (.inr rfl)))).1 (by dsimp only; rw [yL, sub_eq_add_neg, (offs2 n8 _).1]; norm_num)
  have hg : Fol (Equiv.refl _) (⟨2, by omega⟩ : Fin n) := (fol_alt hodd).2 ⟨by simp, by simp only; omega⟩
  have g1 : (⟨2, by omega⟩ : Fin n) ≠ f₁ n8 := fun e => by have := congrArg Fin.val e; change 2 = n - 2 at this; omega
  have eg : row2 (-half n, 0) (half n, 0) h₁ (⟨2, by omega⟩ : Fin n) = (colOf (Equiv.refl _) (⟨2, by omega⟩ : Fin n), -(3 / 2)) :=
    (row2_f ((fol_alt hodd).1 hg)).trans (Prod.ext rfl ((alt_row n8).1 (by simp)))
  have yg : yl (⟨2, by omega⟩ : Fin n) = row2 (-half n, 0) (half n, 0) h₁ (⟨2, by omega⟩ : Fin n) := by
    rw [hyl, row2_f ((fol_alt hodd).1 hg), row2_f ((fol_alt hodd).1 hg)]
    exact Prod.ext rfl (Function.update_of_ne g1 _ _)
  obtain ⟨r, t, A, ⟨nl, hL, no⟩, C, -, xt, yt⟩ := Via.reach (b := half n) (b' := -half n) (l := endr n8) (l' := endl n8) hodd (by omega) (alt_two n8) hδ a7 hg yg (far_call n8 hodd) (.inr ⟨hg, rfl⟩)
    (fun h => by rw [eg] at h; have := congrArg Prod.snd h; simp only at this; linarith) home L0.2 L0.1 (by linarith)
  have rows : ∀ f, Inner n (row2 (-half n, 0) (half n, 0) h₁ f).1 → (row2 (-half n, 0) (half n, 0) h₁ f).2 = rowOf alt 0 f := fun f hf => by
    rw [row2_f ((fol_alt hodd).1 ((fol_iff hn hc).2 hf))]; rfl
  have i1 : Inner n (row2 (-half n, 0) (half n, 0) h₁ (f₁ n8)).1 := (fol_iff hn hc).1 (fol_f n8 hodd).1
  have r1 : rowOf alt 0 (f₁ n8) = -(3 / 2) := k1
  have p1 : (row2 (-half n, 0) (half n, 0) h₁ (f₁ n8)).2 = -(3 / 2) := (rows _ i1).trans r1
  have y1 : (yl (f₁ n8)).2 = -(5 / 2) := by rw [hyl, row2_f F1]; exact k5
  have far : ∀ X, |gap alt (row2 (-half n, 0) (half n, 0) h₁) X (f₁ n8)| ≤ 1 / 4 → gap alt yl X (f₁ n8) ≤ -(3 / 4) := fun X h => by
    have := (abs_le.1 h).2
    unfold gap at this ⊢
    rw [p1] at this; rw [y1]; linarith
  refine ⟨r, t, ⟨A, ⟨nl, hL, no, by rw [xt, eR], by rw [xt, eL], .inl ⟨_, _, C, by rw [xt]; exact views_rows hn hc rows (foll_inner hn hc home) hg⟩⟩, by rw [yt, yL, sub_eq_add_neg, (offs2 n8 _).1]; norm_num,
    fun j hj => ?_, ?_, ?_, fun X h => ?_, fun X d F M => ⟨fun S => ?_, fun S => ?_⟩⟩, xt, yt.trans hyl⟩
  · rw [xt] at hj ⊢; show gap alt _ 0 j = 0; unfold gap; rw [rows j hj, sub_self]
  · rw [xt]
    refine ⟨i1, fun h => ?_, fun h => ?_⟩
    · have h : alt (f₁ n8) = alt (endr n8) := h.1
      have ev : n % 2 = 0 := Nat.even_iff.1 (Nat.not_odd_iff_even.1 hodd)
      rw [(alt_f n8 hodd).1, alt_one (by show (n - 1) % 2 = 1; omega)] at h
      exact absurd h (by decide)
    · have h := h.2 (⟨2, by omega⟩ : Fin n) ((fol_iff hn hc).1 hg) ((alt_zero (by simp)).trans (alt_zero rfl).symm)
      have h : |(row2 (-half n, 0) (half n, 0) h₁ (f₁ n8)).1 - -half n| ≤ |(row2 (-half n, 0) (half n, 0) h₁ (⟨2, by omega⟩ : Fin n)).1 - -half n| := h
      have col : ∀ f : Fin n, colOf (Equiv.refl _) f - -half n = ((f : ℕ) : ℝ) := fun f => by show ((f : ℕ) : ℝ) - half n - -half n = _; ring
      rw [at_col hn hc hg, at_col hn hc (fol_f n8 hodd).1, col, col, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)] at h
      have h : n - 2 ≤ 2 := by exact_mod_cast h
      omega
  · rw [yt]; show gap alt yl 0 (f₁ n8) = -1
    unfold gap; rw [y1, r1]; norm_num
  · rw [xt] at h; rw [yt]; exact far X h
  all_goals
    have := S.near (f₁ n8) (by rw [xt]; exact i1)
    rw [xt, yt] at this
    have h1 := far X this.1
    have h2 : -(1 / 4) ≤ gap alt yl X (f₁ n8) := (abs_le.1 this.2).1
    linarith

/-- **Every even team of eight or more robots, case B, a far old target.**  Colours `0 1 0 1 …`.  For every small least move there is an admitted run from a rest in a frame with a first last step at `t`, before which the start is not over,
both leaders exactly on their base columns at `t`, and the target of the left leader outside.  The robot that looks reads the height `0`, and all followers are exactly on their rows under it.  The follower `f₁`, next to the right leader, is
free, and its target is `1` below its row.  So under every `X` with near places that target is `3/4` or more below its row, and `Margin` holds for no parameters, for neither order of the leaders. -/
theorem far_all : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∃ (r : Run (by omega : 5 ≤ n) (alt_twice n8) δ (far0 n8) (far0_cells n8 hodd)) (t : ℕ),
    (EAdmitted (axesAt δ) (team (by omega : 5 ≤ n) alt (alt_twice n8) (far0 n8) (far0_cells n8 hodd)).1 r ∧ Duo r 1 0 (Equiv.refl _) (half n) (-half n) (endr n8) (endl n8) ∧
      SevenLastOutsideOld.RestRooted r 1 0 (half n) (-half n) (endr n8) (endl n8) 0) ∧
    ((∀ s < t, ¬ LastStep r 1 0 s) ∧ LastStep r 1 0 t ∧ (∀ s ≤ t, ¬ Over r 1 0 s) ∧ (plc r 1 0 t (endr n8)).1 = half n ∧ (plc r 1 0 t (endl n8)).1 = -half n ∧ Reads r 1 0 t 0) ∧
    0 < offs (-half n) (tgt r 1 0 t (endl n8)).1 ∧
    (∀ j, Inner n (plc r 1 0 t j).1 → gap alt (plc r 1 0 t) 0 j = 0) ∧
    Free (plc r 1 0 t) alt (half n) (-half n) (endr n8) (endl n8) (f₁ n8) ∧ gap alt (tgt r 1 0 t) 0 (f₁ n8) = -1 ∧
    (∀ X, |gap alt (plc r 1 0 t) X (f₁ n8)| ≤ 1 / 4 → gap alt (tgt r 1 0 t) X (f₁ n8) ≤ -(3 / 4)) ∧
    ∀ X d F M, ¬ SevenLastHomeFew.Margin r 1 0 (half n) (-half n) (endr n8) (endl n8) X d F M t ∧ ¬ SevenLastHomeFew.Margin r 1 0 (-half n) (half n) (endl n8) (endr n8) X d F M t := by
  obtain ⟨δ₀, h0, h⟩ := far_state n8 hodd
  exact ⟨δ₀, h0, fun δ h1 h2 => (h δ h1 h2).imp fun _ h => h.imp fun _ h => h.1⟩

end far

end SevenLastHomeLeast

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
