module

public import MobilityMatters.Survey.Separation.Async.SevenLastManyTrue
public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOld

@[expose] public section

/-!
# Even teams, case C: followers called by a leader away from its base column

Hub task 7752, after 7713 (`SevenLastManyTrue.lean`) and 7736 (`SevenLastHomeOld.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189,
for robots without memory in the asynchronous scheduler (ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result: the hypothesis
`home` of `SevenLastManyTrue.keel_later` (followers are called only while all leaders are on their base columns) cannot be discharged in case C: it is false there, and C1 is reached from rest by a run in which
every pending follower was called by a leader away from home.  C1 in full and C2 with the true colour are OPEN.  No case of `SevenLastManyTrue.RootLeft` is closed here.**

## Results

1. **`home` is false in case C** (`home_false`, `home_false_old`), any even team.  A call made while all leaders are on their base columns is a last step, by the definition of `LastStep`.  So before the first
   last step every call is made with a leader off its base column (`call_off`).  In case C some follower is pending at the first last step `t`, and it was called before `t`.
2. **C1 is reached from rest** (`root_reached`), eight robots, two colours, every least move `0 < δ ≤ 1/50`: an admitted run from idle robots, `RestRooted` at time `0`, with its first last step at a time `t` at
   which all leaders are at home with their targets, follower `4` is called with its true colour, the four followers `1`, `2`, `5`, `6` have old targets, and all of `RemainsMany` holds with the alternative C1.
   Each of the four was called by a leader away from home.  So neither `home` nor a contradiction with C1 can be had from a rest at the root.

## The run

Robots `0` to `7` from left to right, bases `-7/2` and `7/2`, colours `1 0 0 1 1 0 0 1`; the rows under the level `0` are `-3/2` (colour `0`) and `-5/2` (colour `1`).  All followers start at height `0`.  The right
leader starts at height `1/2`, off its base column, and dives.  Where it crosses the signal point that shows rank `2` to follower `6`, it is seen by `6`, which takes the target `-5/2` in place of `-3/2`.  Then the
leader goes level outwards and crosses such a point of follower `5` in the same way.  Then it waits at the signal point of `4`, calls it truly, and goes home.  The left leader, which waited on the ray of follower
`1`, does the same with `1`, `2`, `3`.  The followers `1`, `2`, `5`, `6` stop at `-3/2`, on their true rows, with the target `-5/2` still to be reached.  Now all followers are on their rows and both leaders are at
home; `4` looks, reads the level `0`, and starts the next level: the last step.

## Status

`D : Duo` is an admitted run of an even team with its two leaders.  *No last step* is `first`: there is none from `v` (from `u` in `home_false_old`) to `t`, `t` not counted.  `F : Renewed` at `t` from `v`: each
follower with a target off its height at `t` looked in `[v, t)`.  *Pending* is `hi` and `old`: `i` is a follower and its target is not its place at `t`.

| Statement | Hypotheses | Status |
|---|---|---|
| `call_off` | `hL` (no last step at `t`), `hc` (some `g` is called at `t`) | PROVED here, from the definition |
| `pending_off` | `D`, No last step, `F`, Pending | PROVED here, over time |
| **`home_false`** | `D`, `t₀ ≤ v`, `t ≤ T`, No last step, `F`, Pending: not all calls from `t₀` to `T` are made with the leaders at home | PROVED here, over time |
| **`home_false_old`** | `D`, `K : OldRooted` at `u`, `u ≤ t`, No last step from `u`, Pending: every call from the `s₀` of `OldRooted` to `t` has a leader away from home, and `i` has such a call | PROVED here, over time |
| **`root_reached`** | `0 < δ ≤ 1/50`; eight robots, the colours `hue`, the start `first` | PROVED here: a run is given |
| `to_last`, `half_one`, `half_two` | the same: the run up to the last look, and its two halves | PROVED here |
| `Comes.zero`, `Comes.move`, `Comes.look` | the state before is reached (`a : Comes`), the places before and after (`hp`, `hg` or `hy`, `hx'`, `hc`), and the states after are `Now`; `Comes.move`: `h`, a point on the way of `i`; `Comes.look`: `i` idle, `hd : Dest` (what its look gives), `hcd` (the new target is in its cell), `h` (the place `z`, used by the next move, is on the way and is the target or at least `δ` away) | PROVED here |
| `d1`, `d3`, ..., `d31` | none; one look of the run each (the number is the event) | PROVED here |
| `look_call`, `look_far`, `look_home`, `look_break`, `look_final`, `dest_ex` | one state with `Post` (or `Cells`), the place of the looking robot and the heights in its half | PROVED here, one view |
| `late_step`, `look_last`, `late_views`, `read_of` | none for the first three (the state `late`); `read_of`: all followers seen are on their rows, and one is seen | PROVED here, one view |
| `off_iff`, `late_C1`, `late_remains`, `late_kept` | `ex`, `ey` (the state at `t` is `late` with the targets `late'`); `late_remains` also `e0` (`4` is a follower at time `0`); `late_kept` also `S : Side` | PROVED here, one state |
| `now_open`, `no_last` | `h : Now` (a state of the run); `no_last` also `h' : Now` at `t + 1` and `hr` (a look moves nobody and is made by an idle robot) | PROVED here, one state |
| `now_side`, `now_quiet`, `now_in`, `now_on`, `not_clean`, `two_clean` | states of the run | PROVED here |
| `Post.*`, `way_near`, `serve_go` | `T : Post` (every follower is at the level or on its row for the colours `κ`, and each leader is on the way to the signal point of a follower of its half whose nearer ones are on their rows), or `Team` and `Serve`; the others are in the statements | PROVED here, one view |
| `served_*`, `post_mk`, `Served.lead` | the places of the leader and the followers of one half | PROVED here, one state |
| `blind_A`, `blind_C`, `no_reach`, `no_ray`, `lead_abs`, `in_of`, `sig_at`, `sg₁`, `sg₂`, `sg₃`, `more`, `stops` and the other lemmas | places and numbers for eight robots | PROVED here |
| `hue`, `Side`, `pt`, `st`, `late`, `late'`, `first`, `Now`, `Post`, `Served`, `Dest`, `Comes`, `InL`, `InR`, `BL`, `BR`, `P0`, `c₀`, `s₀`, `c₃`, `s₃`, `q₀`, `t₁`, `o₁` | | DEFINED |
| C1; C2 with the true colour | | OPEN, also from `RestRooted` and `OldRooted` |

**Not covered here.**

* **C1 in full.**  The run shows that C1 occurs; it does not show that the start is never over.  What follows `t` in this run, or in any other, is not studied, and the run after `t` is only some fair continuation.
* **What can replace `home` in `keel_later`.**  A version of `keel_later` for calls from leaders away from home is not given.  `home_false` is about an interval with a pending follower at the first last step in it;
  it says nothing about calls after `t`.
* **C2 with the true colour**: neither a proof nor a run.
* `RootLeft` as a whole is not stated for the run: that `Loose` holds at `t`, and that `Indoors` and `LooseOrder` hold at all times from `0` to `t`, is not proved here.  What `RootLeft` says of the calls of the
  pending followers and of the heights of the leaders is in `root_reached`.
* Whether C1 needs `n = 8`.  By hand, not in Lean: for one level each half has at most two calls with a wrong rank, one in a dive and one in a level leg outwards, so that for `n ≥ 10` C1 would not come from calls for one level.
* The run for other teams: `n ≥ 10`, more than two colours, other colourings or starts, `δ > 1/50`.
* Cases A and B; case D from a `LooseOrder` that is not `OldRooted`; `n = 6`; odd teams; the correctness of the whole program and the headline row.

No run that is never over is excluded, and none is given.  No simulation and no search was run for this file; the run was found by hand, and all statements are proofs.

## Source

* [Flocchini2025Separation] P. Flocchini, N. Santoro, Y. Sudo, K. Wada, pp. 186-189 (Theorem 2 and its program; the signals of the leaders on p. 188), of which this is a revision.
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

namespace SevenLastManyRoot

open Settle (Cells)
open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX homeAt_iff waitAt_iff view_pts)
open SevenMixed (Turn Snd Duo)
open SevenRowGroups (ne_zero offs_base Fol colOf Shows fol_iff at_col on_col shows_lead foll_far sig_point sig_shift)
open SevenRowsNear (foll_of shown)
open SevenPoor (In view_half desc_sig called_step)
open SevenNotRich (points framed_points team)
open SevenSeenInside (seenBy)
open SevenLooseInner (LastStep)
open SevenLooseRun (Run Good Norm vis Ext init look_ext move_ext fair_run even_run part_one)
open SevenLastHomeOld (five8 odd8 half8 base8 baseL baseR col8 in_l in_r s₁ c₁ nums cell_l cell_r fol8 offs_l offs_r r1 r2 Ends)
open SevenLastFalls (Views)
open SevenLastManyTrue (Home Renewed)

/-! ## 0. A call before the first last step has a leader away from home -/

section general

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g i : Fin w.1.n} {t₀ u v t T : ℕ}

/-- **A call that is not a last step is made while some leader is off its base column.** -/
theorem call_off (hL : ¬ LastStep r α c t) (hc : SevenLooseCut.Called r α c t g) : ¬ Home r α c t := fun h => hL (.inl ⟨g, hc, h⟩)

/-- **The last call of a pending follower was made with a leader away from home**, if there is no last step from `v` to `t` and the follower looked since `v`. -/
theorem pending_off (D : Duo r α c e b b' l l') (first : ∀ x, v ≤ x → x < t → ¬ LastStep r α c x) (F : Renewed r α c v t) (hi : Inner w.1.n (plc r α c t i).1)
    (old : tgt r α c t i ≠ plc r α c t i) : ∃ x, v ≤ x ∧ x < t ∧ SevenLooseCut.Called r α c x i ∧ ¬ Home r α c x ∧ ∀ y, x < y → y < t → ¬ r.Looks y i := by
  have ne := SevenLastManyTrue.height_ne D hi old
  obtain ⟨x, h1, h2, h3, h4⟩ := SevenLastManyTrue.last_call D hi (F i hi ne) ne
  exact ⟨x, h1, h2, h3, call_off (first x h1 h2) h3, h4⟩

/-- **The hypothesis `home` of `SevenLastManyTrue.keel_later` is false in case C**: `v` is the time of the first reading there, and `t` a later time with a pending follower; there is no last step from `v` to `t`.
Then not all calls from `t₀ ≤ v` to `T ≥ t` are made with the leaders at home. -/
theorem home_false (D : Duo r α c e b b' l l') (tv : t₀ ≤ v) (tT : t ≤ T) (first : ∀ x, v ≤ x → x < t → ¬ LastStep r α c x) (F : Renewed r α c v t)
    (hi : Inner w.1.n (plc r α c t i).1) (old : tgt r α c t i ≠ plc r α c t i) : ¬ ∀ x, t₀ ≤ x → x ≤ T → ∀ j, SevenLooseCut.Called r α c x j → Home r α c x := fun home => by
  obtain ⟨x, h1, h2, h3, h4, -⟩ := pending_off D first F hi old
  exact h4 (home x (tv.trans h1) (h2.le.trans tT) i h3)

/-- The same from `OldRooted`, at a first last step `t`: whatever `t₀` is, from the root on. -/
theorem home_false_old (D : Duo r α c e b b' l l') (K : SevenLastCrossOld.OldRooted r α c b b' l l' u) (ut : u ≤ t) (first : ∀ x, u ≤ x → x < t → ¬ LastStep r α c x)
    (hi : Inner w.1.n (plc r α c t i).1) (old : tgt r α c t i ≠ plc r α c t i) :
    ∃ s₀ ≤ u, (∀ j, Inner w.1.n (plc r α c s₀ j).1 → tgt r α c s₀ j = plc r α c s₀ j) ∧ (∀ x j, s₀ ≤ x → x < t → SevenLooseCut.Called r α c x j → ¬ Home r α c x) ∧
      ∃ x, s₀ ≤ x ∧ x < t ∧ SevenLooseCut.Called r α c x i ∧ ¬ Home r α c x := by
  obtain ⟨s₀, h1, -, still, h4⟩ := K
  have F : ∀ x, s₀ ≤ x → x < t → ¬ LastStep r α c x := fun x h5 h6 => (lt_or_ge x u).elim (h4 x h5) fun h => first x h h6
  obtain ⟨x, h5, h6, h7, h8, -⟩ := pending_off D F (SevenLastManyTrue.renewed_of_still D still (h1.trans ut)) hi old
  exact ⟨s₀, h1, still, fun x j h5 h6 hc => call_off (F x h5 h6) hc, x, h5, h6, h7, h8⟩

end general

/-! ## 1. Places of a service, with the leaders on the rays -/

section post

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {col κ : Fin n → Fin m} {X : ℝ} {i : Fin n} {Q S : GridView m}

/-- **Places of a service** under `X`, when `κ` are the colours: in each half the leader is on the segment from its base to the signal point of a follower `u` for its row, the followers nearer to the base are on
their rows, and every follower is on `X` or on its row.  `SevenLooseRun.Stand` has the leaders exactly on signal points. -/
structure Post (e : Fin n ≃ Fin n) (col κ : Fin n → Fin m) (X : ℝ) (x : Fin n → ℝ × ℝ) : Prop where
  cells : Cells x e
  mem : ∀ j, κ j ∈ palette col
  two : ∃ f g, Fol e f ∧ Fol e g ∧ κ f ≠ κ g
  lead : ∀ b, Base n b → ∃ l u s, Leads x b l ∧ In e b u ∧ 0 ≤ s ∧ s ≤ 1 ∧
    x l = onWay b X (sig n (palette col).card b X (colOf e u) (rk (palette col) (κ u))) s ∧
    (∀ f, In e b f → |colOf e f - b| < |colOf e u - b| → (x f).2 = row X (rk (palette col) (κ f))) ∧
    ∀ f, In e b f → (x f).2 = X ∨ (x f).2 = row X (rk (palette col) (κ f))

theorem Post.shift (T : Post e col κ X x) (v : ℝ) : Post e col κ (X - v) (lower v x) := by
  have hr : ∀ k, row (X - v) k = row X k - v := fun k => by unfold row; ring
  refine ⟨T.cells, T.mem, T.two, fun b hb => ?_⟩
  obtain ⟨l, u, s, h1, h2, s0, s1, h3, h4, h5⟩ := T.lead b hb
  refine ⟨l, u, s, h1, h2, s0, s1, ?_, fun f hf hlt => ?_, fun f hf => ?_⟩
  · show ((x l).1, (x l).2 - v) = _
    rw [h3, sig_shift]; unfold onWay
    exact Prod.ext rfl (by simp only; ring)
  · rw [hr, ← h4 f hf hlt]; rfl
  · rw [hr]
    show (x f).2 - v = _ ∨ (x f).2 - v = _
    exact (h5 f hf).imp (fun h => by rw [h]) fun h => by rw [h]

/-- A point of a segment to a signal point is near the base and not outside. -/
theorem way_near (hn : 5 ≤ n) (hodd : ¬ Odd n) {b s : ℝ} {u : Fin n} {k κ' : ℕ} (hb : Base n b) (hu : In e b u) (s0 : 0 ≤ s) (s1 : s ≤ 1) (k1 : 1 ≤ k) (k2 : k ≤ κ') :
    Near (onWay b X (sig n κ' b X (colOf e u) k) s).1 b ∧ ¬ Outside b (onWay b X (sig n κ' b X (colOf e u) k) s).1 := by
  obtain ⟨a1, a2, -, a3⟩ := sig_point (Ξ := X) hn hodd hb (on_col u) hu.2 (foll_far hu.1 hb) k1 k2
  generalize sig n κ' b X (colOf e u) k = p at a1 a2 a3
  have h0 := ne_zero hn hodd hb
  have hs := SevenReturns.sign_sq h0
  unfold offs at a1 a3
  rw [ite_eq_right h0] at a1 a3
  constructor
  · unfold Near onWay
    refine abs_lt_of_sq_lt_sq ?_ (by norm_num)
    have : (b + s * (p.1 - b) - b) ^ 2 = s ^ 2 * (Real.sign b * (p.1 - b)) ^ 2 := by linear_combination (-(s ^ 2 * (p.1 - b) ^ 2)) * hs
    simp only
    rw [this]
    have h1 : (Real.sign b * (p.1 - b)) ^ 2 < 1 / 9 := by nlinarith [mul_pos (sub_pos.2 a2) (sub_pos.2 a2)]
    have h2 : s ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg (Real.sign b * (p.1 - b)), sq_nonneg s]
  · unfold Outside onWay
    rw [ite_eq_right h0]
    simp only
    have : Real.sign b * (b + s * (p.1 - b) - b) = s * (Real.sign b * (p.1 - b)) := by ring
    rw [this]
    nlinarith

variable (hn : 5 ≤ n) (hodd : ¬ Odd n)
include hn hodd

theorem Post.near (T : Post e col κ X x) {b : ℝ} {l : Fin n} (hl : Leads x b l) : Near (x l).1 b ∧ ¬ Outside b (x l).1 := by
  obtain ⟨l', u, s, h1, h2, s0, s1, h3, -⟩ := T.lead b hl.1
  obtain rfl := Settle.lead_one hn T.cells hl h1
  rw [h3]
  exact way_near hn hodd hl.1 h2 s0 s1 (rk_pos (T.mem u)) (rk_le _ _)

/-- Such places are those of a service, in every view with the colours `κ` on the followers. -/
theorem Post.service (T : Post e col κ X x) (hB : ∀ q ∈ S, ∃ j, q.1 = x j ∧ (Fol e j → q.2 = κ j))
    (hA : ∀ j, ∃ a, (x j, a) ∈ S ∧ (Fol e j → a = κ j)) : InService n (palette col) S X := by
  have hc := T.cells
  have fol : ∀ {j}, Foll n (x j).1 → Fol e j := fun {j} hf hbj => by
    have hl : Leads x (colOf e j) j := (Settle.lead_iff hn hc).2 ⟨hbj, rfl⟩
    exact hf _ hbj (T.near hn hodd hl).1
  have mem : ∀ {j}, Fol e j → (x j, κ j) ∈ S := fun {j} hj => by
    obtain ⟨a, h1, h2⟩ := hA j
    rwa [h2 hj] at h1
  refine ⟨?_, fun q hq hf => ?_, fun b hb q hq hw => ?_⟩
  · obtain ⟨f, g, hf, hg, h⟩ := T.two
    exact ⟨_, mem hf, _, mem hg, foll_of hn hc hf, foll_of hn hc hg, h⟩
  · obtain ⟨j, hj, hjc⟩ := hB q hq
    rw [hj] at hf
    have hjf := fol hf
    obtain rfl : q = (x j, κ j) := Prod.ext hj (hjc hjf)
    obtain ⟨b, hb, ho⟩ := SevenRowsNear.own_base (e := e) hn hodd j
    obtain ⟨l, u, s, -, -, -, -, -, -, h5⟩ := T.lead b hb
    exact .inl (h5 j ⟨hjf, ho⟩)
  · obtain ⟨l', hl, -⟩ := hB q hq
    rw [hl] at hw ⊢
    obtain ⟨l, u, s, h1, h2, s0, s1, h3, h4, -⟩ := T.lead b hb
    obtain rfl := Settle.lead_one hn hc h1 ⟨hb, hw⟩
    refine .inr ⟨_, mem h2.1, foll_of hn hc h2.1, ?_, ⟨s, s0, s1, ?_, ?_⟩, fun q' hq' hf ho hlt => ?_⟩
    · show Own b (x u).1
      rw [at_col hn hc h2.1]; exact h2.2
    · unfold sigOf; rw [h3, ← at_col hn hc h2.1]; unfold onWay; simp only; ring
    · unfold sigOf; rw [h3, ← at_col hn hc h2.1]; unfold onWay; simp only; ring
    · obtain ⟨j, hj, hjc⟩ := hB q' hq'
      rw [hj] at hf ho hlt
      have hjf := fol hf
      have hlt : |(x j).1 - b| < |(x u).1 - b| := hlt
      rw [at_col hn hc hjf] at ho hlt
      rw [at_col hn hc h2.1] at hlt
      show q'.1.2 = row X (rk (palette col) q'.2)
      rw [hj, hjc hjf]; exact h4 j ⟨hjf, ho⟩ hlt

theorem Post.sound (T : Post e col κ X x) (hB : ∀ q ∈ S, ∃ j, q.1 = x j ∧ (Fol e j → q.2 = κ j))
    (hA : ∀ j, ∃ a, (x j, a) ∈ S ∧ (Fol e j → a = κ j)) : Sound n (palette col) S := by
  refine ⟨fun b hb q hq hw => ?_, X, .inl (T.service hn hodd hB hA)⟩
  obtain ⟨l, hl, -⟩ := hB q hq
  rw [hl] at hw ⊢
  exact T.near hn hodd ⟨hb, hw⟩

/-- **The gate of `i` is open** if the places are those of a service for some own colour of `i`. -/
theorem Post.gate (T : Post e col κ X x) (hκ : ∀ j, j ≠ i → κ j = col j) (hQ : Sight (lower (x i).2 x) col i Q) : Gate n (palette col) Q (x i).1 := by
  have hc := T.cells
  have ei : (((x i).1, 0) : ℝ × ℝ) = lower (x i).2 x i := Prod.ext rfl (sub_self _).symm
  have hin : ∀ j, Fol e j → Inner n (x j).1 := fun j hj => (fol_iff hn hc).1 hj
  refine ⟨κ i, T.mem i, fun _ => col i, fun _ => mem_palette col i, (T.shift (x i).2).sound hn hodd (fun q hq => ?_) fun j => ?_⟩
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
    rcases Finset.mem_insert.1 hp with rfl | hp
    · exact ⟨i, ei, fun hf => ite_eq_left (hin i hf)⟩
    · obtain ⟨j, hj, rfl⟩ := (hQ p).1 hp
      exact ⟨j, rfl, fun hf => by rw [hκ j hj]; exact ite_eq_left (hin j hf)⟩
  · by_cases hj : j = i
    · subst hj
      exact ⟨_, Finset.mem_image.2 ⟨_, Finset.mem_insert_self _ _, Prod.ext ei rfl⟩, fun hf => ite_eq_left (hin j hf)⟩
    · exact ⟨_, Finset.mem_image.2 ⟨_, Finset.mem_insert_of_mem (hQ.mem hj), Prod.ext rfl rfl⟩, fun hf => by
        rw [hκ j hj]; exact ite_eq_left (hin j hf)⟩

/-- For a leader `i` the view is sound with any own colour, if the colours are the true ones. -/
theorem Post.lead_sound (T : Post e col col X x) {b : ℝ} (hl : Leads x b i) (hQ : Sight (lower (x i).2 x) col i Q) (a : Fin m) :
    Sound n (palette col) (insert (((x i).1, 0), a) Q) := by
  have hc := T.cells
  have ei : (((x i).1, 0) : ℝ × ℝ) = lower (x i).2 x i := Prod.ext rfl (sub_self _).symm
  have ni : ¬ Fol e i := fun h => ((fol_iff hn hc).1 h) b hl.1 hl.2
  refine (T.shift (x i).2).sound hn hodd (fun q hq => ?_) fun j => ?_
  · rcases Finset.mem_insert.1 hq with rfl | hq
    · exact ⟨i, ei, fun hf => absurd hf ni⟩
    · obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
      exact ⟨j, rfl, fun _ => rfl⟩
  · by_cases hj : j = i
    · subst hj
      exact ⟨a, by rw [← ei]; exact Finset.mem_insert_self _ _, fun hf => absurd hf ni⟩
    · exact ⟨_, Finset.mem_insert_of_mem (hQ.mem hj), fun _ => rfl⟩

theorem Post.team (T : Post e col col X x) (two : ∃ i j, col i ≠ col j) (twice : ∀ i, ∃ j, j ≠ i ∧ col j = col i) : Team x col e := by
  refine ⟨hn, fun j => ?_, two, twice⟩
  rcases T.cells j with ⟨hb, hw⟩ | h
  · exact .inl ⟨hb, (T.near hn hodd (show Leads x _ j from ⟨hb, hw⟩)).1⟩
  · exact .inr h

theorem Post.serve (T : Post e col col X x) (tm : Team x col e) : Serve col x x X := by
  have hc := T.cells
  have fol : ∀ {j}, Foll n (x j).1 → Fol e j := fun {j} hf hbj => tm.not_foll ((Settle.lead_iff hn hc).2 ⟨hbj, rfl⟩) hf
  refine ⟨?_, fun f hf => ⟨rfl, .inl ⟨rfl, ?_⟩⟩, fun b l hl => ?_⟩
  · obtain ⟨f, g, hf, hg, h⟩ := T.two
    exact ⟨f, g, foll_of hn hc hf, foll_of hn hc hg, h⟩
  · obtain ⟨b, hb, ho⟩ := SevenRowsNear.own_base (e := e) hn hodd f
    obtain ⟨l, u, s, -, -, -, -, -, -, h5⟩ := T.lead b hb
    exact h5 f ⟨fol hf, ho⟩
  · obtain ⟨l', u, s, h1, h2, s0, s1, h3, -, -⟩ := T.lead b hl.1
    obtain rfl := Settle.lead_one hn hc hl h1
    have e1 : x l = onWay b X (signalFor col x b X u) s := by rw [h3]; unfold signalFor; rw [at_col hn hc h2.1]
    exact ⟨u, foll_of hn hc h2.1, by rw [at_col hn hc h2.1]; exact h2.2, s, s, s0, s1, s0, s1, e1, e1, fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _)⟩

omit hn hodd in
/-- **The rule SIGNAL for a leader off `(b, Ξ)`** in a service: if `f` is the only follower of its half off its row, and the leader is on the ray of `f`, then it goes to the signal point of `f`.  If nobody of its
half is off its row, it goes home. -/
theorem serve_go {b Ξ : ℝ} {t : ℝ × ℝ} (h : Team x col e) (hS : Serve col x x Ξ) (todo : ∃ f, Service.OffRow col x Ξ f) (hl : Leads x b i) (hne : (x i).1 ≠ b)
    (hu : Service.UnitDest col x i t) :
    ((∀ g, Service.OffRow col x Ξ g → ¬ Own b (x g).1) → t = (b, Ξ)) ∧
      ∀ f s, Service.OffRow col x Ξ f → Own b (x f).1 → 0 < s → x i = onWay b Ξ (signalFor col x b Ξ f) s → (∀ g, Service.OffRow col x Ξ g → Own b (x g).1 → g = f) →
        t = signalFor col x b Ξ f := by
  obtain ⟨Q, σ, s', hσ, hQ, hs, rfl⟩ := hu
  have hT := Service.team_shift h (x i).2
  have h0 : (lower (x i).2 x i).2 = 0 := sub_self _
  have hl' : Leads (lower (x i).2 x) b i := hl
  rcases hs with ⟨hin, -⟩ | ⟨-, b', hb', hw', hs⟩
  · exact absurd hl.2 (hin b hl.1)
  obtain rfl := h.lead_base (b := b') ⟨hb', hw'⟩ hl
  have back : ∀ {z : ℝ × ℝ}, s' = (z.1, z.2 - (x i).2) → ((s'.1, s'.2 + (x i).2) : ℝ × ℝ) = z := by
    rintro z rfl; exact Prod.ext rfl (by simp)
  have fne : ∀ {f}, Foll n (x f).1 → f ≠ i := fun hf e' => h.not_foll hl (e' ▸ hf)
  rcases Service.leader_go hT (serve_shift (x i).2 hS) hQ h0 (todo.imp fun f hf => (Service.offRow_shift _ f).2 hf) hl' hs with
    ⟨e1, g, hg⟩ | hs
  · have hg := (Service.obeys_shift _).1 hg
    have og : Service.OffRow col x Ξ g := ⟨hg.1, hg.2.2.1.ne'⟩
    refine ⟨fun no => absurd hg.2.1 (no g og), fun f s _ _ _ _ only => ?_⟩
    obtain rfl := only g og hg.2.1
    exact (back e1).trans hg.2.2.2.2
  · rcases hs with ⟨h1, -⟩ | ⟨-, ⟨-, q, hq, hqt, -, rfl⟩ | ⟨hno, rfl⟩⟩
    · exact absurd h1.1 hne
    · obtain ⟨g, -, rfl⟩ := (hQ q).1 hq
      have og : Service.OffRow col x Ξ g := (Service.offRow_shift _ g).1 ⟨hqt.1, hqt.2.2⟩
      refine ⟨fun no => absurd hqt.2.1 (no g og), fun f s _ _ _ _ only => ?_⟩
      obtain rfl := only g og hqt.2.1
      exact back (Service.signal_shift _ g)
    · refine ⟨fun _ => back rfl, fun f s hf ho s0 ex _ => ?_⟩
      refine absurd ⟨_, hQ.mem (fne hf.1), ⟨hf.1, ho, ((Service.offRow_shift _ f).2 hf).2⟩, s, s0, ?_, ?_⟩ hno
      · show (x i).1 - b' = s * ((signalFor col (lower (x i).2 x) b' (Ξ - (x i).2) f).1 - b')
        rw [Service.signal_shift]
        conv_lhs => rw [ex]
        unfold onWay; simp only; ring
      · show 0 - (Ξ - (x i).2) = s * ((signalFor col (lower (x i).2 x) b' (Ξ - (x i).2) f).2 - (Ξ - (x i).2))
        rw [Service.signal_shift]
        have : (x i).2 = Ξ + s * ((signalFor col x b' Ξ f).2 - Ξ) := congrArg Prod.snd ex
        simp only
        linear_combination this

/-- The rule of the seventh revision for a leader strictly inside in a service is the one of the third. -/
theorem Post.unit (T : Post e col col X x) {b : ℝ} (hl : Leads x b i) (neg : offs b (x i).1 < 0) (hQ : Sight (lower (x i).2 x) col i Q) {s : ℝ × ℝ}
    (hs : GridStep 1 n (palette col) Q (x i).1 s) : Service.UnitDest col x i (s.1, s.2 + (x i).2) := by
  have hv := view_pts hQ
  refine ⟨Q, 1, s, .inl rfl, hQ, ?_, rfl⟩
  have hu : ¬ Inner n (x i).1 := fun hu => hu b hl.1 hl.2
  rcases hs with ⟨⟨H, h⟩, -⟩ | ⟨-, ⟨⟨H, h⟩, -⟩ | ⟨-, ⟨h', -⟩ | ⟨-, b₁, hb₁, hw₁, hs⟩⟩⟩
  · have := (((homeAt_iff hv).1 h).2.1 _ _ hl).1.1; linarith
  · have := (((waitAt_iff hv).1 h).1 _ _ hl).1; linarith
  · exact absurd h' hu
  · rcases hs with ⟨-, ht⟩ | ⟨hno, -⟩
    · exact .inr ⟨hu, b₁, hb₁, hw₁, ht⟩
    · exact absurd ⟨col i, mem_palette col i, T.lead_sound hn hodd hl hQ _⟩ hno

end post

/-! ## 2. Eight robots -/

section eight

/-- The colours, from the left base to the right one: the leaders and the followers farthest from them have colour `1`, the four others colour `0`. -/
def hue : Fin 8 → Fin 2 := ![1, 0, 0, 1, 1, 0, 0, 1]

theorem two_hues : ∃ i j : Fin 8, hue i ≠ hue j := by decide
theorem twice : ∀ i : Fin 8, ∃ j, j ≠ i ∧ hue j = hue i := by decide
theorem pal : palette hue = Finset.univ := by unfold palette; decide
theorem card8 : (palette hue).card = 2 := by rw [pal]; rfl
theorem rk0 : rk (palette hue) 0 = 1 := by rw [pal]; unfold rk; decide
theorem rk1 : rk (palette hue) 1 = 2 := by rw [pal]; unfold rk; decide
theorem mem8 (a : Fin 2) : a ∈ palette hue := by rw [pal]; exact Finset.mem_univ a

/-- A half: its base `b`, its leader `l`, its followers from the base inwards. -/
def Side (b : ℝ) (l f₁ f₂ f₃ : Fin 8) : Prop := (b = 7 / 2 ∧ l = 7 ∧ f₁ = 6 ∧ f₂ = 5 ∧ f₃ = 4) ∨ (b = -(7 / 2) ∧ l = 0 ∧ f₁ = 1 ∧ f₂ = 2 ∧ f₃ = 3)

theorem sideR : Side (7 / 2) 7 6 5 4 := .inl ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem sideL : Side (-(7 / 2)) 0 1 2 3 := .inr ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The point at the distance `u` inside of the base `b`, at the height `v`. -/
def pt (b u v : ℝ) : ℝ × ℝ := (b - Real.sign b * u, v)

variable {b X u v y : ℝ} {l f₁ f₂ f₃ : Fin 8} {x : Fin 8 → ℝ × ℝ}

theorem Side.base (S : Side b l f₁ f₂ f₃) : Base 8 b := by
  rcases S with ⟨rfl, -⟩ | ⟨rfl, -⟩
  exacts [baseR, baseL]

theorem Side.sign (S : Side b l f₁ f₂ f₃) : b ≠ 0 ∧ Real.sign b * Real.sign b = 1 := by
  rcases S with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · rw [Real.sign_of_pos (by norm_num)]; norm_num
  · rw [Real.sign_of_neg (by norm_num)]; norm_num

theorem Side.mem (S : Side b l f₁ f₂ f₃) {f : Fin 8} : In (Equiv.refl _) b f ↔ f = f₁ ∨ f = f₂ ∨ f = f₃ := by
  rcases S with ⟨rfl, -, rfl, rfl, rfl⟩ | ⟨rfl, -, rfl, rfl, rfl⟩
  · rw [in_r]; tauto
  · rw [in_l]

theorem Side.hues (S : Side b l f₁ f₂ f₃) : hue l = 1 ∧ hue f₁ = 0 ∧ hue f₂ = 0 ∧ hue f₃ = 1 := by
  rcases S with ⟨-, rfl, rfl, rfl, rfl⟩ | ⟨-, rfl, rfl, rfl, rfl⟩ <;> decide

theorem Side.ne (S : Side b l f₁ f₂ f₃) : (f₁ ≠ f₂ ∧ f₁ ≠ f₃ ∧ f₂ ≠ f₃) ∧ (l = 0 ∨ l = 7) := by
  rcases S with ⟨-, rfl, rfl, rfl, rfl⟩ | ⟨-, rfl, rfl, rfl, rfl⟩ <;> decide

theorem offs_pt (S : Side b l f₁ f₂ f₃) : offs b (pt b u v).1 = -u := by
  unfold offs pt
  rw [ite_eq_right S.sign.1]
  linear_combination (-u) * S.sign.2

theorem cols (S : Side b l f₁ f₂ f₃) : colOf (Equiv.refl _) f₁ = b - Real.sign b * 1 ∧ colOf (Equiv.refl _) f₂ = b - Real.sign b * 2 ∧
    colOf (Equiv.refl _) f₃ = b - Real.sign b * 3 := by
  rcases S with ⟨rfl, -, rfl, rfl, rfl⟩ | ⟨rfl, -, rfl, rfl, rfl⟩
  · rw [Real.sign_of_pos (by norm_num), col8, col8, col8]
    refine ⟨?_, ?_, ?_⟩
    · show ((6 : ℕ) : ℝ) - 7 / 2 = _; norm_num
    · show ((5 : ℕ) : ℝ) - 7 / 2 = _; norm_num
    · show ((4 : ℕ) : ℝ) - 7 / 2 = _; norm_num
  · rw [Real.sign_of_neg (by norm_num), col8, col8, col8]
    refine ⟨?_, ?_, ?_⟩
    · show ((1 : ℕ) : ℝ) - 7 / 2 = _; norm_num
    · show ((2 : ℕ) : ℝ) - 7 / 2 = _; norm_num
    · show ((3 : ℕ) : ℝ) - 7 / 2 = _; norm_num

/-- The signal points of the follower at the distance `i + 1` from the base. -/
theorem sig_at (S : Side b l f₁ f₂ f₃) (i k : ℕ) : sig 8 2 b X (b - Real.sign b * ((i : ℝ) + 1)) k =
    pt b (Real.cos ((2 * i + k) * (Real.pi / 16)) / 3) (X - Real.sin ((2 * i + k) * (Real.pi / 16)) / 3) := by
  have hi : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  have h1 : |b - Real.sign b * ((i : ℝ) + 1) - b| = (i : ℝ) + 1 ∧ Real.sign (b - Real.sign b * ((i : ℝ) + 1) - b) = -Real.sign b := by
    rcases S with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · rw [Real.sign_of_pos (by norm_num : (0 : ℝ) < 7 / 2)]
      rw [show (7 / 2 - 1 * ((i : ℝ) + 1) - 7 / 2 : ℝ) = -((i : ℝ) + 1) by ring, abs_neg, abs_of_pos hi, Real.sign_of_neg (by linarith)]
      exact ⟨rfl, rfl⟩
    · rw [Real.sign_of_neg (by norm_num : (-(7 / 2) : ℝ) < 0)]
      rw [show (-(7 / 2) - -1 * ((i : ℝ) + 1) - -(7 / 2) : ℝ) = (i : ℝ) + 1 by ring, abs_of_pos hi, Real.sign_of_pos hi]
      exact ⟨rfl, by norm_num⟩
  have h2 : ang 8 2 b (b - Real.sign b * ((i : ℝ) + 1)) k = (2 * i + k) * (Real.pi / 16) := by
    unfold ang; rw [h1.1]; push_cast; ring
  unfold sig pt; rw [h2, h1.2]
  exact Prod.ext (by simp only; ring) rfl

/-- `cos (π/16) / 3` and `sin (π/16) / 3`. -/
def c₀ : ℝ := Real.cos (Real.pi / 16) / 3
@[inherit_doc c₀] def s₀ : ℝ := Real.sin (Real.pi / 16) / 3
/-- `cos (3π/16) / 3` and `sin (3π/16) / 3`. -/
def c₃ : ℝ := Real.cos (3 * (Real.pi / 16)) / 3
@[inherit_doc c₃] def s₃ : ℝ := Real.sin (3 * (Real.pi / 16)) / 3
/-- `√2 / 6`, which is `cos (π/4) / 3` and `sin (π/4) / 3`. -/
def q₀ : ℝ := √2 / 6

theorem more : (c₁ < c₀ ∧ c₀ ≤ 1 / 3 ∧ 0 < s₀) ∧ (c₃ < c₁ ∧ 0 < s₃) ∧ (s₁ < q₀ ∧ q₀ < c₁ ∧ 2 / 9 < q₀ ∧ q₀ < 1 / 4) ∧
    c₀ ^ 2 + s₀ ^ 2 = 1 / 9 ∧ c₁ ^ 2 + s₁ ^ 2 = 1 / 9 ∧ c₃ ^ 2 + s₃ ^ 2 = 1 / 9 := by
  have p := Real.pi_pos
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h0 : 0 ≤ √2 := Real.sqrt_nonneg _
  have q1 : 14 / 10 < √2 := by nlinarith
  have q2 : √2 < 3 / 2 := by nlinarith
  have a1 : Real.cos (Real.pi / 8) < Real.cos (Real.pi / 16) := Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)
  have a2 : Real.cos (3 * (Real.pi / 16)) < Real.cos (Real.pi / 8) := Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)
  have a3 : 0 < Real.sin (Real.pi / 16) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have a4 : 0 < Real.sin (3 * (Real.pi / 16)) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have e0 := Real.sin_sq_add_cos_sq (Real.pi / 16)
  have e1 := Real.sin_sq_add_cos_sq (Real.pi / 8)
  have e3 := Real.sin_sq_add_cos_sq (3 * (Real.pi / 16))
  obtain ⟨⟨s0, s1⟩, c0, c1⟩ := nums
  have b1 := Real.cos_le_one (Real.pi / 16)
  unfold c₀ s₀ c₃ s₃ q₀
  unfold s₁ at s0 s1 ⊢
  unfold c₁ at c0 c1 ⊢
  refine ⟨⟨by linarith, by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith, by linarith, by linarith⟩, ?_, ?_, ?_⟩ <;> nlinarith

theorem sg₁ (S : Side b l f₁ f₂ f₃) : sig 8 2 b X (colOf (Equiv.refl _) f₁) 1 = pt b c₀ (X - s₀) ∧ sig 8 2 b X (colOf (Equiv.refl _) f₁) 2 = pt b c₁ (X - s₁) := by
  have h1 := sig_at (X := X) S 0 1
  have h2 := sig_at (X := X) S 0 2
  rw [show ((0 : ℕ) : ℝ) + 1 = 1 by push_cast; ring] at h1 h2
  rw [show (2 * ((0 : ℕ) : ℝ) + ((1 : ℕ) : ℝ)) * (Real.pi / 16) = Real.pi / 16 by push_cast; ring] at h1
  rw [show (2 * ((0 : ℕ) : ℝ) + ((2 : ℕ) : ℝ)) * (Real.pi / 16) = Real.pi / 8 by push_cast; ring] at h2
  rw [(cols S).1]
  exact ⟨h1, h2⟩

theorem sg₂ (S : Side b l f₁ f₂ f₃) : sig 8 2 b X (colOf (Equiv.refl _) f₂) 1 = pt b c₃ (X - s₃) ∧ sig 8 2 b X (colOf (Equiv.refl _) f₂) 2 = pt b q₀ (X - q₀) := by
  have h1 := sig_at (X := X) S 1 1
  have h2 := sig_at (X := X) S 1 2
  rw [show ((1 : ℕ) : ℝ) + 1 = 2 by push_cast; ring] at h1 h2
  rw [show (2 * ((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ)) * (Real.pi / 16) = 3 * (Real.pi / 16) by push_cast; ring] at h1
  rw [show (2 * ((1 : ℕ) : ℝ) + ((2 : ℕ) : ℝ)) * (Real.pi / 16) = Real.pi / 4 by push_cast; ring, Real.cos_pi_div_four, Real.sin_pi_div_four,
    show √2 / 2 / 3 = q₀ by unfold q₀; ring] at h2
  rw [(cols S).2.1]
  exact ⟨h1, h2⟩

theorem sg₃ (S : Side b l f₁ f₂ f₃) : sig 8 2 b X (colOf (Equiv.refl _) f₃) 2 = pt b s₁ (X - c₁) := by
  have h2 := sig_at (X := X) S 2 2
  rw [show ((2 : ℕ) : ℝ) + 1 = 3 by push_cast; ring,
    show (2 * ((2 : ℕ) : ℝ) + ((2 : ℕ) : ℝ)) * (Real.pi / 16) = Real.pi / 2 - Real.pi / 8 by push_cast; ring, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub] at h2
  rw [(cols S).2.2]
  exact h2

/-! ## 3. The places that are not sound -/

/-- In a service the leader is at most `1/3` from the height. -/
theorem lead_abs {Y : ℝ} {j : Fin 8} {S : GridView 2} (hl : Leads x b l) (hV : Shows hue x j v S) (hX : InService 8 (palette hue) S Y) : |(x l).2 - v - Y| ≤ 1 / 3 := by
  obtain ⟨c, hcS, -⟩ := hV.all l
  rcases hX.2.2 b hl.1 _ hcS hl.2 with h | ⟨q, -, -, -, ⟨s, s0, s1, -, e2⟩, -⟩
  · have h : (x l).2 - v = Y := congrArg Prod.snd h
    rw [h, sub_self, abs_zero]; norm_num
  · have e2 : (x l).2 - v - Y = s * ((sigOf 8 (palette hue) b Y q).2 - Y) := e2
    have e3 : (sigOf 8 (palette hue) b Y q).2 - Y = -(Real.sin (ang 8 (palette hue).card b q.1.1 (rk (palette hue) q.2)) / 3) := by unfold sigOf sig; ring
    rw [e2, e3, abs_mul, abs_of_nonneg s0, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have h1 := Real.abs_sin_le_one (ang 8 (palette hue).card b q.1.1 (rk (palette hue) q.2))
    have h2 := abs_nonneg (Real.sin (ang 8 (palette hue).card b q.1.1 (rk (palette hue) q.2)))
    nlinarith

/-- The numbers of a leader at the distance `c₁` on a ray. -/
theorem no_ray {C D t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (hD : 0 < D) (hCD : C ^ 2 + D ^ 2 = 1 / 9) (hC : C ≠ c₁) (e1 : c₁ = t * C) (e2 : -y = t * D)
    (hy : y = 1 / 2 ∨ y = -s₁ ∨ y = -q₀) : False := by
  obtain ⟨⟨s0, s1⟩, c0, c1⟩ := nums
  obtain ⟨-, -, ⟨m6, -⟩, -, n1, -⟩ := more
  have e3 : c₁ ^ 2 + y ^ 2 = t ^ 2 / 9 := by
    have : c₁ ^ 2 + (-y) ^ 2 = t ^ 2 * (C ^ 2 + D ^ 2) := by rw [e1, e2]; ring
    rw [hCD] at this; linarith
  have t2 : t ^ 2 ≤ 1 := pow_le_one₀ t0 t1
  rcases hy with rfl | rfl | rfl
  · linarith [mul_nonneg t0 hD.le]
  · have h1 : (t - 1) * (t + 1) = 0 := by linear_combination 9 * n1 - 9 * e3
    have h2 : t = 1 := by rcases mul_eq_zero.1 h1 with h | h <;> linarith
    rw [h2, one_mul] at e1; exact hC e1.symm
  · have : s₁ ^ 2 < q₀ ^ 2 := pow_lt_pow_left₀ m6 s0.le two_ne_zero
    linarith

/-- A follower on the side of `b` is in the half of `b`, if the leader is near. -/
theorem in_of (S : Side b l f₁ f₂ f₃) (hc : Cells x (Equiv.refl _)) (hl : Leads x b l) (nearl : Near (x l).1 b) {k : Fin 8} (hf : Foll 8 (x k).1) (ho : Own b (x k).1) :
    In (Equiv.refl (Fin 8)) b k := by
  by_cases hin : Fol (Equiv.refl (Fin 8)) k
  · exact ⟨hin, by rw [at_col five8 hc hin] at ho; exact ho⟩
  exfalso
  have hk2 : Leads x (colOf (Equiv.refl _) k) k := (Settle.lead_iff five8 hc).2 ⟨not_not.1 hin, rfl⟩
  generalize colOf (Equiv.refl _) k = b' at hk2
  have same : b' = b → False := fun e => by
    rw [e] at hk2
    obtain rfl := Settle.lead_one five8 hc hl hk2
    exact hf b hl.1 nearl
  have hw := hk2.2
  unfold Own at ho
  rcases (base8 _).1 hk2.1 with rfl | rfl <;> rcases (base8 _).1 hl.1 with rfl | rfl
  · exact same rfl
  · linarith [((wide_half (by norm_num)).1 hw).1]
  · linarith [((wide_neg_half (by norm_num)).1 hw).1]
  · exact same rfl

theorem near_pt (S : Side b l f₁ f₂ f₃) (u0 : 0 ≤ u) (u1 : u < 1 / 3) : Near (pt b u v).1 b := by
  unfold Near pt
  rw [show b - Real.sign b * u - b = -(Real.sign b * u) by ring, abs_neg, abs_mul]
  have : |Real.sign b| = 1 := by rcases mul_self_eq_one_iff.1 S.sign.2 with h | h <;> rw [h] <;> norm_num
  rw [this, abs_of_nonneg u0]; linarith

/-- The height read, and the ray. -/
theorem no_reach (S : Side b l f₁ f₂ f₃) (hc : Cells x (Equiv.refl _)) (hl : Leads x b l) (h : x l = pt b c₁ y) (hy : y = 1 / 2 ∨ y = -s₁ ∨ y = -q₀)
    {j : Fin 8} (nj : ∀ f, In (Equiv.refl (Fin 8)) b f → f ≠ j) {W : GridView 2} (hV : Shows hue x j v W) {Y : ℝ} (eY : 0 - v = Y) :
    ¬ Reach 8 (palette hue) W b Y ((x l).1, (x l).2 - v) := by
  obtain ⟨⟨s0, s1⟩, c0, c1⟩ := nums
  obtain ⟨⟨m1, m2, m3⟩, ⟨m4, m5⟩, ⟨m6, m7, m8, m9⟩, n0, n1, n3⟩ := more
  obtain ⟨-, u2, u3, u4⟩ := S.hues
  have ab : (x l).1 = b - Real.sign b * c₁ := by rw [h]; rfl
  have yy : (x l).2 = y := by rw [h]; rfl
  rintro (h4 | ⟨p, hp, hf, ho, ⟨t, t0, t1, h4, h5⟩, -⟩)
  · have h4 := congrArg Prod.fst h4
    have h4 : (x l).1 = b := h4
    rw [ab] at h4
    have : Real.sign b * c₁ = 0 := by linarith
    have : c₁ = 0 := by linear_combination Real.sign b * this - c₁ * S.sign.2
    linarith
  obtain ⟨k, hk, hkc⟩ := hV.back p hp
  have hpi : p.1.1 = (x k).1 := by rw [hk]
  rw [hpi] at hf ho
  have hkf := in_of S hc hl (by rw [h]; exact near_pt S (by linarith) c1) hf ho
  have hp2 : p.2 = hue k := hkc ((fol_iff five8 hc).1 hkf.1) (nj k hkf)
  have h4 : (x l).1 - b = t * ((sigOf 8 (palette hue) b Y p).1 - b) := h4
  have h5 : (x l).2 - v - Y = t * ((sigOf 8 (palette hue) b Y p).2 - Y) := h5
  have so : sigOf 8 (palette hue) b Y p = sig 8 2 b Y (colOf (Equiv.refl _) k) (rk (palette hue) (hue k)) := by
    unfold sigOf; rw [hpi, hp2, at_col five8 hc hkf.1, card8]
  have key : ∀ C D : ℝ, sigOf 8 (palette hue) b Y p = pt b C (Y - D) → 0 < D → C ^ 2 + D ^ 2 = 1 / 9 → C ≠ c₁ → False := fun C D e hD hCD hC => by
    rw [e] at h4 h5
    have h4 : (x l).1 - b = t * (b - Real.sign b * C - b) := h4
    have h5 : (x l).2 - v - Y = t * (Y - D - Y) := h5
    rw [ab] at h4; rw [yy] at h5
    exact no_ray t0 t1 hD hCD hC (by linear_combination (-Real.sign b) * h4 - (c₁ - t * C) * S.sign.2) (by linear_combination eY - h5) hy
  rcases S.mem.1 hkf with rfl | rfl | rfl
  · rw [u2, rk0, (sg₁ S).1] at so; exact key _ _ so m3 n0 m1.ne'
  · rw [u3, rk0, (sg₂ S).1] at so; exact key _ _ so m5 n3 m4.ne
  · rw [u4, rk1, sg₃ S] at so; exact key _ _ so (by linarith) (by linarith) (by linarith)

/-- **A leader inside at the distance `c₁`**, not on the ray of its nearest follower, while the third follower of its half is at height `0`: not sound for the true colours. -/
theorem blind_A (S : Side b l f₁ f₂ f₃) (hc : Cells x (Equiv.refl _)) (hl : Leads x b l) (h : x l = pt b c₁ y) (hy : y = 1 / 2 ∨ y = -s₁ ∨ y = -q₀) (h3 : (x f₃).2 = 0)
    {j : Fin 8} (hj : j = 0 ∨ j = 7) {W : GridView 2} (hV : Shows hue x j v W) : ¬ Sound 8 (palette hue) W := by
  obtain ⟨⟨s0, s1⟩, c0, c1⟩ := nums
  obtain ⟨-, -, ⟨m6, m7, m8, m9⟩, -⟩ := more
  obtain ⟨-, -, -, u4⟩ := S.hues
  have neg : offs b (x l).1 < 0 := by rw [h, offs_pt S]; linarith
  have i3 : In (Equiv.refl (Fin 8)) b f₃ := S.mem.2 (.inr (.inr rfl))
  have nj : ∀ f, In (Equiv.refl (Fin 8)) b f → f ≠ j := fun f hf e => by
    have := fol8.1 hf.1; rcases hj with rfl | rfl; exacts [this.1 e, this.2 e]
  have mm := shown five8 hc hV i3.1 (nj _ i3)
  rintro ⟨-, Y, hX⟩
  obtain ⟨h1, h2⟩ := view_half S.sign.1 hl neg hV hX
  have yy : (x l).2 = y := by rw [h]; rfl
  rw [yy, abs_le] at h1
  have by1 : -(1 / 3) < y ∧ y ≤ 1 / 2 := by rcases hy with rfl | rfl | rfl <;> constructor <;> linarith
  have R3 : row Y (rk (palette hue) (hue f₃)) = Y - 5 / 2 := by rw [u4, rk1, r2]
  have eY : 0 - v = Y := by
    rcases h2 _ mm (foll_of five8 hc i3.1) with (h4 | h4) | h4
    · have h4 : (x f₃).2 - v = Y := h4; rw [← h4, h3]
    · have h4 : (x f₃).2 - v = row Y (rk (palette hue) (hue f₃)) := h4
      rw [R3, h3] at h4; linarith [h1.1, h1.2]
    · have h5 := desc_sig five8 hc hl i3 hV rfl h4
      have h5 : ((x l).1, (x l).2 - v) = sig 8 (palette hue).card b Y (colOf (Equiv.refl _) f₃) (rk (palette hue) (hue f₃)) := h5
      rw [u4, rk1, card8, sg₃ S] at h5
      have h6 := congrArg Prod.fst h5
      have h6 : (x l).1 = (pt b s₁ (Y - c₁)).1 := h6
      have h7 := offs_pt (u := s₁) (v := Y - c₁) S
      rw [← h6, h, offs_pt S] at h7
      linarith
  rcases hX with hX | hX
  · obtain ⟨c, hcS, -⟩ := hV.all l
    exact no_reach S hc hl h hy nj hV eY (hX.2.2 b hl.1 _ hcS hl.2)
  · have h4 := SevenRowsNear.sig_right S.sign.1 hV hX hl neg _ mm (foll_of five8 hc i3.1)
    have h4 : (x f₃).2 - v = row Y (rk (palette hue) (hue f₃)) := h4
    rw [R3, h3] at h4; linarith

/-- **A follower `3/4` below the row `-3/2`**, with the next one at `0` or `-3/2` and its leader at `-1/3` or higher: not sound. -/
theorem blind_C (S : Side b l f₁ f₂ f₃) (hc : Cells x (Equiv.refl _)) (hl : Leads x b l) (h1 : (x f₁).2 = -(9 / 4)) (h2 : (x f₂).2 = 0 ∨ (x f₂).2 = -(3 / 2)) (h : -(1 / 3) ≤ (x l).2)
    {j : Fin 8} (hj : j = 0 ∨ j = 7) {W : GridView 2} (hV : Shows hue x j v W) : ¬ Sound 8 (palette hue) W := by
  obtain ⟨u1, u2, u3, u4⟩ := S.hues
  have i1 : In (Equiv.refl (Fin 8)) b f₁ := S.mem.2 (.inl rfl)
  have i2 : In (Equiv.refl (Fin 8)) b f₂ := S.mem.2 (.inr (.inl rfl))
  have nj : ∀ f, In (Equiv.refl (Fin 8)) b f → f ≠ j := fun f hf e => by
    have := fol8.1 hf.1; rcases hj with rfl | rfl; exacts [this.1 e, this.2 e]
  have m1 := shown five8 hc hV i1.1 (nj _ i1)
  have m2 := shown five8 hc hV i2.1 (nj _ i2)
  rintro ⟨-, Y, hX | hX⟩
  · have h3 := abs_le.1 (lead_abs hl hV hX)
    rcases hX.2.1 _ m1 (foll_of five8 hc i1.1) with (h4 | h4) | ⟨-, -, -, ⟨h4, -⟩, -⟩
    · have h4 : (x f₁).2 - v = Y := h4; rw [h1] at h4; linarith [h3.1, h3.2]
    · have h4 : (x f₁).2 - v = row Y (rk (palette hue) (hue f₁)) := h4
      rw [u2, rk0, r1, h1] at h4; linarith [h3.1, h3.2]
    · have h4 : row Y (rk (palette hue) (hue f₁)) < (x f₁).2 - v := h4
      rw [u2, rk0, r1, h1] at h4; linarith [h3.1, h3.2]
  · have h3 := (hX.1 _ m1 (foll_of five8 hc i1.1)).1
    have h4 := (hX.1 _ m2 (foll_of five8 hc i2.1)).1
    have h3 : |(x f₁).2 - v - row Y (rk (palette hue) (hue f₁))| ≤ 1 / 4 := h3
    have h4 : |(x f₂).2 - v - row Y (rk (palette hue) (hue f₂))| ≤ 1 / 4 := h4
    rw [u2, rk0, h1, abs_le] at h3
    rw [u3, rk0, abs_le] at h4
    rcases h2 with h2 | h2 <;> rw [h2] at h4 <;> linarith [h3.1, h3.2, h4.1, h4.2]

end eight

section eight

variable {b X u v y : ℝ} {l f₁ f₂ f₃ : Fin 8} {x : Fin 8 → ℝ × ℝ}

/-! ## 4. The states of the run -/

/-- Places (or targets): the leaders at `L` and `R`, the followers `1` to `6` at the heights `h₁` to `h₆`. -/
def st (L R : ℝ × ℝ) (h₁ h₂ h₃ h₄ h₅ h₆ : ℝ) : Fin 8 → ℝ × ℝ :=
  ![L, (-(5 / 2), h₁), (-(3 / 2), h₂), (-(1 / 2), h₃), (1 / 2, h₄), (3 / 2, h₅), (5 / 2, h₆), R]

variable {L R L' R' : ℝ × ℝ} {h₁ h₂ h₃ h₄ h₅ h₆ h₁' h₂' h₃' h₄' h₅' h₆' : ℝ}

theorem upd (v : ℝ × ℝ) (z : ℝ) : (Function.update (st L R h₁ h₂ h₃ h₄ h₅ h₆) 0 v = st v R h₁ h₂ h₃ h₄ h₅ h₆ ∧ Function.update (st L R h₁ h₂ h₃ h₄ h₅ h₆) 7 v = st L v h₁ h₂ h₃ h₄ h₅ h₆) ∧
    (Function.update (st L R h₁ h₂ h₃ h₄ h₅ h₆) 1 (-(5 / 2), z) = st L R z h₂ h₃ h₄ h₅ h₆ ∧ Function.update (st L R h₁ h₂ h₃ h₄ h₅ h₆) 2 (-(3 / 2), z) = st L R h₁ z h₃ h₄ h₅ h₆ ∧
      Function.update (st L R h₁ h₂ h₃ h₄ h₅ h₆) 3 (-(1 / 2), z) = st L R h₁ h₂ z h₄ h₅ h₆) ∧
    Function.update (st L R h₁ h₂ h₃ h₄ h₅ h₆) 4 (1 / 2, z) = st L R h₁ h₂ h₃ z h₅ h₆ ∧ Function.update (st L R h₁ h₂ h₃ h₄ h₅ h₆) 5 (3 / 2, z) = st L R h₁ h₂ h₃ h₄ z h₆ ∧
      Function.update (st L R h₁ h₂ h₃ h₄ h₅ h₆) 6 (5 / 2, z) = st L R h₁ h₂ h₃ h₄ h₅ z := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> funext j <;> fin_cases j <;> rfl

theorem st_ends : st L R h₁ h₂ h₃ h₄ h₅ h₆ 0 = L ∧ st L R h₁ h₂ h₃ h₄ h₅ h₆ 7 = R := ⟨rfl, rfl⟩
theorem st_foll : (st L R h₁ h₂ h₃ h₄ h₅ h₆ 1 = (-(5 / 2), h₁) ∧ st L R h₁ h₂ h₃ h₄ h₅ h₆ 2 = (-(3 / 2), h₂) ∧ st L R h₁ h₂ h₃ h₄ h₅ h₆ 3 = (-(1 / 2), h₃)) ∧
    st L R h₁ h₂ h₃ h₄ h₅ h₆ 4 = (1 / 2, h₄) ∧ st L R h₁ h₂ h₃ h₄ h₅ h₆ 5 = (3 / 2, h₅) ∧ st L R h₁ h₂ h₃ h₄ h₅ h₆ 6 = (5 / 2, h₆) := ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

theorem cells_st (h : Ends L R) : Cells (st L R h₁ h₂ h₃ h₄ h₅ h₆) (Equiv.refl _) := fun j => by
  by_cases h0 : j = 0
  · subst h0; exact cell_l h.1
  by_cases h7 : j = 7
  · subst h7; exact cell_r h.2
  refine .inr ⟨fol8.2 ⟨h0, h7⟩, ?_⟩
  have h := col8 j
  unfold colOf at h
  rw [h]
  fin_cases j
  · exact absurd rfl h0
  · show (-(5 / 2) : ℝ) = ((1 : ℕ) : ℝ) - 7 / 2; norm_num
  · show (-(3 / 2) : ℝ) = ((2 : ℕ) : ℝ) - 7 / 2; norm_num
  · show (-(1 / 2) : ℝ) = ((3 : ℕ) : ℝ) - 7 / 2; norm_num
  · show (1 / 2 : ℝ) = ((4 : ℕ) : ℝ) - 7 / 2; norm_num
  · show (3 / 2 : ℝ) = ((5 : ℕ) : ℝ) - 7 / 2; norm_num
  · show (5 / 2 : ℝ) = ((6 : ℕ) : ℝ) - 7 / 2; norm_num
  · exact absurd rfl h7

theorem Side.leads (S : Side b l f₁ f₂ f₃) (hc : Cells x (Equiv.refl _)) : Leads x b l := by
  refine (Settle.lead_iff five8 hc).2 ⟨S.base, ?_⟩
  rw [half8]
  rcases S with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
  · show _ = ((7 : ℕ) : ℝ) - 7 / 2; norm_num
  · show _ = ((0 : ℕ) : ℝ) - 7 / 2; norm_num

theorem lead_or (hc : Cells x (Equiv.refl _)) {β : ℝ} {p : Fin 8} (hp : Leads x β p) : (β = 7 / 2 ∧ p = 7) ∨ (β = -(7 / 2) ∧ p = 0) := by
  rcases (base8 β).1 hp.1 with rfl | rfl
  · exact .inl ⟨rfl, Settle.lead_one five8 hc hp (sideR.leads hc)⟩
  · exact .inr ⟨rfl, Settle.lead_one five8 hc hp (sideL.leads hc)⟩

/-- The left leader strictly inside. -/
def InL (L : ℝ × ℝ) : Prop := -(7 / 2) < L.1 ∧ L.1 < -(7 / 2) + 1 / 3
/-- The right leader inside or on its base column. -/
def InR (R : ℝ × ℝ) : Prop := 7 / 2 - 1 / 3 < R.1 ∧ R.1 ≤ 7 / 2

theorem ends_of (hL : InL L) (hR : InR R) : Ends L R := ⟨⟨by linarith [hL.1], hL.2⟩, hR.1, by linarith [hR.2]⟩

/-- The bases with the height `0`. -/
def BL : ℝ × ℝ := (-(7 / 2), 0)
@[inherit_doc BL] def BR : ℝ × ℝ := (7 / 2, 0)

theorem inR_BR : InR BR := by unfold InR BR; constructor <;> norm_num
theorem ends_B : Ends BL BR := by unfold Ends BL BR; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> norm_num

/-- **The places of the last step**, and the targets before it. -/
abbrev late : Fin 8 → ℝ × ℝ := st BL BR (-(3 / 2)) (-(3 / 2)) (-(5 / 2)) (-(5 / 2)) (-(3 / 2)) (-(3 / 2))
@[inherit_doc late] abbrev late' : Fin 8 → ℝ × ℝ := st BL BR (-(5 / 2)) (-(5 / 2)) (-(5 / 2)) (-(5 / 2)) (-(5 / 2)) (-(5 / 2))

theorem pt_R : pt (7 / 2) u v = (7 / 2 - u, v) := by unfold pt; rw [Real.sign_of_pos (by norm_num), one_mul]
theorem pt_L : pt (-(7 / 2)) u v = (-(7 / 2) + u, v) := by unfold pt; rw [Real.sign_of_neg (by norm_num)]; exact Prod.ext (by simp only; ring) rfl

theorem inL_pt (u0 : 0 < u) (u1 : u < 1 / 3) : InL (pt (-(7 / 2)) u v) := by rw [pt_L]; unfold InL; constructor <;> simp only <;> linarith
theorem inR_pt (u0 : 0 ≤ u) (u1 : u < 1 / 3) : InR (pt (7 / 2) u v) := by rw [pt_R]; unfold InR; constructor <;> simp only <;> linarith

/-- **The states up to the last step**: (one) the right leader inside at the distance `c₁`, before the first call; (two) follower `6` has the target `-5/2`, and the left leader is strictly inside; (last) the state of
the last step. -/
inductive Now : (Fin 8 → ℝ × ℝ) × (Fin 8 → ℝ × ℝ) → Prop
  | one {L L' R' : ℝ × ℝ} {y h₁ h₂ h₃ h₅ h₆ h₁' h₂' h₃' h₄' h₅' h₆' : ℝ} (hL : InL L) (hy : y = 1 / 2 ∨ y = -s₁) :
      Now (st L (pt (7 / 2) c₁ y) h₁ h₂ h₃ 0 h₅ h₆, st L' R' h₁' h₂' h₃' h₄' h₅' h₆')
  | two {L R L' R' : ℝ × ℝ} {h₁ h₂ h₃ h₄ h₅ h₆ h₁' h₂' h₃' h₄' h₅' : ℝ} (hL : InL L) (hR : InR R) (hb : R.1 = 7 / 2 → R' = R) (hr : -(1 / 3) ≤ R.2) (h5 : h₅ = 0 ∨ h₅ = -(3 / 2))
      (h6 : h₆ = 0 ∨ h₆ = -(3 / 2)) : Now (st L R h₁ h₂ h₃ h₄ h₅ h₆, st L' R' h₁' h₂' h₃' h₄' h₅' (-(5 / 2)))
  | last : Now (late, late')

theorem now_side {q : (Fin 8 → ℝ × ℝ) × (Fin 8 → ℝ × ℝ)} (h : Now q) : Cells q.1 (Equiv.refl _) ∧ ((offs (-(7 / 2)) (q.1 0).1 < 0 ∧ offs (7 / 2) (q.1 7).1 ≤ 0) ∨ (q = (late, late'))) := by
  obtain ⟨-, c0, c1⟩ := nums
  rcases h with ⟨hL, hy⟩ | ⟨hL, hR, -, -, -, -⟩ | _
  · refine ⟨cells_st (ends_of hL (inR_pt (by linarith) c1)), .inl ⟨?_, ?_⟩⟩
    · rw [offs_l]; exact neg_lt_zero.2 (by have := hL.1; exact neg_lt_iff_pos_add.1 this)
    · show offs (7 / 2) (pt _ _ _).1 ≤ 0
      rw [offs_pt sideR]; linarith
  · refine ⟨cells_st (ends_of hL hR), .inl ⟨?_, ?_⟩⟩
    · rw [offs_l]; exact neg_lt_zero.2 (by have := hL.1; exact neg_lt_iff_pos_add.1 this)
    · rw [offs_r]; exact sub_nonpos.2 hR.2
  · exact ⟨cells_st ends_B, .inr rfl⟩

/-- What a last step says of a state. -/
theorem now_quiet {q : (Fin 8 → ℝ × ℝ) × (Fin 8 → ℝ × ℝ)} (h : Now q) : ((q.1 0).1 = -(7 / 2) → q = (late, late')) ∧
    ((q.1 0).1 = -(7 / 2) → q.2 0 = q.1 0) ∧ ((q.1 7).1 = 7 / 2 → q.2 7 = q.1 7) := by
  obtain ⟨-, c0, c1⟩ := nums
  rcases h with ⟨hL, hy⟩ | ⟨hL, hR, hb', -, -, -⟩ | _
  · refine ⟨fun h => absurd h hL.1.ne', fun h => absurd h hL.1.ne', fun h => ?_⟩
    have h : (pt (7 / 2) c₁ _).1 = 7 / 2 := h
    rw [pt_R] at h
    have h : 7 / 2 - c₁ = 7 / 2 := h
    linarith
  · exact ⟨fun h => absurd h hL.1.ne', fun h => absurd h hL.1.ne', fun h => hb' h⟩
  · exact ⟨fun _ => rfl, fun _ => by show late' 0 = late 0; unfold late late'; rw [st_ends.1, st_ends.1], fun _ => by show late' 7 = late 7; unfold late late'; rw [st_ends.2, st_ends.2]⟩

end eight

section eight

variable {b X u v y : ℝ} {l f₁ f₂ f₃ : Fin 8} {x : Fin 8 → ℝ × ℝ}
variable {L R L' R' : ℝ × ℝ} {h₁ h₂ h₃ h₄ h₅ h₆ h₁' h₂' h₃' h₄' h₅' h₆' : ℝ}

variable {δ : ℝ} {x₀ : Fin 8 → ℝ × ℝ} {h₀ : Cells x₀ (Equiv.refl _)} {r : Run five8 twice δ x₀ h₀} {t : ℕ}

/-- A clean state is sound at every mixture of places and targets. -/
theorem not_clean {x y z : Fin 8 → ℝ × ℝ} (ex : plc r 1 0 t = x) (ey : tgt r 1 0 t = y) (s : Fin 8 → ℝ) (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1)
    (hz : ∀ i, partWay (x i) (y i) (s i) = z i) (hB : ∀ (S : GridView 2), Shows hue z 0 0 S → ¬ Sound 8 (palette hue) S) :
    ¬ Clean 1 0 (r.posAt t) (aimAt r t) hue := fun hC => by
  refine hB _ ?_ (hC.2 s hs)
  have e : ∀ j : Fin 8, (((plc r 1 0 t j).1 + s j * ((tgt r 1 0 t j).1 - (plc r 1 0 t j).1), (plc r 1 0 t j).2 + s j * ((tgt r 1 0 t j).2 - (plc r 1 0 t j).2)) : ℝ × ℝ) =
      ((z j).1, (z j).2 - 0) := fun j => by rw [ex, ey, sub_zero]; exact hz j
  refine ⟨fun q hq => ?_, fun j => ?_⟩
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
    exact ⟨j, e j, fun _ _ => rfl⟩
  · exact ⟨hue j, Finset.mem_image.2 ⟨j, Finset.mem_univ j, Prod.ext (e j) rfl⟩, fun _ _ => rfl⟩

theorem part_zero (p z : ℝ × ℝ) : partWay p z 0 = p := by unfold partWay; exact Prod.ext (by simp) (by simp)

/-- With follower `6` on its way to `-5/2` the state is not clean. -/
theorem two_clean (hE : Ends L R) (hr : -(1 / 3) ≤ R.2) (h5 : h₅ = 0 ∨ h₅ = -(3 / 2)) (h6 : h₆ = 0 ∨ h₆ = -(3 / 2))
    (ex : plc r 1 0 t = st L R h₁ h₂ h₃ h₄ h₅ h₆) (ey : tgt r 1 0 t = st L' R' h₁' h₂' h₃' h₄' h₅' (-(5 / 2))) : ¬ Clean 1 0 (r.posAt t) (aimAt r t) hue := by
  have hc : Cells (st L R h₁ h₂ h₃ h₄ h₅ (-(9 / 4))) (Equiv.refl _) := cells_st hE
  refine not_clean (z := st L R h₁ h₂ h₃ h₄ h₅ (-(9 / 4))) ex ey (fun i => if i = 6 then (if h₆ = 0 then 9 / 10 else 3 / 4) else 0) (fun i => by split_ifs <;> norm_num) (fun i => ?_)
    (fun S hV => blind_C sideR hc (sideR.leads hc) rfl h5 hr (.inl rfl) hV)
  by_cases hi : i = 6
  · subst hi
    rw [ite_eq_left rfl]
    show partWay (5 / 2, h₆) (5 / 2, -(5 / 2)) _ = (5 / 2, -(9 / 4))
    unfold partWay
    rcases h6 with rfl | rfl
    · rw [ite_eq_left rfl]; refine Prod.ext ?_ ?_ <;> norm_num
    · rw [ite_eq_right (by norm_num)]; refine Prod.ext ?_ ?_ <;> norm_num
  · rw [ite_eq_right hi, part_zero, ← (upd (L := L) (R := R) (h₁ := h₁) (h₂ := h₂) (h₃ := h₃) (h₄ := h₄) (h₅ := h₅) (h₆ := h₆) (0, 0) (-(9 / 4))).2.2.2.2, Function.update_of_ne hi]

theorem now_open (h : Now (plc r 1 0 t, tgt r 1 0 t)) : ¬ Over r 1 0 t := by
  obtain ⟨-, c0, c1⟩ := nums
  obtain ⟨hc, hs⟩ := now_side h
  have hc : Cells (plc r 1 0 t) (Equiv.refl _) := hc
  have l0 := sideL.leads hc
  have l7 := sideR.leads hc
  have o0 : offs (-(7 / 2)) (plc r 1 0 t 0).1 ≤ 0 := by
    rcases hs with h | h
    · exact h.1.le
    · have : plc r 1 0 t = late := congrArg Prod.fst h
      rw [this, offs_l]; show -((-(7 / 2) : ℝ) + 7 / 2) ≤ 0; norm_num
  rintro (hC | hS | hH)
  · generalize e : (plc r 1 0 t, tgt r 1 0 t) = q at h
    rcases h with ⟨hL, hy⟩ | ⟨hL, hR, hb, hr, h5, h6⟩ | _
    · have ex := congrArg Prod.fst e
      have ey := congrArg Prod.snd e
      rw [show plc r 1 0 t = _ from ex] at hc l7
      exact not_clean ex ey (fun _ => 0) (fun _ => ⟨le_rfl, zero_le_one⟩) (fun i => part_zero _ _)
        (fun S hV => blind_A sideR hc l7 rfl (hy.imp_right .inl) rfl (.inl rfl) hV) hC
    · exact two_clean (ends_of hL hR) hr h5 h6 (congrArg Prod.fst e) (congrArg Prod.snd e) hC
    · exact two_clean ends_B (by unfold BR; norm_num) (.inr rfl) (.inr rfl) (congrArg Prod.fst e) (congrArg Prod.snd e) hC
  · have h : offs (-(7 / 2)) (plc r 1 0 t 0).1 = 2 / 5 := (hS _ 0 l0).1.1
    linarith
  · obtain ⟨H, hA, -, -⟩ := hH
    have hA := (homeAt_iff (x := plc r 1 0 t) (v := 0) (S := Finset.univ.image (plc r 1 0 t)) (fun p => by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, sub_zero]
      exact ⟨fun ⟨j, h⟩ => ⟨j, h.symm⟩, fun ⟨j, h⟩ => ⟨j, h.symm⟩⟩)).1 hA
    rcases hs with ⟨h1, -⟩ | h
    · exact absurd (hA.2.1 _ _ l0).1.1 (not_le.2 h1)
    · have ex : plc r 1 0 t = late := congrArg Prod.fst h
      obtain ⟨b, l, hl, hne⟩ := hA.2.2
      rcases lead_or hc hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [ex] at hne <;> exact hne rfl

/-- **There is no last step in these states.** -/
theorem no_last (hr : ∀ i, r.Looks t i → plc r 1 0 (t + 1) = plc r 1 0 t ∧ tgt r 1 0 t i = plc r 1 0 t i) (h : Now (plc r 1 0 t, tgt r 1 0 t))
    (h' : Now (plc r 1 0 (t + 1), tgt r 1 0 (t + 1))) : ¬ LastStep r 1 0 t := by
  have hc : Cells (plc r 1 0 t) (Equiv.refl _) := (now_side h).1
  have k := now_quiet h
  have k' := now_quiet h'
  rintro (⟨g, ⟨hg, hl, hne⟩, hall⟩ | ⟨β, p, hp, hb, hl, -, hne, ht⟩)
  · obtain ⟨a1, a2⟩ := hr g hl
    have h0 : (plc r 1 0 t 0).1 = -(7 / 2) := hall _ _ (sideL.leads hc)
    have e1 : tgt r 1 0 t = late' := congrArg Prod.snd (k.1 h0)
    have e2 : tgt r 1 0 (t + 1) = late' := congrArg Prod.snd (k'.1 (by rw [← h0]; exact congrArg (fun z => (z 0).1) a1))
    exact hne (by rw [e2, ← e1]; exact a2)
  · obtain ⟨a1, -⟩ := hr p hl
    have k2 := k'.2
    simp only at k2
    rw [a1] at k2
    rcases lead_or hc hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne (k2.2 hb)
    · exact hne (k2.1 hb)

end eight

section eight

variable {b X u v y : ℝ} {l f₁ f₂ f₃ : Fin 8} {x : Fin 8 → ℝ × ℝ}
variable {L R L' R' : ℝ × ℝ} {h₁ h₂ h₃ h₄ h₅ h₆ h₁' h₂' h₃' h₄' h₅' h₆' : ℝ}

/-! ## 5. The looks of the run -/

/-- **One half of a service** under `0` for the colours `κ`: its leader is on the ray of `u`. -/
def Served (κ : Fin 8 → Fin 2) (x : Fin 8 → ℝ × ℝ) (b : ℝ) (l f₁ f₂ f₃ : Fin 8) : Prop :=
  ∃ u s, 0 ≤ s ∧ s ≤ 1 ∧ (u = f₁ ∨ u = f₂ ∨ u = f₃) ∧ x l = onWay b 0 (sig 8 2 b 0 (colOf (Equiv.refl _) u) (rk (palette hue) (κ u))) s ∧
    (u ≠ f₁ → (x f₁).2 = row 0 (rk (palette hue) (κ f₁))) ∧ (u = f₃ → (x f₂).2 = row 0 (rk (palette hue) (κ f₂))) ∧
    ((x f₁).2 = 0 ∨ (x f₁).2 = row 0 (rk (palette hue) (κ f₁))) ∧ ((x f₂).2 = 0 ∨ (x f₂).2 = row 0 (rk (palette hue) (κ f₂))) ∧
    ((x f₃).2 = 0 ∨ (x f₃).2 = row 0 (rk (palette hue) (κ f₃)))

theorem dists (S : Side b l f₁ f₂ f₃) : |colOf (Equiv.refl _) f₁ - b| = 1 ∧ |colOf (Equiv.refl _) f₂ - b| = 2 ∧ |colOf (Equiv.refl _) f₃ - b| = 3 := by
  obtain ⟨h1, h2, h3⟩ := cols S
  rw [h1, h2, h3]
  have : |Real.sign b| = 1 := by rcases mul_self_eq_one_iff.1 S.sign.2 with h | h <;> rw [h] <;> norm_num
  refine ⟨?_, ?_, ?_⟩ <;> rw [sub_right_comm, sub_self, zero_sub, abs_neg, abs_mul, this] <;> norm_num

theorem Served.lead {κ : Fin 8 → Fin 2} (S : Side b l f₁ f₂ f₃) (hc : Cells x (Equiv.refl _)) (H : Served κ x b l f₁ f₂ f₃) : ∃ l u s, Leads x b l ∧ In (Equiv.refl _) b u ∧ 0 ≤ s ∧ s ≤ 1 ∧
    x l = onWay b 0 (sig 8 (palette hue).card b 0 (colOf (Equiv.refl _) u) (rk (palette hue) (κ u))) s ∧
    (∀ f, In (Equiv.refl _) b f → |colOf (Equiv.refl _) f - b| < |colOf (Equiv.refl _) u - b| → (x f).2 = row 0 (rk (palette hue) (κ f))) ∧
    ∀ f, In (Equiv.refl _) b f → (x f).2 = 0 ∨ (x f).2 = row 0 (rk (palette hue) (κ f)) := by
  obtain ⟨u, s, s0, s1, hu, h, n1, n2, g1, g2, g3⟩ := H
  obtain ⟨d1, d2, d3⟩ := dists S
  obtain ⟨⟨e1, e2, e3⟩, -⟩ := S.ne
  refine ⟨l, u, s, S.leads hc, S.mem.2 hu, s0, s1, by rw [card8]; exact h, fun f hf hlt => ?_, fun f hf => ?_⟩
  · rcases S.mem.1 hf with rfl | rfl | rfl <;> rcases hu with rfl | rfl | rfl <;> simp only [d1, d2, d3] at hlt <;>
      first
        | exact n1 e1.symm
        | exact n1 e2.symm
        | exact n2 rfl
        | exact absurd hlt (by norm_num)
  · rcases S.mem.1 hf with rfl | rfl | rfl
    exacts [g1, g2, g3]

theorem post_mk {κ : Fin 8 → Fin 2} (hc : Cells x (Equiv.refl _)) (two : ∃ f g : Fin 8, (f ≠ 0 ∧ f ≠ 7) ∧ (g ≠ 0 ∧ g ≠ 7) ∧ κ f ≠ κ g)
    (HL : Served κ x (-(7 / 2)) 0 1 2 3) (HR : Served κ x (7 / 2) 7 6 5 4) : Post (Equiv.refl _) hue κ 0 x := by
  refine ⟨hc, fun j => mem8 _, ?_, fun b hb => ?_⟩
  · obtain ⟨f, g, hf, hg, h⟩ := two
    exact ⟨f, g, fol8.2 hf, fol8.2 hg, h⟩
  · rcases (base8 b).1 hb with rfl | rfl
    exacts [HR.lead sideR hc, HL.lead sideL hc]

theorem way_pt {C D s : ℝ} : onWay b 0 (pt b C (0 - D)) s = pt b (s * C) (-(s * D)) := by
  unfold onWay pt; exact Prod.ext (by simp only; ring) (by simp only; ring)

section served

variable {κ : Fin 8 → Fin 2} (S : Side b l f₁ f₂ f₃)
include S

theorem served_ray (k1 : κ f₁ = 0) (h : x l = pt b c₁ (-(c₁ / c₀ * s₀))) (h1 : (x f₁).2 = 0) (h2 : (x f₂).2 = 0) (h3 : (x f₃).2 = 0) : Served κ x b l f₁ f₂ f₃ := by
  obtain ⟨⟨-, -⟩, c0, c1⟩ := nums
  obtain ⟨⟨m1, m2, m3⟩, -⟩ := more
  have p : 0 < c₀ := by linarith
  refine ⟨f₁, c₁ / c₀, by positivity, (div_le_one p).2 m1.le, .inl rfl, ?_, fun h => absurd rfl h, fun h => absurd h S.ne.1.2.1, .inl h1, .inl h2, .inl h3⟩
  rw [k1, rk0, (sg₁ S).1, way_pt, h, div_mul_cancel₀ _ p.ne']

theorem served_1 (k1 : κ f₁ = 1) (h : x l = pt b c₁ (-s₁)) (h1 : (x f₁).2 = 0) (h2 : (x f₂).2 = 0) (h3 : (x f₃).2 = 0) : Served κ x b l f₁ f₂ f₃ := by
  refine ⟨f₁, 1, zero_le_one, le_rfl, .inl rfl, ?_, fun h => absurd rfl h, fun h => absurd h S.ne.1.2.1, .inl h1, .inl h2, .inl h3⟩
  rw [k1, rk1, (sg₁ S).2, way_pt, h, one_mul, one_mul]

theorem served_2 (k1 : κ f₁ = 0) (k2 : κ f₂ = 1) (h : x l = pt b q₀ (-q₀)) (h1 : (x f₁).2 = -(3 / 2)) (h2 : (x f₂).2 = 0) (h3 : (x f₃).2 = 0) : Served κ x b l f₁ f₂ f₃ := by
  have e1 : (x f₁).2 = row 0 (rk (palette hue) (κ f₁)) := by rw [k1, rk0, r1, h1]; norm_num
  refine ⟨f₂, 1, zero_le_one, le_rfl, .inr (.inl rfl), ?_, fun _ => e1, fun h => absurd h S.ne.1.2.2, .inr e1, .inl h2, .inl h3⟩
  rw [k2, rk1, (sg₂ S).2, way_pt, h, one_mul]

theorem served_far {s : ℝ} (k1 : κ f₁ = 0) (k2 : κ f₂ = 0) (k3 : κ f₃ = 1) (s0 : 0 ≤ s) (s1 : s ≤ 1) (h : x l = pt b (s * s₁) (-(s * c₁))) (h1 : (x f₁).2 = -(3 / 2)) (h2 : (x f₂).2 = -(3 / 2))
    (h3 : (x f₃).2 = 0 ∨ (x f₃).2 = -(5 / 2)) : Served κ x b l f₁ f₂ f₃ := by
  have e1 : (x f₁).2 = row 0 (rk (palette hue) (κ f₁)) := by rw [k1, rk0, r1, h1]; norm_num
  have e2 : (x f₂).2 = row 0 (rk (palette hue) (κ f₂)) := by rw [k2, rk0, r1, h2]; norm_num
  refine ⟨f₃, s, s0, s1, .inr (.inr rfl), ?_, fun _ => e1, fun _ => e2, .inr e1, .inr e2, h3.imp_right fun h3 => ?_⟩
  · rw [k3, rk1, sg₃ S, way_pt, h]
  · rw [k3, rk1, r2, h3]; norm_num

end served

/-- The destination of the look of `i` at the places `x` is `d`. -/
def Dest (x : Fin 8 → ℝ × ℝ) (i : Fin 8) (d : ℝ × ℝ) : Prop :=
  ∀ Q s, Sight (lower (x i).2 x) hue i Q → GridStep 1 8 (palette hue) Q (x i).1 s → (s.1, s.2 + (x i).2) = d

/-- **A follower at a signal point's end obeys**, whatever its own colour is: `i` takes the colour `a` for its own. -/
theorem look_call (S : Side b l f₁ f₂ f₃) {κ : Fin 8 → Fin 2} (T : Post (Equiv.refl _) hue κ 0 x) {i : Fin 8} (hκ : ∀ j, j ≠ i → κ j = hue j)
    (hi : In (Equiv.refl _) b i) (hs : x l = sig 8 2 b 0 (colOf (Equiv.refl _) i) 2) (h0 : (x i).2 = 0) : Dest x i ((x i).1, -(5 / 2)) := fun Q s hQ hG => by
  have hc := T.cells
  have H : SevenPoor.Called (Equiv.refl _) hue x b i 0 2 := by
    refine ⟨S.base, hi, by norm_num, by rw [card8], ⟨l, S.leads hc, by rw [card8]; exact hs⟩, fun g hg hb => ?_⟩
    obtain ⟨-, -, -, -, -, -, -, -, -, h5⟩ := T.lead b S.base
    have := h5 g hb
    rw [hκ g hg] at this
    exact this
  rw [called_step five8 odd8 hc H (by rw [r2, h0]; norm_num) h0.le hQ (T.gate five8 odd8 hκ hQ) hG, r2]
  exact Prod.ext rfl (by simp only; ring)

theorem no_fol0 {p : Fin 8} (hp : p = 0 ∨ p = 7) : ¬ Fol (Equiv.refl (Fin 8)) p := fun h => by
  have := fol8.1 h; rcases hp with rfl | rfl; exacts [this.1 rfl, this.2 rfl]

/-- A follower off its row in the half of `b`. -/
theorem off_in (T : Post (Equiv.refl _) hue hue 0 x) (S : Side b l f₁ f₂ f₃) {g : Fin 8} (hg : Service.OffRow hue x 0 g) (ho : Own b (x g).1) : g = f₁ ∨ g = f₂ ∨ g = f₃ :=
  S.mem.1 (in_of S T.cells (S.leads T.cells) (T.near five8 odd8 (S.leads T.cells)).1 hg.1 ho)

theorem at_f (hc : Cells x (Equiv.refl _)) {f : Fin 8} (hf : In (Equiv.refl _) b f) : Foll 8 (x f).1 ∧ Own b (x f).1 :=
  ⟨foll_of five8 hc hf.1, by rw [at_col five8 hc hf.1]; exact hf.2⟩

theorem sigFor₃ (S : Side b l f₁ f₂ f₃) (hc : Cells x (Equiv.refl _)) : signalFor hue x b 0 f₃ = pt b s₁ (0 - c₁) := by
  unfold signalFor
  rw [at_col five8 hc (S.mem.2 (.inr (.inr rfl))).1, card8, S.hues.2.2.2, rk1, sg₃ S]

theorem rowOf₀ (S : Side b l f₁ f₂ f₃) : rowOf hue 0 f₁ = -(3 / 2) ∧ rowOf hue 0 f₂ = -(3 / 2) ∧ rowOf hue 0 f₃ = -(5 / 2) := by
  obtain ⟨-, u2, u3, u4⟩ := S.hues
  refine ⟨?_, ?_, ?_⟩
  · show row 0 (rk (palette hue) (hue f₁)) = _; rw [u2, rk0, r1]; norm_num
  · show row 0 (rk (palette hue) (hue f₂)) = _; rw [u3, rk0, r1]; norm_num
  · show row 0 (rk (palette hue) (hue f₃)) = _; rw [u4, rk1, r2]; norm_num

/-- **The leader on the ray of the third follower goes to its signal point**, if the two others of its half are on their rows. -/
theorem look_far (S : Side b l f₁ f₂ f₃) (T : Post (Equiv.refl _) hue hue 0 x) {s : ℝ} (s0 : 0 < s) (h : x l = pt b (s * s₁) (-(s * c₁))) (h1 : (x f₁).2 = -(3 / 2)) (h2 : (x f₂).2 = -(3 / 2))
    (h3 : (x f₃).2 = 0) : Dest x l (pt b s₁ (-c₁)) := fun Q s' hQ hG => by
  obtain ⟨⟨p0, -⟩, -⟩ := nums
  have hc := T.cells
  have hl := S.leads hc
  have tm := T.team five8 odd8 two_hues twice
  obtain ⟨a1, a2, a3⟩ := rowOf₀ S
  have i3 := S.mem.2 (.inr (.inr rfl) : f₃ = f₁ ∨ f₃ = f₂ ∨ f₃ = f₃)
  have neg : offs b (x l).1 < 0 := by rw [h, offs_pt S]; linarith [mul_pos s0 p0]
  have o3 : Service.OffRow hue x 0 f₃ := ⟨(at_f hc i3).1, by rw [a3, h3]; norm_num⟩
  refine ((serve_go tm (T.serve five8 odd8 tm) ⟨f₃, o3⟩ hl (fun e => ?_) (T.unit five8 odd8 hl neg hQ hG)).2 f₃ s o3 (at_f hc i3).2 s0 ?_ fun g hg ho => ?_).trans ?_
  · rw [e, offs_base S.sign.1] at neg; exact lt_irrefl _ neg
  · rw [sigFor₃ S hc, way_pt, h]
  · rcases off_in T S hg ho with rfl | rfl | rfl
    · exact absurd (h1.trans a1.symm) hg.2
    · exact absurd (h2.trans a2.symm) hg.2
    · rfl
  · rw [sigFor₃ S hc, zero_sub]

/-- **The leader goes home** when its half is on its rows and the other one is not. -/
theorem look_home (S : Side b l f₁ f₂ f₃) (T : Post (Equiv.refl _) hue hue 0 x) (h : x l = pt b s₁ (-c₁)) (h1 : (x f₁).2 = -(3 / 2)) (h2 : (x f₂).2 = -(3 / 2))
    (h3 : (x f₃).2 = -(5 / 2)) (todo : ∃ f, Service.OffRow hue x 0 f) : Dest x l (b, 0) := fun Q s' hQ hG => by
  obtain ⟨⟨p0, -⟩, -⟩ := nums
  have hc := T.cells
  have hl := S.leads hc
  have tm := T.team five8 odd8 two_hues twice
  obtain ⟨a1, a2, a3⟩ := rowOf₀ S
  have neg : offs b (x l).1 < 0 := by rw [h, offs_pt S]; linarith
  refine (serve_go tm (T.serve five8 odd8 tm) todo hl (fun e => ?_) (T.unit five8 odd8 hl neg hQ hG)).1 fun g hg ho => ?_
  · rw [e, offs_base S.sign.1] at neg; exact lt_irrefl _ neg
  · rcases off_in T S hg ho with rfl | rfl | rfl
    · exact hg.2 (h1.trans a1.symm)
    · exact hg.2 (h2.trans a2.symm)
    · exact hg.2 (h3.trans a3.symm)

/-- **A leader at the distance `c₁` whose view is not sound breaks**: straight down if all followers are at `0`, level outwards if one is at `-3/2`. -/
theorem look_break (S : Side b l f₁ f₂ f₃) (hc : Cells x (Equiv.refl _)) (near : ∀ b j, Leads x b j → Near (x j).1 b) (h : x l = pt b c₁ y)
    (blind : ∀ (v : ℝ) (W : GridView 2), Shows hue x l v W → ¬ Sound 8 (palette hue) W) :
    ((∀ j, Fol (Equiv.refl _) j → (x j).2 = 0) → -1 < y ∧ y ≤ 3 / 4 → Dest x l (pt b c₁ (-6))) ∧
      ((∃ j, Fol (Equiv.refl _) j ∧ (x j).2 = -(3 / 2)) → -(3 / 4) < y → Dest x l (pt b (-(1 / 2)) y)) := by
  obtain ⟨-, c0, c1⟩ := nums
  have hl := S.leads hc
  have on : offs b (x l).1 = -c₁ := by rw [h, offs_pt S]
  have yy : (x l).2 = y := by rw [h]; rfl
  have nl := no_fol0 S.ne.2
  have κ2 : (((palette hue).card : ℕ) : ℝ) = 2 := by rw [card8]; norm_num
  have key : ∀ Q s, Sight (lower (x l).2 x) hue l Q → GridStep 1 8 (palette hue) Q (x l).1 s →
      ∃ w, (∃ j, Fol (Equiv.refl _) j ∧ w = (x j).2 - y) ∧ (∀ j, Fol (Equiv.refl _) j → w ≤ (x j).2 - y) ∧ BreakAt 1 8 (palette hue).card Q b (x l).1 w s := fun Q s hQ hs => by
    have hv := view_pts hQ
    rcases hs with ⟨⟨H, h⟩, -⟩ | ⟨-, ⟨-, h, hW, -⟩ | ⟨-, ⟨h', -⟩ | ⟨-, b₁, hb₁, hw₁, hs⟩⟩⟩
    · have := (((homeAt_iff hv).1 h).2.1 _ _ hl).1.1
      rw [on] at this; linarith
    · have := (((waitAt_iff hv).1 hW).1 _ _ hl).1
      rw [on] at this; linarith
    · exact absurd hl.2 (h' _ hl.1)
    obtain rfl := wide_unique five8 hb₁ hl.1 hw₁ hl.2
    rcases hs with ⟨⟨k, -, hS⟩, -⟩ | ⟨-, w, ⟨⟨q, hq, hqf, hqw⟩, hw⟩, hB⟩
    · exact absurd hS (blind _ _ (shows_lead hQ k))
    have hT : tidy 8 Q = Q := tidy_eq fun q hq b' hb' hw => by
      obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
      exact near b' j ⟨hb', hw⟩
    rw [hT] at hq hw
    refine ⟨w, ?_, fun j hj => ?_, hB⟩
    · obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
      have hqw : (x j).2 - (x l).2 = w := hqw
      refine ⟨j, fun hb => hqf _ hb (near _ j ((Settle.lead_iff five8 hc).2 ⟨hb, rfl⟩)), by rw [← hqw, yy]⟩
    · have := hw _ (hQ.mem (j := j) fun e => nl (e ▸ hj)) (foll_of five8 hc hj)
      have this : w ≤ (x j).2 - (x l).2 := this
      rwa [yy] at this
  constructor
  · rintro flat ⟨hy0, hy⟩ Q s hQ hs
    obtain ⟨w, ⟨j, hj, e⟩, -, hB⟩ := key Q s hQ hs
    rw [flat j hj, zero_sub] at e
    unfold BreakAt at hB
    rw [on, κ2] at hB
    rcases hB with ⟨h25, -⟩ | ⟨-, ⟨h2, -⟩ | ⟨-, ⟨⟨-, h2⟩, -⟩ | ⟨-, rfl⟩⟩⟩
    · linarith
    · rw [e] at h2; linarith
    · exfalso; rw [e] at h2; linarith
    · rw [yy, h]
      refine Prod.ext rfl ?_
      show w - 2 * 2 - 2 + y = -6
      rw [e]; ring
  · rintro ⟨j, hj, e0⟩ hy Q s hQ hs
    obtain ⟨w, -, hw, hB⟩ := key Q s hQ hs
    have hw := hw j hj
    rw [e0] at hw
    unfold BreakAt at hB
    rw [on, κ2] at hB
    rcases hB with ⟨h25, -⟩ | ⟨-, ⟨h2, -⟩ | ⟨-, ⟨-, rfl⟩ | ⟨h2, -⟩⟩⟩
    · linarith
    · linarith
    · unfold outward
      rw [ite_eq_right S.sign.1, yy]
      exact Prod.ext (by show b + Real.sign b / 2 = b - Real.sign b * -(1 / 2); ring) (zero_add _)
    · exact absurd ⟨by linarith, by linarith⟩ h2

end eight

section eight

variable {b X u v y : ℝ} {l f₁ f₂ f₃ : Fin 8} {x : Fin 8 → ℝ × ℝ}
variable {L R L' R' : ℝ × ℝ} {h₁ h₂ h₃ h₄ h₅ h₆ h₁' h₂' h₃' h₄' h₅' h₆' : ℝ}

/-! ## 6. The last look of a leader, and the look of the last step -/

/-- There is a unique destination, in the cell of the robot. -/
theorem dest_ex (hc : Cells x (Equiv.refl _)) (i : Fin 8) : ∃ d : ℝ × ℝ, Dest x i d ∧ FCol 8 (i : ℕ) d.1 ∧ Turn hue x i 1 d := by
  have hQ : Sight (lower (x i).2 x) hue i ((Finset.univ.erase i).image fun j => (lower (x i).2 x j, hue j)) := fun q => by
    simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun ⟨j, h, e⟩ => ⟨j, h, e.symm⟩, fun ⟨j, h, e⟩ => ⟨j, h, e.symm⟩⟩
  have hF := Settle.facts_of (x := lower (x i).2 x) five8 hc hQ
  obtain ⟨s₀, h₀, hu⟩ := gridStep_existsUnique (σ := 1) (.inl rfl) hF
  have hd : FCol 8 (i : ℕ) s₀.1 := gridStep_cell (.inl rfl) hF (hc i) h₀
  refine ⟨(s₀.1, s₀.2 + (x i).2), fun Q s hQ' hs => ?_, hd, ⟨_, 1, 1, s₀, .inl rfl, hQ, h₀, zero_le_one, le_rfl, (part_one _ _).symm, .inl rfl⟩⟩
  obtain rfl : Q = _ := Finset.ext fun q => (hQ' q).trans (hQ q).symm
  rw [hu s hs]

/-- **The leader goes home from the last signal point** when all followers are on their rows. -/
theorem look_final (S : Side b l f₁ f₂ f₃) (T : Post (Equiv.refl _) hue hue 0 x) (h : x l = pt b s₁ (-c₁)) (hr : ∀ f, Foll 8 (x f).1 → (x f).2 = rowOf hue 0 f) :
    Dest x l (b, 0) := by
  obtain ⟨⟨p0, p1⟩, c0, c1⟩ := nums
  have hc := T.cells
  have hl := S.leads hc
  have tm := T.team five8 odd8 two_hues twice
  have on : offs b (x l).1 = -s₁ := by rw [h, offs_pt S]
  have hf₁ : Foll 8 (x f₁).1 := (at_f hc (S.mem.2 (.inl rfl))).1
  obtain ⟨d, h1, -, hT⟩ := dest_ex hc l
  have hW : ¬ ∃ H, WaitX x H := fun ⟨H, h⟩ => by have := (h.1 _ _ hl).1; rw [on] at this; linarith
  have hH : ¬ ∃ H, HomeX x H := fun ⟨H, h⟩ => by have := (h.2.1 _ _ hl).1.1; rw [on] at this; linarith
  have nl := no_fol0 S.ne.2
  have hI : InService 8 (palette hue) (seenBy hue x l 1) 0 := T.service five8 odd8 (fun q hq => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
      exact ⟨j, rfl, fun hj => ite_eq_right fun e : j = l => nl (e ▸ hj)⟩)
    fun j => ⟨_, Finset.mem_image.2 ⟨j, Finset.mem_univ j, rfl⟩, fun hj => ite_eq_right fun e : j = l => nl (e ▸ hj)⟩
  have ne : (x l).1 ≠ b := fun e => by rw [e, offs_base S.sign.1] at on; linarith
  obtain ⟨zt, β, b0, b1, ez, hd, hzt⟩ := SevenSeenOver.lead_go tm odd8 hl hT hH hW (fun b l hl => (T.near five8 odd8 hl).2) (mem8 1)
    (SevenServiceFirst.final_of_rows tm hl hI hr) ⟨f₁, hf₁, by unfold gap; rw [hr f₁ hf₁, sub_self]⟩
  have e : zt = (b, 0) := by
    rcases hzt with ⟨-, h⟩ | ⟨h, -⟩
    exacts [h, absurd h ne]
  have eβ : β = 1 := by
    refine hd.resolve_right fun h' => ?_
    obtain ⟨-, -, -, -, n1, -⟩ := more
    rw [ez, e, h] at h'
    have h' : (1 : ℝ) ^ 2 ≤ (b - Real.sign b * s₁ + β * (b - (b - Real.sign b * s₁)) - (b - Real.sign b * s₁)) ^ 2 + (-c₁ + β * (0 - -c₁) - -c₁) ^ 2 := by
      unfold Service.sqDist partWay pt at h'
      exact h'
    have e2 : (b - Real.sign b * s₁ + β * (b - (b - Real.sign b * s₁)) - (b - Real.sign b * s₁)) ^ 2 + (-c₁ + β * (0 - -c₁) - -c₁) ^ 2 = β ^ 2 * (1 / 9) := by
      linear_combination (β ^ 2 * s₁ ^ 2) * S.sign.2 + β ^ 2 * n1
    rw [e2] at h'
    have : β ^ 2 ≤ 1 := pow_le_one₀ b0 b1
    linarith
  rw [ez, eβ, part_one, e] at h1
  exact h1

theorem late_cells : Cells late (Equiv.refl _) := cells_st ends_B

theorem late_post : Post (Equiv.refl _) hue hue 0 late := by
  have h : ∀ {b l f₁ f₂ f₃}, Side b l f₁ f₂ f₃ → late l = (b, 0) → (late f₁).2 = -(3 / 2) → (late f₂).2 = -(3 / 2) → (late f₃).2 = -(5 / 2) → Served hue late b l f₁ f₂ f₃ :=
    fun {b l f₁ f₂ f₃} S h h1 h2 h3 => served_far (s := 0) S S.hues.2.1 S.hues.2.2.1 S.hues.2.2.2 le_rfl zero_le_one
      (by rw [h]; unfold pt; exact Prod.ext (by simp) (by simp)) h1 h2 (.inr h3)
  exact post_mk late_cells ⟨1, 3, by decide, by decide, by decide⟩ (h sideL rfl rfl rfl rfl) (h sideR rfl rfl rfl rfl)

theorem late_team : Team late hue (Equiv.refl _) := late_post.team five8 odd8 two_hues twice

theorem late_home {β : ℝ} {p : Fin 8} (hp : Leads late β p) : (late p).1 = β ∧ late p = (β, 0) := by
  rcases lead_or late_cells hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩

theorem late_rows (j : Fin 8) (hj : j ≠ 0 ∧ j ≠ 7) : (late j).2 = rowOf hue 0 j := by
  obtain ⟨a1, a2, a3⟩ := rowOf₀ sideL
  obtain ⟨b1, b2, b3⟩ := rowOf₀ sideR
  fin_cases j
  · exact absurd rfl hj.1
  · exact a1.symm
  · exact a2.symm
  · exact a3.symm
  · exact b3.symm
  · exact b2.symm
  · exact b1.symm
  · exact absurd rfl hj.2

theorem late_foll {j : Fin 8} : Foll 8 (late j).1 → j ≠ 0 ∧ j ≠ 7 := fun hf => fol8.1 fun hb => late_team.not_foll ((Settle.lead_iff five8 late_cells).2 ⟨hb, rfl⟩) hf

theorem hue_one : ∀ {j : Fin 8}, j ≠ 0 ∧ j ≠ 7 → hue j = 1 → j = 3 ∨ j = 4 := by decide

/-- **What follower `4` reads at the last step**: its true colour and the level `0`. -/
theorem late_views : Views hue late 4 1 0 := by
  have g : ∀ f, Foll 8 (late f).1 → gap hue late 0 f = 0 := fun f hf => by unfold gap; rw [late_rows f (late_foll hf), sub_self]
  have o : (late 4).2 - row 0 (rk (palette hue) 1) = 0 := by rw [rk1, r2]; show (-(5 / 2) : ℝ) - _ = 0; norm_num
  refine ⟨mem8 1, fun f _ hf => ?_, ?_⟩
  · rw [g f hf, abs_zero]; exact ⟨by norm_num, fun h => absurd rfl h⟩
  · rw [o, abs_zero]; exact ⟨by norm_num, fun h => absurd rfl h⟩

end eight

section eight

variable {b X u v y : ℝ} {l f₁ f₂ f₃ : Fin 8} {x : Fin 8 → ℝ × ℝ}
variable {L R L' R' : ℝ × ℝ} {h₁ h₂ h₃ h₄ h₅ h₆ h₁' h₂' h₃' h₄' h₅' h₆' : ℝ}

/-- If all followers are on their rows, that height is read, and it is legitimate. -/
theorem read_of {W : GridView 2} {Ξ : ℝ} (hr : ∀ q ∈ W, Foll 8 q.1.1 → off (palette hue) Ξ q = 0) (hne : ∃ q ∈ W, Foll 8 q.1.1) :
    Reading 8 (palette hue) W Ξ ∧ Legit 8 (palette hue) W Ξ := by
  have nc : ∀ q ∈ W, Foll 8 q.1.1 → ∀ b, ¬ Calls 8 (palette hue) W Ξ q b := fun q hq hf b hc => by
    rcases hc.2.2 with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [hr q hq hf] at h <;> exact lt_irrefl _ h
  have leg : Legit 8 (palette hue) W Ξ := fun q hq hf b hc => absurd hc (nc q hq hf b)
  obtain ⟨q0, hq0, hf0⟩ := hne
  refine ⟨⟨⟨⟨⟨q0, hq0, hf0, sub_eq_zero.1 (hr q0 hq0 hf0)⟩, fun q hq hf => ⟨by rw [hr q hq hf, abs_zero]; norm_num, fun h => absurd (hr q hq hf) h⟩,
    fun q hq q' _ hf _ b hc => absurd hc (nc q hq hf b)⟩, fun q hq q' _ hf _ h => absurd (hr q hq hf) h⟩, .inl leg, ?_⟩, leg⟩
  rintro Ξ' ⟨⟨⟨q, hq, hf, e⟩, -⟩, -⟩ -
  have e1 := hr q hq hf
  have e2 : off (palette hue) Ξ' q = 0 := sub_eq_zero.2 e
  unfold off row at e1 e2
  linarith

/-- **The last signal of follower `4`**: `1/4` below its row, by the rules. -/
theorem late_step {Q : GridView 2} (hQ : Sight (lower (late 4).2 late) hue 4 Q) : GridStep 1 8 (palette hue) Q (late 4).1 ((late 4).1, -(1 / 4)) := by
  have hc := late_cells
  have tm := late_team
  have h4 : (late 4).2 = -(5 / 2) := rfl
  have u4 : (late 4).1 = 1 / 2 := rfl
  have F4 : Fol (Equiv.refl (Fin 8)) 4 := fol8.2 (by decide)
  have hf4 : Foll 8 (late 4).1 := foll_of five8 hc F4
  have hv := view_pts hQ
  have o0 : ∀ {b j}, Leads late b j → offs b (late j).1 = 0 := fun hl => by rw [(late_home hl).1, offs_base (ne_zero five8 odd8 hl.1)]
  have c1 : ¬ ∃ H, HomeAt 8 (pts Q (late 4).1) H := fun ⟨H, h⟩ => by
    obtain ⟨b, l, hl, hne⟩ := ((homeAt_iff hv).1 h).2.2
    exact hne (late_home hl).1
  have c2 : ¬ ∃ h, WaitAt 8 (pts Q (late 4).1) h := fun ⟨H, h⟩ => by
    have := (((waitAt_iff hv).1 h).1 _ _ (sideR.leads hc)).1
    rw [o0 (sideR.leads hc)] at this; norm_num at this
  have hT : tidy 8 Q = Q := tidy_eq fun q hq b' hb' hw => by
    obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
    exact tm.lead_near (show Leads late b' j from ⟨hb', hw⟩)
  obtain ⟨W, hW⟩ : ∃ W, W = insert (((late 4).1, (0 : ℝ)), (1 : Fin 2)) Q := ⟨_, rfl⟩
  have hI : ∀ q, q ∈ W ↔ ∃ j, q = (((late j).1, (late j).2 + 5 / 2), hue j) := fun q => by
    rw [hW, Finset.mem_insert, hQ q]
    have low : ∀ j, lower (late 4).2 late j = ((late j).1, (late j).2 + 5 / 2) := fun j => Prod.ext rfl (by show (late j).2 - (late 4).2 = _; rw [h4, sub_neg_eq_add])
    constructor
    · rintro (rfl | ⟨j, -, rfl⟩)
      · exact ⟨4, Prod.ext (Prod.ext rfl (by rw [h4]; simp)) rfl⟩
      · exact ⟨j, by rw [low]⟩
    · rintro ⟨j, rfl⟩
      by_cases hj : j = 4
      · subst hj; exact .inl (Prod.ext (Prod.ext rfl (by rw [h4]; simp)) rfl)
      · exact .inr ⟨j, hj, by rw [low]⟩
  have m : ∀ j, (((late j).1, (late j).2 + 5 / 2), hue j) ∈ W := fun j => (hI _).2 ⟨j, rfl⟩
  have hr : ∀ q ∈ W, Foll 8 q.1.1 → off (palette hue) (5 / 2) q = 0 := fun q hq hf => by
    obtain ⟨j, rfl⟩ := (hI q).1 hq
    have h := late_rows j (late_foll hf)
    unfold rowOf row at h
    unfold off row
    simp only
    rw [h]; ring
  have R := read_of hr ⟨_, m 4, hf4⟩
  have leads : ∀ {b l}, Base 8 b → l ∈ W → Near l.1.1 b → l.1 = (b, 5 / 2) ∧ l.2 = 1 := by
    intro b l hb hl hn
    obtain ⟨j, rfl⟩ := (hI l).1 hl
    have hl : Leads late b j := ⟨hb, wide_of_near hn⟩
    have h2 := (late_home hl).2
    refine ⟨by rw [h2]; simp, ?_⟩
    rcases lead_or hc hl with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide
  have need : Needs 8 (palette hue) W (5 / 2) (late 4).1 1 (7 / 2) := by
    refine ⟨baseR, fun q hq hf hcol => ?_, _, m 7, rfl, by decide, ?_⟩
    · obtain ⟨j, rfl⟩ := (hI q).1 hq
      have hcol : hue j = 1 := hcol
      rcases hue_one (late_foll hf) hcol with rfl | rfl
      · show |(1 / 2 : ℝ) - 7 / 2| ≤ |(-(1 / 2) : ℝ) - 7 / 2|
        rw [abs_of_neg (by norm_num), abs_of_neg (by norm_num)]; norm_num
      · exact le_rfl
    · rw [rk1, r2]; show (0 : ℝ) + 5 / 2 ≠ _; norm_num
  have own : Own (7 / 2) (late 4).1 := by show (0 : ℝ) ≤ 1 / 2 * (7 / 2); norm_num
  have rep : Reply 8 (palette hue) W (late 4).1 1 (5 / 2) ((late 4).1, -(1 / 4)) := by
    refine .inr ⟨fun h => h.2 R.2, .inl ⟨⟨⟨_, need⟩, ?_⟩, .inl ⟨⟨fun b hb l hl hn => ?_, fun q hq hf _ => sub_eq_zero.1 (hr q hq hf)⟩,
      .inl ⟨⟨_, need, own⟩, ?_⟩⟩⟩⟩
    · rintro ⟨b, hb, l, hl, hn, hlt, -⟩
      rw [(leads hb hl hn).2] at hlt
      exact lt_irrefl _ hlt
    · rw [(leads hb hl hn).1]; exact ⟨rfl, .inl rfl⟩
    · rw [rk1, r2]; norm_num
  refine .inr ⟨c1, .inr ⟨c2, .inl ⟨(fol_iff five8 hc).1 F4, .inl ⟨late_post.gate five8 odd8 (fun _ _ => rfl) hQ, .inr ⟨?_, .inr ⟨?_, .inl ⟨?_, ?_⟩⟩⟩⟩⟩⟩⟩
  · rw [hT]
    rintro ⟨t', b, hb, l, hl, hn, Ξ, k, ⟨hs, k1, k2, ho, -⟩, -⟩
    rw [(leads hb (by rw [hW]; exact Finset.mem_insert_of_mem hl) hn).1] at hs
    have h1 := (sig_point (Ξ := Ξ) five8 odd8 hb (tm.onCol hf4) ho hf4 k1 k2).1
    have h2 := congrArg Prod.fst hs
    have h2 : b = (sig 8 (palette hue).card b Ξ (late 4).1 k).1 := h2
    rw [← h2, offs_base (ne_zero five8 odd8 hb)] at h1
    exact lt_irrefl _ h1
  · rintro ⟨b, hb, l, hl, hw, hne⟩
    obtain ⟨j, -, rfl⟩ := (hQ l).1 hl
    exact hne (late_home (show Leads late b j from ⟨hb, hw⟩)).1
  · rw [hT]; exact ⟨1, mem8 1, _, hW ▸ R.1⟩
  · rw [hT]; exact ⟨1, mem8 1, 5 / 2, hW ▸ R.1, hW ▸ rep⟩

/-- **The look of the last step**: follower `4` gives a last signal, `1/4` below its row. -/
theorem look_last : Dest late 4 (1 / 2, -(11 / 4)) := by
  obtain ⟨d, h1, -, ⟨Q, -, -, -, -, hQ, -⟩⟩ := dest_ex late_cells 4
  have h2 := h1 Q _ hQ (late_step hQ)
  have h3 : ((late 4).1, -(1 / 4) + (late 4).2) = ((1 / 2 : ℝ), (-(11 / 4) : ℝ)) := by
    show ((1 / 2 : ℝ), -(1 / 4) + (-(5 / 2) : ℝ)) = _
    norm_num
  rw [← h2, h3] at h1
  exact h1

end eight

section eight

variable {b X u v y : ℝ} {l f₁ f₂ f₃ : Fin 8} {x : Fin 8 → ℝ × ℝ}
variable {L R L' R' : ℝ × ℝ} {h₁ h₂ h₃ h₄ h₅ h₆ h₁' h₂' h₃' h₄' h₅' h₆' : ℝ}

/-! ## 7. The run -/

/-- The depth of the parking place of the left leader, on the ray of follower `1`, and the distance from the base of the place where a leader waits on the ray of the third follower. -/
def t₁ : ℝ := c₁ / c₀ * s₀
@[inherit_doc t₁] def o₁ : ℝ := q₀ / c₁ * s₁

theorem stops : (0 < t₁ ∧ t₁ < s₁) ∧ 0 < o₁ ∧ o₁ < s₁ := by
  obtain ⟨⟨s0, s1⟩, c0, c1⟩ := nums
  obtain ⟨⟨m1, m2, m3⟩, -, ⟨m6, m7, m8, m9⟩, n0, n1, -⟩ := more
  have p0 : 0 < c₀ := by linarith
  have p1 : 0 < c₁ := by linarith
  have p2 : 0 < q₀ := by linarith
  have a1 : c₁ / c₀ < 1 := (div_lt_one p0).2 m1
  have a2 : q₀ / c₁ < 1 := (div_lt_one p1).2 m7
  have a3 : s₀ < s₁ := by nlinarith
  unfold t₁ o₁
  refine ⟨⟨by positivity, ?_⟩, by positivity, ?_⟩
  · nlinarith [mul_pos (sub_pos.2 a1) m3]
  · nlinarith [mul_pos (sub_pos.2 a2) s0]

theorem far_eq : pt b o₁ (-q₀) = pt b (q₀ / c₁ * s₁) (-(q₀ / c₁ * c₁)) := by
  obtain ⟨-, c0, -⟩ := nums
  rw [div_mul_cancel₀ _ (by linarith : c₁ ≠ 0)]; rfl

theorem way_v {w β : ℝ} : partWay (pt b u v) (pt b u w) β = pt b u (v + β * (w - v)) := by unfold partWay pt; exact Prod.ext (by simp) rfl
theorem way_h {w β : ℝ} : partWay (pt b u v) (pt b w v) β = pt b (u + β * (w - u)) v := by unfold partWay pt; exact Prod.ext (by simp only; ring) (by simp)
theorem way_f {a w β : ℝ} : partWay (a, v) (a, w) β = (a, v + β * (w - v)) := by unfold partWay; exact Prod.ext (by simp) rfl

theorem endL (h : -(1 / 2) ≤ u ∧ u < 1 / 3) : -4 ≤ (pt (-(7 / 2)) u v).1 ∧ (pt (-(7 / 2)) u v).1 < -(7 / 2) + 1 / 3 := by
  rw [pt_L]; constructor <;> simp only <;> linarith [h.1, h.2]
theorem endR (h : -(1 / 2) ≤ u ∧ u < 1 / 3) : 7 / 2 - 1 / 3 < (pt (7 / 2) u v).1 ∧ (pt (7 / 2) u v).1 ≤ 4 := by
  rw [pt_R]; constructor <;> simp only <;> linarith [h.1, h.2]

theorem sq_v {w : ℝ} : Service.sqDist (pt b u v) (pt b u w) = (w - v) ^ 2 := by unfold Service.sqDist pt; simp only; ring
theorem sq_h (S : Side b l f₁ f₂ f₃) {w : ℝ} : Service.sqDist (pt b u v) (pt b w v) = (w - u) ^ 2 := by
  unfold Service.sqDist pt; simp only; linear_combination (w - u) ^ 2 * S.sign.2

theorem cell_1 (z : ℝ) : FCol 8 ((1 : Fin 8) : ℕ) ((-(5 / 2), z) : ℝ × ℝ).1 := (cells_st (h₁ := z) (h₂ := z) (h₃ := z) (h₄ := z) (h₅ := z) (h₆ := z) ends_B) 1
theorem cell_2 (z : ℝ) : FCol 8 ((2 : Fin 8) : ℕ) ((-(3 / 2), z) : ℝ × ℝ).1 := (cells_st (h₁ := z) (h₂ := z) (h₃ := z) (h₄ := z) (h₅ := z) (h₆ := z) ends_B) 2
theorem cell_3 (z : ℝ) : FCol 8 ((3 : Fin 8) : ℕ) ((-(1 / 2), z) : ℝ × ℝ).1 := (cells_st (h₁ := z) (h₂ := z) (h₃ := z) (h₄ := z) (h₅ := z) (h₆ := z) ends_B) 3
theorem cell_4 (z : ℝ) : FCol 8 ((4 : Fin 8) : ℕ) ((1 / 2, z) : ℝ × ℝ).1 := (cells_st (h₁ := z) (h₂ := z) (h₃ := z) (h₄ := z) (h₅ := z) (h₆ := z) ends_B) 4
theorem cell_5 (z : ℝ) : FCol 8 ((5 : Fin 8) : ℕ) ((3 / 2, z) : ℝ × ℝ).1 := (cells_st (h₁ := z) (h₂ := z) (h₃ := z) (h₄ := z) (h₅ := z) (h₆ := z) ends_B) 5
theorem cell_6 (z : ℝ) : FCol 8 ((6 : Fin 8) : ℕ) ((5 / 2, z) : ℝ × ℝ).1 := (cells_st (h₁ := z) (h₂ := z) (h₃ := z) (h₄ := z) (h₅ := z) (h₆ := z) ends_B) 6

theorem now_in (hL : InL L) (hu : 0 < u ∧ u < 1 / 3) (hv : -(1 / 3) ≤ v) (h5 : h₅ = 0 ∨ h₅ = -(3 / 2)) (h6 : h₆ = 0 ∨ h₆ = -(3 / 2)) :
    Now (st L (pt (7 / 2) u v) h₁ h₂ h₃ h₄ h₅ h₆, st L' R' h₁' h₂' h₃' h₄' h₅' (-(5 / 2))) :=
  .two hL (inR_pt hu.1.le hu.2) (fun h => by rw [pt_R] at h; simp only at h; linarith [hu.1]) hv h5 h6

theorem now_on (hL : InL L) (h5 : h₅ = 0 ∨ h₅ = -(3 / 2)) (h6 : h₆ = 0 ∨ h₆ = -(3 / 2)) :
    Now (st L BR h₁ h₂ h₃ h₄ h₅ h₆, st L' BR h₁' h₂' h₃' h₄' h₅' (-(5 / 2))) :=
  .two hL inR_BR (fun _ => rfl) (by unfold BR; norm_num) h5 h6

theorem near_st (hL : Near L.1 (-(7 / 2))) (hR : Near R.1 (7 / 2)) (hc : Cells (st L R h₁ h₂ h₃ h₄ h₅ h₆) (Equiv.refl _)) :
    ∀ b j, Leads (st L R h₁ h₂ h₃ h₄ h₅ h₆) b j → Near (st L R h₁ h₂ h₃ h₄ h₅ h₆ j).1 b := fun b j hl => by
  rcases lead_or hc hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [hR, hL]

end eight

section eight

variable {b X u v y : ℝ} {l f₁ f₂ f₃ : Fin 8} {x : Fin 8 → ℝ × ℝ}
variable {L R L' R' : ℝ × ℝ} {h₁ h₂ h₃ h₄ h₅ h₆ h₁' h₂' h₃' h₄' h₅' h₆' : ℝ}

/-- The parking place of the left leader, on the ray of follower `1`. -/
abbrev P0 : ℝ × ℝ := pt (-(7 / 2)) c₁ (-t₁)

theorem served_home (S : Side b l f₁ f₂ f₃) {κ : Fin 8 → Fin 2} (k1 : κ f₁ = 0) (k2 : κ f₂ = 0) (k3 : κ f₃ = 1) (h : x l = (b, 0)) (h1 : (x f₁).2 = -(3 / 2)) (h2 : (x f₂).2 = -(3 / 2))
    (h3 : (x f₃).2 = -(5 / 2)) : Served κ x b l f₁ f₂ f₃ :=
  served_far (s := 0) S k1 k2 k3 le_rfl zero_le_one (by rw [h]; unfold pt; exact Prod.ext (by simp) (by simp)) h1 h2 (.inr h3)

theorem served_wait (S : Side b l f₁ f₂ f₃) {κ : Fin 8 → Fin 2} (k1 : κ f₁ = 0) (k2 : κ f₂ = 0) (k3 : κ f₃ = 1) (h : x l = pt b o₁ (-q₀)) (h1 : (x f₁).2 = -(3 / 2)) (h2 : (x f₂).2 = -(3 / 2))
    (h3 : (x f₃).2 = 0) : Served κ x b l f₁ f₂ f₃ := by
  obtain ⟨-, c0, c1⟩ := nums
  obtain ⟨-, -, ⟨m6, m7, m8, m9⟩, -⟩ := more
  exact served_far (s := q₀ / c₁) S k1 k2 k3 (div_nonneg (by linarith) (by linarith)) ((div_le_one (by linarith)).2 m7.le) (h.trans far_eq) h1 h2 (.inl h3)

theorem served_3 (S : Side b l f₁ f₂ f₃) {κ : Fin 8 → Fin 2} (k1 : κ f₁ = 0) (k2 : κ f₂ = 0) (k3 : κ f₃ = 1) (h : x l = pt b s₁ (-c₁)) (h1 : (x f₁).2 = -(3 / 2)) (h2 : (x f₂).2 = -(3 / 2))
    (h3 : (x f₃).2 = 0 ∨ (x f₃).2 = -(5 / 2)) : Served κ x b l f₁ f₂ f₃ :=
  served_far (s := 1) S k1 k2 k3 zero_le_one le_rfl (by rw [h, one_mul, one_mul]) h1 h2 h3

theorem near_L (h : 0 ≤ u ∧ u < 1 / 3) : Near (pt (-(7 / 2)) u v).1 (-(7 / 2)) := near_pt sideL h.1 h.2
theorem near_R (h : 0 ≤ u ∧ u < 1 / 3) : Near (pt (7 / 2) u v).1 (7 / 2) := near_pt sideR h.1 h.2
theorem near_BR : Near BR.1 (7 / 2) := by unfold Near BR; norm_num

theorem in_c : (-(1 / 2) ≤ c₁ ∧ c₁ < 1 / 3) ∧ (-(1 / 2) ≤ q₀ ∧ q₀ < 1 / 3) ∧ (-(1 / 2) ≤ s₁ ∧ s₁ < 1 / 3) ∧ (-(1 / 2) ≤ o₁ ∧ o₁ < 1 / 3) := by
  obtain ⟨⟨s0, s1⟩, c0, c1⟩ := nums
  obtain ⟨-, -, ⟨m6, m7, m8, m9⟩, -⟩ := more
  obtain ⟨-, o0, o1⟩ := stops
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

theorem ends_BR : 7 / 2 - 1 / 3 < BR.1 ∧ BR.1 ≤ 4 := ends_B.2

theorem d1 : Dest (st P0 (pt (7 / 2) c₁ (1 / 2)) 0 0 0 0 0 0) 7 (pt (7 / 2) c₁ (-6)) := by
  obtain ⟨⟨s0, s1⟩, c0, c1⟩ := nums
  obtain ⟨-, -, ⟨m6, m7, m8, m9⟩, -⟩ := more
  obtain ⟨⟨t0, t1⟩, -⟩ := stops
  have hc : Cells (st P0 (pt (7 / 2) c₁ (1 / 2)) 0 0 0 0 0 0) (Equiv.refl _) := cells_st ⟨endL in_c.1, endR in_c.1⟩
  exact (look_break sideR hc (near_st (near_L ⟨by linarith, by linarith⟩) (near_R ⟨by linarith, by linarith⟩) hc) rfl fun v W hV => blind_A sideR hc (sideR.leads hc) rfl (.inl rfl) rfl (.inr rfl) hV).1 (fun j hj => by have := fol8.1 hj; fin_cases j <;> first | rfl | exact absurd rfl this.1 | exact absurd rfl this.2) ⟨by linarith, by linarith⟩

theorem d3 : Dest (st P0 (pt (7 / 2) c₁ (-s₁)) 0 0 0 0 0 0) 6 (5 / 2, -(5 / 2)) := by
  have hc : Cells (st P0 (pt (7 / 2) c₁ (-s₁)) 0 0 0 0 0 0) (Equiv.refl _) := cells_st ⟨endL in_c.1, endR in_c.1⟩
  have T := post_mk (κ := Function.update hue 6 1) hc ⟨3, 5, by decide, by decide, by decide⟩ (served_ray sideL (by decide) rfl rfl rfl rfl) (served_1 sideR (by decide) rfl rfl rfl rfl)
  exact look_call sideR T (fun j hj => Function.update_of_ne hj _ _) (sideR.mem.2 (by decide)) ((sg₁ sideR).2.trans (by rw [zero_sub]; rfl) |>.symm) rfl

theorem d5 : Dest (st P0 (pt (7 / 2) c₁ (-q₀)) 0 0 0 0 0 0) 0 (pt (-(7 / 2)) c₁ (-6)) := by
  obtain ⟨⟨s0, s1⟩, c0, c1⟩ := nums
  obtain ⟨-, -, ⟨m6, m7, m8, m9⟩, -⟩ := more
  obtain ⟨⟨t0, t1⟩, -⟩ := stops
  have hc : Cells (st P0 (pt (7 / 2) c₁ (-q₀)) 0 0 0 0 0 0) (Equiv.refl _) := cells_st ⟨endL in_c.1, endR in_c.1⟩
  exact (look_break sideL hc (near_st (near_L ⟨by linarith, by linarith⟩) (near_R ⟨by linarith, by linarith⟩) hc) rfl fun v W hV => blind_A sideR hc (sideR.leads hc) rfl (.inr (.inr rfl)) rfl (.inl rfl) hV).1 (fun j hj => by have := fol8.1 hj; fin_cases j <;> first | rfl | exact absurd rfl this.1 | exact absurd rfl this.2) ⟨by linarith, by linarith⟩

theorem d7 : Dest (st P0 (pt (7 / 2) c₁ (-q₀)) 0 0 0 0 0 (-(3 / 2))) 7 (pt (7 / 2) (-(1 / 2)) (-q₀)) := by
  obtain ⟨⟨s0, s1⟩, c0, c1⟩ := nums
  obtain ⟨-, -, ⟨m6, m7, m8, m9⟩, -⟩ := more
  obtain ⟨⟨t0, t1⟩, -⟩ := stops
  have hc : Cells (st P0 (pt (7 / 2) c₁ (-q₀)) 0 0 0 0 0 (-(3 / 2))) (Equiv.refl _) := cells_st ⟨endL in_c.1, endR in_c.1⟩
  exact (look_break sideR hc (near_st (near_L ⟨by linarith, by linarith⟩) (near_R ⟨by linarith, by linarith⟩) hc) rfl fun v W hV => blind_A sideR hc (sideR.leads hc) rfl (.inr (.inr rfl)) rfl (.inr rfl) hV).2 ⟨6, fol8.2 (by decide), rfl⟩ (by linarith)

theorem d9 : Dest (st P0 (pt (7 / 2) q₀ (-q₀)) 0 0 0 0 0 (-(3 / 2))) 5 (3 / 2, -(5 / 2)) := by
  have hc : Cells (st P0 (pt (7 / 2) q₀ (-q₀)) 0 0 0 0 0 (-(3 / 2))) (Equiv.refl _) := cells_st ⟨endL in_c.1, endR in_c.2.1⟩
  have T := post_mk (κ := Function.update hue 5 1) hc ⟨4, 6, by decide, by decide, by decide⟩ (served_ray sideL (by decide) rfl rfl rfl rfl) (served_2 sideR (by decide) (by decide) rfl rfl rfl rfl)
  exact look_call sideR T (fun j hj => Function.update_of_ne hj _ _) (sideR.mem.2 (by decide)) ((sg₂ sideR).2.trans (by rw [zero_sub]; rfl) |>.symm) rfl

theorem d12 : Dest (st P0 (pt (7 / 2) o₁ (-q₀)) 0 0 0 0 (-(3 / 2)) (-(3 / 2))) 7 (pt (7 / 2) s₁ (-c₁)) := by
  obtain ⟨-, c0, c1⟩ := nums
  obtain ⟨-, -, ⟨m6, m7, m8, m9⟩, -⟩ := more
  have hc : Cells (st P0 (pt (7 / 2) o₁ (-q₀)) 0 0 0 0 (-(3 / 2)) (-(3 / 2))) (Equiv.refl _) := cells_st ⟨endL in_c.1, endR in_c.2.2.2⟩
  have T := post_mk (κ := hue) hc ⟨3, 5, by decide, by decide, by decide⟩ (served_ray sideL (by decide) rfl rfl rfl rfl) (served_wait sideR (by decide) (by decide) (by decide) rfl rfl rfl rfl)
  exact look_far sideR T (s := q₀ / c₁) (div_pos (by linarith) (by linarith)) far_eq rfl rfl rfl

theorem d14 : Dest (st P0 (pt (7 / 2) s₁ (-c₁)) 0 0 0 0 (-(3 / 2)) (-(3 / 2))) 4 (1 / 2, -(5 / 2)) := by
  have hc : Cells (st P0 (pt (7 / 2) s₁ (-c₁)) 0 0 0 0 (-(3 / 2)) (-(3 / 2))) (Equiv.refl _) := cells_st ⟨endL in_c.1, endR in_c.2.2.1⟩
  have T := post_mk (κ := hue) hc ⟨3, 5, by decide, by decide, by decide⟩ (served_ray sideL (by decide) rfl rfl rfl rfl) (served_3 sideR (by decide) (by decide) (by decide) rfl rfl rfl (.inl rfl))
  exact look_call sideR T (fun _ _ => rfl) (sideR.mem.2 (by decide)) ((sg₃ sideR).trans (by rw [zero_sub]; rfl) |>.symm) rfl

theorem d16 : Dest (st P0 (pt (7 / 2) s₁ (-c₁)) 0 0 0 (-(5 / 2)) (-(3 / 2)) (-(3 / 2))) 7 BR := by
  have hc : Cells (st P0 (pt (7 / 2) s₁ (-c₁)) 0 0 0 (-(5 / 2)) (-(3 / 2)) (-(3 / 2))) (Equiv.refl _) := cells_st ⟨endL in_c.1, endR in_c.2.2.1⟩
  have T := post_mk (κ := hue) hc ⟨3, 5, by decide, by decide, by decide⟩ (served_ray sideL (by decide) rfl rfl rfl rfl) (served_3 sideR (by decide) (by decide) (by decide) rfl rfl rfl (.inr rfl))
  refine look_home sideR T rfl rfl rfl rfl ⟨1, foll_of five8 hc (fol8.2 (by decide)), ?_⟩
  rw [(rowOf₀ sideL).1]; show (0 : ℝ) ≠ _; norm_num

theorem d19 : Dest (st (pt (-(7 / 2)) c₁ (-s₁)) BR 0 0 0 (-(5 / 2)) (-(3 / 2)) (-(3 / 2))) 1 (-(5 / 2), -(5 / 2)) := by
  have hc : Cells (st (pt (-(7 / 2)) c₁ (-s₁)) BR 0 0 0 (-(5 / 2)) (-(3 / 2)) (-(3 / 2))) (Equiv.refl _) := cells_st ⟨endL in_c.1, ends_BR⟩
  have T := post_mk (κ := Function.update hue 1 1) hc ⟨3, 5, by decide, by decide, by decide⟩ (served_1 sideL (by decide) rfl rfl rfl rfl) (served_home sideR (by decide) (by decide) (by decide) rfl rfl rfl rfl)
  exact look_call sideL T (fun j hj => Function.update_of_ne hj _ _) (sideL.mem.2 (by decide)) ((sg₁ sideL).2.trans (by rw [zero_sub]; rfl) |>.symm) rfl

theorem d22 : Dest (st (pt (-(7 / 2)) c₁ (-q₀)) BR (-(3 / 2)) 0 0 (-(5 / 2)) (-(3 / 2)) (-(3 / 2))) 0 (pt (-(7 / 2)) (-(1 / 2)) (-q₀)) := by
  obtain ⟨⟨s0, s1⟩, c0, c1⟩ := nums
  obtain ⟨-, -, ⟨m6, m7, m8, m9⟩, -⟩ := more
  obtain ⟨⟨t0, t1⟩, -⟩ := stops
  have hc : Cells (st (pt (-(7 / 2)) c₁ (-q₀)) BR (-(3 / 2)) 0 0 (-(5 / 2)) (-(3 / 2)) (-(3 / 2))) (Equiv.refl _) := cells_st ⟨endL in_c.1, ends_BR⟩
  exact (look_break sideL hc (near_st (near_L ⟨by linarith, by linarith⟩) (near_BR) hc) rfl fun v W hV => blind_A sideL hc (sideL.leads hc) rfl (.inr (.inr rfl)) rfl (.inl rfl) hV).2 ⟨1, fol8.2 (by decide), rfl⟩ (by linarith)

theorem d24 : Dest (st (pt (-(7 / 2)) q₀ (-q₀)) BR (-(3 / 2)) 0 0 (-(5 / 2)) (-(3 / 2)) (-(3 / 2))) 2 (-(3 / 2), -(5 / 2)) := by
  have hc : Cells (st (pt (-(7 / 2)) q₀ (-q₀)) BR (-(3 / 2)) 0 0 (-(5 / 2)) (-(3 / 2)) (-(3 / 2))) (Equiv.refl _) := cells_st ⟨endL in_c.2.1, ends_BR⟩
  have T := post_mk (κ := Function.update hue 2 1) hc ⟨3, 5, by decide, by decide, by decide⟩ (served_2 sideL (by decide) (by decide) rfl rfl rfl rfl) (served_home sideR (by decide) (by decide) (by decide) rfl rfl rfl rfl)
  exact look_call sideL T (fun j hj => Function.update_of_ne hj _ _) (sideL.mem.2 (by decide)) ((sg₂ sideL).2.trans (by rw [zero_sub]; rfl) |>.symm) rfl

theorem d27 : Dest (st (pt (-(7 / 2)) o₁ (-q₀)) BR (-(3 / 2)) (-(3 / 2)) 0 (-(5 / 2)) (-(3 / 2)) (-(3 / 2))) 0 (pt (-(7 / 2)) s₁ (-c₁)) := by
  obtain ⟨-, c0, c1⟩ := nums
  obtain ⟨-, -, ⟨m6, m7, m8, m9⟩, -⟩ := more
  have hc : Cells (st (pt (-(7 / 2)) o₁ (-q₀)) BR (-(3 / 2)) (-(3 / 2)) 0 (-(5 / 2)) (-(3 / 2)) (-(3 / 2))) (Equiv.refl _) := cells_st ⟨endL in_c.2.2.2, ends_BR⟩
  have T := post_mk (κ := hue) hc ⟨3, 5, by decide, by decide, by decide⟩ (served_wait sideL (by decide) (by decide) (by decide) rfl rfl rfl rfl) (served_home sideR (by decide) (by decide) (by decide) rfl rfl rfl rfl)
  exact look_far sideL T (s := q₀ / c₁) (div_pos (by linarith) (by linarith)) far_eq rfl rfl rfl

theorem d29 : Dest (st (pt (-(7 / 2)) s₁ (-c₁)) BR (-(3 / 2)) (-(3 / 2)) 0 (-(5 / 2)) (-(3 / 2)) (-(3 / 2))) 3 (-(1 / 2), -(5 / 2)) := by
  have hc : Cells (st (pt (-(7 / 2)) s₁ (-c₁)) BR (-(3 / 2)) (-(3 / 2)) 0 (-(5 / 2)) (-(3 / 2)) (-(3 / 2))) (Equiv.refl _) := cells_st ⟨endL in_c.2.2.1, ends_BR⟩
  have T := post_mk (κ := hue) hc ⟨3, 5, by decide, by decide, by decide⟩ (served_3 sideL (by decide) (by decide) (by decide) rfl rfl rfl (.inl rfl)) (served_home sideR (by decide) (by decide) (by decide) rfl rfl rfl rfl)
  exact look_call sideL T (fun _ _ => rfl) (sideL.mem.2 (by decide)) ((sg₃ sideL).trans (by rw [zero_sub]; rfl) |>.symm) rfl

theorem d31 : Dest (st (pt (-(7 / 2)) s₁ (-c₁)) BR (-(3 / 2)) (-(3 / 2)) (-(5 / 2)) (-(5 / 2)) (-(3 / 2)) (-(3 / 2))) 0 BL := by
  have hc : Cells (st (pt (-(7 / 2)) s₁ (-c₁)) BR (-(3 / 2)) (-(3 / 2)) (-(5 / 2)) (-(5 / 2)) (-(3 / 2)) (-(3 / 2))) (Equiv.refl _) := cells_st ⟨endL in_c.2.2.1, ends_BR⟩
  have T := post_mk (κ := hue) hc ⟨3, 5, by decide, by decide, by decide⟩ (served_3 sideL (by decide) (by decide) (by decide) rfl rfl rfl (.inr rfl)) (served_home sideR (by decide) (by decide) (by decide) rfl rfl rfl rfl)
  refine look_final sideL T rfl fun f hf => ?_
  have tm := T.team five8 odd8 two_hues twice
  have hj := fol8.1 fun hb => tm.not_foll ((Settle.lead_iff five8 hc).2 ⟨hb, rfl⟩) hf
  rw [← late_rows f hj]
  fin_cases f <;> first | rfl | exact absurd rfl hj.1

end eight

section eight

variable {b X u v y : ℝ} {l f₁ f₂ f₃ : Fin 8} {x : Fin 8 → ℝ × ℝ}
variable {L R L' R' : ℝ × ℝ} {h₁ h₂ h₃ h₄ h₅ h₆ h₁' h₂' h₃' h₄' h₅' h₆' : ℝ}

/-- The start: all robots idle, the right leader above the followers. -/
abbrev first : Fin 8 → ℝ × ℝ := st P0 (pt (7 / 2) c₁ (1 / 2)) 0 0 0 0 0 0

theorem first_cells : Cells first (Equiv.refl _) := cells_st ⟨endL in_c.1, endR in_c.1⟩

/-- Some run from the start comes to the places `x` with the targets `y`, through states of `Now`. -/
def Comes (δ : ℝ) (x y : Fin 8 → ℝ × ℝ) : Prop :=
  ∃ (r : Run five8 twice δ first first_cells) (N : ℕ), SevenLooseRun.Good r ∧ (∀ s ≤ N, Now (vis (r.state s))) ∧ Norm hue (r.state N) x y

variable {δ : ℝ} {x' y y' : Fin 8 → ℝ × ℝ} {z d : ℝ × ℝ}

theorem Comes.move {y : Fin 8 → ℝ × ℝ} {p g : ℝ × ℝ} (a : Comes δ x y) (i : Fin 8) (hp : x i = p) (hg : y i = g) (h : ∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ partWay p g β = z) (hx' : Function.update x i z = x')
    (hc : Cells x' (Equiv.refl _)) (h1 : Now (x', y)) : Comes δ x' y := by
  obtain ⟨r, N, g, ok, m⟩ := a
  obtain ⟨β, b0, b1, rfl⟩ := h
  rw [← hp, ← hg] at hx'
  have h0 : Now (x, y) := by rw [← m.vis five8]; exact ok N le_rfl
  obtain ⟨r', N', g', E, m'⟩ := move_ext (O := Now) odd8 g m b0 b1 h0 hx' hc h1
  exact ⟨r', N', g', fun s hs => (le_total s N).elim (fun h => by rw [E.old s h]; exact ok s h) fun h => E.ok s h hs, m'⟩

theorem Comes.look {y y' : Fin 8 → ℝ × ℝ} {p : ℝ × ℝ} (a : Comes δ x y) (i : Fin 8) (hp : x i = p) (hy : y i = p) (hd : Dest x i d) (hcd : FCol 8 (i : ℕ) d.1)
    (h : ∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ partWay p d β = z ∧ (β = 1 ∨ δ ^ 2 ≤ Service.sqDist p z)) (hy' : Function.update y i z = y')
    (hc : Cells y' (Equiv.refl _)) (h1 : Now (x, y')) : Comes δ x y' := by
  obtain ⟨r, N, g, ok, m⟩ := a
  obtain ⟨β, b0, b1, e, far⟩ := h
  rw [← hp] at e far
  have h0 : Now (x, y) := by rw [← m.vis five8]; exact ok N le_rfl
  obtain ⟨r', N', g', E, m', -⟩ := look_ext (O := Now) odd8 two_hues g m (hy.trans hp.symm) hd hcd b0 b1 e.symm far hy' hc h0 h1
  exact ⟨r', N', g', fun s hs => (le_total s N).elim (fun h => by rw [E.old s h]; exact ok s h) fun h => E.ok s h hs, m'⟩

theorem full (p z : ℝ × ℝ) : ∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ partWay p z β = z := ⟨1, zero_le_one, le_rfl, part_one _ _⟩
theorem full' (δ : ℝ) (p z : ℝ × ℝ) : ∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ partWay p z β = z ∧ (β = 1 ∨ δ ^ 2 ≤ Service.sqDist p z) := ⟨1, zero_le_one, le_rfl, part_one _ _, .inl rfl⟩

theorem frac {v v' w : ℝ} (h1 : w ≤ v') (h2 : v' ≤ v) (h3 : w < v) : ∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ v + β * (w - v) = v' := by
  have h : 0 < v - w := sub_pos.2 h3
  refine ⟨(v - v') / (v - w), div_nonneg (by linarith) h.le, (div_le_one h).2 (by linarith), ?_⟩
  have := div_mul_cancel₀ (v - v') h.ne'
  linear_combination -this

variable {v' w u' : ℝ}

theorem wv (h1 : w ≤ v') (h2 : v' ≤ v) (h3 : w < v) : ∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ partWay (pt b u v) (pt b u w) β = pt b u v' := by
  obtain ⟨β, b0, b1, e⟩ := frac h1 h2 h3
  exact ⟨β, b0, b1, by rw [way_v, e]⟩

theorem wh (h1 : w ≤ u') (h2 : u' ≤ u) (h3 : w < u) : ∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ partWay (pt b u v) (pt b w v) β = pt b u' v := by
  obtain ⟨β, b0, b1, e⟩ := frac h1 h2 h3
  exact ⟨β, b0, b1, by rw [way_h, e]⟩

theorem wf (a : ℝ) : ∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ partWay (a, 0) (a, -(5 / 2)) β = (a, -(3 / 2)) := by
  obtain ⟨β, b0, b1, e⟩ := frac (v := 0) (v' := -(3 / 2)) (w := -(5 / 2)) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨β, b0, b1, by rw [way_f, e]⟩

theorem wv' (hδ : 0 < δ) (h1 : w ≤ v') (h2 : δ ≤ v - v') (h3 : w < v) : ∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ partWay (pt b u v) (pt b u w) β = pt b u v' ∧
    (β = 1 ∨ δ ^ 2 ≤ Service.sqDist (pt b u v) (pt b u v')) := by
  obtain ⟨β, b0, b1, e⟩ := wv (b := b) (u := u) h1 (by linarith) h3
  exact ⟨β, b0, b1, e, .inr (by rw [sq_v]; nlinarith)⟩

theorem wh' (S : Side b l f₁ f₂ f₃) (hδ : 0 < δ) (h1 : w ≤ u') (h2 : δ ≤ u - u') (h3 : w < u) : ∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ partWay (pt b u v) (pt b w v) β = pt b u' v ∧
    (β = 1 ∨ δ ^ 2 ≤ Service.sqDist (pt b u v) (pt b u' v)) := by
  obtain ⟨β, b0, b1, e⟩ := wh (b := b) (v := v) h1 (by linarith) h3
  exact ⟨β, b0, b1, e, .inr (by rw [sq_h S]; nlinarith)⟩

theorem Comes.zero (δ : ℝ) : Comes δ first first := by
  obtain ⟨r, g, m⟩ := init five8 twice δ first first_cells
  obtain ⟨-, c0, c1⟩ := nums
  exact ⟨r, 0, g, fun s hs => by rw [Nat.le_zero.1 hs, m.vis five8]; exact .one (inL_pt (by linarith) c1) (.inl rfl), m⟩

end eight

section eight

variable {b X u v y : ℝ} {l f₁ f₂ f₃ : Fin 8} {x : Fin 8 → ℝ × ℝ}
variable {L R L' R' : ℝ × ℝ} {h₁ h₂ h₃ h₄ h₅ h₆ h₁' h₂' h₃' h₄' h₅' h₆' : ℝ}

variable {δ : ℝ} {x' y y' : Fin 8 → ℝ × ℝ} {z d : ℝ × ℝ}

/-- **The right half**: the right leader calls `6` and `5` wrongly on its way, then `4`, and goes home. -/
theorem half_one (hδ : 0 < δ) (hδ' : δ ≤ 1 / 50) : Comes δ (st (pt (-(7 / 2)) c₁ (-t₁)) BR 0 0 0 (-(5 / 2)) (-(3 / 2)) (-(3 / 2))) (st (pt (-(7 / 2)) c₁ (-q₀)) BR 0 0 0 (-(5 / 2)) (-(5 / 2)) (-(5 / 2))) := by
  obtain ⟨⟨s0, s1⟩, c0, c1⟩ := nums
  obtain ⟨-, -, ⟨m6, m7, m8, m9⟩, -, n1, -⟩ := more
  obtain ⟨⟨t0, t1⟩, o0, o1⟩ := stops
  have a0 := Comes.zero δ
  have a1 : Comes δ (st (pt (-(7 / 2)) c₁ (-t₁)) (pt (7 / 2) c₁ (1 / 2)) 0 0 0 0 0 0) (st (pt (-(7 / 2)) c₁ (-t₁)) (pt (7 / 2) c₁ (-q₀)) 0 0 0 0 0 0) :=
    a0.look 7 st_ends.2 st_ends.2 d1 (cell_r (endR in_c.1)) (wv' hδ (by linarith) (by linarith) (by linarith)) (upd _ 0).1.2 (cells_st ⟨endL in_c.1, endR in_c.1⟩) (.one (inL_pt (by linarith) (by linarith)) (.inl rfl))
  have a2 : Comes δ (st (pt (-(7 / 2)) c₁ (-t₁)) (pt (7 / 2) c₁ (-s₁)) 0 0 0 0 0 0) (st (pt (-(7 / 2)) c₁ (-t₁)) (pt (7 / 2) c₁ (-q₀)) 0 0 0 0 0 0) :=
    a1.move 7 st_ends.2 st_ends.2 (wv (by linarith) (by linarith) (by linarith)) (upd _ 0).1.2 (cells_st ⟨endL in_c.1, endR in_c.1⟩) (.one (inL_pt (by linarith) (by linarith)) (.inr rfl))
  have a3 : Comes δ (st (pt (-(7 / 2)) c₁ (-t₁)) (pt (7 / 2) c₁ (-s₁)) 0 0 0 0 0 0) (st (pt (-(7 / 2)) c₁ (-t₁)) (pt (7 / 2) c₁ (-q₀)) 0 0 0 0 0 (-(5 / 2))) :=
    a2.look 6 st_foll.2.2.2 st_foll.2.2.2 d3 (cell_6 _) (full' δ _ _) (upd (0, 0) _).2.2.2.2 (cells_st ⟨endL in_c.1, endR in_c.1⟩) (now_in (inL_pt (by linarith) (by linarith)) ⟨by linarith, by linarith⟩ (by linarith) (.inl rfl) (.inl rfl))
  have a4 : Comes δ (st (pt (-(7 / 2)) c₁ (-t₁)) (pt (7 / 2) c₁ (-q₀)) 0 0 0 0 0 0) (st (pt (-(7 / 2)) c₁ (-t₁)) (pt (7 / 2) c₁ (-q₀)) 0 0 0 0 0 (-(5 / 2))) :=
    a3.move 7 st_ends.2 st_ends.2 (full _ _) (upd _ 0).1.2 (cells_st ⟨endL in_c.1, endR in_c.1⟩) (now_in (inL_pt (by linarith) (by linarith)) ⟨by linarith, by linarith⟩ (by linarith) (.inl rfl) (.inl rfl))
  have a5 : Comes δ (st (pt (-(7 / 2)) c₁ (-t₁)) (pt (7 / 2) c₁ (-q₀)) 0 0 0 0 0 0) (st (pt (-(7 / 2)) c₁ (-q₀)) (pt (7 / 2) c₁ (-q₀)) 0 0 0 0 0 (-(5 / 2))) :=
    a4.look 0 st_ends.1 st_ends.1 d5 (cell_l (endL in_c.1)) (wv' hδ (by linarith) (by linarith) (by linarith)) (upd _ 0).1.1 (cells_st ⟨endL in_c.1, endR in_c.1⟩) (now_in (inL_pt (by linarith) (by linarith)) ⟨by linarith, by linarith⟩ (by linarith) (.inl rfl) (.inl rfl))
  have a6 : Comes δ (st (pt (-(7 / 2)) c₁ (-t₁)) (pt (7 / 2) c₁ (-q₀)) 0 0 0 0 0 (-(3 / 2))) (st (pt (-(7 / 2)) c₁ (-q₀)) (pt (7 / 2) c₁ (-q₀)) 0 0 0 0 0 (-(5 / 2))) :=
    a5.move 6 st_foll.2.2.2 st_foll.2.2.2 (wf _) (upd (0, 0) _).2.2.2.2 (cells_st ⟨endL in_c.1, endR in_c.1⟩) (now_in (inL_pt (by linarith) (by linarith)) ⟨by linarith, by linarith⟩ (by linarith) (.inl rfl) (.inr rfl))
  have a7 : Comes δ (st (pt (-(7 / 2)) c₁ (-t₁)) (pt (7 / 2) c₁ (-q₀)) 0 0 0 0 0 (-(3 / 2))) (st (pt (-(7 / 2)) c₁ (-q₀)) (pt (7 / 2) o₁ (-q₀)) 0 0 0 0 0 (-(5 / 2))) :=
    a6.look 7 st_ends.2 st_ends.2 d7 (cell_r (endR ⟨le_rfl, by norm_num⟩)) (wh' sideR hδ (by linarith) (by linarith) (by linarith)) (upd _ 0).1.2 (cells_st ⟨endL in_c.1, endR in_c.2.2.2⟩) (now_in (inL_pt (by linarith) (by linarith)) ⟨by linarith, by linarith⟩ (by linarith) (.inl rfl) (.inr rfl))
  have a8 : Comes δ (st (pt (-(7 / 2)) c₁ (-t₁)) (pt (7 / 2) q₀ (-q₀)) 0 0 0 0 0 (-(3 / 2))) (st (pt (-(7 / 2)) c₁ (-q₀)) (pt (7 / 2) o₁ (-q₀)) 0 0 0 0 0 (-(5 / 2))) :=
    a7.move 7 st_ends.2 st_ends.2 (wh (by linarith) (by linarith) (by linarith)) (upd _ 0).1.2 (cells_st ⟨endL in_c.1, endR in_c.2.1⟩) (now_in (inL_pt (by linarith) (by linarith)) ⟨by linarith, by linarith⟩ (by linarith) (.inl rfl) (.inr rfl))
  have a9 : Comes δ (st (pt (-(7 / 2)) c₁ (-t₁)) (pt (7 / 2) q₀ (-q₀)) 0 0 0 0 0 (-(3 / 2))) (st (pt (-(7 / 2)) c₁ (-q₀)) (pt (7 / 2) o₁ (-q₀)) 0 0 0 0 (-(5 / 2)) (-(5 / 2))) :=
    a8.look 5 st_foll.2.2.1 st_foll.2.2.1 d9 (cell_5 _) (full' δ _ _) (upd (0, 0) _).2.2.2.1 (cells_st ⟨endL in_c.1, endR in_c.2.2.2⟩) (now_in (inL_pt (by linarith) (by linarith)) ⟨by linarith, by linarith⟩ (by linarith) (.inl rfl) (.inr rfl))
  have a10 : Comes δ (st (pt (-(7 / 2)) c₁ (-t₁)) (pt (7 / 2) o₁ (-q₀)) 0 0 0 0 0 (-(3 / 2))) (st (pt (-(7 / 2)) c₁ (-q₀)) (pt (7 / 2) o₁ (-q₀)) 0 0 0 0 (-(5 / 2)) (-(5 / 2))) :=
    a9.move 7 st_ends.2 st_ends.2 (full _ _) (upd _ 0).1.2 (cells_st ⟨endL in_c.1, endR in_c.2.2.2⟩) (now_in (inL_pt (by linarith) (by linarith)) ⟨by linarith, by linarith⟩ (by linarith) (.inl rfl) (.inr rfl))
  have a11 : Comes δ (st (pt (-(7 / 2)) c₁ (-t₁)) (pt (7 / 2) o₁ (-q₀)) 0 0 0 0 (-(3 / 2)) (-(3 / 2))) (st (pt (-(7 / 2)) c₁ (-q₀)) (pt (7 / 2) o₁ (-q₀)) 0 0 0 0 (-(5 / 2)) (-(5 / 2))) :=
    a10.move 5 st_foll.2.2.1 st_foll.2.2.1 (wf _) (upd (0, 0) _).2.2.2.1 (cells_st ⟨endL in_c.1, endR in_c.2.2.2⟩) (now_in (inL_pt (by linarith) (by linarith)) ⟨by linarith, by linarith⟩ (by linarith) (.inr rfl) (.inr rfl))
  have a12 : Comes δ (st (pt (-(7 / 2)) c₁ (-t₁)) (pt (7 / 2) o₁ (-q₀)) 0 0 0 0 (-(3 / 2)) (-(3 / 2))) (st (pt (-(7 / 2)) c₁ (-q₀)) (pt (7 / 2) s₁ (-c₁)) 0 0 0 0 (-(5 / 2)) (-(5 / 2))) :=
    a11.look 7 st_ends.2 st_ends.2 d12 (cell_r (endR in_c.2.2.1)) (full' δ _ _) (upd _ 0).1.2 (cells_st ⟨endL in_c.1, endR in_c.2.2.1⟩) (now_in (inL_pt (by linarith) (by linarith)) ⟨by linarith, by linarith⟩ (by linarith) (.inr rfl) (.inr rfl))
  have a13 : Comes δ (st (pt (-(7 / 2)) c₁ (-t₁)) (pt (7 / 2) s₁ (-c₁)) 0 0 0 0 (-(3 / 2)) (-(3 / 2))) (st (pt (-(7 / 2)) c₁ (-q₀)) (pt (7 / 2) s₁ (-c₁)) 0 0 0 0 (-(5 / 2)) (-(5 / 2))) :=
    a12.move 7 st_ends.2 st_ends.2 (full _ _) (upd _ 0).1.2 (cells_st ⟨endL in_c.1, endR in_c.2.2.1⟩) (now_in (inL_pt (by linarith) (by linarith)) ⟨by linarith, by linarith⟩ (by linarith) (.inr rfl) (.inr rfl))
  have a14 : Comes δ (st (pt (-(7 / 2)) c₁ (-t₁)) (pt (7 / 2) s₁ (-c₁)) 0 0 0 0 (-(3 / 2)) (-(3 / 2))) (st (pt (-(7 / 2)) c₁ (-q₀)) (pt (7 / 2) s₁ (-c₁)) 0 0 0 (-(5 / 2)) (-(5 / 2)) (-(5 / 2))) :=
    a13.look 4 st_foll.2.1 st_foll.2.1 d14 (cell_4 _) (full' δ _ _) (upd (0, 0) _).2.2.1 (cells_st ⟨endL in_c.1, endR in_c.2.2.1⟩) (now_in (inL_pt (by linarith) (by linarith)) ⟨by linarith, by linarith⟩ (by linarith) (.inr rfl) (.inr rfl))
  have a15 : Comes δ (st (pt (-(7 / 2)) c₁ (-t₁)) (pt (7 / 2) s₁ (-c₁)) 0 0 0 (-(5 / 2)) (-(3 / 2)) (-(3 / 2))) (st (pt (-(7 / 2)) c₁ (-q₀)) (pt (7 / 2) s₁ (-c₁)) 0 0 0 (-(5 / 2)) (-(5 / 2)) (-(5 / 2))) :=
    a14.move 4 st_foll.2.1 st_foll.2.1 (full _ _) (upd (0, 0) _).2.2.1 (cells_st ⟨endL in_c.1, endR in_c.2.2.1⟩) (now_in (inL_pt (by linarith) (by linarith)) ⟨by linarith, by linarith⟩ (by linarith) (.inr rfl) (.inr rfl))
  have a16 : Comes δ (st (pt (-(7 / 2)) c₁ (-t₁)) (pt (7 / 2) s₁ (-c₁)) 0 0 0 (-(5 / 2)) (-(3 / 2)) (-(3 / 2))) (st (pt (-(7 / 2)) c₁ (-q₀)) BR 0 0 0 (-(5 / 2)) (-(5 / 2)) (-(5 / 2))) :=
    a15.look 7 st_ends.2 st_ends.2 d16 (cell_r (ends_B.2)) (full' δ _ _) (upd _ 0).1.2 (cells_st ⟨endL in_c.1, ends_B.2⟩) (now_in (inL_pt (by linarith) (by linarith)) ⟨by linarith, by linarith⟩ (by linarith) (.inr rfl) (.inr rfl))
  have a17 : Comes δ (st (pt (-(7 / 2)) c₁ (-t₁)) BR 0 0 0 (-(5 / 2)) (-(3 / 2)) (-(3 / 2))) (st (pt (-(7 / 2)) c₁ (-q₀)) BR 0 0 0 (-(5 / 2)) (-(5 / 2)) (-(5 / 2))) :=
    a16.move 7 st_ends.2 st_ends.2 (full _ _) (upd _ 0).1.2 (cells_st ⟨endL in_c.1, ends_B.2⟩) (now_on (inL_pt (by linarith) (by linarith)) (.inr rfl) (.inr rfl))
  exact a17

end eight

section eight

variable {b X u v y : ℝ} {l f₁ f₂ f₃ : Fin 8} {x : Fin 8 → ℝ × ℝ}
variable {L R L' R' : ℝ × ℝ} {h₁ h₂ h₃ h₄ h₅ h₆ h₁' h₂' h₃' h₄' h₅' h₆' : ℝ}

variable {δ : ℝ} {x' y y' : Fin 8 → ℝ × ℝ} {z d : ℝ × ℝ}

/-- **The left half**, in the same way. -/
theorem half_two (hδ : 0 < δ) (hδ' : δ ≤ 1 / 50) : Comes δ late late' := by
  obtain ⟨⟨s0, s1⟩, c0, c1⟩ := nums
  obtain ⟨-, -, ⟨m6, m7, m8, m9⟩, -, n1, -⟩ := more
  obtain ⟨⟨t0, t1⟩, o0, o1⟩ := stops
  have a0 := half_one hδ hδ'
  have a1 : Comes δ (st (pt (-(7 / 2)) c₁ (-s₁)) BR 0 0 0 (-(5 / 2)) (-(3 / 2)) (-(3 / 2))) (st (pt (-(7 / 2)) c₁ (-q₀)) BR 0 0 0 (-(5 / 2)) (-(5 / 2)) (-(5 / 2))) :=
    a0.move 0 st_ends.1 st_ends.1 (wv (by linarith) (by linarith) (by linarith)) (upd _ 0).1.1 (cells_st ⟨endL in_c.1, ends_B.2⟩) (now_on (inL_pt (by linarith) (by linarith)) (.inr rfl) (.inr rfl))
  have a2 : Comes δ (st (pt (-(7 / 2)) c₁ (-s₁)) BR 0 0 0 (-(5 / 2)) (-(3 / 2)) (-(3 / 2))) (st (pt (-(7 / 2)) c₁ (-q₀)) BR (-(5 / 2)) 0 0 (-(5 / 2)) (-(5 / 2)) (-(5 / 2))) :=
    a1.look 1 st_foll.1.1 st_foll.1.1 d19 (cell_1 _) (full' δ _ _) (upd (0, 0) _).2.1.1 (cells_st ⟨endL in_c.1, ends_B.2⟩) (now_on (inL_pt (by linarith) (by linarith)) (.inr rfl) (.inr rfl))
  have a3 : Comes δ (st (pt (-(7 / 2)) c₁ (-q₀)) BR 0 0 0 (-(5 / 2)) (-(3 / 2)) (-(3 / 2))) (st (pt (-(7 / 2)) c₁ (-q₀)) BR (-(5 / 2)) 0 0 (-(5 / 2)) (-(5 / 2)) (-(5 / 2))) :=
    a2.move 0 st_ends.1 st_ends.1 (full _ _) (upd _ 0).1.1 (cells_st ⟨endL in_c.1, ends_B.2⟩) (now_on (inL_pt (by linarith) (by linarith)) (.inr rfl) (.inr rfl))
  have a4 : Comes δ (st (pt (-(7 / 2)) c₁ (-q₀)) BR (-(3 / 2)) 0 0 (-(5 / 2)) (-(3 / 2)) (-(3 / 2))) (st (pt (-(7 / 2)) c₁ (-q₀)) BR (-(5 / 2)) 0 0 (-(5 / 2)) (-(5 / 2)) (-(5 / 2))) :=
    a3.move 1 st_foll.1.1 st_foll.1.1 (wf _) (upd (0, 0) _).2.1.1 (cells_st ⟨endL in_c.1, ends_B.2⟩) (now_on (inL_pt (by linarith) (by linarith)) (.inr rfl) (.inr rfl))
  have a5 : Comes δ (st (pt (-(7 / 2)) c₁ (-q₀)) BR (-(3 / 2)) 0 0 (-(5 / 2)) (-(3 / 2)) (-(3 / 2))) (st (pt (-(7 / 2)) o₁ (-q₀)) BR (-(5 / 2)) 0 0 (-(5 / 2)) (-(5 / 2)) (-(5 / 2))) :=
    a4.look 0 st_ends.1 st_ends.1 d22 (cell_l (endL ⟨le_rfl, by norm_num⟩)) (wh' sideL hδ (by linarith) (by linarith) (by linarith)) (upd _ 0).1.1 (cells_st ⟨endL in_c.2.2.2, ends_B.2⟩) (now_on (inL_pt (by linarith) (by linarith)) (.inr rfl) (.inr rfl))
  have a6 : Comes δ (st (pt (-(7 / 2)) q₀ (-q₀)) BR (-(3 / 2)) 0 0 (-(5 / 2)) (-(3 / 2)) (-(3 / 2))) (st (pt (-(7 / 2)) o₁ (-q₀)) BR (-(5 / 2)) 0 0 (-(5 / 2)) (-(5 / 2)) (-(5 / 2))) :=
    a5.move 0 st_ends.1 st_ends.1 (wh (by linarith) (by linarith) (by linarith)) (upd _ 0).1.1 (cells_st ⟨endL in_c.2.1, ends_B.2⟩) (now_on (inL_pt (by linarith) (by linarith)) (.inr rfl) (.inr rfl))
  have a7 : Comes δ (st (pt (-(7 / 2)) q₀ (-q₀)) BR (-(3 / 2)) 0 0 (-(5 / 2)) (-(3 / 2)) (-(3 / 2))) (st (pt (-(7 / 2)) o₁ (-q₀)) BR (-(5 / 2)) (-(5 / 2)) 0 (-(5 / 2)) (-(5 / 2)) (-(5 / 2))) :=
    a6.look 2 st_foll.1.2.1 st_foll.1.2.1 d24 (cell_2 _) (full' δ _ _) (upd (0, 0) _).2.1.2.1 (cells_st ⟨endL in_c.2.2.2, ends_B.2⟩) (now_on (inL_pt (by linarith) (by linarith)) (.inr rfl) (.inr rfl))
  have a8 : Comes δ (st (pt (-(7 / 2)) o₁ (-q₀)) BR (-(3 / 2)) 0 0 (-(5 / 2)) (-(3 / 2)) (-(3 / 2))) (st (pt (-(7 / 2)) o₁ (-q₀)) BR (-(5 / 2)) (-(5 / 2)) 0 (-(5 / 2)) (-(5 / 2)) (-(5 / 2))) :=
    a7.move 0 st_ends.1 st_ends.1 (full _ _) (upd _ 0).1.1 (cells_st ⟨endL in_c.2.2.2, ends_B.2⟩) (now_on (inL_pt (by linarith) (by linarith)) (.inr rfl) (.inr rfl))
  have a9 : Comes δ (st (pt (-(7 / 2)) o₁ (-q₀)) BR (-(3 / 2)) (-(3 / 2)) 0 (-(5 / 2)) (-(3 / 2)) (-(3 / 2))) (st (pt (-(7 / 2)) o₁ (-q₀)) BR (-(5 / 2)) (-(5 / 2)) 0 (-(5 / 2)) (-(5 / 2)) (-(5 / 2))) :=
    a8.move 2 st_foll.1.2.1 st_foll.1.2.1 (wf _) (upd (0, 0) _).2.1.2.1 (cells_st ⟨endL in_c.2.2.2, ends_B.2⟩) (now_on (inL_pt (by linarith) (by linarith)) (.inr rfl) (.inr rfl))
  have a10 : Comes δ (st (pt (-(7 / 2)) o₁ (-q₀)) BR (-(3 / 2)) (-(3 / 2)) 0 (-(5 / 2)) (-(3 / 2)) (-(3 / 2))) (st (pt (-(7 / 2)) s₁ (-c₁)) BR (-(5 / 2)) (-(5 / 2)) 0 (-(5 / 2)) (-(5 / 2)) (-(5 / 2))) :=
    a9.look 0 st_ends.1 st_ends.1 d27 (cell_l (endL in_c.2.2.1)) (full' δ _ _) (upd _ 0).1.1 (cells_st ⟨endL in_c.2.2.1, ends_B.2⟩) (now_on (inL_pt (by linarith) (by linarith)) (.inr rfl) (.inr rfl))
  have a11 : Comes δ (st (pt (-(7 / 2)) s₁ (-c₁)) BR (-(3 / 2)) (-(3 / 2)) 0 (-(5 / 2)) (-(3 / 2)) (-(3 / 2))) (st (pt (-(7 / 2)) s₁ (-c₁)) BR (-(5 / 2)) (-(5 / 2)) 0 (-(5 / 2)) (-(5 / 2)) (-(5 / 2))) :=
    a10.move 0 st_ends.1 st_ends.1 (full _ _) (upd _ 0).1.1 (cells_st ⟨endL in_c.2.2.1, ends_B.2⟩) (now_on (inL_pt (by linarith) (by linarith)) (.inr rfl) (.inr rfl))
  have a12 : Comes δ (st (pt (-(7 / 2)) s₁ (-c₁)) BR (-(3 / 2)) (-(3 / 2)) 0 (-(5 / 2)) (-(3 / 2)) (-(3 / 2))) (st (pt (-(7 / 2)) s₁ (-c₁)) BR (-(5 / 2)) (-(5 / 2)) (-(5 / 2)) (-(5 / 2)) (-(5 / 2)) (-(5 / 2))) :=
    a11.look 3 st_foll.1.2.2 st_foll.1.2.2 d29 (cell_3 _) (full' δ _ _) (upd (0, 0) _).2.1.2.2 (cells_st ⟨endL in_c.2.2.1, ends_B.2⟩) (now_on (inL_pt (by linarith) (by linarith)) (.inr rfl) (.inr rfl))
  have a13 : Comes δ (st (pt (-(7 / 2)) s₁ (-c₁)) BR (-(3 / 2)) (-(3 / 2)) (-(5 / 2)) (-(5 / 2)) (-(3 / 2)) (-(3 / 2))) (st (pt (-(7 / 2)) s₁ (-c₁)) BR (-(5 / 2)) (-(5 / 2)) (-(5 / 2)) (-(5 / 2)) (-(5 / 2)) (-(5 / 2))) :=
    a12.move 3 st_foll.1.2.2 st_foll.1.2.2 (full _ _) (upd (0, 0) _).2.1.2.2 (cells_st ⟨endL in_c.2.2.1, ends_B.2⟩) (now_on (inL_pt (by linarith) (by linarith)) (.inr rfl) (.inr rfl))
  have a14 : Comes δ (st (pt (-(7 / 2)) s₁ (-c₁)) BR (-(3 / 2)) (-(3 / 2)) (-(5 / 2)) (-(5 / 2)) (-(3 / 2)) (-(3 / 2))) (st BL BR (-(5 / 2)) (-(5 / 2)) (-(5 / 2)) (-(5 / 2)) (-(5 / 2)) (-(5 / 2))) :=
    a13.look 0 st_ends.1 st_ends.1 d31 (cell_l (ends_B.1)) (full' δ _ _) (upd _ 0).1.1 (cells_st ⟨ends_B.1, ends_B.2⟩) (now_on (inL_pt (by linarith) (by linarith)) (.inr rfl) (.inr rfl))
  have a15 : Comes δ (st BL BR (-(3 / 2)) (-(3 / 2)) (-(5 / 2)) (-(5 / 2)) (-(3 / 2)) (-(3 / 2))) (st BL BR (-(5 / 2)) (-(5 / 2)) (-(5 / 2)) (-(5 / 2)) (-(5 / 2)) (-(5 / 2))) :=
    a14.move 0 st_ends.1 st_ends.1 (full _ _) (upd _ 0).1.1 (cells_st ⟨ends_B.1, ends_B.2⟩) (.last)
  exact a15

end eight

section eight

variable {b X u v y : ℝ} {l f₁ f₂ f₃ : Fin 8} {x : Fin 8 → ℝ × ℝ}
variable {L R L' R' : ℝ × ℝ} {h₁ h₂ h₃ h₄ h₅ h₆ h₁' h₂' h₃' h₄' h₅' h₆' : ℝ}

/-! ## 8. The state of the last step -/

theorem late_tgt {j : Fin 8} (hj : j ≠ 0 ∧ j ≠ 7) : (late' j).2 = -(5 / 2) := by
  fin_cases j
  · exact absurd rfl hj.1
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact absurd rfl hj.2

theorem row_hue (j : Fin 8) : (hue j = 0 → rowOf hue 0 j = -(3 / 2)) ∧ (hue j = 1 → rowOf hue 0 j = -(5 / 2)) := by
  constructor <;> intro h
  · show row 0 (rk (palette hue) (hue j)) = _; rw [h, rk0, r1]; norm_num
  · show row 0 (rk (palette hue) (hue j)) = _; rw [h, rk1, r2]; norm_num

/-- The targets at the last step: the followers `3` and `4` are at rest on their rows; the targets of the four others are `1` below their rows. -/
theorem late_two {j : Fin 8} (hj : j ≠ 0 ∧ j ≠ 7) : (hue j = 1 ∧ (j = 3 ∨ j = 4) ∧ (late' j).2 - rowOf hue 0 j = 0) ∨
    (hue j = 0 ∧ (j = 1 ∨ j = 2 ∨ j = 5 ∨ j = 6) ∧ (late' j).2 - rowOf hue 0 j = -1) := by
  have h : (hue j = 1 ∧ (j = 3 ∨ j = 4)) ∨ (hue j = 0 ∧ (j = 1 ∨ j = 2 ∨ j = 5 ∨ j = 6)) := by revert hj; revert j; decide
  rw [late_tgt hj]
  rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
  · exact .inl ⟨h, h', by rw [(row_hue j).2 h, sub_self]⟩
  · exact .inr ⟨h, h', by rw [(row_hue j).1 h]; norm_num⟩

theorem late_inner {j : Fin 8} : Inner 8 (late j).1 ↔ j ≠ 0 ∧ j ≠ 7 := (fol_iff five8 late_cells).symm.trans fol8

theorem late_rest {j : Fin 8} (hj : j ≠ 0 ∧ j ≠ 7) : late' j = late j ↔ j = 3 ∨ j = 4 := by
  constructor
  · intro h
    have h := congrArg Prod.snd h
    rw [late_rows j hj] at h
    rcases late_two hj with ⟨-, h1, -⟩ | ⟨-, -, h1⟩
    · exact h1
    · rw [h, sub_self] at h1; norm_num at h1
  · rintro (rfl | rfl)
    · unfold late late'; rw [st_foll.1.2.2, st_foll.1.2.2]
    · unfold late late'; rw [st_foll.2.1, st_foll.2.1]

/-- Each of the two followers at rest is the closest one of its colour to a leader of this colour, if the four others are left out. -/
theorem late_first {M : Finset (Fin 8)} (hM : ∀ j : Fin 8, j ≠ 0 ∧ j ≠ 7 → j ∉ M → j = 3 ∨ j = 4) {k : Fin 8} (hk : k = 3 ∨ k = 4) : SevenLastPending.First M hue late k := by
  have d : (|(late 3).1 - -(7 / 2)| = 3 ∧ |(late 4).1 - -(7 / 2)| = 4) ∧ |(late 3).1 - 7 / 2| = 4 ∧ |(late 4).1 - 7 / 2| = 3 := by
    show (|(-(1 / 2) : ℝ) - -(7 / 2)| = 3 ∧ |(1 / 2 : ℝ) - -(7 / 2)| = 4) ∧ |(-(1 / 2) : ℝ) - 7 / 2| = 4 ∧ |(1 / 2 : ℝ) - 7 / 2| = 3
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · rw [abs_of_pos (by norm_num)]; norm_num
    · rw [abs_of_pos (by norm_num)]; norm_num
    · rw [abs_of_neg (by norm_num)]; norm_num
    · rw [abs_of_neg (by norm_num)]; norm_num
  rcases hk with rfl | rfl
  · refine ⟨-(7 / 2), 0, sideL.leads late_cells, by decide, fun j hj hf _ => ?_⟩
    rcases hM j (late_foll hf) hj with rfl | rfl
    · exact le_rfl
    · rw [d.1.1, d.1.2]; norm_num
  · refine ⟨7 / 2, 7, sideR.leads late_cells, by decide, fun j hj hf _ => ?_⟩
    rcases hM j (late_foll hf) hj with rfl | rfl
    · rw [d.2.1, d.2.2]; norm_num
    · exact le_rfl

theorem pend_ne : ∀ {j : Fin 8}, j = 1 ∨ j = 2 ∨ j = 5 ∨ j = 6 → (j ≠ 0 ∧ j ≠ 7) ∧ ¬ (j = 3 ∨ j = 4) := by decide

section reached

variable {δ : ℝ} {x₀ : Fin 8 → ℝ × ℝ} {h₀ : Cells x₀ (Equiv.refl _)} {r : Run five8 twice δ x₀ h₀} {t : ℕ}

theorem off_iff (ex : plc r 1 0 t = late) (ey : tgt r 1 0 t = late') (j : Fin 8) : j ∈ SevenLastTwoOld.offRows r 1 0 0 t ↔ j = 1 ∨ j = 2 ∨ j = 5 ∨ j = 6 := by
  have h : j ∈ SevenLastTwoOld.offRows r 1 0 0 t ↔ Inner 8 (plc r 1 0 t j).1 ∧ 1 / 4 < |(tgt r 1 0 t j).2 - rowOf hue 0 j| := SevenLastTwoOld.mem_off
  rw [h, ex, ey, late_inner]
  constructor
  · rintro ⟨hj, h⟩
    rcases late_two hj with ⟨-, -, h1⟩ | ⟨-, h1, -⟩
    · rw [h1, abs_zero] at h; norm_num at h
    · exact h1
  · intro h
    have hj := (pend_ne h).1
    refine ⟨hj, ?_⟩
    rcases late_two hj with ⟨-, h1, -⟩ | ⟨-, -, h1⟩
    · exact absurd h1 (pend_ne h).2
    · rw [h1, abs_neg, abs_one]; norm_num

/-- **The clause of C1.** -/
theorem late_C1 (ex : plc r 1 0 t = late) (ey : tgt r 1 0 t = late') : ¬ ∃ k j : Fin 8, k ∉ SevenLastTwoOld.offRows r 1 0 0 t ∧ Inner 8 (plc r 1 0 t k).1 ∧ tgt r 1 0 t k = plc r 1 0 t k ∧
    ¬ SevenLastPending.First (SevenLastTwoOld.offRows r 1 0 0 t) hue (plc r 1 0 t) k ∧ j ∉ SevenLastTwoOld.offRows r 1 0 0 t ∧ Inner 8 (plc r 1 0 t j).1 ∧ j ≠ k := by
  rintro ⟨k, -, h1, h2, -, h3, -⟩
  have hM : ∀ j : Fin 8, j ≠ 0 ∧ j ≠ 7 → j ∉ SevenLastTwoOld.offRows r 1 0 0 t → j = 3 ∨ j = 4 := fun j hj h => by
    rw [off_iff ex ey] at h
    revert hj h; revert j; decide
  rw [ex] at h2 h3
  exact h3 (late_first hM (hM k (late_inner.1 h2) h1))

/-- **All of `RemainsMany` holds**: no earlier theorem on case C ends this start. -/
theorem late_remains (ex : plc r 1 0 t = late) (ey : tgt r 1 0 t = late') (e0 : Inner 8 (plc r 1 0 0 4).1) : SevenLastTwoOld.RemainsMany r 1 0 7 0 4 1 0 t := by
  have bad : ∀ j : Fin 8, j ≠ 0 ∧ j ≠ 7 → |(tgt r 1 0 t j).2 - rowOf hue 0 j| ≤ 1 / 4 → j = 3 ∨ j = 4 := fun j hj h => by
    rw [ey] at h
    rcases late_two hj with ⟨-, h1, -⟩ | ⟨-, -, h1⟩
    · exact h1
    · rw [h1, abs_neg, abs_one] at h; norm_num at h
  have inn : ∀ {j : Fin 8}, Inner 8 (plc r 1 0 t j).1 → j ≠ 0 ∧ j ≠ 7 := fun h => by rw [ex] at h; exact late_inner.1 h
  have inn' : ∀ {j : Fin 8}, j ≠ 0 ∧ j ≠ 7 → Inner 8 (plc r 1 0 t j).1 := fun h => by rw [ex]; exact late_inner.2 h
  refine ⟨fun _ => ⟨fun p hp => ⟨4, e0, ?_⟩, 1, inn' (pend_ne (.inl rfl)).1, fun h => ?_⟩, .inl (late_C1 ex ey), fun M _ C old _ _ _ => ?_, fun _ u hu _ ut _ => ⟨fun i hi ne _ => ?_, fun f hf _ _ near _ _ _ _ _ _ => ?_⟩⟩
  · show hue 4 = hue p
    rcases hp with rfl | rfl
    exacts [(by decide : hue 4 = hue 7), (by decide : hue 4 = hue 0)]
  · exact (pend_ne (.inl rfl)).2 (bad 1 (pend_ne (.inl rfl)).1 h.1)
  · obtain ⟨p, q, s, ⟨p1, p2⟩, ⟨q1, q2⟩, ⟨s1, s2⟩, qp, sp, sq⟩ := C
    have a1 := bad p (inn p2) (old p p1 p2).1
    have a2 := bad q (inn q2) (old q q1 q2).1
    have a3 := bad s (inn s2) (old s s1 s2).1
    rcases a1 with rfl | rfl <;> rcases a2 with rfl | rfl <;> rcases a3 with rfl | rfl <;> first | exact qp rfl | exact sp rfl | exact sq rfl
  · rw [ex, ey] at ut
    have hu1 := (late_rest (inn hu)).1 ut
    have ne : hue i ≠ hue u := ne
    show 1 / 4 < |(tgt r 1 0 t i).2 - rowOf hue 0 i|
    rw [ey]
    rcases late_two (inn hi) with ⟨h1, -, -⟩ | ⟨-, -, h1⟩
    · refine absurd ?_ ne
      rw [h1]; rcases hu1 with rfl | rfl <;> decide
    · rw [h1, abs_neg, abs_one]; norm_num
  · have h : ∀ i : Fin 8, i ≠ f → i ≠ 0 ∧ i ≠ 7 → i = 3 ∨ i = 4 := fun i hif hi => bad i hi (near i hif (inn' hi)).2
    by_cases h1 : (1 : Fin 8) = f
    · exact (pend_ne (.inr (.inl rfl))).2 (h 2 (by rw [← h1]; exact (by decide : (2 : Fin 8) ≠ 1)) (pend_ne (.inr (.inl rfl))).1)
    · exact (pend_ne (.inl rfl)).2 (h 1 h1 (pend_ne (.inl rfl)).1)

/-- **Both halves are `KeptAt`**, with the leaders more than `3/4` above the row that is read. -/
theorem late_kept (ex : plc r 1 0 t = late) (ey : tgt r 1 0 t = late') (S : Side b l f₁ f₂ f₃) : ∃ ν d, SevenLooseHalves.Nearest (plc r 1 0 t) hue b ν d ∧ SevenLooseHalves.KeptAt r 1 0 b l ν d t := by
  obtain ⟨ν, d, V, q, hq, hqν⟩ := SevenLooseHalves.nearest_ex late_team late_cells (by norm_num) odd8 S.base
  refine ⟨ν, d, by rw [ex]; exact V, ?_⟩
  have hν := (SevenSeenService.mem_half.1 V.mem).1
  have hq' := SevenSeenService.mem_half.1 hq
  have d0 : 0 < d := by
    have h1 := V.oth q hq hqν 1 0 le_rfl (by rw [card8]; norm_num)
    have h2 := (sig_point (Ξ := 0) (κ := (palette hue).card) (k := 1) five8 odd8 S.base (late_team.onCol hq'.1) hq'.2 hq'.1 le_rfl (by rw [card8]; norm_num)).1
    linarith
  have el : late l = (b, 0) ∧ late' l = (b, 0) := by
    rcases S with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
    · unfold late late'; rw [st_ends.2, st_ends.2]; exact ⟨rfl, rfl⟩
    · unfold late late'; rw [st_ends.1, st_ends.1]; exact ⟨rfl, rfl⟩
  have eν : (late ν).2 + SevenSeenService.below hue ν = 0 := by
    rw [late_rows ν (late_foll hν)]; unfold rowOf row SevenSeenService.below; ring
  show SevenLooseHalves.Kept (SevenSeenService.below hue ν) d (-offs b (plc r 1 0 t l).1) (plc r 1 0 t l).2 (-offs b (tgt r 1 0 t l).1) (tgt r 1 0 t l).2 (plc r 1 0 t ν).2
  rw [ex, ey, el.1, el.2]
  unfold SevenLooseHalves.Kept
  simp only
  rw [eν, offs_base S.sign.1, neg_zero]
  exact ⟨by norm_num, by norm_num, d0, d0⟩

end reached

end eight

section eight

variable {b X u v y : ℝ} {l f₁ f₂ f₃ : Fin 8} {x : Fin 8 → ℝ × ℝ}
variable {L R L' R' : ℝ × ℝ} {h₁ h₂ h₃ h₄ h₅ h₆ h₁' h₂' h₃' h₄' h₅' h₆' : ℝ}

/-! ## 9. The state is reached from rest -/

/-- The run up to the last look. -/
theorem to_last {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 50) : ∃ (r : Run five8 twice δ first first_cells) (N t : ℕ), SevenLooseRun.Good r ∧ t < N ∧ (∀ s ≤ t, Now (vis (r.state s))) ∧
    r.Looks t 4 ∧ vis (r.state t) = (late, late') ∧ (vis (r.state (t + 1))).2 4 = (1 / 2, -(11 / 4)) := by
  obtain ⟨r, N, g, ok, m⟩ := half_two hδ hδ'
  obtain ⟨r', N', g', E, -, t, t1, t2, hl, vt, vt', hall⟩ := look_ext (O := fun _ => True) (i := 4) (d := (1 / 2, -(11 / 4))) odd8 two_hues g m ((late_rest (by decide)).2 (.inr rfl)) look_last
    (cell_4 _) zero_le_one le_rfl (part_one _ _).symm (.inl rfl) (upd (0, 0) _).2.2.1 (cells_st ends_B) trivial trivial
  refine ⟨r', N', t, g', t2, fun s hs => ?_, hl, vt, by
    rw [vt']
    exact (st_foll (L := BL) (R := BR) (h₁ := -(5 / 2)) (h₂ := -(5 / 2)) (h₃ := -(5 / 2)) (h₄ := -(11 / 4)) (h₅ := -(5 / 2)) (h₆ := -(5 / 2))).2.1⟩
  rcases le_total s N with h | h
  · rw [E.old s h]; exact ok s h
  · rw [hall s h hs]; exact .last

/-- **Case C1 with calls of leaders away from home is reached from rest**: eight robots, two colours, every least move `0 < δ ≤ 1/50`.  There is an admitted run from idle robots in a frame, `RestRooted` at time `0`,
and a time `t` with: the start is not over up to `t`; the first last step is at `t`; at `t` all leaders are on their base columns with their targets; follower `4` is called and reads its true colour and the level
`0`; the followers `1`, `2`, `5`, `6` have old targets, and each of them was called before by a leader away from home; all of `RemainsMany` holds, with the first alternative, that is C1; both halves are `KeptAt`,
with leaders more than `3/4` above the row that is read. -/
theorem root_reached {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 50) : ∃ (r : Run five8 twice δ first first_cells) (t : ℕ),
    (EAdmitted (axesAt δ) (SevenNotRich.team five8 hue twice first first_cells).1 r ∧ Duo r 1 0 (Equiv.refl _) (7 / 2) (-(7 / 2)) 7 0 ∧ IsFrame 8 1 0 (Finset.univ.image (points first)) ∧
      (plc r 1 0 0 = first ∧ tgt r 1 0 0 = first) ∧ SevenLastOutsideOld.RestRooted r 1 0 (7 / 2) (-(7 / 2)) 7 0 0) ∧
    ((∀ s ≤ t, ¬ Over r 1 0 s) ∧ (∀ s < t, ¬ LastStep r 1 0 s) ∧ LastStep r 1 0 t) ∧
    (plc r 1 0 t = late ∧ tgt r 1 0 t = late' ∧ ∀ β p, Leads (plc r 1 0 t) β p → (plc r 1 0 t p).1 = β ∧ (tgt r 1 0 t p).1 = β) ∧
    (SevenLooseCut.Called r 1 0 t 4 ∧ tgt r 1 0 (t + 1) 4 = (1 / 2, -(11 / 4)) ∧ Views hue (plc r 1 0 t) 4 1 0 ∧ (1 : Fin 2) = hue 4) ∧
    ((∀ j : Fin 8, j ∈ SevenLastTwoOld.offRows r 1 0 0 t ↔ j = 1 ∨ j = 2 ∨ j = 5 ∨ j = 6) ∧
      ∀ j : Fin 8, j = 1 ∨ j = 2 ∨ j = 5 ∨ j = 6 → tgt r 1 0 t j ≠ plc r 1 0 t j ∧
        ∃ x < t, SevenLooseCut.Called r 1 0 x j ∧ ¬ Home r 1 0 x ∧ ∀ y, x < y → y < t → ¬ r.Looks y j) ∧
    (SevenLastTwoOld.RemainsMany r 1 0 7 0 4 1 0 t ∧
      ¬ ∃ k j : Fin 8, k ∉ SevenLastTwoOld.offRows r 1 0 0 t ∧ Inner 8 (plc r 1 0 t k).1 ∧ tgt r 1 0 t k = plc r 1 0 t k ∧
        ¬ SevenLastPending.First (SevenLastTwoOld.offRows r 1 0 0 t) hue (plc r 1 0 t) k ∧ j ∉ SevenLastTwoOld.offRows r 1 0 0 t ∧ Inner 8 (plc r 1 0 t j).1 ∧ j ≠ k) ∧
    ∀ β p, Leads (plc r 1 0 t) β p → (∃ ν d, SevenLooseHalves.Nearest (plc r 1 0 t) hue β ν d ∧ SevenLooseHalves.KeptAt r 1 0 β p ν d t) ∧
      row 0 (rk (palette hue) 1) + 3 / 4 < (plc r 1 0 t p).2 ∧ row 0 (rk (palette hue) 1) + 3 / 4 < (tgt r 1 0 t p).2 := by
  obtain ⟨-, c0, c1⟩ := nums
  obtain ⟨r₀, N, t, g, htN, hO, hl, vt, vt'⟩ := to_last hδ hδ'
  obtain ⟨r, hr, hs, he⟩ := fair_run g N
  obtain ⟨D₀, e0⟩ := even_run odd8 two_hues hδ hr
  have hF := (framed_points five8 first_cells).isFrame
  have V : ∀ s ≤ N, (plc r 1 0 s, tgt r 1 0 s) = vis (r₀.state s) := fun s h => by rw [← hs s h]; rfl
  have L : r.Looks t 4 := ⟨(he _ htN).trans hl.1, by rw [hs _ htN.le]; exact hl.2⟩
  have nw : ∀ s ≤ t, Now (plc r 1 0 s, tgt r 1 0 s) := fun s h => by rw [V s (by omega)]; exact hO s h
  have xt : plc r 1 0 t = late := (congrArg Prod.fst (V t htN.le)).trans (congrArg Prod.fst vt)
  have yt : tgt r 1 0 t = late' := (congrArg Prod.snd (V t htN.le)).trans (congrArg Prod.snd vt)
  have zt : tgt r 1 0 (t + 1) 4 = (1 / 2, -(11 / 4)) := (congrArg (fun q => q.2 4) (V (t + 1) htN)).trans vt'
  have D : Duo r 1 0 (Equiv.refl _) (7 / 2) (-(7 / 2)) 7 0 := by
    obtain ⟨b, l, D₂⟩ := SevenCalledBack.duo_of D₀ (s := t) (b' := -(7 / 2)) (l' := 0) (by show Leads (plc r 1 0 t) _ _; rw [xt]; exact sideL.leads late_cells)
    have h1 := D₂.lead t
    rw [xt] at h1
    rcases lead_or late_cells h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact D₂
    · exact absurd rfl D₂.ne
  have no : ∀ s ≤ t, ¬ Over r 1 0 s := fun s h => now_open (nw s h)
  have e0 : plc r 1 0 0 = first := e0
  have O : SevenLooseBreak.Opn r 1 0 (Equiv.refl _) (7 / 2) (-(7 / 2)) 7 0 0 := ⟨D, hF, fun s h => no s (h.trans (Nat.zero_le t))⟩
  have f0 : tgt r 1 0 0 = first := O.idle.trans e0
  have nl : ∀ s < t, ¬ LastStep r 1 0 s := fun s h => no_last (fun i hi => ⟨(D.look hi).2.1, (D.look hi).1⟩) (nw s h.le) (nw (s + 1) h)
  have W : offs (7 / 2) (plc r 1 0 0 7).1 ≤ 0 ∧ offs (-(7 / 2)) (plc r 1 0 0 0).1 ≤ 0 := by
    rw [e0]
    exact ⟨by rw [show first 7 = _ from st_ends.2, offs_pt sideR]; linarith, by rw [show first 0 = _ from st_ends.1, offs_pt sideL]; linarith⟩
  have K := SevenLastOutsideOld.restRooted_rest D (by show 6 ≤ 8; norm_num) (f0.trans e0.symm) W
  have home : ∀ β p, Leads (plc r 1 0 t) β p → plc r 1 0 t p = (β, 0) ∧ tgt r 1 0 t p = (β, 0) := fun β p hp => by
    rw [xt] at hp ⊢
    rw [yt]
    rcases lead_or late_cells hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩
  have C : SevenLooseCut.Called r 1 0 t 4 := by
    refine ⟨by rw [xt]; exact late_inner.2 (by decide), L, fun h => ?_⟩
    rw [zt, xt] at h
    have h : (-(11 / 4) : ℝ) = -(5 / 2) := congrArg Prod.snd h
    norm_num at h
  have still : ∀ i : Fin 8, Inner 8 (plc r 1 0 0 i).1 → tgt r 1 0 0 i = plc r 1 0 0 i := fun i _ => by rw [f0, e0]
  refine ⟨r, t, ⟨hr, D, hF, ⟨e0, f0⟩, K⟩, ⟨no, nl, .inl ⟨4, C, fun β p hp => by rw [(home β p hp).1]⟩⟩, ⟨xt, yt, fun β p hp => by rw [(home β p hp).1, (home β p hp).2]; exact ⟨rfl, rfl⟩⟩,
    ⟨C, zt, by rw [xt]; exact late_views, by decide⟩, ⟨off_iff xt yt, fun j hj => ?_⟩, ⟨late_remains xt yt ?_, late_C1 xt yt⟩, fun β p hp => ⟨?_, ?_⟩⟩
  · have old : tgt r 1 0 t j ≠ plc r 1 0 t j := by
      rw [xt, yt]; exact fun h => (pend_ne hj).2 ((late_rest (pend_ne hj).1).1 h)
    obtain ⟨x, -, h1, h2, h3, h4⟩ := pending_off D (v := 0) (fun x _ h => nl x h) (SevenLastManyTrue.renewed_of_still D still (Nat.zero_le t))
      (by rw [xt]; exact late_inner.2 (pend_ne hj).1) old
    exact ⟨old, x, h1, h2, h3, h4⟩
  · rw [e0]; exact (fol_iff five8 first_cells).1 (fol8.2 (by decide))
  · have hp' := hp
    rw [xt] at hp'
    rcases lead_or late_cells hp' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [late_kept xt yt sideR, late_kept xt yt sideL]
  · rw [(home β p hp).1, (home β p hp).2, rk1, r2]
    constructor <;> norm_num

end eight

end SevenLastManyRoot

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
