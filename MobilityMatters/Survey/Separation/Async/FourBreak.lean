module

public import MobilityMatters.Survey.Separation.Async.FourStart

@[expose] public section

/-!
# Fourth revision for `separation/async`: `BreakEnds` is false

Hub task 7006.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots", Theorem 2
with its algorithm and proof, pp. 186-189.  **The program is our own fourth revision** (`Async/RevisedFour.lean`, task
7002), never the printed one: nothing here says that the paper is wrong.  No survey row is booked.

| source | Lean | status |
|---|---|---|
| our statement on pp. 187-189: a break ends in a clean state or a level row in `O(epochs)` | `not_break_ends : ¬ BreakEnds` | REFUTED: the negation is PROVED, no hypothesis |
| for every `K`, an admitted run from a frame with a leader outside, with `K` epochs and no clean state and no level row | `Undone.bad_run` | PROVED, `n = 6`, two colours, `δ = 1/8` |
| p. 188, SIGNAL: a leader at the angle `π/4` signals only to the inner follower of its half (`n = 6`, two colours) | `Undone.signal_arc` | PROVED (CONDITIONAL: the follower is on a column) |
| ours, rule C on a level row with a leader outside | `Undone.dest_level` | PROVED, for the one row of the run |
| one admitted run that never gets there | | NOT STATED |
| the same for odd `n`, where one robot leads | | NOT STATED |

The time bound `P7_main` of this revision is refuted already in `Async/FourStart.lean` (task 7007), from a start with no
leader outside.  New here: **a break can be taken back**, so a leader outside its base is no way out of that livelock.
The runs of `Undone.bad_run` depend on the number of epochs; nothing is said about separation in the end.

## The run

Six robots, colours `0,1,1,1,1,0` from left to right, spacing `1`; the robots `2` and `3` lead.  All four followers
start at the height `0`.  A leader is given by the distance to its base column and its height; `arc = √2/6`.  Nobody has a
move left at the start: leader `2` is at `2/5` **outside**, at the height `0`; leader `3` is at `arc` inside, at `-1/2`.

1. Leader `3` looks and sees leader `2` outside, so it breaks: up, with the destination `3`.  The adversary chooses the
   stop at the height `0`.
2. On the way it is at the height `-arc`.  This is by chance the signal point for robot `5`.  Robot `5` looks at this
   moment and gets the target `-3/2`.
3. Leader `3` arrives at the height `0`.  Now **all robots are level**, but this is no level row in the sense of
   `RowPhase`: robot `5` has another move left.
4. Leader `2` looks.  Rule C applies and sends it to its base, although it is outside.  Robot `5` goes to `-3/2`.
5. Leader `3` looks.  Leader `2` is still outside, so the target is the height `3`.  Leader `2` arrives at its base.
   **No leader is outside any more.**
6. Leader `2` looks.  Leader `3` is at `arc` inside at the height `Ξ = 0`, on no way to a signal point, but `SideOK`
   holds.  So leader `2` is `Ready`, goes to its signal point and is stopped at `M = (1/8, -√3/24)`.
7. Leader `3` arrives at the height `3`, goes out to `2/5`, and is stopped **on its base column**.

From here the leaders do the endless round of `Async/FourStart.lean`: leader `2` breaks from `M` and is stopped on its base
column, leader `3` drops to `0` and goes to `M`, and then the same with the leaders exchanged.  One round is one epoch.

No state is clean: up to step 5 leader `2` is not near its base, and later a leader has a place or a target of height
`3`.  No state is a level row: two robots, or robot `5` and its target, have different heights.

**Causes.**  Rule C does not ask whether a break is going on (step 4); `SideOK` accepts a leader that is on no way to a
signal point (step 6); and the two causes of `Async/FourStart.lean`.

Every destination was first checked with a second program for the rules, in floating point.  This is evidence only; the
proof does not use it.  A search over `1.6·10⁹` states, with places tied to heights of robots only, had not found this run.
-/

namespace MobilityMatters.Survey.Separation.Async.Revised.Three.Four

open MobilityMatters.Common
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Separation
open MobilityMatters.Assemble.Plane.SeparationAsync
open MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.Separation.AsyncModel

noncomputable section

open scoped Classical

namespace Undone

open Dodge (spotX foldX half_six base_six cellOf IsFoll baseX_foll foldX_foll inner_of Ok In in_zero in_eighth
  lead_cases spotX_mono fold_l fold_r fold_at cell_at cell_pos frame_at shape_at dip three_sq three_pos
  three_lt dip_pos dip_sq pd two_colours signal_far rk0 card_two pal6 stop_at out_2 out_3 aim_2 aim_3 stop_sig2
  stop_sig3 stop_out2 stop_out3 row_1 onWay_low)

variable {s s' : ℝ}

/-! ## The place of the leader that is stopped at the height of the followers -/

/-- The leader at the signal angle `π/4` is `arc` inside its base column and `arc` below `Ξ`. -/
def arc : ℝ := √2 / 6

theorem two_sq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)

theorem arc_gt : 7 / 30 < arc := by
  have h := two_sq
  have h0 := Real.sqrt_nonneg 2
  unfold arc; nlinarith

theorem arc_lt : arc < 1 / 4 := by
  have h := two_sq
  have h0 := Real.sqrt_nonneg 2
  unfold arc; nlinarith

theorem arc_ok : Ok (-arc) := ⟨by linarith [arc_lt], by linarith [arc_gt]⟩
theorem out_ok : Ok (2 / 5) := ⟨by norm_num, by norm_num⟩

/-- **A signal of the leader at the angle `π/4`** is for the inner follower of its half and for the first colour. -/
theorem signal_arc {Q : GridView 2} {ε Ξ v : ℝ} {T : ℝ × ℝ} {k : ℕ} (hε : ε = 1 ∨ ε = -1) (hT : OnCol 6 T.1)
    (h : Signals 6 Finset.univ Q (ε * (5 / 2)) (ε * (5 / 2) + ε * -arc, v) Ξ T k) :
    T.1 = ε * (1 / 2) ∧ k = 1 ∧ Ξ = v + arc := by
  have hb : Base 6 (ε * (5 / 2)) := by
    rw [base_six]; rcases hε with rfl | rfl
    · left; norm_num
    · right; norm_num
  obtain ⟨e, h1, h3, ho, hf, -⟩ := h
  rw [card_two] at e h3
  obtain ⟨i, τ, hi, hin, hτ, eT⟩ := col_offset hb hT ho hf
  rw [eT, sig_eval 6 2 _ Ξ k hi hτ] at e
  have e1 : ε * (5 / 2) + ε * -arc = ε * (5 / 2) + τ * (Real.cos (theta 6 2 i k) / 3) := congrArg Prod.fst e
  have e2 : v = Ξ - Real.sin (theta 6 2 i k) / 3 := congrArg Prod.snd e
  obtain ⟨t0, t1⟩ := theta_mem (n := 6) (κ := 2) hi hin h1 h3
  have hc : 0 < Real.cos (theta 6 2 i k) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], t1⟩
  have ha := arc_gt
  have hs : τ = -ε := by
    rcases hε with rfl | rfl <;> rcases hτ with rfl | rfl <;> first | (exfalso; linarith) | norm_num
  have hcos : Real.cos (theta 6 2 i k) = Real.cos (Real.pi / 4) := by
    rw [Real.cos_pi_div_four]
    have : Real.cos (theta 6 2 i k) / 3 = arc := by
      rw [hs] at e1; rcases hε with rfl | rfl <;> linarith
    unfold arc at this; linarith
  have hθ : theta 6 2 i k = Real.pi / 4 :=
    Real.injOn_cos ⟨t0.le, by linarith [Real.pi_pos]⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩ hcos
  have hn : ((i : ℝ) - 1) * 2 + k = 3 := by
    have e3 : theta 6 2 i k = (((i : ℝ) - 1) * 2 + k) * (Real.pi / 12) := by
      unfold theta; push_cast; norm_num
    rw [e3] at hθ
    have hp := Real.pi_pos
    have : ((((i : ℝ) - 1) * 2 + k) - 3) * Real.pi = 0 := by linear_combination 12 * hθ
    rcases mul_eq_zero.1 this with h | h <;> linarith
  have hn' : i * 2 + k = 5 := by
    have : ((i * 2 + k : ℕ) : ℝ) = 5 := by push_cast; linarith
    exact_mod_cast this
  have hi2 : i = 2 ∧ k = 1 := by omega
  obtain ⟨rfl, rfl⟩ := hi2
  refine ⟨by rw [eT, hs]; push_cast; ring, rfl, ?_⟩
  rw [hθ, Real.sin_pi_div_four] at e2
  unfold arc; linarith

/-- The places at which a leader inside its base shows no signal: near its base column, or at `arc` from it at one of
three heights. -/
def Mute (s a : ℝ) : Prop := In s ∨ (s = -arc ∧ (a = -(1 / 2) ∨ a = 0 ∨ a = 3))

theorem Mute.ok {a : ℝ} (h : Mute s a) : Ok s := by
  rcases h with h | ⟨rfl, -⟩
  · exact h.ok
  · exact arc_ok

theorem Mute.le {a : ℝ} (h : Mute s a) : s ≤ 0 := by
  rcases h with h | ⟨rfl, -⟩
  · exact h.2
  · linarith [arc_gt]

/-- Heights in the view are from `z`; the follower next to the leader is at the height `0`. -/
theorem Mute.quiet {Q : GridView 2} {ε a z Ξ : ℝ} {T : ℝ × ℝ} {k : ℕ} (hm : Mute s a) (hε : ε = 1 ∨ ε = -1)
    (h3 : (((ε * (3 / 2), 0 - z), 1) : (ℝ × ℝ) × Fin 2) ∈ Q) (hT : OnCol 6 T.1) :
    ¬ Signals 6 Finset.univ Q (ε * (5 / 2)) (ε * (5 / 2) + ε * s, a - z) Ξ T k := by
  intro h
  have hb : Base 6 (ε * (5 / 2)) := by
    rw [base_six]; rcases hε with rfl | rfl
    · left; norm_num
    · right; norm_num
  rcases hm with hm | ⟨rfl, ha⟩
  · have h1 := signal_far hb hT h
    simp only [add_sub_cancel_left] at h1
    have : |ε * s| = -s := by
      rw [abs_mul, abs_of_nonpos hm.2]; rcases hε with rfl | rfl <;> norm_num
    rw [this] at h1
    linarith [hm.1]
  · obtain ⟨e1, rfl, e2⟩ := signal_arc hε hT h
    have hin : Foll 6 (ε * (3 / 2)) := by
      refine (inner_of ?_).foll
      rcases hε with rfl | rfl <;> norm_num [abs_of_pos]
    have hg := h.2.2.2.2.2 _ h3 hin (by unfold Own; rcases hε with rfl | rfl <;> norm_num) (by
      intro e
      have := congrArg Prod.fst e
      simp only [e1] at this
      rcases hε with rfl | rfl <;> norm_num at this)
    have b1 := arc_gt
    have b2 := arc_lt
    unfold Good Right row at hg
    simp only [rk1'] at hg
    push_cast at hg
    rcases ha with rfl | rfl | rfl <;> rcases hg with hg | hg <;> linarith

/-! ## The view of a leader -/

/-- The heights of an inner follower: not served yet, or on its row. -/
def Rung (f : ℝ) : Prop := f = 0 ∨ f = -(3 / 2)

/-- The view of a leader inside its base at the height `z`, on the side `ε`; it is `s` outside its base, the other
leader is `s'` outside, at the height `z'`; the inner followers are at the heights `f` and `f'`. -/
structure View (ε s s' z z' f f' : ℝ) (Q : GridView 2) : Prop where
  side : ε = 1 ∨ ε = -1
  hs : Mute s z
  hs' : Ok s'
  hf : Rung f
  hf' : Rung f'
  mem : ∀ q, q ∈ Q ↔ q = ((-(ε * (5 / 2)) - ε * s', z' - z), 1) ∨ q = ((ε * (3 / 2), 0 - z), 1) ∨
    q = ((ε * (1 / 2), f - z), 0) ∨ q = ((-(ε * (3 / 2)), 0 - z), 1) ∨ q = ((-(ε * (1 / 2)), f' - z), 0)

/-- An inner follower on its row is not on the level of the others, so the heights `f` and `f'` name one `Ξ`. -/
theorem rung_reading {f Ξ z : ℝ} (hf : Rung f) (h1 : |0 - z - (Ξ - (2 + 1 / 2))| ≤ 1 / 4)
    (h2 : |f - z - (Ξ - (1 + 1 / 2))| ≤ 1 / 4) : False := by
  have a := abs_le.1 h1
  have b := abs_le.1 h2
  rcases hf with rfl | rfl <;> linarith [a.1, a.2, b.1, b.2]

namespace View

variable {ε z z' f f' : ℝ} {Q : GridView 2} {t : ℝ × ℝ}

theorem abs_side (V : View ε s s' z z' f f' Q) (x : ℝ) : |ε * x| = |x| := by
  rcases V.side with rfl | rfl
  · rw [one_mul]
  · rw [neg_one_mul, abs_neg]

theorem hb (V : View ε s s' z z' f f' Q) : Base 6 (ε * (5 / 2)) := by
  rw [base_six]; rcases V.side with rfl | rfl
  · left; norm_num
  · right; norm_num

theorem hb' (V : View ε s s' z z' f f' Q) : Base 6 (-(ε * (5 / 2))) := by
  rw [base_six]; rcases V.side with rfl | rfl
  · right; norm_num
  · left; norm_num

theorem sgn (V : View ε s s' z z' f f' Q) : Real.sign (ε * (5 / 2)) = ε ∧ ε * (5 / 2) ≠ 0 := by
  rcases V.side with rfl | rfl
  · exact ⟨Real.sign_of_pos (by norm_num), by norm_num⟩
  · exact ⟨Real.sign_of_neg (by norm_num), by norm_num⟩

theorem sgn' (V : View ε s s' z z' f f' Q) : Real.sign (-(ε * (5 / 2))) = -ε := by
  rcases V.side with rfl | rfl
  · exact Real.sign_of_neg (by norm_num)
  · rw [Real.sign_of_pos (by norm_num)]; norm_num

theorem sq_side (V : View ε s s' z z' f f' Q) : ε * ε = 1 := by rcases V.side with rfl | rfl <;> norm_num

theorem ne (V : View ε s s' z z' f f' Q) : -(ε * (5 / 2)) ≠ ε * (5 / 2) := by
  rcases V.side with rfl | rfl <;> norm_num

theorem inner3 (V : View ε s s' z z' f f' Q) : Inner 6 (ε * (3 / 2)) ∧ Inner 6 (-(ε * (3 / 2))) := by
  constructor <;> refine inner_of ?_ <;> (try rw [abs_neg]) <;> rw [V.abs_side] <;> norm_num [abs_of_pos]

theorem inner1 (V : View ε s s' z z' f f' Q) : Inner 6 (ε * (1 / 2)) ∧ Inner 6 (-(ε * (1 / 2))) := by
  constructor <;> refine inner_of ?_ <;> (try rw [abs_neg]) <;> rw [V.abs_side] <;> norm_num [abs_of_pos]

theorem wide' (V : View ε s s' z z' f f' Q) : Wide (-(ε * (5 / 2)) - ε * s') (-(ε * (5 / 2))) := by
  rcases V.side with rfl | rfl
  · have := Dodge.wide_l V.hs'
    rwa [show -(1 * (5 / 2)) - 1 * s' = -(5 / 2) - s' by ring, show (-(1 * (5 / 2)) : ℝ) = -(5 / 2) by norm_num]
  · have := Dodge.wide_r V.hs'
    rwa [show -(-1 * (5 / 2)) - -1 * s' = 5 / 2 + s' by ring, show (-(-1 * (5 / 2)) : ℝ) = 5 / 2 by norm_num]

theorem near (V : View ε s s' z z' f f' Q) : Near (ε * (5 / 2) + ε * s) (ε * (5 / 2)) := by
  unfold Near
  rw [add_sub_cancel_left, V.abs_side, abs_lt]
  constructor <;> linarith [V.hs.ok.1, V.hs.le]

theorem near' (V : View ε s s' z z' f f' Q) (h0 : s' ≤ 0) : Near (-(ε * (5 / 2)) - ε * s') (-(ε * (5 / 2))) := by
  unfold Near
  rw [sub_sub_cancel_left, abs_neg, V.abs_side, abs_lt]
  constructor <;> linarith [V.hs'.1]

/-- The other leader, or a follower. -/
theorem cases (V : View ε s s' z z' f f' Q) {q : (ℝ × ℝ) × Fin 2} (hq : q ∈ Q) :
    q = ((-(ε * (5 / 2)) - ε * s', z' - z), 1) ∨ (Inner 6 q.1.1 ∧ OnCol 6 q.1.1 ∧
      ((q.1.2 = 0 - z ∧ q.2 = 1) ∨ ((q.1.2 = 0 - z ∨ q.1.2 = -(3 / 2) - z) ∧ q.2 = 0))) := by
  have on : ∀ {v : ℝ}, (v = 3 / 2 ∨ v = -(3 / 2) ∨ v = 1 / 2 ∨ v = -(1 / 2)) → OnCol 6 v := by
    rintro v (rfl | rfl | rfl | rfl)
    · exact ⟨4, by norm_num, by rw [half_six]; norm_num⟩
    · exact ⟨1, by norm_num, by rw [half_six]; norm_num⟩
    · exact ⟨3, by norm_num, by rw [half_six]; norm_num⟩
    · exact ⟨2, by norm_num, by rw [half_six]; norm_num⟩
  have h := V.side
  have rg : ∀ {g : ℝ}, Rung g → g - z = 0 - z ∨ g - z = -(3 / 2) - z := fun hg => by
    rcases hg with rfl | rfl
    · exact .inl rfl
    · exact .inr rfl
  rcases (V.mem q).1 hq with rfl | rfl | rfl | rfl | rfl
  · exact .inl rfl
  · exact .inr ⟨V.inner3.1, on (by rcases h with rfl | rfl <;> norm_num), .inl ⟨rfl, rfl⟩⟩
  · exact .inr ⟨V.inner1.1, on (by rcases h with rfl | rfl <;> norm_num), .inr ⟨rg V.hf, rfl⟩⟩
  · exact .inr ⟨V.inner3.2, on (by rcases h with rfl | rfl <;> norm_num), .inl ⟨rfl, rfl⟩⟩
  · exact .inr ⟨V.inner1.2, on (by rcases h with rfl | rfl <;> norm_num), .inr ⟨rg V.hf', rfl⟩⟩

theorem mem' (V : View ε s s' z z' f f' Q) : (((-(ε * (5 / 2)) - ε * s', z' - z), 1) : (ℝ × ℝ) × Fin 2) ∈ Q :=
  (V.mem _).2 (.inl rfl)
theorem mem3 (V : View ε s s' z z' f f' Q) : (((ε * (3 / 2), 0 - z), 1) : (ℝ × ℝ) × Fin 2) ∈ Q :=
  (V.mem _).2 (.inr (.inl rfl))
theorem mem1 (V : View ε s s' z z' f f' Q) : (((ε * (1 / 2), f - z), 0) : (ℝ × ℝ) × Fin 2) ∈ Q :=
  (V.mem _).2 (.inr (.inr (.inl rfl)))
theorem mem3' (V : View ε s s' z z' f f' Q) : (((-(ε * (3 / 2)), 0 - z), 1) : (ℝ × ℝ) × Fin 2) ∈ Q :=
  (V.mem _).2 (.inr (.inr (.inr (.inl rfl))))

/-- A follower of the view, by its height and colour. -/
theorem foll (V : View ε s s' z z' f f' Q) {q : (ℝ × ℝ) × Fin 2} (hq : q ∈ Q) (hf : Inner 6 q.1.1) :
    OnCol 6 q.1.1 ∧ ((q.1.2 = 0 - z ∧ q.2 = 1) ∨ ((q.1.2 = 0 - z ∨ q.1.2 = -(3 / 2) - z) ∧ q.2 = 0)) := by
  rcases V.cases hq with rfl | ⟨-, h⟩
  · exact absurd V.wide' (hf _ V.hb')
  · exact h

/-- A leader of the view is the other leader. -/
theorem lead (V : View ε s s' z z' f f' Q) {q : (ℝ × ℝ) × Fin 2} (hq : q ∈ Q) {b : ℝ} (hb : Base 6 b)
    (hw : Wide q.1.1 b) : q = ((-(ε * (5 / 2)) - ε * s', z' - z), 1) ∧ b = -(ε * (5 / 2)) := by
  rcases V.cases hq with rfl | ⟨h, -⟩
  · exact ⟨rfl, wide_unique (by norm_num) hb V.hb' hw V.wide'⟩
  · exact absurd hw (h b hb)

theorem tidy (V : View ε s s' z z' f f' Q) (h0 : s' ≤ 0) : tidy 6 Q = Q := by
  refine tidy_eq fun q hq b hb hw => ?_
  obtain ⟨rfl, rfl⟩ := V.lead hq hb hw
  exact V.near' h0

/-- A leader that is far outside is read on its base column. -/
theorem tidy_out (V : View ε s s' z z' f f' Q) (h0 : 1 / 3 ≤ s') : View ε s 0 z z' f f' (Three.tidy 6 Q) := by
  refine ⟨V.side, V.hs, in_zero.ok, V.hf, V.hf', fun q => ?_⟩
  have far : ∀ h : ℝ, snap 6 (-(ε * (5 / 2)) - ε * s', h) = (-(ε * (5 / 2)) - ε * 0, h) := fun h => by
    unfold snap
    rw [home_of_wide (by norm_num) V.hb' V.wide', mul_zero, sub_zero]
    refine ite_eq_left ⟨V.wide', fun hn => ?_⟩
    unfold Near at hn
    simp only [sub_sub_cancel_left] at hn
    rw [abs_neg, V.abs_side, abs_of_nonneg (by linarith)] at hn
    linarith
  have stay : ∀ {u h : ℝ}, Inner 6 u → snap 6 (u, h) = (u, h) := fun hu => by
    unfold snap
    exact ite_eq_right fun ⟨h1, h3⟩ => hu _ (home_base h3) h1
  have im : ∀ {p : ℝ × ℝ} {c : Fin 2}, Prod.map (snap 6) id (p, c) = (snap 6 p, c) := rfl
  unfold Three.tidy
  rw [Finset.mem_image]
  constructor
  · rintro ⟨q', hq', rfl⟩
    rcases (V.mem q').1 hq' with rfl | rfl | rfl | rfl | rfl
    · exact .inl (by rw [im, far])
    · exact .inr (.inl (by rw [im, stay V.inner3.1]))
    · exact .inr (.inr (.inl (by rw [im, stay V.inner1.1])))
    · exact .inr (.inr (.inr (.inl (by rw [im, stay V.inner3.2]))))
    · exact .inr (.inr (.inr (.inr (by rw [im, stay V.inner1.2]))))
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨_, (V.mem _).2 (.inl rfl), by rw [im, far]⟩
    · exact ⟨_, (V.mem _).2 (.inr (.inl rfl)), by rw [im, stay V.inner3.1]⟩
    · exact ⟨_, (V.mem _).2 (.inr (.inr (.inl rfl))), by rw [im, stay V.inner1.1]⟩
    · exact ⟨_, (V.mem _).2 (.inr (.inr (.inr (.inl rfl)))), by rw [im, stay V.inner3.2]⟩
    · exact ⟨_, (V.mem _).2 (.inr (.inr (.inr (.inr rfl)))), by rw [im, stay V.inner1.2]⟩

theorem inner_foll (V : View ε s s' z z' f f' Q) (h0 : s' ≤ 0) {q : (ℝ × ℝ) × Fin 2} (hq : q ∈ Q)
    (hf : Foll 6 q.1.1) : Inner 6 q.1.1 := by
  rcases V.cases hq with rfl | ⟨h, -⟩
  · exact absurd (V.near' h0) (hf _ V.hb')
  · exact h

theorem no_live (V : View ε s s' z z' f f' Q) (h0 : s' ≤ 0) (Ξ : ℝ) :
    ¬ Two.Live 6 Finset.univ Q (ε * (5 / 2)) (ε * (5 / 2) + ε * s, 0) Ξ := by
  rintro ⟨q, hq, k, hS, -⟩
  have hc := (V.foll hq (V.inner_foll h0 hq hS.2.2.2.2.1)).1
  rw [← sub_self z] at hS
  exact V.hs.quiet V.side V.mem3 hc hS

theorem no_other (V : View ε s s' z z' f f' Q) (hm : Mute s' z') (Ξ : ℝ) :
    ¬ OtherLive 6 Finset.univ Q (ε * (5 / 2)) Ξ := by
  rintro ⟨b, hb, -, l, hl, hn, q, hq, k, hS, -⟩
  obtain ⟨rfl, rfl⟩ := V.lead hl hb (wide_of_near hn)
  have hc := (V.foll hq (V.inner_foll hm.le hq hS.2.2.2.2.1)).1
  have hS : Signals 6 Finset.univ Q (-(ε * (5 / 2))) (-(ε * (5 / 2)) - ε * s', z' - z) Ξ q.1 k := hS
  rw [show -(ε * (5 / 2)) - ε * s' = -ε * (5 / 2) + -ε * s' by ring, show -(ε * (5 / 2)) = -ε * (5 / 2) by ring] at hS
  refine hm.quiet (z := z) (ε := -ε) (by rcases V.side with rfl | rfl <;> norm_num) ?_ hc hS
  rw [show -ε * (3 / 2) = -(ε * (3 / 2)) by ring]; exact V.mem3'

theorem not_out (V : View ε s s' z z' f f' Q) : ¬ Outside (ε * (5 / 2)) (ε * (5 / 2) + ε * s) := by
  unfold Outside
  rw [ite_eq_right V.sgn.2, V.sgn.1, add_sub_cancel_left, ← mul_assoc, V.sq_side, one_mul]
  exact not_lt.2 V.hs.le

/-- The other leader is outside just if `s'` is positive. -/
theorem breaks_iff (V : View ε s s' z z' f f' Q) : Breaks 6 Q (ε * (5 / 2)) (ε * (5 / 2) + ε * s) ↔ 0 < s' := by
  have key : Outside (-(ε * (5 / 2))) (-(ε * (5 / 2)) - ε * s') ↔ 0 < s' := by
    unfold Outside
    rw [ite_eq_right (neg_ne_zero.2 V.sgn.2), V.sgn', sub_sub_cancel_left,
      show -ε * -(ε * s') = ε * ε * s' by ring, V.sq_side, one_mul]
  constructor
  · rintro (h | ⟨l, hl, b, hb, -, hw, ho⟩)
    · exact absurd h V.not_out
    · obtain ⟨rfl, rfl⟩ := V.lead hl hb hw
      exact key.1 ho
  · exact fun h => .inr ⟨_, V.mem', _, V.hb', V.ne, V.wide', key.2 h⟩

theorem no_reading (V : View ε s s' z z' f f' Q) (Ξ : ℝ) : ¬ Reading 6 Finset.univ Q Ξ := by
  rintro ⟨⟨⟨-, h, -⟩, -⟩, -⟩
  have h3 := (h _ V.mem3 V.inner3.1.foll).1
  have h1 := (h _ V.mem1 V.inner1.1.foll).1
  unfold off row at h3 h1
  simp only [rk1', rk0] at h3 h1
  push_cast at h3 h1
  exact rung_reading V.hf h3 h1

theorem good (V : View ε s s' z z' f f' Q) {q : (ℝ × ℝ) × Fin 2} (hq : q ∈ Q) (hf : Inner 6 q.1.1) :
    Good Finset.univ (0 - z) q := by
  rcases (V.foll hq hf).2 with ⟨e, -⟩ | ⟨e | e, c⟩
  · exact .inl e
  · exact .inl e
  · refine .inr ?_
    unfold Right row
    rw [e, c, rk0]; push_cast; ring

theorem not_right (_ : View ε s s' z z' f f' Q) :
    ¬ Right Finset.univ (0 - z) (((ε * (3 / 2), 0 - z), 1) : (ℝ × ℝ) × Fin 2) := by
  intro h
  unfold Right row at h
  simp only [rk1'] at h
  push_cast at h; linarith

theorem servable (V : View ε s s' z z' f f' Q) (h0 : s' ≤ 0) : Servable 6 Finset.univ Q (0 - z) :=
  ⟨fun _ hq hf => V.good hq (V.inner_foll h0 hq hf), _, V.mem3, V.inner3.1.foll, V.not_right⟩

theorem serve_at (V : View ε s s' z z' f f' Q) {Ξ : ℝ} (h : Servable 6 Finset.univ Q Ξ) : Ξ = 0 - z := by
  have h3 := h.1 _ V.mem3 V.inner3.1.foll
  have h1 := h.1 _ V.mem1 V.inner1.1.foll
  unfold Good Right row at h3 h1
  simp only [rk1', rk0] at h3 h1
  push_cast at h3 h1
  have hf := V.hf
  rcases h3 with e | e
  · exact e.symm
  · exfalso
    rcases hf with rfl | rfl <;> rcases h1 with e' | e' <;> linarith

/-- **What a leader does when nobody is outside**: the service, or home on the base column, or a break. -/
theorem step (V : View ε s s' z z' f f' Q) (hm : Mute s' z')
    (hg : GridStep 1 6 Finset.univ Q (ε * (5 / 2) + ε * s) t) :
    Sel (Ready 6 Finset.univ Q (ε * (5 / 2)) (ε * (5 / 2) + ε * s) (0 - z))
      (SignalStep 1 6 Finset.univ Q (ε * (5 / 2)) (ε * (5 / 2) + ε * s) (0 - z) t)
      (Sel (ε * (5 / 2) + ε * s = ε * (5 / 2)) (t = (ε * (5 / 2), 0 - z))
        (BreakMove 1 6 2 Q (ε * (5 / 2)) (ε * (5 / 2) + ε * s) t)) := by
  have hw := wide_of_near V.near
  rcases hg with ⟨h, -⟩ | ⟨-, b, hb, hw', h⟩
  · exact absurd hw (h _ V.hb)
  obtain rfl := wide_unique (by norm_num) hb V.hb hw' hw
  unfold LeaderStep at h
  rw [V.tidy hm.le, card_two] at h
  rcases h with ⟨⟨Ξ, h⟩, -⟩ | ⟨-, ⟨h, -⟩ | ⟨-, ⟨⟨Ξ, h⟩, -⟩ | ⟨-, ⟨⟨Ξ, h, -⟩, -⟩ | ⟨-, ⟨-, Ξ, hS, h⟩ | ⟨h, -⟩⟩⟩⟩⟩
  · exact absurd h (V.no_live hm.le Ξ)
  · exact absurd (V.breaks_iff.1 h) (not_lt.2 hm.le)
  · exact absurd h (V.no_other hm Ξ)
  · exact absurd h (V.no_reading Ξ)
  · obtain rfl := V.serve_at hS
    exact h
  · exact absurd ⟨fun ⟨Ξ, h⟩ => V.no_reading Ξ h, _, V.servable hm.le⟩ h

/-- **What a leader does when the other one is far outside**: a break. -/
theorem step_out (V : View ε s s' z z' f f' Q) (h0 : 1 / 3 ≤ s')
    (hg : GridStep 1 6 Finset.univ Q (ε * (5 / 2) + ε * s) t) :
    BreakMove 1 6 2 Q (ε * (5 / 2)) (ε * (5 / 2) + ε * s) t := by
  have hw := wide_of_near V.near
  rcases hg with ⟨h, -⟩ | ⟨-, b, hb, hw', h⟩
  · exact absurd hw (h _ V.hb)
  obtain rfl := wide_unique (by norm_num) hb V.hb hw' hw
  unfold LeaderStep at h
  rw [card_two] at h
  rcases h with ⟨⟨Ξ, h⟩, -⟩ | ⟨-, ⟨-, h⟩ | ⟨h, -⟩⟩
  · exact absurd h ((V.tidy_out h0).no_live le_rfl Ξ)
  · exact h
  · exact absurd (V.breaks_iff.2 (by linarith)) h

/-- The break from inside: up to the height `3`, then out. -/
theorem breaks (V : View ε s s' z z' f f' Q) (h0 : s' ≤ 0 ∨ 1 / 3 ≤ s')
    (h : BreakMove 1 6 2 Q (ε * (5 / 2)) (ε * (5 / 2) + ε * s) t) :
    ((ε * (5 / 2) + ε * s ≠ ε * (5 / 2) ∧ z < 3) ∧ t = (ε * (5 / 2) + ε * s, 3 - z)) ∨
      (¬ (ε * (5 / 2) + ε * s ≠ ε * (5 / 2) ∧ z < 3) ∧ t = (ε * (5 / 2) + ε * (2 / 5), 0)) := by
  obtain ⟨v, hv, h⟩ := h
  have ev : v = 0 - z := by
    obtain ⟨s₁, h1, W⟩ : ∃ s₁, s₁ ≤ 0 ∧ View ε s s₁ z z' f f' (Three.tidy 6 Q) := by
      rcases h0 with h0 | h0
      · exact ⟨s', h0, by rw [V.tidy h0]; exact V⟩
      · exact ⟨0, le_rfl, V.tidy_out h0⟩
    obtain ⟨⟨q, hq, hf, e⟩, hv⟩ := hv
    have h3 := hv _ W.mem3 W.inner3.1.foll
    simp only at h3
    rcases (W.foll hq (W.inner_foll h1 hq hf)).2 with ⟨e', -⟩ | ⟨e' | e', -⟩ <;> linarith
  subst ev
  have eo : outward 1 (ε * (5 / 2)) (ε * (5 / 2) + ε * s) = ε := by
    unfold outward; rw [ite_eq_right V.sgn.2, V.sgn.1]
  have e3 : (0 - z + ((2 : ℕ) : ℝ) + 1) = 3 - z := by push_cast; ring
  unfold BreakAt at h
  rw [eo, e3, sub_pos] at h
  rcases h with ⟨-, h⟩ | ⟨h, -⟩
  · exact h
  · exact absurd V.not_out h

end View

/-- The steps of a leader at `s`, `z`, when the other one is at `s'`, `z'`: to `r` outside, height `h`. -/
inductive Goes (s z s' z' : ℝ) : ℝ → ℝ → Prop
  | flee : s < 0 → z < 3 → 1 / 3 ≤ s' → Goes s z s' z' s 3
  | climb : s < 0 → z < 3 → 0 < z' → Mute s' z' → Goes s z s' z' s 3
  | drop : s = 0 → 0 < z → Mute s' z' → Goes s z s' z' 0 0
  | signal : s = 0 → z = 0 → s' < 0 → z' ≤ 0 → s' ^ 2 + z' ^ 2 ≤ (1 / 3) ^ 2 → Mute s' z' →
      Goes s z s' z' (-(√3 / 6)) (-(1 / 6))
  | leave : s < 0 → z = 3 → Mute s' z' → Goes s z s' z' (2 / 5) 3

theorem Goes.ok {z z' r h : ℝ} (hs : Mute s z) (g : Goes s z s' z' r h) : Ok r := by
  cases g
  · exact hs.ok
  · exact hs.ok
  · exact in_zero.ok
  · exact ⟨by linarith [three_lt], by linarith [three_pos]⟩
  · exact out_ok

theorem View.goes {ε z z' f f' r h : ℝ} {Q : GridView 2} {t : ℝ × ℝ} (V : View ε s s' z z' f f' Q)
    (g : Goes s z s' z' r h) (hg : GridStep 1 6 Finset.univ Q (ε * (5 / 2) + ε * s) t) :
    t = (ε * (5 / 2) + ε * r, h - z) := by
  have hε : ε ≠ 0 := by rcases V.side with rfl | rfl <;> norm_num
  have off_ : s < 0 → ε * (5 / 2) + ε * s ≠ ε * (5 / 2) := fun h0 e =>
    mul_ne_zero hε h0.ne (by linarith)
  have high : 0 < z → ¬ Ready 6 Finset.univ Q (ε * (5 / 2)) (ε * (5 / 2) + ε * s) (0 - z) := fun h0 hR => by
    have : (0 : ℝ) ≤ 0 - z := hR.1.2.1
    linarith
  cases g with
  | flee h1 h2 h3 =>
    rcases V.breaks (.inr h3) (V.step_out h3 hg) with ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · exact absurd ⟨off_ h1, h2⟩ h
  | climb h1 h2 h3 h4 =>
    rcases V.step h4 hg with ⟨hR, -⟩ | ⟨-, ⟨e, -⟩ | ⟨-, h⟩⟩
    · exfalso
      have : z' - z ≤ 0 - z := (hR.2 _ V.hb' V.ne _ V.mem' V.wide').2.1
      linarith
    · exact absurd e (off_ h1)
    · rcases V.breaks (.inl h4.le) h with ⟨-, h⟩ | ⟨h, -⟩
      · exact h
      · exact absurd ⟨off_ h1, h2⟩ h
  | drop h1 h2 h4 =>
    have h := V.step h4 hg
    subst h1
    rcases h with ⟨hR, -⟩ | ⟨-, ⟨-, h⟩ | ⟨h, -⟩⟩
    · exact absurd hR (high h2)
    · rw [h, mul_zero, add_zero]
    · exact absurd (by rw [mul_zero, add_zero]) h
  | leave h1 h2 h4 =>
    rcases V.step h4 hg with ⟨hR, -⟩ | ⟨-, ⟨e, -⟩ | ⟨-, h⟩⟩
    · exact absurd hR (high (by linarith))
    · exact absurd e (off_ h1)
    · rcases V.breaks (.inl h4.le) h with ⟨h, -⟩ | ⟨-, h⟩
      · exact absurd h.2 (by linarith)
      · rw [h, h2, sub_self]
  | signal h1 h2 h3 h4 h5 h6 =>
    have h := V.step h6 hg
    subst h1 h2
    rw [mul_zero, add_zero] at h
    have hT := V.tidy h6.le
    have hR : Ready 6 Finset.univ Q (ε * (5 / 2)) (ε * (5 / 2)) (0 - 0) := by
      refine ⟨⟨fun q hq hf _ => ?_, by norm_num, by norm_num, fun _ => by norm_num⟩, fun b hb hb1 l hl hw => ?_⟩
      · rw [hT] at hq; exact V.good hq (V.inner_foll h6.le hq hf)
      · obtain ⟨rfl, rfl⟩ := V.lead hl hb hw
        refine ⟨fun q hq hf _ => ?_, ?_, ?_, fun e => ?_⟩
        · rw [hT] at hq; exact V.good hq (V.inner_foll h6.le hq hf)
        · show z' - 0 ≤ 0 - 0
          linarith
        · show |-(ε * (5 / 2)) - ε * s' - -(ε * (5 / 2))| ^ 2 + (z' - 0 - (0 - 0)) ^ 2 ≤ _
          have e1 : (-(ε * (5 / 2)) - ε * s' - -(ε * (5 / 2))) = -(ε * s') := by ring
          have e2 : (z' - 0 - (0 - 0)) ^ 2 = z' ^ 2 := by ring
          rw [e1, abs_neg, V.abs_side, e2, sq_abs]; exact h5
        · exfalso
          have e : -(ε * (5 / 2)) - ε * s' = -(ε * (5 / 2)) := e
          exact mul_ne_zero hε h3.ne (by linarith)
    rcases h with ⟨-, h⟩ | ⟨h, -⟩
    swap
    · exact absurd hR h
    have hd : Todo 6 Finset.univ (ε * (5 / 2)) (0 - 0) (((ε * (3 / 2), 0 - 0), 1) : (ℝ × ℝ) × Fin 2) :=
      ⟨V.inner3.1.foll, by unfold Own; nlinarith [V.sq_side], V.not_right⟩
    rcases h with ⟨-, ⟨-, q, hq, ⟨hf, ho, hr⟩, hB, rfl⟩ | ⟨h, -⟩⟩ | ⟨h, -⟩
    · have eq : q = ((ε * (3 / 2), 0 - 0), 1) := by
        have hB := hB _ V.mem3 hd
        unfold Own at ho
        unfold Before at hB
        rcases (V.mem q).1 hq with rfl | rfl | rfl | rfl | rfl
        · exact absurd (V.near' h6.le) (hf _ V.hb')
        · rfl
        · exfalso
          simp only at hB
          rw [show ε * (1 / 2) - ε * (5 / 2) = ε * -2 by ring, show ε * (3 / 2) - ε * (5 / 2) = ε * -1 by ring,
            V.abs_side, V.abs_side] at hB
          norm_num at hB
        · exfalso; simp only at ho; nlinarith [V.sq_side]
        · exfalso; simp only at ho; nlinarith [V.sq_side]
      subst eq
      have hσ : -ε = 1 ∨ -ε = -1 := by rcases V.side with rfl | rfl <;> norm_num
      have h := sig_eval 6 2 (ε * (5 / 2)) (0 - 0) (i := 1) 2 le_rfl hσ
      have e : theta 6 2 1 2 = Real.pi / 6 := by unfold theta; push_cast; ring
      rw [e, Real.cos_pi_div_six, Real.sin_pi_div_six] at h
      unfold sigOf
      rw [card_two]
      simp only [rk1']
      rw [show ε * (3 / 2) = ε * (5 / 2) + -ε * ((1 : ℕ) : ℝ) by push_cast; ring, h]
      refine Prod.ext ?_ ?_
      · show _ + -ε * (√3 / 2 / 3) = _ + ε * -(√3 / 6); ring
      · show (0 - 0 - 1 / 2 / 3 : ℝ) = -(1 / 6) - 0; norm_num
    · exact absurd ⟨_, V.mem3, hd⟩ h
    · exact absurd ⟨rfl, by norm_num⟩ h

/-! ## The world and the destinations in the plane -/

/-- The heights: the followers `0`, `1` and `4` stay at `0`, the leaders are at `a` and `b`, the follower `5` at `e`. -/
def hy (a b e : ℝ) : Fin 6 → ℝ := ![0, 0, a, b, 0, e]

/-- The start: leader `2` is outside its base, at the height of the followers; leader `3` is inside and lower. -/
def world : ColouredWorld := ⟨6, 2, col6, cexPos (spotX (2 / 5) (-arc)) (hy 0 (-(1 / 2)) 0)⟩

theorem world_wf : world.WellFormed :=
  ⟨by decide, cexPos_inj (spotX_mono out_ok arc_ok), by
    show ∀ i : Fin 6, ∃ j, j ≠ i ∧ col6 j = col6 i
    decide⟩

/-- The world, with its conditions. -/
def wd : SepWorld := ⟨world, world_wf⟩

/-- The event runs of the fourth revision on this world. -/
abbrev Run := SepERun (axesAt (1 / 8)) program wd.1 wd.junk

/-- The algorithm of these runs. -/
abbrev alg := progAlg (axesAt (1 / 8)) program 6 2 wd.junk

/-- The paths of these runs. -/
abbrev ways := colouredPaths (axesAt (1 / 8)) 6 2

/-- What robot `i` sees, and a rule for its destination, for robots with distinct abscissae. -/
theorem dest_spec (hs : Ok s) (hs' : Ok s') (y : Fin 6 → ℝ) (i : Fin 6) :
    Two.ViewOf (cexPos (spotX s s') y) col6 i (sees (spotX s s') y i) ∧
      Step 1 (cexPos (spotX s s') y i) (sees (spotX s s') y i)
        (worldDest 1 (cexPos (spotX s s') y i) (sees (spotX s s') y i)) := by
  have hinj : Function.Injective (cexPos (spotX s s') y) := cexPos_inj (spotX_mono hs hs')
  exact ⟨Two.viewOf hinj wd.2.2.2 i, worldDest_spec (.inl rfl) (scene_of_world wd.2 hinj i)⟩

/-- The destination of robot `i`, if the robots are not level and every grid step of its view goes to the folded point
of `(r, h)`. -/
theorem dest_of (hs : Ok s) (hs' : Ok s') (h0 : s' ≤ 0) (y : Fin 6 → ℝ) (hy : ∃ a b, y a ≠ y b) (i : Fin 6)
    {r h : ℝ} (hc : FCol 6 (cellOf i) (fold 6 r))
    (H : ∀ Q t, Sight (fun j => (foldX s s' j, y j - y i)) col6 i Q →
      GridStep 1 6 Finset.univ Q (foldX s s' i) t → t = (fold 6 r, h - y i)) :
    worldDest 1 (cexPos (spotX s s') y i) (sees (spotX s s') y i) = pt r h := by
  obtain ⟨hv, hD⟩ := dest_spec hs hs' y i
  generalize worldDest 1 (cexPos (spotX s s') y i) (sees (spotX s s') y i) = D at hD
  have hF := frame_at hs hs' y
  have hbr : ¬ Broken 6 1 0 (Finset.univ.image (cexPos (spotX s s') y)) := by
    intro hB
    have h1 := (hB _ (Finset.mem_image_of_mem _ (Finset.mem_univ 3)) (5 / 2) ((base_six _).2 (.inl rfl)) (by
      rw [sub_zero, div_one]
      show Wide (fold 6 (pt (1 / 2 + s') (y 3) 0)) _
      rw [pt_zero, fold_r hs']; exact Dodge.wide_r hs')).1
    rw [sub_zero, div_one] at h1
    change |fold 6 (pt (1 / 2 + s') (y 3) 0) - _| = _ at h1
    rw [pt_zero, fold_r hs', add_sub_cancel_left, abs_of_nonpos h0] at h1
    linarith [hs'.1]
  have hun : ¬ Two.Uneven 6 (cexPos (spotX s s') y) := fun hu => by
    obtain ⟨a, b, hab⟩ := hy
    have := hu.1 a b
    simp only [cexPos, pt_one] at this
    exact hab this
  obtain ⟨Q, t, hQ, hg, e, hcD⟩ := step_units (w := wd) (α := 1) (c := 0) (e := cellOf) (i := i) (by decide)
    two_colours (framed_of_vert (by decide) hF fun _ => rfl) (cell_pos hs hs' y) hv (.inl rfl) hun hbr hD
  have ex := shape_at hs hs' y
  have hQ' : Sight (fun j => (foldX s s' j, y j - y i)) col6 i Q := by
    have : lower (shape 6 1 0 (cexPos (spotX s s') y) i).2 (shape 6 1 0 (cexPos (spotX s s') y)) =
        fun j => (foldX s s' j, y j - y i) := by
      funext j; unfold lower; rw [ex, ex]
    rw [← this]; exact hQ
  have hg' : GridStep 1 6 Finset.univ Q (foldX s s' i) t := by
    have e1 : (shape 6 1 0 (cexPos (spotX s s') y) i).1 = foldX s s' i := by rw [ex]
    have hg : GridStep (m := 2) 1 6 (palette col6) Q (shape 6 1 0 (cexPos (spotX s s') y) i).1 t := hg
    rw [pal6, e1] at hg; exact hg
  rw [H Q t hQ' hg'] at e
  have e0 : fold 6 ((D 0 - 0) / 1) = fold 6 r := congrArg Prod.fst e
  have e1 : (D 1 - pt (spotX s s' i) (y i) 1) / 1 = h - y i := congrArg Prod.snd e
  rw [sub_zero, div_one] at e0
  rw [pt_one, div_one] at e1
  have hcD' : FCol 6 (cellOf i) (fold 6 (D 0)) := by rw [e0]; exact hc
  refine eq_pt ?_ (by linarith)
  rw [← unfold_fold (by norm_num) (cellOf i).isLt hcD', e0, unfold_fold (by norm_num) (cellOf i).isLt hc]

variable {a b e : ℝ}

theorem view_2 (hs : Mute s a) (hs' : Ok s') (he : Rung e) {Q : GridView 2}
    (hQ : Sight (fun j => (foldX s s' j, hy a b e j - a)) col6 2 Q) : View (-1) s s' a b 0 e Q := by
  have e0 : (((foldX s s' 0, hy a b e 0 - a), col6 0) : (ℝ × ℝ) × Fin 2) = ((-1 * (1 / 2), 0 - a), 0) :=
    Prod.ext (Prod.ext (by show -(1 / 2 : ℝ) = _; norm_num) rfl) rfl
  have e1 : (((foldX s s' 1, hy a b e 1 - a), col6 1) : (ℝ × ℝ) × Fin 2) = ((-1 * (3 / 2), 0 - a), 1) :=
    Prod.ext (Prod.ext (by show -(3 / 2 : ℝ) = _; norm_num) rfl) rfl
  have e3 : (((foldX s s' 3, hy a b e 3 - a), col6 3) : (ℝ × ℝ) × Fin 2) =
      ((-(-1 * (5 / 2)) - -1 * s', b - a), 1) :=
    Prod.ext (Prod.ext (by show 5 / 2 + s' = _; ring) rfl) rfl
  have e4 : (((foldX s s' 4, hy a b e 4 - a), col6 4) : (ℝ × ℝ) × Fin 2) = ((-(-1 * (3 / 2)), 0 - a), 1) :=
    Prod.ext (Prod.ext (by show (3 / 2 : ℝ) = _; norm_num) rfl) rfl
  have e5 : (((foldX s s' 5, hy a b e 5 - a), col6 5) : (ℝ × ℝ) × Fin 2) = ((-(-1 * (1 / 2)), e - a), 0) :=
    Prod.ext (Prod.ext (by show (1 / 2 : ℝ) = _; norm_num) rfl) rfl
  refine ⟨.inr rfl, hs, hs', .inl rfl, he, fun q => (hQ q).trans ⟨?_, ?_⟩⟩
  · rintro ⟨j, hj, rfl⟩
    fin_cases j
    · exact .inr (.inr (.inl e0))
    · exact .inr (.inl e1)
    · exact absurd rfl hj
    · exact .inl e3
    · exact .inr (.inr (.inr (.inl e4)))
    · exact .inr (.inr (.inr (.inr e5)))
  · rintro (h | h | h | h | h)
    · exact ⟨3, by decide, h.trans e3.symm⟩
    · exact ⟨1, by decide, h.trans e1.symm⟩
    · exact ⟨0, by decide, h.trans e0.symm⟩
    · exact ⟨4, by decide, h.trans e4.symm⟩
    · exact ⟨5, by decide, h.trans e5.symm⟩

theorem view_3 (hs : Ok s) (hs' : Mute s' b) (he : Rung e) {Q : GridView 2}
    (hQ : Sight (fun j => (foldX s s' j, hy a b e j - b)) col6 3 Q) : View 1 s' s b a e 0 Q := by
  have e0 : (((foldX s s' 0, hy a b e 0 - b), col6 0) : (ℝ × ℝ) × Fin 2) = ((-(1 * (1 / 2)), 0 - b), 0) :=
    Prod.ext (Prod.ext (by show -(1 / 2 : ℝ) = _; norm_num) rfl) rfl
  have e1 : (((foldX s s' 1, hy a b e 1 - b), col6 1) : (ℝ × ℝ) × Fin 2) = ((-(1 * (3 / 2)), 0 - b), 1) :=
    Prod.ext (Prod.ext (by show -(3 / 2 : ℝ) = _; norm_num) rfl) rfl
  have e2 : (((foldX s s' 2, hy a b e 2 - b), col6 2) : (ℝ × ℝ) × Fin 2) =
      ((-(1 * (5 / 2)) - 1 * s, a - b), 1) :=
    Prod.ext (Prod.ext (by show -(5 / 2) - s = _; ring) rfl) rfl
  have e4 : (((foldX s s' 4, hy a b e 4 - b), col6 4) : (ℝ × ℝ) × Fin 2) = ((1 * (3 / 2), 0 - b), 1) :=
    Prod.ext (Prod.ext (by show (3 / 2 : ℝ) = _; norm_num) rfl) rfl
  have e5 : (((foldX s s' 5, hy a b e 5 - b), col6 5) : (ℝ × ℝ) × Fin 2) = ((1 * (1 / 2), e - b), 0) :=
    Prod.ext (Prod.ext (by show (1 / 2 : ℝ) = _; norm_num) rfl) rfl
  refine ⟨.inl rfl, hs', hs, he, .inl rfl, fun q => (hQ q).trans ⟨?_, ?_⟩⟩
  · rintro ⟨j, hj, rfl⟩
    fin_cases j
    · exact .inr (.inr (.inr (.inr e0)))
    · exact .inr (.inr (.inr (.inl e1)))
    · exact .inl e2
    · exact absurd rfl hj
    · exact .inr (.inl e4)
    · exact .inr (.inr (.inl e5))
  · rintro (h | h | h | h | h)
    · exact ⟨2, by decide, h.trans e2.symm⟩
    · exact ⟨4, by decide, h.trans e4.symm⟩
    · exact ⟨5, by decide, h.trans e5.symm⟩
    · exact ⟨1, by decide, h.trans e1.symm⟩
    · exact ⟨0, by decide, h.trans e0.symm⟩

/-- Leader `2` looks. -/
theorem dest_2 (hs : Mute s a) (hs' : Ok s') (h0 : s' ≤ 0) (he : Rung e) (hne : ∃ i j, hy a b e i ≠ hy a b e j)
    {r h : ℝ} (g : Goes s a s' b r h) :
    worldDest 1 (cexPos (spotX s s') (hy a b e) 2) (sees (spotX s s') (hy a b e) 2) = pt (-(1 / 2) - r) h := by
  refine dest_of hs.ok hs' h0 _ hne 2 ?_ fun Q t hQ hg => ?_
  · rw [fold_l (g.ok hs)]; exact cell_at (g.ok hs) hs' 2
  · have e : foldX s s' 2 = -1 * (5 / 2) + -1 * s := by show -(5 / 2) - s = _; ring
    rw [e] at hg
    rw [(view_2 hs hs' he hQ).goes g hg, fold_l (g.ok hs)]
    exact Prod.ext (by show -1 * (5 / 2) + -1 * r = -(5 / 2) - r; ring) rfl

/-- Leader `3` looks. -/
theorem dest_3 (hs : Ok s) (hs' : Mute s' b) (he : Rung e) (hne : ∃ i j, hy a b e i ≠ hy a b e j)
    {r h : ℝ} (g : Goes s' b s a r h) :
    worldDest 1 (cexPos (spotX s s') (hy a b e) 3) (sees (spotX s s') (hy a b e) 3) = pt (1 / 2 + r) h := by
  refine dest_of hs hs'.ok hs'.le _ hne 3 ?_ fun Q t hQ hg => ?_
  · rw [fold_r (g.ok hs')]; exact cell_at hs (g.ok hs') 3
  · have e : foldX s s' 3 = 1 * (5 / 2) + 1 * s' := by show 5 / 2 + s' = _; ring
    rw [e] at hg
    rw [(view_3 hs hs' he hQ).goes g hg, fold_r (g.ok hs')]
    exact Prod.ext (by show 1 * (5 / 2) + 1 * r = 5 / 2 + r; ring) rfl

/-- **A follower stays** while leader `2` is off its base column and no leader is far from its base. -/
theorem dest_foll (hs : In s) (h0 : s < 0) (hs' : In s') (hne : ∃ i j, hy a b e i ≠ hy a b e j) {i : Fin 6}
    (hi : IsFoll i) :
    worldDest 1 (cexPos (spotX s s') (hy a b e) i) (sees (spotX s s') (hy a b e) i) =
      cexPos (spotX s s') (hy a b e) i := by
  refine dest_of hs.ok hs'.ok hs'.2 _ hne i (by rw [fold_at hs.ok hs'.ok]; exact cell_at hs.ok hs'.ok i)
    fun Q t hQ hg => ?_
  rw [fold_at hs.ok hs'.ok, sub_self]
  have hu := foldX_foll hi s s'
  have hin : Inner 6 (foldX s s' i) := by rw [hu]; exact inner_of (baseX_foll hi).1
  -- a leader of the view is less than `1/6` off its base column
  have lead : ∀ q ∈ Q, ∀ b, Base 6 b → Wide q.1.1 b → |q.1.1 - b| < 1 / 6 := by
    intro q hq b hb hw
    obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
    simp only at hw ⊢
    by_cases hj : IsFoll j
    · rw [foldX_foll hj] at hw
      exact absurd hw (inner_of (baseX_foll hj).1 b hb)
    · rcases lead_cases hj with rfl | rfl
      · obtain rfl := wide_unique (by norm_num) hb ((base_six _).2 (.inr rfl)) hw (Dodge.wide_l hs.ok)
        show |-(5 / 2) - s - -(5 / 2)| < 1 / 6
        rw [sub_sub_cancel_left, abs_neg, abs_of_nonpos hs.2]; linarith [hs.1]
      · obtain rfl := wide_unique (by norm_num) hb ((base_six _).2 (.inl rfl)) hw (Dodge.wide_r hs'.ok)
        show |5 / 2 + s' - 5 / 2| < 1 / 6
        rw [add_sub_cancel_left, abs_of_nonpos hs'.2]; linarith [hs'.1]
  have hT : tidy 6 Q = Q := tidy_eq fun q hq b hb hw => (lead q hq b hb hw).trans (by norm_num)
  rcases hg with ⟨-, hg⟩ | ⟨h, -⟩
  swap
  · exact absurd hin h
  unfold FollowerStep at hg
  rw [hT] at hg
  rcases hg with ⟨⟨t', b, hb, l, hl, hn, Ξ, k, hS, -⟩, -⟩ | ⟨-, ⟨-, h⟩ | ⟨h, -⟩⟩
  · have h1 := signal_far hb (by show OnCol 6 (foldX s s' i); rw [hu]; exact (baseX_foll hi).2) hS
    exact absurd (lead l hl b hb (wide_of_near hn)) (not_lt.2 h1)
  · exact h
  · refine absurd ⟨-(5 / 2), (base_six _).2 (.inr rfl), _, hQ.mem (j := 2) (Ne.symm hi.1), Dodge.wide_l hs.ok, ?_⟩ h
    show -(5 / 2) - s ≠ -(5 / 2)
    linarith

/-! ## The two new destinations: the signal shown on the way, and the level row -/

/-- **Robot `5` obeys** the signal that leader `3` shows on its way up, while leader `2` is outside. -/
theorem dest_5 : worldDest 1 (cexPos (spotX (2 / 5) (-arc)) (hy 0 (-arc) 0) 5)
    (sees (spotX (2 / 5) (-arc)) (hy 0 (-arc) 0) 5) = pt (5 / 2) (-(3 / 2)) := by
  have ha := arc_gt
  have hf : fold 6 (5 / 2) = 1 / 2 := fold_at out_ok arc_ok 5
  refine dest_of out_ok arc_ok (by linarith) _ ⟨0, 3, fun e => ?_⟩ 5 ?_ fun Q t hQ hg => ?_
  · have e : (0 : ℝ) = -arc := e
    linarith
  · rw [hf]; exact cell_at out_ok arc_ok 5
  rw [hf]
  have eu : foldX (2 / 5) (-arc) 5 = 1 / 2 := rfl
  rw [eu] at hg
  have hb : Base 6 (5 / 2) := (base_six _).2 (.inl rfl)
  have i5 : IsFoll 5 := ⟨by decide, by decide⟩
  have hin : Inner 6 (1 / 2) := inner_of (by norm_num [abs_of_pos])
  -- the tidy view: leader `3`, or a leader on the other side, or a follower at the height `0`
  have mem : ∀ q ∈ tidy 6 Q, q = ((5 / 2 + -arc, -arc), 1) ∨ q.1.1 = -(5 / 2) ∨ (Inner 6 q.1.1 ∧ q.1.2 = 0) := by
    intro q hq
    obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hq
    obtain ⟨j, hj, rfl⟩ := (hQ q').1 hq'
    have keep : ∀ {u h : ℝ}, Inner 6 u → snap 6 (u, h) = (u, h) := fun hu => by
      unfold snap
      exact ite_eq_right fun ⟨h1, h3⟩ => hu _ (home_base h3) h1
    by_cases hl : IsFoll j
    · refine .inr (.inr ?_)
      have hi : Inner 6 (foldX (2 / 5) (-arc) j) := by rw [foldX_foll hl]; exact inner_of (baseX_foll hl).1
      show Inner 6 (snap 6 (foldX (2 / 5) (-arc) j, _)).1 ∧ (snap 6 (foldX (2 / 5) (-arc) j, _)).2 = 0
      rw [keep hi]
      refine ⟨hi, ?_⟩
      show hy 0 (-arc) 0 j - 0 = 0
      rw [sub_zero]
      fin_cases j <;> first | rfl | exact absurd rfl hl.1 | exact absurd rfl hl.2
    · rcases lead_cases hl with rfl | rfl
      · refine .inr (.inl ?_)
        show (snap 6 (-(5 / 2) - 2 / 5, _)).1 = _
        have hw := Dodge.wide_l out_ok
        unfold snap
        rw [home_of_wide (by norm_num) ((base_six _).2 (.inr rfl)) hw]
        refine congrArg Prod.fst (ite_eq_left ⟨hw, fun hn => ?_⟩)
        have := (abs_lt.1 hn).1
        simp only at this
        linarith
      · refine .inl ?_
        have hn : Near (5 / 2 + -arc) (5 / 2) := by
          unfold Near; rw [add_sub_cancel_left, abs_neg, abs_of_pos (by linarith)]; linarith [arc_lt]
        show (snap 6 (5 / 2 + -arc, -arc - 0), _) = _
        unfold snap
        rw [home_of_wide (by norm_num) hb (Dodge.wide_r arc_ok), ite_eq_right fun h => h.2 hn, sub_zero]
        rfl
  have m3 : (((5 / 2 + -arc, -arc), 1) : (ℝ × ℝ) × Fin 2) ∈ tidy 6 Q := by
    have h := Finset.mem_image_of_mem (Prod.map (snap 6) id) (hQ.mem (j := 3) (by decide))
    have hn : Near (5 / 2 + -arc) (5 / 2) := by
      unfold Near; rw [add_sub_cancel_left, abs_neg, abs_of_pos (by linarith)]; linarith [arc_lt]
    have e : Prod.map (snap 6) id (((foldX (2 / 5) (-arc) 3, hy 0 (-arc) 0 3 - hy 0 (-arc) 0 5), col6 3) :
        (ℝ × ℝ) × Fin 2) = ((5 / 2 + -arc, -arc), 1) := by
      show (snap 6 (5 / 2 + -arc, -arc - 0), _) = _
      unfold snap
      rw [home_of_wide (by norm_num) hb (Dodge.wide_r arc_ok), ite_eq_right fun h => h.2 hn, sub_zero]
      rfl
    rw [e] at h; exact h
  -- the signal
  have hS : Signals 6 Finset.univ (tidy 6 Q) (5 / 2) (5 / 2 + -arc, -arc) 0 (1 / 2, 0) 1 := by
    refine ⟨?_, le_rfl, by rw [card_two]; norm_num, by unfold Own; norm_num, hin.foll, fun q hq hf ho _ => .inl ?_⟩
    · have h := sig_eval 6 2 (5 / 2) 0 (i := 2) (s := -1) 1 (by norm_num) (.inr rfl)
      have e : theta 6 2 2 1 = Real.pi / 4 := by unfold theta; push_cast; ring
      rw [e, Real.cos_pi_div_four, Real.sin_pi_div_four] at h
      rw [card_two]
      show _ = sig 6 2 (5 / 2) 0 (1 / 2) 1
      rw [show (1 / 2 : ℝ) = 5 / 2 + -1 * ((2 : ℕ) : ℝ) by push_cast; norm_num, h]
      refine Prod.ext ?_ ?_
      · show 5 / 2 + -arc = 5 / 2 + -1 * (√2 / 2 / 3); unfold arc; ring
      · show -arc = 0 - √2 / 2 / 3; unfold arc; ring
    · rcases mem q hq with rfl | h | ⟨-, h⟩
      · exfalso
        refine hf _ hb ?_
        unfold Near
        rw [add_sub_cancel_left, abs_neg, abs_of_pos (by linarith)]; linarith [arc_lt]
      · exfalso; unfold Own at ho; rw [h] at ho; norm_num at ho
      · exact h
  have near3 : Near (5 / 2 + -arc) (5 / 2) := by
    unfold Near; rw [add_sub_cancel_left, abs_neg, abs_of_pos (by linarith)]; linarith [arc_lt]
  rcases hg with ⟨-, hg⟩ | ⟨h, -⟩
  swap
  · exact absurd hin h
  have h1 : ∃ t', Two.Heed 6 Finset.univ (tidy 6 Q) (1 / 2) t' :=
    ⟨_, 5 / 2, hb, _, m3, near3, 0, 1, hS, by unfold row; norm_num, le_rfl, rfl⟩
  have h2 : ∃ t', Obey 6 Finset.univ (tidy 6 Q) (1 / 2) t' := by
    obtain ⟨t', b, hb, l, hl, hn, Ξ, k, hS, -⟩ := h1
    exact ⟨_, b, hb, l, hl, hn, Ξ, k, hS, rfl⟩
  rcases hg with ⟨-, ⟨-, b', hb', l, hl, hn, Ξ, k, hS', -, -, rfl⟩ | ⟨h, -⟩⟩ | ⟨h, -⟩
  · rcases (base_six b').1 hb' with rfl | rfl
    · have el : l = ((5 / 2 + -arc, -arc), 1) := by
        rcases mem l hl with h | h | ⟨h, -⟩
        · exact h
        · exfalso; rw [h] at hn; unfold Near at hn; norm_num [abs_of_neg] at hn
        · exact absurd (wide_of_near hn) (h _ hb')
      subst el
      have hS' : Signals 6 Finset.univ (tidy 6 Q) (1 * (5 / 2)) (1 * (5 / 2) + 1 * -arc, -arc) Ξ (1 / 2, 0) k := by
        rw [one_mul, one_mul]; exact hS'
      obtain ⟨-, rfl, e⟩ := signal_arc (.inl rfl) (baseX_foll i5).2 hS'
      refine Prod.ext rfl ?_
      show row Ξ 1 = -(3 / 2) - 0
      rw [e]; unfold row; push_cast; ring
    · exfalso
      have := hS'.2.2.2.1
      unfold Own at this; norm_num at this
  · exact absurd h1 h
  · exact absurd h2 h

/-- **Rule C on the accidental level row** sends leader `2`, which is outside, to its base. -/
theorem dest_level : worldDest 1 (cexPos (spotX (2 / 5) (-arc)) (hy 0 0 0) 2)
    (sees (spotX (2 / 5) (-arc)) (hy 0 0 0) 2) = pt (-(1 / 2) - 0) 0 := by
  have ha := arc_gt
  have ha' := arc_lt
  obtain ⟨hv, hD⟩ := dest_spec out_ok arc_ok (hy 0 0 0) 2
  generalize worldDest 1 (cexPos (spotX (2 / 5) (-arc)) (hy 0 0 0) 2) (sees (spotX (2 / 5) (-arc)) (hy 0 0 0) 2) = D
    at hD
  have hm := spotX_mono out_ok arc_ok
  have hx : Function.Injective fun i => cexPos (spotX (2 / 5) (-arc)) (hy 0 0 0) i 0 := fun i j h =>
    hm.injective (by simpa [cexPos] using h)
  have flat : ∀ i, hy 0 0 0 i = 0 := fun i => by fin_cases i <;> rfl
  have hr : ∀ i j, cexPos (spotX (2 / 5) (-arc)) (hy 0 0 0) i 1 = cexPos (spotX (2 / 5) (-arc)) (hy 0 0 0) j 1 :=
    fun i j => by simp only [cexPos, pt_one]; rw [flat, flat]
  have x0 : ∀ i, cexPos (spotX (2 / 5) (-arc)) (hy 0 0 0) i 0 = spotX (2 / 5) (-arc) i := fun i => pt_zero _ _
  -- the row, with its ends `-5/2` and `5/2`
  have hrow : Two.OnRow (cexPos (spotX (2 / 5) (-arc)) (hy 0 0 0)) (cexPos (spotX (2 / 5) (-arc)) (hy 0 0 0))
      (-(5 / 2)) (5 / 2) (Equiv.refl _) := by
    refine ⟨by norm_num, hr, fun _ => rfl, fun i j hij => ?_, fun i => ?_, fun i hi => ?_, fun i hi => ?_⟩
    · have : spotX (2 / 5) (-arc) i < spotX (2 / 5) (-arc) j := hm hij
      rw [x0, x0]; exact ⟨this, this, this, this⟩
    · rcases le_total (cexPos (spotX (2 / 5) (-arc)) (hy 0 0 0) i 0)
        (Two.place 6 (-(5 / 2)) (5 / 2) ((Equiv.refl (Fin 6)) i)) with h | h
      · exact .inl ⟨le_rfl, h⟩
      · exact .inr ⟨h, le_rfl⟩
    · obtain rfl : i = 0 := Fin.ext hi
      rw [x0]; rfl
    · obtain rfl : i = 5 := Fin.ext hi
      rw [x0]; rfl
  have hu : Two.Uneven 6 (cexPos (spotX (2 / 5) (-arc)) (hy 0 0 0)) := by
    refine ⟨hr, fun ⟨α, c, hE⟩ => ?_⟩
    obtain ⟨hα, hE⟩ := hE
    have hE' : ∀ i : Fin 6, ∃ j, spotX (2 / 5) (-arc) j = c + α * ((i : ℕ) - 5 / 2) := fun i => by
      obtain ⟨q, hq, e⟩ := hE i i.isLt
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
      rw [x0, div_eq_iff hα.ne', half_six] at e
      exact ⟨j, by linarith⟩
    choose f hf using hE'
    have fi : Function.Injective f := fun i j h => by
      have e := (hf i).symm.trans ((congrArg _ h).trans (hf j))
      have : (((i : ℕ) : ℝ) - (j : ℕ)) * α = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact Fin.ext (by exact_mod_cast sub_eq_zero.1 h)
      · exact absurd h hα.ne'
    obtain ⟨g, hg⟩ := (Finite.injective_iff_surjective.1 fi).hasRightInverse
    have key : ∀ j, spotX (2 / 5) (-arc) j = c + α * ((g j : ℕ) - 5 / 2) := fun j => by rw [← hf, hg]
    have k0 : (-(5 / 2) : ℝ) = _ := key 0
    have k1 : (-(3 / 2) : ℝ) = _ := key 1
    have k2 : (-(1 / 2) - 2 / 5 : ℝ) = _ := key 2
    -- the robots `0`, `1`, `2` are at distances `1` and `8/5`; the numbers are at most `5`
    have h1 : α * (((g 1 : ℕ) : ℝ) - (g 0 : ℕ)) = 1 := by linarith
    have h2 : α * (((g 2 : ℕ) : ℝ) - (g 0 : ℕ)) = 8 / 5 := by linarith
    have h5 : (5 : ℝ) * (((g 2 : ℕ) : ℝ) - (g 0 : ℕ)) = 8 * (((g 1 : ℕ) : ℝ) - (g 0 : ℕ)) := by
      refine mul_left_cancel₀ hα.ne' ?_
      linarith
    have h5 : (5 : ℤ) * ((g 2 : ℕ) - (g 0 : ℕ)) = 8 * ((g 1 : ℕ) - (g 0 : ℕ)) := by exact_mod_cast h5
    have p1 : (0 : ℝ) < ((g 1 : ℕ) : ℝ) - (g 0 : ℕ) := by
      by_contra hc
      have := mul_nonpos_of_nonneg_of_nonpos hα.le (not_lt.1 hc)
      linarith
    have p1 : (g 0 : ℕ) < (g 1 : ℕ) := by exact_mod_cast sub_pos.1 p1
    have := (g 2).isLt
    omega
  have pl : Two.place 6 (-(5 / 2)) (5 / 2) ((Equiv.refl (Fin 6)) 2 : Fin 6) = -(1 / 2) := by
    show Two.place 6 (-(5 / 2)) (5 / 2) 2 = _
    unfold Two.place; push_cast; norm_num
  rcases rule_cases (by norm_num) hv two_colours hx hD with ⟨-, d1, p, hp, q, hq, hpq, z, hz, hD0⟩ | ⟨h, -⟩
  swap
  · exact absurd hu h
  rw [hv.pos_eq] at hp hq hpq hz
  obtain rfl := hrow.spot (by norm_num) hpq hp hq hz
  rw [pl] at hD0
  refine eq_pt ?_ (d1.trans (pt_one _ _))
  rcases hD0 with ⟨⟨q', hq', hle⟩, -⟩ | ⟨-, e⟩
  swap
  · rw [e]; ring
  exfalso
  obtain ⟨j, hj, rfl⟩ := (hv.mem _).1 hq'
  simp only [x0] at hle
  have e2 : spotX (2 / 5) (-arc) 2 = -(9 / 10) := by show -(1 / 2 : ℝ) - 2 / 5 = _; norm_num
  rw [e2] at hle
  have : spotX (2 / 5) (-arc) j ≤ -(3 / 2) ∨ 0 ≤ spotX (2 / 5) (-arc) j := by
    fin_cases j
    · left; show -(5 / 2 : ℝ) ≤ _; norm_num
    · left; show -(3 / 2 : ℝ) ≤ _; norm_num
    · exact absurd rfl hj
    · right; show (0 : ℝ) ≤ 1 / 2 + -arc; linarith
    · right; show (0 : ℝ) ≤ 3 / 2; norm_num
    · right; show (0 : ℝ) ≤ 5 / 2; norm_num
  rcases this with h | h <;> nlinarith

/-! ## The states of the run -/

/-- The states of the run.  Leader `2` is still far outside, or follower `5` is on its row and a leader has a place or
a target of height `3`; and the robots are not level, or a robot has a target of another height. -/
def Held (x y : Fin 6 → ℝ) (t : Fin 6 → Option P) : Prop :=
  ∃ s s', Ok s ∧ Ok s' ∧ x = spotX s s' ∧ y 1 = 0 ∧
    (s = 2 / 5 ∨ (y 5 = -(3 / 2) ∧ ∃ j, ¬ IsFoll j ∧ (y j = 3 ∨ ∃ c, t j = some (pt c 3)))) ∧
    ((∃ i j, y i ≠ y j) ∨ ∃ i a b, t i = some (pt a b) ∧ b ≠ y i)

/-- The same for a state of a run. -/
def Bad (s : CexState (1 / 8)) : Prop :=
  ∃ x y t, Held x y t ∧ (∀ i, (s.conf i).1.1 = cexPos x y i) ∧ ∀ i z, t i = some z → s.phase i = .moving z

theorem Held.bad {x y : Fin 6 → ℝ} {t : Fin 6 → Option P} (h : Held x y t) : Bad (stateOf (1 / 8) x y t) :=
  ⟨x, y, t, h, fun _ => rfl, fun i z hz => by show phaseOf _ (t i) = _; rw [hz]; rfl⟩

theorem Held.aim {x y : Fin 6 → ℝ} {t : Fin 6 → Option P} (h : Held x y t) {i : Fin 6} (hi : t i = none)
    (q : P) : Held x y (Function.update t i (some q)) := by
  have keep : ∀ {j z}, t j = some z → Function.update t i (some q) j = some z := fun {j z} hj => by
    rw [Function.update_of_ne, hj]
    rintro rfl
    rw [hi] at hj; cases hj
  obtain ⟨s, s', h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨s, s', h1, h2, h3, h4, h5.imp_right fun ⟨a, j, hj, b⟩ => ⟨a, j, hj, b.imp_right fun ⟨c, hc⟩ => ⟨c, keep hc⟩⟩,
    h6.imp_right fun ⟨j, a, b, hj, hb⟩ => ⟨j, a, b, keep hj, hb⟩⟩

/-- The state `s` occurs after `K` epochs; since then the robots of `L` have looked, and those of `M` have completed
the cycle.  Before, every state was `Bad`. -/
def Occ (K : ℕ) (L M : Finset (Fin 6)) (s : CexState (1 / 8)) : Prop :=
  ∃ r : Run, r.c₀ = startConf (axesAt (1 / 8)) world ∧
    (∀ t, FramesOk (framesValue (axesAt (1 / 8)).frames) (r.adv t)) ∧
    ∃ N0 N, r.EpochsBetween K 0 N0 ∧ N0 ≤ N ∧ r.state N = s ∧ (∀ u < N, Bad (r.state u)) ∧
      (∀ i ∈ L, ∃ a, N0 ≤ a ∧ a < N ∧ r.Looks a i) ∧
      ∀ i ∈ M, ∃ a b, N0 ≤ a ∧ a ≤ b ∧ b < N ∧ r.Looks a i ∧ r.Completes b i

theorem Occ.congr {K : ℕ} {L M : Finset (Fin 6)} {s s' : CexState (1 / 8)} (h : Occ K L M s) (e : s' = s) :
    Occ K L M s' := e ▸ h

/-- When all robots have completed a cycle, one more epoch is finished. -/
theorem Occ.epoch {K : ℕ} {L : Finset (Fin 6)} {s : CexState (1 / 8)} (h : Occ K L Finset.univ s) :
    Occ (K + 1) ∅ ∅ s := by
  obtain ⟨r, h0, hf, N0, N, h1, h2, h3, hb, -, h4⟩ := h
  exact ⟨r, h0, hf, N, N, epochs_snoc ⟨h2, fun i => h4 i (Finset.mem_univ i)⟩ h1, le_rfl, h3, hb, by simp,
    by simp⟩

/-- The run up to `N`, and then other events. -/
abbrev paste (r : Run) (N : ℕ) (e : ℕ → Ev 6 P) (a : ℕ → PlaneAdv 6) : Run :=
  glue (sys := colouredSystem (axesAt (1 / 8)) 6 2) (alg := alg) (paths := ways) r N e a

theorem paste_keeps (r : Run) (N : ℕ) (e : ℕ → Ev 6 P) (a : ℕ → PlaneAdv 6) :
    (∀ k ≤ N, (paste r N e a).state k = r.state k) ∧ (∀ k < N, (paste r N e a).ev k = r.ev k) :=
  ⟨glue_state (sys := colouredSystem (axesAt (1 / 8)) 6 2) (alg := alg) (paths := ways) r N e a,
    fun _ hk => ite_eq_left hk⟩

theorem paste_stray {r : Run} {N u : ℕ} {e : ℕ → Ev 6 P} {a : ℕ → PlaneAdv 6} (hu : u ≤ N)
    (h : Bad (r.state u)) : Bad ((paste r N e a).state u) :=
  (congrArg Bad ((paste_keeps r N e a).1 u hu)).mpr h

/-- One more event. -/
theorem Occ.step {K : ℕ} {L M L' M' : Finset (Fin 6)} {s : CexState (1 / 8)} (h : Occ K L M s)
    (hs : Bad s) (τ : ℝ) (e : Ev 6 P)
    (hL : ∀ i ∈ L', i ∈ L ∨ (e = .look i ∧ s.phase i = .idle))
    (hM : ∀ i ∈ M', i ∈ M ∨ (i ∈ L ∧ e = .arrive i ∧ ∃ y, s.phase i = .moving y)) :
    Occ K L' M' (s.run alg ways (stopAdv τ) e) := by
  obtain ⟨r, h0, hf, N0, N, h1, h2, rfl, hb, h3, h4⟩ := h
  obtain ⟨hst, hev⟩ := paste_keeps r N (fun _ => e) (fun _ => stopAdv τ)
  have hN : (paste r N (fun _ => e) (fun _ => stopAdv τ)).ev N = e := ite_eq_right (lt_irrefl N)
  have look : ∀ {a i}, a < N → r.Looks a i → (paste r N (fun _ => e) (fun _ => stopAdv τ)).Looks a i := by
    intro a i ha hl; unfold ERun.Looks; rw [hev a ha, hst a ha.le]; exact hl
  have comp : ∀ {a i}, a < N → r.Completes a i →
      (paste r N (fun _ => e) (fun _ => stopAdv τ)).Completes a i := by
    intro a i ha hl; unfold ERun.Completes; rw [hev a ha, hst a ha.le]; exact hl
  refine ⟨paste r N (fun _ => e) (fun _ => stopAdv τ), h0,
    glue_adv (sys := colouredSystem (axesAt (1 / 8)) 6 2) (alg := alg) (paths := ways) r N _ _ _ hf
      fun _ => stopAdv_ok (1 / 8) τ, N0, N + 1, epochs_congr hev hst h2 h1, by omega,
    glue_succ (sys := colouredSystem (axesAt (1 / 8)) 6 2) (alg := alg) (paths := ways) r N e (stopAdv τ),
    fun u hu => paste_stray (by omega) ?_, fun i hi => ?_, fun i hi => ?_⟩
  · rcases Nat.lt_or_ge u N with hu' | hu'
    · exact hb u hu'
    · obtain rfl : u = N := by omega
      exact hs
  · rcases hL i hi with hi | ⟨he, hp⟩
    · obtain ⟨a, a1, a2, a3⟩ := h3 i hi
      exact ⟨a, a1, by omega, look a2 a3⟩
    · exact ⟨N, h2, by omega, hN.trans he, by rw [hst N le_rfl]; exact hp⟩
  · rcases hM i hi with hi | ⟨hi, he, hp⟩
    · obtain ⟨a, b, a1, a2, a3, a4, a5⟩ := h4 i hi
      exact ⟨a, b, a1, a2, by omega, look (by omega) a4, comp a3 a5⟩
    · obtain ⟨a, a1, a2, a3⟩ := h3 i hi
      exact ⟨a, N, a1, a2.le, by omega, look a2 a3, hN.trans he, by rw [hst N le_rfl]; exact hp⟩

/-- A state that occurs, occurs in an admitted run. -/
theorem Occ.admitted {K : ℕ} {L M : Finset (Fin 6)} {s : CexState (1 / 8)} (h : Occ K L M s) (hs : Bad s) :
    ∃ r : Run, EAdmitted (axesAt (1 / 8)) wd.1 r ∧ ∃ N, r.EpochsBetween K 0 N ∧
      (∀ u ≤ N, Bad (r.state u)) ∧ r.state N = s := by
  obtain ⟨r, h0, hf, N0, N, h1, h2, rfl, hb, -, -⟩ := h
  obtain ⟨hst, hev⟩ := paste_keeps r N tailEv (fun _ => stopAdv 1)
  refine ⟨paste r N tailEv (fun _ => stopAdv 1), ⟨h0,
    glue_fair (sys := colouredSystem (axesAt (1 / 8)) 6 2) (alg := alg) (paths := ways) r N _,
    glue_adv (sys := colouredSystem (axesAt (1 / 8)) 6 2) (alg := alg) (paths := ways) r N _ _ _ hf
      fun _ => stopAdv_ok (1 / 8) 1⟩, N, epochs_mono h2 (epochs_congr hev hst h2 h1),
    fun u hu => paste_stray hu ?_, hst N le_rfl⟩
  rcases Nat.lt_or_ge u N with hu' | hu'
  · exact hb u hu'
  · obtain rfl : u = N := by omega
    exact hs

theorem Occ.forget {K : ℕ} {L M : Finset (Fin 6)} {s : CexState (1 / 8)} (h : Occ K L M s) : Occ K ∅ ∅ s := by
  obtain ⟨r, h0, hf, N0, N, h1, h2, h3, hb, -, -⟩ := h
  exact ⟨r, h0, hf, N0, N, h1, h2, h3, hb, by simp, by simp⟩

/-- The robots can be at `(x, y)` with the pending targets `t`. -/
def Go (K : ℕ) (L M : Finset (Fin 6)) (x y : Fin 6 → ℝ) (t : Fin 6 → Option P) : Prop :=
  Occ K L M (stateOf (1 / 8) x y t)

theorem Go.start : Go 0 ∅ ∅ (spotX (2 / 5) (-arc)) (hy 0 (-(1 / 2)) 0) (fun _ => none) := by
  obtain ⟨r, hr⟩ := exists_admitted (axesAt (1 / 8)) program world wd.junk (by decide)
  refine ⟨r, hr.1, hr.2.2, 0, 0, le_rfl, le_rfl, ?_, fun u hu => absurd hu (Nat.not_lt_zero u), by simp,
    by simp⟩
  show (⟨r.c₀, fun _ => .idle⟩ : CexState (1 / 8)) = _
  rw [hr.1]
  rfl

section moves

variable {K : ℕ} {L M L' M' : Finset (Fin 6)} {x y x' y' : Fin 6 → ℝ} {t t' : Fin 6 → Option P}

/-- *Look* and *Compute*; the move ends at `q`, the destination or a stop on the way. -/
theorem Go.look (h : Go K L M x y t) (hc : Held x y t) (i : Fin 6) (hi : t i = none) (τ : ℝ) {D q : P}
    (hD : worldDest 1 (cexPos x y i) (sees x y i) = D)
    (hq : q = D ∧ τ = 1 ∨ 0 ≤ τ ∧ τ < 1 ∧ 1 / 8 ≤ τ * dist (cexPos x y i) D ∧
      q = cexPos x y i + τ • (D - cexPos x y i))
    (ht : t' = Function.update t i (some q)) : Go K (insert i L) M x y t' := by
  subst ht
  have hp : (stateOf (1 / 8) x y t).phase i = .idle := by
    show phaseOf _ (t i) = _
    rw [hi]; rfl
  have hl := program_look (1 / 8) (stopAdv τ) (fun j => (cexPos x y j, col6 j)) i (stopAdv_ok (1 / 8) τ)
  have hR : ((stopAdv τ).frames i).R 0 0 = 1 := by simp [stopAdv, compassFrame]
  rw [hR] at hl
  have e0 := run_look (alg := alg) (paths := ways) (stateOf (1 / 8) x y t) (stopAdv τ) i hp
  have h1 := Occ.step (L' := insert i L) (M' := M) h hc.bad τ (.look i) (fun j hj => by
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact .inr ⟨rfl, hp⟩
    · exact .inl hj) (fun j hj => .inl hj)
  have hs' : Bad ((stateOf (1 / 8) x y t).run alg ways (stopAdv τ) (.look i)) := by
    refine (congrArg Bad e0).mpr ⟨x, y, t, hc, fun _ => rfl, fun j z hj => ?_⟩
    have hne : j ≠ i := by rintro rfl; rw [hi] at hj; cases hj
    refine (Function.update_of_ne hne _ _).trans ?_
    show phaseOf _ (t j) = _
    rw [hj]; rfl
  have h3 := h1.step (L' := insert i L) (M' := M) hs' τ (.compute i) (fun j hj => .inl hj) (fun j hj => .inl hj)
  have e := run_look_compute (alg := alg) (paths := ways) _ (stopAdv τ) (stopAdv τ) i hp
  refine h3.congr (EState.ext' (update_ext rfl fun _ _ => rfl) (update_ext ?_ fun j hj => ?_) |>.trans e.symm)
  · show phaseOf _ (Function.update t i (some q) i) = _
    rw [Function.update_self]
    refine congrArg Phase.moving ?_
    rw [← stop_eq hq, ← hD, ← hl]
    rfl
  · show phaseOf _ (Function.update t i (some q) j) = phaseOf _ (t j)
    rw [Function.update_of_ne hj]

/-- A moving robot ends its *Move*. -/
theorem Go.arrive (h : Go K L M x y t) (hc : Held x y t) (i : Fin 6) (a b : ℝ)
    (hi : t i = some (pt a b)) (hx : x' = Function.update x i a) (hy : y' = Function.update y i b)
    (ht : t' = Function.update t i none) (hM : M' = if i ∈ L then insert i M else M) :
    Go K L M' x' y' t' := by
  subst hx hy ht hM
  have hp : (stateOf (1 / 8) x y t).phase i = .moving (pt a b) := by
    show phaseOf _ (t i) = _
    rw [hi]; rfl
  have h3 := Occ.step (L' := L) (M' := if i ∈ L then insert i M else M) h hc.bad 1 (.arrive i)
    (fun j hj => .inl hj) (fun j hj => by
      split_ifs at hj with hL
      · rcases Finset.mem_insert.1 hj with rfl | hj
        · exact .inr ⟨hL, rfl, _, hp⟩
        · exact .inl hj
      · exact .inl hj)
  have e := run_arrive (alg := alg) (paths := ways) _ (stopAdv 1) i (pt a b) hp
  refine h3.congr ((EState.ext' (conf_update _ x y t i a b) (update_ext ?_ fun j hj => ?_)).trans e.symm)
  · show phaseOf _ (Function.update t i none i) = _
    rw [Function.update_self]; rfl
  · show phaseOf _ (Function.update t i none j) = phaseOf _ (t j)
    rw [Function.update_of_ne hj]

/-- A complete cycle of a robot that stays. -/
theorem Go.stay (h : Go K L M x y t) (hc : Held x y t) (i : Fin 6) (hi : t i = none)
    (hD : worldDest 1 (cexPos x y i) (sees x y i) = cexPos x y i) :
    Go K (insert i L) (insert i M) x y t := by
  have h1 := h.look hc i hi 1 hD (.inl ⟨rfl, rfl⟩) rfl
  refine h1.arrive (hc.aim hi _) i (x i) (y i) (Function.update_self ..) (Function.update_eq_self ..).symm
    (Function.update_eq_self ..).symm (t' := t) ?_ (ite_eq_left (Finset.mem_insert_self i L)).symm
  rw [Function.update_idem, ← hi, Function.update_eq_self]

end moves

/-- A robot is seen on its way at `(a, b)`. -/
theorem Go.pause {K : ℕ} {L M : Finset (Fin 6)} {x y x' y' : Fin 6 → ℝ} {t : Fin 6 → Option P} (h : Go K L M x y t)
    (hc : Held x y t) (i : Fin 6) (a b : ℝ) {q : P} (hi : t i = some q)
    (hq : pt a b ∈ segment ℝ (cexPos x y i) q) (hx : x' = Function.update x i a) (hy : y' = Function.update y i b) :
    Go K L M x' y' t := by
  subst hx hy
  have hp : (stateOf (1 / 8) x y t).phase i = .moving q := by
    show phaseOf _ (t i) = _
    rw [hi]; rfl
  have h3 := Occ.step (L' := L) (M' := M) h hc.bad 1 (.progress i (pt a b)) (fun j hj => .inl hj) (fun j hj => .inl hj)
  have e := run_progress (alg := alg) (paths := ways) (stateOf (1 / 8) x y t) (stopAdv 1) i q (pt a b) hp hq
  exact h3.congr (e.trans (EState.ext' (conf_update _ x y t i a b).symm rfl)).symm

/-- A stop on the way straight up. -/
theorem stop_up {x u v h τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ < 1) (e : u + τ * (h - u) = v) (hd : 1 / 8 ≤ τ * |u - h|) :
    pt x v = pt x h ∧ τ = 1 ∨ 0 ≤ τ ∧ τ < 1 ∧ 1 / 8 ≤ τ * dist (pt x u) (pt x h) ∧
      pt x v = pt x u + τ • (pt x h - pt x u) := by
  have hdist : |u - h| ≤ dist (pt x u) (pt x h) := by
    have := PiLp.norm_apply_le (pt x u - pt x h) 1
    rwa [← dist_eq_norm, Real.norm_eq_abs, PiLp.sub_apply, pt_one, pt_one] at this
  refine .inr ⟨h0, h1, hd.trans (mul_le_mul_of_nonneg_left hdist h0), (eq_pt ?_ ?_).symm⟩
  · simp
  · simpa using e

section turns

variable {K : ℕ} {L M : Finset (Fin 6)} {v w : Option P} {a b r h₁ : ℝ}

/-- The state after the break is undone, for the followers `0`, `1`, `4` at `0` and `5` on its row. -/
def Up (a b : ℝ) (v w : Option P) : Prop := a = 3 ∨ b = 3 ∨ (∃ c, v = some (pt c 3)) ∨ ∃ c, w = some (pt c 3)

theorem uneven_low (a b : ℝ) : ∃ i j, hy a b (-(3 / 2)) i ≠ hy a b (-(3 / 2)) j :=
  ⟨0, 5, by show (0 : ℝ) ≠ -(3 / 2); norm_num⟩

theorem Up.held (h : Up a b v w) (hs : Ok s) (hs' : Ok s') : Held (spotX s s') (hy a b (-(3 / 2))) (pd v w) := by
  refine ⟨s, s', hs, hs', rfl, rfl, .inr ⟨rfl, ?_⟩, .inl (uneven_low a b)⟩
  rcases h with h | h | h | h
  · exact ⟨2, fun h => h.1 rfl, .inl h⟩
  · exact ⟨3, fun h => h.2 rfl, .inl h⟩
  · exact ⟨2, fun h => h.1 rfl, .inr h⟩
  · exact ⟨3, fun h => h.2 rfl, .inr h⟩

theorem set_2 (a b e z : ℝ) : hy z b e = Function.update (hy a b e) 2 z := by funext j; fin_cases j <;> rfl
theorem set_3 (a b e z : ℝ) : hy a z e = Function.update (hy a b e) 3 z := by funext j; fin_cases j <;> rfl

theorem Go.look2 (h : Go K L M (spotX s s') (hy a b (-(3 / 2))) (pd none w)) (hs : Mute s a) (hs' : Ok s')
    (h0 : s' ≤ 0) (hc : Up a b none w) (g : Goes s a s' b r h₁) (τ : ℝ) {q : P}
    (hq : q = pt (-(1 / 2) - r) h₁ ∧ τ = 1 ∨ 0 ≤ τ ∧ τ < 1 ∧
      1 / 8 ≤ τ * dist (pt (-(1 / 2) - s) a) (pt (-(1 / 2) - r) h₁) ∧
      q = pt (-(1 / 2) - s) a + τ • (pt (-(1 / 2) - r) h₁ - pt (-(1 / 2) - s) a)) :
    Go K (insert 2 L) M (spotX s s') (hy a b (-(3 / 2))) (pd (some q) w) :=
  h.look (hc.held hs.ok hs') 2 rfl τ (dest_2 hs hs' h0 (.inr rfl) (uneven_low a b) g) hq (aim_2 ..)

theorem Go.look3 (h : Go K L M (spotX s s') (hy a b (-(3 / 2))) (pd v none)) (hs : Ok s) (hs' : Mute s' b)
    (hc : Up a b v none) (g : Goes s' b s a r h₁) (τ : ℝ) {q : P}
    (hq : q = pt (1 / 2 + r) h₁ ∧ τ = 1 ∨ 0 ≤ τ ∧ τ < 1 ∧
      1 / 8 ≤ τ * dist (pt (1 / 2 + s') b) (pt (1 / 2 + r) h₁) ∧
      q = pt (1 / 2 + s') b + τ • (pt (1 / 2 + r) h₁ - pt (1 / 2 + s') b)) :
    Go K (insert 3 L) M (spotX s s') (hy a b (-(3 / 2))) (pd v (some q)) :=
  h.look (hc.held hs hs'.ok) 3 rfl τ (dest_3 hs hs' (.inr rfl) (uneven_low a b) g) hq (aim_3 ..)

theorem Go.end2 (h : Go K L M (spotX s s') (hy a b (-(3 / 2))) (pd (some (pt (-(1 / 2) - r) h₁)) w)) (hs : Ok s)
    (hs' : Ok s') (hc : Up a b (some (pt (-(1 / 2) - r) h₁)) w) :
    Go K L (if 2 ∈ L then insert 2 M else M) (spotX r s') (hy h₁ b (-(3 / 2))) (pd none w) :=
  h.arrive (hc.held hs hs') 2 _ _ rfl (out_2 ..) (set_2 ..) (aim_2 ..) rfl

theorem Go.end3 (h : Go K L M (spotX s s') (hy a b (-(3 / 2))) (pd v (some (pt (1 / 2 + r) h₁)))) (hs : Ok s)
    (hs' : Ok s') (hc : Up a b v (some (pt (1 / 2 + r) h₁))) :
    Go K L (if 3 ∈ L then insert 3 M else M) (spotX s r) (hy a h₁ (-(3 / 2))) (pd v none) :=
  h.arrive (hc.held hs hs') 3 _ _ rfl (out_3 ..) (set_3 ..) (aim_3 ..) rfl

end turns

/-- The state at the beginning of a round: leader `2` at `M`, leader `3` on its base column at the height `3`. -/
def Round (K : ℕ) : Prop := Go K ∅ ∅ (spotX (-(1 / 8)) 0) (hy (-dip) 3 (-(3 / 2))) (pd none none)

theorem mute_eighth (a : ℝ) : Mute (-(1 / 8)) a := .inl in_eighth
theorem mute_zero (a : ℝ) : Mute 0 a := .inl in_zero

theorem disc_eighth : (-(1 / 8) : ℝ) ^ 2 + (-dip) ^ 2 ≤ (1 / 3) ^ 2 := by rw [neg_sq dip, dip_sq]; norm_num

/-- The way out from `(-arc, 3)` is stopped on the base column. -/
theorem stop_arc : pt (1 / 2 + 0) 3 = pt (1 / 2 + 2 / 5) 3 ∧ arc / (arc + 2 / 5) = 1 ∨
    0 ≤ arc / (arc + 2 / 5) ∧ arc / (arc + 2 / 5) < 1 ∧
      1 / 8 ≤ arc / (arc + 2 / 5) * dist (pt (1 / 2 + -arc) 3) (pt (1 / 2 + 2 / 5) 3) ∧
      pt (1 / 2 + 0) 3 =
        pt (1 / 2 + -arc) 3 + (arc / (arc + 2 / 5)) • (pt (1 / 2 + 2 / 5) 3 - pt (1 / 2 + -arc) 3) := by
  have ha := arc_gt
  have hp : 0 < arc + 2 / 5 := by linarith
  have hm : arc / (arc + 2 / 5) * (arc + 2 / 5) = arc := div_mul_cancel₀ _ hp.ne'
  refine stop_at (div_nonneg (by linarith) hp.le) ((div_lt_one hp).2 (by linarith)) ?_ ?_ ?_ <;>
    simp only [pt_zero, pt_one]
  · linear_combination hm
  · ring
  · rw [show (1 / 2 + -arc - (1 / 2 + 2 / 5) : ℝ) = -(arc + 2 / 5) by ring, abs_neg, abs_of_pos hp, hm]
    linarith

/-- **From the break to the endless round.**  The run starts with leader `2` outside. -/
theorem round_zero : Round 0 := by
  have ha := arc_gt
  have ha' := arc_lt
  have mA : ∀ {a}, a = -(1 / 2) ∨ a = 0 ∨ a = 3 → Mute (-arc) a := fun h => .inr ⟨rfl, h⟩
  -- the states in which leader `2` is outside
  have held : ∀ {y t}, y 1 = 0 → ((∃ i j, y i ≠ y j) ∨ ∃ i a b, t i = some (pt a b) ∧ b ≠ y i) →
      Held (spotX (2 / 5) (-arc)) y t := fun h1 h2 => ⟨2 / 5, -arc, out_ok, arc_ok, rfl, h1, .inl rfl, h2⟩
  have ne3 : ∀ {b e : ℝ}, b ≠ 0 → ∃ i j, hy 0 b e i ≠ hy 0 b e j := fun hb => ⟨3, 0, hb⟩
  -- 1. leader `3` sees leader `2` outside: up; the stop is at the height of the followers
  have h := Go.start.look (t' := pd none (some (pt (1 / 2 + -arc) 0))) (held rfl (.inl (ne3 (by norm_num)))) 3 rfl
    (1 / 7) (dest_3 out_ok (mA (.inl rfl)) (.inl rfl) (ne3 (by norm_num)) (.flee (by linarith) (by norm_num) (by norm_num)))
    (stop_up (u := -(1 / 2)) (v := 0) (by norm_num) (by norm_num) (by norm_num) (by
      rw [abs_of_neg (by norm_num)]; norm_num))
    (by funext j; fin_cases j <;> rfl)
  -- 2. on the way it is at a signal point, and robot `5` looks
  have h := h.pause (held rfl (.inl (ne3 (by norm_num)))) 3 (1 / 2 + -arc) (-arc) rfl
    (by
      refine ⟨2 * arc, 1 - 2 * arc, by linarith, by linarith, by ring, ?_⟩
      refine eq_pt ?_ ?_
      · show 2 * arc * pt (1 / 2 + -arc) (-(1 / 2)) 0 + (1 - 2 * arc) * pt (1 / 2 + -arc) 0 0 = _
        rw [pt_zero, pt_zero]; ring
      · show 2 * arc * pt (1 / 2 + -arc) (-(1 / 2)) 1 + (1 - 2 * arc) * pt (1 / 2 + -arc) 0 1 = _
        rw [pt_one, pt_one]; ring)
    (x' := spotX (2 / 5) (-arc)) (y' := hy 0 (-arc) 0) (out_3 ..) (set_3 ..)
  have h := h.look (t' := ![none, none, none, some (pt (1 / 2 + -arc) 0), none, some (pt (5 / 2) (-(3 / 2)))])
    (held rfl (.inl (ne3 (by linarith)))) 5 rfl 1 dest_5 (.inl ⟨rfl, rfl⟩) (by funext j; fin_cases j <;> rfl)
  -- 3. leader `3` arrives: all robots are level
  have h := h.arrive (held rfl (.inl (ne3 (by linarith)))) 3 (1 / 2 + -arc) 0 rfl
    (x' := spotX (2 / 5) (-arc)) (y' := hy 0 0 0)
    (t' := ![none, none, none, none, none, some (pt (5 / 2) (-(3 / 2)))])
    (out_3 ..) (set_3 ..) (by funext j; fin_cases j <;> rfl) rfl
  have p5 : ∀ {t : Fin 6 → Option P}, t 5 = some (pt (5 / 2) (-(3 / 2))) → Held (spotX (2 / 5) (-arc)) (hy 0 0 0) t :=
    fun ht => held rfl (.inr ⟨5, _, _, ht, by show (-(3 / 2) : ℝ) ≠ 0; norm_num⟩)
  -- 4. rule C sends leader `2` home; robot `5` goes to its row
  have h := h.look (t' := ![none, none, some (pt (-(1 / 2) - 0) 0), none, none, some (pt (5 / 2) (-(3 / 2)))])
    (p5 rfl) 2 rfl 1 dest_level (.inl ⟨rfl, rfl⟩) (by funext j; fin_cases j <;> rfl)
  have h := h.arrive (p5 rfl) 5 (5 / 2) (-(3 / 2)) rfl
    (x' := spotX (2 / 5) (-arc)) (y' := hy 0 0 (-(3 / 2))) (t' := pd (some (pt (-(1 / 2) - 0) 0)) none)
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl) rfl
  have low : ∀ {t}, Held (spotX (2 / 5) (-arc)) (hy 0 0 (-(3 / 2))) t := held rfl (.inl (uneven_low 0 0))
  -- 5. leader `3` still sees leader `2` outside: up to the height `3`
  have h := h.look (t' := pd (some (pt (-(1 / 2) - 0) 0)) (some (pt (1 / 2 + -arc) 3))) low 3 rfl 1
    (dest_3 out_ok (mA (.inr (.inl rfl))) (.inr rfl) (uneven_low 0 0) (.flee (by linarith) (by norm_num) (by norm_num)))
    (.inl ⟨rfl, rfl⟩) (aim_3 ..)
  have h := h.arrive (x' := spotX 0 (-arc)) (y' := hy 0 0 (-(3 / 2))) (t' := pd none (some (pt (1 / 2 + -arc) 3)))
    low 2 _ _ rfl (out_2 ..) (set_2 ..) (aim_2 ..) rfl
  -- 6. nobody is outside; leader `2` is ready, and is stopped at `M`
  have W : ∀ {a b c v}, Up a b v (some (pt c 3)) := .inr (.inr (.inr ⟨_, rfl⟩))
  have B : ∀ {a v w}, Up a 3 v w := .inr (.inl rfl)
  have h := h.look2 (mute_zero _) arc_ok (by linarith) W
    (.signal rfl rfl (by linarith) le_rfl (by nlinarith) (mA (.inr (.inl rfl)))) (√3 / 4) stop_sig2
  have h := h.end2 in_zero.ok arc_ok W
  -- 7. leader `3` arrives above and goes out, but only to its base column
  have h := h.end3 in_eighth.ok arc_ok W
  have h := h.look3 in_eighth.ok (mA (.inr (.inr rfl))) B (.leave (by linarith) rfl (mute_eighth _)) _ stop_arc
  have h := h.end3 in_eighth.ok arc_ok B
  exact Occ.forget h

/-- **One round** is one epoch, and it ends in the state in which it begins. -/
theorem Round.next {K : ℕ} (h : Round K) : Round (K + 1) := by
  have i1 := in_eighth
  have i0 := in_zero
  have o1 := in_eighth.ok
  have o0 := in_zero.ok
  have m1 := mute_eighth
  have m0 := mute_zero
  have n8 : (-(1 / 8) : ℝ) < 0 := by norm_num
  have p3 : (0 : ℝ) < 3 := by norm_num
  have d3 : -dip < 3 := by linarith [dip_pos]
  have d0 : -dip ≤ 0 := by linarith [dip_pos]
  have B : ∀ {a v w}, Up a 3 v w := .inr (.inl rfl)
  have A : ∀ {b v w}, Up 3 b v w := .inl rfl
  have V : ∀ {a b c w}, Up a b (some (pt c 3)) w := .inr (.inr (.inl ⟨_, rfl⟩))
  have W : ∀ {a b c v}, Up a b v (some (pt c 3)) := .inr (.inr (.inr ⟨_, rfl⟩))
  have c0 : Held (spotX (-(1 / 8)) 0) (hy (-dip) 3 (-(3 / 2))) (pd none none) := B.held o1 o0
  -- the followers look and stay
  have h := Go.stay h c0 0 rfl (dest_foll i1 n8 i0 (uneven_low _ _) ⟨by decide, by decide⟩)
  have h := h.stay c0 1 rfl (dest_foll i1 n8 i0 (uneven_low _ _) ⟨by decide, by decide⟩)
  have h := h.stay c0 4 rfl (dest_foll i1 n8 i0 (uneven_low _ _) ⟨by decide, by decide⟩)
  have h := h.stay c0 5 rfl (dest_foll i1 n8 i0 (uneven_low _ _) ⟨by decide, by decide⟩)
  -- leader `2` starts a break; leader `3` drops, signals, and is stopped at `M`
  have h := h.look2 (m1 _) o0 le_rfl B (.climb n8 d3 p3 (m0 _)) 1 (.inl ⟨rfl, rfl⟩)
  have h := h.look3 o1 (m0 _) B (.drop rfl p3 (m1 _)) 1 (.inl ⟨rfl, rfl⟩)
  have h := h.end3 o1 o0 B
  have h := h.look3 o1 (m0 _) V (.signal rfl rfl n8 d0 disc_eighth (m1 _)) (√3 / 4) stop_sig3
  have h := h.end3 o1 o0 V
  -- leader `2` arrives above and goes out, but only to its base column
  have h := h.end2 o1 o1 V
  have h := h.look2 (m1 _) o1 n8.le A (.leave n8 rfl (m1 _)) (5 / 21) stop_out2
  have h := h.end2 o1 o1 A
  -- the same with the leaders exchanged
  have h := h.look3 o0 (m1 _) A (.climb n8 d3 p3 (m0 _)) 1 (.inl ⟨rfl, rfl⟩)
  have h := h.look2 (m0 _) o1 n8.le A (.drop rfl p3 (m1 _)) 1 (.inl ⟨rfl, rfl⟩)
  have h := h.end2 o0 o1 A
  have h := h.look2 (m0 _) o1 n8.le W (.signal rfl rfl n8 d0 disc_eighth (m1 _)) (√3 / 4) stop_sig2
  have h := h.end2 o0 o1 W
  have h := h.end3 o1 o1 W
  have h := h.look3 o1 (m1 _) B (.leave n8 rfl (m1 _)) (5 / 21) stop_out3
  have h := h.end3 o1 o1 B
  have key : ∀ {L M}, M = Finset.univ →
      Go K L M (spotX (-(1 / 8)) 0) (hy (-dip) 3 (-(3 / 2))) (pd none none) → Round (K + 1) := by
    rintro L M rfl h
    exact Occ.epoch h
  refine key ?_ h
  decide

theorem round_all : ∀ K : ℕ, Round K
  | 0 => round_zero
  | K + 1 => (round_all K).next

/-- **For every number of epochs there is an admitted run with only `Bad` states.** -/
theorem bad_run (K : ℕ) :
    ∃ r : Run, EAdmitted (axesAt (1 / 8)) wd.1 r ∧ ∃ N, r.EpochsBetween K 0 N ∧ ∀ u ≤ N, Bad (r.state u) := by
  have hc : Held (spotX (-(1 / 8)) 0) (hy (-dip) 3 (-(3 / 2))) (pd none none) :=
    Up.held (.inr (.inl rfl)) in_eighth.ok in_zero.ok
  obtain ⟨r, hr, N, hE, hb, -⟩ := Occ.admitted (round_all K) hc.bad
  exact ⟨r, hr, N, hE, hb⟩

/-! ## What these states exclude -/

theorem row_5 (Ξ : ℝ) : rowOf col6 Ξ 5 = Ξ - 3 / 2 := by
  unfold rowOf row
  rw [pal6, show col6 5 = 0 from rfl, rk0]; push_cast; ring

/-- **Such a state is not clean**: a leader is not near its base, or it is, or goes, too high for every possible `Ξ`. -/
theorem Bad.not_clean {S : CexState (1 / 8)} (h : Bad S) :
    ¬ Clean 1 0 (fun i => (S.conf i).1.1) (Two.aimBy program S) col6 := by
  obtain ⟨x, y, t, ⟨s, s', hs, hs', rfl, y1, hw, -⟩, hp, hm⟩ := h
  obtain hp : (fun i => (S.conf i).1.1) = cexPos (spotX s s') y := funext hp
  rw [hp]
  have ex := shape_at hs hs' y
  rintro ⟨-, hN, Ξ, hSF⟩
  rcases hw with rfl | ⟨y5, j, hj, hw⟩
  · have := hN (-(5 / 2)) 2 ⟨(base_six _).2 (.inr rfl), by rw [ex]; exact Dodge.wide_l hs⟩
    rw [ex] at this
    have := (abs_lt.1 this).1
    change -(1 / 3) < -(5 / 2) - 2 / 5 - -(5 / 2) at this
    norm_num at this
  have ff : ∀ {i}, IsFoll i → Foll 6 (shape 6 1 0 (cexPos (spotX s s') y) i).1 := fun hi => by
    rw [ex]; show Foll 6 (foldX s s' _); rw [foldX_foll hi]; exact (inner_of (baseX_foll hi).1).foll
  have f5 := ff (i := 5) ⟨by decide, by decide⟩
  have f1 := ff (i := 1) ⟨by decide, by decide⟩
  have z5 : (shape 6 1 0 (cexPos (spotX s s') y) 5).2 = -(3 / 2) := by rw [ex]; exact y5
  have z1 : (shape 6 1 0 (cexPos (spotX s s') y) 1).2 = 0 := by rw [ex]; exact y1
  rcases hSF with hS | hF
  · have hΞ : Ξ ≤ 0 := by
      have h0 := (hS.foll 5 f5).2
      rw [z5, row_5] at h0
      rcases h0 with ⟨-, h0 | h0⟩ | ⟨h1, h2, -⟩ <;> linarith
    obtain ⟨b₀, hl⟩ : ∃ b₀, Leads (shape 6 1 0 (cexPos (spotX s s') y)) b₀ j := by
      rcases lead_cases hj with rfl | rfl
      · exact ⟨-(5 / 2), (base_six _).2 (.inr rfl), by rw [ex]; exact Dodge.wide_l hs⟩
      · exact ⟨5 / 2, (base_six _).2 (.inl rfl), by rw [ex]; exact Dodge.wide_r hs'⟩
    obtain ⟨f, -, -, β, β', h0, h1, h0', h1', e1, e2, -⟩ := hS.lead b₀ j hl
    rcases hw with hw | ⟨c, hw⟩
    · refine onWay_low _ _ _ _ _ h0 h1 hΞ ((congrArg Prod.snd e1).symm.trans ?_)
      rw [ex]; exact hw
    · refine onWay_low _ _ _ _ _ h0' h1' hΞ ((congrArg Prod.snd e2).symm.trans ?_)
      have e : Two.aimBy program S j = pt c 3 := by unfold Two.aimBy; rw [hm j _ hw]
      show (Two.aimBy program S j 1 - 0) / 1 = 3
      rw [e, pt_one, sub_zero, div_one]
  · have h0 := abs_le.1 (hF.foll 5 f5).2.1
    have h1 := abs_le.1 (hF.foll 1 f1).2.1
    unfold gap at h0 h1
    rw [z5, row_5] at h0
    rw [z1, row_1] at h1
    linarith [h0.1, h0.2, h1.1, h1.2]

/-- **Such a state is no level row**: two robots, or a robot and its target, have different heights. -/
theorem Bad.not_row {S : CexState (1 / 8)} (h : Bad S) :
    ¬ RowPhase (fun i => (S.conf i).1.1) (Two.aimBy program S) := by
  obtain ⟨x, y, t, ⟨s, s', -, -, -, -, -, hw⟩, hp, hm⟩ := h
  rintro ⟨_, _, _, hr⟩
  rcases hw with ⟨i, j, hij⟩ | ⟨i, a, b, hi, hb⟩
  · have := hr.row i j
    simp only [hp, cexPos, pt_one] at this
    exact hij this
  · have := hr.flat i
    have e : Two.aimBy program S i = pt a b := by unfold Two.aimBy; rw [hm i _ hi]
    simp only [e, hp, cexPos, pt_one] at this
    exact hb this

end Undone

/-- **`BreakEnds` is false**: a run that starts in a frame, with a leader outside its base, need not come to a clean
state or a level row in any number of epochs. -/
theorem not_break_ends : ¬ BreakEnds := by
  rintro ⟨C, h⟩
  obtain ⟨r, hr, N, hE, hb⟩ := Undone.bad_run (C * epochs (1 / 8) Undone.wd.1)
  have hs := Dodge.frame_at Undone.out_ok Undone.arc_ok (Undone.hy 0 (-(1 / 2)) 0)
  have hbr : Breaking (n := 6) 1 0 (r.posAt 0) := by
    rw [start_at hr]
    refine ⟨-(5 / 2), (2 : Fin 6), ⟨(Dodge.base_six _).2 (.inr rfl), ?_⟩, ?_⟩
    · show Wide (shape 6 1 0 (cexPos (Dodge.spotX (2 / 5) (-Undone.arc)) (Undone.hy 0 (-(1 / 2)) 0)) 2).1 _
      rw [Dodge.shape_at Undone.out_ok Undone.arc_ok]; exact Dodge.wide_l Undone.out_ok
    · show Outside _ (shape 6 1 0 (cexPos (Dodge.spotX (2 / 5) (-Undone.arc)) (Undone.hy 0 (-(1 / 2)) 0)) 2).1
      rw [Dodge.shape_at Undone.out_ok Undone.arc_ok]
      show Outside (-(5 / 2)) (-(5 / 2) - 2 / 5)
      unfold Outside
      rw [ite_eq_right (by norm_num), Real.sign_of_neg (by norm_num)]; norm_num
  obtain ⟨u, -, hu, h | h⟩ := h (1 / 8) (by norm_num) Undone.wd (by decide) Dodge.two_colours r hr 1 0 hs 0 hbr N hE
  · exact (hb u hu).not_clean h
  · exact (hb u hu).not_row h

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four
