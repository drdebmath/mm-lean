module

public import MobilityMatters.Survey.Separation.Async.SkewRowRefuted

@[expose] public section

/-!
# The second revision of the program for `separation/async`: P2 and P3 are false

Hub task 6901.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots",
Sections II to IV, pp. 184-189.  The program is **the revised program** (second revision, `Async/RevisedTwo.lean`,
task 6900), never the algorithm as printed; the statements are ours, not the paper's, so nothing here is a claim about
the paper.  No survey row is booked.  No result has a hypothesis, and none uses `SkewRow`.

| source | Lean name | status |
|---|---|---|
| P2: the order of the abscissae is kept (ours), `P2_order` | `not_P2_order` | REFUTED: `¬ P2_order` PROVED, no hypothesis |
| P2: no collision (ours), `P2_collision` | `not_P2_collision` | REFUTED: `¬ P2_collision` PROVED, no hypothesis |
| P3: distinct columns after `C n` epochs and for ever (p. 187), `P3_columns` | `not_P3_columns` | REFUTED: `¬ P3_columns` PROVED, no hypothesis |
| P2 for at most four robots or one colour (ours) | `order_small`, `no_collision_small` of `Async/FrameTwo.lean` | PROVED there (CONDITIONAL: an admitted run; `n ≤ 4` or one colour) |
| P3 without "for ever" (p. 187) | `exists_distinct_columns` of `Async/OrderTwo.lean` | PROVED there (CONDITIONAL: `0 < δ`; an admitted run; two colours) |
| P4: the signals are read rightly (p. 188) | `p4_transit` of `Async/RevisedTwo.lean` | PROVED there |
| the unfinished row (ours), `P2_row_aim` | `not_P2_row_aim` of `Async/SkewRowRefuted.lean` | REFUTED there |
| `P2_high_aim`, `P2_break_aim` (ours) | - | NOT FORMALISED: neither proved nor refuted |

## The run

Six robots, colours `0,1,1,1,1,0`, columns `-3, …, 2`, minimum move `δ ≤ 1/1000`; robots 0 and 5 are the leaders.
1. *Delay* (`reach_late`).  The followers are at height 0, the leaders `√3/6` lower and up to `7/25` off their base
   columns.  The leaders go back in steps of `δ`, all others look and stay.  So any number `K` of epochs
   can pass, if `δ` is small enough for `K`; for a fixed `δ` the delay is bounded.
2. *Two moves pending for each leader* (`reach_breach`; the run of `Async/SkewRowRefuted.lean`).  Passing a signal
   point on its way back, a leader is obeyed by the follower of the second column; its next signal is obeyed by the
   nearest follower.  The adversary stops all these moves at the height `-1/6` of the signalling leaders.
3. *The return* (`return_step`).  The followers of the second columns arrive.  Now the leader sees two followers at
   its own height, and its signal is not live, since the second follower is on no legal height.  So by the rule for a
   crowd it goes back to its base, **horizontally**, while the nearest follower is still coming down.
4. *The breach*.  The nearest followers arrive: all robots are on one row, not equidistant, and the leaders are still
   on their way.  When the left leader is `1/4` off its base, robot 3 looks and gets the target `1/10` of rule C.
   Then the leader arrives.  The row is equidistant with spacing 1, and robot 3 has an outdated sideways target.
5. *The cycle* (`Reach.cycle`), as for the first revision (`Async/RevisedOrder.lean`).  The leaders signal and are
   stopped; robot 3 moves a little, which breaks the frame; all rise to the row and equalise it.  The spacing shrinks by
   `19/20`.  After 50 cycles it is less than the way that robot 3 has left; so robot 3 reaches robot 4, and passes it.

## Why, and what a third revision needs

Two rules meet: a leader may have a **horizontal** move pending (rule for a crowd) while followers that have obeyed
it still come to its height.  This gives a row on which the ends still move, and rule C computes targets from the ends.
Already one such *Look* is fatal, since the adversary can delay the slow robot as long as it likes.  A third revision has to
exclude that a robot uses rule C while a leader has a horizontal move left.
-/

namespace MobilityMatters.Survey.Separation.Async.Revised.Two

open MobilityMatters.Common
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Separation
open MobilityMatters.Assemble.Plane.SeparationAsync
open MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.Separation.AsyncModel

noncomputable section

open scoped Classical

namespace Stale

/-! ## The looks of the start: a leader off its base, and followers that stay -/

theorem skewH_big : 7 / 25 < skewH := by nlinarith [skewH_sq, skewH_pos]

/-- A leader that gives a signal is more than `3/10` off its base, or at the point of 30° for its nearest
follower, or less than `1/4` off its base. -/
theorem signals_off {Q : GridView 2} {b u v Ξ : ℝ} {l : ℝ × ℝ} {k : ℕ} (hb : Base 6 b) (hu : Mid u)
    (h : Signals 6 Finset.univ Q b l Ξ (u, v) k) :
    3 / 10 < |l.1 - b| ∨ (|l.1 - b| = skewH ∧ |u - b| = 1 ∧ l.2 = Ξ - 1 / 6) ∨ |l.1 - b| < 1 / 4 := by
  obtain ⟨e, h1, h2, ho, hf, -⟩ := h
  change k ≤ 2 at h2
  obtain ⟨hs, ha0, ha1⟩ := ang_lt hb ho hf h2 h1 hu
  have hc : 0 < Real.cos (ang 6 2 b u k) := Real.cos_pos_of_mem_Ioo ⟨by linarith, ha1⟩
  have e1 : l.1 - b = Real.sign (u - b) * (Real.cos (ang 6 2 b u k) / 3) := by
    rw [e]; simp [sig]
  have e2 : l.2 = Ξ - Real.sin (ang 6 2 b u k) / 3 := by rw [e]; rfl
  have hne : u - b ≠ 0 := by intro h; rw [h] at hs; norm_num at hs
  have hsg : |Real.sign (u - b)| = 1 := by
    rcases lt_or_gt_of_ne hne with hn | hn
    · rw [Real.sign_of_neg hn]; norm_num
    · rw [Real.sign_of_pos hn]; norm_num
  have hl : |l.1 - b| = Real.cos (ang 6 2 b u k) / 3 := by
    rw [e1, abs_mul, hsg, one_mul, abs_of_pos (by positivity)]
  have hi : |u - b| = 1 ∨ |u - b| = 2 := by
    unfold Own at ho
    rw [base6] at hb
    clear hs ha0 ha1 hc e1 e2 hne hsg hl hf e
    rcases hb with rfl | rfl <;> rcases hu with rfl | rfl | rfl | rfl <;>
      first
        | (exfalso; norm_num at ho; done)
        | (clear ho; norm_num [abs_of_nonneg, abs_of_neg])
  have hk : k = 1 ∨ k = 2 := by omega
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h2' : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h30 : 0 ≤ √3 := Real.sqrt_nonneg _
  have h20 : 0 ≤ √2 := Real.sqrt_nonneg _
  rw [hl]
  unfold ang at e2 hc ⊢
  rcases hi with hi | hi <;> rcases hk with rfl | rfl <;> rw [hi] at e2 hc ⊢ <;> push_cast at e2 hc ⊢
  · left
    rw [show ((1 - 1 : ℝ) * 2 + 1) * (Real.pi / (6 * 2)) = Real.pi / 12 by ring] at hc ⊢
    have h := Real.cos_two_mul (Real.pi / 12)
    rw [show 2 * (Real.pi / 12) = Real.pi / 6 by ring, Real.cos_pi_div_six] at h
    have h17 : 17 / 10 < √3 := by nlinarith
    by_contra hcon
    have : Real.cos (Real.pi / 12) ≤ 9 / 10 := by linarith
    nlinarith
  · right; left
    rw [show ((1 - 1 : ℝ) * 2 + 2) * (Real.pi / (6 * 2)) = Real.pi / 6 by ring] at e2 ⊢
    rw [Real.sin_pi_div_six] at e2
    rw [Real.cos_pi_div_six]
    exact ⟨by unfold skewH; ring, rfl, by rw [e2]; ring⟩
  · right; right
    rw [show ((2 - 1 : ℝ) * 2 + 1) * (Real.pi / (6 * 2)) = Real.pi / 4 by ring, Real.cos_pi_div_four]
    nlinarith
  · right; right
    rw [show ((2 - 1 : ℝ) * 2 + 2) * (Real.pi / (6 * 2)) = Real.pi / 3 by ring, Real.cos_pi_div_three]
    norm_num

/-- A leader between `1/4` and `7/25` off its base gives no signal. -/
theorem no_signal {Q : GridView 2} {b u v Ξ : ℝ} {l : ℝ × ℝ} {k : ℕ} (hb : Base 6 b) (hu : Mid u)
    (h1 : 1 / 4 ≤ |l.1 - b|) (h2 : |l.1 - b| ≤ 7 / 25) : ¬ Signals 6 Finset.univ Q b l Ξ (u, v) k := by
  intro h
  rcases signals_off hb hu h with h | ⟨h, -⟩ | h
  · linarith
  · linarith [skewH_big]
  · linarith

theorem base_s {s : ℝ} (hs : s = 1 ∨ s = -1) : Base 6 (-(s * (5 / 2))) ∧ Base 6 (s * (5 / 2)) ∧
    s * (5 / 2) ≠ -(s * (5 / 2)) := by
  rw [base6, base6]; rcases hs with rfl | rfl <;> norm_num

/-- **A leader off its base, below all followers, goes back to its base column.** -/
theorem back {s u u' : ℝ} (hs : s = 1 ∨ s = -1) (h1 : 1 / 4 ≤ |u - -(s * (5 / 2))|)
    (h2 : |u - -(s * (5 / 2))| ≤ 7 / 25) (h1' : 1 / 4 ≤ |u' - s * (5 / 2)|)
    (h2' : |u' - s * (5 / 2)| ≤ 7 / 25) :
    GridStep 1 6 Finset.univ (leadQ skewH skewH u' 0) u (-(s * (5 / 2)), 0) := by
  have h0 := skewH_pos
  obtain ⟨hb, hb', -⟩ := base_s hs
  have hn : Near u (-(s * (5 / 2))) := by unfold Near; linarith
  have hn' : Near u' (s * (5 / 2)) := by unfold Near; linarith
  have hw := wide_of_near hn
  have hne : u ≠ -(s * (5 / 2)) := by rintro e; rw [e, sub_self, abs_zero] at h1; norm_num at h1
  have foll : ∀ q ∈ leadQ skewH skewH u' 0, Foll 6 q.1.1 → Mid q.1.1 ∧ q.1.2 = skewH ∧ q.2 = 1 := by
    rw [all_leadQ]
    exact ⟨fun _ => ⟨mid_a, rfl, rfl⟩, fun _ => ⟨mid_b, rfl, rfl⟩, fun _ => ⟨mid_c, rfl, rfl⟩,
      fun _ => ⟨mid_d, rfl, rfl⟩, fun hf => absurd hn' (hf _ hb')⟩
  have lead : ∀ q ∈ leadQ skewH skewH u' 0, ∀ b, Base 6 b → Wide q.1.1 b →
      q = ((u', 0), 0) ∧ b = s * (5 / 2) := by
    rw [all_leadQ]
    exact ⟨fun b hb hw => absurd hw (mid_a.inner b hb), fun b hb hw => absurd hw (mid_b.inner b hb),
      fun b hb hw => absurd hw (mid_c.inner b hb), fun b hb hw => absurd hw (mid_d.inner b hb),
      fun b hb hw => ⟨rfl, wide_unique (by norm_num) hb hb' hw (wide_of_near hn')⟩⟩
  have mem1 : (((-(s * (3 / 2)), skewH), 1) : (ℝ × ℝ) × Fin 2) ∈ leadQ skewH skewH u' 0 := by
    rcases hs with rfl | rfl <;> norm_num [leadQ]
  have mid1 : Mid (-(s * (3 / 2))) := by
    rcases hs with rfl | rfl
    · left; norm_num
    · right; right; right; norm_num
  have own1 : Own (-(s * (5 / 2))) (-(s * (3 / 2))) := by
    unfold Own; rcases hs with rfl | rfl <;> norm_num
  have ht : Tight 6 (pts (leadQ skewH skewH u' 0) u) := by
    unfold Tight
    rw [all_pts]
    refine ⟨fun b hb1 hw1 => ?_, fun q hq b hb1 hw1 => ?_⟩
    · rw [wide_unique (by norm_num) hb1 hb hw1 hw]; exact hn
    · obtain ⟨rfl, rfl⟩ := lead q hq b hb1 hw1; exact hn'
  have hcr : ∀ v, Crowd 6 (pts (leadQ skewH skewH u' 0) u) v → v = skewH := by
    have key : ∀ p ∈ pts (leadQ skewH skewH u' 0) u, Inner 6 p.1 → p.2 = skewH := by
      rw [all_pts]
      exact ⟨fun hi => absurd hw (hi _ hb), fun q hq hi => (foll q hq (foll_of_inner hi)).2.1⟩
    rintro v ⟨p, hp, -, -, -, hi, -, e, -⟩
    rw [← e]; exact key p hp hi
  have hact : ∀ Ξ, ¬ ActiveAt 6 Finset.univ (leadQ skewH skewH u' 0) (-(s * (5 / 2))) (u, 0) Ξ := by
    rintro Ξ ⟨q, hq, k, hg, -⟩
    exact no_signal hb (foll q hq hg.2.2.2.2.1).1 h1 h2 hg
  refine .inr ⟨not_inner hb hw, _, hb, hw, .inr ⟨fun ⟨_, Ξ, hl⟩ => hact Ξ hl.activeAt,
    .inr ⟨fun ⟨_, hc⟩ => by have := hcr 0 hc; linarith, .inr ⟨?_, .inr ⟨fun hn => hn ht,
      .inr ⟨fun ⟨Ξ, ha⟩ => hact Ξ ha, .inr ⟨?_, .inr ⟨?_, ?_⟩⟩⟩⟩⟩⟩⟩⟩
  · rintro ⟨b, hb1, -, l, hl, hw1, -, hc, -⟩
    obtain ⟨rfl, rfl⟩ := lead l hl b hb1 hw1
    have := hcr _ hc
    change (0 : ℝ) = skewH at this
    linarith
  · rintro ⟨Ξ, ⟨hg, hle, hd, -⟩, -⟩
    have hd' : |u - -(s * (5 / 2))| ^ 2 + (0 - Ξ) ^ 2 ≤ (1 / 3) ^ 2 := hd
    have := hg _ mem1 (foll_of_inner mid1.inner) own1
    unfold Good Right at this
    rw [rk1', row_two] at this
    change skewH = Ξ ∨ skewH = Ξ - 5 / 2 at this
    rcases this with e | e <;> nlinarith [skewH_sq]
  · rintro ⟨Ξ, b, hb1, -, l, hl, hn1, q, hq, k, hg, -⟩
    obtain ⟨rfl, rfl⟩ := lead l hl b hb1 (wide_of_near hn1)
    exact no_signal hb' (foll q hq hg.2.2.2.2.1).1 h1' h2' hg
  · by_cases hF : ∃ Ξ, Final 6 Finset.univ (leadQ skewH skewH u' 0) Ξ
    · obtain ⟨Ξ, hΞ⟩ := hF
      exact .inl ⟨⟨Ξ, hΞ⟩, Ξ, hΞ, .inr ⟨fun ha => hne ha.1, .inl ⟨hne, rfl⟩⟩⟩
    · refine .inr ⟨hF, .inr ⟨fun e => ?_, .inr ⟨?_, .inl ⟨.inl fun hh => ?_, .inl ⟨hne, rfl⟩⟩⟩⟩⟩
      · have := e.1; rw [this] at h2; norm_num at h2
      · rintro ⟨l, hl, ⟨b, hb1, -, hw1, e⟩, -⟩
        obtain ⟨rfl, rfl⟩ := lead l hl b hb1 hw1
        change |u' - s * (5 / 2)| = 1 / 2 at e
        rw [e] at h2'; norm_num at h2'
      · have := hh (-(s * (3 / 2)), skewH) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ mem1))
          mid1.inner
        change skewH + 1 ≤ 0 at this
        linarith

/-- What a robot sees in the frame of spacing `1`. -/
theorem view_iff {l r : ℝ} {y : Fin 6 → ℝ} {i : Fin 6} {q : (ℝ × ℝ) × Fin 2} :
    q ∈ unitView 1 (0 - 1 / 2) (y i) (sees (gridX l r) y i) ↔
      ∃ j, j ≠ i ∧ q = ((gridX l r j + 1 / 2, y j - y i), col6 j) := by
  have e : ∀ j, (Prod.map (unit 1 (0 - 1 / 2) (y i)) id (cexPos (gridX l r) y j, col6 j) :
      (ℝ × ℝ) × Fin 2) = ((gridX l r j + 1 / 2, y j - y i), col6 j) := by
    intro j; simp [unit, cexPos]
  constructor
  · intro hq
    obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hq
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hq'
    exact ⟨j, (Finset.mem_filter.1 hj).2, e j⟩
  · rintro ⟨j, hj, rfl⟩
    exact Finset.mem_image.2 ⟨(cexPos (gridX l r) y j, col6 j),
      Finset.mem_image.2 ⟨j, by simp [hj], rfl⟩, e j⟩

theorem mid_col {l r : ℝ} {j : Fin 6} (j0 : j ≠ 0) (j5 : j ≠ 5) : Mid (gridX l r j + 1 / 2) := by
  fin_cases j
  · exact absurd rfl j0
  · exact .inl (by show (-2 : ℝ) + 1 / 2 = _; norm_num)
  · exact .inr (.inl (by show (-1 : ℝ) + 1 / 2 = _; norm_num))
  · exact .inr (.inr (.inl (by show (0 : ℝ) + 1 / 2 = _; norm_num)))
  · exact .inr (.inr (.inr (by show (1 : ℝ) + 1 / 2 = _; norm_num)))
  · exact absurd rfl j5

/-- **The followers stay at the start**: a leader is off its base, and no signal is given. -/
theorem stay {e : ℝ} (h1 : 1 / 4 ≤ e) (h2 : e ≤ 7 / 25) {h : ℝ} (hh : h ≠ 0) {i : Fin 6} (i0 : i ≠ 0)
    (i5 : i ≠ 5) : worldDest 1 (cexPos (gridX (-3 + e) (2 - e)) (lowY h h) i)
      (sees (gridX (-3 + e) (2 - e)) (lowY h h) i) = cexPos (gridX (-3 + e) (2 - e)) (lowY h h) i := by
  have al : |(-3 + e) + 3| = e := by rw [show -3 + e + 3 = e by ring, abs_of_pos (by linarith)]
  have ar : |(2 - e) - 2| = e := by rw [show 2 - e - 2 = -e by ring, abs_neg, abs_of_pos (by linarith)]
  have hl : |(-3 + e) + 3| < 1 / 3 := by rw [al]; linarith
  have hr : |(2 - e) - 2| < 1 / 3 := by rw [ar]; linarith
  have hy : lowY h h i = 0 := by
    fin_cases i <;> first | exact absurd rfl i0 | exact absurd rfl i5 | rfl
  have el : (-3 + e + 1 / 2) - -(5 / 2) = -3 + e + 3 := by ring
  have er : (2 - e + 1 / 2) - 5 / 2 = 2 - e - 2 := by ring
  have bl : Base 6 (-(5 / 2)) := (base6 _).2 (.inr rfl)
  have br : Base 6 (5 / 2) := (base6 _).2 (.inl rfl)
  have nl : Near (-3 + e + 1 / 2) (-(5 / 2)) := by unfold Near; rwa [el]
  have nr : Near (2 - e + 1 / 2) (5 / 2) := by unfold Near; rwa [er]
  have hm := mid_col (l := -3 + e) (r := 2 - e) i0 i5
  -- a robot at a base is a leader, and its distance is `e`
  have lead : ∀ q ∈ unitView 1 (0 - 1 / 2) (lowY h h i) (sees (gridX (-3 + e) (2 - e)) (lowY h h) i),
      ∀ b, Base 6 b → Wide q.1.1 b → Near q.1.1 b ∧ |q.1.1 - b| = e := by
    intro q hq b hb hw
    obtain ⟨j, -, rfl⟩ := view_iff.1 hq
    by_cases j0 : j = 0
    · subst j0
      rw [wide_unique (by norm_num) hb bl hw (wide_of_near nl)]
      exact ⟨nl, (congrArg abs el).trans al⟩
    by_cases j5 : j = 5
    · subst j5
      rw [wide_unique (by norm_num) hb br hw (wide_of_near nr)]
      exact ⟨nr, (congrArg abs er).trans ar⟩
    · exact absurd hw ((mid_col j0 j5).inner b hb)
  have ht : Tight 6 (pts (unitView 1 (0 - 1 / 2) (lowY h h i)
      (sees (gridX (-3 + e) (2 - e)) (lowY h h) i)) (gridX (-3 + e) (2 - e) i + 1 / 2)) := by
    unfold Tight
    rw [all_pts]
    exact ⟨fun b hb hw => absurd hw (hm.inner b hb), fun q hq b hb hw => (lead q hq b hb hw).1⟩
  have hheed : ¬ ∃ t, Heed 6 Finset.univ (unitView 1 (0 - 1 / 2) (lowY h h i)
      (sees (gridX (-3 + e) (2 - e)) (lowY h h) i)) (gridX (-3 + e) (2 - e) i + 1 / 2) t := by
    rintro ⟨t, b, hb, q, hq, hn, Ξ, k, hg, -⟩
    have := (lead q hq b hb (wide_of_near hn)).2
    exact no_signal hb hm (by rw [this]; exact h1) (by rw [this]; exact h2) hg
  have haway : Away 6 (unitView 1 (0 - 1 / 2) (lowY h h i)
      (sees (gridX (-3 + e) (2 - e)) (lowY h h) i)) := by
    refine ⟨_, bl, _, view_iff.2 ⟨0, i0.symm, rfl⟩, wide_of_near nl, ?_⟩
    show -3 + e + 1 / 2 ≠ -(5 / 2)
    intro h; linarith
  have key : GridStep 1 6 Finset.univ (unitView 1 (0 - 1 / 2) (lowY h h i)
      (sees (gridX (-3 + e) (2 - e)) (lowY h h) i)) (gridX (-3 + e) (2 - e) i + 1 / 2)
      (gridX (-3 + e) (2 - e) i + 1 / 2, 0) := by
    refine .inl ⟨hm.inner, .inr ⟨fun h => h ht, ?_⟩⟩
    by_cases ho : ∃ t', Obey 6 Finset.univ (unitView 1 (0 - 1 / 2) (lowY h h i)
      (sees (gridX (-3 + e) (2 - e)) (lowY h h) i)) (gridX (-3 + e) (2 - e) i + 1 / 2) t'
    · exact .inl ⟨ho, .inr ⟨hheed, rfl⟩⟩
    · exact .inr ⟨ho, .inl ⟨haway, rfl⟩⟩
  have hrow : ¬ AllRow (cexPos (gridX (-3 + e) (2 - e)) (lowY h h) i)
      (sees (gridX (-3 + e) (2 - e)) (lowY h h) i) := by
    intro ha
    have := (all_sees.1 ha) 0 i0.symm
    simp only [cexPos, pt_one] at this
    rw [hy] at this
    exact hh this
  have := dest_in hl hr i (.inl hrow) (by
    rw [show (gridX (-3 + e) (2 - e) i - (0 - 1 / 2)) / 1 = gridX (-3 + e) (2 - e) i + 1 / 2 by ring]
    exact key)
  rw [this]
  exact congrArg₂ pt (by ring) (by ring)

/-! ## The leader returns horizontally from a signal that its follower has not carried out -/

/-- The heights when the followers of the second columns have come down to the leaders, and the nearest followers
have their targets and have not moved. -/
def midY : Fin 6 → ℝ := ![-(1 / 6), 0, -(1 / 6), -(1 / 6), 0, -(1 / 6)]

/-- A leader off its base, at the height of two followers, with no live signal, goes back horizontally. -/
theorem crowd_back {Q : GridView 2} {u b : ℝ} (hb : Base 6 b) (hw : Wide u b) (hne : u ≠ b)
    (hc : Crowd 6 (pts Q u) 0) (hL : ∀ Ξ, ¬ Live 6 Finset.univ Q b (u, 0) Ξ) :
    GridStep 1 6 Finset.univ Q u (b, 0) :=
  .inr ⟨not_inner hb hw, b, hb, hw, .inr ⟨fun ⟨_, Ξ, h⟩ => hL Ξ h, .inl ⟨⟨hne, hc⟩, rfl⟩⟩⟩

/-- **The return**: the follower of the second column stands at the height of the leader, so the signal to the
nearest follower is not live; the leader goes back to its base, horizontally. -/
theorem return_step {i i2 : Fin 6} {b : ℝ} (hb : Base 6 b)
    (hi : (i = 0 ∧ i2 = 2 ∧ b = -(5 / 2)) ∨ (i = 5 ∧ i2 = 3 ∧ b = 5 / 2)) :
    worldDest 1 (cexPos (gridX (-3 + skewH) (2 - skewH)) midY i)
      (sees (gridX (-3 + skewH) (2 - skewH)) midY i) = pt (b - 1 / 2) (-(1 / 6)) := by
  have h0 := skewH_pos
  have h3 := skewH_lt
  have hyi : midY i = -(1 / 6) := by rcases hi with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl
  have hdist : |gridX (-3 + skewH) (2 - skewH) i + 1 / 2 - b| = skewH := by
    rcases hi with ⟨rfl, -, rfl⟩ | ⟨rfl, -, rfl⟩
    · show |-3 + skewH + 1 / 2 - -(5 / 2)| = _
      rw [show -3 + skewH + 1 / 2 - -(5 / 2) = skewH by ring, abs_of_pos (by linarith)]
    · show |2 - skewH + 1 / 2 - 5 / 2| = _
      rw [show 2 - skewH + 1 / 2 - 5 / 2 = -skewH by ring, abs_neg, abs_of_pos (by linarith)]
  have hn : Near (gridX (-3 + skewH) (2 - skewH) i + 1 / 2) b := by unfold Near; rw [hdist]; exact h3
  have hne : gridX (-3 + skewH) (2 - skewH) i + 1 / 2 ≠ b := by
    intro e; rw [e, sub_self, abs_zero] at hdist; linarith
  have n2 : (2 : Fin 6) ≠ i := by rcases hi with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
  have n3 : (3 : Fin 6) ≠ i := by rcases hi with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
  have foll : ∀ q ∈ unitView 1 (0 - 1 / 2) (midY i) (sees (gridX (-3 + skewH) (2 - skewH)) midY i),
      Foll 6 q.1.1 → Mid q.1.1 := by
    intro q hq hf
    obtain ⟨j, -, rfl⟩ := view_iff.1 hq
    by_cases j0 : j = 0
    · subst j0
      refine absurd ?_ (hf _ ((base6 _).2 (.inr rfl)))
      show |-3 + skewH + 1 / 2 - -(5 / 2)| < 1 / 3
      rw [show -3 + skewH + 1 / 2 - -(5 / 2) = skewH by ring, abs_of_pos (by linarith)]; exact h3
    by_cases j5 : j = 5
    · subst j5
      refine absurd ?_ (hf _ ((base6 _).2 (.inl rfl)))
      show |2 - skewH + 1 / 2 - 5 / 2| < 1 / 3
      rw [show 2 - skewH + 1 / 2 - 5 / 2 = -skewH by ring, abs_neg, abs_of_pos (by linarith)]; exact h3
    · exact mid_col j0 j5
  have hc : Crowd 6 (pts (unitView 1 (0 - 1 / 2) (midY i)
      (sees (gridX (-3 + skewH) (2 - skewH)) midY i)) (gridX (-3 + skewH) (2 - skewH) i + 1 / 2)) 0 := by
    have m := fun (j : Fin 6) (hj : j ≠ i) => Finset.mem_insert_of_mem 
      (b := (gridX (-3 + skewH) (2 - skewH) i + 1 / 2, (0 : ℝ)))
      (Finset.mem_image_of_mem Prod.fst ((view_iff (l := -3 + skewH) (r := 2 - skewH) (y := midY)).2 ⟨j, hj, rfl⟩))
    refine ⟨_, m 2 n2, _, m 3 n3, ?_, (mid_col (by decide) (by decide)).inner,
      (mid_col (by decide) (by decide)).inner, ?_, ?_⟩
    · intro e
      have := congrArg Prod.fst e
      change (-1 : ℝ) + 1 / 2 = 0 + 1 / 2 at this
      norm_num at this
    · show midY 2 - midY i = 0; rw [hyi]; show -(1 / 6 : ℝ) - -(1 / 6) = 0; norm_num
    · show midY 3 - midY i = 0; rw [hyi]; show -(1 / 6 : ℝ) - -(1 / 6) = 0; norm_num
  have hL : ∀ Ξ, ¬ Live 6 Finset.univ (unitView 1 (0 - 1 / 2) (midY i)
      (sees (gridX (-3 + skewH) (2 - skewH)) midY i)) b (gridX (-3 + skewH) (2 - skewH) i + 1 / 2, 0) Ξ := by
    rintro Ξ ⟨q, hq, k, hg, -⟩
    have hs := signals_off hb (foll q hq hg.2.2.2.2.1) hg
    rw [hdist] at hs
    rcases hs with hs | ⟨-, hu, hΞ⟩ | hs
    · -- `skewH < 3/10`
      nlinarith [skewH_sq]
    · change (0 : ℝ) = Ξ - 1 / 6 at hΞ
      have e2 : i2 ≠ i ∧ i2 ≠ 0 ∧ i2 ≠ 5 := by
        rcases hi with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> decide
      have d2 : |gridX (-3 + skewH) (2 - skewH) i2 + 1 / 2 - b| = 2 := by
        rcases hi with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
        · show |(-1 : ℝ) + 1 / 2 - -(5 / 2)| = 2; norm_num
        · show |(0 : ℝ) + 1 / 2 - 5 / 2| = 2; norm_num
      have o2 : Own b (gridX (-3 + skewH) (2 - skewH) i2 + 1 / 2) := by
        unfold Own
        rcases hi with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
        · show 0 ≤ ((-1 : ℝ) + 1 / 2) * -(5 / 2); norm_num
        · show 0 ≤ ((0 : ℝ) + 1 / 2) * (5 / 2); norm_num
      have y2 : midY i2 - midY i = 0 := by
        rw [hyi]; rcases hi with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> (show -(1 / 6 : ℝ) - -(1 / 6) = 0; norm_num)
      have c2 : col6 i2 = 1 := by rcases hi with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> rfl
      have := hg.2.2.2.2.2 _ (view_iff.2 ⟨i2, e2.1, rfl⟩)
        (foll_of_inner (mid_col e2.2.1 e2.2.2).inner) o2 (by
          intro e
          have e' : gridX (-3 + skewH) (2 - skewH) i2 + 1 / 2 = q.1.1 := congrArg Prod.fst e
          rw [e', hu] at d2; norm_num at d2)
      unfold Good Right at this
      simp only [y2, c2] at this
      rw [rk1', row_two] at this
      rcases this with e | e <;> linarith
    · linarith
  have hrow : ¬ AllRow (cexPos (gridX (-3 + skewH) (2 - skewH)) midY i)
      (sees (gridX (-3 + skewH) (2 - skewH)) midY i) := by
    intro ha
    have n1 : (1 : Fin 6) ≠ i := by rcases hi with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
    have := (all_sees.1 ha) 1 n1
    simp only [cexPos, pt_one] at this
    rw [hyi] at this
    change (0 : ℝ) = -(1 / 6) at this
    norm_num at this
  have := dest_in skew_l skew_r i (.inl hrow) (by
    rw [show (gridX (-3 + skewH) (2 - skewH) i - (0 - 1 / 2)) / 1 =
      gridX (-3 + skewH) (2 - skewH) i + 1 / 2 by ring]
    exact crowd_back hb (wide_of_near hn) hne hc hL)
  rw [this, hyi, add_zero]

/-! ## The looks on a row, at any height -/

/-- All robots at the height `v`. -/
def lev (v : ℝ) : Fin 6 → ℝ := fun _ => v

/-- The destination in a frame whose break is not complete, from the rules in grid units. -/
theorem dest_frame {x y : Fin 6 → ℝ} {s a : ℝ} (F : Framed x s a) (i : Fin 6)
    (h0 : |(x 0 - (s - a / 2)) / a - -(5 / 2)| ≠ 1 / 2)
    (hrow : ¬ AllRow (cexPos x y i) (sees x y i) ∨ ∃ α c, Equi 6 α c (pos (cexPos x y i) (sees x y i)))
    {p q : ℝ} (hs : GridStep 1 6 Finset.univ (unitView a (s - a / 2) (y i) (sees x y i))
      ((x i - (s - a / 2)) / a) (p, q)) :
    worldDest 1 (cexPos x y i) (sees x y i) = pt (s - a / 2 + a * p) (y i + a * q) := by
  have hx := F.mono
  have ha := F.ha.ne'
  refine dest_of2 hx ((step_sees2 hx i _).2 (.inr ⟨fun h => hrow.elim (fun f => f h.1) h.2,
    .inl ⟨⟨_, _, F.inFrame i h0⟩, a, s - a / 2, ?_, ?_⟩⟩))
  · rw [card_sees hx]; exact F.inFrame i h0
  have hy : cexPos x y i 1 = y i := by simp [cexPos]
  have hu : (unit a (s - a / 2) (y i) (cexPos x y i)).1 = (x i - (s - a / 2)) / a := by
    simp [unit, cexPos]
  have e : unit a (s - a / 2) (y i) (pt (s - a / 2 + a * p) (y i + a * q)) = (p, q) := by
    unfold unit
    rw [pt_zero, pt_one, add_sub_cancel_left, add_sub_cancel_left, mul_div_cancel_left₀ _ ha,
      mul_div_cancel_left₀ _ ha]
  rw [card_sees hx, pal_sees, hy, hu, e]
  exact hs

/-- **Case `Line`** at the height `v`: the way to the spot `z` is free. -/
theorem dest_line {x : Fin 6 → ℝ} (hx : StrictMono x) (v : ℝ) (i : Fin 6)
    (hne : ¬ ∃ α c : ℝ, ∀ k : Fin 6, x k = c + α * (k - 5 / 2)) {z : ℝ}
    (hz : 5 * z = (5 - (i : ℕ) : ℝ) * x 0 + (i : ℕ) * x 5)
    (hl : ∀ j < i, x j < z) (hr : ∀ j > i, z < x j) :
    worldDest 1 (cexPos x (lev v) i) (sees x (lev v) i) = pt z v := by
  have hrow : AllRow (cexPos x (lev v) i) (sees x (lev v) i) := by
    unfold AllRow; rw [all_sees]; intro j _; simp [cexPos, lev]
  have heq : ¬ ∃ α c, Equi 6 α c (pos (cexPos x (lev v) i) (sees x (lev v) i)) := by
    rintro ⟨α, c, h⟩; rw [pos_sees] at h; exact hne ⟨α, c, equi_gaps hx h⟩
  have hfree : ¬ ∃ q ∈ sees x (lev v) i, (q.1 0 - cexPos x (lev v) i 0) * (q.1 0 - z) ≤ 0 := by
    rw [ex_sees]
    rintro ⟨j, hj, h⟩
    simp only [cexPos, pt_zero] at h
    rcases lt_or_gt_of_ne hj with hj | hj
    · nlinarith [hx hj, hl j hj]
    · nlinarith [hx hj, hr j hj]
  have hi5 : ((5 - (i : ℕ) : ℕ) : ℝ) = 5 - (i : ℕ) := by
    rw [Nat.cast_sub (by omega)]; norm_num
  have hspot : IsSpot (pos (cexPos x (lev v) i) (sees x (lev v) i)) (cexPos x (lev v) i)
      (cexPos x (lev v) 0) (cexPos x (lev v) 5) z := by
    unfold IsSpot
    have e : cexPos x (lev v) i 0 = x i := by simp [cexPos]
    rw [pos_sees, e, leftOf_sees hx, rightOf_sees hx, hi5]
    simp only [cexPos, pt_zero]
    linarith
  refine dest_of2 hx ((step_sees2 hx i _).2 (.inl ⟨⟨hrow, heq⟩, by simp [cexPos, lev], ?_⟩))
  rw [ex_pos6]
  refine ⟨0, ?_⟩
  rw [ex_pos6]
  refine ⟨5, ?_, z, hspot, .inr ⟨hfree, by simp⟩⟩
  rw [all_pos6]
  intro j
  simp only [cexPos, pt_zero]
  exact ⟨hx.monotone (Fin.zero_le j), hx.monotone (Fin.le_last j)⟩

/-- **Case `Rise`**: no frame whose break is not complete, and not all robots on one row. -/
theorem dest_rise {x y : Fin 6 → ℝ} (hx : StrictMono x) (i j0 j1 : Fin 6) (hj : y j1 < y j0)
    (hy : ∀ j, y j ≤ y j0) (hf : ¬ ∃ α c, InFrame 6 α c (pos (cexPos x y i) (sees x y i))) :
    worldDest 1 (cexPos x y i) (sees x y i) = pt (x i) (y j0) :=
  dest_of2 hx ((step_sees2 hx i _).2 (.inr ⟨fun h => Two.not_allRow hj h.1, .inr ⟨hf, rise_top hy⟩⟩))

theorem row_equi {s a : ℝ} (ha : 0 < a) (y : Fin 6 → ℝ) (i : Fin 6) :
    ∃ α c, Equi 6 α c (pos (cexPos (rowX s a) y i) (sees (rowX s a) y i)) := by
  refine ⟨a, s - a / 2, ha, fun k hk => ?_⟩
  rw [ex_pos6]
  refine ⟨⟨k, hk⟩, ?_⟩
  rw [half6, div_eq_iff ha.ne']
  simp only [cexPos, pt_zero]
  interval_cases k
  · show s - 3 * a - _ = _; push_cast; ring
  · show s - 2 * a - _ = _; push_cast; ring
  · show s - a - _ = _; push_cast; ring
  · show s - _ = _; push_cast; ring
  · show s + a - _ = _; push_cast; ring
  · show s + 2 * a - _ = _; push_cast; ring

/-- The left leader's signal on the equidistant row. -/
theorem row_look0 {s a : ℝ} (ha : 0 < a) (v : ℝ) :
    worldDest 1 (cexPos (rowX s a) (lev v) 0) (sees (rowX s a) (lev v) 0) =
      pt (s - 3 * a + 1 * (a * skewH)) (v - a * (1 / 6)) := by
  have F := rowX_framed (s := s) ha
  have e0 : (rowX s a 0 - (s - a / 2)) / a = -(1 * (5 / 2)) := by
    show (s - 3 * a - (s - a / 2)) / a = _
    field_simp; ring
  have e5 : (rowX s a 5 - (s - a / 2)) / a = 1 * (5 / 2) := by
    show (s + 2 * a - (s - a / 2)) / a = _
    field_simp; ring
  have ez : ∀ i j, (lev v i - lev v j) / a = 0 := fun i j => by simp [lev]
  have P : Pair 1 (-(1 * (5 / 2))) (1 * (5 / 2)) := ⟨.inl rfl, .inl rfl, .inl rfl⟩
  have := dest_frame (y := lev v) F 0 (row_open ha) (.inr (row_equi ha _ 0))
    (by rw [F.view0 rfl rfl, ez, ez, ez, e0, e5]; exact P.signal rfl)
  rw [this]
  exact congrArg₂ pt (by ring) (by show v + _ = _; ring)

/-- The right leader's signal on the equidistant row. -/
theorem row_look5 {s a : ℝ} (ha : 0 < a) (v : ℝ) :
    worldDest 1 (cexPos (rowX s a) (lev v) 5) (sees (rowX s a) (lev v) 5) =
      pt (s + 2 * a + -1 * (a * skewH)) (v - a * (1 / 6)) := by
  have F := rowX_framed (s := s) ha
  have e0 : (rowX s a 0 - (s - a / 2)) / a = -1 * (5 / 2) := by
    show (s - 3 * a - (s - a / 2)) / a = _
    field_simp; ring
  have e5 : (rowX s a 5 - (s - a / 2)) / a = -(-1 * (5 / 2)) := by
    show (s + 2 * a - (s - a / 2)) / a = _
    field_simp; ring
  have ez : ∀ i j, (lev v i - lev v j) / a = 0 := fun i j => by simp [lev]
  have P : Pair (-1) (-(-1 * (5 / 2))) (-1 * (5 / 2)) := ⟨.inr rfl, .inl rfl, .inl rfl⟩
  have := dest_frame (y := lev v) F 5 (row_open ha) (.inr (row_equi ha _ 5))
    (by rw [F.view5 rfl rfl, ez, ez, ez, e0, e5]; exact P.signal rfl)
  rw [this]
  exact congrArg₂ pt (by ring) (by show v + _ = _; ring)

/-- The adversary stops a leader on its way to the signal, after the horizontal distance `d a`. -/
theorem stop_on_way {δ a d e x0 C D v : ℝ} (hC : 1 / 6 ≤ C) (hD : 0 < D) (ha : 0 < a) (hd : 0 < d)
    (hd' : d < 1 / 6) (he : e = 1 ∨ e = -1) (hδ : δ ≤ d * a) :
    ∃ τ w : ℝ, w < v ∧ 0 ≤ τ ∧ τ < 1 ∧
      δ ≤ τ * dist (pt x0 v) (pt (x0 + e * (a * C)) (v - a * D)) ∧
      pt (x0 + e * (d * a)) w =
        pt x0 v + τ • (pt (x0 + e * (a * C)) (v - a * D) - pt x0 v) := by
  have hC0 : 0 < C := by linarith
  refine ⟨d / C, v - d / C * (a * D), by have : 0 < d / C * (a * D) := by positivity
                                         linarith, by positivity,
    (div_lt_one hC0).2 (by linarith), ?_, ?_⟩
  · have h1 := abs_le_dist (pt x0 v) (pt (x0 + e * (a * C)) (v - a * D))
    have h2 : |pt (x0 + e * (a * C)) (v - a * D) 0 - pt x0 v 0| = a * C := by
      simp only [pt_zero, add_sub_cancel_left]
      rcases he with rfl | rfl
      · rw [one_mul, abs_of_pos (by positivity)]
      · rw [neg_one_mul, abs_neg, abs_of_pos (by positivity)]
    rw [h2] at h1
    calc δ ≤ d * a := hδ
      _ = d / C * (a * C) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  · symm
    apply eq_pt
    · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, pt_zero]
      field_simp; ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, pt_one]
      ring

/-- A way at one height. -/
theorem segment_lev {p q z v : ℝ} (h1 : p ≤ q) (h2 : q ≤ z) : pt q v ∈ segment ℝ (pt p v) (pt z v) := by
  rcases eq_or_lt_of_le (h1.trans h2) with h | h
  · obtain rfl : q = p := by linarith
    exact left_mem_segment ℝ _ _
  · have hz : 0 < z - p := by linarith
    exact on_way (β := (q - p) / (z - p)) (div_nonneg (by linarith) hz.le)
      ((div_le_one hz).2 (by linarith)) (by field_simp; ring) (by ring)

theorem dist_x (a b h : ℝ) : dist (pt a h) (pt b h) = |a - b| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [pt_zero, pt_one, dist_self, Real.dist_eq]
  simp [Real.sqrt_sq_eq_abs]

theorem dist_y (a h k : ℝ) : dist (pt a h) (pt a k) = |h - k| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [pt_zero, pt_one, dist_self, Real.dist_eq]
  simp [Real.sqrt_sq_eq_abs]

/-! ## The runs -/

/-- The distance of the leaders from their base columns at the start. -/
abbrev Off := {d : ℝ // 1 / 4 ≤ d ∧ d ≤ 7 / 25}

theorem off_l {e : ℝ} (h1 : 0 ≤ e) (h2 : e < 1 / 3) : |(-3 + e) + 3| < 1 / 3 := by
  rw [show -3 + e + 3 = e by ring, abs_of_nonneg h1]; exact h2

theorem off_r {e : ℝ} (h1 : 0 ≤ e) (h2 : e < 1 / 3) : |(2 - e) - 2| < 1 / 3 := by
  rw [show 2 - e - 2 = -e by ring, abs_neg, abs_of_nonneg h1]; exact h2

/-- The start: all followers on one row, the leaders `skewH` lower, at `d` from their base columns, inwards. -/
def lateW (d : Off) : SepWorld :=
  ⟨⟨6, 2, col6, cexPos (gridX (-3 + d.1) (2 - d.1)) (lowY (-skewH) (-skewH))⟩, by show (0 : ℕ) < 6; decide,
    cexPos_inj (framedIn (off_l (by linarith [d.2.1]) (by linarith [d.2.2]))
      (off_r (by linarith [d.2.1]) (by linarith [d.2.2]))).mono, by
    show ∀ i : Fin 6, ∃ j, j ≠ i ∧ col6 j = col6 i
    decide⟩

/-- The event runs of the second revision on this world, for the minimum move `δ`. -/
abbrev LateRun (δ : ℝ) (d : Off) := SepERun (axesAt δ) program (lateW d).1 (lateW d).junk

/-- The state `s` occurs in a run from the start with frames of the axes, after `K` epochs in which,
and after which, the robots of `M` have completed one more cycle. -/
def Occurs (δ : ℝ) (d : Off) (K : ℕ) (M : Finset (Fin 6)) (s : CexState δ) : Prop :=
  ∃ r : LateRun δ d, r.c₀ = startConf (axesAt δ) (lateW d).1 ∧
    (∀ t, FramesOk (framesValue (axesAt δ).frames) (r.adv t)) ∧
    ∃ N0 N, r.EpochsBetween K 0 N0 ∧ N0 ≤ N ∧ r.state N = s ∧
      ∀ i ∈ M, ∃ a b, N0 ≤ a ∧ a ≤ b ∧ b < N ∧ r.Looks a i ∧ r.Completes b i

theorem Occurs.congr {δ : ℝ} {d : Off} {K : ℕ} {M : Finset (Fin 6)} {s s' : CexState δ}
    (h : Occurs δ d K M s) (e : s' = s) : Occurs δ d K M s' := e ▸ h

theorem Occurs.forget {δ : ℝ} {d : Off} {K : ℕ} {M : Finset (Fin 6)} {s : CexState δ}
    (h : Occurs δ d K M s) : Occurs δ d K ∅ s := by
  obtain ⟨r, h0, hf, N0, N, h1, h2, h3, -⟩ := h
  exact ⟨r, h0, hf, N0, N, h1, h2, h3, by simp⟩

/-- When all robots have completed a cycle, one more epoch is finished. -/
theorem Occurs.epoch {δ : ℝ} {d : Off} {K : ℕ} {s : CexState δ} (h : Occurs δ d K Finset.univ s) :
    Occurs δ d (K + 1) ∅ s := by
  obtain ⟨r, h0, hf, N0, N, h1, h2, h3, h4⟩ := h
  exact ⟨r, h0, hf, N, N, epochs_snoc ⟨h2, fun i => h4 i (Finset.mem_univ i)⟩ h1, le_rfl, h3,
    by simp⟩

section glued

variable {δ : ℝ} {d : Off}

/-- The algorithm of the runs. -/
abbrev algo (δ : ℝ) (d : Off) := progAlg (axesAt δ) program 6 2 (lateW d).junk

/-- The paths of the runs. -/
abbrev ways (δ : ℝ) := colouredPaths (axesAt δ) 6 2

theorem glue_keeps (r : LateRun δ d) {K N0 N : ℕ} {M : Finset (Fin 6)} (h1 : r.EpochsBetween K 0 N0)
    (h2 : N0 ≤ N)
    (h4 : ∀ i ∈ M, ∃ a b, N0 ≤ a ∧ a ≤ b ∧ b < N ∧ r.Looks a i ∧ r.Completes b i)
    (e : ℕ → Ev 6 P) (a : ℕ → PlaneAdv 6) (N' : ℕ) (hN : N ≤ N') :
    let g : LateRun δ d := glue (sys := colouredSystem (axesAt δ) 6 2) (alg := algo δ d)
      (paths := ways δ) r N e a
    g.EpochsBetween K 0 N0 ∧
    ∀ i ∈ M, ∃ a b, N0 ≤ a ∧ a ≤ b ∧ b < N' ∧ g.Looks a i ∧ g.Completes b i := by
  intro g
  have hs : ∀ k ≤ N, g.state k = r.state k := glue_state (sys := colouredSystem (axesAt δ) 6 2)
    (alg := algo δ d) (paths := ways δ) r N e a
  have he : ∀ k < N, g.ev k = r.ev k := fun k hk => ite_eq_left hk
  refine ⟨epochs_congr he hs h2 h1, fun i hi => ?_⟩
  obtain ⟨x, y, k1, k2, k3, k4, k5⟩ := h4 i hi
  refine ⟨x, y, k1, k2, by omega, ?_, ?_⟩
  · unfold ERun.Looks; rw [he x (by omega), hs x (by omega)]; exact k4
  · unfold ERun.Completes; rw [he y k3, hs y k3.le]; exact k5

theorem Occurs.step {K : ℕ} {M : Finset (Fin 6)} {s : CexState δ} (h : Occurs δ d K M s) (τ : ℝ)
    (e : Ev 6 P) : Occurs δ d K M (s.run (algo δ d) (ways δ) (stopAdv τ) e) := by
  obtain ⟨r, h0, hf, N0, N, h1, h2, rfl, h4⟩ := h
  obtain ⟨k1, k2⟩ := glue_keeps r h1 h2 h4 (fun _ => e) (fun _ => stopAdv τ) (N + 1) (by omega)
  exact ⟨glue (sys := colouredSystem (axesAt δ) 6 2) (alg := algo δ d) (paths := ways δ) r N
    (fun _ => e) (fun _ => stopAdv τ), h0, glue_adv (sys := colouredSystem (axesAt δ) 6 2) (alg := algo δ d) (paths := ways δ)
    r N _ _ _ hf fun _ => stopAdv_ok δ τ, N0, N + 1, k1, by omega,
    glue_succ (sys := colouredSystem (axesAt δ) 6 2) (alg := algo δ d) (paths := ways δ)
      r N e (stopAdv τ), k2⟩

/-- A complete cycle of a waiting robot. -/
theorem Occurs.turn {K : ℕ} {M : Finset (Fin 6)} {s : CexState δ} (h : Occurs δ d K M s) (τ : ℝ)
    (i : Fin 6) (hi : s.phase i = .idle) {y : P}
    (hy : ((s.run (algo δ d) (ways δ) (stopAdv τ) (.look i)).run (algo δ d) (ways δ) (stopAdv τ)
      (.compute i)).phase i = .moving y) :
    Occurs δ d K (insert i M) (((s.run (algo δ d) (ways δ) (stopAdv τ) (.look i)).run (algo δ d) (ways δ)
      (stopAdv τ) (.compute i)).run (algo δ d) (ways δ) (stopAdv τ) (.arrive i)) := by
  obtain ⟨r, h0, hf, N0, N, h1, h2, rfl, h4⟩ := h
  let e : ℕ → Ev 6 P := fun k => if k = 0 then .look i else if k = 1 then .compute i else .arrive i
  obtain ⟨k1, k2⟩ := glue_keeps r h1 h2 h4 e (fun _ => stopAdv τ) (N + 3) (by omega)
  let g : LateRun δ d := glue (sys := colouredSystem (axesAt δ) 6 2) (alg := algo δ d)
      (paths := ways δ) r N e (fun _ => stopAdv τ)
  have hev : ∀ u, g.ev (N + u) = e u := glue_ev (sys := colouredSystem (axesAt δ) 6 2)
    (alg := algo δ d) (paths := ways δ) r N e _
  have had : ∀ u, g.adv (N + u) = stopAdv τ := fun u => ite_eq_right (by omega)
  have s0 : g.state N = r.state N := glue_state (sys := colouredSystem (axesAt δ) 6 2)
    (alg := algo δ d) (paths := ways δ) r N e _ N le_rfl
  have s1 : g.state (N + 1) = (r.state N).run (algo δ d) (ways δ) (stopAdv τ) (.look i) := by
    show (g.state (N + 0)).run _ _ (g.adv (N + 0)) (g.ev (N + 0)) = _
    rw [hev, had]; exact congrArg (fun s => EState.run (algo δ d) (ways δ) (stopAdv τ) s _) s0
  have s2 : g.state (N + 2) = ((r.state N).run (algo δ d) (ways δ) (stopAdv τ) (.look i)).run
      (algo δ d) (ways δ) (stopAdv τ) (.compute i) := by
    show (g.state (N + 1)).run _ _ (g.adv (N + 1)) (g.ev (N + 1)) = _
    rw [hev, had]; exact congrArg (fun s => EState.run (algo δ d) (ways δ) (stopAdv τ) s _) s1
  have s3 : g.state (N + 3) = (((r.state N).run (algo δ d) (ways δ) (stopAdv τ) (.look i)).run
      (algo δ d) (ways δ) (stopAdv τ) (.compute i)).run (algo δ d) (ways δ) (stopAdv τ)
        (.arrive i) := by
    show (g.state (N + 2)).run _ _ (g.adv (N + 2)) (g.ev (N + 2)) = _
    rw [hev, had]; exact congrArg (fun s => EState.run (algo δ d) (ways δ) (stopAdv τ) s _) s2
  refine ⟨g, h0, glue_adv (sys := colouredSystem (axesAt δ) 6 2) (alg := algo δ d)
    (paths := ways δ) r N _ _ _ hf fun _ => stopAdv_ok δ τ, N0, N + 3, k1, by omega, s3, ?_⟩
  intro j hj
  rcases Finset.mem_insert.1 hj with rfl | hj
  · refine ⟨N, N + 2, h2, by omega, by omega, ⟨hev 0, ?_⟩, hev 2, y, ?_⟩
    · rw [s0]; exact hi
    · rw [s2]; exact hy
  · exact k2 j hj

theorem occurs_admitted {K : ℕ} {M : Finset (Fin 6)} {s : CexState δ} (h : Occurs δ d K M s) :
    ∃ r : LateRun δ d, EAdmitted (axesAt δ) (lateW d).1 r ∧
      ∃ N, r.EpochsBetween K 0 N ∧ r.state N = s := by
  obtain ⟨r, h0, hf, N0, N, h1, h2, rfl, h4⟩ := h
  obtain ⟨k1, -⟩ := glue_keeps r h1 h2 h4 tailEv (fun _ => stopAdv 1) N le_rfl
  exact ⟨glue (sys := colouredSystem (axesAt δ) 6 2) (alg := algo δ d) (paths := ways δ) r N
    tailEv (fun _ => stopAdv 1), ⟨h0, glue_fair (sys := colouredSystem (axesAt δ) 6 2) (alg := algo δ d)
    (paths := ways δ) r N _, glue_adv (sys := colouredSystem (axesAt δ) 6 2) (alg := algo δ d)
    (paths := ways δ) r N _ _ _ hf fun _ => stopAdv_ok δ 1⟩, N, epochs_mono h2 k1,
    glue_state (sys := colouredSystem (axesAt δ) 6 2) (alg := algo δ d) (paths := ways δ)
      r N _ _ N le_rfl⟩

end glued

/-! ## The states of the counterexample -/

/-- The robots can be at `(x, y)` with the pending targets `t`, after `K` epochs. -/
def Reach (δ : ℝ) (d : Off) (K : ℕ) (M : Finset (Fin 6)) (x y : Fin 6 → ℝ) (t : Fin 6 → Option P) : Prop :=
  Occurs δ d K M (stateOf δ x y t)

section states

variable {δ : ℝ} {d : Off} {K : ℕ} {M : Finset (Fin 6)} {x y : Fin 6 → ℝ} {t : Fin 6 → Option P}

/-- *Look* and *Compute* of a waiting robot give it the target `q`. -/
theorem state_look (i : Fin 6) (hi : t i = none) (τ : ℝ) {D q : P}
    (hD : worldDest 1 (cexPos x y i) (sees x y i) = D)
    (hq : q = D ∧ τ = 1 ∨ 0 ≤ τ ∧ τ < 1 ∧ δ ≤ τ * dist (cexPos x y i) D ∧
      q = cexPos x y i + τ • (D - cexPos x y i)) :
    ((stateOf δ x y t).run (algo δ d) (ways δ) (stopAdv τ) (.look i)).run (algo δ d) (ways δ)
      (stopAdv τ) (.compute i) = stateOf δ x y (Function.update t i (some q)) := by
  have hp : (stateOf δ x y t).phase i = .idle := by
    show phaseOf δ (t i) = _
    rw [hi]; rfl
  have hl := program_look δ (stopAdv τ) (fun j => (cexPos x y j, col6 j)) i (stopAdv_ok δ τ)
  have hR : ((stopAdv τ).frames i).R 0 0 = 1 := by simp [stopAdv, compassFrame]
  rw [hR] at hl
  have e := run_look_compute (alg := algo δ d) (paths := ways δ) _ (stopAdv τ) (stopAdv τ) i hp
  refine e.trans (EState.ext' (update_ext rfl fun _ _ => rfl) (update_ext ?_ fun j hj => ?_)).symm
  · show phaseOf δ (Function.update t i (some q) i) = _
    rw [Function.update_self]
    refine congrArg Phase.moving ?_
    rw [← stop_eq hq, ← hD, ← hl]
    rfl
  · show phaseOf δ (Function.update t i (some q) j) = phaseOf δ (t j)
    rw [Function.update_of_ne hj]

theorem state_arrive (i : Fin 6) (a b τ : ℝ) (hi : t i = some (pt a b)) :
    (stateOf δ x y t).run (algo δ d) (ways δ) (stopAdv τ) (.arrive i) =
      stateOf δ (Function.update x i a) (Function.update y i b) (Function.update t i none) := by
  have hp : (stateOf δ x y t).phase i = .moving (pt a b) := by
    show phaseOf δ (t i) = _
    rw [hi]; rfl
  have e := run_arrive (alg := algo δ d) (paths := ways δ) _ (stopAdv τ) i (pt a b) hp
  refine e.trans (EState.ext' (conf_update δ x y t i a b) (update_ext ?_ fun j hj => ?_)).symm
  · show phaseOf δ (Function.update t i none i) = _
    rw [Function.update_self]; rfl
  · show phaseOf δ (Function.update t i none j) = phaseOf δ (t j)
    rw [Function.update_of_ne hj]

theorem Reach.look (h : Reach δ d K M x y t) (i : Fin 6) (hi : t i = none) (τ : ℝ) {D q : P}
    (hD : worldDest 1 (cexPos x y i) (sees x y i) = D)
    (hq : q = D ∧ τ = 1 ∨ 0 ≤ τ ∧ τ < 1 ∧ δ ≤ τ * dist (cexPos x y i) D ∧
      q = cexPos x y i + τ • (D - cexPos x y i)) :
    Reach δ d K M x y (Function.update t i (some q)) :=
  ((Occurs.step h τ (.look i)).step τ (.compute i)).congr (state_look i hi τ hD hq).symm

/-- A moving robot is seen at a point of its way. -/
theorem Reach.progress (h : Reach δ d K M x y t) (i : Fin 6) {z : P} (hi : t i = some z) (a b : ℝ)
    (hq : pt a b ∈ segment ℝ (cexPos x y i) z) :
    Reach δ d K M (Function.update x i a) (Function.update y i b) t := by
  have hp : (stateOf δ x y t).phase i = .moving z := by
    show phaseOf δ (t i) = _
    rw [hi]; rfl
  have h2 := Occurs.step h 1 (.progress i (pt a b))
  have e := run_progress (alg := algo δ d) (paths := ways δ) _ (stopAdv 1) i z (pt a b) hp hq
  exact (h2.congr e.symm).congr (EState.ext' (conf_update δ x y t i a b) rfl)

/-- A moving robot ends its *Move*. -/
theorem Reach.arrive (h : Reach δ d K M x y t) (i : Fin 6) (a b : ℝ) (hi : t i = some (pt a b)) :
    Reach δ d K M (Function.update x i a) (Function.update y i b) (Function.update t i none) :=
  (Occurs.step h 1 (.arrive i)).congr (state_arrive i a b 1 hi).symm

/-- A waiting robot does a complete cycle. -/
theorem Reach.turn (h : Reach δ d K M x y t) (i : Fin 6) (hi : t i = none) (τ : ℝ) {D : P} {a b : ℝ}
    (hD : worldDest 1 (cexPos x y i) (sees x y i) = D)
    (hq : pt a b = D ∧ τ = 1 ∨ 0 ≤ τ ∧ τ < 1 ∧ δ ≤ τ * dist (cexPos x y i) D ∧
      pt a b = cexPos x y i + τ • (D - cexPos x y i)) :
    Reach δ d K (insert i M) (Function.update x i a) (Function.update y i b) t := by
  have e := state_look (δ := δ) (d := d) i hi τ hD hq
  have h' := Occurs.turn h τ i (by show phaseOf δ (t i) = _; rw [hi]; rfl) (y := pt a b) (by
    rw [e]; show phaseOf δ (Function.update t i (some (pt a b)) i) = _
    rw [Function.update_self]; rfl)
  rw [e, state_arrive i a b τ (Function.update_self ..), Function.update_idem, ← hi,
    Function.update_eq_self] at h'
  exact h'

end states

theorem reach_start (δ : ℝ) (d : Off) : Reach δ d 0 ∅ (gridX (-3 + d.1) (2 - d.1))
    (lowY (-skewH) (-skewH)) (fun _ => none) := by
  obtain ⟨r, hr⟩ := exists_admitted (axesAt δ) program (lateW d).1 (lateW d).junk (by show 0 < 6; decide)
  refine ⟨r, hr.1, hr.2.2, 0, 0, le_rfl, le_rfl, ?_, by simp⟩
  show (⟨r.c₀, fun _ => .idle⟩ : CexState δ) = _
  rw [hr.1]
  rfl

section run

variable {δ : ℝ} {d : Off} {K : ℕ} {M : Finset (Fin 6)} {x y x' y' : Fin 6 → ℝ} {t t' : Fin 6 → Option P}

theorem Reach.look' (h : Reach δ d K M x y t) (i : Fin 6) (hi : t i = none) (τ : ℝ) {D q : P}
    (hD : worldDest 1 (cexPos x y i) (sees x y i) = D)
    (hq : q = D ∧ τ = 1 ∨ 0 ≤ τ ∧ τ < 1 ∧ δ ≤ τ * dist (cexPos x y i) D ∧
      q = cexPos x y i + τ • (D - cexPos x y i))
    (ht : t' = Function.update t i (some q)) : Reach δ d K M x y t' := by
  subst ht; exact h.look i hi τ hD hq

theorem Reach.progress' (h : Reach δ d K M x y t) (i : Fin 6) {z : P} (hi : t i = some z) (a b : ℝ)
    (hq : pt a b ∈ segment ℝ (cexPos x y i) z) (hx : x' = Function.update x i a)
    (hy : y' = Function.update y i b) : Reach δ d K M x' y' t := by
  subst hx hy; exact h.progress i hi a b hq

theorem Reach.arrive' (h : Reach δ d K M x y t) (i : Fin 6) (a b : ℝ) (hi : t i = some (pt a b))
    (hx : x' = Function.update x i a) (hy : y' = Function.update y i b)
    (ht : t' = Function.update t i none) : Reach δ d K M x' y' t' := by
  subst hx hy ht; exact h.arrive i a b hi

/-- A robot that stays does a complete cycle. -/
theorem Reach.rest (h : Reach δ d K M x y t) (i : Fin 6) (hi : t i = none)
    (hD : worldDest 1 (cexPos x y i) (sees x y i) = cexPos x y i) : Reach δ d K (insert i M) x y t := by
  have := h.turn i hi 1 (a := x i) (b := y i) hD (.inl ⟨rfl, rfl⟩)
  rwa [Function.update_eq_self, Function.update_eq_self] at this

theorem back0 {e e' : ℝ} (h1 : 1 / 4 ≤ e) (h2 : e ≤ 7 / 25) (h1' : 1 / 4 ≤ e') (h2' : e' ≤ 7 / 25) :
    worldDest 1 (cexPos (gridX (-3 + e) (2 - e')) (lowY (-skewH) (-skewH)) 0)
      (sees (gridX (-3 + e) (2 - e')) (lowY (-skewH) (-skewH)) 0) = pt (-3) (-skewH) := by
  have hne : -skewH ≠ 0 := by linarith [skewH_pos]
  have e1 : |-3 + e + 1 / 2 - -(1 * (5 / 2))| = e := by
    rw [show -3 + e + 1 / 2 - -(1 * (5 / 2)) = e by ring, abs_of_pos (by linarith)]
  have e2 : |2 - e' + 1 / 2 - 1 * (5 / 2)| = e' := by
    rw [show 2 - e' + 1 / 2 - 1 * (5 / 2) = -e' by ring, abs_neg, abs_of_pos (by linarith)]
  rw [dest0 (off_l (by linarith) (by linarith)) (off_r (by linarith) (by linarith)) (g := skewH) (by ring)
    (.inl hne) (back (.inl rfl) (by rwa [e1]) (by rwa [e1]) (by rwa [e2]) (by rwa [e2]))]
  exact congrArg₂ pt (by norm_num) (by ring)

theorem back5 {e e' : ℝ} (h1 : 1 / 4 ≤ e) (h2 : e ≤ 7 / 25) (h1' : 1 / 4 ≤ e') (h2' : e' ≤ 7 / 25) :
    worldDest 1 (cexPos (gridX (-3 + e) (2 - e')) (lowY (-skewH) (-skewH)) 5)
      (sees (gridX (-3 + e) (2 - e')) (lowY (-skewH) (-skewH)) 5) = pt 2 (-skewH) := by
  have hne : -skewH ≠ 0 := by linarith [skewH_pos]
  have e1 : |-3 + e + 1 / 2 - -1 * (5 / 2)| = e := by
    rw [show -3 + e + 1 / 2 - -1 * (5 / 2) = e by ring, abs_of_pos (by linarith)]
  have e2 : |2 - e' + 1 / 2 - -(-1 * (5 / 2))| = e' := by
    rw [show 2 - e' + 1 / 2 - -(-1 * (5 / 2)) = -e' by ring, abs_neg, abs_of_pos (by linarith)]
  rw [dest5 (off_l (by linarith) (by linarith)) (off_r (by linarith) (by linarith)) (g := skewH) (by ring)
    (.inl hne) (back (.inr rfl) (by rwa [e2]) (by rwa [e2]) (by rwa [e1]) (by rwa [e1]))]
  exact congrArg₂ pt (by norm_num) (by ring)

/-- A step of length `δ` towards a target at the same height. -/
theorem step_x {δ a b c h : ℝ} (h0 : 0 < δ) (hc : δ < |b - a|) (e : c = a + δ / |b - a| * (b - a)) :
    0 ≤ δ / |b - a| ∧ δ / |b - a| < 1 ∧ δ ≤ δ / |b - a| * dist (pt a h) (pt b h) ∧
      pt c h = pt a h + (δ / |b - a|) • (pt b h - pt a h) := by
  have hp : 0 < |b - a| := h0.trans hc
  refine ⟨by positivity, (div_lt_one hp).2 hc, ?_, ?_⟩
  · rw [dist_x, abs_sub_comm a b, div_mul_cancel₀ _ hp.ne']
  · symm
    apply eq_pt
    · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, pt_zero]; exact e.symm
    · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, pt_one]; ring

/-- **The delay**: both leaders go back in steps of `δ`, all others look and stay.  So `k` epochs pass. -/
theorem reach_late (h0 : 0 < δ) : ∀ k : ℕ, 1 / 4 ≤ d.1 - k * δ →
    Reach δ d k ∅ (gridX (-3 + (d.1 - k * δ)) (2 - (d.1 - k * δ))) (lowY (-skewH) (-skewH)) (fun _ => none)
  | 0, _ => by
    have e : d.1 - ((0 : ℕ) : ℝ) * δ = d.1 := by push_cast; ring
    rw [e]; exact reach_start δ d
  | k + 1, hk => by
    have hk' : d.1 - ((k + 1 : ℕ) : ℝ) * δ = d.1 - k * δ - δ := by push_cast; ring
    rw [hk'] at hk ⊢
    have h := reach_late h0 k (by linarith)
    have hle : d.1 - k * δ ≤ 7 / 25 := by
      have : 0 ≤ (k : ℝ) * δ := by positivity
      linarith [d.2.2]
    generalize d.1 - k * δ = e at h hk hle ⊢
    have hne : -skewH ≠ 0 := by linarith [skewH_pos]
    have a0 : |(-3 : ℝ) - (-3 + e)| = e := by
      rw [show (-3 : ℝ) - (-3 + e) = -e by ring, abs_neg, abs_of_pos (by linarith)]
    have a5 : |(2 : ℝ) - (2 - e)| = e := by
      rw [show (2 : ℝ) - (2 - e) = e by ring, abs_of_pos (by linarith)]
    have hep : e ≠ 0 := by linarith
    have r1 := h.turn 0 rfl _ (a := -3 + (e - δ)) (b := -skewH)
      (back0 (by linarith) hle (by linarith) hle)
      (.inr (step_x (a := -3 + e) (b := -3) (c := -3 + (e - δ)) (h := -skewH) h0 (by rw [a0]; linarith)
        (by rw [a0]; field_simp; ring)))
    have x1 : Function.update (gridX (-3 + e) (2 - e)) 0 (-3 + (e - δ)) = gridX (-3 + (e - δ)) (2 - e) := by
      funext j; fin_cases j <;> rfl
    have y1 : Function.update (lowY (-skewH) (-skewH)) 0 (-skewH) = lowY (-skewH) (-skewH) := by
      funext j; fin_cases j <;> rfl
    rw [x1, y1] at r1
    have r2 := r1.turn 5 rfl _ (a := 2 - (e - δ)) (b := -skewH)
      (back5 hk (by linarith) (by linarith) hle)
      (.inr (step_x (a := 2 - e) (b := 2) (c := 2 - (e - δ)) (h := -skewH) h0 (by rw [a5]; linarith)
        (by rw [a5]; field_simp; ring)))
    have x2 : Function.update (gridX (-3 + (e - δ)) (2 - e)) 5 (2 - (e - δ)) =
        gridX (-3 + (e - δ)) (2 - (e - δ)) := by
      funext j; fin_cases j <;> rfl
    have y2 : Function.update (lowY (-skewH) (-skewH)) 5 (-skewH) = lowY (-skewH) (-skewH) := by
      funext j; fin_cases j <;> rfl
    rw [x2, y2] at r2
    have st := fun (i : Fin 6) (i0 : i ≠ 0) (i5 : i ≠ 5) =>
      stay (e := e - δ) hk (by linarith) hne i0 i5
    have r3 := (((r2.rest 1 rfl (st 1 (by decide) (by decide))).rest 2 rfl (st 2 (by decide) (by decide))).rest
      3 rfl (st 3 (by decide) (by decide))).rest 4 rfl (st 4 (by decide) (by decide))
    have hM : (insert 4 (insert 3 (insert 2 (insert 1 (insert 5 (insert 0 ∅))))) : Finset (Fin 6)) =
        Finset.univ := by decide
    rw [hM] at r3
    exact Occurs.epoch r3

/-- The pending target of the slow robot. -/
def slowV (v : ℝ) : Fin 6 → Option P := ![none, none, none, some (pt (1 / 10) v), none, none]

/-- **The breach**: the robots come to the equidistant row with spacing `1`, and robot `3` still has the target
`1/10`, from the moment when the left leader was `1/4` off its base. -/
theorem reach_breach (hδ : δ ≤ 1 / 1000) (hr : Reach δ d K ∅ (gridX (-3 + 1 / 4) (2 - 1 / 4))
    (lowY (-skewH) (-skewH)) (fun _ => none)) :
    Reach δ d K ∅ (rowX 0 1) (lev (-(1 / 6))) (slowV (-(1 / 6))) := by
  have h0 := skewH_pos
  have h3 := skewH_lt
  have hne : -skewH ≠ 0 := by linarith
  have base_l : |(-3 : ℝ) + 3| < 1 / 3 := by norm_num
  have base_r : |(2 : ℝ) - 2| < 1 / 3 := by norm_num
  have six_l : |(-3 + 1 / 6 : ℝ) + 3| < 1 / 3 := off_l (by norm_num) (by norm_num)
  have six_r : |(2 - 1 / 6 : ℝ) - 2| < 1 / 3 := off_r (by norm_num) (by norm_num)
  -- the leaders look and go back
  have g1 := hr.look' 0 rfl 1 (q := pt (-3) (-skewH))
    (t' := ![some (pt (-3) (-skewH)), none, none, none, none, none])
    (back0 le_rfl (by norm_num) le_rfl (by norm_num)) (.inl ⟨rfl, rfl⟩) (by funext j; fin_cases j <;> rfl)
  have g2 := g1.look' 5 rfl 1 (q := pt 2 (-skewH))
    (t' := ![some (pt (-3) (-skewH)), none, none, none, none, some (pt 2 (-skewH))])
    (back5 le_rfl (by norm_num) le_rfl (by norm_num)) (.inl ⟨rfl, rfl⟩) (by funext j; fin_cases j <;> rfl)
  -- they pass the signal points for the second columns
  have g3 := g2.progress' 0 rfl (-3 + 1 / 6) (-skewH) (x' := gridX (-3 + 1 / 6) (2 - 1 / 4))
    (y' := lowY (-skewH) (-skewH))
    (on_way (β := 1 / 3) (by norm_num) (by norm_num)
      (by show (-3 + 1 / 6 : ℝ) = -3 + 1 / 4 + 1 / 3 * (-3 - (-3 + 1 / 4)); norm_num)
      (by show -skewH = -skewH + 1 / 3 * (-skewH - -skewH); ring))
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)
  have g4 := g3.progress' 5 rfl (2 - 1 / 6) (-skewH)
    (x' := gridX (-3 + 1 / 6) (2 - 1 / 6)) (y' := lowY (-skewH) (-skewH))
    (on_way (β := 1 / 3) (by norm_num) (by norm_num)
      (by show (2 - 1 / 6 : ℝ) = 2 - 1 / 4 + 1 / 3 * (2 - (2 - 1 / 4)); norm_num)
      (by show -skewH = -skewH + 1 / 3 * (-skewH - -skewH); ring))
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)
  -- the second columns look; each follower will be stopped at the height `-1/6`
  have x1 : ∀ l r : ℝ, gridX l r 1 = -2 := fun _ _ => rfl
  have x2 : ∀ l r : ℝ, gridX l r 2 = -1 := fun _ _ => rfl
  have x3 : ∀ l r : ℝ, gridX l r 3 = 0 := fun _ _ => rfl
  have x4 : ∀ l r : ℝ, gridX l r 4 = 1 := fun _ _ => rfl
  have hfall : ∀ a : ℝ, (0 : ℝ) ≤ 1 / 15 ∧ (1 / 15 : ℝ) < 1 ∧
      δ ≤ 1 / 15 * dist (pt a 0) (pt a (-(5 / 2))) ∧
      pt a (-(1 / 6)) = pt a 0 + (1 / 15 : ℝ) • (pt a (-(5 / 2)) - pt a 0) := by
    intro a
    refine ⟨by norm_num, by norm_num, ?_, ?_⟩
    · rw [dist_y, show (0 : ℝ) - -(5 / 2) = 5 / 2 by ring, abs_of_pos (by norm_num)]; linarith
    · symm
      apply eq_pt
      · simp
      · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, pt_one]; norm_num
  have g5 := g4.look' 2 rfl (1 / 15) (D := pt (-1) (-(5 / 2))) (q := pt (-1) (-(1 / 6)))
    (t' := ![some (pt (-3) (-skewH)), none, some (pt (-1) (-(1 / 6))), none, none, some (pt 2 (-skewH))])
    (dest_heed six_l six_r hne (i := 2) (by decide) (.inl rfl) (.inr (by rw [x2]; norm_num)) (by
      rw [ite_eq_left rfl, x2, show (-1 + 1 / 2 : ℝ) = -(1 * (1 / 2)) by norm_num, sig_far2 (.inl rfl)]
      exact Prod.ext (by norm_num) (by simp)))
    (.inr (hfall (-1))) (by funext j; fin_cases j <;> rfl)
  have g6 := g5.look' 3 rfl (1 / 15) (D := pt 0 (-(5 / 2))) (q := pt 0 (-(1 / 6)))
    (t' := ![some (pt (-3) (-skewH)), none, some (pt (-1) (-(1 / 6))), some (pt 0 (-(1 / 6))), none,
      some (pt 2 (-skewH))])
    (dest_heed six_l six_r hne (i := 3) (by decide) (.inr rfl) (.inr (by rw [x3]; norm_num)) (by
      rw [ite_eq_right (by norm_num), x3, show (0 + 1 / 2 : ℝ) = -(-1 * (1 / 2)) by norm_num,
        sig_far2 (.inr rfl)]
      exact Prod.ext (by norm_num) (by simp)))
    (.inr (hfall 0)) (by funext j; fin_cases j <;> rfl)
  -- the leaders arrive at their bases
  have g7 := g6.arrive' 0 (-3) (-skewH) rfl (x' := gridX (-3) (2 - 1 / 6)) (y' := lowY (-skewH) (-skewH))
    (t' := ![none, none, some (pt (-1) (-(1 / 6))), some (pt 0 (-(1 / 6))), none, some (pt 2 (-skewH))])
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)
  have g8 := g7.arrive' 5 2 (-skewH) rfl (x' := gridX (-3) 2) (y' := lowY (-skewH) (-skewH))
    (t' := ![none, none, some (pt (-1) (-(1 / 6))), some (pt 0 (-(1 / 6))), none, none])
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)
  -- they go up and are stopped at the height of the nearest followers
  have P3 : Pair 1 (-(1 * (5 / 2))) (2 + 1 / 2) := ⟨.inl rfl, .inl rfl, .inl (by norm_num)⟩
  have P4 : Pair (-1) (-(-1 * (5 / 2))) (-3 + 1 / 2) := ⟨.inr rfl, .inl rfl, .inl (by norm_num)⟩
  have hpos : 0 < skewH + 5 / 2 := by linarith
  have hτ : ∀ a : ℝ, 0 ≤ skewH / (skewH + 5 / 2) ∧ skewH / (skewH + 5 / 2) < 1 ∧
      δ ≤ skewH / (skewH + 5 / 2) * dist (pt a (-skewH)) (pt a (5 / 2)) ∧
      pt a 0 = pt a (-skewH) + (skewH / (skewH + 5 / 2)) • (pt a (5 / 2) - pt a (-skewH)) := by
    intro a
    refine ⟨by positivity, by rw [div_lt_one hpos]; linarith, ?_, ?_⟩
    · rw [dist_y, show -skewH - 5 / 2 = -(skewH + 5 / 2) by ring, abs_neg, abs_of_pos hpos,
        div_mul_cancel₀ _ hpos.ne']; linarith
    · refine AxisMap.ext_P (by simp) ?_
      simp only [pt_one, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      field_simp
      ring
  have g9 := g8.look' 0 rfl (skewH / (skewH + 5 / 2)) (D := pt (-3) (5 / 2)) (q := pt (-3) 0)
    (t' := ![some (pt (-3) 0), none, some (pt (-1) (-(1 / 6))), some (pt 0 (-(1 / 6))), none, none])
    ((dest0 base_l base_r (g := skewH) (by ring) (.inl hne)
      (by have := P3.climb (by norm_num); rwa [show (-(1 * (5 / 2)) : ℝ) = -3 + 1 / 2 by norm_num] at this)).trans
        (congrArg₂ pt (by norm_num) (by ring)))
    (.inr (hτ (-3))) (by funext j; fin_cases j <;> rfl)
  have g10 := g9.look' 5 rfl (skewH / (skewH + 5 / 2)) (D := pt 2 (5 / 2)) (q := pt 2 0)
    (t' := ![some (pt (-3) 0), none, some (pt (-1) (-(1 / 6))), some (pt 0 (-(1 / 6))), none, some (pt 2 0)])
    ((dest5 base_l base_r (g := skewH) (by ring) (.inl hne)
      (by have := P4.climb (by norm_num); rwa [show (-(-1 * (5 / 2)) : ℝ) = 2 + 1 / 2 by norm_num] at this)).trans
        (congrArg₂ pt (by norm_num) (by ring)))
    (.inr (hτ 2)) (by funext j; fin_cases j <;> rfl)
  have g11 := g10.arrive' 0 (-3) 0 rfl (x' := gridX (-3) 2) (y' := lowY 0 (-skewH))
    (t' := ![none, none, some (pt (-1) (-(1 / 6))), some (pt 0 (-(1 / 6))), none, some (pt 2 0)])
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)
  have g12 := g11.arrive' 5 2 0 rfl (x' := gridX (-3) 2) (y' := lowY 0 0)
    (t' := ![none, none, some (pt (-1) (-(1 / 6))), some (pt 0 (-(1 / 6))), none, none])
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)
  -- they signal to the nearest followers
  have g13 := g12.look' 0 rfl 1 (q := pt (-3 + skewH) (-(1 / 6)))
    (t' := ![some (pt (-3 + skewH) (-(1 / 6))), none, some (pt (-1) (-(1 / 6))), some (pt 0 (-(1 / 6))),
      none, none])
    (dest0 base_l base_r (g := 0) (by ring) (.inr ⟨rfl, rfl⟩)
      (by have := P3.signal (by norm_num); rwa [show (-(1 * (5 / 2)) : ℝ) = -3 + 1 / 2 by norm_num] at this))
    (.inl ⟨congrArg₂ pt (by ring) (by ring), rfl⟩) (by funext j; fin_cases j <;> rfl)
  have g14 := g13.look' 5 rfl 1 (q := pt (2 - skewH) (-(1 / 6)))
    (t' := ![some (pt (-3 + skewH) (-(1 / 6))), none, some (pt (-1) (-(1 / 6))), some (pt 0 (-(1 / 6))),
      none, some (pt (2 - skewH) (-(1 / 6)))])
    (dest5 base_l base_r (g := 0) (by ring) (.inr ⟨rfl, rfl⟩)
      (by have := P4.signal (by norm_num); rwa [show (-(-1 * (5 / 2)) : ℝ) = 2 + 1 / 2 by norm_num] at this))
    (.inl ⟨congrArg₂ pt (by ring) (by ring), rfl⟩) (by funext j; fin_cases j <;> rfl)
  have g15 := g14.arrive' 0 (-3 + skewH) (-(1 / 6)) rfl (x' := gridX (-3 + skewH) 2)
    (y' := lowY (-(1 / 6)) 0)
    (t' := ![none, none, some (pt (-1) (-(1 / 6))), some (pt 0 (-(1 / 6))), none,
      some (pt (2 - skewH) (-(1 / 6)))])
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)
  have g16 := g15.arrive' 5 (2 - skewH) (-(1 / 6)) rfl
    (x' := gridX (-3 + skewH) (2 - skewH)) (y' := lowY (-(1 / 6)) (-(1 / 6)))
    (t' := ![none, none, some (pt (-1) (-(1 / 6))), some (pt 0 (-(1 / 6))), none, none])
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)
  -- the nearest followers look
  have g17 := g16.look' 1 rfl (1 / 15) (D := pt (-2) (-(5 / 2))) (q := pt (-2) (-(1 / 6)))
    (t' := ![none, some (pt (-2) (-(1 / 6))), some (pt (-1) (-(1 / 6))), some (pt 0 (-(1 / 6))), none, none])
    (dest_heed skew_l skew_r (by norm_num) (i := 1) (by decide) (.inl rfl) (.inl (by rw [x1]; norm_num)) (by
      rw [ite_eq_left rfl, x1, show (-2 + 1 / 2 : ℝ) = -(1 * (3 / 2)) by norm_num, sig_near2 (.inl rfl)]
      exact Prod.ext (by ring) (by norm_num)))
    (.inr (hfall (-2))) (by funext j; fin_cases j <;> rfl)
  have g18 := g17.look' 4 rfl (1 / 15) (D := pt 1 (-(5 / 2))) (q := pt 1 (-(1 / 6)))
    (t' := ![none, some (pt (-2) (-(1 / 6))), some (pt (-1) (-(1 / 6))), some (pt 0 (-(1 / 6))),
      some (pt 1 (-(1 / 6))), none])
    (dest_heed skew_l skew_r (by norm_num) (i := 4) (by decide) (.inr rfl) (.inl (by rw [x4]; norm_num)) (by
      rw [ite_eq_right (by norm_num), x4, show (1 + 1 / 2 : ℝ) = -(-1 * (3 / 2)) by norm_num,
        sig_near2 (.inr rfl)]
      exact Prod.ext (by ring) (by norm_num)))
    (.inr (hfall 1)) (by funext j; fin_cases j <;> rfl)
  -- the followers of the second columns come down to the height of the leaders, which now go back
  have g19 := g18.arrive' 2 (-1) (-(1 / 6)) rfl (x' := gridX (-3 + skewH) (2 - skewH))
    (y' := ![-(1 / 6), 0, -(1 / 6), 0, 0, -(1 / 6)])
    (t' := ![none, some (pt (-2) (-(1 / 6))), none, some (pt 0 (-(1 / 6))), some (pt 1 (-(1 / 6))), none])
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)
  have g20 := g19.arrive' 3 0 (-(1 / 6)) rfl (x' := gridX (-3 + skewH) (2 - skewH)) (y' := midY)
    (t' := ![none, some (pt (-2) (-(1 / 6))), none, none, some (pt 1 (-(1 / 6))), none])
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)
  have g21 := g20.look' 0 rfl 1 (q := pt (-3) (-(1 / 6)))
    (t' := ![some (pt (-3) (-(1 / 6))), some (pt (-2) (-(1 / 6))), none, none, some (pt 1 (-(1 / 6))), none])
    (return_step (i2 := 2) ((base6 _).2 (.inr rfl)) (.inl ⟨rfl, rfl, rfl⟩))
    (.inl ⟨congrArg₂ pt (by norm_num) rfl, rfl⟩) (by funext j; fin_cases j <;> rfl)
  have g22 := g21.look' 5 rfl 1 (q := pt 2 (-(1 / 6)))
    (t' := ![some (pt (-3) (-(1 / 6))), some (pt (-2) (-(1 / 6))), none, none, some (pt 1 (-(1 / 6))),
      some (pt 2 (-(1 / 6)))])
    (return_step (i2 := 3) ((base6 _).2 (.inl rfl)) (.inr ⟨rfl, rfl, rfl⟩))
    (.inl ⟨congrArg₂ pt (by norm_num) rfl, rfl⟩) (by funext j; fin_cases j <;> rfl)
  -- the nearest followers come down: a row inside the frame
  have g23 := g22.arrive' 1 (-2) (-(1 / 6)) rfl (x' := gridX (-3 + skewH) (2 - skewH))
    (y' := ![-(1 / 6), -(1 / 6), -(1 / 6), -(1 / 6), 0, -(1 / 6)])
    (t' := ![some (pt (-3) (-(1 / 6))), none, none, none, some (pt 1 (-(1 / 6))), some (pt 2 (-(1 / 6)))])
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)
  have g24 := g23.arrive' 4 1 (-(1 / 6)) rfl (x' := gridX (-3 + skewH) (2 - skewH)) (y' := lev (-(1 / 6)))
    (t' := ![some (pt (-3) (-(1 / 6))), none, none, none, none, some (pt 2 (-(1 / 6)))])
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)
  -- the right leader arrives; the left one is seen at `1/4`, and robot `3` looks
  have g25 := g24.arrive' 5 2 (-(1 / 6)) rfl (x' := gridX (-3 + skewH) 2) (y' := lev (-(1 / 6)))
    (t' := ![some (pt (-3) (-(1 / 6))), none, none, none, none, none])
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)
  have g26 := g25.progress' 0 rfl (-3 + 1 / 4) (-(1 / 6)) (x' := gridX (-3 + 1 / 4) 2)
    (y' := lev (-(1 / 6)))
    (on_way (β := 1 - 1 / (4 * skewH)) (by rw [sub_nonneg, div_le_one (by linarith)]; linarith)
      (by have : 0 < 1 / (4 * skewH) := by positivity
          linarith)
      (by show (-3 + 1 / 4 : ℝ) = -3 + skewH + (1 - 1 / (4 * skewH)) * (-3 - (-3 + skewH))
          field_simp; ring)
      (by show (-(1 / 6) : ℝ) = -(1 / 6) + (1 - 1 / (4 * skewH)) * (-(1 / 6) - -(1 / 6)); ring))
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)
  have hm := (framedIn (off_l (e := 1 / 4) (by norm_num) (by norm_num)) base_r).mono
  have l3 := dest_line hm (-(1 / 6)) 3 (z := 1 / 10) (by
      rintro ⟨α, c, h⟩
      have h0 : (-3 + 1 / 4 : ℝ) = c + α * (((0 : Fin 6) : ℕ) - 5 / 2) := h 0
      have h1 : (-2 : ℝ) = c + α * (((1 : Fin 6) : ℕ) - 5 / 2) := h 1
      have h2 : (-1 : ℝ) = c + α * (((2 : Fin 6) : ℕ) - 5 / 2) := h 2
      norm_num at h0 h1 h2
      linarith)
    (by show 5 * (1 / 10 : ℝ) = (5 - ((3 : Fin 6) : ℕ)) * (-3 + 1 / 4) + ((3 : Fin 6) : ℕ) * 2
        norm_num)
    (by intro j hj; fin_cases j <;> simp at hj ⊢ <;> norm_num [gridX, Matrix.cons_val])
    (by intro j hj; fin_cases j <;> simp at hj ⊢ <;> norm_num [gridX, Matrix.cons_val])
  have g27 := g26.look' 3 rfl 1 l3 (.inl ⟨rfl, rfl⟩)
    (t' := ![some (pt (-3) (-(1 / 6))), none, none, some (pt (1 / 10) (-(1 / 6))), none, none])
    (by funext j; fin_cases j <;> rfl)
  exact g27.arrive' 0 (-3) (-(1 / 6)) rfl
    (by funext j; fin_cases j <;> norm_num [rowX, gridX, Function.update, Matrix.cons_val])
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)

/-! ## The cycle, for the second revision -/

set_option linter.unusedSimpArgs false in
set_option linter.unnecessarySeqFocus false in
/-- **One cycle of the second revision**: from the row with spacing `a` around `s` to the row with
spacing `19/20 a` around `s + a/2500`; the slow robot keeps its old target. -/
theorem Reach.cycle {s a v : ℝ} (hr : Reach δ d K ∅ (rowX s a) (lev v) (slowV v)) (ha : 0 < a)
    (hz : s + a / 2500 ≤ 1 / 10) (hδ : δ ≤ 249 / 2500 * a) :
    Reach δ d K ∅ (rowX (s + a / 2500) (19 / 20 * a)) (lev v) (slowV v) := by
  set s' := s + a / 2500 with hs'
  set a' := 19 / 20 * a with ha'
  have hC : 1 / 6 ≤ skewH := by linarith [skewH_pos]
  have hD : (0 : ℝ) < 1 / 6 := by norm_num
  obtain ⟨τ0, v0, hv0, t0, t0', td0, tq0⟩ := stop_on_way (δ := δ) (a := a) (d := 94 / 625) (e := 1)
    (x0 := s - 3 * a) (v := v) hC hD ha (by norm_num) (by norm_num) (.inl rfl) (by linarith)
  obtain ⟨τ5, v5, hv5, t5, t5', td5, tq5⟩ := stop_on_way (δ := δ) (a := a) (d := 249 / 2500)
    (e := -1) (x0 := s + 2 * a) (v := v) hC hD ha (by norm_num) (by norm_num) (.inr rfl) (by linarith)
  have x0e : s - 3 * a + 1 * (94 / 625 * a) = s' - 3 * a' := by rw [hs', ha']; ring
  have x5e : s + 2 * a + -1 * (249 / 2500 * a) = s' + 2 * a' := by rw [hs', ha']; ring
  rw [x0e] at tq0
  rw [x5e] at tq5
  -- the leaders look and are stopped on the way
  have r1 := hr.look 0 rfl τ0 (row_look0 ha v) (q := pt (s' - 3 * a') v0) (.inr ⟨t0, t0', td0, tq0⟩)
  have r2 := r1.look 5 rfl τ5 (row_look5 ha v) (q := pt (s' + 2 * a') v5) (.inr ⟨t5, t5', td5, tq5⟩)
  have r3 := (r2.arrive 0 _ _ rfl).arrive 5 _ _ rfl
  -- the slow robot is seen a little further
  have r4 := r3.progress 3 (z := pt (1 / 10) v) rfl s' v
    (segment_lev (p := s) (by rw [hs']; linarith) hz)
  have ex : (Function.update (Function.update (Function.update (rowX s a) 0 (s' - 3 * a')) 5
      (s' + 2 * a')) 3 s') = bentX s a s' a' := by
    funext j; fin_cases j <;> rfl
  have ey : (Function.update (Function.update (Function.update (lev v) 0 v0) 5 v5) 3 v) =
      ![v0, v, v, v, v, v5] := by
    funext j; fin_cases j <;> rfl
  have et : (Function.update (Function.update (Function.update (Function.update (slowV v) 0
      (some (pt (s' - 3 * a') v0))) 5 (some (pt (s' + 2 * a') v5))) 0 none) 5 none) = (slowV v) := by
    funext j; fin_cases j <;> rfl
  rw [ex, ey, et] at r4
  have hm := bentX_mono (s := s) ha hs' ha'
  have hng := bentX_uneven (s := s) (a' := a') ha hs'
  have hy : ∀ j, (![v0, v, v, v, v, v5] : Fin 6 → ℝ) j ≤ v := by
    intro j; fin_cases j
    · exact hv0.le
    · exact le_rfl
    · exact le_rfl
    · exact le_rfl
    · exact le_rfl
    · exact hv5.le
  have hnf : ∀ i, ¬ ∃ α c, InFrame 6 α c (pos (cexPos (bentX s a s' a') ![v0, v, v, v, v, v5] i)
      (sees (bentX s a s' a') ![v0, v, v, v, v, v5] i)) := by
    rintro i ⟨α, c, h, -⟩; exact hng ⟨α, c, frame_gaps hm h⟩
  -- the leaders rise to the row
  have r5 := r4.look 0 rfl 1 (D := pt (bentX s a s' a' 0) v) (dest_rise hm 0 1 0 hv0 hy (hnf 0)) (.inl ⟨rfl, rfl⟩)
  have r6 := r5.look 5 rfl 1 (D := pt (bentX s a s' a' 5) v) (dest_rise hm 5 1 0 hv0 hy (hnf 5)) (.inl ⟨rfl, rfl⟩)
  have r7 := (r6.arrive 0 (bentX s a s' a' 0) v rfl).arrive 5 (bentX s a s' a' 5) v rfl
  have ex2 : (Function.update (Function.update (bentX s a s' a') 0 (bentX s a s' a' 0)) 5
      (bentX s a s' a' 5)) = bentX s a s' a' := by
    funext j; fin_cases j <;> rfl
  have ey2 : (Function.update (Function.update (![v0, v, v, v, v, v5] : Fin 6 → ℝ) 0 v) 5 v) =
      lev v := by
    funext j; fin_cases j <;> rfl
  have et2 : (Function.update (Function.update (Function.update (Function.update (slowV v) 0
      (some (pt (bentX s a s' a' 0) v))) 5 (some (pt (bentX s a s' a' 5) v))) 0 none) 5 none) =
      (slowV v) := by
    funext j; fin_cases j <;> rfl
  rw [ex2, ey2, et2] at r7
  -- the three other followers go to the equidistant places
  have hne : ¬ ∃ α c : ℝ, ∀ k : Fin 6, bentX s a s' a' k = c + α * (k - 5 / 2) := by
    rintro ⟨α, c, h⟩; exact hng ⟨α, c, fun k _ _ => h k⟩
  have b0 : bentX s a s' a' 0 = s' - 3 * a' := rfl
  have b1 : bentX s a s' a' 1 = s - 2 * a := rfl
  have b2 : bentX s a s' a' 2 = s - a := rfl
  have b3 : bentX s a s' a' 3 = s' := rfl
  have b4 : bentX s a s' a' 4 = s + a := rfl
  have b5 : bentX s a s' a' 5 = s' + 2 * a' := rfl
  have l1 := dest_line hm v 1 hne (z := s' - 2 * a')
    (by rw [b0, b5]; norm_num; ring)
    (by intro j hj; fin_cases j <;> simp at hj ⊢ <;>
          simp only [b0, b1, b2, b3, b4, b5, hs', ha'] <;> linarith)
    (by intro j hj; fin_cases j <;> simp at hj ⊢ <;>
          simp only [b0, b1, b2, b3, b4, b5, hs', ha'] <;> linarith)
  have l2 := dest_line hm v 2 hne (z := s' - a')
    (by rw [b0, b5]; norm_num; ring)
    (by intro j hj; fin_cases j <;> simp at hj ⊢ <;>
          simp only [b0, b1, b2, b3, b4, b5, hs', ha'] <;> linarith)
    (by intro j hj; fin_cases j <;> simp at hj ⊢ <;>
          simp only [b0, b1, b2, b3, b4, b5, hs', ha'] <;> linarith)
  have l4 := dest_line hm v 4 hne (z := s' + a')
    (by rw [b0, b5]; norm_num; ring)
    (by intro j hj; fin_cases j <;> simp at hj ⊢ <;>
          simp only [b0, b1, b2, b3, b4, b5, hs', ha'] <;> linarith)
    (by intro j hj; fin_cases j <;> simp at hj ⊢ <;>
          simp only [b0, b1, b2, b3, b4, b5, hs', ha'] <;> linarith)
  have r8 := ((r7.look 1 rfl 1 l1 (.inl ⟨rfl, rfl⟩)).look 2 rfl 1 l2 (.inl ⟨rfl, rfl⟩)).look 4 rfl 1
    l4 (.inl ⟨rfl, rfl⟩)
  have r9 := ((r8.arrive 1 _ _ rfl).arrive 2 _ _ rfl).arrive 4 _ _ rfl
  convert r9 using 1
  · funext j; fin_cases j <;> rfl
  · funext j; fin_cases j <;> rfl
  · funext j; fin_cases j <;> rfl

/-- After `k ≤ 50` cycles the spacing is `(19/20)^k`, and the slow robot is still before `1/125`. -/
theorem reach_cycles (hδ : δ ≤ 1 / 1000) {v : ℝ} (hr : Reach δ d K ∅ (rowX 0 1) (lev v) (slowV v)) :
    ∀ k ≤ 50, Reach δ d K ∅ (rowX (1 / 125 * (1 - (19 / 20) ^ k)) ((19 / 20) ^ k)) (lev v) (slowV v)
  | 0, _ => by
    have e : (rowX (1 / 125 * (1 - (19 / 20) ^ 0)) ((19 / 20) ^ 0)) = rowX 0 1 := by norm_num
    rw [e]; exact hr
  | k + 1, hk => by
    have hp : (0 : ℝ) < (19 / 20) ^ k := by positivity
    have hp1 : ((19 : ℝ) / 20) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hle : ((19 : ℝ) / 20) ^ 50 ≤ (19 / 20) ^ k :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h50 : (1 : ℝ) / 20 ≤ (19 / 20) ^ 50 := by norm_num
    have h := (reach_cycles hδ hr k (by omega)).cycle (by positivity) (by linarith) (by linarith)
    convert h using 2
    · rw [pow_succ]; ring
    · rw [pow_succ]; ring

/-- After `K` epochs, `K` any number with `1 / 4 + K * δ` at most `7 / 25`, there is a row in which the
spacing is less than the way that the slow robot still has to go. -/
theorem reach_narrow (h0 : 0 < δ) (hδ : δ ≤ 1 / 1000) (hK : d.1 = 1 / 4 + K * δ) :
    ∃ s a v : ℝ, 0 < a ∧ s + a < 1 / 10 ∧ s ≤ 1 / 10 ∧
      Reach δ d K ∅ (rowX s a) (lev v) (slowV v) := by
  have e : d.1 - K * δ = 1 / 4 := by rw [hK]; ring
  have h := reach_late (d := d) h0 K e.ge
  rw [e] at h
  refine ⟨_, _, _, by positivity, ?_, ?_, reach_cycles hδ (reach_breach hδ h) 50 le_rfl⟩ <;> norm_num

theorem state_posAt {r : LateRun δ d} {N : ℕ} (h : r.state N = stateOf δ x y t) (i : Fin 6) :
    r.posAt N i = pt (x i) (y i) := by
  show ((r.state N).conf i).1.1 = _
  rw [h]
  rfl

/-- **Two robots meet, after any number `K` of epochs** with `1 / 4 + K * δ` at most `7 / 25`: a longer delay needs
a smaller `δ`. -/
theorem exists_meeting (h0 : 0 < δ) (hδ : δ ≤ 1 / 1000) (hK : d.1 = 1 / 4 + K * δ) :
    ∃ r : LateRun δ d, EAdmitted (axesAt δ) (lateW d).1 r ∧
      ∃ N, r.EpochsBetween K 0 N ∧ r.posAt N (3 : Fin 6) = r.posAt N (4 : Fin 6) := by
  obtain ⟨s, a, v, ha, hz, -, h⟩ := reach_narrow h0 hδ hK
  have h1 := h.progress 3 (z := pt (1 / 10) v) rfl (s + a) v (segment_lev (p := s) (by linarith) hz.le)
  obtain ⟨r, hr, N, hE, hN⟩ := occurs_admitted h1
  exact ⟨r, hr, N, hE, by rw [state_posAt hN, state_posAt hN]; rfl⟩

/-- **A robot passes its neighbour**, after `K` epochs as in `exists_meeting`. -/
theorem exists_passing (h0 : 0 < δ) (hδ : δ ≤ 1 / 1000) (hK : d.1 = 1 / 4 + K * δ) :
    ∃ r : LateRun δ d, EAdmitted (axesAt δ) (lateW d).1 r ∧
      ∃ N, r.EpochsBetween K 0 N ∧ r.posAt N (4 : Fin 6) 0 < r.posAt N (3 : Fin 6) 0 := by
  obtain ⟨s, a, v, ha, hz, -, h⟩ := reach_narrow h0 hδ hK
  obtain ⟨r, hr, N, hE, hN⟩ := occurs_admitted (h.arrive 3 _ _ rfl)
  refine ⟨r, hr, N, hE, ?_⟩
  rw [state_posAt hN, state_posAt hN, pt_zero, pt_zero]
  exact hz

end run

/-- The start for no delay. -/
def d0 : Off := ⟨1 / 4, le_rfl, by norm_num⟩

end Stale

/-! ## The refutations -/

open Stale in
/-- **P2, second part, is false** for the second revision: two robots meet. -/
theorem not_P2_collision : ¬ P2_collision := by
  intro h
  obtain ⟨r, hr, N, -, hN⟩ := Stale.exists_meeting (δ := 1 / 1000) (d := d0) (K := 0) (by norm_num) le_rfl
    (by show (1 / 4 : ℝ) = _; norm_num)
  have := h (1 / 1000) (by norm_num) (lateW d0) r hr N hN
  have e : (3 : ℕ) = 4 := congrArg Fin.val this
  omega

open Stale in
/-- **P2, first part, is false** for the second revision: a robot passes its neighbour. -/
theorem not_P2_order : ¬ P2_order := by
  intro h
  obtain ⟨r, hr, N, -, hN⟩ := Stale.exists_passing (δ := 1 / 1000) (d := d0) (K := 0) (by norm_num) le_rfl
    (by show (1 / 4 : ℝ) = _; norm_num)
  have hm : StrictMono (gridX (-3 + d0.1) (2 - d0.1)) :=
    (framedIn (off_l (e := 1 / 4) (by norm_num) (by norm_num)) (off_r (e := 1 / 4) (by norm_num) (by norm_num))).mono
  have h0 : ∀ i : Fin 6, r.posAt 0 i = pt (gridX (-3 + d0.1) (2 - d0.1) i) (lowY (-skewH) (-skewH) i) :=
    fun i => by
      show (r.c₀ i).1.1 = _
      rw [hr.1]
      rfl
  refine lt_asymm hN (h (1 / 1000) (by norm_num) (lateW d0) r hr 0 ?_ N (Nat.zero_le _) (3 : Fin 6)
    (4 : Fin 6) ?_)
  · intro i j hij
    refine hm.injective ?_
    have e : r.posAt 0 i 0 = r.posAt 0 j 0 := hij
    rwa [h0 i, h0 j, pt_zero, pt_zero] at e
  · rw [h0, h0, pt_zero, pt_zero]
    exact hm (by decide)

open Stale in
/-- **P3 is false** for the second revision: "for ever" fails for every constant `C`, since the meeting can come
after any number of epochs if `δ` is small enough.  Here `C` is chosen before `δ`, as in `P3_columns`; a version in
which `C` may depend on `δ` is not refuted. -/
theorem not_P3_columns : ¬ P3_columns := by
  rintro ⟨C, h⟩
  have h1 : (0 : ℝ) ≤ (C * 6 : ℕ) := Nat.cast_nonneg _
  have hp : (0 : ℝ) < 1000 * ((C * 6 : ℕ) + 1) := by positivity
  have hKδ : ((C * 6 : ℕ) : ℝ) * (1 / (1000 * ((C * 6 : ℕ) + 1))) ≤ 1 / 1000 := by
    rw [mul_one_div, div_le_iff₀ hp]; linarith
  have hKδ0 : 0 ≤ ((C * 6 : ℕ) : ℝ) * (1 / (1000 * ((C * 6 : ℕ) + 1))) := by positivity
  obtain ⟨r, hr, N, hE, hN⟩ := Stale.exists_meeting (δ := 1 / (1000 * ((C * 6 : ℕ) + 1))) (K := C * 6)
    (d := ⟨1 / 4 + ((C * 6 : ℕ) : ℝ) * (1 / (1000 * ((C * 6 : ℕ) + 1))), by linarith, by linarith⟩)
    (by positivity) (one_div_le_one_div_of_le (by norm_num) (by linarith)) rfl
  have := h _ (by positivity) (lateW _) r hr ⟨(0 : Fin 6), (1 : Fin 6), by
    show col6 0 ≠ col6 1; decide⟩ N hE N le_rfl
    (a₁ := (3 : Fin 6)) (a₂ := (4 : Fin 6)) (by simp only [hN])
  have e : (3 : ℕ) = 4 := congrArg Fin.val this
  omega

end

end MobilityMatters.Survey.Separation.Async.Revised.Two
