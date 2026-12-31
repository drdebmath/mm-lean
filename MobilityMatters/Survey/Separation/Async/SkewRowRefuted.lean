module

public import MobilityMatters.Survey.Separation.Async.FrameTwo

@[expose] public section

/-!
# The second revision of the program for `separation/async`: `SkewRow` is false

Hub task 6901 (the refutation was found and proved in its subtask 6916, now closed).  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored
Robots", Sections II to IV, pp. 184-189.  The program is **the revised program** (second revision,
`Async/RevisedTwo.lean`, task 6900), never the algorithm as printed; the refuted statements are ours, not the
paper's.  No survey row is booked.

| source | Lean name | status |
|---|---|---|
| `SkewRow` of `Async/FrameTwo.lean`: on a row inside a frame no wrong move is pending (ours) | `not_skewRow` | REFUTED: `¬ SkewRow` PROVED, no hypothesis |
| `P2_row_aim` of `Async/OrderTwo.lean`: no other move is pending on an unfinished row (ours) | `not_P2_row_aim` | REFUTED: `¬ P2_row_aim` PROVED, no hypothesis |
| `P2_order`, `P2_collision`, `P3_columns` of `Async/RevisedTwo.lean` | `not_P2_order`, `not_P2_collision`, `not_P3_columns` of `Async/OrderTwoMain.lean` | REFUTED there, by a continuation of the run below |
| `P2_high_aim`, `P2_break_aim` of `Async/OrderTwo.lean` (ours) | - | NOT FORMALISED: neither proved nor refuted; their derivation from `SkewRow` is vacuous |

**The run** (`go_row`), six robots, spacing 1, minimum move `1/4`, followers of colour 1, leaders of colour 0; both
halves do the same.
1. Start: the followers at height 0, the leaders at `1/4` from their base columns, inwards, at `-√3/6`, just outside the
   circle of the signals.  A leader has no signal and goes back to its base column (`Pair.back`).
2. On its way it passes the point at 60°, which is the signal of rank 2 for the second column.  The follower
   there looks at this moment and gets the target `-5/2` (`dest_heed`); it does not move yet.
3. The leader arrives, goes up to the reading of the last phase and is stopped at the height 0 (`Pair.climb`).  Now
   all robots are on one equidistant row, and the leader signals to the nearest follower, at 30° (`Pair.signal`).
4. This follower looks too.  Now all followers have the target `-5/2`; all are seen at the height `-1/6` of the two
   leaders, which are off their bases.  The row is not equidistant, and four vertical moves are pending.

So two followers of one leader can have a move pending from two different signals: one of a leader that only
passes a signal point, and one of its next trip.  The plan of task 6916 assumed at most one.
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

/-! ## The two signal points -/

/-- The height of the start below the row: `sin 60° / 3`. -/
def skewH : ℝ := √3 / 6

theorem skewH_sq : skewH ^ 2 = 1 / 12 := by
  unfold skewH; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num

theorem skewH_pos : 1 / 4 < skewH := by
  have h0 : 0 ≤ skewH := by unfold skewH; positivity
  nlinarith [skewH_sq]

theorem skewH_lt : skewH < 1 / 3 := by nlinarith [skewH_sq, skewH_pos]

/-- The signal point of rank 2 for the nearest column, at 30°. -/
theorem sig_near2 {s : ℝ} (hs : s = 1 ∨ s = -1) (Ξ : ℝ) :
    sig 6 2 (-(s * (5 / 2))) Ξ (-(s * (3 / 2))) 2 = (-(s * (5 / 2)) + s * skewH, Ξ - 1 / 6) := by
  have h := sig_eval 6 2 (-(s * (5 / 2))) Ξ (i := 1) 2 le_rfl hs
  have e : theta 6 2 1 2 = Real.pi / 6 := by unfold theta; push_cast; ring
  rw [e, Real.cos_pi_div_six, Real.sin_pi_div_six] at h
  rw [show -(s * (3 / 2)) = -(s * (5 / 2)) + s * ((1 : ℕ) : ℝ) by push_cast; ring, h]
  unfold skewH
  ext
  · show _ + s * (√3 / 2 / 3) = _ + s * (√3 / 6); ring
  · show Ξ - 1 / 2 / 3 = Ξ - 1 / 6; ring

/-- The signal point of rank 2 for the second column, at 60°. -/
theorem sig_far2 {s : ℝ} (hs : s = 1 ∨ s = -1) (Ξ : ℝ) :
    sig 6 2 (-(s * (5 / 2))) Ξ (-(s * (1 / 2))) 2 = (-(s * (5 / 2)) + s * (1 / 6), Ξ - skewH) := by
  have h := sig_eval 6 2 (-(s * (5 / 2))) Ξ (i := 2) 2 (by norm_num) hs
  have e : theta 6 2 2 2 = Real.pi / 3 := by unfold theta; push_cast; ring
  rw [e, Real.cos_pi_div_three, Real.sin_pi_div_three] at h
  rw [show -(s * (1 / 2)) = -(s * (5 / 2)) + s * ((2 : ℕ) : ℝ) by push_cast; ring, h]
  unfold skewH
  ext
  · show _ + s * (1 / 2 / 3) = _ + s * (1 / 6); ring
  · show Ξ - √3 / 2 / 3 = Ξ - √3 / 6; ring

/-- A leader at distance `1/4` from its base column gives no signal. -/
theorem not_signals_quarter {Q : GridView 2} {b u v Ξ : ℝ} {l : ℝ × ℝ} {k : ℕ} (hb : Base 6 b)
    (hu : Mid u) (hl : |l.1 - b| = 1 / 4) : ¬ Signals 6 Finset.univ Q b l Ξ (u, v) k := by
  rintro ⟨e, h1, h2, ho, hf, -⟩
  change k ≤ 2 at h2
  obtain ⟨hs, ha0, ha1⟩ := ang_lt hb ho hf h2 h1 hu
  have hc : 0 < Real.cos (ang 6 2 b u k) := Real.cos_pos_of_mem_Ioo ⟨by linarith, ha1⟩
  have e1 : l.1 - b = Real.sign (u - b) * (Real.cos (ang 6 2 b u k) / 3) := by
    rw [e]; simp [sig]
  have hne : u - b ≠ 0 := by intro h; rw [h] at hs; norm_num at hs
  have hsg : |Real.sign (u - b)| = 1 := by
    rcases lt_or_gt_of_ne hne with hn | hn
    · rw [Real.sign_of_neg hn]; norm_num
    · rw [Real.sign_of_pos hn]; norm_num
  rw [e1, abs_mul, hsg, one_mul, abs_of_pos (by positivity)] at hl
  have hc' : Real.cos (ang 6 2 b u k) = 3 / 4 := by linarith
  have hi : |u - b| = 1 ∨ |u - b| = 2 := by
    unfold Own at ho
    rw [base6] at hb
    clear hs ha0 ha1 hc e1 hne hsg hl hc' hf e
    rcases hb with rfl | rfl <;> rcases hu with rfl | rfl | rfl | rfl <;>
      first
        | (exfalso; norm_num at ho; done)
        | (clear ho; norm_num [abs_of_nonneg, abs_of_neg])
  have hk : k = 1 ∨ k = 2 := by omega
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h2' : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  unfold ang at hc'
  rcases hi with hi | hi <;> rcases hk with rfl | rfl <;> rw [hi] at hc' <;> push_cast at hc'
  · have h := Real.cos_two_mul (Real.pi / 12)
    rw [show 2 * (Real.pi / 12) = Real.pi / 6 by ring, Real.cos_pi_div_six,
      show Real.pi / 12 = ((1 : ℝ) - 1) * 2 * (Real.pi / (6 * 2)) + 1 * (Real.pi / (6 * 2)) by ring,
      ← add_mul, hc'] at h
    nlinarith
  · rw [show ((1 - 1 : ℝ) * 2 + 2) * (Real.pi / (6 * 2)) = Real.pi / 6 by ring,
      Real.cos_pi_div_six] at hc'
    nlinarith
  · rw [show ((2 - 1 : ℝ) * 2 + 1) * (Real.pi / (6 * 2)) = Real.pi / 4 by ring,
      Real.cos_pi_div_four] at hc'
    nlinarith
  · rw [show ((2 - 1 : ℝ) * 2 + 2) * (Real.pi / (6 * 2)) = Real.pi / 3 by ring,
      Real.cos_pi_div_three] at hc'
    norm_num at hc'

theorem row_two (Ξ : ℝ) : row Ξ 2 = Ξ - 5 / 2 := by unfold row; push_cast; ring

theorem foll_of_inner {u : ℝ} (h : Inner 6 u) : Foll 6 u := fun b hb hn => h b hb (wide_of_near hn)

/-! ## A leader looks: the followers on one row, the other leader at the height of the observer -/

/-- A leader at `u` with base `b = ∓5/2` looks; the followers are `g` higher, the other leader is at `u'` and at
the height of the observer; each leader is on its base column or at distance `1/4` from it. -/
structure Pair (s u u' : ℝ) : Prop where
  hs : s = 1 ∨ s = -1
  at_u : u = -(s * (5 / 2)) ∨ |u - -(s * (5 / 2))| = 1 / 4
  at_u' : u' = s * (5 / 2) ∨ |u' - s * (5 / 2)| = 1 / 4

namespace Pair

variable {s u u' g : ℝ}

theorem hb (h : Pair s u u') : Base 6 (-(s * (5 / 2))) := by
  rw [base6]; rcases h.hs with rfl | rfl <;> norm_num

theorem hb' (h : Pair s u u') : Base 6 (s * (5 / 2)) := by
  rw [base6]; rcases h.hs with rfl | rfl <;> norm_num

theorem ne (h : Pair s u u') : s * (5 / 2) ≠ -(s * (5 / 2)) := by
  rcases h.hs with rfl | rfl <;> norm_num

theorem near (h : Pair s u u') : Near u (-(s * (5 / 2))) := by
  unfold Near
  rcases h.at_u with e | e
  · rw [e, sub_self, abs_zero]; norm_num
  · rw [e]; norm_num

theorem near' (h : Pair s u u') : Near u' (s * (5 / 2)) := by
  unfold Near
  rcases h.at_u' with e | e
  · rw [e, sub_self, abs_zero]; norm_num
  · rw [e]; norm_num

theorem foll (h : Pair s u u') : ∀ q ∈ leadQ g g u' 0, Foll 6 q.1.1 →
    Mid q.1.1 ∧ q.1.2 = g ∧ q.2 = 1 := by
  rw [all_leadQ]
  exact ⟨fun _ => ⟨mid_a, rfl, rfl⟩, fun _ => ⟨mid_b, rfl, rfl⟩, fun _ => ⟨mid_c, rfl, rfl⟩,
    fun _ => ⟨mid_d, rfl, rfl⟩, fun hf => absurd h.near' (hf _ h.hb')⟩

theorem lead (h : Pair s u u') : ∀ q ∈ leadQ g g u' 0, ∀ b, Base 6 b → Wide q.1.1 b →
    q = ((u', 0), 0) ∧ b = s * (5 / 2) := by
  rw [all_leadQ]
  exact ⟨fun b hb hw => absurd hw (mid_a.inner b hb), fun b hb hw => absurd hw (mid_b.inner b hb),
    fun b hb hw => absurd hw (mid_c.inner b hb), fun b hb hw => absurd hw (mid_d.inner b hb),
    fun b hb hw => ⟨rfl, wide_unique (by norm_num) hb h.hb' hw (wide_of_near h.near')⟩⟩

theorem mem (_ : Pair s u u') : (((u', 0), 0) : (ℝ × ℝ) × Fin 2) ∈ leadQ g g u' 0 := by
  simp [leadQ]

theorem mem1 (h : Pair s u u') : (((-(s * (3 / 2)), g), 1) : (ℝ × ℝ) × Fin 2) ∈ leadQ g g u' 0 := by
  rcases h.hs with rfl | rfl <;> norm_num [leadQ]

theorem foll1 (h : Pair s u u') : Foll 6 (-(s * (3 / 2))) := by
  refine foll_of_inner (Mid.inner ?_)
  rcases h.hs with rfl | rfl
  · left; norm_num
  · right; right; right; norm_num

theorem own1 (h : Pair s u u') : Own (-(s * (5 / 2))) (-(s * (3 / 2))) := by
  unfold Own; rcases h.hs with rfl | rfl <;> norm_num

theorem quiet {b v : ℝ} (hb : Base 6 b) (hv : v = b ∨ |v - b| = 1 / 4) {Q : GridView 2}
    (hQ : ∀ q ∈ Q, Foll 6 q.1.1 → Mid q.1.1) (Ξ : ℝ) :
    ¬ ActiveAt 6 Finset.univ Q b (v, 0) Ξ := by
  rcases hv with rfl | hv
  · exact not_activeAt hQ hb (by simp)
  · rintro ⟨q, hq, k, hs, -⟩
    exact not_signals_quarter hb (hQ q hq hs.2.2.2.2.1) hv hs

theorem noact (h : Pair s u u') (Ξ : ℝ) :
    ¬ ActiveAt 6 Finset.univ (leadQ g g u' 0) (-(s * (5 / 2))) (u, 0) Ξ :=
  quiet h.hb h.at_u (fun q hq hf => (h.foll q hq hf).1) Ξ

theorem noother (h : Pair s u u') (Ξ : ℝ) :
    ¬ OtherActive 6 Finset.univ (leadQ g g u' 0) (-(s * (5 / 2))) Ξ := by
  rintro ⟨b, hb, -, l, hl, hn, ha⟩
  obtain ⟨rfl, rfl⟩ := h.lead l hl b hb (wide_of_near hn)
  exact quiet h.hb' h.at_u' (fun q hq hf => (h.foll q hq hf).1) Ξ ha

theorem tight (h : Pair s u u') : Tight 6 (pts (leadQ g g u' 0) u) := by
  unfold Tight
  rw [all_pts]
  refine ⟨fun b hb hw => ?_, fun q hq b hb hw => ?_⟩
  · rw [wide_unique (by norm_num) hb h.hb hw (wide_of_near h.near)]; exact h.near
  · obtain ⟨rfl, rfl⟩ := h.lead q hq b hb hw
    exact h.near'

theorem inner_pts (h : Pair s u u') : ∀ p ∈ pts (leadQ g g u' 0) u, Inner 6 p.1 → p.2 = g := by
  rw [all_pts]
  exact ⟨fun hi => absurd (wide_of_near h.near) (hi _ h.hb),
    fun q hq hi => (h.foll q hq (foll_of_inner hi)).2.1⟩

theorem crowd (h : Pair s u u') {v : ℝ} (hc : Crowd 6 (pts (leadQ g g u' 0) u) v) : v = g := by
  obtain ⟨p, hp, -, -, -, hi, -, e, -⟩ := hc
  rw [← e]; exact h.inner_pts p hp hi

/-- The assembly: off a crowd and without signals, the rule from `Service` on decides. -/
theorem step (h : Pair s u u') (h1 : u ≠ -(s * (5 / 2)) → g ≠ 0) (h2 : u' ≠ s * (5 / 2) → g ≠ 0)
    {t : ℝ × ℝ}
    (ht : Sel (∃ Ξ, Service 6 Finset.univ (leadQ g g u' 0) (-(s * (5 / 2))) u Ξ)
      (∃ Ξ, Service 6 Finset.univ (leadQ g g u' 0) (-(s * (5 / 2))) u Ξ ∧
        SignalStep 1 6 Finset.univ (leadQ g g u' 0) (-(s * (5 / 2))) u Ξ t)
      (Sel (∃ Ξ, Final 6 Finset.univ (leadQ g g u' 0) Ξ)
        (∃ Ξ, Final 6 Finset.univ (leadQ g g u' 0) Ξ ∧
          LastStep 6 Finset.univ (leadQ g g u' 0) (-(s * (5 / 2))) u Ξ t)
        (UpStep 1 6 (leadQ g g u' 0) (-(s * (5 / 2))) u t))) :
    GridStep 1 6 Finset.univ (leadQ g g u' 0) u t := by
  have hw := wide_of_near h.near
  refine .inr ⟨not_inner h.hb hw, _, h.hb, hw, .inr ⟨fun ⟨_, Ξ, hl⟩ => h.noact Ξ hl.activeAt,
    .inr ⟨fun ⟨hu, hc⟩ => h1 hu (h.crowd hc).symm, .inr ⟨?_, .inr ⟨fun hn => hn h.tight,
      .inr ⟨fun ⟨Ξ, ha⟩ => h.noact Ξ ha, ?_⟩⟩⟩⟩⟩⟩
  · rintro ⟨b, hb, -, l, hl, hw, hne, hc, -⟩
    obtain ⟨rfl, rfl⟩ := h.lead l hl b hb hw
    exact h2 hne (h.crowd hc).symm
  · rcases ht with ht | ⟨hn, ht⟩
    · exact .inl ht
    · exact .inr ⟨hn, .inr ⟨fun ⟨Ξ, ha⟩ => h.noother Ξ ha, ht⟩⟩

/-- **First *Look***: a leader outside the signal circle, below all followers, goes back to its base column. -/
theorem back (h : Pair s u u') (hu : |u - -(s * (5 / 2))| = 1 / 4) :
    GridStep 1 6 Finset.univ (leadQ skewH skewH u' 0) u (-(s * (5 / 2)), 0) := by
  have h0 := skewH_pos
  have hne : u ≠ -(s * (5 / 2)) := by rintro e; rw [e, sub_self, abs_zero] at hu; norm_num at hu
  refine h.step (fun _ => by linarith) (fun _ => by linarith) (.inr ⟨?_, ?_⟩)
  · rintro ⟨Ξ, ⟨hg, hle, hd, -⟩, -⟩
    have hd' : |u - -(s * (5 / 2))| ^ 2 + (0 - Ξ) ^ 2 ≤ (1 / 3) ^ 2 := hd
    rw [hu] at hd'
    have := hg _ h.mem1 h.foll1 h.own1
    unfold Good Right at this
    rw [rk1', row_two] at this
    change skewH = Ξ ∨ skewH = Ξ - 5 / 2 at this
    rcases this with e | e <;> nlinarith [skewH_sq]
  · by_cases hF : ∃ Ξ, Final 6 Finset.univ (leadQ skewH skewH u' 0) Ξ
    · obtain ⟨Ξ, hΞ⟩ := hF
      exact .inl ⟨⟨Ξ, hΞ⟩, Ξ, hΞ, .inr ⟨fun ha => hne ha.1, .inl ⟨hne, rfl⟩⟩⟩
    · refine .inr ⟨hF, .inr ⟨fun e => ?_, .inr ⟨?_, .inl ⟨.inl fun hh => ?_, .inl ⟨hne, rfl⟩⟩⟩⟩⟩
      · have := e.1; rw [hu] at this; norm_num at this
      · rintro ⟨l, hl, ⟨b, hb, -, hw, e⟩, -⟩
        obtain ⟨rfl, rfl⟩ := h.lead l hl b hb hw
        have := h.near'
        unfold Near at this
        change |u' - s * (5 / 2)| = 1 / 2 at e
        rw [e] at this; norm_num at this
      · have := hh (-(s * (3 / 2)), skewH) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ h.mem1))
          (Mid.inner (h.foll _ h.mem1 h.foll1).1)
        change skewH + 1 ≤ 0 at this
        linarith

/-- The reading of the last phase when all followers have colour 1 and one height `g`. -/
theorem final (h : Pair s u u') : Final 6 Finset.univ (leadQ g g u' 0) (g + 5 / 2) := by
  have hoff : ∀ q ∈ leadQ g g u' 0, Foll 6 q.1.1 → off Finset.univ (g + 5 / 2) q = 0 := by
    intro q hq hf
    obtain ⟨-, e1, e2⟩ := h.foll q hq hf
    unfold off; rw [e1, e2, rk1', row_two]; ring
  have hcall : ∀ q ∈ leadQ g g u' 0, Foll 6 q.1.1 → ∀ b,
      ¬ Calls 6 Finset.univ (leadQ g g u' 0) (g + 5 / 2) q b := by
    rintro q hq hf b ⟨-, -, ⟨h1, -⟩ | ⟨h1, -⟩⟩ <;> rw [hoff q hq hf] at h1 <;> exact lt_irrefl _ h1
  have hleg : Legit 6 Finset.univ (leadQ g g u' 0) (g + 5 / 2) :=
    fun q hq hf b hc => absurd hc (hcall q hq hf b)
  refine ⟨⟨⟨_, h.mem1, h.foll1, ?_⟩, fun q hq hf => ?_, fun q hq _ _ hf _ b hc => ?_⟩, .inl hleg, ?_⟩
  · unfold Right; rw [rk1', row_two]; show g = _; ring
  · rw [hoff q hq hf]; exact ⟨by norm_num, fun e => absurd rfl e⟩
  · exact absurd hc (hcall q hq hf b)
  · rintro Ξ ⟨⟨q, hq, hf, hr⟩, -⟩ -
    obtain ⟨-, e1, e2⟩ := h.foll q hq hf
    unfold Right at hr
    rw [e1, e2, rk1', row_two] at hr
    linarith

/-- **Second *Look***: on its base column, below all followers, a leader goes up to the reading `Ξ`. -/
theorem climb (h : Pair s (-(s * (5 / 2))) u') (hu' : u' = s * (5 / 2)) :
    GridStep 1 6 Finset.univ (leadQ skewH skewH u' 0) (-(s * (5 / 2)))
      (-(s * (5 / 2)), skewH + 5 / 2) := by
  have h0 := skewH_pos
  have habs : ∃ b, Base 6 b ∧ b ≠ -(s * (5 / 2)) ∧ ∃ l ∈ leadQ skewH skewH u' 0, Near l.1.1 b ∧
      ∀ q ∈ leadQ skewH skewH u' 0, Foll 6 q.1.1 → q.2 ≠ l.2 :=
    ⟨_, h.hb', h.ne, _, h.mem, h.near', fun q hq hf => by rw [(h.foll q hq hf).2.2]; show (1 : Fin 2) ≠ 0; decide⟩
  refine h.step (fun e => absurd rfl e) (fun e => absurd hu' e) (.inr ⟨?_, .inl ⟨⟨_, h.final⟩, _, h.final,
    .inr ⟨?_, .inr ⟨fun e => e rfl, .inl ⟨habs, rfl⟩⟩⟩⟩⟩)
  · rintro ⟨Ξ, ⟨hg, -, -, hz⟩, -⟩
    have hz' : (0 : ℝ) = Ξ := hz rfl
    have := hg _ h.mem1 h.foll1 h.own1
    unfold Good Right at this
    rw [rk1', row_two] at this
    change skewH = Ξ ∨ skewH = Ξ - 5 / 2 at this
    rcases this with e | e <;> linarith
  · rintro ⟨-, ⟨e, -⟩ | ⟨-, ⟨-, e⟩ | ⟨e, -⟩⟩, -⟩
    · exact e rfl
    · have : (0 : ℝ) = skewH + 5 / 2 := congrArg Prod.snd e
      linarith
    · exact e habs

/-- **Third *Look***: with all robots on one row a leader on its base signals to the nearest follower. -/
theorem signal (h : Pair s (-(s * (5 / 2))) u') (hu' : u' = s * (5 / 2)) :
    GridStep 1 6 Finset.univ (leadQ 0 0 u' 0) (-(s * (5 / 2)))
      (-(s * (5 / 2)) + s * skewH, -(1 / 6)) := by
  have hnr : ∀ q ∈ leadQ 0 0 u' 0, Foll 6 q.1.1 → ¬ Right Finset.univ 0 q := by
    intro q hq hf hr
    obtain ⟨-, e1, e2⟩ := h.foll q hq hf
    unfold Right at hr
    rw [e1, e2, rk1', row_two] at hr
    norm_num at hr
  have hgood : ∀ b, ∀ q ∈ leadQ 0 0 u' 0, Foll 6 q.1.1 → Own b q.1.1 → Good Finset.univ 0 q :=
    fun b q hq hf _ => .inl (h.foll q hq hf).2.1
  have hS : Service 6 Finset.univ (leadQ 0 0 u' 0) (-(s * (5 / 2))) (-(s * (5 / 2))) 0 := by
    refine ⟨⟨hgood _, le_rfl, by norm_num, fun _ => rfl⟩, .inr ⟨fun ⟨Ξ, ha⟩ => h.noother Ξ ha, ?_,
      _, h.mem1, h.foll1, hnr _ h.mem1 h.foll1⟩⟩
    intro b hb hne l hl hn
    obtain ⟨rfl, rfl⟩ := h.lead l hl b hb (wide_of_near hn)
    exact ⟨hgood _, le_rfl, by show |u' - _| ^ 2 + (0 - 0 : ℝ) ^ 2 ≤ _; rw [hu']; norm_num, fun _ => rfl⟩
  have hT : Todo 6 Finset.univ (-(s * (5 / 2))) 0 (((-(s * (3 / 2)), 0), 1) : (ℝ × ℝ) × Fin 2) :=
    ⟨h.foll1, h.own1, hnr _ h.mem1 h.foll1⟩
  refine h.step (fun e => absurd rfl e) (fun e => absurd hu' e) (.inl ⟨⟨0, hS⟩, 0, hS,
    .inl ⟨⟨rfl, rfl⟩, .inl ⟨⟨_, h.mem1, hT⟩, _, h.mem1, hT, ?_, ?_⟩⟩⟩)
  · rintro q hq ⟨hf, ho, -⟩
    have hm := (h.foll q hq hf).1
    unfold Before
    unfold Own at ho
    show |-(s * (3 / 2)) - -(s * (5 / 2))| < _ ∨ |-(s * (3 / 2)) - -(s * (5 / 2))| = _ ∧
      _ ≤ 1 * -(s * (3 / 2))
    generalize q.1.1 = v at hm ho ⊢
    clear hT hS hgood hnr hf hq
    rcases h.hs with rfl | rfl <;> rcases hm with rfl | rfl | rfl | rfl <;>
      first
        | (exfalso; norm_num at ho; done)
        | (clear ho; norm_num [abs_of_nonneg, abs_of_neg])
  · unfold sigOf
    rw [rk1']
    show _ = sig 6 2 (-(s * (5 / 2))) 0 (-(s * (3 / 2))) 2
    rw [sig_near2 h.hs]
    ext
    · rfl
    · show -(1 / 6 : ℝ) = 0 - 1 / 6; ring

end Pair

/-! ## A follower looks -/

/-- A follower on the row of all followers obeys a signal of rank 2: it goes `5/2` down. -/
theorem heed_step {s v u' h' : ℝ} {l : ℝ × ℝ} (hs : s = 1 ∨ s = -1)
    (hv : v = -(s * (3 / 2)) ∨ v = -(s * (1 / 2))) {Q : GridView 2}
    (hl : l = sig 6 2 (-(s * (5 / 2))) 0 v 2) (hln : Near l.1 (-(s * (5 / 2))))
    (hu' : Near u' (s * (5 / 2))) (hm : (l, 0) ∈ Q)
    (hQ : ∀ q ∈ Q, (Mid q.1.1 ∧ q.1.2 = 0) ∨ q.1 = l ∨ q.1 = (u', h')) :
    GridStep 1 6 Finset.univ Q v (v, -(5 / 2)) := by
  have P0 : Pair s (-(s * (5 / 2))) (s * (5 / 2)) := ⟨hs, .inl rfl, .inl rfl⟩
  have hmid : Mid v := by
    rcases hs with rfl | rfl <;> rcases hv with rfl | rfl
    · left; norm_num
    · right; left; norm_num
    · right; right; right; norm_num
    · right; right; left; norm_num
  have hown : Own (-(s * (5 / 2))) v := by
    unfold Own; rcases hs with rfl | rfl <;> rcases hv with rfl | rfl <;> norm_num
  have ht : Tight 6 (pts Q v) := by
    unfold Tight
    rw [all_pts]
    refine ⟨fun b hb hw => absurd hw (hmid.inner b hb), fun q hq b hb hw => ?_⟩
    rcases hQ q hq with ⟨h, -⟩ | h | h
    · exact absurd hw (h.inner b hb)
    · rw [h] at hw ⊢
      rw [wide_unique (by norm_num) hb P0.hb hw (wide_of_near hln)]; exact hln
    · rw [h] at hw ⊢
      rw [wide_unique (by norm_num) hb P0.hb' hw (wide_of_near hu')]; exact hu'
  have hh : Heed 6 Finset.univ Q v (v, -(5 / 2)) := by
    refine ⟨_, P0.hb, (l, 0), hm, hln, 0, 2, ⟨hl, by norm_num, le_rfl, hown, foll_of_inner hmid.inner, ?_⟩,
      by rw [row_two]; norm_num, le_rfl, by rw [row_two]; norm_num⟩
    intro q hq hf _ _
    rcases hQ q hq with ⟨-, h⟩ | h | h
    · exact .inl h
    · exact absurd hln (by rw [h] at hf; exact hf _ P0.hb)
    · exact absurd hu' (by rw [h] at hf; exact hf _ P0.hb')
  exact .inl ⟨hmid.inner, .inr ⟨fun h => h ht, .inl ⟨⟨_, hh.obey⟩, .inl ⟨⟨_, hh⟩, hh⟩⟩⟩⟩

/-! ## The looks in the plane -/

section plane

variable {l r : ℝ} {y : Fin 6 → ℝ}

theorem framedIn (hl : |l + 3| < 1 / 3) (hr : |r - 2| < 1 / 3) : Framed (gridX l r) 0 1 where
  ha := one_pos
  h1 := by norm_num [gridX, Matrix.cons_val]
  h2 := by norm_num [gridX, Matrix.cons_val]
  h3 := by norm_num [gridX, Matrix.cons_val]
  h4 := by norm_num [gridX, Matrix.cons_val]
  w0 := wide_of_near (by
    show |(l - (0 - 1 / 2)) / 1 - -(5 / 2)| < 1 / 3
    rwa [show (l - (0 - 1 / 2)) / 1 - -(5 / 2) = l + 3 by ring])
  w5 := wide_of_near (by
    show |(r - (0 - 1 / 2)) / 1 - 5 / 2| < 1 / 3
    rwa [show (r - (0 - 1 / 2)) / 1 - 5 / 2 = r - 2 by ring])

theorem inFrameIn (hl : |l + 3| < 1 / 3) (hr : |r - 2| < 1 / 3) (i : Fin 6) :
    InFrame 6 1 (0 - 1 / 2) (pos (cexPos (gridX l r) y i) (sees (gridX l r) y i)) := by
  refine (framedIn hl hr).inFrame i ?_
  show |(l - (0 - 1 / 2)) / 1 - -(5 / 2)| ≠ 1 / 2
  rw [show (l - (0 - 1 / 2)) / 1 - -(5 / 2) = l + 3 by ring]
  intro e; rw [e] at hl; norm_num at hl

/-- The destination in the plane, from the rules in grid units. -/
theorem dest_in (hl : |l + 3| < 1 / 3) (hr : |r - 2| < 1 / 3) (i : Fin 6)
    (hrow : ¬ AllRow (cexPos (gridX l r) y i) (sees (gridX l r) y i) ∨
      ∃ α c, Equi 6 α c (pos (cexPos (gridX l r) y i) (sees (gridX l r) y i))) {p q : ℝ}
    (hs : GridStep 1 6 Finset.univ (unitView 1 (0 - 1 / 2) (y i) (sees (gridX l r) y i))
      ((gridX l r i - (0 - 1 / 2)) / 1) (p, q)) :
    worldDest 1 (cexPos (gridX l r) y i) (sees (gridX l r) y i) = pt (p - 1 / 2) (y i + q) := by
  have hx := (framedIn hl hr).mono
  refine dest_of2 hx ((step_sees2 hx i _).2 (.inr ⟨fun h => hrow.elim (fun f => f h.1) h.2,
    .inl ⟨⟨_, _, inFrameIn hl hr i⟩, 1, 0 - 1 / 2, ?_, ?_⟩⟩))
  · rw [card_sees hx]; exact inFrameIn hl hr i
  have hy : cexPos (gridX l r) y i 1 = y i := by simp [cexPos]
  have hu : (unit 1 (0 - 1 / 2) (y i) (cexPos (gridX l r) y i)).1 = (gridX l r i - (0 - 1 / 2)) / 1 := by
    simp [unit, cexPos]
  have e : unit 1 (0 - 1 / 2) (y i) (pt (p - 1 / 2) (y i + q)) = (p, q) := by
    unfold unit; ext <;> simp
  rw [card_sees hx, pal_sees, hy, hu, e]
  exact hs

/-- The heights: the leaders at `h` and `h'`, the followers at `0`. -/
def lowY (h h' : ℝ) : Fin 6 → ℝ := ![h, 0, 0, 0, 0, h']

theorem equi_base (y : Fin 6 → ℝ) : Equi 6 1 (0 - 1 / 2) (Finset.univ.image (cexPos (gridX (-3) 2) y)) := by
  refine ⟨one_pos, fun k hk => ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (⟨k, hk⟩ : Fin 6)), ?_⟩⟩
  have e : cexPos (gridX (-3) 2) y ⟨k, hk⟩ 0 = gridX (-3) 2 ⟨k, hk⟩ := by simp [cexPos]
  rw [e, half6]
  interval_cases k
  · show ((-3 : ℝ) - (0 - 1 / 2)) / 1 = _; norm_num
  · show ((-2 : ℝ) - (0 - 1 / 2)) / 1 = _; norm_num
  · show ((-1 : ℝ) - (0 - 1 / 2)) / 1 = _; norm_num
  · show ((0 : ℝ) - (0 - 1 / 2)) / 1 = _; norm_num
  · show ((1 : ℝ) - (0 - 1 / 2)) / 1 = _; norm_num
  · show ((2 : ℝ) - (0 - 1 / 2)) / 1 = _; norm_num

theorem view0_low {g h : ℝ} (hl : |l + 3| < 1 / 3) (hr : |r - 2| < 1 / 3) (hg : 0 - h = g) :
    unitView 1 (0 - 1 / 2) (lowY h h 0) (sees (gridX l r) (lowY h h) 0) = leadQ g g (r + 1 / 2) 0 := by
  have := (framedIn hl hr).view0 (y := lowY h h) rfl rfl
  rw [this]
  show leadQ ((0 - h) / 1) ((0 - h) / 1) ((r - (0 - 1 / 2)) / 1) ((h - h) / 1) = _
  rw [hg, sub_self, div_one, div_one, zero_div]
  congr 1; ring

theorem view5_low {g h : ℝ} (hl : |l + 3| < 1 / 3) (hr : |r - 2| < 1 / 3) (hg : 0 - h = g) :
    unitView 1 (0 - 1 / 2) (lowY h h 5) (sees (gridX l r) (lowY h h) 5) = leadQ g g (l + 1 / 2) 0 := by
  have := (framedIn hl hr).view5 (y := lowY h h) rfl rfl
  rw [this]
  show leadQ ((0 - h) / 1) ((0 - h) / 1) ((l - (0 - 1 / 2)) / 1) ((h - h) / 1) = _
  rw [hg, sub_self, div_one, div_one, zero_div]
  congr 1; ring

/-- The step of the left leader. -/
theorem dest0 {g h : ℝ} (hl : |l + 3| < 1 / 3) (hr : |r - 2| < 1 / 3) (hg : 0 - h = g)
    (hrow : h ≠ 0 ∨ (l = -3 ∧ r = 2)) {p q : ℝ}
    (hs : GridStep 1 6 Finset.univ (leadQ g g (r + 1 / 2) 0) (l + 1 / 2) (p, q)) :
    worldDest 1 (cexPos (gridX l r) (lowY h h) 0) (sees (gridX l r) (lowY h h) 0) =
      pt (p - 1 / 2) (h + q) := by
  refine dest_in hl hr 0 ?_ ?_
  · rcases hrow with hh | ⟨rfl, rfl⟩
    · refine .inl fun ha => ?_
      have := (all_sees.1 ha) 1 (by decide)
      simp only [cexPos, pt_one] at this
      exact hh this.symm
    · exact .inr ⟨_, _, image_pos _ _ 0 ▸ equi_base _⟩
  · rw [view0_low hl hr hg]
    show GridStep _ _ _ _ ((l - (0 - 1 / 2)) / 1) _
    rwa [show (l - (0 - 1 / 2)) / 1 = l + 1 / 2 by ring]

/-- The step of the right leader. -/
theorem dest5 {g h : ℝ} (hl : |l + 3| < 1 / 3) (hr : |r - 2| < 1 / 3) (hg : 0 - h = g)
    (hrow : h ≠ 0 ∨ (l = -3 ∧ r = 2)) {p q : ℝ}
    (hs : GridStep 1 6 Finset.univ (leadQ g g (l + 1 / 2) 0) (r + 1 / 2) (p, q)) :
    worldDest 1 (cexPos (gridX l r) (lowY h h) 5) (sees (gridX l r) (lowY h h) 5) =
      pt (p - 1 / 2) (h + q) := by
  refine dest_in hl hr 5 ?_ ?_
  · rcases hrow with hh | ⟨rfl, rfl⟩
    · refine .inl fun ha => ?_
      have := (all_sees.1 ha) 1 (by decide)
      simp only [cexPos, pt_one] at this
      exact hh this.symm
    · exact .inr ⟨_, _, image_pos _ _ 5 ▸ equi_base _⟩
  · rw [view5_low hl hr hg]
    show GridStep _ _ _ _ ((r - (0 - 1 / 2)) / 1) _
    rwa [show (r - (0 - 1 / 2)) / 1 = r + 1 / 2 by ring]

/-- A follower on the row of the followers obeys the leader `e` of its side. -/
theorem dest_heed {h : ℝ} (hl : |l + 3| < 1 / 3) (hr : |r - 2| < 1 / 3) (hh : h ≠ 0) {i : Fin 6}
    (hi : i ≠ 0 ∧ i ≠ 5) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hv : gridX l r i + 1 / 2 = -(s * (3 / 2)) ∨ gridX l r i + 1 / 2 = -(s * (1 / 2)))
    (hsig : (if s = 1 then l + 1 / 2 else r + 1 / 2, h) =
      sig 6 2 (-(s * (5 / 2))) 0 (gridX l r i + 1 / 2) 2) :
    worldDest 1 (cexPos (gridX l r) (lowY h h) i) (sees (gridX l r) (lowY h h) i) =
      pt (gridX l r i) (-(5 / 2)) := by
  have hy : lowY h h i = 0 := by fin_cases i <;> first | exact absurd rfl hi.1 | exact absurd rfl hi.2 | rfl
  have hu : ∀ v : ℝ, (v - (0 - 1 / 2)) / 1 = v + 1 / 2 := fun v => by ring
  have hmem : ∀ j, j ≠ i → (((gridX l r j + 1 / 2, lowY h h j), col6 j) : (ℝ × ℝ) × Fin 2) ∈
      unitView 1 (0 - 1 / 2) (lowY h h i) (sees (gridX l r) (lowY h h) i) := by
    intro j hj
    refine Finset.mem_image.2 ⟨(cexPos (gridX l r) (lowY h h) j, col6 j), ?_, ?_⟩
    · exact Finset.mem_image.2 ⟨j, by simp [hj], rfl⟩
    · rw [hy]; simp [unit, cexPos]
  have hall : ∀ q ∈ unitView 1 (0 - 1 / 2) (lowY h h i) (sees (gridX l r) (lowY h h) i),
      ∃ j, q = ((gridX l r j + 1 / 2, lowY h h j), col6 j) := by
    intro q hq
    obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hq
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq'
    exact ⟨j, by rw [hy]; simp [unit, cexPos]⟩
  have hmid : ∀ j : Fin 6, j ≠ 0 → j ≠ 5 → Mid (gridX l r j + 1 / 2) ∧ lowY h h j = 0 := by
    intro j j0 j5
    fin_cases j
    · exact absurd rfl j0
    · exact ⟨.inl (by show (-2 : ℝ) + 1 / 2 = _; norm_num), rfl⟩
    · exact ⟨.inr (.inl (by show (-1 : ℝ) + 1 / 2 = _; norm_num)), rfl⟩
    · exact ⟨.inr (.inr (.inl (by show (0 : ℝ) + 1 / 2 = _; norm_num))), rfl⟩
    · exact ⟨.inr (.inr (.inr (by show (1 : ℝ) + 1 / 2 = _; norm_num))), rfl⟩
    · exact absurd rfl j5
  have nl : Near (l + 1 / 2) (-(1 * (5 / 2))) := by
    unfold Near; rwa [show l + 1 / 2 - -(1 * (5 / 2)) = l + 3 by ring]
  have nr : Near (r + 1 / 2) (1 * (5 / 2)) := by
    unfold Near; rwa [show r + 1 / 2 - 1 * (5 / 2) = r - 2 by ring]
  have key : GridStep 1 6 Finset.univ (unitView 1 (0 - 1 / 2) (lowY h h i) (sees (gridX l r) (lowY h h) i))
      (gridX l r i + 1 / 2) (gridX l r i + 1 / 2, -(5 / 2)) := by
    rcases hs with rfl | rfl
    · rw [ite_eq_left rfl] at hsig
      refine heed_step (u' := r + 1 / 2) (h' := h) (.inl rfl) hv hsig nl nr (hmem 0 hi.1.symm) ?_
      intro q hq
      obtain ⟨j, rfl⟩ := hall q hq
      by_cases j0 : j = 0
      · subst j0; exact .inr (.inl rfl)
      by_cases j5 : j = 5
      · subst j5; exact .inr (.inr rfl)
      · exact .inl (hmid j j0 j5)
    · rw [ite_eq_right (by norm_num)] at hsig
      refine heed_step (u' := l + 1 / 2) (h' := h) (.inr rfl) hv hsig
        (by rw [show -(-1 * (5 / 2) : ℝ) = 1 * (5 / 2) by ring]; exact nr)
        (by rw [show (-1 * (5 / 2) : ℝ) = -(1 * (5 / 2)) by ring]; exact nl) (hmem 5 hi.2.symm) ?_
      intro q hq
      obtain ⟨j, rfl⟩ := hall q hq
      by_cases j0 : j = 0
      · subst j0; exact .inr (.inr rfl)
      by_cases j5 : j = 5
      · subst j5; exact .inr (.inl rfl)
      · exact .inl (hmid j j0 j5)
  have hrow : ¬ AllRow (cexPos (gridX l r) (lowY h h) i) (sees (gridX l r) (lowY h h) i) := by
    intro ha
    have := (all_sees.1 ha) 0 hi.1.symm
    simp only [cexPos, pt_one] at this
    rw [hy] at this
    exact hh this
  have := dest_in hl hr i (.inl hrow) (by rw [hu]; exact key)
  rw [this, hy]
  congr 1 <;> ring

end plane

/-! ## The run -/

/-- The start: all followers on one row, the leaders `skewH` lower, at `1/4` from their base columns, inwards. -/
def skewWorld : ColouredWorld := ⟨6, 2, col6, cexPos (gridX (-(11 / 4)) (7 / 4)) (lowY (-skewH) (-skewH))⟩

theorem start_l : |(-(11 / 4) : ℝ) + 3| < 1 / 3 := by norm_num [abs_of_pos]
theorem start_r : |(7 / 4 : ℝ) - 2| < 1 / 3 := by norm_num [abs_of_neg]

theorem skewWorld_wf : skewWorld.WellFormed :=
  ⟨by decide, cexPos_inj (framedIn start_l start_r).mono, by
    show ∀ i : Fin 6, ∃ j, j ≠ i ∧ col6 j = col6 i
    decide⟩

/-- The world, with its conditions. -/
def skewW : SepWorld := ⟨skewWorld, skewWorld_wf⟩

/-- The event runs of the second revision on this world, for the minimum move `1/4`. -/
abbrev SkewRun := SepERun (axesAt (1 / 4)) program skewW.1 skewW.junk

/-- The algorithm of these runs. -/
abbrev skewAlg := progAlg (axesAt (1 / 4)) program 6 2 skewW.junk

/-- The paths of these runs. -/
abbrev skewWays := colouredPaths (axesAt (1 / 4)) 6 2

/-- The robots are in the frame, and not on an unfinished row. -/
def Calm (p : Fin 6 → P) : Prop := InFrame 6 1 (0 - 1 / 2) (Finset.univ.image p) ∧ ¬ Uneven 6 p

/-- The state `s` occurs, and at every earlier moment the robots were in the frame and not on an unfinished
row. -/
def Shown (s : CexState (1 / 4)) : Prop :=
  ∃ r : SkewRun, r.c₀ = startConf (axesAt (1 / 4)) skewWorld ∧
    (∀ t, FramesOk (framesValue (axesAt (1 / 4)).frames) (r.adv t)) ∧
    ∃ N, r.state N = s ∧ ∀ u < N, Calm (r.posAt u)

theorem Shown.step {s : CexState (1 / 4)} (h : Shown s) (hs : Calm fun i => (s.conf i).1.1) (τ : ℝ)
    (e : Ev 6 P) : Shown (s.run skewAlg skewWays (stopAdv τ) e) := by
  obtain ⟨r, h0, hf, N, rfl, hc⟩ := h
  refine ⟨glue (sys := colouredSystem (axesAt (1 / 4)) 6 2) (alg := skewAlg) (paths := skewWays) r N
    (fun _ => e) (fun _ => stopAdv τ), h0,
    glue_adv (sys := colouredSystem (axesAt (1 / 4)) 6 2) (alg := skewAlg) (paths := skewWays)
      r N _ _ _ hf fun _ => stopAdv_ok _ τ, N + 1,
    glue_succ (sys := colouredSystem (axesAt (1 / 4)) 6 2) (alg := skewAlg) (paths := skewWays)
      r N e (stopAdv τ), fun u hu => ?_⟩
  have e1 := glue_state (sys := colouredSystem (axesAt (1 / 4)) 6 2) (alg := skewAlg) (paths := skewWays)
    r N (fun _ => e) (fun _ => stopAdv τ) u (by omega)
  have key : Calm fun i => ((r.state u).conf i).1.1 := by
    rcases Nat.lt_or_ge u N with hu' | hu'
    · exact hc u hu'
    · obtain rfl : u = N := by omega
      exact hs
  exact (congrArg (fun s : CexState (1 / 4) => Calm fun i => (s.conf i).1.1) e1).mpr key

theorem Shown.congr {s s' : CexState (1 / 4)} (h : Shown s) (e : s' = s) : Shown s' := e ▸ h

theorem Shown.admitted {s : CexState (1 / 4)} (h : Shown s) :
    ∃ r : SkewRun, EAdmitted (axesAt (1 / 4)) skewW.1 r ∧ ∃ N, r.state N = s ∧
      ∀ u < N, Calm (r.posAt u) := by
  obtain ⟨r, h0, hf, N, rfl, hc⟩ := h
  have e1 := glue_state (sys := colouredSystem (axesAt (1 / 4)) 6 2) (alg := skewAlg) (paths := skewWays)
    r N tailEv (fun _ => stopAdv 1)
  refine ⟨glue (sys := colouredSystem (axesAt (1 / 4)) 6 2) (alg := skewAlg) (paths := skewWays) r N
    tailEv (fun _ => stopAdv 1), ⟨h0,
    glue_fair (sys := colouredSystem (axesAt (1 / 4)) 6 2) (alg := skewAlg) (paths := skewWays) r N _,
    glue_adv (sys := colouredSystem (axesAt (1 / 4)) 6 2) (alg := skewAlg) (paths := skewWays)
      r N _ _ _ hf fun _ => stopAdv_ok _ 1⟩, N, e1 N le_rfl, fun u hu => ?_⟩
  have key : Calm fun i => ((r.state u).conf i).1.1 := hc u hu
  exact (congrArg (fun s : CexState (1 / 4) => Calm fun i => (s.conf i).1.1) (e1 u hu.le)).mpr key

/-- The robots can be at `(x, y)` with the pending targets `t`. -/
def Go (x y : Fin 6 → ℝ) (t : Fin 6 → Option P) : Prop := Shown (stateOf (1 / 4) x y t)

section moves

variable {x y x' y' : Fin 6 → ℝ} {t t' : Fin 6 → Option P}

theorem Go.start : Go (gridX (-(11 / 4)) (7 / 4)) (lowY (-skewH) (-skewH)) (fun _ => none) := by
  obtain ⟨r, hr⟩ := exists_admitted (axesAt (1 / 4)) program skewWorld skewW.junk (by decide)
  refine ⟨r, hr.1, hr.2.2, 0, ?_, fun u hu => absurd hu (Nat.not_lt_zero u)⟩
  show (⟨r.c₀, fun _ => .idle⟩ : CexState (1 / 4)) = _
  rw [hr.1]
  rfl

theorem Go.look (h : Go x y t) (hs : Calm (cexPos x y)) (i : Fin 6) (hi : t i = none) (τ : ℝ) {D q : P}
    (hD : worldDest 1 (cexPos x y i) (sees x y i) = D)
    (hq : q = D ∧ τ = 1 ∨ 0 ≤ τ ∧ τ < 1 ∧ 1 / 4 ≤ τ * dist (cexPos x y i) D ∧
      q = cexPos x y i + τ • (D - cexPos x y i))
    (ht : t' = Function.update t i (some q)) : Go x y t' := by
  subst ht
  have hp : (stateOf (1 / 4) x y t).phase i = .idle := by
    show phaseOf _ (t i) = _
    rw [hi]; rfl
  have hl := program_look (1 / 4) (stopAdv τ) (fun j => (cexPos x y j, col6 j)) i (stopAdv_ok _ τ)
  have hR : ((stopAdv τ).frames i).R 0 0 = 1 := by simp [stopAdv, compassFrame]
  rw [hR] at hl
  have e0 := run_look (alg := skewAlg) (paths := skewWays) (stateOf (1 / 4) x y t) (stopAdv τ) i hp
  have h1 := Shown.step h hs τ (.look i)
  have h2 := h1.step ((congrArg (fun s : CexState (1 / 4) => Calm fun i => (s.conf i).1.1) e0).mpr hs) τ (.compute i)
  have e := run_look_compute (alg := skewAlg) (paths := skewWays) _ (stopAdv τ) (stopAdv τ) i hp
  refine h2.congr (EState.ext' (update_ext rfl fun _ _ => rfl) (update_ext ?_ fun j hj => ?_) |>.trans e.symm)
  · show phaseOf _ (Function.update t i (some q) i) = _
    rw [Function.update_self]
    refine congrArg Phase.moving ?_
    rw [← stop_eq hq, ← hD, ← hl]
    rfl
  · show phaseOf _ (Function.update t i (some q) j) = phaseOf _ (t j)
    rw [Function.update_of_ne hj]

theorem Go.progress (h : Go x y t) (hs : Calm (cexPos x y)) (i : Fin 6) {z : P} (hi : t i = some z)
    (a b : ℝ) (hq : pt a b ∈ segment ℝ (cexPos x y i) z) (hx : x' = Function.update x i a)
    (hy : y' = Function.update y i b) : Go x' y' t := by
  subst hx hy
  have hp : (stateOf (1 / 4) x y t).phase i = .moving z := by
    show phaseOf _ (t i) = _
    rw [hi]; rfl
  have h2 := Shown.step h hs 1 (.progress i (pt a b))
  have e := run_progress (alg := skewAlg) (paths := skewWays) _ (stopAdv 1) i z (pt a b) hp hq
  exact (h2.congr e.symm).congr (EState.ext' (conf_update _ x y t i a b) rfl)

theorem Go.arrive (h : Go x y t) (hs : Calm (cexPos x y)) (i : Fin 6) (a b : ℝ)
    (hi : t i = some (pt a b)) (hx : x' = Function.update x i a) (hy : y' = Function.update y i b)
    (ht : t' = Function.update t i none) : Go x' y' t' := by
  subst hx hy ht
  have hp : (stateOf (1 / 4) x y t).phase i = .moving (pt a b) := by
    show phaseOf _ (t i) = _
    rw [hi]; rfl
  have h2 := Shown.step h hs 1 (.arrive i)
  have e := run_arrive (alg := skewAlg) (paths := skewWays) _ (stopAdv 1) i (pt a b) hp
  refine h2.congr ((EState.ext' (conf_update _ x y t i a b) (update_ext ?_ fun j hj => ?_)).trans e.symm)
  · show phaseOf _ (Function.update t i none i) = _
    rw [Function.update_self]; rfl
  · show phaseOf _ (Function.update t i none j) = phaseOf _ (t j)
    rw [Function.update_of_ne hj]

end moves

theorem calm_of {l r : ℝ} {y : Fin 6 → ℝ} (hl : |l + 3| < 1 / 3) (hr : |r - 2| < 1 / 3)
    (h : (∃ i j, y i ≠ y j) ∨ (l = -3 ∧ r = 2)) : Calm (cexPos (gridX l r) y) := by
  refine ⟨image_pos _ _ 0 ▸ inFrameIn hl hr 0, fun hu => ?_⟩
  rcases h with ⟨i, j, h⟩ | ⟨rfl, rfl⟩
  · exact h (by simpa [cexPos] using hu.1 i j)
  · exact hu.2 ⟨_, _, equi_base y⟩

/-- A point on a way, in coordinates. -/
theorem on_way {a b a' b' a'' b'' β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) (e1 : a'' = a + β * (a' - a))
    (e2 : b'' = b + β * (b' - b)) : pt a'' b'' ∈ segment ℝ (pt a b) (pt a' b') := by
  rw [segment_eq_image']
  refine ⟨β, ⟨h0, h1⟩, ?_⟩
  refine AxisMap.ext_P ?_ ?_
  · simp [e1]
  · simp [e2]

/-- The heights while the followers go down. -/
def fallY (a b c d : ℝ) : Fin 6 → ℝ := ![-(1 / 6), a, b, c, d, -(1 / 6)]

/-- The pending targets at the end: every follower goes `5/2` down. -/
def fallT : Fin 6 → Option P :=
  ![none, some (pt (-2) (-(5 / 2))), some (pt (-1) (-(5 / 2))), some (pt 0 (-(5 / 2))),
    some (pt 1 (-(5 / 2))), none]

theorem skew_l : |(-3 + skewH) + 3| < 1 / 3 := by
  rw [show -3 + skewH + 3 = skewH by ring, abs_of_pos (by linarith [skewH_pos])]; exact skewH_lt
theorem skew_r : |(2 - skewH) - 2| < 1 / 3 := by
  rw [show 2 - skewH - 2 = -skewH by ring, abs_neg, abs_of_pos (by linarith [skewH_pos])]; exact skewH_lt

/-- **The run**: all six robots come to one height with both leaders off their bases and every follower on its way
down. -/
theorem go_row : Go (gridX (-3 + skewH) (2 - skewH))
    (fallY (-(1 / 6)) (-(1 / 6)) (-(1 / 6)) (-(1 / 6))) fallT := by
  have h0 := skewH_pos
  have h3 := skewH_lt
  have hne : -skewH ≠ 0 := by linarith
  have base_l : |(-3 : ℝ) + 3| < 1 / 3 := by norm_num
  have base_r : |(2 : ℝ) - 2| < 1 / 3 := by norm_num
  have six_l : |(-3 + 1 / 6 : ℝ) + 3| < 1 / 3 := by norm_num [abs_of_pos]
  have six_r : |(2 - 1 / 6 : ℝ) - 2| < 1 / 3 := by norm_num [abs_of_neg]
  have low : ∀ a b : ℝ, a ≠ 0 → ∃ i j, lowY a b i ≠ lowY a b j := fun a b h => ⟨0, 1, h⟩
  have low' : ∀ a b : ℝ, b ≠ 0 → ∃ i j, lowY a b i ≠ lowY a b j := fun a b h => ⟨5, 1, h⟩
  -- the leaders look at the start and go back
  have c0 := calm_of (y := lowY (-skewH) (-skewH)) start_l start_r (.inl (low _ _ hne))
  have P1 : Pair 1 (-(11 / 4) + 1 / 2) (7 / 4 + 1 / 2) :=
    ⟨.inl rfl, .inr (by norm_num [abs_of_pos]), .inr (by norm_num [abs_of_neg])⟩
  have P2 : Pair (-1) (7 / 4 + 1 / 2) (-(11 / 4) + 1 / 2) :=
    ⟨.inr rfl, .inr (by norm_num [abs_of_neg]), .inr (by norm_num [abs_of_pos])⟩
  have g1 := Go.start.look c0 0 rfl 1 (q := pt (-3) (-skewH))
    (t' := ![some (pt (-3) (-skewH)), none, none, none, none, none])
    (dest0 start_l start_r (g := skewH) (by ring) (.inl hne) (P1.back (by norm_num [abs_of_pos])))
    (.inl ⟨congrArg₂ pt (by norm_num) (by ring), rfl⟩) (by funext j; fin_cases j <;> rfl)
  have g2 := g1.look c0 5 rfl 1 (q := pt 2 (-skewH))
    (t' := ![some (pt (-3) (-skewH)), none, none, none, none, some (pt 2 (-skewH))])
    (dest5 start_l start_r (g := skewH) (by ring) (.inl hne) (P2.back (by norm_num [abs_of_neg])))
    (.inl ⟨congrArg₂ pt (by norm_num) (by ring), rfl⟩) (by funext j; fin_cases j <;> rfl)
  -- they pass the signal points for the second columns
  have g3 := g2.progress c0 0 rfl (-3 + 1 / 6) (-skewH) (x' := gridX (-3 + 1 / 6) (7 / 4))
    (y' := lowY (-skewH) (-skewH))
    (on_way (β := 1 / 3) (by norm_num) (by norm_num)
      (by show (-3 + 1 / 6 : ℝ) = -(11 / 4) + 1 / 3 * (-3 - -(11 / 4)); norm_num)
      (by show -skewH = -skewH + 1 / 3 * (-skewH - -skewH); ring))
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)
  have g4 := g3.progress (calm_of six_l start_r (.inl (low _ _ hne))) 5 rfl (2 - 1 / 6) (-skewH)
    (x' := gridX (-3 + 1 / 6) (2 - 1 / 6)) (y' := lowY (-skewH) (-skewH))
    (on_way (β := 1 / 3) (by norm_num) (by norm_num)
      (by show (2 - 1 / 6 : ℝ) = 7 / 4 + 1 / 3 * (2 - 7 / 4); norm_num)
      (by show -skewH = -skewH + 1 / 3 * (-skewH - -skewH); ring))
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)
  have c4 := calm_of (y := lowY (-skewH) (-skewH)) six_l six_r (.inl (low _ _ hne))
  -- the second columns look
  have x2 : ∀ l r : ℝ, gridX l r 2 = -1 := fun _ _ => rfl
  have x3 : ∀ l r : ℝ, gridX l r 3 = 0 := fun _ _ => rfl
  have x1 : ∀ l r : ℝ, gridX l r 1 = -2 := fun _ _ => rfl
  have x4 : ∀ l r : ℝ, gridX l r 4 = 1 := fun _ _ => rfl
  have g5 := g4.look c4 2 rfl 1 (q := pt (-1) (-(5 / 2)))
    (t' := ![some (pt (-3) (-skewH)), none, some (pt (-1) (-(5 / 2))), none, none, some (pt 2 (-skewH))])
    (dest_heed six_l six_r hne (i := 2) (by decide) (.inl rfl) (.inr (by rw [x2]; norm_num)) (by
      rw [ite_eq_left rfl, x2, show (-1 + 1 / 2 : ℝ) = -(1 * (1 / 2)) by norm_num, sig_far2 (.inl rfl)]
      exact Prod.ext (by norm_num) (by simp)))
    (.inl ⟨rfl, rfl⟩) (by funext j; fin_cases j <;> rfl)
  have g6 := g5.look c4 3 rfl 1 (q := pt 0 (-(5 / 2)))
    (t' := ![some (pt (-3) (-skewH)), none, some (pt (-1) (-(5 / 2))), some (pt 0 (-(5 / 2))), none,
      some (pt 2 (-skewH))])
    (dest_heed six_l six_r hne (i := 3) (by decide) (.inr rfl) (.inr (by rw [x3]; norm_num)) (by
      rw [ite_eq_right (by norm_num), x3, show (0 + 1 / 2 : ℝ) = -(-1 * (1 / 2)) by norm_num,
        sig_far2 (.inr rfl)]
      exact Prod.ext (by norm_num) (by simp)))
    (.inl ⟨rfl, rfl⟩) (by funext j; fin_cases j <;> rfl)
  -- the leaders arrive at their bases
  have g7 := g6.arrive c4 0 (-3) (-skewH) rfl (x' := gridX (-3) (2 - 1 / 6)) (y' := lowY (-skewH) (-skewH))
    (t' := ![none, none, some (pt (-1) (-(5 / 2))), some (pt 0 (-(5 / 2))), none, some (pt 2 (-skewH))])
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)
  have g8 := g7.arrive (calm_of base_l six_r (.inl (low _ _ hne))) 5 2 (-skewH) rfl (x' := gridX (-3) 2)
    (y' := lowY (-skewH) (-skewH))
    (t' := ![none, none, some (pt (-1) (-(5 / 2))), some (pt 0 (-(5 / 2))), none, none])
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)
  have cb : ∀ y : Fin 6 → ℝ, Calm (cexPos (gridX (-3) 2) y) := fun y => calm_of base_l base_r (.inr ⟨rfl, rfl⟩)
  -- they go up and are stopped at the height of the followers
  have P3 : Pair 1 (-(1 * (5 / 2))) (2 + 1 / 2) := ⟨.inl rfl, .inl rfl, .inl (by norm_num)⟩
  have P4 : Pair (-1) (-(-1 * (5 / 2))) (-3 + 1 / 2) := ⟨.inr rfl, .inl rfl, .inl (by norm_num)⟩
  have hpos : 0 < skewH + 5 / 2 := by linarith
  have hdist : ∀ a : ℝ, dist (pt a (-skewH)) (pt a (5 / 2)) = skewH + 5 / 2 := by
    intro a
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp only [pt_zero, pt_one, dist_self, Real.dist_eq]
    rw [show -skewH - 5 / 2 = -(skewH + 5 / 2) by ring, abs_neg, abs_of_pos hpos]
    simpa using Real.sqrt_sq hpos.le
  have hstop : ∀ a : ℝ, pt a 0 = pt a (-skewH) +
      (skewH / (skewH + 5 / 2)) • (pt a (5 / 2) - pt a (-skewH)) := by
    intro a
    refine AxisMap.ext_P (by simp) ?_
    simp only [pt_one, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    field_simp
    ring
  have hτ : ∀ a : ℝ, 0 ≤ skewH / (skewH + 5 / 2) ∧ skewH / (skewH + 5 / 2) < 1 ∧
      1 / 4 ≤ skewH / (skewH + 5 / 2) * dist (pt a (-skewH)) (pt a (5 / 2)) ∧
      pt a 0 = pt a (-skewH) + (skewH / (skewH + 5 / 2)) • (pt a (5 / 2) - pt a (-skewH)) := by
    intro a
    refine ⟨by positivity, by rw [div_lt_one hpos]; linarith, ?_, hstop a⟩
    rw [hdist, div_mul_cancel₀ _ hpos.ne']; exact h0.le
  have g9 := g8.look (cb _) 0 rfl (skewH / (skewH + 5 / 2)) (D := pt (-3) (5 / 2)) (q := pt (-3) 0)
    (t' := ![some (pt (-3) 0), none, some (pt (-1) (-(5 / 2))), some (pt 0 (-(5 / 2))), none, none])
    ((dest0 base_l base_r (g := skewH) (by ring) (.inl hne)
      (by have := P3.climb (by norm_num); rwa [show (-(1 * (5 / 2)) : ℝ) = -3 + 1 / 2 by norm_num] at this)).trans
        (congrArg₂ pt (by norm_num) (by ring)))
    (.inr (hτ (-3))) (by funext j; fin_cases j <;> rfl)
  have g10 := g9.look (cb _) 5 rfl (skewH / (skewH + 5 / 2)) (D := pt 2 (5 / 2)) (q := pt 2 0)
    (t' := ![some (pt (-3) 0), none, some (pt (-1) (-(5 / 2))), some (pt 0 (-(5 / 2))), none, some (pt 2 0)])
    ((dest5 base_l base_r (g := skewH) (by ring) (.inl hne)
      (by have := P4.climb (by norm_num); rwa [show (-(-1 * (5 / 2)) : ℝ) = 2 + 1 / 2 by norm_num] at this)).trans
        (congrArg₂ pt (by norm_num) (by ring)))
    (.inr (hτ 2)) (by funext j; fin_cases j <;> rfl)
  have g11 := g10.arrive (cb _) 0 (-3) 0 rfl (x' := gridX (-3) 2) (y' := lowY 0 (-skewH))
    (t' := ![none, none, some (pt (-1) (-(5 / 2))), some (pt 0 (-(5 / 2))), none, some (pt 2 0)])
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)
  have g12 := g11.arrive (cb _) 5 2 0 rfl (x' := gridX (-3) 2) (y' := lowY 0 0)
    (t' := ![none, none, some (pt (-1) (-(5 / 2))), some (pt 0 (-(5 / 2))), none, none])
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)
  -- they signal to the nearest followers
  have g13 := g12.look (cb _) 0 rfl 1 (q := pt (-3 + skewH) (-(1 / 6)))
    (t' := ![some (pt (-3 + skewH) (-(1 / 6))), none, some (pt (-1) (-(5 / 2))), some (pt 0 (-(5 / 2))),
      none, none])
    (dest0 base_l base_r (g := 0) (by ring) (.inr ⟨rfl, rfl⟩)
      (by have := P3.signal (by norm_num); rwa [show (-(1 * (5 / 2)) : ℝ) = -3 + 1 / 2 by norm_num] at this))
    (.inl ⟨congrArg₂ pt (by ring) (by ring), rfl⟩) (by funext j; fin_cases j <;> rfl)
  have g14 := g13.look (cb _) 5 rfl 1 (q := pt (2 - skewH) (-(1 / 6)))
    (t' := ![some (pt (-3 + skewH) (-(1 / 6))), none, some (pt (-1) (-(5 / 2))), some (pt 0 (-(5 / 2))),
      none, some (pt (2 - skewH) (-(1 / 6)))])
    (dest5 base_l base_r (g := 0) (by ring) (.inr ⟨rfl, rfl⟩)
      (by have := P4.signal (by norm_num); rwa [show (-(-1 * (5 / 2)) : ℝ) = 2 + 1 / 2 by norm_num] at this))
    (.inl ⟨congrArg₂ pt (by ring) (by ring), rfl⟩) (by funext j; fin_cases j <;> rfl)
  have g15 := g14.arrive (cb _) 0 (-3 + skewH) (-(1 / 6)) rfl (x' := gridX (-3 + skewH) 2)
    (y' := lowY (-(1 / 6)) 0)
    (t' := ![none, none, some (pt (-1) (-(5 / 2))), some (pt 0 (-(5 / 2))), none,
      some (pt (2 - skewH) (-(1 / 6)))])
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)
  have g16 := g15.arrive (calm_of skew_l base_r (.inl (low _ _ (by norm_num)))) 5 (2 - skewH) (-(1 / 6)) rfl
    (x' := gridX (-3 + skewH) (2 - skewH)) (y' := lowY (-(1 / 6)) (-(1 / 6)))
    (t' := ![none, none, some (pt (-1) (-(5 / 2))), some (pt 0 (-(5 / 2))), none, none])
    (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)
  have c16 := calm_of (y := lowY (-(1 / 6)) (-(1 / 6))) skew_l skew_r (.inl (low _ _ (by norm_num)))
  -- the nearest followers look
  have g17 := g16.look c16 1 rfl 1 (q := pt (-2) (-(5 / 2)))
    (t' := ![none, some (pt (-2) (-(5 / 2))), some (pt (-1) (-(5 / 2))), some (pt 0 (-(5 / 2))), none, none])
    (dest_heed skew_l skew_r (by norm_num) (i := 1) (by decide) (.inl rfl) (.inl (by rw [x1]; norm_num)) (by
      rw [ite_eq_left rfl, x1, show (-2 + 1 / 2 : ℝ) = -(1 * (3 / 2)) by norm_num, sig_near2 (.inl rfl)]
      exact Prod.ext (by ring) (by norm_num)))
    (.inl ⟨rfl, rfl⟩) (by funext j; fin_cases j <;> rfl)
  have g18 := g17.look c16 4 rfl 1 (q := pt 1 (-(5 / 2))) (t' := fallT)
    (dest_heed skew_l skew_r (by norm_num) (i := 4) (by decide) (.inr rfl) (.inl (by rw [x4]; norm_num)) (by
      rw [ite_eq_right (by norm_num), x4, show (1 + 1 / 2 : ℝ) = -(-1 * (3 / 2)) by norm_num,
        sig_near2 (.inr rfl)]
      exact Prod.ext (by ring) (by norm_num)))
    (.inl ⟨rfl, rfl⟩) (by funext j; fin_cases j <;> rfl)
  -- all followers go down to the height of the leaders
  have way : ∀ a : ℝ, pt a (-(1 / 6)) ∈ segment ℝ (pt a 0) (pt a (-(5 / 2))) := fun a =>
    on_way (β := 1 / 15) (by norm_num) (by norm_num) (by ring) (by norm_num)
  have cf : ∀ a b c : ℝ, Calm (cexPos (gridX (-3 + skewH) (2 - skewH)) (fallY a b c 0)) := fun a b c =>
    calm_of skew_l skew_r (.inl ⟨0, 4, by show -(1 / 6 : ℝ) ≠ 0; norm_num⟩)
  have g19 := g18.progress c16 1 rfl (-2) (-(1 / 6)) (x' := gridX (-3 + skewH) (2 - skewH))
    (y' := fallY (-(1 / 6)) 0 0 0) (way _) (by funext j; fin_cases j <;> rfl)
    (by funext j; fin_cases j <;> rfl)
  have g20 := g19.progress (cf _ _ _) 2 rfl (-1) (-(1 / 6)) (x' := gridX (-3 + skewH) (2 - skewH))
    (y' := fallY (-(1 / 6)) (-(1 / 6)) 0 0) (way _) (by funext j; fin_cases j <;> rfl)
    (by funext j; fin_cases j <;> rfl)
  have g21 := g20.progress (cf _ _ _) 3 rfl 0 (-(1 / 6)) (x' := gridX (-3 + skewH) (2 - skewH))
    (y' := fallY (-(1 / 6)) (-(1 / 6)) (-(1 / 6)) 0) (way _) (by funext j; fin_cases j <;> rfl)
    (by funext j; fin_cases j <;> rfl)
  exact g21.progress (cf _ _ _) 4 rfl 1 (-(1 / 6)) (way _) (by funext j; fin_cases j <;> rfl)
    (by funext j; fin_cases j <;> rfl)

/-! ## The refutations -/

theorem fall_flat (j : Fin 6) : fallY (-(1 / 6)) (-(1 / 6)) (-(1 / 6)) (-(1 / 6)) j = -(1 / 6) := by
  fin_cases j <;> rfl

/-- The row of the end is not equidistant. -/
theorem uneven_end : Uneven 6 (cexPos (gridX (-3 + skewH) (2 - skewH))
    (fallY (-(1 / 6)) (-(1 / 6)) (-(1 / 6)) (-(1 / 6)))) := by
  refine ⟨fun a b => ?_, ?_⟩
  · simp only [cexPos, pt_one, fall_flat]
  · rintro ⟨α, c, he⟩
    rw [image_pos _ _ 0, pos_sees] at he
    have hx := (framedIn skew_l skew_r).mono
    have e0 := equi_gaps hx he 0
    have e1 := equi_gaps hx he 1
    have e2 := equi_gaps hx he 2
    change -3 + skewH = c + α * (((0 : ℕ) : ℝ) - 5 / 2) at e0
    change (-2 : ℝ) = c + α * (((1 : ℕ) : ℝ) - 5 / 2) at e1
    change (-1 : ℝ) = c + α * (((2 : ℕ) : ℝ) - 5 / 2) at e2
    push_cast at e0 e1 e2
    linarith [skewH_pos]

/-- The run at the end, with all that the refutations need. -/
theorem exists_skew : ∃ r : SkewRun, EAdmitted (axesAt (1 / 4)) skewW.1 r ∧ ∃ N,
    r.posAt N = cexPos (gridX (-3 + skewH) (2 - skewH))
      (fallY (-(1 / 6)) (-(1 / 6)) (-(1 / 6)) (-(1 / 6))) ∧
    aimAt r N (1 : Fin 6) = pt (-2) (-(5 / 2)) ∧ ∀ u < N, Calm (r.posAt u) := by
  obtain ⟨r, hr, N, hN, hc⟩ := go_row.admitted
  refine ⟨r, hr, N, ?_, ?_, hc⟩
  · funext i
    show ((r.state N).conf i).1.1 = _
    rw [hN]; rfl
  · show aimBy program (r.state N) (1 : Fin 6) = _
    rw [hN]; rfl

/-- **`SkewRow` is false**: from a start with nobody on a move, inside one frame, six robots of two colours come to
one row with both leaders off their bases, while every follower is on its way to a row `5/2` below the start. -/
theorem not_skewRow : ¬ SkewRow := by
  intro h
  obtain ⟨r, hr, N, hN, ha, hc⟩ := exists_skew
  have h0 := start_eq hr
  have hx : Function.Injective fun i => r.posAt 0 i 0 := by
    rw [h0.1]; exact inj_see (framedIn start_l start_r).mono
  obtain ⟨L, R, k, ho⟩ := h (1 / 4) (by norm_num) skewW r hr (by decide)
    ⟨(0 : Fin 6), (1 : Fin 6), by decide⟩ 1 (0 - 1 / 2) 0 N (Nat.zero_le N) hx
    (fun i => by rw [h0.1, h0.2.1]) (fun u _ hu => hc u hu)
    (by rw [hN]; exact image_pos _ _ 0 ▸ inFrameIn skew_l skew_r 0) (by rw [hN]; exact uneven_end)
  have e := ho.flat (1 : Fin 6)
  rw [ha, hN] at e
  simp only [cexPos, pt_one, fall_flat] at e
  norm_num at e

theorem exists_spot {S : Finset P} {o p p' : P} (h : 0 < rightOf S (o 0)) : ∃ z, IsSpot S o p p' z := by
  have h' : (0 : ℝ) < rightOf S (o 0) := by exact_mod_cast h
  have hne : ((leftOf S (o 0) : ℝ) + rightOf S (o 0)) ≠ 0 := by positivity
  refine ⟨(rightOf S (o 0) * p 0 + leftOf S (o 0) * p' 0) / ((leftOf S (o 0) : ℝ) + rightOf S (o 0)), ?_⟩
  unfold IsSpot
  field_simp

/-- **`P2_row_aim` is false**, by the same run: on this unfinished row a follower has a vertical move left. -/
theorem not_P2_row_aim : ¬ P2_row_aim := by
  intro h
  obtain ⟨r, hr, N, hN, ha, -⟩ := exists_skew
  have hx := (framedIn skew_l skew_r).mono
  have hu := uneven_end
  have h' := h (1 / 4) (by norm_num) skewW r hr (by decide) ⟨(0 : Fin 6), (1 : Fin 6), by decide⟩ N
  rw [hN] at h'
  have ex : ∀ j : Fin 6, cexPos (gridX (-3 + skewH) (2 - skewH))
      (fallY (-(1 / 6)) (-(1 / 6)) (-(1 / 6)) (-(1 / 6))) j 0 = gridX (-3 + skewH) (2 - skewH) j :=
    fun j => by simp [cexPos]
  obtain ⟨z, hz⟩ := exists_spot (S := Finset.univ.image (cexPos (gridX (-3 + skewH) (2 - skewH))
      (fallY (-(1 / 6)) (-(1 / 6)) (-(1 / 6)) (-(1 / 6)))))
    (o := cexPos (gridX (-3 + skewH) (2 - skewH)) (fallY (-(1 / 6)) (-(1 / 6)) (-(1 / 6)) (-(1 / 6))) 1)
    (p := cexPos (gridX (-3 + skewH) (2 - skewH)) (fallY (-(1 / 6)) (-(1 / 6)) (-(1 / 6)) (-(1 / 6))) 0)
    (p' := cexPos (gridX (-3 + skewH) (2 - skewH)) (fallY (-(1 / 6)) (-(1 / 6)) (-(1 / 6)) (-(1 / 6))) 5)
    (Finset.card_pos.2 ⟨_, Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ (5 : Fin 6)), by
      rw [ex, ex]; exact hx (by decide)⟩⟩)
  have hj : ∀ j : Fin 6, (cexPos (gridX (-3 + skewH) (2 - skewH)) (fallY (-(1 / 6)) (-(1 / 6)) (-(1 / 6)) (-(1 / 6))) 0) 0 ≤
      (cexPos (gridX (-3 + skewH) (2 - skewH)) (fallY (-(1 / 6)) (-(1 / 6)) (-(1 / 6)) (-(1 / 6))) j) 0 ∧
      (cexPos (gridX (-3 + skewH) (2 - skewH)) (fallY (-(1 / 6)) (-(1 / 6)) (-(1 / 6)) (-(1 / 6))) j) 0 ≤
      (cexPos (gridX (-3 + skewH) (2 - skewH)) (fallY (-(1 / 6)) (-(1 / 6)) (-(1 / 6)) (-(1 / 6))) 5) 0 := by
    intro j
    rw [ex, ex, ex]
    exact ⟨hx.monotone (Fin.zero_le _), hx.monotone (Fin.le_last _)⟩
  have key := (h' (inj_see hx) hu.1 hu.2 (1 : Fin 6) (0 : Fin 6) (5 : Fin 6) (fun j => hj j) z hz).1
  rw [ha] at key
  simp only [cexPos, pt_one, fall_flat] at key
  norm_num at key

end

end MobilityMatters.Survey.Separation.Async.Revised.Two
