module

public import MobilityMatters.Formalization.Bound.LinearSearch.LineTwoEmerging
public import MobilityMatters.Survey.LinearSearch.Shared.SliceAdmissibleCommon
public import MobilityMatters.Techniques.LinePlan.Motions
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

/-!
# Rows of the variant `line-two-emerging`: two wireless robots, upper bound `3 + √6`

[Georgiou2026Emerging] (arXiv v1), Theorem 3 (Section 4.1, with Lemma 4, p. 11), for two wireless
robots and the fully-informed ratio (time over `max{|x|, τ}`).  The model is
`EmergingModels.model_line_two_emerging` (audit: hub task #871).

| Source | Lean name | Status |
|---|---|---|
| Theorem 3, fully-informed ratio at most `3 + √6` | `obligation_Georgiou2026Emerging_line_two_emerging_0_at_model` | PROVED |
| Lemma 4, for the base `b = 3 + √6` | `exists_visit` | PROVED |
| Lemma 4, for a general base `b > 1` | none | NOT STATED |
| Theorem 3, emergence-aware ratio | none | NOT STATED here (the row is booked on the fully-informed ratio) |

**The strategy.** Let `b = 3 + √6`, the root above `1` of `3 + 2b/(b - 1) = b`.  Before the first
detection robot `1` makes the excursions `0 → b^i → 0`, `i = 0, 1, 2, …`, on the positive half-line,
and robot `0` makes the mirrored ones.  At the first detection the other robot, which is then at `-x`,
walks to the target `x` and arrives `2|x|` later.  The detection time is the first time `≥ τ` at which
the excursions are at the distance `|x|` (`detect`).

**The proof** (`exists_visit`).  Excursion `i` starts at `home i = 2 (b^i - 1)/(b - 1)` and visits `x`
at `home i + x` and at `home (i + 1) - x`.  Let `i` be the first excursion with `x ≤ b^i` whose second
visit is not before `s`.  If its first visit is before `s`, the second one is used, and
`home (i + 1) + x ≤ b (home i + x)`.  Otherwise the first visit is used: for `i = 0` it costs `3x`; for
`i > 0` excursion `i - 1` was too short, and `home i ≤ (b - 3) x`, or it passed `x` before `s`, and the
cost is at most `s + 4x ≤ 5 max{x, s}`.

**Deviations.**
* Those of the model: `|x| ≥ 1`, deterministic strategies, and the evacuation goal asks every robot to
  be at the target at some time between `τ` and the deadline.  Here both robots stay there.
* Lemma 4 has a turn at `b^i` for every integer `i`; the excursions here are those with `i ≥ 0`, which is
  enough for `|x| ≥ 1`.
* The engine's `reports` field cannot read `τ`.  A robot's report is therefore set at every time at which
  it is at the target for some emergence time.  Neither the goal, the measure nor the causality
  condition of the model reads this field.
* `CausalE` also compares instances that are not well formed.  On an instance whose target no robot can
  detect (`Detectable` fails) the robots keep to their excursions; no well-formed instance is of this kind.
* `Emergence.rclaim_of_revisits` does not apply: it is for strategies that never react to a detection.
-/

namespace MobilityMatters.Survey.LinearSearch.Rows.LineTwoEmergingUpper

open MobilityMatters.Formalization
open MobilityMatters.Search
open MobilityMatters.Assemble.Search
open MobilityMatters.Assemble.Search.Assumptions
open MobilityMatters.Assemble.Search.Emergence
open MobilityMatters.Survey.EvacuationRows.LinePlan
open MobilityMatters.Survey.LinearSearch.EmergingModels

/-! ## The excursions -/

/-- The base of the excursions, `3 + √6`. -/
noncomputable def base : ℝ := 3 + Real.sqrt 6

/-- The base is above `5` and solves `b² = 6b - 3`, that is `3 + 2b/(b - 1) = b`. -/
theorem base_facts : 5 < base ∧ base * base = 6 * base - 3 := by
  have h := Real.mul_self_sqrt (show (0 : ℝ) ≤ 6 by norm_num)
  have h0 := Real.sqrt_nonneg 6
  unfold base
  constructor <;> nlinarith

/-- The time at which excursion `i` starts, at the origin. -/
noncomputable def home (i : ℕ) : ℝ := 2 * (base ^ i - 1) / (base - 1)

/-- The start of excursion `i`, without the division. -/
theorem home_mul (i : ℕ) : (base - 1) * home i = 2 * (base ^ i - 1) := by
  have h := base_facts.1
  unfold home
  exact mul_div_cancel₀ _ (by linarith)

/-- Excursion `0` starts at the origin: `home 0 = 0`, since the formula `2 * (base ^ i - 1) / (base - 1)` gives `0` at `i = 0`. -/
theorem home_zero : home 0 = 0 := by simp [home]

/-- Excursion `i` lasts `2 b^i`. -/
theorem home_succ (i : ℕ) : home (i + 1) = home i + 2 * base ^ i := by
  have h := base_facts.1
  have hne : base - 1 ≠ 0 := by linarith
  apply mul_left_cancel₀ hne
  rw [mul_add, home_mul, home_mul, pow_succ]
  ring

/-- Every power of the base is positive: `0 < base ^ i` for all `i : Nat`, because `base > 5` by `base_facts`. -/
theorem pow_base_pos (i : ℕ) : 0 < base ^ i :=
  pow_pos (by linarith [base_facts.1]) i

/-- Excursion start times are monotone: `Monotone home`, so a later excursion starts no earlier than an earlier one. This follows from `home_succ` and `pow_base_pos`. -/
theorem home_mono : Monotone home :=
  monotone_nat_of_le_succ fun i => by linarith [home_succ i, pow_base_pos i]

/-- Every excursion starts at a nonnegative time: `0 <= home i` for all `i : Nat`, since `home 0 = 0` by `home_zero` and `home` is monotone. -/
theorem home_nonneg (i : ℕ) : 0 ≤ home i := home_zero ▸ home_mono (Nat.zero_le i)

/-- The **excursions**: the distance from the origin at the time `t` is the distance in time to the
nearest visit of the origin. -/
noncomputable def excursion (t : ℝ) : ℝ := Metric.infDist t (Set.range home)

/-- The excursions have speed at most `1`. -/
theorem excursion_abs (s t : ℝ) : |excursion t - excursion s| ≤ |t - s| := by
  have h := (Metric.lipschitz_infDist_pt (Set.range home)).dist_le_mul t s
  simpa [Real.dist_eq, excursion] using h

/-- At time `0` the excursions are at the origin: `excursion 0 = 0`. This holds because `0` is a visit of the origin (`0 = home 0` by `home_zero`), so the distance to `Set.range home` is `0`. -/
theorem excursion_zero : excursion 0 = 0 :=
  Metric.infDist_zero_of_mem ⟨0, home_zero⟩

/-- The excursion distance function is continuous: `Continuous excursion`. This is continuity of `Metric.infDist` to the set `Set.range home` of visits of the origin. -/
theorem excursion_continuous : Continuous excursion := Metric.continuous_infDist_pt _

/-- The excursions are at `x` when the nearest visit of the origin is `x` away. -/
theorem excursion_eq {t x : ℝ} (i : ℕ) (hi : |t - home i| = x) (h : ∀ j, x ≤ |t - home j|) :
    excursion t = x := by
  apply le_antisymm
  · rw [← hi, ← Real.dist_eq]
    exact Metric.infDist_le_dist_of_mem ⟨i, rfl⟩
  · refine (Metric.le_infDist (Set.range_nonempty home)).2 ?_
    rintro _ ⟨j, rfl⟩
    rw [Real.dist_eq]
    exact h j

/-- During excursion `i`, a time at least `x` away from both ends is at least `x` away from every
visit of the origin. -/
theorem away {t x : ℝ} (i : ℕ) (h1 : home i + x ≤ t) (h2 : t ≤ home (i + 1) - x) (j : ℕ) :
    x ≤ |t - home j| := by
  rcases Nat.lt_or_ge i j with h | h
  · have := home_mono (Nat.succ_le_of_lt h)
    rw [abs_sub_comm]
    exact le_trans (by simp only [Nat.succ_eq_add_one] at this; linarith) (le_abs_self _)
  · have := home_mono h
    exact le_trans (by linarith) (le_abs_self _)

/-- The outward visit of `x` in excursion `i`. -/
theorem excursion_out {i : ℕ} {x : ℝ} (h0 : 0 ≤ x) (hx : x ≤ base ^ i) :
    excursion (home i + x) = x := by
  have h := home_succ i
  exact excursion_eq i (by rw [add_sub_cancel_left, abs_of_nonneg h0])
    (away i le_rfl (by linarith))

/-- The return visit of `x` in excursion `i`. -/
theorem excursion_back {i : ℕ} {x : ℝ} (h0 : 0 ≤ x) (hx : x ≤ base ^ i) :
    excursion (home (i + 1) - x) = x := by
  have h := home_succ i
  exact excursion_eq (i + 1) (by rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg h0])
    (away i (by linarith) le_rfl)

/-- **[Georgiou2026Emerging], Lemma 4, for `b = 3 + √6`**: for every distance `x ≥ 1` and every time
`s ≥ 0`, the excursions are at `x` at a time `v ≥ s` with `v + 2x ≤ (3 + √6) max{x, s}`. -/
theorem exists_visit {x s : ℝ} (hx : 1 ≤ x) (hs : 0 ≤ s) :
    ∃ v, 0 ≤ v ∧ s ≤ v ∧ excursion v = x ∧ v + 2 * x ≤ base * max x s := by
  classical
  obtain ⟨hb, hbb⟩ := base_facts
  have hex : ∃ i : ℕ, x ≤ base ^ i ∧ s ≤ home (i + 1) - x := by
    obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt (x + s) (show 1 < base by linarith)
    exact ⟨i, by linarith, by linarith [home_succ i, home_nonneg i]⟩
  obtain ⟨hd, hr⟩ := Nat.find_spec hex
  have hmin : ∀ n < Nat.find hex, ¬ _ := fun n hn => Nat.find_min hex hn
  generalize Nat.find hex = i at hd hr hmin
  have hx0 : 0 ≤ x := by linarith
  have h0 := home_nonneg i
  have hmx : base * x ≤ base * max x s :=
    mul_le_mul_of_nonneg_left (le_max_left x s) (by linarith)
  have hms : base * s ≤ base * max x s :=
    mul_le_mul_of_nonneg_left (le_max_right x s) (by linarith)
  by_cases hc : s ≤ home i + x
  · refine ⟨home i + x, by linarith, hc, excursion_out hx0 hd, ?_⟩
    rcases i with _ | n
    · rw [home_zero]
      nlinarith
    · by_cases hn : x ≤ base ^ n
      · have hlt : home (n + 1) - x < s := not_le.1 fun h => hmin n (Nat.lt_succ_self n) ⟨hn, h⟩
        have h5 : 5 * max x s ≤ base * max x s :=
          mul_le_mul_of_nonneg_right hb.le (hx0.trans (le_max_left x s))
        linarith [le_max_left x s, le_max_right x s]
      · have hlt := not_le.1 hn
        have hm := home_mul (n + 1)
        rw [pow_succ] at hm
        have h1 : base ^ n * base ≤ x * base :=
          mul_le_mul_of_nonneg_right hlt.le (by linarith)
        have h2 : (base - 1) * home (n + 1) ≤ (base - 1) * ((base - 3) * x) := by
          have : (base - 1) * ((base - 3) * x) = 2 * (x * base) := by
            linear_combination x * hbb
          linarith
        have h3 := le_of_mul_le_mul_left h2 (by linarith)
        linarith
  · have hlt := not_le.1 hc
    have hp := pow_base_pos i
    refine ⟨home (i + 1) - x, by linarith, hr, excursion_back hx0 hd, ?_⟩
    have h1 : home (i + 1) + x ≤ base * (home i + x) := by
      have hm := home_mul i
      have hs' := home_succ i
      have e : base * home i = home i + 2 * (base ^ i - 1) := by linarith
      rw [mul_add, e, hs']
      nlinarith
    have h2 : base * (home i + x) ≤ base * s :=
      mul_le_mul_of_nonneg_left hlt.le (by linarith)
    linarith

/-! ## The first detection -/

/-- The times from `tau` on at which the excursions are at the distance `|x|`. -/
def visits (tau x : ℝ) : Set ℝ := {t | 0 ≤ t ∧ tau ≤ t ∧ excursion t = |x|}

/-- The **first detection** of a target `x` that emerges at the time `tau`. -/
noncomputable def detect (tau x : ℝ) : ℝ := sInf (visits tau x)

/-- `visits tau x` is bounded below, by `0`: every `t` in `visits tau x` satisfies `0 <= t` by the first membership condition, whatever `tau` and `x` are. -/
theorem visits_bddBelow (tau x : ℝ) : BddBelow (visits tau x) := ⟨0, fun _ h => h.1⟩

/-- The first detection is a visit, and it is early enough for the other robot. -/
theorem detect_facts {tau x : ℝ} (ht : 0 ≤ tau) (hx : 1 ≤ |x|) :
    (0 ≤ detect tau x ∧ tau ≤ detect tau x ∧ excursion (detect tau x) = |x|) ∧
      detect tau x + 2 * |x| ≤ base * max |x| tau := by
  obtain ⟨v, h0, hv, he, hb⟩ := exists_visit hx ht
  have hmem : v ∈ visits tau x := ⟨h0, hv, he⟩
  have hcl : IsClosed (visits tau x) :=
    (isClosed_le continuous_const continuous_id).inter
      ((isClosed_le continuous_const continuous_id).inter
        (isClosed_eq excursion_continuous continuous_const))
  refine ⟨hcl.csInf_mem ⟨v, hmem⟩ (visits_bddBelow tau x), ?_⟩
  have : detect tau x ≤ v := csInf_le (visits_bddBelow tau x) hmem
  linarith

/-! ## The strategy -/

/-- The side of a robot: robot `0` searches the negative half-line, robot `1` the positive one. -/
def side (i : Fin 2) : ℝ := if i = 0 then -1 else 1

/-- Each robot searches one side of the line at unit magnitude: `|side i| = 1` for all `i : Fin 2`, since `side i` is `-1` when `i = 0` and `1` otherwise. -/
theorem abs_side (i : Fin 2) : |side i| = 1 := by
  unfold side
  split_ifs <;> simp

/-- Every point is on the side of some robot. -/
theorem exists_side (x : ℝ) : ∃ j, side j * |x| = x := by
  rcases le_total 0 x with h | h
  · exact ⟨1, by simp [side, abs_of_nonneg h]⟩
  · exact ⟨0, by simp [side, abs_of_nonpos h]⟩

/-- The motion of a robot before any detection. -/
noncomputable def ref (i : Fin 2) (t : ℝ) : ℝ := side i * excursion t

/-- The pre-detection motion of robot `i` is `1`-Lipschitz: `Lip1 (ref i)`. Indeed `ref i = side i * excursion`, `|side i| = 1` by `abs_side`, and `excursion` is `1`-Lipschitz by `excursion_abs`. -/
theorem ref_lip (i : Fin 2) : Lip1 (ref i) := by
  intro s t _ hst
  have h := excursion_abs s t
  rw [abs_of_nonneg (sub_nonneg.2 hst)] at h
  unfold ref
  rwa [← mul_sub, abs_mul, abs_side, one_mul]

/-- The position of a robot when the target `x` emerges at `tau`: its excursions until the first
detection, then the walk to the target.  The weight and the queen of the instance are not used. -/
noncomputable def pos (tau : ℝ) (_ : ℝ) (_ : ℕ) (x : ℝ) (i : Fin 2) : ℝ → ℝ :=
  follow (ref i) (detect tau x) x

/-- The **strategy** as an ordinary plan on the line, for a fixed emergence time. -/
noncomputable def plan (tau : ℝ) : SearchStrategy := linePlan (pos tau) base ∅

/-- The targets a robot can detect: on the line, at distance at least `1`, with no faulty robot.  Every
well-formed instance of the variant satisfies this (`detectable_of_wellFormed`). -/
def Detectable (w : SearchInstance) : Prop :=
  w.hidden 1 = 0 ∧ 1 ≤ |w.hidden 0| ∧ w.faulty = ∅

open Classical in
/-- The trajectories: the plan of the emergence time; on an instance whose target cannot be detected,
the excursions for ever. -/
noncomputable def motion (tau : ℝ) (w : SearchInstance) (r : Fin 2 → ℝ) (i : Fin 2) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  if Detectable w then (plan tau).γ w r i t else !₂[ref i t, 0]

open Classical in
/-- The **strategy for an emerging target**, of ratio `3 + √6`. -/
noncomputable def strategy : EStrategy where
  base := { plan 0 with
    γ := motion 0
    reports := fun w i t =>
      if ∃ tau : ℝ, motion tau w (fun _ => 0) i t = w.hidden then some w.hidden else none }
  γE := motion

/-- On a detectable instance the trajectory is the plan's trajectory: if `hw : Detectable w`, then `motion tau w = (plan tau).gamma w` for every `tau : Real`. The `if Detectable w` branch in `motion` then takes the `plan tau` side. -/
theorem motion_eq {w : SearchInstance} (hw : Detectable w) (tau : ℝ) :
    motion tau w = (plan tau).γ w := by
  funext r i t
  simp only [motion, hw, ↓reduceIte]

/-- Every well-formed instance has a detectable target. -/
theorem detectable_of_wellFormed {w : SearchInstance}
    (hw : Compose.WellFormed parts_line_two_emerging w) : Detectable w := by
  have hcard : w.faulty.card ≤ 0 := hw.2.2.2.2.2.1
  exact ⟨(domainOk_line rfl hw).1, (line_facts rfl hw).1,
    Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)⟩

/-- Some robot is at the target at the first detection. -/
theorem exists_finder {tau x : ℝ} (ht : 0 ≤ tau) (hx : 1 ≤ |x|) (W : ℝ) (q : ℕ) :
    ∃ j, pos tau W q x j (detect tau x) = x := by
  obtain ⟨j, hj⟩ := exists_side x
  refine ⟨j, ?_⟩
  unfold pos
  rw [follow_le le_rfl, ref, (detect_facts ht hx).1.2.2, hj]

/-- **The plan is admissible** for every emergence time. -/
theorem plan_admissible {tau : ℝ} (ht : 0 ≤ tau) :
    Compose.Admissible parts_line_two_emerging (plan tau) := by
  have hx : ∀ w, Compose.WellFormed parts_line_two_emerging w → 1 ≤ |w.hidden 0| :=
    fun w hw => (line_facts rfl hw).1
  refine linePlan_admissible (pos tau) base ∅ parts_line_two_emerging rfl rfl rfl
    (show Problems.RobotsTwo 2 from rfl) ?_ ?_ ?_ rfl
    Model.Algorithm.Deterministic.admitsCoinFree
  · intro w hw i
    unfold pos
    rw [follow_le (detect_facts ht (hx w hw)).1.1, ref, excursion_zero, mul_zero]
  · intro w _ i
    exact follow_lip (ref_lip i) _ _
  · intro w w' hw hw'
    refine commOk_parts rfl (c := .wireless) (Or.inr (Or.inr ⟨rfl, rfl⟩)) ?_
    refine linePlan_commOk (pos tau) base ∅ parts_line_two_emerging .wireless rfl
      (fun _ _ i => ref i) ?_ w w' hw hw'
    intro v hv i s hne
    obtain ⟨j, hj⟩ := exists_finder ht (hx v hv) v.weight v.queen
    have hlt : detect tau (v.hidden 0) < s := follow_ne hne
    exact ⟨j, _, (detect_facts ht (hx v hv)).1.1, hlt.le, hj, hlt.le⟩

/-- **The strategy is admissible for every emergence time.** -/
theorem slice_admissible {tau : ℝ} (ht : 0 ≤ tau) :
    Compose.Admissible parts_line_two_emerging (strategy.slice tau) :=
  Shared.SliceAdmissibleCommon.slice_admissible_of_eq (plan_admissible ht) motion tau
    (fun _ _ _ _ _ => rfl) fun _ hw => motion_eq (detectable_of_wellFormed hw) tau

/-- A robot that is not on its excursions follows an earlier detection. -/
theorem detected_of_ne {e : EmergingInstance} {i : Fin 2} {s : ℝ}
    (hne : strategy.traj e i s ≠ !₂[ref i s, 0]) : ∃ s' < s, Detected strategy e s' := by
  have hne' : motion e.tau e.w (fun _ => 0) i s ≠ !₂[ref i s, 0] := hne
  by_cases hd : Detectable e.w
  · obtain ⟨h1, hx, hf⟩ := hd
    rw [motion_eq ⟨h1, hx, hf⟩] at hne'
    have hp : pos e.tau e.w.weight e.w.queen (e.w.hidden 0) i s ≠ ref i s := by
      intro h
      apply hne'
      show (!₂[pos e.tau e.w.weight e.w.queen (e.w.hidden 0) i s, 0] :
        EuclideanSpace ℝ (Fin 2)) = _
      rw [h]
    obtain ⟨j, hj⟩ := exists_finder e.tau_nonneg hx e.w.weight e.w.queen
    refine ⟨_, follow_ne hp, j, _, by simp [hf], le_rfl,
      (detect_facts e.tau_nonneg hx).1.2.1, ?_⟩
    show motion e.tau e.w (fun _ => 0) j (detect e.tau (e.w.hidden 0)) = e.w.hidden
    rw [motion_eq ⟨h1, hx, hf⟩]
    show (!₂[pos e.tau e.w.weight e.w.queen (e.w.hidden 0) j (detect e.tau (e.w.hidden 0)), 0] :
      EuclideanSpace ℝ (Fin 2)) = e.w.hidden
    rw [hj]
    exact (Compose.hidden_eq_linePoint h1).symm
  · exact absurd (by simp only [motion, hd, ↓reduceIte]) hne'

/-- **The strategy is causal**: the robots leave their excursions only after a detection. -/
theorem strategy_causal : CausalE strategy := by
  intro e e' _ i s hne
  by_cases h : strategy.traj e i s = !₂[ref i s, 0]
  · obtain ⟨s', hs, hd⟩ := detected_of_ne (e := e') (i := i) (s := s) fun h' =>
      hne (h.trans h'.symm)
    exact ⟨s', hs, Or.inr hd⟩
  · obtain ⟨s', hs, hd⟩ := detected_of_ne h
    exact ⟨s', hs, Or.inl hd⟩

/-- **Both robots are at the target**, after its emergence, by `(3 + √6) max{|x|, τ}`. -/
theorem strategy_within (e : EmergingInstance)
    (hw : Compose.WellFormed parts_line_two_emerging e.w) :
    withinInformed .evacuation strategy e := by
  obtain ⟨hx, hdist, hpt, -⟩ := line_facts rfl hw
  obtain ⟨⟨-, h1, h2⟩, h3⟩ := detect_facts e.tau_nonneg hx
  intro (i : Fin 2) _
  have h0 := abs_nonneg (e.w.hidden 0)
  refine ⟨detect e.tau (e.w.hidden 0) + 2 * |e.w.hidden 0|, by linarith, ?_, ?_⟩
  · show _ ≤ base * max (dist e.w.start e.w.hidden) e.tau
    rw [hdist]
    exact h3
  · show motion e.tau e.w (fun _ => 0) i _ = e.w.hidden
    rw [motion_eq (detectable_of_wellFormed hw)]
    show (!₂[pos e.tau e.w.weight e.w.queen (e.w.hidden 0) i _, 0] :
      EuclideanSpace ℝ (Fin 2)) = e.w.hidden
    have harr : pos e.tau e.w.weight e.w.queen (e.w.hidden 0) i
        (detect e.tau (e.w.hidden 0) + 2 * |e.w.hidden 0|) = e.w.hidden 0 := by
      refine follow_arrive (by linarith) ?_
      have ha := abs_sub (e.w.hidden 0) (ref i (detect e.tau (e.w.hidden 0)))
      have hr : |ref i (detect e.tau (e.w.hidden 0))| = |e.w.hidden 0| := by
        rw [ref, h2, abs_mul, abs_side, one_mul, abs_abs]
      linarith
    rw [harr]
    exact hpt

/-! ## The row -/

/-- An instance of the variant: the target at `1`. -/
noncomputable def unitInst : SearchInstance where
  k := 2
  carrySpeed := 0
  hidden := linePoint 1
  exits := {linePoint 1}
  domain := lineAxis
  start := 0
  fence := lineAxis
  queen := 0
  active := 0
  rays := 0
  ray := 0
  radius := 0
  len := 0
  faulty := ∅
  crashed := 0

/-- The witness instance `unitInst` (two robots, target `linePoint 1`, no faulty robots) is well-formed for the variant: `Compose.WellFormed parts_line_two_emerging unitInst`. -/
theorem unitInst_wellFormed : Compose.WellFormed parts_line_two_emerging unitInst := by
  refine ⟨rfl, ?_, ⟨rfl, ?_, rfl, rfl, ?_⟩, Nat.two_pos, Nat.two_pos, Nat.le_refl 0, trivial,
    fun h => nomatch h⟩
  · show ({linePoint 1} : Finset _).card = 1
    simp
  · show (1 : ℝ) ≤ |1|
    simp
  · simp [unitInst]

/-- **[Georgiou2026Emerging], Theorem 3**: two wireless robots both reach the emerging target within
`3 + √6` times `max{|x|, τ}`. -/
theorem obligation_Georgiou2026Emerging_line_two_emerging_0_at_model :
    Claims.linear_search.obligation_Georgiou2026Emerging_line_two_emerging_0_at_model := by
  have hfar : 1 ≤ dist unitInst.start unitInst.hidden := by
    obtain ⟨h1, h2, -⟩ := line_facts rfl unitInst_wellFormed
    rw [h2]
    exact h1
  refine ⟨(⟨strategy, fun _ ht => slice_admissible ht, strategy_causal⟩ :
      { a : EStrategy // AdmissibleE parts_line_two_emerging a }), trivial, trivial, trivial,
    fun _ => le_refl _,
    ⟨(⟨⟨unitInst, 0, le_rfl, hfar⟩, unitInst_wellFormed⟩ :
      { e : EmergingInstance // Compose.WellFormed parts_line_two_emerging e.w }), rfl⟩, ?_⟩
  intro w _
  exact strategy_within w.1 w.2

end MobilityMatters.Survey.LinearSearch.Rows.LineTwoEmergingUpper
