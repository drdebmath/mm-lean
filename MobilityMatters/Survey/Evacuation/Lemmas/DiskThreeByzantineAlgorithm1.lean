module

public import MobilityMatters.Survey.Evacuation.Models.DiskThreeByzantine
public import MobilityMatters.Techniques.Trajectories.UnitSpeed
public import MobilityMatters.Survey.EvacuationDisk
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-!
# Evacuation of the disk, three wireless robots, one Byzantine: Algorithm 1

[Czyzowicz2017Faulty] Theorem 2 p. 167-169 (Algorithm 1, Fig. 4): three robots start at the
centre, go to the vertices of an inscribed equilateral triangle and explore the circle in the
same direction, each its own arc of length `2π/3` and then the next arc, with the case analysis
"no / one / two exit locations reported"; every non-faulty robot is at the exit by
`1 + 4π/3 + √3`. Subtask of hub task 430: the algorithm as an admissible strategy of the
generated model `model_disk_three_byzantine`, solving every admitted instance, of cost at most
`1 + 4π/3 + √3`.

| Source | Lean name | Status |
|---|---|---|
| [Czyzowicz2017Faulty] Thm 2 (Algorithm 1), time `1 + 4π/3 + √3` | `algorithm1_upper` | PROVED |

**The strategy** (`alg1`; `c = 2π/3`, `t₁ = 1 + c`, `t₂ = 1 + 2c`). Robot `i` walks to the
point at the angle `θᵢ = i·c` (time `1`) and then counter-clockwise (`walk`): phase 1 its own arc
`Sᵢ = [θᵢ, θᵢ + c]`, phase 2 the next arc `Sᵢ₊₁`. A **claim** of robot `j` counts only if it is
`some y` sent while `j` is at `y` on its own phase arc (`claims1`, `claims2`); every other message
is a lie of the faulty robot and is ignored. The decisions are taken at the fixed times `t₁`, `t₂`
only, from the **transcripts** of the messages (`tr1` on `[0, t₁]`, `tr2` on `[t₁, t₂]`), so the
causality condition of wireless communication holds (a divergence at time `s` comes with a
difference of messages at a time `u ≤ s`). At `t₁`, robot `i` reads the phase-1 claims `A` of
robot `i+1` (on `Sᵢ₊₁`) and `B` of robot `i+2` (on `Sᵢ₊₂`):

* `B = ∅`: it continues phase 2, and at `t₂` walks to a phase-2 claim of robot `i+1` on `Sᵢ₊₂`
  (chord `≤ √3`), if there is one;
* `B ≠ ∅`, `A = ∅`: it walks to the start of `Sᵢ₊₂` (chord `√3`) and explores it
  (`t₁ + √3 + 2π/3 = 1 + 4π/3 + √3`);
* `B ≠ ∅`, `A ≠ ∅`: it walks to a claim of `A` and then to a claim of `B`
  (`t₁ + √3 + 2 ≤ 1 + 4π/3 + √3`, as `2 ≤ 2π/3`).

**Why every non-faulty robot `i` reaches the exit `x` by `1 + 4π/3 + √3`** (`reach`). A
non-faulty robot's only claims are `x`, sent when it is at `x`. If `i` itself saw `x` in phase 1
it is done. Otherwise: with `A, B ≠ ∅`, one of `i+1`, `i+2` is not faulty (budget `1`), so its
claim is `x` and `i` visits it; with `A = ∅ ≠ B`, either `i+2` is not faulty (its claim is `x`, on
`Sᵢ₊₂`) or `i+1` is not faulty and did not see `x` in phase 1, so `x ∈ Sᵢ₊₂` again, which `i`
explores; with `B = ∅`, either `x ∈ Sᵢ₊₁` (seen by `i` in phase 2) or `x ∈ Sᵢ₊₂`, where robot
`i+2` saw it in phase 1 without claiming it, so `i+2` is faulty, `i+1` is not; robot `i+1` saw no
claim of `i` (which did not see `x`), so it continued phase 2 and claimed `x` on `Sᵢ₊₂`, and `i`
walks there from the start of `Sᵢ₊₂`.

The model's faulty robot follows the strategy's trajectory and lies only in its messages (audit
#222, SE-fault-motion), so it needs no care; the goal `all` asks only the non-faulty robots to
visit the exit. The cost is the claimed bound `alg.T` (`SearchDistribution.expect_const`).

Imports: the closure budget forbids `EvacuationRows.DiskSpread` (91 files) and `Tour`; the few
facts used from them (the walk to an angle and along the circle, `disk_facts`, at most one of two
robots faulty) are restated here for `k = 3`.
-/

namespace MobilityMatters.Survey.Evacuation.Lemmas.DiskThreeByzantineAlgorithm1

open MobilityMatters.Survey.Evacuation

/-- A point of the plane. -/
abbrev Pt := EuclideanSpace ℝ (Fin 2)

/-- The length `2π/3` of an arc. -/
noncomputable def c3 : ℝ := 2 * Real.pi / 3

/-- The angle `i·2π/3` robot `i` starts its arc from. -/
noncomputable def ang (i : Fin 3) : ℝ := (i.val : ℝ) * c3

/-- The first decision time `1 + 2π/3`. -/
noncomputable def t1 : ℝ := 1 + c3

/-- The second decision time `1 + 4π/3`. -/
noncomputable def t2 : ℝ := 1 + 2 * c3

/-- The arc length `c3 = 2π/3` is at least `2`, since `π > 3`. -/
theorem c3_ge_two : 2 ≤ c3 := by
  unfold c3; linarith [Real.pi_gt_three]

/-- Three arcs of length `c3` make one full turn: `3 * c3 = 2π`. -/
theorem three_c3 : 3 * c3 = 2 * Real.pi := by unfold c3; ring

/-- The first decision time `t1 = 1 + c3` does not exceed the second decision time `t2 = 1 + 2 * c3`. -/
theorem t1_le_t2 : t1 ≤ t2 := by unfold t1 t2; linarith [c3_ge_two]

/-- The first decision time `t1 = 1 + c3` is nonnegative. -/
theorem t1_nonneg : 0 ≤ t1 := by unfold t1; linarith [c3_ge_two]

/-- For any robot index `i : Fin 3`, its starting angle `ang i = i.val * c3` is nonnegative. -/
theorem ang_nonneg (i : Fin 3) : 0 ≤ ang i := by
  unfold ang; have := c3_ge_two; positivity

/-- For any robot index `i : Fin 3`, its starting angle `ang i` is at most `2 * c3`; this uses `i.val ≤ 2`. -/
theorem ang_le (i : Fin 3) : ang i ≤ 2 * c3 := by
  unfold ang
  have hc := c3_ge_two
  have hi : (i.val : ℝ) ≤ 2 := by exact_mod_cast (Nat.lt_succ_iff.mp i.isLt)
  nlinarith

/-! ## The circle -/

open MobilityMatters.Survey.EvacuationDisk in
/-- Adding a full turn `2π` to the angle does not change the circle point `circlePoint σ`. -/
theorem cp_add_two_pi (σ : ℝ) : circlePoint (σ + 2 * Real.pi) = circlePoint σ := by
  unfold circlePoint
  simp [Real.cos_add_two_pi, Real.sin_add_two_pi]

open MobilityMatters.Survey.EvacuationDisk in
/-- For every angle `θ`, the circle point `circlePoint θ` lies in the closed unit disk. -/
theorem cp_mem_disk (θ : ℝ) : circlePoint θ ∈ MobilityMatters.Search.unitDisk :=
  Metric.sphere_subset_closedBall (circlePoint_mem_sphere θ)

open MobilityMatters.Survey.EvacuationDisk in
/-- For every angle `θ`, the circle point `circlePoint θ` is at distance `1` from the origin. -/
theorem dist_zero_cp (θ : ℝ) : dist (0 : Pt) (circlePoint θ) = 1 := by
  rw [dist_comm]
  exact Metric.mem_sphere.mp (circlePoint_mem_sphere θ)

open MobilityMatters.Survey.EvacuationDisk MobilityMatters.Survey.EvacuationRows.Split in
/-- Moving counter-clockwise along the circle from angle `θ` at unit angular speed, `fun s => circlePoint (θ + s)`, is `1`-Lipschitz. -/
theorem arc_lip (θ : ℝ) : Lip1 (fun s => circlePoint (θ + s)) := by
  intro s t _ hst
  have h := dist_circlePoint_le (θ + s) (θ + t)
  rwa [show θ + s - (θ + t) = -(t - s) by ring, abs_neg, abs_of_nonneg (by linarith)] at h

open MobilityMatters.Survey.EvacuationDisk in
/-- Two points of the circle at most `2π/3` apart in angle are within `√3`. -/
theorem chord_le {α β : ℝ} (h : |α - β| ≤ c3) :
    dist (circlePoint α) (circlePoint β) ≤ Real.sqrt 3 := by
  have hpi := Real.pi_pos
  have hc : Real.cos c3 ≤ Real.cos (α - β) := by
    rw [← Real.cos_abs (α - β)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by unfold c3; linarith) h
  have hc3 : Real.cos c3 = -(1 / 2) := by
    have : c3 = Real.pi - Real.pi / 3 := by unfold c3; ring
    rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]
  have hsq := dist_circlePoint_sq α β
  have hd := dist_nonneg (x := circlePoint α) (y := circlePoint β)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs := Real.sqrt_nonneg 3
  nlinarith

open MobilityMatters.Survey.EvacuationDisk in
/-- Any two circle points, at angles `α` and `β`, are at distance at most `2`, the diameter of the unit circle. -/
theorem dist_cp_le_two (α β : ℝ) : dist (circlePoint α) (circlePoint β) ≤ 2 := by
  have h1 := dist_zero_cp α
  have h2 := dist_zero_cp β
  have := dist_triangle (circlePoint α) 0 (circlePoint β)
  rw [dist_comm] at h1
  linarith

open MobilityMatters.Survey.EvacuationDisk in
/-- Shifting the robot index by one turns the angle by `2π/3`. -/
theorem cp_succ (i : Fin 3) (s : ℝ) :
    circlePoint (ang (i + 1) + s) = circlePoint (ang i + c3 + s) := by
  have h3 := three_c3
  fin_cases i
  · congr 1; simp [ang]
  · congr 1; simp [ang]; ring
  · show circlePoint (ang 0 + s) = circlePoint (ang 2 + c3 + s)
    rw [show ang 2 + c3 + s = (ang 0 + s) + 2 * Real.pi by simp [ang]; linarith,
      cp_add_two_pi]

open MobilityMatters.Survey.EvacuationDisk in
/-- Shifting the robot index by two turns the starting angle by `2 * c3`: for every offset `s`, `circlePoint (ang (i + 2) + s)` equals `circlePoint (ang i + 2 * c3 + s)`. -/
theorem cp_succ2 (i : Fin 3) (s : ℝ) :
    circlePoint (ang (i + 2) + s) = circlePoint (ang i + 2 * c3 + s) := by
  have h3 := three_c3
  fin_cases i
  · congr 1; simp [ang]
  · show circlePoint (ang 0 + s) = circlePoint (ang 1 + 2 * c3 + s)
    rw [show ang 1 + 2 * c3 + s = (ang 0 + s) + 2 * Real.pi by simp [ang]; linarith,
      cp_add_two_pi]
  · show circlePoint (ang 1 + s) = circlePoint (ang 2 + 2 * c3 + s)
    rw [show ang 2 + 2 * c3 + s = (ang 1 + s) + 2 * Real.pi by simp [ang]; linarith,
      cp_add_two_pi]

/-- Shifting a robot index `i : Fin 3` by `1` and then by `2` cycles back to `i`. -/
theorem fin3_succ_two (i : Fin 3) : i + 1 + 2 = i := by fin_cases i <;> rfl

/-- The two successors of `i : Fin 3` have distinct underlying values: `(i + 1).val ≠ (i + 2).val`. -/
theorem fin3_ne (i : Fin 3) : (i + 1).val ≠ (i + 2).val := by fin_cases i <;> decide

open MobilityMatters.Survey.EvacuationDisk in
/-- Every point of the circle is at an angle `θᵢ + ρ`, `0 ≤ ρ ≤ 2π`, from robot `i`'s start. -/
theorem rel_angle {x : Pt} (hx : x ∈ Metric.sphere (0 : Pt) 1) (i : Fin 3) :
    ∃ ρ, 0 ≤ ρ ∧ ρ ≤ 3 * c3 ∧ circlePoint (ang i + ρ) = x := by
  obtain ⟨σ, h0, h1, hσ⟩ := exists_angle ⟨x, hx⟩
  have ha0 := ang_nonneg i
  have ha1 := ang_le i
  have h3 := three_c3
  have hc := c3_ge_two
  by_cases hle : ang i ≤ σ
  · exact ⟨σ - ang i, by linarith, by linarith, by rw [add_sub_cancel]; exact hσ⟩
  · refine ⟨σ - ang i + 2 * Real.pi, by linarith, by linarith, ?_⟩
    rw [show ang i + (σ - ang i + 2 * Real.pi) = σ + 2 * Real.pi by ring, cp_add_two_pi]
    exact hσ

/-- At most one of two distinct robots is faulty. -/
theorem one_honest {F : Finset ℕ} {a b : ℕ} (hab : a ≠ b) (hcard : F.card ≤ 1) :
    a ∉ F ∨ b ∉ F := by
  by_contra h
  push Not at h
  have hsub : ({a, b} : Finset ℕ) ⊆ F := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact h.1
    · exact h.2
  have := Finset.card_le_card hsub
  rw [Finset.card_pair hab] at this
  omega

/-! ## The walk to an angle and around -/

open MobilityMatters.Survey.EvacuationDisk MobilityMatters.Survey.EvacuationRows.Split in
/-- To the point of the circle at the angle `θ` (time `1`), then counter-clockwise. -/
noncomputable def walk (θ : ℝ) : ℝ → Pt :=
  glue 1 (go 0 (circlePoint θ)) (fun s => circlePoint (θ + s))

open MobilityMatters.Survey.EvacuationDisk MobilityMatters.Survey.EvacuationRows.Split in
/-- The two legs of `walk θ` meet at time `1`: the arc part at offset `0` is `circlePoint θ`, which is where the initial leg `go 0 (circlePoint θ)` arrives after its unit-length trip. -/
theorem walk_join (θ : ℝ) :
    (fun s => circlePoint (θ + s)) 0 = go 0 (circlePoint θ) 1 := by
  simp only [add_zero]
  exact (go_reach _ _ (dist_zero_cp θ).le).symm

open MobilityMatters.Survey.EvacuationRows.Split in
/-- The walk `walk θ` starts at the origin at time `0`. -/
theorem walk_zero (θ : ℝ) : walk θ 0 = 0 := by
  unfold walk
  rw [glue_before _ _ zero_le_one, go_zero]

open MobilityMatters.Survey.EvacuationRows.Split in
/-- The walk `walk θ` moves at unit speed: it is `1`-Lipschitz in time. -/
theorem walk_lip (θ : ℝ) : Lip1 (walk θ) :=
  glue_lip zero_le_one (go_lip1 _ _) (arc_lip θ) (walk_join θ)

open MobilityMatters.Survey.EvacuationRows.Split in
/-- For every time `t`, the walk `walk θ` stays in the closed unit disk. -/
theorem walk_mem (θ t : ℝ) : walk θ t ∈ MobilityMatters.Search.unitDisk := by
  unfold walk glue
  split_ifs
  · exact go_mem (convex_closedBall _ _) (Metric.mem_closedBall_self zero_le_one)
      (cp_mem_disk θ) _
  · exact cp_mem_disk _

open MobilityMatters.Survey.EvacuationDisk MobilityMatters.Survey.EvacuationRows.Split in
/-- After the initial radial leg of duration `1`, for every offset `s ≥ 0` the walk `walk θ` is on the circle, moving counter-clockwise at unit angular speed: `walk θ (1 + s) = circlePoint (θ + s)`. -/
theorem walk_after (θ : ℝ) {s : ℝ} (hs : 0 ≤ s) : walk θ (1 + s) = circlePoint (θ + s) := by
  unfold walk
  rw [glue_after (walk_join θ) hs]

open MobilityMatters.Survey.EvacuationDisk in
/-- For every time `u ≥ 1`, the walk `walk θ` has reached the circle and is at `circlePoint (θ + (u - 1))`. -/
theorem walk_of_one_le (θ : ℝ) {u : ℝ} (hu : 1 ≤ u) :
    walk θ u = circlePoint (θ + (u - 1)) := by
  have := walk_after θ (s := u - 1) (by linarith)
  rwa [show 1 + (u - 1) = u by ring] at this

open MobilityMatters.Survey.EvacuationDisk in
/-- At the first decision time `t1 = 1 + c3`, the walk `walk θ` has completed one arc of length `c3` and is at `circlePoint (θ + c3)`. -/
theorem walk_t1 (θ : ℝ) : walk θ t1 = circlePoint (θ + c3) :=
  walk_after θ (by linarith [c3_ge_two])

open MobilityMatters.Survey.EvacuationDisk in
/-- At the second decision time `t2 = 1 + 2 * c3`, the walk `walk θ` has completed two arcs of length `c3` and is at `circlePoint (θ + 2 * c3)`. -/
theorem walk_t2 (θ : ℝ) : walk θ t2 = circlePoint (θ + 2 * c3) :=
  walk_after θ (by linarith [c3_ge_two])

/-! ## Legs after the first decision -/

open MobilityMatters.Survey.EvacuationRows.Split in
/-- From `p` straight to `a`, then straight to `b`. -/
noncomputable def twoLeg3 (p a b : Pt) : ℝ → Pt := glue (dist p a) (go p a) (go a b)

open MobilityMatters.Survey.EvacuationDisk MobilityMatters.Survey.EvacuationRows.Split in
/-- From `p` straight to the point at the angle `θ`, then counter-clockwise. -/
noncomputable def sweep (p : Pt) (θ : ℝ) : ℝ → Pt :=
  glue (dist p (circlePoint θ)) (go p (circlePoint θ)) (fun s => circlePoint (θ + s))

open MobilityMatters.Survey.EvacuationRows.Split in
/-- The two-leg walk `twoLeg3 p a b` starts at its first point `p` at time `0`. -/
theorem twoLeg3_zero (p a b : Pt) : twoLeg3 p a b 0 = p := by
  unfold twoLeg3; rw [glue_before _ _ dist_nonneg, go_zero]

open MobilityMatters.Survey.EvacuationRows.Split in
/-- The two-leg walk `twoLeg3 p a b` moves at unit speed: it is `1`-Lipschitz in time. -/
theorem twoLeg3_lip (p a b : Pt) : Lip1 (twoLeg3 p a b) :=
  glue_lip dist_nonneg (go_lip1 _ _) (go_lip1 _ _) ((go_zero _ _).trans (go_reach _ _ le_rfl).symm)

open MobilityMatters.Survey.EvacuationRows.Split in
/-- If the start `p`, first waypoint `a` and second waypoint `b` of `twoLeg3 p a b` all lie in the closed unit disk (`hp`, `ha`, `hb`), then the two-leg walk stays in the closed unit disk at every time `t`: each leg is a straight `go` between points of the convex disk. -/
theorem twoLeg3_mem {p a b : Pt} (hp : p ∈ MobilityMatters.Search.unitDisk)
    (ha : a ∈ MobilityMatters.Search.unitDisk) (hb : b ∈ MobilityMatters.Search.unitDisk) (t : ℝ) :
    twoLeg3 p a b t ∈ MobilityMatters.Search.unitDisk := by
  unfold twoLeg3 glue
  split_ifs
  · exact go_mem (convex_closedBall _ _) hp ha _
  · exact go_mem (convex_closedBall _ _) ha hb _

open MobilityMatters.Survey.EvacuationRows.Split in
/-- At time `dist p a`, the first leg of `twoLeg3 p a b` has just finished: the walk is at its first waypoint `a`. -/
theorem twoLeg3_first (p a b : Pt) : twoLeg3 p a b (dist p a) = a := by
  unfold twoLeg3; rw [glue_before _ _ le_rfl, go_reach _ _ le_rfl]

open MobilityMatters.Survey.EvacuationRows.Split in
/-- At time `dist p a + dist a b`, both legs of `twoLeg3 p a b` have finished: the walk is at its second waypoint `b`. -/
theorem twoLeg3_second (p a b : Pt) : twoLeg3 p a b (dist p a + dist a b) = b := by
  unfold twoLeg3
  rw [glue_after ((go_zero _ _).trans (go_reach _ _ le_rfl).symm) dist_nonneg]
  exact go_reach _ _ le_rfl

open MobilityMatters.Survey.EvacuationDisk MobilityMatters.Survey.EvacuationRows.Split in
/-- The two parts of `sweep p θ` meet: at offset `0` the counter-clockwise arc part is `circlePoint θ`, which is where the initial leg `go p (circlePoint θ)` arrives after travelling `dist p (circlePoint θ)`. -/
theorem sweep_join (p : Pt) (θ : ℝ) :
    (fun s => circlePoint (θ + s)) 0 = go p (circlePoint θ) (dist p (circlePoint θ)) := by
  simp only [add_zero]
  exact (go_reach _ _ le_rfl).symm

open MobilityMatters.Survey.EvacuationRows.Split in
/-- The sweep `sweep p θ` starts at its initial point `p` at time `0`. -/
theorem sweep_zero (p : Pt) (θ : ℝ) : sweep p θ 0 = p := by
  unfold sweep; rw [glue_before _ _ dist_nonneg, go_zero]

open MobilityMatters.Survey.EvacuationRows.Split in
/-- The sweep `sweep p θ` moves at unit speed: it is `1`-Lipschitz in time, as a `glue` of the straight leg `go p (circlePoint θ)` and the arc `fun s => circlePoint (θ + s)`, joined by `sweep_join`. -/
theorem sweep_lip (p : Pt) (θ : ℝ) : Lip1 (sweep p θ) :=
  glue_lip dist_nonneg (go_lip1 _ _) (arc_lip θ) (sweep_join p θ)

open MobilityMatters.Survey.EvacuationRows.Split in
/-- If the initial point `p` of `sweep p θ` lies in the closed unit disk (`hp`), then the sweep stays in the closed unit disk at every time `t`: the straight leg stays in the convex disk and the arc part is on the circle. -/
theorem sweep_mem {p : Pt} (hp : p ∈ MobilityMatters.Search.unitDisk) (θ t : ℝ) :
    sweep p θ t ∈ MobilityMatters.Search.unitDisk := by
  unfold sweep glue
  split_ifs
  · exact go_mem (convex_closedBall _ _) hp (cp_mem_disk θ) _
  · exact cp_mem_disk _

open MobilityMatters.Survey.EvacuationDisk MobilityMatters.Survey.EvacuationRows.Split in
/-- Once the initial straight leg has finished, at time `dist p (circlePoint θ) + s` with `s ≥ 0` (`hs`), the sweep `sweep p θ` is on the circle at `circlePoint (θ + s)`, moving counter-clockwise at unit angular speed. -/
theorem sweep_hit (p : Pt) (θ : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    sweep p θ (dist p (circlePoint θ) + s) = circlePoint (θ + s) := by
  unfold sweep
  rw [glue_after (sweep_join p θ) hs]

/-! ## Messages, transcripts, claims -/

open Classical MobilityMatters.Assemble.Search in
/-- The message of robot `j` at the time `u ≤ t₁` (its motion is then `walk`). -/
noncomputable def msg1 (w : SearchInstance) (j : Fin 3) (u : ℝ) : Option Pt :=
  if j.val ∈ w.faulty then w.lies j.val u
  else if walk (ang j) u = w.hidden then some w.hidden else none

open Classical MobilityMatters.Assemble.Search in
/-- **The first transcript**: the messages on `[0, t₁]`. -/
noncomputable def tr1 (w : SearchInstance) : Fin 3 → ℝ → Option Pt :=
  fun j u => if 0 ≤ u ∧ u ≤ t1 then msg1 w j u else none

open MobilityMatters.Survey.EvacuationDisk in
/-- The **phase-1 claims** of robot `j` in the transcript `τ`: the points `y` it announced while
at `y` on its own arc. -/
def claims1 (τ : Fin 3 → ℝ → Option Pt) (j : Fin 3) : Set Pt :=
  {y | ∃ u, 1 ≤ u ∧ u ≤ t1 ∧ τ j u = some y ∧ circlePoint (ang j + (u - 1)) = y}

open Classical in
/-- The motion of robot `i` decided at `t₁` from the first transcript (valid up to `t₂` when it
continues phase 2, for ever otherwise). -/
noncomputable def mid (τ : Fin 3 → ℝ → Option Pt) (i : Fin 3) : ℝ → Pt :=
  if hB : (claims1 τ (i + 2)).Nonempty then
    if hA : (claims1 τ (i + 1)).Nonempty then
      MobilityMatters.Survey.EvacuationRows.Split.glue t1 (walk (ang i))
        (twoLeg3 (walk (ang i) t1) hA.some hB.some)
    else
      MobilityMatters.Survey.EvacuationRows.Split.glue t1 (walk (ang i))
        (sweep (walk (ang i) t1) (ang i + 2 * c3))
  else walk (ang i)

open Classical MobilityMatters.Assemble.Search in
/-- The message of robot `j` at the time `u ≤ t₂` (its motion is then `mid`). -/
noncomputable def msg2 (τ : Fin 3 → ℝ → Option Pt) (w : SearchInstance) (j : Fin 3) (u : ℝ) :
    Option Pt :=
  if j.val ∈ w.faulty then w.lies j.val u
  else if mid τ j u = w.hidden then some w.hidden else none

open Classical MobilityMatters.Assemble.Search in
/-- **The second transcript**: the messages on `[t₁, t₂]`. -/
noncomputable def tr2 (w : SearchInstance) : Fin 3 → ℝ → Option Pt :=
  fun j u => if t1 ≤ u ∧ u ≤ t2 then msg2 (tr1 w) w j u else none

open MobilityMatters.Survey.EvacuationDisk in
/-- The **phase-2 claims** of robot `j` in the transcript `σ`: the points `y` it announced while
its phase-2 walk was at `y`. -/
def claims2 (σ : Fin 3 → ℝ → Option Pt) (j : Fin 3) : Set Pt :=
  {y | ∃ u, t1 ≤ u ∧ u ≤ t2 ∧ σ j u = some y ∧ circlePoint (ang j + (u - 1)) = y}

open Classical in
/-- Where robot `i` goes at `t₂` after phase 2: a phase-2 claim of robot `i + 1`, if any. -/
noncomputable def target (σ : Fin 3 → ℝ → Option Pt) (i : Fin 3) : Pt :=
  if h : (claims2 σ (i + 1)).Nonempty then h.some else walk (ang i) t2

open Classical in
/-- **The motion of robot `i`** from the two transcripts. -/
noncomputable def run (τ σ : Fin 3 → ℝ → Option Pt) (i : Fin 3) : ℝ → Pt :=
  if (claims1 τ (i + 2)).Nonempty then mid τ i
  else MobilityMatters.Survey.EvacuationRows.Split.glue t2 (walk (ang i))
    (MobilityMatters.Survey.EvacuationRows.Split.go (walk (ang i) t2) (target σ i))

open MobilityMatters.Assemble.Search in
/-- **Algorithm 1** of [Czyzowicz2017Faulty], with the deadline `1 + 4π/3 + √3`. -/
noncomputable def alg1 : SearchStrategy where
  k := 3
  speed := fun _ => 1
  senders := ∅
  coins := fun _ => 0
  γ := fun w _ i t => run (tr1 w) (tr2 w) i t
  T := 1 + 4 * Real.pi / 3 + Real.sqrt 3
  reports := fun w i t => if run (tr1 w) (tr2 w) i t = w.hidden then some w.hidden else none

/-! ## The motion -/

open MobilityMatters.Survey.EvacuationRows.Split in
/-- Up to and including the first decision time `t1` (`hs : s ≤ t1`), the motion `mid τ i` decided from transcript `τ` for robot `i` is still the initial walk `walk (ang i)`: the `t1` decision has not yet taken effect. -/
theorem mid_before (τ : Fin 3 → ℝ → Option Pt) (i : Fin 3) {s : ℝ} (hs : s ≤ t1) :
    mid τ i s = walk (ang i) s := by
  unfold mid
  split_ifs <;> first | rfl | exact glue_before _ _ hs

open MobilityMatters.Survey.EvacuationRows.Split in
/-- Up to and including the second decision time `t2` (`hs : s ≤ t2`), the full motion `run τ σ i` from transcripts `τ` and `σ` for robot `i` agrees with the intermediate motion `mid τ i`: the `t2` decision has not yet taken effect. -/
theorem run_before (τ σ : Fin 3 → ℝ → Option Pt) (i : Fin 3) {s : ℝ} (hs : s ≤ t2) :
    run τ σ i s = mid τ i s := by
  unfold run
  split_ifs with hB
  · rfl
  · rw [glue_before _ _ hs]
    unfold mid
    rw [dite_eq_right hB]

/-- Up to and including the first decision time `t1` (`hs : s ≤ t1`), the full motion `run τ σ i` from transcripts `τ` and `σ` for robot `i` is still the initial walk `walk (ang i)`. -/
theorem run_early (τ σ : Fin 3 → ℝ → Option Pt) (i : Fin 3) {s : ℝ} (hs : s ≤ t1) :
    run τ σ i s = walk (ang i) s := by
  rw [run_before τ σ i (hs.trans t1_le_t2), mid_before τ i hs]

/-- The full motion `run τ σ i` for robot `i` starts at the origin at time `0`. -/
theorem run_zero (τ σ : Fin 3 → ℝ → Option Pt) (i : Fin 3) : run τ σ i 0 = 0 := by
  rw [run_early τ σ i t1_nonneg, walk_zero]

open MobilityMatters.Survey.EvacuationRows.Split in
theorem mid_lip (τ : Fin 3 → ℝ → Option Pt) (i : Fin 3) : Lip1 (mid τ i) := by
  unfold mid
  split_ifs
  · exact glue_lip t1_nonneg (walk_lip _) (twoLeg3_lip _ _ _) (twoLeg3_zero _ _ _)
  · exact glue_lip t1_nonneg (walk_lip _) (sweep_lip _ _) (sweep_zero _ _)
  · exact walk_lip _

open MobilityMatters.Survey.EvacuationDisk in
theorem claims1_disk {τ : Fin 3 → ℝ → Option Pt} {j : Fin 3} {y : Pt} (hy : y ∈ claims1 τ j) :
    y ∈ MobilityMatters.Search.unitDisk := by
  obtain ⟨u, -, -, -, rfl⟩ := hy
  exact cp_mem_disk _

open MobilityMatters.Survey.EvacuationDisk in
theorem claims2_disk {σ : Fin 3 → ℝ → Option Pt} {j : Fin 3} {y : Pt} (hy : y ∈ claims2 σ j) :
    y ∈ MobilityMatters.Search.unitDisk := by
  obtain ⟨u, -, -, -, rfl⟩ := hy
  exact cp_mem_disk _

open MobilityMatters.Survey.EvacuationRows.Split in
theorem mid_mem (τ : Fin 3 → ℝ → Option Pt) (i : Fin 3) (t : ℝ) :
    mid τ i t ∈ MobilityMatters.Search.unitDisk := by
  unfold mid
  split_ifs with hB hA
  · unfold glue; split_ifs
    · exact walk_mem _ _
    · exact twoLeg3_mem (walk_mem _ _) (claims1_disk hA.some_mem) (claims1_disk hB.some_mem) _
  · unfold glue; split_ifs
    · exact walk_mem _ _
    · exact sweep_mem (walk_mem _ _) _ _
  · exact walk_mem _ _

theorem target_mem (σ : Fin 3 → ℝ → Option Pt) (i : Fin 3) :
    target σ i ∈ MobilityMatters.Search.unitDisk := by
  unfold target
  split_ifs with h
  · exact claims2_disk h.some_mem
  · exact walk_mem _ _

open MobilityMatters.Survey.EvacuationRows.Split in
theorem run_lip (τ σ : Fin 3 → ℝ → Option Pt) (i : Fin 3) : Lip1 (run τ σ i) := by
  unfold run
  split_ifs
  · exact mid_lip τ i
  · exact glue_lip (t1_nonneg.trans t1_le_t2) (walk_lip _) (go_lip1 _ _) (go_zero _ _)

open MobilityMatters.Survey.EvacuationRows.Split in
theorem run_mem (τ σ : Fin 3 → ℝ → Option Pt) (i : Fin 3) (t : ℝ) :
    run τ σ i t ∈ MobilityMatters.Search.unitDisk := by
  unfold run
  split_ifs
  · exact mid_mem τ i t
  · unfold glue; split_ifs
    · exact walk_mem _ _
    · exact go_mem (convex_closedBall _ _) (walk_mem _ _) (target_mem σ i) _

/-! ## Honest claims -/

open MobilityMatters.Assemble.Search in
theorem claims1_honest {w : SearchInstance} {j : Fin 3} (hj : j.val ∉ w.faulty) {y : Pt}
    (hy : y ∈ claims1 (tr1 w) j) :
    y = w.hidden ∧ ∃ u, 1 ≤ u ∧ u ≤ t1 ∧ walk (ang j) u = w.hidden := by
  obtain ⟨u, hu1, hu2, hτ, -⟩ := hy
  have h0 : 0 ≤ u ∧ u ≤ t1 := ⟨by linarith, hu2⟩
  simp only [tr1, ite_eq_left h0, msg1, ite_eq_right hj] at hτ
  split_ifs at hτ with hw
  exact ⟨(Option.some_injective _ hτ).symm, u, hu1, hu2, hw⟩

open MobilityMatters.Assemble.Search in
theorem mem_claims1 {w : SearchInstance} {j : Fin 3} (hj : j.val ∉ w.faulty) {u : ℝ}
    (hu1 : 1 ≤ u) (hu2 : u ≤ t1) (hx : walk (ang j) u = w.hidden) :
    w.hidden ∈ claims1 (tr1 w) j := by
  refine ⟨u, hu1, hu2, ?_, by rw [← walk_of_one_le _ hu1, hx]⟩
  have h0 : 0 ≤ u ∧ u ≤ t1 := ⟨by linarith, hu2⟩
  simp only [tr1, ite_eq_left h0, msg1, ite_eq_right hj, ite_eq_left hx]

open MobilityMatters.Assemble.Search in
theorem claims2_honest {w : SearchInstance} {j : Fin 3} (hj : j.val ∉ w.faulty) {y : Pt}
    (hy : y ∈ claims2 (tr2 w) j) : y = w.hidden := by
  obtain ⟨u, hu1, hu2, hτ, -⟩ := hy
  simp only [tr2, ite_eq_left (And.intro hu1 hu2), msg2, ite_eq_right hj] at hτ
  split_ifs at hτ with hw
  exact (Option.some_injective _ hτ).symm

open MobilityMatters.Assemble.Search MobilityMatters.Survey.EvacuationDisk in
theorem mem_claims2 {w : SearchInstance} {j : Fin 3} (hj : j.val ∉ w.faulty) {u : ℝ}
    (hu1 : t1 ≤ u) (hu2 : u ≤ t2) (hm : mid (tr1 w) j u = w.hidden)
    (hc : circlePoint (ang j + (u - 1)) = w.hidden) : w.hidden ∈ claims2 (tr2 w) j := by
  refine ⟨u, hu1, hu2, ?_, hc⟩
  simp only [tr2, ite_eq_left (And.intro hu1 hu2), msg2, ite_eq_right hj, ite_eq_left hm]

/-! ## Every non-faulty robot reaches the exit -/

open MobilityMatters.Assemble.Search MobilityMatters.Survey.EvacuationDisk
  MobilityMatters.Survey.EvacuationRows.Split in
/-- **Every non-faulty robot visits the exit by `1 + 4π/3 + √3`.** -/
theorem reach {w : SearchInstance} (hx : w.hidden ∈ Metric.sphere (0 : Pt) 1)
    (hcard : w.faulty.card ≤ 1) (i : Fin 3) (hi : i.val ∉ w.faulty) :
    ∃ t, 0 ≤ t ∧ t ≤ 1 + 2 * c3 + Real.sqrt 3 ∧ run (tr1 w) (tr2 w) i t = w.hidden := by
  have hc := c3_ge_two
  have h3 := three_c3
  have hs3 := Real.sqrt_nonneg 3
  have ht1 : t1 = 1 + c3 := rfl
  have ht2 : t2 = 1 + 2 * c3 := rfl
  -- robot `i` saw the exit in phase 1
  by_cases hself : ∃ u, 1 ≤ u ∧ u ≤ t1 ∧ walk (ang i) u = w.hidden
  · obtain ⟨u, hu1, hu2, hu⟩ := hself
    exact ⟨u, by linarith, by linarith, by rw [run_early _ _ i hu2, hu]⟩
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := rel_angle hx i
  have hρc : c3 < ρ := by
    by_contra hle
    push Not at hle
    exact hself ⟨1 + ρ, by linarith, by linarith, by rw [walk_after _ hρ0, hρ]⟩
  have hrel := one_honest (fin3_ne i) hcard
  by_cases hB : (claims1 (tr1 w) (i + 2)).Nonempty
  · have hrun : run (tr1 w) (tr2 w) i = mid (tr1 w) i := by unfold run; rw [ite_eq_left hB]
    have hb := hB.some_mem
    obtain ⟨ub, hub1, hub2, -, hub⟩ := hB.some_mem
    rw [cp_succ2] at hub
    by_cases hA : (claims1 (tr1 w) (i + 1)).Nonempty
    · have hmid : mid (tr1 w) i = glue t1 (walk (ang i))
          (twoLeg3 (walk (ang i) t1) hA.some hB.some) := by
        unfold mid; rw [dite_eq_left hB, dite_eq_left hA]
      have ha := hA.some_mem
      obtain ⟨ua, hua1, hua2, -, hua⟩ := hA.some_mem
      rw [cp_succ] at hua
      have hpa : dist (walk (ang i) t1) hA.some ≤ Real.sqrt 3 := by
        rw [walk_t1, ← hua]
        apply chord_le
        rw [abs_le]; constructor <;> linarith
      have hab : dist hA.some hB.some ≤ 2 := by
        rw [← hua, ← hub]; exact dist_cp_le_two _ _
      have hj : twoLeg3 (walk (ang i) t1) hA.some hB.some 0 = walk (ang i) t1 :=
        twoLeg3_zero _ _ _
      rcases hrel with h1 | h2
      · have hax := (claims1_honest h1 ha).1
        have hpa0 := dist_nonneg (x := walk (ang i) t1) (y := hA.some)
        refine ⟨t1 + dist (walk (ang i) t1) hA.some, by linarith, by linarith, ?_⟩
        rw [hrun, hmid, glue_after hj dist_nonneg, twoLeg3_first, hax]
      · have hbx := (claims1_honest h2 hb).1
        have hpa0 := dist_nonneg (x := walk (ang i) t1) (y := hA.some)
        have hab0 := dist_nonneg (x := hA.some) (y := hB.some)
        refine ⟨t1 + (dist (walk (ang i) t1) hA.some + dist hA.some hB.some),
          by linarith, by linarith, ?_⟩
        rw [hrun, hmid, glue_after hj (by positivity), twoLeg3_second, hbx]
    · have hmid : mid (tr1 w) i = glue t1 (walk (ang i))
          (sweep (walk (ang i) t1) (ang i + 2 * c3)) := by
        unfold mid; rw [dite_eq_left hB, dite_eq_right hA]
      -- the exit is on the arc `S_{i+2}`
      obtain ⟨s, hs0, hs1, hsx⟩ : ∃ s, 0 ≤ s ∧ s ≤ c3 ∧
          circlePoint (ang i + 2 * c3 + s) = w.hidden := by
        rcases hrel with h1 | h2
        · refine ⟨ρ - 2 * c3, ?_, by linarith, by rw [← hρ]; congr 1; ring⟩
          by_contra hlt
          push Not at hlt
          apply hA
          refine ⟨w.hidden, mem_claims1 h1 (u := 1 + (ρ - c3)) (by linarith) (by linarith) ?_⟩
          rw [walk_after _ (by linarith), cp_succ, ← hρ]
          congr 1; ring
        · exact ⟨ub - 1, by linarith, by linarith, hub.trans (claims1_honest h2 hb).1⟩
      have hj : sweep (walk (ang i) t1) (ang i + 2 * c3) 0 = walk (ang i) t1 := sweep_zero _ _
      have hd : dist (walk (ang i) t1) (circlePoint (ang i + 2 * c3)) ≤ Real.sqrt 3 := by
        rw [walk_t1]; apply chord_le; rw [abs_le]; constructor <;> linarith
      have hd0 := dist_nonneg (x := walk (ang i) t1) (y := circlePoint (ang i + 2 * c3))
      refine ⟨t1 + (dist (walk (ang i) t1) (circlePoint (ang i + 2 * c3)) + s),
        by linarith, by linarith, ?_⟩
      rw [hrun, hmid, glue_after hj (by linarith), sweep_hit _ _ hs0, hsx]
  · have hrun : run (tr1 w) (tr2 w) i = glue t2 (walk (ang i))
        (go (walk (ang i) t2) (target (tr2 w) i)) := by
      unfold run; rw [ite_eq_right hB]
    by_cases hρ2 : ρ ≤ 2 * c3
    · refine ⟨1 + ρ, by linarith, by linarith, ?_⟩
      rw [hrun, glue_before _ _ (by linarith), walk_after _ hρ0, hρ]
    push Not at hρ2
    -- robot `i + 2` saw the exit in phase 1 and did not claim it: it is faulty
    have hf2 : (i + 2).val ∈ w.faulty := by
      by_contra h2
      apply hB
      refine ⟨w.hidden, mem_claims1 h2 (u := 1 + (ρ - 2 * c3)) (by linarith) (by linarith) ?_⟩
      rw [walk_after _ (by linarith), cp_succ2, ← hρ]
      congr 1; ring
    have h1 : (i + 1).val ∉ w.faulty := hrel.resolve_right (fun h => h hf2)
    -- robot `i + 1` saw no claim of `i`, so it continued phase 2
    have hB1 : ¬ (claims1 (tr1 w) (i + 1 + 2)).Nonempty := by
      rw [fin3_succ_two]
      rintro ⟨y, hy⟩
      exact hself (claims1_honest hi hy).2
    have hmid1 : mid (tr1 w) (i + 1) = walk (ang (i + 1)) := by
      unfold mid; rw [dite_eq_right hB1]
    have hpt : circlePoint (ang (i + 1) + (1 + (ρ - c3) - 1)) = w.hidden := by
      rw [cp_succ, ← hρ]; congr 1; ring
    have hmem : w.hidden ∈ claims2 (tr2 w) (i + 1) := by
      refine mem_claims2 h1 (u := 1 + (ρ - c3)) (by linarith) (by linarith) ?_ hpt
      rw [hmid1, walk_after _ (by linarith), ← hpt]
      congr 1; ring
    have htarget : target (tr2 w) i = w.hidden := by
      unfold target
      rw [dite_eq_left ⟨_, hmem⟩]
      exact claims2_honest h1 (Set.Nonempty.some_mem _)
    have hd : dist (walk (ang i) t2) w.hidden ≤ Real.sqrt 3 := by
      rw [walk_t2, ← hρ]; apply chord_le; rw [abs_le]; constructor <;> linarith
    have hd0 := dist_nonneg (x := walk (ang i) t2) (y := w.hidden)
    refine ⟨t2 + dist (walk (ang i) t2) w.hidden, by linarith, by linarith, ?_⟩
    rw [hrun, glue_after (go_zero _ _) hd0, htarget, go_reach _ _ le_rfl]

/-! ## Admissibility -/

open MobilityMatters.Search MobilityMatters.Assemble.Search MobilityMatters.Assemble.Search.Compose
  MobilityMatters.Assemble.Search.Assumptions in
/-- The facts of a well-formed instance of a disk variant with one exit (as `Tour.disk_facts`). -/
theorem disk_facts3 {P : Parts} (hd : P.domain = Family.Domain.Disk.meaning)
    (he : P.exits = Family.Exits.One.meaning) {w : SearchInstance} (hw : WellFormed P w) :
    w.exits = {w.hidden} ∧ w.start = 0 ∧ w.domain = unitDisk ∧
      w.hidden ∈ Metric.sphere (0 : Pt) 1 := by
  obtain ⟨-, hex, hdom, -, -, -⟩ := hw
  rw [he] at hex
  rw [hd] at hdom
  obtain ⟨hD, hdomeq, hstart, hmem⟩ := hdom
  have hcard : w.exits.card = 1 := hex
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
  have ha' : a = w.hidden := by
    rw [ha] at hmem
    exact (Finset.mem_singleton.mp hmem).symm
  exact ⟨by rw [ha, ha'], hstart, hdomeq, hD⟩

open MobilityMatters.Search MobilityMatters.Assemble.Search MobilityMatters.Assemble.Search.Compose
  MobilityMatters.Assemble.Search.Assumptions MobilityMatters.Survey.EvacuationRows.Split in
/-- **Algorithm 1 is admissible** in a disk variant with wireless communication, Byzantine faults
and equal speeds, for a team of three. -/
theorem alg1_admissible {P : Parts} (hd : P.domain = Family.Domain.Disk.meaning)
    (he : P.exits = Family.Exits.One.meaning)
    (hc : P.communication = Model.Communication.Wireless.meaning)
    (hf : P.faults = Model.Faults.Byzantine.meaning) (hs : P.speeds = Model.Speeds.Equal.meaning)
    (hk : P.robots.ok 3) (hstart : P.goal.startOk = Goal.commonStart)
    (hcoins : P.algorithm.AdmitsCoinFree) :
    Admissible P alg1 := by
  refine ⟨hk, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    rw [hstart]
    intro r i
    exact (run_zero _ _ i).trans (disk_facts3 hd he hw).2.1.symm
  · intro w _
    rw [hs]
    exact fun i => (run_lip _ _ i).speedBounded
  · intro w hw r i t _
    have hD := (disk_facts3 hd he hw).2.2.1
    have h : run (tr1 w) (tr2 w) i t ∈ w.domain := hD ▸ run_mem _ _ i t
    exact h
  · intro w w' _ _
    unfold Compose.CommOk
    rw [hf, hc]
    intro _ r (i : Fin 3) s hne
    have hne' : run (tr1 w) (tr2 w) i s ≠ run (tr1 w') (tr2 w') i s := hne
    have hm1 : ∀ (v : SearchInstance) (j : Fin 3) (u : ℝ), u ≤ t1 →
        Model.Faults.Byzantine.message alg1 v r j u = msg1 v j u := by
      intro v j u hu
      have hg : alg1.γ v r j u = walk (ang j) u := run_early _ _ j hu
      unfold Model.Faults.Byzantine.message msg1
      rw [hg]
    have hm2 : ∀ (v : SearchInstance) (j : Fin 3) (u : ℝ), u ≤ t2 →
        Model.Faults.Byzantine.message alg1 v r j u = msg2 (tr1 v) v j u := by
      intro v j u hu
      have hg : alg1.γ v r j u = mid (tr1 v) j u := run_before _ _ j hu
      unfold Model.Faults.Byzantine.message msg2
      rw [hg]
    by_cases h1 : tr1 w = tr1 w'
    · have hT2 : tr2 w ≠ tr2 w' := fun h => hne' (by rw [h1, h])
      have hlt : t2 < s := by
        by_contra hle
        push Not at hle
        exact hne' (by rw [run_before _ _ _ hle, run_before _ _ _ hle, h1])
      obtain ⟨j, u, hju⟩ : ∃ j u, tr2 w j u ≠ tr2 w' j u := by
        by_contra hall
        push Not at hall
        exact hT2 (funext fun j => funext fun u => hall j u)
      have hu : t1 ≤ u ∧ u ≤ t2 := by
        by_contra hu
        apply hju
        simp only [tr2, ite_eq_right hu]
      have hmsg : msg2 (tr1 w) w j u ≠ msg2 (tr1 w') w' j u := by
        simpa only [tr2, ite_eq_left hu] using hju
      refine ⟨j, u, t1_nonneg.trans hu.1, by linarith [hu.2], ?_, ?_⟩
      · show u ≤ s
        linarith [hu.2]
      · rw [hm2 w j u hu.2, hm2 w' j u hu.2]
        exact hmsg
    · have hlt : t1 < s := by
        by_contra hle
        push Not at hle
        exact hne' (by rw [run_early _ _ _ hle, run_early _ _ _ hle])
      obtain ⟨j, u, hju⟩ : ∃ j u, tr1 w j u ≠ tr1 w' j u := by
        by_contra hall
        push Not at hall
        exact h1 (funext fun j => funext fun u => hall j u)
      have hu : 0 ≤ u ∧ u ≤ t1 := by
        by_contra hu
        apply hju
        simp only [tr1, ite_eq_right hu]
      have hmsg : msg1 w j u ≠ msg1 w' j u := by
        simpa only [tr1, ite_eq_left hu] using hju
      refine ⟨j, u, hu.1, by linarith [hu.2], ?_, ?_⟩
      · show u ≤ s
        linarith [hu.2]
      · rw [hm1 w j u hu.2, hm1 w' j u hu.2]
        exact hmsg
  · intro w _
    rw [hf]
    intro i _
    exact reports_reliable (fun _ _ => rfl) i
  · exact hcoins _ (fun _ _ _ _ _ => rfl)
  · rw [hs]
    intro _ i
    rfl

/-! ## The theorem -/

/-- **[Czyzowicz2017Faulty] Theorem 2** over the generated model: an admissible algorithm of
`disk_three_byzantine` of cost at most `1 + 4π/3 + √3` that solves every instance it admits. -/
theorem algorithm1_upper :
    ∃ A : Models.model_disk_three_byzantine.Algo,
      (∀ w, Models.model_disk_three_byzantine.cost A w ≤ 1 + 4 * Real.pi / 3 + Real.sqrt 3) ∧
      ∀ w, Models.model_disk_three_byzantine.admits A w →
        Models.model_disk_three_byzantine.Solves A w := by
  refine ⟨⟨alg1, alg1_admissible (P := Models.parts_disk_three_byzantine) rfl rfl rfl rfl rfl
    rfl rfl MobilityMatters.Assemble.Search.Assumptions.Model.Algorithm.Deterministic.admitsCoinFree⟩,
    fun w => ?_, fun w _ => ?_⟩
  · change alg1.dist.expect (fun _ => alg1.T) ≤ _
    rw [MobilityMatters.Assemble.Search.SearchDistribution.expect_const]
    rfl
  · show ∀ i : Fin 3, i.val ∉ w.1.faulty → ∃ t, 0 ≤ t ∧ t ≤ 1 + 4 * Real.pi / 3 + Real.sqrt 3 ∧
      ∃ e ∈ w.1.exits, run (tr1 w.1) (tr2 w.1) i t = e
    intro i hi
    obtain ⟨hex, -, -, hS⟩ := disk_facts3 (P := Models.parts_disk_three_byzantine) rfl rfl w.2
    have hcard : w.1.faulty.card ≤ 1 := w.2.2.2.2.2.2.1
    obtain ⟨t, ht0, ht1, ht⟩ := reach hS hcard i hi
    refine ⟨t, ht0, ?_, w.1.hidden, by rw [hex]; exact Finset.mem_singleton_self _, ht⟩
    have : 4 * Real.pi / 3 = 2 * c3 := by unfold c3; ring
    linarith

end MobilityMatters.Survey.Evacuation.Lemmas.DiskThreeByzantineAlgorithm1
