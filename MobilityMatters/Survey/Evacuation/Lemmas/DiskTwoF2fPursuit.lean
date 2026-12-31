module

public import MobilityMatters.Survey.Evacuation.Models.DiskTwoF2f
public import MobilityMatters.Formalization.Framework.Real
public import MobilityMatters.Techniques.Trajectories.UnitSpeed
public import MobilityMatters.Assemble.Search.ComposeFacts

@[expose] public section

/-!
# Two face-to-face robots on the disk: pursuit and return

Czyzowicz2014Evacuating, Algorithm A1, pp. 4–5 → `upper_of_meeting_plan` → PROVED.
The geometry of individual baseline plans is supplied by the algorithm certificates.

Hub task #579 (parent #434). The finder `i` of the exit `p` (at `p` at the time `s`) walks
on a straight segment to the point `base j m`, `m = (T + s)/2`, waits there until `m` (the
face-to-face meeting), and both walk back to `p`, which they reach by `T`. The robots follow
their baselines otherwise. The construction is that of the triangle sibling
(`TriangleTwoF2f.upper_of_triangle_plan`), with the unit disk (convex, closed) in place of the
triangle and the centre as the start.
-/

namespace MobilityMatters.Survey.Evacuation.DiskTwoF2f

open MobilityMatters.Formalization MobilityMatters.Search

/-- Points of the plane, identified with `EuclideanSpace ℝ (Fin 2)`. The unit disk and the baselines of a `MeetingPlan` take values in this type. -/
abbrev DiskPoint := EuclideanSpace ℝ (Fin 2)

/-- Each robot can run its own baseline at unit speed without exit information.
For every exit the finder can visit it at time `s` and reach the other robot
at time `(T+s)/2`, leaving the same length of time for both to return. -/
structure MeetingPlan (T : ℝ) where
  base : Fin 2 → ℝ → DiskPoint
  start : ∀ i, base i 0 = 0
  speed : ∀ i, SpeedBounded 1 (base i)
  inside : ∀ i t, 0 ≤ t → base i t ∈ unitDisk
  pickup : ∀ p : DiskPoint, DiskExit p →
    ∃ i j : Fin 2, i ≠ j ∧ ∃ s : ℝ, 0 ≤ s ∧ s ≤ T ∧ base i s = p ∧
      dist p (base j ((T + s) / 2)) ≤ (T - s) / 2

/-- The data `(i, j, s, m)` of a pickup of the exit `p` (`m = (T + s)/2` in the plan). -/
def Pursuit.PlanPick {T : ℝ} (plan : MeetingPlan T) (p : DiskPoint) (q : Fin 2 × Fin 2 × ℝ × ℝ) :
    Prop :=
  q.1 ≠ q.2.1 ∧ 0 ≤ q.2.2.1 ∧ plan.base q.1 q.2.2.1 = p ∧
    dist p (plan.base q.2.1 q.2.2.2) ≤ q.2.2.2 - q.2.2.1 ∧
      q.2.2.2 + dist p (plan.base q.2.1 q.2.2.2) ≤ T

/-- For a meeting plan `plan` and an exit `p` with `DiskExit p`, there is a pickup record `q = (i, j, s, m)`: distinct robots `i ≠ j`, a time `0 ≤ s` with `plan.base i s = p`, and a meeting time `m` with `dist p (plan.base j m) ≤ m - s` and `m + dist p (plan.base j m) ≤ T`. The conclusion is built from `plan.pickup p hp` with `m = (T + s) / 2`. -/
private theorem Pursuit.planPick_exists {T : ℝ} (plan : MeetingPlan T) {p : DiskPoint} (hp : DiskExit p) :
    ∃ q, PlanPick plan p q := by
  obtain ⟨i, j, hij, s, hs, -, hi, hd⟩ := plan.pickup p hp
  refine ⟨(i, j, s, (T + s) / 2), hij, hs, hi, ?_, ?_⟩
  · show dist p (plan.base j ((T + s) / 2)) ≤ (T + s) / 2 - s
    linarith
  · show (T + s) / 2 + dist p (plan.base j ((T + s) / 2)) ≤ T
    linarith

/-- The motion of robot `k` for the pickup `q` of the exit `p`. -/
noncomputable def Pursuit.pickRun {T : ℝ} (plan : MeetingPlan T) (p : DiskPoint)
    (q : Fin 2 × Fin 2 × ℝ × ℝ) (k : Fin 2) : ℝ → DiskPoint :=
  if k = q.1 then
    EvacuationRows.Split.glue q.2.2.1 (plan.base k)
      (EvacuationRows.Split.glue (q.2.2.2 - q.2.2.1)
        (EvacuationRows.Split.go p (plan.base q.2.1 q.2.2.2))
        (EvacuationRows.Split.go (plan.base q.2.1 q.2.2.2) p))
  else
    EvacuationRows.Split.glue q.2.2.2 (plan.base k)
      (EvacuationRows.Split.go (plan.base k q.2.2.2) p)

/-- The motion of robot `k` when the exit is `p`. -/
noncomputable def Pursuit.planRun {T : ℝ} (plan : MeetingPlan T) (p : DiskPoint) (k : Fin 2) (t : ℝ) :
    DiskPoint := by
  classical
  exact if h : ∃ q, PlanPick plan p q then pickRun plan p h.choose k t else plan.base k t

/-- The pursuit protocol as a strategy. -/
noncomputable def Pursuit.planStrategy {T : ℝ} (plan : MeetingPlan T) :
    Assemble.Search.SearchStrategy where
  k := 2
  speed := fun _ => 1
  senders := ∅
  coins := fun _ => 0
  γ := fun w _ i t => planRun plan w.hidden i t
  T := T
  reports := fun w i t => if planRun plan w.hidden i t = w.hidden then some w.hidden else none

/-- The baseline `plan.base k` of robot `k` is 1-Lipschitz: `plan.speed k` gives `SpeedBounded 1 (plan.base k)`, which bounds the distance travelled between any two times by the elapsed time. -/
private theorem Pursuit.base_lip1 {T : ℝ} (plan : MeetingPlan T) (k : Fin 2) :
    EvacuationRows.Split.Lip1 (plan.base k) := by
  intro s t hs hst
  have := plan.speed k s t hs hst
  linarith

/-- For a pickup record `q` satisfying `PlanPick plan p q`, the discovery time `q.2.2.1` does not exceed the meeting time `q.2.2.2`: the hypothesis `dist p (plan.base q.2.1 q.2.2.2) ≤ q.2.2.2 - q.2.2.1` together with nonnegativity of distance forces `q.2.2.1 ≤ q.2.2.2`. -/
private theorem Pursuit.pick_m_ge {T : ℝ} (plan : MeetingPlan T) {p : DiskPoint} {q : Fin 2 × Fin 2 × ℝ × ℝ}
    (hq : PlanPick plan p q) : q.2.2.1 ≤ q.2.2.2 := by
  have := hq.2.2.2.1
  have := dist_nonneg (x := p) (y := plan.base q.2.1 q.2.2.2)
  linarith

/-- For a pickup record `q` satisfying `PlanPick plan p q`, the pursuit motion `pickRun plan p q k` of robot `k` is 1-Lipschitz. Each branch is a gluing of the 1-Lipschitz baseline `plan.base k` with straight unit-speed segments `Split.go`, joined at matching endpoints using `hq` and `pick_m_ge plan hq`. -/
private theorem Pursuit.pickRun_lip {T : ℝ} (plan : MeetingPlan T) {p : DiskPoint} {q : Fin 2 × Fin 2 × ℝ × ℝ}
    (hq : PlanPick plan p q) (k : Fin 2) : EvacuationRows.Split.Lip1 (pickRun plan p q k) := by
  have hsm := pick_m_ge plan hq
  obtain ⟨-, hs, hi, hd, -⟩ := hq
  unfold pickRun
  split_ifs with hk
  · subst hk
    refine EvacuationRows.Split.glue_lip hs (base_lip1 plan _)
      (EvacuationRows.Split.glue_lip (by linarith) (EvacuationRows.Split.go_lip1 _ _)
        (EvacuationRows.Split.go_lip1 _ _) ?_) ?_
    · rw [EvacuationRows.Split.go_zero, EvacuationRows.Split.go_reach _ _ hd]
    · rw [EvacuationRows.Split.glue_before _ _ (by linarith), EvacuationRows.Split.go_zero, hi]
  · exact EvacuationRows.Split.glue_lip (by linarith) (base_lip1 plan _)
      (EvacuationRows.Split.go_lip1 _ _) (EvacuationRows.Split.go_zero _ _)

/-- Dichotomy for the run `planRun plan p` for exit `p`: either no pickup record exists and every robot follows its baseline `plan.base k` at every time, or some pickup record `q` satisfies `PlanPick plan p q` and every robot follows `pickRun plan p q` at every time. The two cases are the two branches of the `if` defining `planRun`. -/
private theorem Pursuit.planRun_cases {T : ℝ} (plan : MeetingPlan T) (p : DiskPoint) :
    (∀ k t, planRun plan p k t = plan.base k t) ∨
      ∃ q, PlanPick plan p q ∧ ∀ k t, planRun plan p k t = pickRun plan p q k t := by
  by_cases h : ∃ q, PlanPick plan p q
  · exact Or.inr ⟨h.choose, h.choose_spec, fun k t => by unfold planRun; rw [dite_eq_left h]⟩
  · exact Or.inl fun k t => by unfold planRun; rw [dite_eq_right h]

/-- If some pickup record `q₀` satisfies `PlanPick plan p q₀`, then the run `planRun plan p` agrees with `pickRun plan p q` for the chosen witness `q` of the resulting existential: `planRun plan p k t = pickRun plan p q k t` for all `k` and `t`, since the `if` in `planRun` takes its `pickRun` branch. -/
private theorem Pursuit.planRun_of_pick {T : ℝ} (plan : MeetingPlan T) {p : DiskPoint}
    {q₀ : Fin 2 × Fin 2 × ℝ × ℝ} (h₀ : PlanPick plan p q₀) :
    ∃ q, PlanPick plan p q ∧ ∀ k t, planRun plan p k t = pickRun plan p q k t := by
  have h : ∃ q, PlanPick plan p q := ⟨q₀, h₀⟩
  exact ⟨h.choose, h.choose_spec, fun k t => by unfold planRun; rw [dite_eq_left h]⟩

/-- The run `planRun plan p k` of robot `k` for exit `p` is 1-Lipschitz. By `planRun_cases plan p` it is either the baseline `plan.base k` (handled by `base_lip1`) or a pursuit motion `pickRun plan p q k` (handled by `pickRun_lip`). -/
private theorem Pursuit.planRun_lip {T : ℝ} (plan : MeetingPlan T) (p : DiskPoint) (k : Fin 2) :
    EvacuationRows.Split.Lip1 (planRun plan p k) := by
  rcases planRun_cases plan p with h | ⟨q, hq, h⟩
  · have : planRun plan p k = plan.base k := funext (h k)
    rw [this]; exact base_lip1 plan k
  · have : planRun plan p k = pickRun plan p q k := funext (h k)
    rw [this]; exact pickRun_lip plan hq k

/-- Before the discovery time `q.2.2.1` of a pickup record `q` satisfying `PlanPick plan p q`, the pursuit motion agrees with the baseline: for every robot `k` and every `t ≤ q.2.2.1`, `pickRun plan p q k t = plan.base k t`. This is the `glue_before` property of the first gluing segment, using `pick_m_ge plan hq` for the non-finder branch. -/
private theorem Pursuit.pickRun_before {T : ℝ} (plan : MeetingPlan T) {p : DiskPoint}
    {q : Fin 2 × Fin 2 × ℝ × ℝ} (hq : PlanPick plan p q)
    (k : Fin 2) {t : ℝ} (ht : t ≤ q.2.2.1) : pickRun plan p q k t = plan.base k t := by
  have hsm := pick_m_ge plan hq
  unfold pickRun
  split_ifs
  · exact EvacuationRows.Split.glue_before _ _ ht
  · exact EvacuationRows.Split.glue_before _ _ (by linarith)

/-- Every robot starts at the origin: `planRun plan p k 0 = 0` for all `k`. In the baseline case this is `plan.start`; in the pursuit case it follows from `pickRun_before plan hq k hq.2.1` (time `0` is not after the discovery time) and `plan.start`. -/
private theorem Pursuit.planRun_zero {T : ℝ} (plan : MeetingPlan T) (p : DiskPoint) (k : Fin 2) :
    planRun plan p k 0 = 0 := by
  rcases planRun_cases plan p with h | ⟨q, hq, h⟩
  · rw [h, plan.start]
  · rw [h, pickRun_before plan hq k hq.2.1, plan.start]

/-- If the exit `p` lies in `unitDisk` and `0 ≤ t`, then `planRun plan p k t ∈ unitDisk` for every robot `k`: in the baseline case this is `plan.inside`; in the pursuit case the glued segments are straight lines (`Split.go`) between points of the convex closed unit disk, so `glue_mem` and `go_mem` keep them inside. -/
private theorem Pursuit.planRun_mem {T : ℝ} (plan : MeetingPlan T) {p : DiskPoint} (hp : p ∈ unitDisk)
    (k : Fin 2) (t : ℝ) (ht : 0 ≤ t) : planRun plan p k t ∈ unitDisk := by
  have hc : Convex ℝ unitDisk := convex_closedBall 0 1
  rcases planRun_cases plan p with h | ⟨q, hq, h⟩
  · rw [h]; exact plan.inside k t ht
  · rw [h]
    have hX : plan.base q.2.1 q.2.2.2 ∈ unitDisk :=
      plan.inside _ _ (le_trans hq.2.1 (pick_m_ge plan hq))
    unfold pickRun
    split_ifs
    · refine EvacuationRows.Split.glue_mem (fun t ht => plan.inside _ t ht) (fun t _ => ?_) t ht
      unfold EvacuationRows.Split.glue
      split_ifs
      · exact EvacuationRows.Split.go_mem hc hp hX _
      · exact EvacuationRows.Split.go_mem hc hX hp _
    · exact EvacuationRows.Split.glue_mem (fun t ht => plan.inside _ t ht)
        (fun t _ => EvacuationRows.Split.go_mem hc (plan.inside _ _
          (le_trans hq.2.1 (pick_m_ge plan hq))) hp _) t ht

/-- At the meeting time `m` the finder is at `X = base j m`. -/
private theorem Pursuit.pickRun_finder_meet {T : ℝ} (plan : MeetingPlan T) {p : DiskPoint}
    {q : Fin 2 × Fin 2 × ℝ × ℝ} (hq : PlanPick plan p q) :
    pickRun plan p q q.1 q.2.2.2 = plan.base q.2.1 q.2.2.2 := by
  have hsm := pick_m_ge plan hq
  obtain ⟨-, -, hi, hd, -⟩ := hq
  unfold pickRun
  rw [ite_eq_left rfl]
  have e : q.2.2.2 = q.2.2.1 + (q.2.2.2 - q.2.2.1) := by ring
  rw [e, EvacuationRows.Split.glue_after _ (by linarith), ← e,
    EvacuationRows.Split.glue_before _ _ le_rfl, EvacuationRows.Split.go_reach _ _ hd]
  rw [EvacuationRows.Split.glue_before _ _ (by linarith), EvacuationRows.Split.go_zero, hi]

/-- In `Fin 2` there is only one robot other than a given one: if `i ≠ j` and `k ≠ i`, then `k = j`. This is checked by cases on `i`, `j` and `k`. -/
private theorem Pursuit.other_eq {i j k : Fin 2} (hij : i ≠ j) (hki : k ≠ i) : k = j := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all

/-- Both robots are at the exit at `m + dist p X`. -/
private theorem Pursuit.pickRun_reach {T : ℝ} (plan : MeetingPlan T) {p : DiskPoint}
    {q : Fin 2 × Fin 2 × ℝ × ℝ} (hq : PlanPick plan p q)
    (k : Fin 2) : pickRun plan p q k (q.2.2.2 + dist p (plan.base q.2.1 q.2.2.2)) = p := by
  have hsm := pick_m_ge plan hq
  obtain ⟨hij, -, hi, hd, -⟩ := hq
  unfold pickRun
  split_ifs with hk
  · have e : q.2.2.2 + dist p (plan.base q.2.1 q.2.2.2) =
        q.2.2.1 + ((q.2.2.2 - q.2.2.1) + dist p (plan.base q.2.1 q.2.2.2)) := by ring
    rw [e, EvacuationRows.Split.glue_after _ (by positivity),
      EvacuationRows.Split.glue_after _ dist_nonneg]
    · exact EvacuationRows.Split.go_reach _ _ (by rw [dist_comm])
    · rw [EvacuationRows.Split.go_zero, EvacuationRows.Split.go_reach _ _ hd]
    · rw [EvacuationRows.Split.glue_before _ _ (by linarith), EvacuationRows.Split.go_zero,
        hk, hi]
  · have hkj := other_eq hij hk
    subst hkj
    rw [EvacuationRows.Split.glue_after (EvacuationRows.Split.go_zero _ _) dist_nonneg]
    exact EvacuationRows.Split.go_reach _ _ (by rw [dist_comm])

/-- **The news**: a robot off its baseline has met the finder after its discovery, in the
same run (the finder: its own discovery). -/
private theorem Pursuit.planRun_news {T : ℝ} (plan : MeetingPlan T) (p : DiskPoint) (k : Fin 2) (t : ℝ)
    (hne : planRun plan p k t ≠ plan.base k t) :
    ∃ j u, 0 ≤ u ∧ u ≤ t ∧ FaceToFace (fun i t => planRun plan p i t) j k u t ∧
      ∃ v, 0 ≤ v ∧ v ≤ u ∧ planRun plan p j v = p := by
  rcases planRun_cases plan p with h | ⟨q, hq, h⟩
  · exact absurd (h k t) hne
  have hsm := pick_m_ge plan hq
  have hfound : planRun plan p q.1 q.2.2.1 = p := by
    rw [h, pickRun_before plan hq _ le_rfl, hq.2.2.1]
  have hst : q.2.2.1 < t := by
    by_contra hle
    exact hne (by rw [h, pickRun_before plan hq k (le_of_not_gt hle)])
  refine ⟨q.1, q.2.2.1, hq.2.1, hst.le, ?_, q.2.2.1, hq.2.1, le_rfl, hfound⟩
  by_cases hk : k = q.1
  · exact Or.inl hk.symm
  · have hmt : q.2.2.2 < t := by
      by_contra hle
      refine hne ?_
      rw [h]
      unfold pickRun
      rw [ite_eq_right hk]
      exact EvacuationRows.Split.glue_before _ _ (le_of_not_gt hle)
    refine Or.inr ⟨q.2.2.2, hsm, hmt.le, ?_⟩
    show planRun plan p q.1 q.2.2.2 = planRun plan p k q.2.2.2
    rw [h, h, pickRun_finder_meet plan hq, other_eq hq.1 hk]
    unfold pickRun
    rw [ite_eq_right (by rw [← other_eq hq.1 hk]; exact hk),
      EvacuationRows.Split.glue_before _ _ le_rfl]

private theorem Pursuit.planStrategy_admissible {T : ℝ} (plan : MeetingPlan T) :
    Assemble.Search.Compose.Admissible Models.parts_disk_two_f2f (planStrategy plan) := by
  have hdom : ∀ w, Assemble.Search.Compose.WellFormed Models.parts_disk_two_f2f w →
      DiskExit w.hidden ∧ w.domain = unitDisk ∧ w.start = 0 ∧ w.hidden ∈ w.exits := by
    intro w hw
    exact hw.2.2.1
  refine ⟨show 2 = 2 from rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    show ∀ r i, planRun plan w.hidden i 0 = w.start
    intro r i
    rw [(hdom w hw).2.2.1]
    exact planRun_zero plan w.hidden i
  · intro w _
    exact fun i => (planRun_lip plan _ i).speedBounded
  · intro w hw r i t ht
    obtain ⟨hex, hD, -, -⟩ := hdom w hw
    rw [hD]
    exact planRun_mem plan (Metric.sphere_subset_closedBall hex) i t ht
  · intro w w' _ _
    unfold Assemble.Search.Compose.CommOk
    intro _ r i s hne
    have hne' : planRun plan w.hidden i s ≠ planRun plan w'.hidden i s := hne
    by_cases h1 : planRun plan w.hidden i s = plan.base i s
    · have h2 : planRun plan w'.hidden i s ≠ plan.base i s := fun h2 => hne' (h1.trans h2.symm)
      obtain ⟨j, u, hu0, hus, hff, v, hv0, hvu, hv⟩ := planRun_news plan _ i s h2
      exact ⟨j, u, hu0, hus, Or.inr ⟨hff, v, hv0, hvu, hv⟩⟩
    · obtain ⟨j, u, hu0, hus, hff, v, hv0, hvu, hv⟩ := planRun_news plan _ i s h1
      exact ⟨j, u, hu0, hus, Or.inl ⟨hff, v, hv0, hvu, hv⟩⟩
  · intro w _ i
    exact Assemble.Search.reports_reliable (fun _ _ => rfl) i
  · exact Assemble.Search.Assumptions.Model.Algorithm.Deterministic.admitsCoinFree _
      (fun _ _ _ _ _ => rfl)
  · intro _ i
    rfl

open MobilityMatters.Assemble.Search MobilityMatters.Assemble.Search.Compose in
/-- The well-formed one-exit instance with the exit `(1, 0)`. -/
noncomputable def Pursuit.planInstance : SearchInstance :=
  { instanceOf .disk .one 2 with hidden := !₂[1, 0], exits := {!₂[1, 0]} }

open MobilityMatters.Assemble.Search MobilityMatters.Assemble.Search.Compose in
noncomputable def Pursuit.planWorld : Models.model_disk_two_f2f.World :=
  ⟨planInstance, by
    refine ⟨rfl, ?_, ⟨diskExit_one, rfl, rfl, Finset.mem_singleton_self _⟩,
      by simp [planInstance, instanceOf], by simp [planInstance, instanceOf], ?_,
      trivial, fun h => nomatch h⟩
    · show ({!₂[1, 0]} : Finset DiskPoint).card = 1; simp
    · show (∅ : Finset ℕ).card ≤ 0; simp⟩

/-- **The pursuit protocol** (Czyzowicz2014Evacuating Algorithm A1, pp. 4–5): the robots
follow their baselines; the finder `i` of the exit `p`, at `p` at the time `s`, walks to
`base j ((T+s)/2)`, waits there until the meeting, and both walk back to `p` by `T`. The
strategy is admissible in `model_disk_two_f2f` (face-to-face news only, no relay), admits a
well-formed one-exit world, and its evacuation time is the constant `T`. -/
theorem upper_of_meeting_plan {T : ℝ} (plan : MeetingPlan T) :
    RClaim Models.model_disk_two_f2f Bound.finite Bound.finite Bound.finite (RBound.atMost T) := by
  let A : Models.model_disk_two_f2f.Algo := ⟨Pursuit.planStrategy plan, Pursuit.planStrategy_admissible plan⟩
  refine ⟨A, trivial, trivial, trivial, fun w => ?_, ⟨Pursuit.planWorld, rfl⟩, fun w _ => ?_⟩
  · change (Pursuit.planStrategy plan).dist.expect (fun _ => T) ≤ T
    rw [Assemble.Search.SearchDistribution.expect_const]
  · show ∀ i : Fin 2, i.val ∉ w.1.faulty → ∃ t, 0 ≤ t ∧ t ≤ T ∧
      ∃ e ∈ w.1.exits, Pursuit.planRun plan w.1.hidden i t = e
    intro i _
    obtain ⟨hex, -, -, hmem⟩ := w.2.2.2.1
    obtain ⟨q, hq⟩ := Pursuit.planPick_exists plan hex
    obtain ⟨q', hq', h⟩ := Pursuit.planRun_of_pick plan hq
    refine ⟨_, ?_, hq'.2.2.2.2, _, hmem, (h i _).trans (Pursuit.pickRun_reach plan hq' i)⟩
    have := le_trans hq'.2.1 (Pursuit.pick_m_ge plan hq')
    positivity

end MobilityMatters.Survey.Evacuation.DiskTwoF2f
