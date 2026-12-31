module

public import MobilityMatters.Assemble.Search.ComposeFacts
public import MobilityMatters.Assemble.Search.Assumptions.Model.Communication.F2f
public import MobilityMatters.Assemble.Search.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.Search.Assumptions.Model.Speeds.Equal
public import MobilityMatters.Techniques.Trajectories.UnitSpeed

@[expose] public section

/-!
# Face-to-face pursuit and return: one plan lemma for the polygon domains

Hub task #650: the shared core of the two face-to-face evacuation rows of
[Chuangpishit2020Triangles] -- the equilateral triangle (#439,
`Lemmas/TriangleTwoF2fPursuit.lean`) and the unit square (#438, `Rows/SquareTwoF2f.lean`) -- and
of the disk instance (#579, `Lemmas/DiskTwoF2fPursuit.lean`, which keeps its own copy and is not
edited by this task).

A **meeting plan** `Plan D Exit s₀ T` is the data the paper's *Equal-Travel with Detours* strategy
needs: two exit-independent unit-speed baselines `base 0`, `base 1` from the common start `s₀`,
inside the domain `D`, and, for every exit `p` (`Exit p`), a robot `i` at `p` at the time `s` and a
time `m` at which the other robot `j`, still on its baseline, can be reached from `p`
(`dist p (base j m) ≤ m - s`), early enough that both walk back to `p` by `T`. The finder walks to
`base j m`, waits there until `m` (the face-to-face meeting), and both return to `p`.

The **pursuit-and-return theorem** `pursuit_and_return` gives, for every `Parts` whose model facts
are the face-to-face, fault-free, equal-speed readings of an evacuation model with two robots and
one exit, an admissible strategy (`planStrategy plan`) whose every robot is at an exit by `T` on
every well-formed instance. What differs between the domains -- the domain set `D`, its exit
predicate `Exit`, the start `s₀`, the convexity of `D`, `Exit p → p ∈ D`, and the domain condition
`P.domain.ok` -- is a parameter. It proves no generated row and imports no row file.

| Source | Lean name | Status |
|---|---|---|
| [Chuangpishit2020Triangles] §3.2.2 and §4.2.1, Equal-Travel with Detours | `Plan`, `planStrategy`, `pursuit_and_return` | DEFINED / PROVED (lemma module: states no row) |
-/

namespace MobilityMatters.Survey.Evacuation.Lemmas.F2fPlan

open MobilityMatters.Formalization MobilityMatters.Search

/-- A point of the plane. -/
abbrev Pt := EuclideanSpace ℝ (Fin 2)

/-- A **meeting plan** for two face-to-face robots in the domain `D`, from the common start `s₀`,
with the absolute deadline `T`: exit-independent unit-speed baselines inside `D`, and for every
exit `p` of the boundary a robot `i` at `p` at the time `s` and a time `m` at which the other robot
`j`, still on its baseline, can be reached from `p` (`dist ≤ m - s`) early enough that both walk
back to `p` by `T`. -/
structure Plan (D : Set Pt) (Exit : Pt → Prop) (s₀ : Pt) (T : ℝ) where
  base : Fin 2 → ℝ → Pt
  start : ∀ i, base i 0 = s₀
  speed : ∀ i, SpeedBounded 1 (base i)
  inside : ∀ i t, 0 ≤ t → base i t ∈ D
  pickup : ∀ p : Pt, Exit p →
    ∃ i j : Fin 2, i ≠ j ∧ ∃ s m : ℝ, 0 ≤ s ∧ base i s = p ∧
      dist p (base j m) ≤ m - s ∧ m + dist p (base j m) ≤ T

/-- The data `(i, j, s, m)` of a pickup of the exit `p`. -/
def PlanPick {D : Set Pt} {Exit : Pt → Prop} {s₀ : Pt} {T : ℝ} (plan : Plan D Exit s₀ T)
    (p : Pt) (q : Fin 2 × Fin 2 × ℝ × ℝ) : Prop :=
  q.1 ≠ q.2.1 ∧ 0 ≤ q.2.2.1 ∧ plan.base q.1 q.2.2.1 = p ∧
    dist p (plan.base q.2.1 q.2.2.2) ≤ q.2.2.2 - q.2.2.1 ∧
      q.2.2.2 + dist p (plan.base q.2.1 q.2.2.2) ≤ T

/-- Every exit `p` of the plan has pickup data. From `plan.pickup p hp`, the finder `i`, the other robot `j`, the discovery time `s` and the meeting time `m` are packaged as the single tuple `q = (i, j, s, m)`, and the conclusion is `PlanPick plan p q`: `i ≠ j`, `0 ≤ s`, `plan.base i s = p`, `dist p (plan.base j m) ≤ m - s`, and `m + dist p (plan.base j m) ≤ T`. -/
theorem planPick_exists {D : Set Pt} {Exit : Pt → Prop} {s₀ : Pt} {T : ℝ}
    (plan : Plan D Exit s₀ T) {p : Pt} (hp : Exit p) : ∃ q, PlanPick plan p q := by
  obtain ⟨i, j, hij, s, m, hs, hi, hd, hT⟩ := plan.pickup p hp
  exact ⟨(i, j, s, m), hij, hs, hi, hd, hT⟩

/-- The motion of robot `k` for the pickup `q` of the exit `p`. -/
noncomputable def pickRun {D : Set Pt} {Exit : Pt → Prop} {s₀ : Pt} {T : ℝ}
    (plan : Plan D Exit s₀ T) (p : Pt) (q : Fin 2 × Fin 2 × ℝ × ℝ) (k : Fin 2) : ℝ → Pt :=
  if k = q.1 then
    EvacuationRows.Split.glue q.2.2.1 (plan.base k)
      (EvacuationRows.Split.glue (q.2.2.2 - q.2.2.1)
        (EvacuationRows.Split.go p (plan.base q.2.1 q.2.2.2))
        (EvacuationRows.Split.go (plan.base q.2.1 q.2.2.2) p))
  else
    EvacuationRows.Split.glue q.2.2.2 (plan.base k)
      (EvacuationRows.Split.go (plan.base k q.2.2.2) p)

/-- The motion of robot `k` when the exit is `p`. -/
noncomputable def planRun {D : Set Pt} {Exit : Pt → Prop} {s₀ : Pt} {T : ℝ}
    (plan : Plan D Exit s₀ T) (p : Pt) (k : Fin 2) (t : ℝ) : Pt := by
  classical
  exact if h : ∃ q, PlanPick plan p q then pickRun plan p h.choose k t else plan.base k t

/-- The pursuit protocol as a strategy. -/
noncomputable def planStrategy {D : Set Pt} {Exit : Pt → Prop} {s₀ : Pt} {T : ℝ}
    (plan : Plan D Exit s₀ T) : Assemble.Search.SearchStrategy where
  k := 2
  speed := fun _ => 1
  senders := ∅
  coins := fun _ => 0
  γ := fun w _ i t => planRun plan w.hidden i t
  T := T
  reports := fun w i t => if planRun plan w.hidden i t = w.hidden then some w.hidden else none

/-- The baseline `plan.base k` of robot `k` is `EvacuationRows.Split.Lip1`, i.e. 1-Lipschitz. This is the `Lip1` form of the plan hypothesis `plan.speed k` (`SpeedBounded 1 (plan.base k)`). -/
theorem base_lip1 {D : Set Pt} {Exit : Pt → Prop} {s₀ : Pt} {T : ℝ}
    (plan : Plan D Exit s₀ T) (k : Fin 2) : EvacuationRows.Split.Lip1 (plan.base k) := by
  intro s t hs hst
  have := plan.speed k s t hs hst
  linarith

/-- For pickup data `hq : PlanPick plan p q`, the discovery time `q.2.2.1` does not exceed the meeting time `q.2.2.2`. This follows from the reachability clause `dist p (plan.base q.2.1 q.2.2.2) ≤ q.2.2.2 - q.2.2.1` of `PlanPick` together with the nonnegativity of the distance. -/
theorem pick_m_ge {D : Set Pt} {Exit : Pt → Prop} {s₀ : Pt} {T : ℝ}
    (plan : Plan D Exit s₀ T) {p : Pt} {q : Fin 2 × Fin 2 × ℝ × ℝ}
    (hq : PlanPick plan p q) : q.2.2.1 ≤ q.2.2.2 := by
  have := hq.2.2.2.1
  have := dist_nonneg (x := p) (y := plan.base q.2.1 q.2.2.2)
  linarith

/-- For pickup data `hq : PlanPick plan p q`, the motion `pickRun plan p q k` of every robot `k` is `EvacuationRows.Split.Lip1`. The glued baseline and straight-line `go` pieces are each 1-Lipschitz, and the glue points match because `q.2.2.1 ≤ q.2.2.2` (see `pick_m_ge`) and the finder is at `p` at time `q.2.2.1`. -/
theorem pickRun_lip {D : Set Pt} {Exit : Pt → Prop} {s₀ : Pt} {T : ℝ}
    (plan : Plan D Exit s₀ T) {p : Pt} {q : Fin 2 × Fin 2 × ℝ × ℝ} (hq : PlanPick plan p q)
    (k : Fin 2) : EvacuationRows.Split.Lip1 (pickRun plan p q k) := by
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

/-- The two cases of the definition of `planRun plan p`. If no `q` satisfies `PlanPick plan p q`, then `planRun plan p k t = plan.base k t` for all `k` and `t`. Otherwise, for a chosen witness `q` with `PlanPick plan p q`, `planRun plan p k t = pickRun plan p q k t` for all `k` and `t`. -/
theorem planRun_cases {D : Set Pt} {Exit : Pt → Prop} {s₀ : Pt} {T : ℝ}
    (plan : Plan D Exit s₀ T) (p : Pt) :
    (∀ k t, planRun plan p k t = plan.base k t) ∨
      ∃ q, PlanPick plan p q ∧ ∀ k t, planRun plan p k t = pickRun plan p q k t := by
  by_cases h : ∃ q, PlanPick plan p q
  · exact Or.inr ⟨h.choose, h.choose_spec, fun k t => by unfold planRun; rw [dite_eq_left h]⟩
  · exact Or.inl fun k t => by unfold planRun; rw [dite_eq_right h]

/-- If some `q₀` satisfies `PlanPick plan p q₀`, then `planRun plan p` agrees with `pickRun plan p q` for some witness `q` with `PlanPick plan p q`. The witness `q` is the one chosen by the definition of `planRun`, so it need not be `q₀` itself. -/
theorem planRun_of_pick {D : Set Pt} {Exit : Pt → Prop} {s₀ : Pt} {T : ℝ}
    (plan : Plan D Exit s₀ T) {p : Pt} {q₀ : Fin 2 × Fin 2 × ℝ × ℝ}
    (h₀ : PlanPick plan p q₀) :
    ∃ q, PlanPick plan p q ∧ ∀ k t, planRun plan p k t = pickRun plan p q k t := by
  have h : ∃ q, PlanPick plan p q := ⟨q₀, h₀⟩
  exact ⟨h.choose, h.choose_spec, fun k t => by unfold planRun; rw [dite_eq_left h]⟩

/-- The motion `planRun plan p k` of robot `k` for the exit `p` is `EvacuationRows.Split.Lip1`. By `planRun_cases`, `planRun plan p k` is either the baseline `plan.base k` (see `base_lip1`) or a pickup motion `pickRun plan p q k` (see `pickRun_lip`). -/
theorem planRun_lip {D : Set Pt} {Exit : Pt → Prop} {s₀ : Pt} {T : ℝ}
    (plan : Plan D Exit s₀ T) (p : Pt) (k : Fin 2) :
    EvacuationRows.Split.Lip1 (planRun plan p k) := by
  rcases planRun_cases plan p with h | ⟨q, hq, h⟩
  · have : planRun plan p k = plan.base k := funext (h k)
    rw [this]; exact base_lip1 plan k
  · have : planRun plan p k = pickRun plan p q k := funext (h k)
    rw [this]; exact pickRun_lip plan hq k

/-- Before the discovery time, the pickup motion is still the baseline. For pickup data `hq : PlanPick plan p q`, robot `k` and time `t ≤ q.2.2.1`, `pickRun plan p q k t = plan.base k t`: both the finder and the other robot are still on their baselines, since `q.2.2.1 ≤ q.2.2.2`. -/
theorem pickRun_before {D : Set Pt} {Exit : Pt → Prop} {s₀ : Pt} {T : ℝ}
    (plan : Plan D Exit s₀ T) {p : Pt} {q : Fin 2 × Fin 2 × ℝ × ℝ} (hq : PlanPick plan p q)
    (k : Fin 2) {t : ℝ} (ht : t ≤ q.2.2.1) : pickRun plan p q k t = plan.base k t := by
  have hsm := pick_m_ge plan hq
  unfold pickRun
  split_ifs
  · exact EvacuationRows.Split.glue_before _ _ ht
  · exact EvacuationRows.Split.glue_before _ _ (by linarith)

/-- Every robot starts at the common start `s₀`: `planRun plan p k 0 = s₀` for every exit `p` and robot `k`. In the baseline case this is `plan.start`; in the pickup case it follows from `pickRun_before` at time `0 ≤ q.2.2.1` and then `plan.start`. -/
theorem planRun_zero {D : Set Pt} {Exit : Pt → Prop} {s₀ : Pt} {T : ℝ}
    (plan : Plan D Exit s₀ T) (p : Pt) (k : Fin 2) : planRun plan p k 0 = s₀ := by
  rcases planRun_cases plan p with h | ⟨q, hq, h⟩
  · rw [h, plan.start]
  · rw [h, pickRun_before plan hq k hq.2.1, plan.start]

/-- The motion stays inside the domain `D`. Assuming `hD : Convex ℝ D`, `hp : p ∈ D`, and `0 ≤ t`, `planRun plan p k t ∈ D`. In the baseline case this is `plan.inside`; in the pickup case the straight-line `go` pieces join points of `D` (the exit `p` and `plan.base q.2.1 q.2.2.2`, which is in `D` by `plan.inside` at time `q.2.2.2 ≥ q.2.2.1`), so convexity keeps them in `D`. -/
theorem planRun_mem {D : Set Pt} {Exit : Pt → Prop} {s₀ : Pt} {T : ℝ}
    (plan : Plan D Exit s₀ T) (hD : Convex ℝ D) {p : Pt} (hp : p ∈ D) (k : Fin 2) (t : ℝ)
    (ht : 0 ≤ t) : planRun plan p k t ∈ D := by
  rcases planRun_cases plan p with h | ⟨q, hq, h⟩
  · rw [h]; exact plan.inside k t ht
  · rw [h]
    have hX : plan.base q.2.1 q.2.2.2 ∈ D :=
      plan.inside _ _ (le_trans hq.2.1 (pick_m_ge plan hq))
    unfold pickRun
    split_ifs
    · refine EvacuationRows.Split.glue_mem (fun t ht => plan.inside _ t ht) (fun t _ => ?_) t ht
      unfold EvacuationRows.Split.glue
      split_ifs
      · exact EvacuationRows.Split.go_mem hD hp hX _
      · exact EvacuationRows.Split.go_mem hD hX hp _
    · exact EvacuationRows.Split.glue_mem (fun t ht => plan.inside _ t ht)
        (fun t _ => EvacuationRows.Split.go_mem hD (plan.inside _ _
          (le_trans hq.2.1 (pick_m_ge plan hq))) hp _) t ht

/-- At the meeting time `m` the finder is at `X = base j m`. -/
theorem pickRun_finder_meet {D : Set Pt} {Exit : Pt → Prop} {s₀ : Pt} {T : ℝ}
    (plan : Plan D Exit s₀ T) {p : Pt} {q : Fin 2 × Fin 2 × ℝ × ℝ} (hq : PlanPick plan p q) :
    pickRun plan p q q.1 q.2.2.2 = plan.base q.2.1 q.2.2.2 := by
  have hsm := pick_m_ge plan hq
  obtain ⟨-, -, hi, hd, -⟩ := hq
  unfold pickRun
  rw [ite_eq_left rfl]
  have e : q.2.2.2 = q.2.2.1 + (q.2.2.2 - q.2.2.1) := by ring
  rw [e, EvacuationRows.Split.glue_after _ (by linarith), ← e,
    EvacuationRows.Split.glue_before _ _ le_rfl, EvacuationRows.Split.go_reach _ _ hd]
  rw [EvacuationRows.Split.glue_before _ _ (by linarith), EvacuationRows.Split.go_zero, hi]

/-- Of two robots, the one that is not the finder is the other one. -/
theorem other_eq {i j k : Fin 2} (hij : i ≠ j) (hki : k ≠ i) : k = j := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all

/-- Both robots are at the exit at `m + dist p X`. -/
theorem pickRun_reach {D : Set Pt} {Exit : Pt → Prop} {s₀ : Pt} {T : ℝ}
    (plan : Plan D Exit s₀ T) {p : Pt} {q : Fin 2 × Fin 2 × ℝ × ℝ} (hq : PlanPick plan p q)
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

/-- **The news**: a robot off its baseline has met the finder after its discovery. -/
theorem planRun_news {D : Set Pt} {Exit : Pt → Prop} {s₀ : Pt} {T : ℝ}
    (plan : Plan D Exit s₀ T) (p : Pt) (k : Fin 2) (t : ℝ)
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
    rw [ite_eq_right (by rw [← other_eq hq.1 hk]; exact hk), EvacuationRows.Split.glue_before _ _ le_rfl]

/-- **The pursuit-and-return theorem.** A meeting plan gives an admissible strategy of the parts
`P` -- face to face, fault-free, equal speeds, two robots, one exit, the start of the goal -- and on
every well-formed instance every robot is at an exit by the deadline `T`. The domain facts the
model supplies are the hypotheses `hdom` (the domain condition of `P`), the convexity of `D` and
`Exit p → p ∈ D`. -/
theorem pursuit_and_return {D : Set Pt} {Exit : Pt → Prop} {s₀ : Pt} {T : ℝ}
    (hD : Convex ℝ D) (hfront : ∀ {p : Pt}, Exit p → p ∈ D) (plan : Plan D Exit s₀ T)
    {P : Assemble.Search.Compose.Parts}
    (hdom : ∀ w, Assemble.Search.Compose.WellFormed P w →
      Exit w.hidden ∧ w.domain = D ∧ w.hidden ∈ w.exits ∧ w.start = s₀)
    (hc : P.communication = MobilityMatters.Assemble.Search.Assumptions.Model.Communication.F2f.meaning)
    (hf : P.faults = MobilityMatters.Assemble.Search.Assumptions.Model.Faults.None.meaning)
    (hs : P.speeds = MobilityMatters.Assemble.Search.Assumptions.Model.Speeds.Equal.meaning)
    (hk : P.robots.ok 2)
    (hstart : P.goal.startOk = MobilityMatters.Assemble.Search.Assumptions.Goal.commonStart)
    (hcoins : P.algorithm.AdmitsCoinFree) :
    Assemble.Search.Compose.Admissible P (planStrategy plan) ∧
      ∀ (w : MobilityMatters.Assemble.Search.SearchInstance), Assemble.Search.Compose.WellFormed P w → ∀ i : Fin 2,
        i.val ∉ w.faulty →
          ∃ t, 0 ≤ t ∧ t ≤ T ∧ ∃ e ∈ w.exits, planRun plan w.hidden i t = e := by
  constructor
  · refine ⟨hk, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro w hw
      rw [hstart]
      intro r i
      rw [(hdom w hw).2.2.2]
      exact planRun_zero plan w.hidden i
    · intro w _
      rw [hs]
      exact fun i => (planRun_lip plan _ i).speedBounded
    · intro w hw r i t ht
      obtain ⟨hex, hD', -, -⟩ := hdom w hw
      rw [hD']
      exact planRun_mem plan hD (hfront hex) i t ht
    · intro w w' _ _
      unfold Assemble.Search.Compose.CommOk
      rw [hf, hc]
      intro _ r i s hne
      have hne' : planRun plan w.hidden i s ≠ planRun plan w'.hidden i s := hne
      by_cases h1 : planRun plan w.hidden i s = plan.base i s
      · have h2 : planRun plan w'.hidden i s ≠ plan.base i s := fun h2 => hne' (h1.trans h2.symm)
        obtain ⟨j, u, hu0, hus, hff, v, hv0, hvu, hv⟩ := planRun_news plan _ i s h2
        exact ⟨j, u, hu0, hus, Or.inr ⟨hff, v, hv0, hvu, hv⟩⟩
      · obtain ⟨j, u, hu0, hus, hff, v, hv0, hvu, hv⟩ := planRun_news plan _ i s h1
        exact ⟨j, u, hu0, hus, Or.inl ⟨hff, v, hv0, hvu, hv⟩⟩
    · intro w _
      rw [hf]
      intro i
      exact Assemble.Search.reports_reliable (fun _ _ => rfl) i
    · exact hcoins _ (fun _ _ _ _ _ => rfl)
    · rw [hs]
      intro _ i
      rfl
  · intro w hw i _
    obtain ⟨hex, -, hmem, -⟩ := hdom w hw
    obtain ⟨q, hq⟩ := planPick_exists plan hex
    obtain ⟨q', hq', h⟩ := planRun_of_pick plan hq
    refine ⟨_, ?_, hq'.2.2.2.2, _, hmem, (h i _).trans (pickRun_reach plan hq' i)⟩
    have := le_trans hq'.2.1 (pick_m_ge plan hq')
    positivity

end MobilityMatters.Survey.Evacuation.Lemmas.F2fPlan
