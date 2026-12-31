module

public import MobilityMatters.Survey.MutualVisibility.Shared.ScSegY
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.SafetyDest
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.SafetySight
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgressOrder

@[expose] public section

/-!
# Mutual visibility, Lights ASYNC one axis ([Poudel2021FaultTolerant] Lemmas 5.1-5.3): the collision invariant

Stub of hub task #1727 (split), proved in hub task #1750.  Status: PROVED.

| source | Lean name | status |
| --- | --- | --- |
| [Poudel2021FaultTolerant] Lemmas 5.1-5.3: no two robots ever share a point | `safety_of_grule` | PROVED |

**No collision from the global *Compute* rule.**  The hypothesis `hstep` is the engine bridge
(`SafetyStep.compute_grule`): each *Compute* applies `grule σ` to the robot's own entry and its
global view `gview cf i`.  Everything else is read off the event semantics
(`Assemble.PlaneEvents.EState.run`: *Look* stores `s.seen`; *progress* moves to a point of the
segment to the target; *arrive* reaches the target; colours change only at a *Compute*).

Suggested invariant (check it; split further into its preservation lemmas if large).  The
*reserved set* of robot `i`: `{pos i}` when idle; `segment (pos i) y` when moving to `y`; when
holding a snapshot `(a, cf)`, the segment to the target that snapshot will give (the target is
fixed at the *Look*: `σ` and `τ` come from `a` and `cf`).  Claims: reserved sets are pairwise
disjoint; every target is not above the current position; a robot whose reserved set is not
`{pos i}` is not `Final` (`Off` holding a snapshot that moves, `Transit` moving); every robot moves
at most once (only `Off` moves, and it turns `Transit`); and the strip facts: a moving robot's set
minus its position lies strictly below its line and above every robot that was South of it at its
*Look*, on its side `σ`, while robots of its line stay on the other side.  At a *Look* that
decides a move: every robot South in sight is `Final` (else `blocked`), a highest South robot is
in sight (`SafetySight.exists_seen_south_above`), so the new set (`SafetyDest.destσ_strip`) misses
every reserved set below; line robots are on the other side (`destσ_side`,
`SafetySight.exists_seen_line_left/right`, endpoint); robots above stay above (their sets lie
above their own South robots).

**Lean proof (hub task #1750).**  The invariant used is simpler than the suggested one.
`ScInv r t`: every robot is at its start, or on the segment from its start to the destination
`ScD r s σ i = destσ σ (start i) (gview (seen s) i)` of a move decided on the snapshot of a time
`s < t` (`ScRec`: side `σ = ±1`, `sideS` when the line is seen nonempty, endpoint, `Off` and at its
start at `s`); and every target of a moving robot is its position or a point of that segment
(with the robot between its start and the target).  Consequences: no robot ever goes up
(`sc_mono_le`), every position is at most the start height (`sc_below`), a moved robot is strictly
below its start line and strictly above every robot that was South of it at `s` (`sc_strip`, via the
highest South robot in sight), and it moves on its side (`destσ_side`).  Two robots at one point:
both at their starts contradicts injective starts (`Off` robots stay at their start,
`ProgressOrder.po_all`); one moved, the other not, contradicts the strip (`sc_one`); both moved
forces, with the snapshots ordered, both starts on one line with each robot still at its start at
the other's snapshot, so each saw the other on its line and they moved to opposite sides
(`sc_side_left/right`, `sc_two_ord`).
-/

namespace MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.SafetyCore

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.Program
open MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.SafetyDest
open MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.SafetySight

/-! ## Plane facts -/

/-- On a segment whose end `b` is not above `a`, the height lies between (shared `Shared.sc_seg_y`). -/
theorem sc_seg_y {a b x : P} (hx : x ∈ segment ℝ a b) (h : b 1 ≤ a 1) :
    b 1 ≤ x 1 ∧ x 1 ≤ a 1 :=
  MobilityMatters.Survey.MutualVisibility.Shared.sc_seg_y hx h

/-! ## The move records -/

/-- The configuration seen at time `s`. -/
noncomputable def scC {k : ℕ} {inst : PlaneInstance k}
    (r : MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.Program.Run k inst)
    (s : ℕ) : Fin k → P × Fin 3 :=
  (r.state s).seen

open MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgressFacts in
/-- A move of robot `i` decided on the snapshot of time `s` with side `σ`. -/
abbrev ScRec {k : ℕ} {inst : PlaneInstance k}
    (r : MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.Program.Run k inst)
    (s : ℕ) (σ : ℝ) (i : Fin k) : Prop :=
  (σ = 1 ∨ σ = -1) ∧
  ((lineL (inst.start i) (gview (scC r s) i)).Nonempty →
    σ = sideS (inst.start i) (gview (scC r s) i)) ∧
  endpoint (inst.start i) (gview (scC r s) i) ∧
  colAt r s i = cOff ∧ r.posAt s i = inst.start i

/-- The destination of that move. -/
noncomputable def ScD {k : ℕ} {inst : PlaneInstance k}
    (r : MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.Program.Run k inst)
    (s : ℕ) (σ : ℝ) (i : Fin k) : P :=
  destσ σ (inst.start i) (gview (scC r s) i)

/-- The destination is strictly below the start. -/
theorem sc_D_lt {k : ℕ} {inst : PlaneInstance k}
    (r : MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.Program.Run k inst)
    (s : ℕ) (σ : ℝ) (i : Fin k) : ScD r s σ i 1 < inst.start i 1 := by
  unfold ScD
  rw [sd_dest1]
  have := Geometry.g_eps_pos (inst.start i) (gview (scC r s) i)
  linarith

/-- **The invariant**: positions and targets lie on the segment of a decided move. -/
abbrev ScInv {k : ℕ} {inst : PlaneInstance k}
    (r : MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.Program.Run k inst)
    (t : ℕ) : Prop :=
  ∀ i,
    (r.posAt t i = inst.start i ∨
      ∃ s, s < t ∧ ∃ σ, ScRec r s σ i ∧ r.posAt t i ∈ segment ℝ (inst.start i) (ScD r s σ i)) ∧
    (∀ y : P, (r.state t).phase i = .moving y → y = r.posAt t i ∨
      ∃ s, s < t ∧ ∃ σ, ScRec r s σ i ∧ y ∈ segment ℝ (inst.start i) (ScD r s σ i) ∧
        r.posAt t i ∈ segment ℝ (inst.start i) y)

open MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgressFacts
  MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgressOrder in
/-- One event keeps the invariant. -/
theorem sc_step {k : ℕ} (inst : PlaneInstance k) (hinj : Function.Injective inst.start)
    (r : MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.Program.Run k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted inst r d) (hstep : StepRule r) (t : ℕ)
    (H : ScInv r t) : ScInv r (t + 1) := by
  intro i
  obtain ⟨hP, hT⟩ := H i
  -- the target part
  have hT' : ∀ y : P, (r.state (t + 1)).phase i = .moving y → y = r.posAt (t + 1) i ∨
      ∃ s, s < t + 1 ∧ ∃ σ, ScRec r s σ i ∧ y ∈ segment ℝ (inst.start i) (ScD r s σ i) ∧
        r.posAt (t + 1) i ∈ segment ℝ (inst.start i) y := by
    intro y hy
    rcases pf_moving_step r t i y hy with h1 | ⟨hev, a, cf, hph⟩
    · rcases hT y h1 with h2 | ⟨s, hs, σ, hR, hyD, hpy⟩
      · have hk : r.posAt (t + 1) i = r.posAt t i :=
          pf_pos_keep r t i (fun y' hy' => by
            rw [h1] at hy'
            injection hy' with e
            rw [← e]
            exact h2)
        left
        rw [hk]
        exact h2
      · right
        refine ⟨s, by omega, σ, hR, hyD, ?_⟩
        rcases pf_pos_step r t i with h3 | ⟨y', hy', hmv⟩
        · rw [h3]
          exact hpy
        · rw [h1] at hy'
          injection hy' with e
          subst e
          rcases hmv with h4 | h4
          · exact (convex_segment _ _).segment_subset hpy (right_mem_segment ℝ _ _) h4
          · rw [h4]
            exact right_mem_segment ℝ _ _
    · obtain ⟨hp, σ, τ, hσ, hside, -, hm⟩ := hstep t i a cf hev hph
      rw [hm] at hy
      injection hy with hy'
      have hkeep : r.posAt (t + 1) i = r.posAt t i :=
        pf_pos_keep r t i (fun y' h' => by rw [hph] at h'; cases h')
      by_cases hg : (grule σ (cf i).1 (cf i).2 (gview cf i)).2 = (cf i).1
      · left
        rw [← hy', hg, pf_stop_self, hp, hkeep]
      · obtain ⟨hoff, -, -, hend, -, hD⟩ := grule_moves σ _ _ _ hg
        obtain ⟨s, hst, hcf⟩ := po_snapshot r t i a cf hph
        have hcol := pf_snap r hstep t i a cf hph
        have hoffT : colAt r t i = cOff := hcol.symm.trans hoff
        have hst_i : r.posAt t i = inst.start i :=
          ((po_all inst hinj r d hadm hstep t).1 i hoffT).1
        have hcs0 : (cf i).2 = colAt r s i := by rw [hcf]; rfl
        have hcs : colAt r s i = cOff := hcs0.symm.trans hoff
        have hps : r.posAt s i = inst.start i :=
          ((po_all inst hinj r d hadm hstep s).1 i hcs).1
        have hcfeq : cf = scC r s := hcf
        have hp1 : (cf i).1 = inst.start i := hp.trans hst_i
        right
        refine ⟨s, by omega, σ, ⟨hσ, ?_, ?_, hcs, hps⟩, ?_, ?_⟩
        · rw [← hcfeq, ← hp1]
          exact hside
        · rw [← hcfeq, ← hp1]
          exact hend
        · rw [← hy', hD]
          unfold ScD
          rw [← hcfeq, ← hp1]
          exact stopPoint_mem_segment _ _ _ _
        · rw [hkeep, hst_i]
          exact left_mem_segment ℝ _ _
  refine ⟨?_, hT'⟩
  -- the position part
  rcases pf_pos_step r t i with h | ⟨y, hy, hmv⟩
  · rw [h]
    rcases hP with h0 | ⟨s, hs, σ, hR, hq⟩
    · exact Or.inl h0
    · exact Or.inr ⟨s, by omega, σ, hR, hq⟩
  · rcases hT y hy with h1 | ⟨s, hs, σ, hR, hyD, hpy⟩
    · have hk : r.posAt (t + 1) i = r.posAt t i := by
        rcases hmv with h2 | h2
        · rw [h1, segment_same] at h2
          exact Set.mem_singleton_iff.1 h2
        · rw [h2, h1]
      rw [hk]
      rcases hP with h0 | ⟨s, hs, σ, hR, hq⟩
      · exact Or.inl h0
      · exact Or.inr ⟨s, by omega, σ, hR, hq⟩
    · right
      refine ⟨s, by omega, σ, hR, ?_⟩
      have hsub : segment ℝ (inst.start i) y ⊆ segment ℝ (inst.start i) (ScD r s σ i) :=
        (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) hyD
      rcases hmv with h2 | h2
      · exact hsub ((convex_segment _ _).segment_subset hpy (right_mem_segment ℝ _ _) h2)
      · rw [h2]
        exact hyD

open MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgressFacts
  MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgressOrder in
/-- The invariant holds at every time. -/
theorem sc_inv_all {k : ℕ} (inst : PlaneInstance k) (hinj : Function.Injective inst.start)
    (r : MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.Program.Run k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted inst r d) (hstep : StepRule r) :
    ∀ t, ScInv r t := by
  intro t
  induction t with
  | zero =>
    intro i
    exact ⟨Or.inl (po_pos_zero inst r d hadm i), fun y hy => by cases hy⟩
  | succ t ih => exact sc_step inst hinj r d hadm hstep t ih

/-! ## Consequences -/

open MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgressFacts in
/-- No robot goes up in one event. -/
theorem sc_mono {k : ℕ} (inst : PlaneInstance k) (hinj : Function.Injective inst.start)
    (r : MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.Program.Run k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted inst r d) (hstep : StepRule r) (t : ℕ)
    (i : Fin k) : r.posAt (t + 1) i 1 ≤ r.posAt t i 1 := by
  obtain ⟨-, hT⟩ := sc_inv_all inst hinj r d hadm hstep t i
  rcases pf_pos_step r t i with h | ⟨y, hy, hmv⟩
  · rw [h]
  · have hseg : r.posAt (t + 1) i ∈ segment ℝ (r.posAt t i) y := by
      rcases hmv with h2 | h2
      · exact h2
      · rw [h2]
        exact right_mem_segment ℝ _ _
    rcases hT y hy with h1 | ⟨s, -, σ, -, hyD, hpy⟩
    · rw [h1, segment_same] at hseg
      exact le_of_eq (congrArg (fun z : P => z 1) (Set.mem_singleton_iff.1 hseg))
    · have hy1 := (sc_seg_y hyD (sc_D_lt r s σ i).le).2
      have hp1 := (sc_seg_y hpy hy1).1
      exact (sc_seg_y hseg hp1).2

open MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgressFacts in
/-- No robot ever goes up. -/
theorem sc_mono_le {k : ℕ} (inst : PlaneInstance k) (hinj : Function.Injective inst.start)
    (r : MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.Program.Run k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted inst r d) (hstep : StepRule r) {t t' : ℕ}
    (h : t ≤ t') (i : Fin k) : r.posAt t' i 1 ≤ r.posAt t i 1 := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact (sc_mono inst hinj r d hadm hstep _ i).trans ih

open MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgressFacts in
/-- Every robot is at most at its start height. -/
theorem sc_below {k : ℕ} (inst : PlaneInstance k) (hinj : Function.Injective inst.start)
    (r : MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.Program.Run k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted inst r d) (hstep : StepRule r) (t : ℕ)
    (i : Fin k) : r.posAt t i 1 ≤ inst.start i 1 := by
  rcases (sc_inv_all inst hinj r d hadm hstep t i).1 with h | ⟨s, -, σ, -, hq⟩
  · rw [h]
  · exact (sc_seg_y hq (sc_D_lt r s σ i).le).2

/-- **The strip**: a moved robot is strictly below its start line and strictly above every robot
that was South of its start at the snapshot of its decision. -/
theorem sc_strip {k : ℕ} {inst : PlaneInstance k}
    (r : MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.Program.Run k inst)
    {s : ℕ} {σ : ℝ} {i : Fin k} (hR : ScRec r s σ i) {q : P}
    (hq : q ∈ segment ℝ (inst.start i) (ScD r s σ i)) (hne : q ≠ inst.start i) :
    q 1 < inst.start i 1 ∧ ∀ l, r.posAt s l 1 < inst.start i 1 → r.posAt s l 1 < q 1 := by
  have hstrip := destσ_strip σ (inst.start i) (gview (scC r s) i) q hq hne
  refine ⟨hstrip.1, fun l hl => ?_⟩
  have hps : r.posAt s i = inst.start i := hR.2.2.2.2
  obtain ⟨m, hmi, hsee, hm1, hlm⟩ := exists_seen_south_above (fun l => r.posAt s l) i l
    (by show r.posAt s l 1 < r.posAt s i 1; rw [hps]; exact hl)
  have hmem : scC r s m ∈ southL (inst.start i) (gview (scC r s) i) := by
    unfold southL
    rw [Finset.mem_filter]
    refine ⟨(mem_gview (scC r s) i _).2 ⟨m, Or.inr ⟨hmi, hsee⟩, rfl⟩, ?_⟩
    show r.posAt s m 1 < inst.start i 1
    rw [← hps]
    exact hm1
  exact lt_of_le_of_lt hlm (hstrip.2 _ hmem)

/-- A robot of the line seen to the right of a deciding robot makes it move left (`σ = -1`). -/
theorem sc_side_right {k : ℕ} {inst : PlaneInstance k}
    (r : MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.Program.Run k inst)
    {s : ℕ} {σ : ℝ} {i : Fin k} (hR : ScRec r s σ i) (l : Fin k)
    (hl1 : r.posAt s l 1 = inst.start i 1) (hl0 : inst.start i 0 < r.posAt s l 0) : σ = -1 := by
  have hps : r.posAt s i = inst.start i := hR.2.2.2.2
  obtain ⟨m, hmi, hsee, hm1, hm0⟩ := exists_seen_line_right (fun l => r.posAt s l) i l
    (by show r.posAt s l 1 = r.posAt s i 1; rw [hps]; exact hl1)
    (by show r.posAt s i 0 < r.posAt s l 0; rw [hps]; exact hl0)
  have hmline : scC r s m ∈ lineL (inst.start i) (gview (scC r s) i) := by
    unfold lineL
    rw [Finset.mem_filter]
    refine ⟨(mem_gview (scC r s) i _).2 ⟨m, Or.inr ⟨hmi, hsee⟩, rfl⟩, ?_, ?_⟩
    · show r.posAt s m 1 = inst.start i 1
      rw [← hps]
      exact hm1
    · intro h
      have h0 : (scC r s m).1 0 = inst.start i 0 := by rw [h]
      rw [← hps] at h0
      exact absurd h0 (ne_of_gt hm0)
  have hright : scC r s m ∈ (lineL (inst.start i) (gview (scC r s) i)).filter
      (fun x => inst.start i 0 < x.1 0) := by
    rw [Finset.mem_filter]
    refine ⟨hmline, ?_⟩
    show inst.start i 0 < r.posAt s m 0
    rw [← hps]
    exact hm0
  have hσ := hR.2.1 ⟨_, hmline⟩
  have hleft : ¬ ((lineL (inst.start i) (gview (scC r s) i)).filter
      (fun x => x.1 0 < inst.start i 0)).Nonempty := fun hl => hR.2.2.1 ⟨hl, ⟨_, hright⟩⟩
  rw [hσ]
  unfold sideS
  rw [ite_eq_right hleft]

/-- A robot of the line seen to the left of a deciding robot makes it move right (`σ = 1`). -/
theorem sc_side_left {k : ℕ} {inst : PlaneInstance k}
    (r : MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.Program.Run k inst)
    {s : ℕ} {σ : ℝ} {i : Fin k} (hR : ScRec r s σ i) (l : Fin k)
    (hl1 : r.posAt s l 1 = inst.start i 1) (hl0 : r.posAt s l 0 < inst.start i 0) : σ = 1 := by
  have hps : r.posAt s i = inst.start i := hR.2.2.2.2
  obtain ⟨m, hmi, hsee, hm1, hm0⟩ := exists_seen_line_left (fun l => r.posAt s l) i l
    (by show r.posAt s l 1 = r.posAt s i 1; rw [hps]; exact hl1)
    (by show r.posAt s l 0 < r.posAt s i 0; rw [hps]; exact hl0)
  have hmline : scC r s m ∈ lineL (inst.start i) (gview (scC r s) i) := by
    unfold lineL
    rw [Finset.mem_filter]
    refine ⟨(mem_gview (scC r s) i _).2 ⟨m, Or.inr ⟨hmi, hsee⟩, rfl⟩, ?_, ?_⟩
    · show r.posAt s m 1 = inst.start i 1
      rw [← hps]
      exact hm1
    · intro h
      have h0 : (scC r s m).1 0 = inst.start i 0 := by rw [h]
      rw [← hps] at h0
      exact absurd h0 (ne_of_lt hm0)
  have hleft : scC r s m ∈ (lineL (inst.start i) (gview (scC r s) i)).filter
      (fun x => x.1 0 < inst.start i 0) := by
    rw [Finset.mem_filter]
    refine ⟨hmline, ?_⟩
    show r.posAt s m 0 < inst.start i 0
    rw [← hps]
    exact hm0
  have hσ := hR.2.1 ⟨_, hmline⟩
  rw [hσ]
  unfold sideS
  rw [ite_eq_left ⟨_, hleft⟩]

/-! ## Two robots at one point -/

open MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgressFacts in
/-- A moved robot and a robot at the same point: the other robot was not South of the mover at
the mover's snapshot. -/
theorem sc_notSouth {k : ℕ} (inst : PlaneInstance k) (hinj : Function.Injective inst.start)
    (r : MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.Program.Run k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted inst r d) (hstep : StepRule r) {t s : ℕ}
    (hst : s < t) {σ : ℝ} {i j : Fin k} (hR : ScRec r s σ i)
    (hq : r.posAt t i ∈ segment ℝ (inst.start i) (ScD r s σ i)) (hne : r.posAt t i ≠ inst.start i)
    (heq : r.posAt t i = r.posAt t j) : inst.start i 1 ≤ r.posAt s j 1 := by
  by_contra hlt
  have h1 := (sc_strip r hR hq hne).2 j (not_le.1 hlt)
  have h2 := sc_mono_le inst hinj r d hadm hstep hst.le j
  rw [← heq] at h2
  linarith

open MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgressFacts in
/-- A moved robot never meets a robot at its start. -/
theorem sc_one {k : ℕ} (inst : PlaneInstance k) (hinj : Function.Injective inst.start)
    (r : MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.Program.Run k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted inst r d) (hstep : StepRule r) (t : ℕ)
    (i j : Fin k) (heq : r.posAt t i = r.posAt t j) (hi : r.posAt t i ≠ inst.start i)
    (hj : r.posAt t j = inst.start j) : False := by
  obtain ⟨s, hst, σ, hR, hq⟩ := (sc_inv_all inst hinj r d hadm hstep t i).1.resolve_left hi
  have hns := sc_notSouth inst hinj r d hadm hstep hst hR hq hi heq
  have hstr := (sc_strip r hR hq hi).1
  have hb := sc_below inst hinj r d hadm hstep s j
  rw [heq, hj] at hstr
  linarith

open MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgressFacts
  MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgressOrder in
/-- Two moved robots never meet (the snapshot of `i` not later than that of `j`). -/
theorem sc_two_ord {k : ℕ} (inst : PlaneInstance k) (hinj : Function.Injective inst.start)
    (r : MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.Program.Run k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted inst r d) (hstep : StepRule r) (t : ℕ)
    (i j : Fin k) (hij : i ≠ j) (heq : r.posAt t i = r.posAt t j)
    {si sj : ℕ} {σi σj : ℝ} (hsi : si < t) (hsj : sj < t) (hle : si ≤ sj)
    (hRi : ScRec r si σi i) (hRj : ScRec r sj σj j)
    (hqi : r.posAt t i ∈ segment ℝ (inst.start i) (ScD r si σi i))
    (hqj : r.posAt t j ∈ segment ℝ (inst.start j) (ScD r sj σj j))
    (hi : r.posAt t i ≠ inst.start i) (hj : r.posAt t j ≠ inst.start j) : False := by
  have hns_i := sc_notSouth inst hinj r d hadm hstep hsi hRi hqi hi heq
  have hns_j := sc_notSouth inst hinj r d hadm hstep hsj hRj hqj hj heq.symm
  -- `j` was `Off`, hence at its start, at the snapshot of `i`
  have hjoff : colAt r si j = cOff := po_off_before inst r d hadm hstep hle hRj.2.2.2.1
  have hjsi : r.posAt si j = inst.start j := ((po_all inst hinj r d hadm hstep si).1 j hjoff).1
  have hbi := sc_below inst hinj r d hadm hstep sj i
  rw [hjsi] at hns_i
  -- one line
  have hline : inst.start i 1 = inst.start j 1 := by linarith
  have hisj1 : r.posAt sj i 1 = inst.start i 1 := by linarith
  have hisj : r.posAt sj i = inst.start i := by
    by_contra hne
    obtain ⟨s', -, σ', hR', hq'⟩ :=
      (sc_inv_all inst hinj r d hadm hstep sj i).1.resolve_left hne
    have := (sc_strip r hR' hq' hne).1
    linarith
  have hx : inst.start i 0 ≠ inst.start j 0 := by
    intro h0
    exact hij (hinj (Geometry.g_ext h0 hline))
  have hsidei := destσ_side σi hRi.1 (inst.start i) (gview (scC r si) i) _ hqi
  have hsidej := destσ_side σj hRj.1 (inst.start j) (gview (scC r sj) j) _ hqj
  rw [← heq] at hsidej
  rcases lt_or_gt_of_ne hx with hlt | hlt
  · have h1 : σi = -1 := sc_side_right r hRi j (by rw [hjsi]; exact hline.symm)
      (by rw [hjsi]; exact hlt)
    have h2 : σj = 1 := sc_side_left r hRj i (by rw [hisj]; exact hline)
      (by rw [hisj]; exact hlt)
    rw [h1] at hsidei
    rw [h2] at hsidej
    linarith
  · have h1 : σi = 1 := sc_side_left r hRi j (by rw [hjsi]; exact hline.symm)
      (by rw [hjsi]; exact hlt)
    have h2 : σj = -1 := sc_side_right r hRj i (by rw [hisj]; exact hline)
      (by rw [hisj]; exact hlt)
    rw [h1] at hsidei
    rw [h2] at hsidej
    linarith

open MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgressFacts
  MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgressOrder in
/-- **No two robots at one point.** -/
theorem sc_pair {k : ℕ} (inst : PlaneInstance k) (hinj : Function.Injective inst.start)
    (r : MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.Program.Run k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted inst r d) (hstep : StepRule r) (t : ℕ)
    (i j : Fin k) (hij : i ≠ j) (heq : r.posAt t i = r.posAt t j) : False := by
  by_cases hi : r.posAt t i = inst.start i
  · by_cases hj : r.posAt t j = inst.start j
    · exact hij (hinj (hi.symm.trans (heq.trans hj)))
    · exact sc_one inst hinj r d hadm hstep t j i heq.symm hj hi
  · by_cases hj : r.posAt t j = inst.start j
    · exact sc_one inst hinj r d hadm hstep t i j heq hi hj
    · obtain ⟨si, hsi, σi, hRi, hqi⟩ :=
        (sc_inv_all inst hinj r d hadm hstep t i).1.resolve_left hi
      obtain ⟨sj, hsj, σj, hRj, hqj⟩ :=
        (sc_inv_all inst hinj r d hadm hstep t j).1.resolve_left hj
      rcases le_total si sj with hle | hle
      · exact sc_two_ord inst hinj r d hadm hstep t i j hij heq hsi hsj hle hRi hRj hqi hqj hi hj
      · exact sc_two_ord inst hinj r d hadm hstep t j i (Ne.symm hij) heq.symm hsj hsi hle hRj hRi
          hqj hqi hj hi

/-- The proof of `safety_of_grule`. -/
theorem sc_main {k : ℕ} (inst : PlaneInstance k) (hinj : Function.Injective inst.start)
    (r : MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.Program.Run k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted inst r d)
    (hstep : MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgressFacts.StepRule r) :
    ∀ t, NoCollisionOn Finset.univ (r.posAt t) := by
  intro t
  unfold NoCollisionOn
  intro i _ j _ hij heq
  exact sc_pair inst hinj r d hadm hstep t i j hij heq

/-- **No collision** on an admitted event run whose *Compute* events follow `grule`. -/
theorem safety_of_grule {k : ℕ} (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start)
    (r : MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.Program.Run k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted inst r d)
    (hstep : ∀ t i a (cf : Fin k → P × Fin 3), r.ev t = .compute i →
      (r.state t).phase i = .looked a cf →
      (cf i).1 = r.posAt t i ∧
      ∃ σ τ : ℝ, (σ = 1 ∨ σ = -1) ∧ ((lineL (cf i).1 (gview cf i)).Nonempty →
          σ = sideS (cf i).1 (gview cf i)) ∧
        ((r.state (t + 1)).conf i).1.2 = (grule σ (cf i).1 (cf i).2 (gview cf i)).1 ∧
        (r.state (t + 1)).phase i =
          .moving (stopPoint (cf i).1 (grule σ (cf i).1 (cf i).2 (gview cf i)).2 τ 1)) :
    ∀ t, NoCollisionOn Finset.univ (r.posAt t) := by
  have _hk := hk
  exact sc_main inst hinj r d hadm hstep

end MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.SafetyCore
