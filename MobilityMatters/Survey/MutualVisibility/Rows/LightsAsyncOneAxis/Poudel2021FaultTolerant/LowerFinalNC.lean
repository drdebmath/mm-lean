module

public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgressCoreNC
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.SafetyNC
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.SeenRayNC
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.CrossLineNC
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.FinalStartNC
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.RecordNC

@[expose] public section

/-!
# Mutual visibility, Lights ASYNC one axis ([Poudel2021FaultTolerant] Lemma 5.1): an unblocked `Off` robot sees every lower line `Final` (`poudelProgNC`)

Stub of hub task #1790 (split), proved in hub task #1798.  Status: PROVED.

| source | Lean name | status |
|---|---|---|
| [Poudel2021FaultTolerant] Lemma 5.1 (f = 0), run invariant: when an `Off` robot is not blocked, every robot of a lower start line is `Final` | `lower_final` | PROVED |
| a lower start line means a strictly lower position, at every time | `lf_lower` | PROVED (helper) |
| the hidden-hider argument (inner induction on the viewing time) | `lf_inner` | PROVED (helper) |

Proof plan (strong induction on `s`; sibling pieces of #1790: `SeenRayNC.seen_ray`,
`CrossLineNC.cross_line`, `FinalStartNC.final_at_start`, `RecordNC.decided_record`,
`RecordNC.moved_record`; import their files).  Suppose `i` is `Off` and unblocked at `s` and some
robot of a lower start line is not `Final`; let `L` be the lowest such start line.
(A) Some robot of `L` is `Off`: then every robot of a higher start line is `Off` at its start
(`settled_below`/`po_all` against `SafetyNC.nc_strip`); a robot with start in `(L, start i)` is a
seen-South non-`Final` robot (`exists_seen_south_above`), else the seen highest South robot is on
`L` at its start, `Off`/`Transit`, or `Final` at its start, which `final_at_start` excludes.
(B) All of `L` left `Off`, some `j` is `Transit`: by induction (`decided_record`) every robot of a
higher start line is still `Off` (else `j` was `Final` at its decision); as in (A) `i` is on the
next line; lower lines are `Final` and below every `L` robot (`moved_record` + induction +
`nc_strip`).  `j` is hidden from `i`, the nearest hider `w` (`seen_ray`) is a moved `Final`
robot of `L`, strictly higher than `j`.  Contradiction by strong induction on the viewing time
`τ` (viewer `v` `Off`, unblocked, at its start, on `L` or above): `w` was at its start at `j`'s
snapshot `s_j` (else `nc_strip` puts `j` above `w`), so `j` moved away from `w`
(`nc_side_left/right`, `destNCσ_side`).  If `j` was at its start at `w`'s snapshot `s_w`, `w`
moved away from `j`; a viewer on `L` makes `w` no endpoint (`exists_seen_line_left/right`), a
viewer above `L` gives, by `cross_line`, a point `q ≠ start j` of `j`'s move with `start w` on
`[q, V]`, against `GeometryNC.destNCσ_sees_all` at `s_j` (rays from `seen_ray`).  Otherwise `j`
had moved at `s_w < τ`, `w` was unblocked there, so `j` was hidden from `w` by a moved `Final`
robot of `L`: recurse with viewer `w` at time `s_w`.

**Lean proof (hub task #1798).**  The proof follows the plan with one simplification: case (A)
needs no separate argument and the line `L` need not be the lowest one.  Fix any non-`Final`
robot `j` with `start j` below `start i`.  By the outer induction (`decided_record`) every robot
of a start line above `start j` is still `Off` at `s`.  Then `lf_inner` (strong induction on the
viewing time `τ ≤ s`) refutes any `Off`, unblocked viewer `v` at its start with
`start j 1 ≤ start v 1` and `j` strictly below it: `j` is not seen (else `v` is blocked), so the
nearest robot `w` towards `j` (`seen_ray`) is seen, strictly between, hence `Final`; it is not of
a higher line (those are `Off`), not of a lower line (`lf_lower`: a lower start line is a strictly
lower position at every time, by `moved_record` + `nc_strip`), and not at its start
(`final_at_start`); so `w` is a moved `Final` robot of `j`'s line and `j` has moved as well, and
the plan's case analysis on the snapshots `s_j`, `s_w` closes it.
-/

namespace MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.LowerFinalNC

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.Program MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgramNC MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.SafetySight
open MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgressCoreNC

/-- A moved robot is strictly below its start line. -/
theorem lf_moved_below {k : ℕ} (inst : PlaneInstance k) (r : RunNC k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmittedNC inst r d) (hstep : StepRule r) (t : ℕ)
    (x : Fin k) (h : r.posAt t x ≠ inst.start x) : r.posAt t x 1 < inst.start x 1 := by
  obtain ⟨s, -, σ, hR, -, hq⟩ := RecordNC.moved_record inst r d hadm hstep t x h
  exact (SafetyNC.nc_strip r hR hq h).1

/-- **A lower start line is a strictly lower position**, at every time. -/
theorem lf_lower {k : ℕ} (inst : PlaneInstance k) (r : RunNC k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmittedNC inst r d) (hstep : StepRule r) (t : ℕ)
    (x y : Fin k) (h : inst.start x 1 < inst.start y 1) : r.posAt t x 1 < r.posAt t y 1 := by
  have hs : SafetyNC.StepRuleNC r := hstep
  by_cases hy : r.posAt t y = inst.start y
  · rw [hy]
    exact lt_of_le_of_lt (SafetyNC.nc_below inst r d hadm hs t x) h
  · obtain ⟨s, hst, σ, hR, -, hq⟩ := RecordNC.moved_record inst r d hadm hstep t y hy
    have h1 := (SafetyNC.nc_strip r hR hq hy).2 x
      (lt_of_le_of_lt (SafetyNC.nc_below inst r d hadm hs s x) h)
    have h2 := SafetyNC.nc_mono_le inst r d hadm hs hst.le x
    linarith

/-- A seen robot strictly South that is not `Final` blocks. -/
theorem lf_blk {k : ℕ} {inst : PlaneInstance k} (r : RunNC k inst) (τ : ℕ) (v m : Fin k)
    (hmv : m ≠ v) (hsee : SeesOpaque (fun l => r.posAt τ l) v m)
    (h1 : r.posAt τ m 1 < inst.start v 1) (hc : colAt r τ m ≠ cFinal) :
    blocked (inst.start v) (gview (SafetyNC.ncC r τ) v) := by
  unfold blocked southL
  exact ⟨SafetyNC.ncC r τ m,
    Finset.mem_filter.2 ⟨(mem_gview _ v _).2 ⟨m, Or.inr ⟨hmv, hsee⟩, rfl⟩, h1⟩, hc⟩

/-- Robots of the line on both sides make a robot at its start no endpoint. -/
theorem lf_not_endpoint {k : ℕ} {inst : PlaneInstance k} (r : RunNC k inst) (s : ℕ)
    (w a b : Fin k) (hpw : r.posAt s w = inst.start w)
    (ha1 : r.posAt s a 1 = inst.start w 1) (ha0 : r.posAt s a 0 < inst.start w 0)
    (hb1 : r.posAt s b 1 = inst.start w 1) (hb0 : inst.start w 0 < r.posAt s b 0) :
    ¬ endpoint (inst.start w) (gview (SafetyNC.ncC r s) w) := by
  obtain ⟨m, hmw, hsee, hm1, hm0⟩ := exists_seen_line_left (fun l => r.posAt s l) w a
    (by show r.posAt s a 1 = r.posAt s w 1; rw [hpw]; exact ha1)
    (by show r.posAt s a 0 < r.posAt s w 0; rw [hpw]; exact ha0)
  obtain ⟨m', hmw', hsee', hm1', hm0'⟩ := exists_seen_line_right (fun l => r.posAt s l) w b
    (by show r.posAt s b 1 = r.posAt s w 1; rw [hpw]; exact hb1)
    (by show r.posAt s w 0 < r.posAt s b 0; rw [hpw]; exact hb0)
  have e1 : r.posAt s m 1 = inst.start w 1 := by rw [← hpw]; exact hm1
  have e0 : r.posAt s m 0 < inst.start w 0 := by rw [← hpw]; exact hm0
  have f1 : r.posAt s m' 1 = inst.start w 1 := by rw [← hpw]; exact hm1'
  have f0 : inst.start w 0 < r.posAt s m' 0 := by rw [← hpw]; exact hm0'
  unfold endpoint lineL
  intro hend
  refine hend ⟨⟨SafetyNC.ncC r s m, ?_⟩, ⟨SafetyNC.ncC r s m', ?_⟩⟩
  · refine Finset.mem_filter.2 ⟨Finset.mem_filter.2
      ⟨(mem_gview _ w _).2 ⟨m, Or.inr ⟨hmw, hsee⟩, rfl⟩, e1, ?_⟩, e0⟩
    intro (h : r.posAt s m = inst.start w)
    rw [h] at e0
    exact lt_irrefl _ e0
  · refine Finset.mem_filter.2 ⟨Finset.mem_filter.2
      ⟨(mem_gview _ w _).2 ⟨m', Or.inr ⟨hmw', hsee'⟩, rfl⟩, f1, ?_⟩, f0⟩
    intro (h : r.posAt s m' = inst.start w)
    rw [h] at f0
    exact lt_irrefl _ f0

/-- A line-mate at the decision of a move lies on the side opposite to the move. -/
theorem lf_side {k : ℕ} {inst : PlaneInstance k} (r : RunNC k inst) {s : ℕ} {σ : ℝ}
    {i : Fin k} (hR : SafetyNC.NcRec r s σ i) (l : Fin k)
    (h1 : r.posAt s l 1 = inst.start i 1) (h0 : r.posAt s l 0 ≠ inst.start i 0) :
    σ * (r.posAt s l 0 - inst.start i 0) < 0 := by
  rcases lt_or_gt_of_ne h0 with h | h
  · rw [SafetyNC.nc_side_left r hR l h1 h]
    linarith
  · rw [SafetyNC.nc_side_right r hR l h1 h]
    linarith

/-- **The hidden-hider argument**: with `j` not `Final` at `s` and every robot of a higher start
line `Off` at `s`, no `Off` unblocked viewer at a time `τ ≤ s`, on `j`'s start line or above, has
`j` strictly below it. -/
theorem lf_inner {k : ℕ} (inst : PlaneInstance k) (hinj : Function.Injective inst.start)
    (r : RunNC k inst) (d : PlaneEventCrash r) (hadm : RunAdmittedNC inst r d)
    (hstep : StepRule r) (hsafe : ∀ t, NoCollisionOn Finset.univ (r.posAt t)) (s : ℕ)
    (j : Fin k) (hjF : colAt r s j ≠ cFinal)
    (hF1 : ∀ x, inst.start j 1 < inst.start x 1 → colAt r s x = cOff) :
    ∀ τ, τ ≤ s → ∀ v, colAt r τ v = cOff →
      ¬ blocked (inst.start v) (gview (SafetyNC.ncC r τ) v) →
      inst.start j 1 ≤ inst.start v 1 → r.posAt τ j 1 < inst.start v 1 → False := by
  have hs : SafetyNC.StepRuleNC r := hstep
  have hinjt : ∀ t, Function.Injective (r.posAt t) := by
    intro t x y hxy
    by_contra h
    have ht := hsafe t
    unfold NoCollisionOn at ht
    exact ht x (Finset.mem_univ _) y (Finset.mem_univ _) h hxy
  have hoffpos : ∀ t x, colAt r t x = cOff → r.posAt t x = inst.start x :=
    fun t x h => (SafetyNC.nf_off_all inst r d hadm hs t x h).1
  intro τ
  induction τ using Nat.strong_induction_on with
  | _ τ IH =>
  intro hτ v hvoff hvnb hLv hjv
  have hpv : r.posAt τ v = inst.start v := hoffpos τ v hvoff
  have hjFτ : colAt r τ j ≠ cFinal := by
    intro h
    have hm := colour_mono inst r d hadm hstep hτ j
    rw [h] at hm
    exact hjF (pf_final_max hm)
  have hjv_ne : j ≠ v := by
    rintro rfl
    rw [hpv] at hjv
    exact lt_irrefl _ hjv
  obtain ⟨w, hwv, hsee, hwj, -⟩ :=
    SeenRayNC.seen_ray (fun l => r.posAt τ l) (hinjt τ) v j hjv_ne
  rcases hwj with hwj | hwseg
  · rw [hwj] at hsee hwv
    exact hvnb (lf_blk r τ v j hwv hsee hjv hjFτ)
  have hwseg' : r.posAt τ w ∈ openSegment ℝ (inst.start v) (r.posAt τ j) := by
    have h : r.posAt τ w ∈ openSegment ℝ (r.posAt τ v) (r.posAt τ j) := hwseg
    rw [hpv] at h
    exact h
  obtain ⟨hjw_lt, hwv_lt⟩ := openSegment_coord_lt hwseg' (i := 1) hjv
  have hwF : colAt r τ w = cFinal := by
    by_contra hc
    exact hvnb (lf_blk r τ v w hwv hsee hwv_lt hc)
  have hjw : j ≠ w := by
    intro h
    rw [h] at hjFτ
    exact hjFτ hwF
  rcases lt_trichotomy (inst.start w 1) (inst.start j 1) with hlt | heq | hgt
  · have := lf_lower inst r d hadm hstep τ w j hlt
    linarith
  rotate_left
  · have h1 := po_off_before inst r d hadm hstep hτ (hF1 w hgt)
    rw [hwF] at h1
    exact absurd h1 (by decide)
  -- `w` is a `Final` robot of `j`'s start line, strictly above `j`
  have hwm : r.posAt τ w ≠ inst.start w := by
    intro hp
    have := FinalStartNC.final_at_start inst hinj r d hadm hstep τ w hwF hp j hjw
    linarith
  have hwL := lf_moved_below inst r d hadm hstep τ w hwm
  have hjm : r.posAt τ j ≠ inst.start j := by
    intro hp
    rw [hp] at hjw_lt
    linarith
  have hjL := lf_moved_below inst r d hadm hstep τ j hjm
  obtain ⟨sj, hsj, σj, hRj, -, hqj⟩ := RecordNC.moved_record inst r d hadm hstep τ j hjm
  obtain ⟨sw, hsw, σw, hRw, hnbw, hqw⟩ := RecordNC.moved_record inst r d hadm hstep τ w hwm
  have hqj' : r.posAt τ j ∈ segment ℝ (inst.start j)
      (GeometryNC.destNCσ σj (inst.start j) (gview (SafetyNC.ncC r sj) j)) := hqj
  have hqw' : r.posAt τ w ∈ segment ℝ (inst.start w)
      (GeometryNC.destNCσ σw (inst.start w) (gview (SafetyNC.ncC r sw) w)) := hqw
  have hjside : 0 ≤ σj * (r.posAt τ j 0 - inst.start j 0) :=
    GeometryNC.destNCσ_side σj hRj.1 _ _ _ hqj'
  have hwside : 0 ≤ σw * (r.posAt τ w 0 - inst.start w 0) :=
    GeometryNC.destNCσ_side σw hRw.1 _ _ _ hqw'
  have hne0 : inst.start j 0 ≠ inst.start w 0 :=
    fun h0 => hjw (hinj (Geometry.g_ext h0 heq.symm))
  -- (a) `w` was at its start at `j`'s snapshot
  have hw_sj : r.posAt sj w = inst.start w := by
    by_contra hne
    have h1 := lf_moved_below inst r d hadm hstep sj w hne
    have h2 := (SafetyNC.nc_strip r hRj hqj hjm).2 w (by linarith)
    have h3 := SafetyNC.nc_mono_le inst r d hadm hs hsj.le w
    linarith
  have hσj : σj * (inst.start w 0 - inst.start j 0) < 0 := by
    have h := lf_side r hRj w (by rw [hw_sj]; exact heq)
      (by rw [hw_sj]; exact fun h => hne0 h.symm)
    rw [hw_sj] at h
    exact h
  -- (b) was `j` at its start at `w`'s snapshot?
  by_cases hj_sw : r.posAt sw j = inst.start j
  · have hσw : σw * (inst.start j 0 - inst.start w 0) < 0 := by
      have h := lf_side r hRw j (by rw [hj_sw]; exact heq.symm)
        (by rw [hj_sw]; exact hne0)
      rw [hj_sw] at h
      exact h
    rcases eq_or_lt_of_le hLv with hvL | hvL
    · -- the viewer is on the line: `w` was no endpoint at its decision
      have hv_sw : r.posAt sw v = inst.start v :=
        hoffpos sw v (po_off_before inst r d hadm hstep hsw.le hvoff)
      obtain ⟨t, ht0, ht1, hco⟩ := openSegment_coord hwseg'
      have hW0 := hco 0
      have hside : (inst.start v 0 < inst.start w 0 ∧ inst.start w 0 < inst.start j 0) ∨
          (inst.start j 0 < inst.start w 0 ∧ inst.start w 0 < inst.start v 0) := by
        rcases hRj.1 with h1 | h1 <;> rcases hRw.1 with h2 | h2
        · rw [h1] at hσj
          rw [h2] at hσw
          linarith
        · rw [h1] at hσj hjside
          rw [h2] at hσw hwside
          refine Or.inl ⟨?_, by linarith⟩
          by_contra hc
          replace hc := not_lt.1 hc
          nlinarith [mul_nonneg (sub_nonneg.2 ht1.le) (sub_nonneg.2 hc),
            mul_pos ht0 (sub_pos.2 (show inst.start w 0 < inst.start j 0 by linarith)),
            mul_nonneg ht0.le (show 0 ≤ r.posAt τ j 0 - inst.start j 0 by linarith)]
        · rw [h1] at hσj hjside
          rw [h2] at hσw hwside
          refine Or.inr ⟨by linarith, ?_⟩
          by_contra hc
          replace hc := not_lt.1 hc
          nlinarith [mul_nonneg (sub_nonneg.2 ht1.le) (sub_nonneg.2 hc),
            mul_pos ht0 (sub_pos.2 (show inst.start j 0 < inst.start w 0 by linarith)),
            mul_nonneg ht0.le (show 0 ≤ inst.start j 0 - r.posAt τ j 0 by linarith)]
        · rw [h1] at hσj
          rw [h2] at hσw
          linarith
      have hpw : r.posAt sw w = inst.start w := hRw.2.2.2.2
      rcases hside with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact lf_not_endpoint r sw w v j hpw (by rw [hv_sw]; linarith) (by rw [hv_sw]; exact ha)
          (by rw [hj_sw]; linarith) (by rw [hj_sw]; exact hb) hRw.2.2.1
      · exact lf_not_endpoint r sw w j v hpw (by rw [hj_sw]; linarith) (by rw [hj_sw]; exact ha)
          (by rw [hv_sw]; linarith) (by rw [hv_sw]; exact hb) hRw.2.2.1
    · -- the viewer is above the line: `cross_line` against the North cone at `j`'s snapshot
      have hW0 : σj * (r.posAt τ w 0 - inst.start w 0) ≤ 0 := by
        rcases hRj.1 with h1 | h1 <;> rcases hRw.1 with h2 | h2
        · rw [h1] at hσj
          rw [h2] at hσw
          linarith
        · rw [h1]
          rw [h2] at hwside
          linarith
        · rw [h1]
          rw [h2] at hwside
          linarith
        · rw [h1] at hσj
          rw [h2] at hσw
          linarith
      obtain ⟨q, hq, hqne, hwq⟩ := CrossLineNC.cross_line σj hRj.1 (inst.start j) (inst.start w)
        (inst.start v) (r.posAt τ j) (r.posAt τ w) heq hvL hjL hjside hσj
        (by linarith) hW0 hwseg'
      have hq' : q ∈ segment ℝ (inst.start j)
          (GeometryNC.destNCσ σj (inst.start j) (gview (SafetyNC.ncC r sj) j)) :=
        (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) hqj' hq
      have hv_sj : r.posAt sj v = inst.start v :=
        hoffpos sj v (po_off_before inst r d hadm hstep hsj.le hvoff)
      have hps : r.posAt sj j = inst.start j := hRj.2.2.2.2
      have hray : ∀ l, l ≠ j → ∃ x ∈ gview (SafetyNC.ncC r sj) j,
          x.1 ≠ inst.start j ∧ ∃ α : ℝ, 1 ≤ α ∧
            r.posAt sj l = inst.start j + α • (x.1 - inst.start j) := by
        intro l hl
        obtain ⟨m, hmj, hsm, -, α, hα, he⟩ :=
          SeenRayNC.seen_ray (fun l => r.posAt sj l) (hinjt sj) j l hl
        refine ⟨SafetyNC.ncC r sj m, (mem_gview _ j _).2 ⟨m, Or.inr ⟨hmj, hsm⟩, rfl⟩,
          ?_, α, hα, ?_⟩
        · show r.posAt sj m ≠ inst.start j
          rw [← hps]
          exact fun h => hmj (hinjt sj h)
        · show r.posAt sj l = inst.start j + α • (r.posAt sj m - inst.start j)
          rw [← hps]
          exact he
      have hwv_ne : inst.start w ≠ inst.start v := by
        intro h
        rw [h] at heq
        linarith
      have key := GeometryNC.destNCσ_sees_all σj hRj.1 (inst.start j)
        (gview (SafetyNC.ncC r sj) j) {x | x = inst.start v ∨ x = inst.start w}
        (by
          rintro x (rfl | rfl)
          · obtain ⟨y, hy, hy1, α, hα, he⟩ := hray v hjv_ne.symm
            exact ⟨y, hy, hy1, α, hα, by rw [← hv_sj]; exact he⟩
          · obtain ⟨y, hy, hy1, α, hα, he⟩ := hray w hjw.symm
            exact ⟨y, hy, hy1, α, hα, by rw [← hw_sj]; exact he⟩)
        q hq' hqne (inst.start v) (Or.inl rfl) (inst.start w) (Or.inr rfl) hwv_ne
      exact key hwq
  · -- `j` had moved at `w`'s snapshot: recurse with the viewer `w` at time `s_w`
    have h1 := lf_moved_below inst r d hadm hstep sw j hj_sw
    exact IH sw hsw (le_trans hsw.le hτ) w hRw.2.2.2.1 hnbw (le_of_eq heq.symm)
      (by linarith)

/-- **Lemma 5.1 as a run invariant**: when an `Off` robot is not blocked, every robot of a lower
start line is `Final`. -/
theorem lower_final {k : ℕ} (inst : PlaneInstance k) (hinj : Function.Injective inst.start)
    (r : RunNC k inst) (d : PlaneEventCrash r) (hadm : RunAdmittedNC inst r d)
    (hstep : StepRule r) (hsafe : ∀ t, NoCollisionOn Finset.univ (r.posAt t)) :
    ∀ s i j, colAt r s i = cOff → ¬ blocked (inst.start i) (gview (SafetyNC.ncC r s) i) →
      inst.start j 1 < inst.start i 1 → colAt r s j = cFinal := by
  have hs : SafetyNC.StepRuleNC r := hstep
  intro s
  induction s using Nat.strong_induction_on with
  | _ s IH =>
  intro i j hoff hnb hji
  by_contra hjF
  have hF1 : ∀ x, inst.start j 1 < inst.start x 1 → colAt r s x = cOff := by
    intro x hx
    by_contra hxo
    obtain ⟨sx, hsx, hxoff, -, hxnb⟩ := RecordNC.decided_record inst r d hadm hstep s x hxo
    have hjf := IH sx hsx x j hxoff hxnb hx
    have hm := colour_mono inst r d hadm hstep hsx.le j
    rw [hjf] at hm
    exact hjF (pf_final_max hm)
  exact lf_inner inst hinj r d hadm hstep hsafe s j hjF hF1 s le_rfl i hoff hnb hji.le
    (lt_of_le_of_lt (SafetyNC.nc_below inst r d hadm hs s j) hji)

end MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.LowerFinalNC
