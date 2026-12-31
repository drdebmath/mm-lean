module

public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgressFacts

@[expose] public section

/-!
# Mutual visibility, Lights ASYNC one axis ([Poudel2021FaultTolerant] Lemmas 5.1-5.4): settled robots lie below the waiting ones

Stub of hub task #1728 (split), proved in hub task #1760.  Status: PROVED.

| source | Lean name | status |
| --- | --- | --- |
| [Poudel2021FaultTolerant] §5 (Lemmas 5.1-5.4): settled robots are strictly South of every `Off` robot | `settled_below` | PROVED |

**The order invariant.**  At every time, a robot that is not `Off` and is not on its way to a
different target (`Transit` robots that have not arrived are excepted) is strictly South of every
`Off` robot.  Proof idea (induction over the events, with a companion fact on held snapshots):
`Off` robots never move (only `Off` robots move, and they turn `Transit` at that *Compute*); a
robot that decides to move saw no robot South that is not `Final` (else `blocked`), and a
highest robot South of it is in sight (`SafetySight.exists_seen_south_above`), so with the
invariant at its *Look* no `Off` robot is South of its start; its target lies strictly below its
start (`SafetyDest.destσ_strip`, `stopPoint` with minimum `1`); a robot that turns `Final`
without moving saw no robot South and none on its line (`exists_seen_line_left/right`), so with
injective starts it is the only lowest robot.  Usable by the safety core (#1750) as well.

Lean proof: `POInv r t` bundles three facts at time `t`: every `Off` robot stands at its start and,
if moving, targets its own position; every settled non-`Off` robot is strictly South of every
`Off` robot; every moving non-`Off` robot targets a point strictly South of every `Off` robot.
`po_step` proves it at `t + 1` from all earlier times (strong induction, `po_all`): a held snapshot
is the configuration at an earlier time (`po_snapshot`), where the invariant gives the order
facts (`po_key`, `po_line`); the rule's branches for an `Off` robot are `po_grule_off`; a moving
robot keeps its target or reaches it (`po_moving_next`).
-/

namespace MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgressOrder

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.Program
open MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgressFacts

/-! ## Small facts -/

export MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgressShared (po_off_min po_stop_ne po_key po_line po_moving_next)

/-- A robot `Off` at time `t` was `Off` at every earlier time. -/
theorem po_off_before {k : ℕ} (inst : PlaneInstance k)
    (r : MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.Program.Run k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted inst r d) (hstep : StepRule r) {s t : ℕ}
    (hst : s ≤ t) {j : Fin k} (h : colAt r t j = cOff) : colAt r s j = cOff := by
  have h2 := colour_mono inst r d hadm hstep hst j
  rw [h] at h2
  exact po_off_min h2

/-- Every robot starts at its start position. -/
theorem po_pos_zero {k : ℕ} (inst : PlaneInstance k)
    (r : MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.Program.Run k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted inst r d) (j : Fin k) :
    r.posAt 0 j = inst.start j := by
  obtain ⟨h0, -⟩ := hadm
  show (r.c₀ j).1.1 = _
  rw [h0]
  rfl

open MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.SafetyDest in
/-- The destination of a move is not the start point. -/
theorem po_dest_ne (σ : ℝ) (p : P) (O : Finset (P × Fin 3)) : destσ σ p O ≠ p := by
  intro h
  have h1 : destσ σ p O 1 = p 1 := by rw [h]
  rw [sd_dest1] at h1
  have := Geometry.g_eps_pos p O
  linarith

open MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.SafetyDest in
/-- **The branches of `grule` for an `Off` robot that changes colour**: it is not blocked, and it
either turns `Final` in place (no robot seen on its line or South) or moves to `destσ`. -/
theorem po_grule_off (σ : ℝ) (p : P) (O : Finset (P × Fin 3)) (h : (grule σ p cOff O).1 ≠ cOff) :
    ¬ blocked p O ∧ (((grule σ p cOff O).2 = p ∧ ¬ (lineL p O).Nonempty ∧
      ¬ (southL p O).Nonempty) ∨ (grule σ p cOff O).2 = destσ σ p O) := by
  have h1 : ¬ cOff = cFinal := by decide
  have h2 : ¬ cOff = cTransit := by decide
  unfold grule at h ⊢
  rw [ite_eq_right h1, ite_eq_right h2] at h ⊢
  by_cases hb : blocked p O
  · rw [ite_eq_left hb] at h
    exact (h rfl).elim
  · rw [ite_eq_right hb] at h ⊢
    refine ⟨hb, ?_⟩
    by_cases hn : ¬ (lineL p O).Nonempty ∧ ¬ (southL p O).Nonempty
    · rw [ite_eq_left hn]
      exact Or.inl ⟨rfl, hn⟩
    · rw [ite_eq_right hn] at h ⊢
      by_cases he : endpoint p O
      · rw [ite_eq_left he]
        exact Or.inr rfl
      · rw [ite_eq_right he] at h
        exact (h rfl).elim

/-! ## Events -/

/-- The same, on the runs of the program. -/
theorem po_moving_next_run {k : ℕ} {inst : PlaneInstance k}
    (r : MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.Program.Run k inst)
    (t : ℕ) (j : Fin k) (y0 : P) (h : (r.state t).phase j = .moving y0) :
    (r.state (t + 1)).phase j = .moving y0 ∨ r.posAt (t + 1) j = y0 :=
  po_moving_next (alg := PlaneAlgo.algorithm axes_lights_async_one_axis ((poudelProg.run k).at inst.pattern))
    (paths := Assemble.PlaneEvents.planePaths axes_lights_async_one_axis
      ((poudelProg.run k).at inst.pattern))
    (r.state t) (r.adv t) (r.ev t) j y0 h

/-- **A held snapshot is the configuration at an earlier time.** -/
theorem po_snapshot {k : ℕ} {inst : PlaneInstance k}
    (r : MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.Program.Run k inst) :
    ∀ t i a (cf : Fin k → P × Fin 3), (r.state t).phase i = .looked a cf →
      ∃ s < t, cf = (r.state s).seen := by
  intro t
  induction t with
  | zero =>
    intro i a cf h
    cases h
  | succ t ih =>
    intro i a cf h
    rcases pf_looked_step r t i a cf h with h1 | h1
    · obtain ⟨s, hs, hcf⟩ := ih i a cf h1
      exact ⟨s, by omega, hcf⟩
    · exact ⟨t, by omega, h1⟩

/-! ## The invariant -/

/-- The order invariant at time `t`, with its two companions. -/
def POInv {k : ℕ} {inst : PlaneInstance k}
    (r : MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.Program.Run k inst)
    (t : ℕ) : Prop :=
  (∀ j, colAt r t j = cOff → r.posAt t j = inst.start j ∧
    ∀ y : P, (r.state t).phase j = .moving y → y = r.posAt t j) ∧
  (∀ i j, colAt r t i ≠ cOff → colAt r t j = cOff →
    (∀ y : P, (r.state t).phase i = .moving y → y = r.posAt t i) →
      r.posAt t i 1 < r.posAt t j 1) ∧
  (∀ i j (y : P), colAt r t i ≠ cOff → colAt r t j = cOff →
    (r.state t).phase i = .moving y → y 1 < r.posAt t j 1)

/-- The invariant at time `0`: every robot is `Off`, at its start, waiting. -/
theorem po_base {k : ℕ} (inst : PlaneInstance k)
    (r : MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.Program.Run k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted inst r d) : POInv r 0 := by
  unfold POInv
  refine ⟨fun j _ => ⟨po_pos_zero inst r d hadm j, fun y hy => by cases hy⟩,
    fun i j hi _ _ => absurd (colAt_zero inst r d hadm i) hi,
    fun i j y hi _ _ => absurd (colAt_zero inst r d hadm i) hi⟩

open MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.SafetyDest
  MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.SafetySight in
/-- **One event keeps the invariant** (given it at every earlier time). -/
theorem po_step {k : ℕ} (inst : PlaneInstance k) (hinj : Function.Injective inst.start)
    (r : MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.Program.Run k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted inst r d) (hstep : StepRule r) (t : ℕ)
    (H : ∀ s, s ≤ t → POInv r s) : POInv r (t + 1) := by
  obtain ⟨Ot, It, Jt⟩ := H t le_rfl
  have hOff : ∀ j, colAt r (t + 1) j = cOff → colAt r t j = cOff :=
    fun j hj => po_off_before inst r d hadm hstep (Nat.le_succ t) hj
  -- `Off` robots stay at their start and target their own position
  have Ot1 : ∀ j, colAt r (t + 1) j = cOff → r.posAt (t + 1) j = inst.start j ∧
      ∀ y : P, (r.state (t + 1)).phase j = .moving y → y = r.posAt (t + 1) j := by
    intro j hj
    have hj0 := hOff j hj
    obtain ⟨hpos, hmv⟩ := Ot j hj0
    have hkeep : r.posAt (t + 1) j = r.posAt t j := pf_pos_keep r t j hmv
    refine ⟨hkeep.trans hpos, fun y hy => ?_⟩
    rw [hkeep]
    rcases pf_moving_step r t j y hy with h1 | ⟨hev, a, cf, hph⟩
    · exact hmv y h1
    · obtain ⟨hp, σ, τ, -, -, hc, hm⟩ := hstep t j a cf hev hph
      rw [hm] at hy
      injection hy with hy'
      have hg : (grule σ (cf j).1 (cf j).2 (gview cf j)).2 = (cf j).1 := by
        by_contra hne
        have h3 := (grule_moves σ _ _ _ hne).2.1
        have h4 : (grule σ (cf j).1 (cf j).2 (gview cf j)).1 = cOff := hc.symm.trans hj
        rw [h4] at h3
        exact absurd h3 (by decide)
      rw [← hy', hg, pf_stop_self, hp]
  -- the order facts for a non-`Off` robot `i` and an `Off` robot `j`
  have IJ : ∀ i j, colAt r (t + 1) i ≠ cOff → colAt r (t + 1) j = cOff →
      ((∀ y : P, (r.state (t + 1)).phase i = .moving y → y = r.posAt (t + 1) i) →
        r.posAt (t + 1) i 1 < r.posAt (t + 1) j 1) ∧
      (∀ y : P, (r.state (t + 1)).phase i = .moving y → y 1 < r.posAt (t + 1) j 1) := by
    intro i j hi hj
    have hj0 := hOff j hj
    have hposj : r.posAt (t + 1) j = r.posAt t j := pf_pos_keep r t j (Ot j hj0).2
    rw [hposj]
    by_cases hcomp : r.ev t = .compute i ∧
        ∃ a, ∃ cf : Fin k → P × Fin 3, (r.state t).phase i = .looked a cf
    · obtain ⟨hev, a, cf, hph⟩ := hcomp
      obtain ⟨hp, σ, τ, -, -, hc, hm⟩ := hstep t i a cf hev hph
      have hkeep : r.posAt (t + 1) i = r.posAt t i :=
        pf_pos_keep r t i (fun y hy => by rw [hph] at hy; cases hy)
      have hcol := pf_snap r hstep t i a cf hph
      rw [hkeep]
      by_cases hio : (cf i).2 = cOff
      · -- `i` was `Off` at its *Look*: a fresh decision
        obtain ⟨s, hst, hcf⟩ := po_snapshot r t i a cf hph
        obtain ⟨Os, Is, -⟩ := H s hst.le
        have hjs : colAt r s j = cOff := po_off_before inst r d hadm hstep (by omega) hj
        have hcis : (cf i).2 = colAt r s i := by rw [hcf]; rfl
        have his : colAt r s i = cOff := hcis.symm.trans hio
        have hcjs : (cf j).1 = r.posAt s j := by rw [hcf]; rfl
        have hcis1 : (cf i).1 = r.posAt s i := by rw [hcf]; rfl
        have hpj : r.posAt s j = r.posAt t j := (Os j hjs).1.trans (Ot j hj0).1.symm
        rw [hio] at hc hm
        have hcolne : (grule σ (cf i).1 cOff (gview cf i)).1 ≠ cOff := fun h => hi (hc.trans h)
        obtain ⟨hnb, hbr⟩ := po_grule_off σ (cf i).1 (gview cf i) hcolne
        -- no `Off` robot is South of `i` at its *Look*
        have hKC : (cf i).1 1 ≤ (cf j).1 1 := by
          by_contra hlt
          obtain ⟨m, hmF, -, hjm⟩ := po_key cf i j hnb (not_le.1 hlt)
          have hcm2 : (cf m).2 = colAt r s m := by rw [hcf]; rfl
          have hms : colAt r s m = cFinal := hcm2.symm.trans hmF
          have hset : ∀ y : P, (r.state s).phase m = .moving y → y = r.posAt s m :=
            fun y hy => pf_finv r hstep s m y hms hy
          have hlt2 := Is m j (by rw [hms]; decide) hjs hset
          have hcm : (cf m).1 = r.posAt s m := by rw [hcf]; rfl
          rw [hcjs, hcm] at hjm
          linarith
        have hKC' : r.posAt t i 1 ≤ r.posAt t j 1 := by
          rw [← hp, ← hpj, ← hcjs]
          exact hKC
        rcases hbr with ⟨hg, hnl, -⟩ | hg
        · -- `i` turns `Final` where it stands
          have hstrict : r.posAt t i 1 < r.posAt t j 1 := by
            rcases lt_or_eq_of_le hKC' with h | h
            · exact h
            · exfalso
              have hij : i ≠ j := by
                rintro rfl
                exact hi hj
              have hne : (cf j).1 ≠ (cf i).1 := by
                rw [hcjs, hcis1, (Os j hjs).1, (Os i his).1]
                exact fun h' => hij (hinj h').symm
              apply po_line cf i j hnl ?_ hne
              rw [hcjs, hpj, hp]
              exact h.symm
          refine ⟨fun _ => hstrict, fun y hy => ?_⟩
          rw [hm] at hy
          injection hy with hy'
          rw [← hy', hg, pf_stop_self, hp]
          exact hstrict
        · -- `i` turns `Transit` and moves down
          have hy_ne : ∀ y : P, (r.state (t + 1)).phase i = .moving y →
              y ≠ r.posAt t i ∧ y 1 < r.posAt t j 1 := by
            intro y hy
            rw [hm] at hy
            injection hy with hy'
            have hseg : y ∈ segment ℝ (cf i).1 (destσ σ (cf i).1 (gview cf i)) := by
              rw [← hy', hg]
              exact stopPoint_mem_segment _ _ _ _
            have hyp : y ≠ (cf i).1 := by
              intro h
              rw [← hy', hg] at h
              exact po_dest_ne σ _ _ (po_stop_ne h)
            have hlow := (destσ_strip σ (cf i).1 (gview cf i) y hseg hyp).1
            rw [hp] at hyp hlow
            exact ⟨hyp, lt_of_lt_of_le hlow hKC'⟩
          refine ⟨fun hset => ?_, fun y hy => (hy_ne y hy).2⟩
          exfalso
          exact (hy_ne _ hm).1 (hset _ hm)
      · -- `i` was not `Off`: it stays where it is
        have hiT : colAt r t i ≠ cOff := by
          rw [← hcol]
          exact hio
        have hg : (grule σ (cf i).1 (cf i).2 (gview cf i)).2 = (cf i).1 := by
          by_contra hne
          exact hio (grule_moves σ _ _ _ hne).1
        have hlt : r.posAt t i 1 < r.posAt t j 1 :=
          It i j hiT hj0 (fun y hy => by rw [hph] at hy; cases hy)
        refine ⟨fun _ => hlt, fun y hy => ?_⟩
        rw [hm] at hy
        injection hy with hy'
        rw [← hy', hg, pf_stop_self, hp]
        exact hlt
    · -- no *Compute* of `i`
      have hcol : colAt r (t + 1) i = colAt r t i := by
        rcases pf_col_step r t i with h | ⟨hev, a, cf, hph⟩
        · exact h
        · exact (hcomp ⟨hev, a, cf, hph⟩).elim
      have hiT : colAt r t i ≠ cOff := by
        rw [← hcol]
        exact hi
      have hJ : ∀ y : P, (r.state (t + 1)).phase i = .moving y → y 1 < r.posAt t j 1 := by
        intro y hy
        rcases pf_moving_step r t i y hy with h1 | ⟨hev, a, cf, hph⟩
        · exact Jt i j y hiT hj0 h1
        · exact (hcomp ⟨hev, a, cf, hph⟩).elim
      refine ⟨fun hset => ?_, hJ⟩
      by_cases hmv : ∃ y0 : P, (r.state t).phase i = .moving y0
      · obtain ⟨y0, hy0⟩ := hmv
        have hlt := Jt i j y0 hiT hj0 hy0
        rcases po_moving_next_run r t i y0 hy0 with h1 | h1
        · rw [← hset y0 h1]
          exact hlt
        · rw [h1]
          exact hlt
      · have hkeep : r.posAt (t + 1) i = r.posAt t i :=
          pf_pos_keep r t i (fun y hy => (hmv ⟨y, hy⟩).elim)
        rw [hkeep]
        exact It i j hiT hj0 (fun y hy => (hmv ⟨y, hy⟩).elim)
  unfold POInv
  exact ⟨Ot1, fun i j hi hj hset => (IJ i j hi hj).1 hset,
    fun i j y hi hj hy => (IJ i j hi hj).2 y hy⟩

/-- **The invariant holds at every time.** -/
theorem po_all {k : ℕ} (inst : PlaneInstance k) (hinj : Function.Injective inst.start)
    (r : MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.Program.Run k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted inst r d) (hstep : StepRule r) :
    ∀ t, POInv r t := by
  have key : ∀ t, ∀ s, s ≤ t → POInv r s := by
    intro t
    induction t with
    | zero =>
      intro s hs
      have hs0 : s = 0 := by omega
      subst hs0
      exact po_base inst r d hadm
    | succ t ih =>
      intro s hs
      rcases Nat.lt_or_ge s (t + 1) with h | h
      · exact ih s (by omega)
      · have hs1 : s = t + 1 := by omega
        subst hs1
        exact po_step inst hinj r d hadm hstep t ih
  exact fun t => key t t le_rfl

/-- **Settled robots are strictly South of every `Off` robot.** -/
theorem settled_below {k : ℕ} (inst : PlaneInstance k) (hinj : Function.Injective inst.start)
    (r : MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.Program.Run k inst) (d : PlaneEventCrash r) (hadm : RunAdmitted inst r d) (hstep : StepRule r) :
    ∀ t i j, colAt r t i ≠ cOff → colAt r t j = cOff →
      (∀ y : P, (r.state t).phase i = .moving y → y = r.posAt t i) →
        r.posAt t i 1 < r.posAt t j 1 := by
  intro t i j hi hj hset
  exact (po_all inst hinj r d hadm hstep t).2.1 i j hi hj hset

end MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgressOrder
