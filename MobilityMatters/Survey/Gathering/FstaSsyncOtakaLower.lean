module

public import MobilityMatters.Formalization.Bound.Gathering.FstaSsync
public import MobilityMatters.Survey.Gathering.TwoRobotMirror

@[expose] public section

/-!
# gathering/fsta_ssync: [Otaka2026TwoState] Theorem 1 lower bound (subtask of hub task 917)

Variant `gathering/fsta_ssync`, model `model_fsta_ssync` (Survey/Gathering/Models/FstaSsync.lean):
FSTA (a robot reads only its own light), SSYNC, non-rigid with `δ = 1` known (`unit = known`),
chirality frames drawn per round, set view, start colour preset, team `≥ 3`, one uniform program.

| Source | Lean name | Status |
|---|---|---|
| [Otaka2026TwoState] Theorem 1 (p. 7-8), the `n > 2` extension of its proof | `otaka_fsta_lower` | PROVED over `model_fsta_ssync` (bound statement `Claims.gathering.obligation_lb_Otaka2026TwoState_fsta_ssync_0_at_model`) |

Proof (the twin reduction of the source, p. 7): from a three-robot program `alg` build the
two-robot program `alg2 alg` of the axes of `two-fsta` (the view does not record the team, `tr`).
Any two-robot round of `alg2 alg` lifts to a three-robot round of `alg` in which robots `0`, `1`
copy robot `0` and robot `2` copies robot `1` (`step_lift`): under set view the twin adds no
point (`seen_lift`) and FSTA hides its light.  The two-robot adversary of
`TwoRobotMirror` (mirror frames of scale `1`, a certificate run or the adaptive run, using at
most two colours) keeps the two robots apart for ever; lifted, it is a fair SSYNC run of the
model with chirality frames of the global unit (`frameM_chirality`, `frameM_scale`) whose every
move completes, and robots `0` and `2` never meet (`lift_run`).

Deviation (as in the contract, notes of hub task 917): the source fixes rigid moves and frames;
the model lets the adversary stop moves (non-rigid, `δ = 1`) and choose frames per round.  The
proof uses only complete moves (`travel = 1`) and rotation frames of the global unit, so the
adversary used is one the source's setting also allows up to the per-round frame choice.
-/

namespace MobilityMatters.Survey.Gathering.FstaSsyncOtakaLower

open MobilityMatters MobilityMatters.Common MobilityMatters.Plane MobilityMatters.Assemble.Plane MobilityMatters.Formalization MobilityMatters.Survey.Gathering.Models MobilityMatters.Survey.Gathering.TwoRobotNormalised MobilityMatters.Survey.Gathering.TwoRobotMirror in
/-- The two-robot axes of the reduction: those of `two-fsta` (FSTA, SSYNC, non-rigid with
`δ = 1`, unit known), with frames `none`. -/
abbrev ax2 : PlaneAxes := axesU .fsta (.nonRigid 1) .ssync .known

open MobilityMatters MobilityMatters.Common MobilityMatters.Plane MobilityMatters.Assemble.Plane MobilityMatters.Formalization MobilityMatters.Survey.Gathering.Models MobilityMatters.Survey.Gathering.TwoRobotNormalised MobilityMatters.Survey.Gathering.TwoRobotMirror in
/-- The configurations of a three-robot program of the model. -/
abbrev Cf (alg : PlaneAlgo axes_fsta_ssync 3) :=
  Configuration (PlaneAlgo.system axes_fsta_ssync alg) (planeState axes_fsta_ssync.memory)

open MobilityMatters MobilityMatters.Common MobilityMatters.Plane MobilityMatters.Assemble.Plane MobilityMatters.Formalization MobilityMatters.Survey.Gathering.Models MobilityMatters.Survey.Gathering.TwoRobotNormalised MobilityMatters.Survey.Gathering.TwoRobotMirror in
/-- The robot of the two-robot run that robot `j` follows: the twins `0`, `1` follow robot `0`,
robot `2` follows robot `1`. -/
def proj (j : Fin 3) : Fin 2 := if j = 2 then 1 else 0

open MobilityMatters MobilityMatters.Common MobilityMatters.Plane MobilityMatters.Assemble.Plane MobilityMatters.Formalization MobilityMatters.Survey.Gathering.Models MobilityMatters.Survey.Gathering.TwoRobotNormalised MobilityMatters.Survey.Gathering.TwoRobotMirror in
/-- A robot of the three-robot run that follows the robot `x` of the two-robot run. -/
def emb (x : Fin 2) : Fin 3 := if x = 0 then 0 else 2

open MobilityMatters MobilityMatters.Common MobilityMatters.Plane MobilityMatters.Assemble.Plane MobilityMatters.Formalization MobilityMatters.Survey.Gathering.Models MobilityMatters.Survey.Gathering.TwoRobotNormalised MobilityMatters.Survey.Gathering.TwoRobotMirror in
theorem proj_emb (x : Fin 2) : proj (emb x) = x := by fin_cases x <;> rfl

open MobilityMatters MobilityMatters.Common MobilityMatters.Plane MobilityMatters.Assemble.Plane MobilityMatters.Formalization MobilityMatters.Survey.Gathering.Models MobilityMatters.Survey.Gathering.TwoRobotNormalised MobilityMatters.Survey.Gathering.TwoRobotMirror in
/-- The view of two robots read as a view of three: the view does not record the team. -/
def tr {c : ℕ} (v : LightView .none (Fin c) 2) : LightView .none (Fin c) 3 :=
  ⟨v.own, v.seen, v.ownLight, v.othersLights⟩

open MobilityMatters MobilityMatters.Common MobilityMatters.Plane MobilityMatters.Assemble.Plane MobilityMatters.Formalization MobilityMatters.Survey.Gathering.Models MobilityMatters.Survey.Gathering.TwoRobotNormalised MobilityMatters.Survey.Gathering.TwoRobotMirror in
/-- The two-robot program that the three-robot program `alg` induces. -/
def alg2 (alg : PlaneAlgo axes_fsta_ssync 3) : PlaneAlgo ax2 2 where
  c := alg.c
  init := alg.init
  initLight := alg.initLight
  compute := fun v => alg.compute (tr v)

open MobilityMatters MobilityMatters.Common MobilityMatters.Plane MobilityMatters.Assemble.Plane MobilityMatters.Formalization MobilityMatters.Survey.Gathering.Models MobilityMatters.Survey.Gathering.TwoRobotNormalised MobilityMatters.Survey.Gathering.TwoRobotMirror in
/-- The three-robot configuration in which the twins copy robot `0`, robot `2` copies robot `1`. -/
def liftC {alg : PlaneAlgo axes_fsta_ssync 3} (c : CfU (alg2 alg)) : Cf alg :=
  fun j => c (proj j)

open MobilityMatters MobilityMatters.Common MobilityMatters.Plane MobilityMatters.Assemble.Plane MobilityMatters.Formalization MobilityMatters.Survey.Gathering.Models MobilityMatters.Survey.Gathering.TwoRobotNormalised MobilityMatters.Survey.Gathering.TwoRobotMirror in
/-- The adversary's choice copied the same way. -/
def liftA (a : PlaneAdv 2) : PlaneAdv 3 :=
  ⟨fun j => a.frames (proj j), fun j => a.travel (proj j)⟩

open MobilityMatters MobilityMatters.Common MobilityMatters.Plane MobilityMatters.Assemble.Plane MobilityMatters.Formalization MobilityMatters.Survey.Gathering.Models MobilityMatters.Survey.Gathering.TwoRobotNormalised MobilityMatters.Survey.Gathering.TwoRobotMirror in
/-- Set view: the twin adds no point to the positions a robot sees. -/
theorem seen_lift (F : Frame) (q : Fin 2 → P) (j : Fin 3) :
    Multiplicity.observe .none (visiblePositions .unlimited F (fun k => q (proj k)) j) =
      Multiplicity.observe .none (visiblePositions .unlimited F q (proj j)) := by
  ext x
  fin_cases j <;>
    simp [Multiplicity.observe, visiblePositions, visibleRobots, Visibility.Sees, proj,
      Fin.exists_fin_succ] <;> tauto

open MobilityMatters MobilityMatters.Common MobilityMatters.Plane MobilityMatters.Assemble.Plane MobilityMatters.Formalization MobilityMatters.Survey.Gathering.Models MobilityMatters.Survey.Gathering.TwoRobotNormalised MobilityMatters.Survey.Gathering.TwoRobotMirror in
theorem view_lift (alg : PlaneAlgo axes_fsta_ssync 3) (a : PlaneAdv 2) (c : CfU (alg2 alg))
    (j : Fin 3) :
    planeSnapshot.view (d := axes_fsta_ssync.multiplicity.level) (c := alg.c) (n := 3)
      axes_fsta_ssync.memory.access
      ((PlaneAlgo.system axes_fsta_ssync alg).look (liftA a) (fun k => (liftC c k).1) j) =
    tr (planeSnapshot.view (d := ax2.multiplicity.level) (c := alg.c) (n := 2)
      ax2.memory.access
      ((PlaneAlgo.system ax2 (alg2 alg)).look a (fun k => (c k).1) (proj j))) := by
  show (⟨(a.frames (proj j)).toLocal (c (proj j)).1.1,
      Multiplicity.observe .none (visiblePositions .unlimited (a.frames (proj j))
        (fun k => (c (proj k)).1.1) j), some (c (proj j)).1.2,
      Multiplicity.observe .none (0 : Multiset (P × Fin alg.c))⟩ :
        LightView .none (Fin alg.c) 3) =
    (⟨(a.frames (proj j)).toLocal (c (proj j)).1.1,
      Multiplicity.observe .none (visiblePositions .unlimited (a.frames (proj j))
        (fun k => (c k).1.1) (proj j)), some (c (proj j)).1.2,
      Multiplicity.observe .none (0 : Multiset (P × Fin alg.c))⟩ :
        LightView .none (Fin alg.c) 3)
  rw [seen_lift (a.frames (proj j)) (fun k => (c k).1.1) j]

open MobilityMatters MobilityMatters.Common MobilityMatters.Plane MobilityMatters.Assemble.Plane MobilityMatters.Formalization MobilityMatters.Survey.Gathering.Models MobilityMatters.Survey.Gathering.TwoRobotNormalised MobilityMatters.Survey.Gathering.TwoRobotMirror in
/-- **One round of the three-robot run is the lifted round of the two-robot run.** -/
theorem step_lift (alg : PlaneAlgo axes_fsta_ssync 3) (A : Set (Fin 2)) (a : PlaneAdv 2)
    (c : CfU (alg2 alg)) :
    Common.step (PlaneAlgo.system axes_fsta_ssync alg) (PlaneAlgo.algorithm axes_fsta_ssync alg)
        (proj ⁻¹' A) (liftA a) (liftC c) =
      liftC (Common.step (PlaneAlgo.system ax2 (alg2 alg)) (PlaneAlgo.algorithm ax2 (alg2 alg))
        A a c) := by
  classical
  funext j
  have hc : (PlaneAlgo.algorithm axes_fsta_ssync alg).compute (liftC c j).2
      ((PlaneAlgo.system axes_fsta_ssync alg).look (liftA a) (fun k => (liftC c k).1) j) =
      (PlaneAlgo.algorithm ax2 (alg2 alg)).compute (c (proj j)).2
      ((PlaneAlgo.system ax2 (alg2 alg)).look a (fun k => (c k).1) (proj j)) := by
    show alg.compute (planeSnapshot.view (d := axes_fsta_ssync.multiplicity.level) (c := alg.c)
      (n := 3) axes_fsta_ssync.memory.access
      ((PlaneAlgo.system axes_fsta_ssync alg).look (liftA a) (fun k => (liftC c k).1) j)) = _
    rw [view_lift]
    rfl
  by_cases h : proj j ∈ A
  · have hj : j ∈ proj ⁻¹' A := h
    simp only [Common.step, hj, ↓reduceIte]
    rw [hc]
    show _ = (if proj j ∈ A then _ else _)
    simp only [h, ↓reduceIte]
    rfl
  · have hj : j ∉ proj ⁻¹' A := h
    simp only [Common.step, hj, ↓reduceIte]
    show _ = (if proj j ∈ A then _ else _)
    simp only [h, ↓reduceIte]
    rfl

open MobilityMatters MobilityMatters.Common MobilityMatters.Plane MobilityMatters.Assemble.Plane MobilityMatters.Formalization MobilityMatters.Survey.Gathering.Models MobilityMatters.Survey.Gathering.TwoRobotNormalised MobilityMatters.Survey.Gathering.TwoRobotMirror in
/-- The mirror frames are rotations: they meet common chirality. -/
theorem frameM_chirality (p q : P) :
    (frameM p q).similarity ∈ Common.Plane.chiralityFrames := by
  rw [Plane.mem_chiralityFrames_similarity]
  unfold frameM
  split_ifs with h
  · simp [idFrame]
  · have hr := rr_pos h
    have hs := rr_sq p q
    simp only [mf, nf, Matrix.det_fin_two_of]
    field_simp
    nlinarith [hs]

open MobilityMatters MobilityMatters.Common MobilityMatters.Plane MobilityMatters.Assemble.Plane MobilityMatters.Formalization MobilityMatters.Survey.Gathering.Models MobilityMatters.Survey.Gathering.TwoRobotNormalised MobilityMatters.Survey.Gathering.TwoRobotMirror in
theorem readings_not_events :
    ¬ (parts_fsta_ssync.readings axes_fsta_ssync goal_fsta_ssync).events := fun h => by
  cases h.1

open MobilityMatters MobilityMatters.Common MobilityMatters.Plane MobilityMatters.Assemble.Plane MobilityMatters.Formalization MobilityMatters.Survey.Gathering.Models MobilityMatters.Survey.Gathering.TwoRobotNormalised MobilityMatters.Survey.Gathering.TwoRobotMirror in
/-- The three-robot instance over a two-robot start: the twins at the first point. -/
noncomputable def inst3 (s : Config 2) : PlaneInstance 3 := ⟨fun j => s (proj j), 0⟩

open MobilityMatters MobilityMatters.Common MobilityMatters.Plane MobilityMatters.Assemble.Plane MobilityMatters.Formalization MobilityMatters.Survey.Gathering.Models MobilityMatters.Survey.Gathering.TwoRobotNormalised MobilityMatters.Survey.Gathering.TwoRobotMirror in
theorem init_lift (alg : PlaneAlgo axes_fsta_ssync 3) (s : Config 2) :
    PlaneInstance.initialConf axes_fsta_ssync alg rfl (inst3 s) =
      liftC (PlaneInstance.initialConf ax2 (alg2 alg) rfl ⟨s, 0⟩) := rfl

open MobilityMatters MobilityMatters.Common MobilityMatters.Plane MobilityMatters.Assemble.Plane MobilityMatters.Formalization MobilityMatters.Survey.Gathering.Models MobilityMatters.Survey.Gathering.TwoRobotNormalised MobilityMatters.Survey.Gathering.TwoRobotMirror in
/-- **A never-gathering two-robot run of the induced program defeats the three-robot program.**
The run is lifted (`step_lift`); its frames are mirror frames (scale `1`, chirality). -/
theorem lift_run (alg : PlaneAlgo axes_fsta_ssync 3) (s : Config 2)
    (E : Common.Execution (PlaneAlgo.system ax2 (alg2 alg)) (PlaneAlgo.algorithm ax2 (alg2 alg)))
    (h0 : E.conf 0 = PlaneInstance.initialConf ax2 (alg2 alg) rfl ⟨s, 0⟩)
    (hapart : ∀ t, (E.conf t 0).1.1 ≠ (E.conf t 1).1.1)
    (hnon : ∀ t, (E.sched t).Nonempty) (hfair : E.sched.Fair)
    (hfr : ∀ t i, ∃ p q, (show PlaneAdv 2 from E.adv t).frames i = frameM p q)
    (hS : ∀ h : (3 : ℕ) = 3, ∀ e : PlaneRun axes_fsta_ssync alg,
      e.conf 0 = PlaneInstance.initialConf axes_fsta_ssync alg h (inst3 s) →
      (parts_fsta_ssync.readings axes_fsta_ssync goal_fsta_ssync).sched _ _ e →
      (parts_fsta_ssync.readings axes_fsta_ssync goal_fsta_ssync).frames _ _ e →
      (parts_fsta_ssync.readings axes_fsta_ssync goal_fsta_ssync).faults _ _ e →
      (parts_fsta_ssync.readings axes_fsta_ssync goal_fsta_ssync).goalRun _ _ e
        (inst3 s).pattern) : False := by
  let ex : Common.Execution (PlaneAlgo.system axes_fsta_ssync alg)
      (PlaneAlgo.algorithm axes_fsta_ssync alg) :=
    { conf := fun t => liftC (E.conf t)
      sched := fun t => proj ⁻¹' E.sched t
      adv := fun t => liftA (E.adv t)
      step_eq := fun t => by
        show liftC (E.conf (t + 1)) = _
        rw [E.step_eq t]
        exact (step_lift alg _ _ _).symm }
  have hne : ∀ t, (ex.sched t).Nonempty := by
    intro t
    obtain ⟨x, hx⟩ := hnon t
    exact ⟨emb x, show proj (emb x) ∈ E.sched t by rw [proj_emb]; exact hx⟩
  have hf : ex.sched.Fair := by
    intro a t
    obtain ⟨t', ht', h⟩ := hfair (proj a) t
    exact ⟨t', ht', h⟩
  have hframes : (parts_fsta_ssync.readings axes_fsta_ssync goal_fsta_ssync).frames _ _ ex.toRun := by
    refine Assemble.Plane.Compose.Parts.frames_of_one _ (fun t i => ?_) (fun t i => ?_)
    · obtain ⟨p, q, hpq⟩ := hfr t (proj i)
      show ((show PlaneAdv 2 from E.adv t).frames (proj i)).similarity ∈ _
      rw [hpq]
      exact frameM_chirality p q
    · obtain ⟨p, q, hpq⟩ := hfr t (proj i)
      show ((show PlaneAdv 2 from E.adv t).frames (proj i)).scale = 1
      rw [hpq]
      exact frameM_scale p q
  have hres := hS rfl ex.toRun (by show liftC (E.conf 0) = _; rw [h0]; rfl) ⟨hne, hf⟩ hframes
    ((Assemble.Plane.Compose.Parts.none_holdsRun parts_fsta_ssync
      (goal := goal_fsta_ssync) ex.toRun rfl).2 ex.noFaults)
  have hgat := (Assemble.Plane.Compose.Parts.gathering_goalRun_none parts_fsta_ssync
    (goal := goal_fsta_ssync) (g := goal_fsta_ssync) ex.toRun (0 : Multiset Plane.P) rfl rfl).1 hres
  simp only [Assemble.Plane.gatheringHolds, Survey.Gathering.Gathers, Specs.GathersPlane] at hgat
  obtain ⟨T, p, hp⟩ := hgat
  exact hapart T ((hp T le_rfl 0).trans (hp T le_rfl 2).symm)

open MobilityMatters MobilityMatters.Common MobilityMatters.Plane MobilityMatters.Assemble.Plane MobilityMatters.Formalization MobilityMatters.Survey.Gathering.Models MobilityMatters.Survey.Gathering.TwoRobotNormalised MobilityMatters.Survey.Gathering.TwoRobotMirror in
/-- The proof of `otaka_fsta_lower`. -/
theorem otaka_fsta_lower_aux :
    Claims.gathering.obligation_lb_Otaka2026TwoState_fsta_ssync_0_at_model := by
  show QuestionOnT model_fsta_ssync (fun _ => True) Bound.finite (Bound.atMost (fun _ => 2))
    Bound.finite Bound.finite
  rintro ⟨u, C, -, hc, -, -, hall⟩
  have h3 : Assemble.Plane.TeamOk goal_fsta_ssync.team 3 := le_refl 3
  let alg : PlaneAlgo axes_fsta_ssync 3 := (u.1.run 3).at 0
  let s : Config 2 := startM (alg2 alg) (cvFstaM (alg2 alg))
  have hwf : (parts_fsta_ssync.readings axes_fsta_ssync goal_fsta_ssync).wellFormed
      ⟨3, inst3 s⟩ := ⟨le_refl 3, trivial, trivial⟩
  let w3 : model_fsta_ssync.World := ⟨⟨3, inst3 s⟩, hwf⟩
  have hrun : ∀ x : Unit, Assemble.Plane.Compose.uniformRun axes_fsta_ssync goal_fsta_ssync
      (parts_fsta_ssync.readings axes_fsta_ssync goal_fsta_ssync)
      (parts_fsta_ssync.admitsIdle axes_fsta_ssync goal_fsta_ssync rfl) u x 3 =
        ⟨3, u.1.run 3, u.2 3 h3⟩ := by
    intro x
    unfold Assemble.Plane.Compose.uniformRun
    exact dite_eq_left h3
  have hcov : Covers model_fsta_ssync Bound.finite C u w3 := by
    refine ⟨?_, trivial⟩
    change (Assemble.Plane.Compose.uniformRun axes_fsta_ssync goal_fsta_ssync
      (parts_fsta_ssync.readings axes_fsta_ssync goal_fsta_ssync)
      (parts_fsta_ssync.admitsIdle axes_fsta_ssync goal_fsta_ssync rfl) u () 3).1 = 3
    rw [hrun]
  have hcw := hc w3 ⟨hcov, trivial⟩
  change (Assemble.Plane.Compose.uniformRun axes_fsta_ssync goal_fsta_ssync
      (parts_fsta_ssync.readings axes_fsta_ssync goal_fsta_ssync)
      (parts_fsta_ssync.admitsIdle axes_fsta_ssync goal_fsta_ssync rfl) u () 3).2.1.c ≤ 2 at hcw
  rw [hrun] at hcw
  have hS := hall w3 ⟨hcov, trivial⟩
  change (Assemble.Plane.Compose.modelOf axes_fsta_ssync goal_fsta_ssync
      (parts_fsta_ssync.readings axes_fsta_ssync goal_fsta_ssync)).Solves
    (Assemble.Plane.Compose.uniformRun axes_fsta_ssync goal_fsta_ssync
      (parts_fsta_ssync.readings axes_fsta_ssync goal_fsta_ssync)
      (parts_fsta_ssync.admitsIdle axes_fsta_ssync goal_fsta_ssync rfl) u () 3) w3 at hS
  rw [hrun] at hS
  obtain ⟨-, hS⟩ := hS
  rw [ite_eq_right readings_not_events] at hS
  have hcard : TwoColours (alg2 alg) := two_colours_fin (c := alg.c) hcw
  have hv : ViewIsM (alg2 alg) (cvFstaM (alg2 alg)) := view_fstaM _
  have hdep : OneColour (alg2 alg) (cvFstaM (alg2 alg)) := Or.inr fun _ _ _ _ => rfl
  have hP := MobilityMatters.Assemble.PlaneEvents.planePaths_plain
    (PlaneAlgo.noKeep_of_axes (alg2 alg) (show ax2.keepLight = false from rfl))
  let c0 : CfU (alg2 alg) := PlaneInstance.initialConf ax2 (alg2 alg) rfl ⟨s, 0⟩
  by_cases hcert : ∃ d, 0 < d ∧ CertAt (alg2 alg) (cvFstaM (alg2 alg)) d
  · have hd := hcert.choose_spec.1
    have hct := hcert.choose_spec.2
    have hst : s = ![0, rE hcert.choose] := dite_eq_left hcert
    have hinv : InvC (alg2 alg) hcert.choose c0 := by
      refine ⟨Or.inl ⟨?_, ?_⟩, rfl⟩
      · show s 0 = 0
        rw [hst]; rfl
      · show s 1 = rE hcert.choose
        rw [hst]; rfl
    have hinvT := confC_inv (alg2 alg) (cvFstaM (alg2 alg)) hv hd hct c0 hinv
    exact lift_run alg s ((exC (alg2 alg) c0).toExec hP) rfl
      (fun t => (hinvT t).ne (alg2 alg) hd) (fun _ => ⟨0, trivial⟩)
      (fun _ t => ⟨t, le_rfl, trivial⟩) (fun t i => ⟨_, _, rfl⟩) hS
  · have hnc : ∀ r, 0 < r → ¬ CertAt (alg2 alg) (cvFstaM (alg2 alg)) r :=
      fun r hr h => hcert ⟨r, hr, h⟩
    have hst : s = ![0, rE 1] := dite_eq_right hcert
    have h0 : (c0 0).1.1 ≠ (c0 1).1.1 := by
      show s 0 ≠ s 1
      rw [hst]
      exact (rE_ne_zero one_ne_zero).symm
    refine lift_run alg s ((exA (alg2 alg) (cvFstaM (alg2 alg)) c0).toExec hP) rfl
      (confA_apart (alg2 alg) (cvFstaM (alg2 alg)) hv hdep hcard hnc c0 h0)
      (fun t => actA_nonempty (alg2 alg) (cvFstaM (alg2 alg)) t _) ?_
      (fun t i => ⟨_, _, rfl⟩) hS
    intro a t
    rcases actA_fair (alg2 alg) (cvFstaM (alg2 alg)) c0 a t with h | h
    · exact ⟨t, le_rfl, h⟩
    · exact ⟨t + 1, Nat.le_succ t, h⟩

/-- **[Otaka2026TwoState] Theorem 1**: two colours do not suffice for FSTA robots in SSYNC. -/
theorem otaka_fsta_lower :
    Claims.gathering.obligation_lb_Otaka2026TwoState_fsta_ssync_0_at_model :=
  otaka_fsta_lower_aux

end MobilityMatters.Survey.Gathering.FstaSsyncOtakaLower
