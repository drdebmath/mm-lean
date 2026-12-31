module

public import MobilityMatters.Survey.Gathering.Models.FcomSsync
public import MobilityMatters.Formalization.TeamFromInstance.Complexity
public import MobilityMatters.Survey.Gathering.FcomSsyncTeraiAlg2
public import MobilityMatters.Survey.Gathering.FcomSsyncTeraiElect
public import MobilityMatters.Assemble.Plane.ComposeFacts

@[expose] public section

/-!
# gathering/fcom_ssync: Terai2023 Algorithm 2 over the engine (subtask of hub task 705)

Assembly of [Terai2023Gathering] Theorem 6 over the generated model `model_fcom_ssync`: the
composed program `teraiRule electRule` (Algorithm 2 on the forms, the lightless rule of
`FcomSsyncTeraiElect.exists_electRule` with colour A elsewhere), read on the local-unaware view,
is admitted (`LocalUnawareLook.localUnaware_comp_erase`), uses 3 colours (preset colour A), and
every admitted run gathers: the run reaches a form (`exists_electRule`) with all colours still
A, and gathers from there (`FcomSsyncTeraiAlg2.alg2_gathers`).

| Source item | Lean declaration | Status |
|---|---|---|
| Algorithm 2 with the ElectOneLDS phase, local-unaware view (p.20-21) | `program`, `key` | DEFINED |
| the program is admitted (local-unaware, deterministic) | `program_admissible` | PROVED |
| the engine's SSYNC round is `ruleStep (teraiRule electRule)` (rigid, set-view) | `step_eq` | PROVED |
| every admitted run gathers (Theorem 6, from parts A and B: `alg2_gathers`, `form_image_toLocal` of hub task 711, `exists_electRule` of hub task 712) | `program_gathers`, `algU_solves` | PROVED |
| Theorem 6 over `model_fcom_ssync`: 3 colours suffice | `terai_claim` | PROVED |
-/

namespace MobilityMatters.Survey.Gathering.FcomSsyncTeraiRun

open MobilityMatters.Formalization
open MobilityMatters.Plane
open MobilityMatters.Survey.Gathering.Models
open MobilityMatters.Survey.Gathering.FcomSsyncTeraiAlg2
open MobilityMatters.Survey.Gathering.FcomSsyncTeraiElect

/-- **The composed rule** on a local-unaware view `(o, S, L)`: Algorithm 2 on the forms, the
lightless rule `e` with colour A elsewhere. -/
noncomputable def teraiRule (e : P → Finset P → P) (v : P × Finset P × Finset (P × Fin 3)) :
    Fin 3 × P :=
  open Classical in if Form v.2.1 then alg2 v else (colA, e v.1 v.2.1)

/-- The lightless rule of `exists_electRule`. -/
noncomputable def electRule : P → Finset P → P := Classical.choose exists_electRule

/-! ## The rule, round by round (no engine) -/

/-- On a form, the composed rule is Algorithm 2 for every robot (the forms are frame-free). -/
theorem ruleStep_form (e : P → Finset P → P) {k : ℕ} (act : Set (Fin k)) (fr : Fin k → Frame)
    (pos : Fin k → P) (col : Fin k → Fin 3) (h : Form (Finset.univ.image pos)) :
    ruleStep (teraiRule e) act fr pos col = ruleStep alg2 act fr pos col := by
  have hi : ∀ i, teraiRule e (unawareLocal (fr i) pos col i) = alg2 (unawareLocal (fr i) pos col i) := by
    intro i
    have hF : Form (unawareLocal (fr i) pos col i).2.1 :=
      (form_image_toLocal (fr i) (Finset.univ.image pos)).mpr h
    rw [teraiRule, ite_eq_left_of_eq_true _ _ (eq_true hF)]
  simp only [ruleStep, hi]

/-- Off a form, the positions follow the lightless rule. -/
theorem ruleStep_not_form_fst (e : P → Finset P → P) {k : ℕ} (act : Set (Fin k))
    (fr : Fin k → Frame) (pos : Fin k → P) (col : Fin k → Fin 3)
    (h : ¬ Form (Finset.univ.image pos)) :
    (ruleStep (teraiRule e) act fr pos col).1 = eStep e act fr pos := by
  have hi : ∀ i, teraiRule e (unawareLocal (fr i) pos col i) =
      (colA, e ((fr i).toLocal (pos i)) ((Finset.univ.image pos).image (fr i).toLocal)) := by
    intro i
    have hF : ¬ Form (unawareLocal (fr i) pos col i).2.1 := fun h' =>
      h ((form_image_toLocal (fr i) (Finset.univ.image pos)).mp h')
    rw [teraiRule, ite_eq_right_of_eq_false _ _ (eq_false hF)]
    rfl
  funext i
  simp only [ruleStep, eStep, hi]

/-- Off a form, the activated robots write colour A. -/
theorem ruleStep_not_form_snd (e : P → Finset P → P) {k : ℕ} (act : Set (Fin k))
    (fr : Fin k → Frame) (pos : Fin k → P) (col : Fin k → Fin 3)
    (h : ¬ Form (Finset.univ.image pos)) (i : Fin k) (hi : i ∈ act) :
    (ruleStep (teraiRule e) act fr pos col).2 i = colA := by
  have hF : ¬ Form (unawareLocal (fr i) pos col i).2.1 := fun h' =>
    h ((form_image_toLocal (fr i) (Finset.univ.image pos)).mp h')
  simp only [ruleStep, hi, ite_true]
  rw [teraiRule, ite_eq_right_of_eq_false _ _ (eq_false hF)]

/-- The robots that are not activated keep their colour. -/
theorem ruleStep_snd_inactive (r : P × Finset P × Finset (P × Fin 3) → Fin 3 × P) {k : ℕ}
    (act : Set (Fin k)) (fr : Fin k → Frame) (pos : Fin k → P) (col : Fin k → Fin 3)
    (i : Fin k) (hi : i ∉ act) : (ruleStep r act fr pos col).2 i = col i := by
  simp only [ruleStep, hi, ite_false]

/-! ## The program -/

/-- The view of the uniform program (its team index `0` is phantom). -/
abbrev View := planeView .none .others 3 0

/-- **The local-unaware view** read by the program: own position, the set of positions, and the
coloured positions of the robots not at the own point (`eraseOwn`). -/
noncomputable def key {k : ℕ} (v : LightView .none (Fin 3) k) :
    P × Finset P × Finset (P × Fin 3) :=
  open Classical in (v.own, v.seen, v.othersLights.filter (fun q => q.1 ≠ v.own))

/-- The output of the program on a view: unused state, the colour and the destination of the
composed rule. -/
noncomputable def out (v : View) : (ℕ → Bool) × Fin 3 × P :=
  (fun _ => false, (teraiRule electRule (key v)).1, (teraiRule electRule (key v)).2)

/-- **The program**: one team-free rule, three colours, preset colour A. -/
noncomputable def program : Assemble.Plane.PlaneUniformProgram axes_fcom_ssync where
  c := 3
  init := fun _ => false
  initLight := colA
  compute := fun _ v => out v

/-- The program reads the view through the erasure of the robots at the own point. -/
theorem key_erase {k : ℕ} (v : LightView .none (Fin 3) k) :
    key (Assemble.Plane.reindexPlaneView (d := .none) (a := .others) (j := 0)
        (Assemble.Plane.LocalUnawareLook.eraseOwn (d := .none) (a := .others) v)) =
      key (Assemble.Plane.reindexPlaneView (d := .none) (a := .others) (j := 0) v) := by
  classical
  obtain ⟨o, s, l, L⟩ := v
  show ((o, s, (L.filter fun q => q.1 ≠ o).filter fun q => q.1 ≠ o) :
      P × Finset P × Finset (P × Fin 3)) = (o, s, L.filter fun q => q.1 ≠ o)
  rw [Finset.filter_filter]
  simp only [and_self]

/-- **The program is admitted** on every team the family allows: the parts' constraints
(`uniform_admissible`) and local-unawareness (`localUnaware_comp_erase`). -/
theorem program_admissible : ∀ k, Assemble.Plane.TeamOk goal_fcom_ssync.team k →
    (Assemble.Plane.LocalUnawareLook.readings parts_fcom_ssync axes_fcom_ssync goal_fcom_ssync).admissible k
      (program.run k) := by
  intro k hk
  refine ⟨Assemble.Plane.Compose.Parts.uniform_admissible parts_fcom_ssync axes_fcom_ssync
    goal_fcom_ssync rfl program k hk, fun F => ?_⟩
  refine Assemble.Plane.LocalUnawareLook.localUnaware_comp_erase _ rfl rfl rfl
    ((program.run k).at F).compute ((program.run k).at F).keep ((program.run k).at F).halt
    (fun v => ?_) (fun _ => rfl) (fun _ => rfl)
  exact (congrArg (fun x => ((fun _ => false, (teraiRule electRule x).1,
    (teraiRule electRule x).2) : (ℕ → Bool) × Fin 3 × P)) (key_erase (k := k) v)).symm

/-- The program as an algorithm of the model. -/
noncomputable def algU : model_fcom_ssync.Algo := ⟨program, program_admissible⟩

/-- The team-free program run by `k` robots is the program itself. -/
theorem run_eq (k : ℕ) (hk : Assemble.Plane.TeamOk goal_fcom_ssync.team k) :
    Assemble.Plane.Compose.uniformRun axes_fcom_ssync goal_fcom_ssync
      (Assemble.Plane.LocalUnawareLook.readings parts_fcom_ssync axes_fcom_ssync goal_fcom_ssync)
      (Assemble.Plane.LocalUnawareLook.admitsIdle parts_fcom_ssync axes_fcom_ssync goal_fcom_ssync rfl)
      algU () k = ⟨k, program.run k, program_admissible k hk⟩ := by
  classical
  unfold Assemble.Plane.Compose.uniformRun
  exact dite_eq_left_of_eq_true (eq_true hk)

/-! ## The engine's round is the composed rule -/

/-- The position of robot `i` at round `t`. -/
noncomputable def posR {k : ℕ} {F : Multiset P} (e : Assemble.Plane.PlaneRun axes_fcom_ssync ((program.run k).at F)) (t : ℕ) (i : Fin k) :
    P := (e.conf t i).1.1

/-- The colour of robot `i` at round `t`. -/
noncomputable def colR {k : ℕ} {F : Multiset P} (e : Assemble.Plane.PlaneRun axes_fcom_ssync ((program.run k).at F)) (t : ℕ) (i : Fin k) :
    Fin 3 := (e.conf t i).1.2

/-- **The view the engine hands to the program is `unawareLocal`**: the filter removes exactly
the robots at the own point. -/
theorem key_actual {k : ℕ} (adv : PlaneAdv k) (cfg : Fin k → P × Fin 3) (i : Fin k) :
    key (Assemble.Plane.reindexPlaneView (d := .none) (a := .others) (j := 0) (planeSnapshot.view .others
      ((planeLightSystem k .none .unlimited .rigid .others 3).look adv cfg i))) =
      unawareLocal (adv.frames i) (fun j => (cfg j).1) (fun j => (cfg j).2) i := by
  classical
  have hinj := Assemble.Plane.LocalUnawareLook.toLocal_injective (adv.frames i)
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · ext y
    show y ∈ (visiblePositions .unlimited (adv.frames i) (fun j => (cfg j).1) i).toFinset ↔
      y ∈ (Finset.univ.image (fun j => (cfg j).1)).image (adv.frames i).toLocal
    simp only [visiblePositions, visibleRobots, Multiset.mem_toFinset, Multiset.mem_cons,
      Multiset.mem_map, Finset.mem_val, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image]
    constructor
    · rintro (rfl | ⟨j, -, rfl⟩)
      · exact ⟨_, ⟨i, rfl⟩, rfl⟩
      · exact ⟨_, ⟨j, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
      by_cases hj : j = i
      · exact Or.inl (by rw [hj])
      · exact Or.inr ⟨j, ⟨hj, trivial⟩, rfl⟩
  · ext ⟨y, c⟩
    show (y, c) ∈ ((visibleColoredRobots .unlimited (adv.frames i) (fun j => (cfg j).1)
      (fun j => (cfg j).2) i).toFinset.filter
        (fun q => q.1 ≠ (adv.frames i).toLocal (cfg i).1)) ↔
      (y, c) ∈ (Finset.univ.filter (fun j => (cfg j).1 ≠ (cfg i).1)).image
        (fun j => ((adv.frames i).toLocal (cfg j).1, (cfg j).2))
    simp only [visibleColoredRobots, visibleRobots, Finset.mem_filter, Multiset.mem_toFinset,
      Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and, Finset.mem_image,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨j, -, h1, h2⟩, hne⟩
      refine ⟨j, fun h => hne ?_, h1, h2⟩
      rw [← h1, h]
    · rintro ⟨j, hne, h1, h2⟩
      have hji : j ≠ i := by rintro rfl; exact hne rfl
      refine ⟨⟨j, ⟨hji, trivial⟩, h1, h2⟩, fun h => hne (hinj ?_)⟩
      rw [h1]; exact h

/-- **The engine's SSYNC round of a fault-free run is `ruleStep (teraiRule electRule)`**
(rigid moves: the destination is reached). -/
theorem step_eq {k : ℕ} {F : Multiset P} (e : Assemble.Plane.PlaneRun axes_fcom_ssync ((program.run k).at F)) (hnf : Common.NoFaults e)
    (t : ℕ) : (posR e (t + 1), colR e (t + 1)) =
      ruleStep (teraiRule electRule) (e.sched t) (e.adv t).frames (posR e t) (colR e t) := by
  classical
  have hst : ∀ i, e.conf (t + 1) i = Common.step _ _ (e.sched t) (e.adv t) (e.conf t) i :=
    fun i => hnf t i
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · by_cases hi : i ∈ e.sched t
    · simp only [ruleStep, hi, ite_true]
      show (e.conf (t + 1) i).1.1 = _
      rw [hst i, Common.step_active_position _ _ _ _ _ hi]
      show ((e.adv t).frames i).toGlobal (teraiRule electRule (key (Assemble.Plane.reindexPlaneView
        (d := .none) (a := .others) (j := 0) (planeSnapshot.view .others
          ((planeLightSystem k .none .unlimited .rigid .others 3).look (e.adv t)
            (fun j => (e.conf t j).1) i))))).2 = _
      exact congrArg (fun v => ((e.adv t).frames i).toGlobal (teraiRule electRule v).2)
        (key_actual (e.adv t) (fun j => (e.conf t j).1) i)
    · simp only [ruleStep, hi, ite_false]
      show (e.conf (t + 1) i).1.1 = (e.conf t i).1.1
      rw [hst i, Common.step_inactive _ _ _ _ _ hi]
  · by_cases hi : i ∈ e.sched t
    · simp only [ruleStep, hi, ite_true]
      show (e.conf (t + 1) i).1.2 = _
      rw [hst i, Common.step_active_light _ _ _ _ _ hi]
      show (teraiRule electRule (key (Assemble.Plane.reindexPlaneView
        (d := .none) (a := .others) (j := 0) (planeSnapshot.view .others
          ((planeLightSystem k .none .unlimited .rigid .others 3).look (e.adv t)
            (fun j => (e.conf t j).1) i))))).1 = _
      exact congrArg (fun v => (teraiRule electRule v).1)
        (key_actual (e.adv t) (fun j => (e.conf t j).1) i)
    · simp only [ruleStep, hi, ite_false]
      show (e.conf (t + 1) i).1.2 = (e.conf t i).1.2
      rw [hst i, Common.step_inactive _ _ _ _ _ hi]

/-- **Every fault-free fair SSYNC run with chirality frames from the preset colour gathers**
([Terai2023Gathering] Theorem 6): it reaches a form with all colours still A
(`exists_electRule`), and Algorithm 2 gathers from there (`alg2_gathers`). -/
theorem program_gathers {k : ℕ} {F : Multiset P} (e : Assemble.Plane.PlaneRun axes_fcom_ssync ((program.run k).at F))
    (hA0 : ∀ i, colR e 0 i = colA) (hs : Schedule.IsSSync e.sched)
    (hdet : ∀ t i, ((e.adv t).frames i).R.det = 1) (hnf : Common.NoFaults e) :
    ∃ T p, ∀ t ≥ T, ∀ i, posR e t i = p := by
  classical
  obtain ⟨hne, hfair⟩ := hs
  have hstep := step_eq e hnf
  have hex : ∃ t, Form (Finset.univ.image (posR e t)) :=
    Classical.choose_spec exists_electRule k (posR e) e.sched (fun t => (e.adv t).frames)
      hne hfair hdet (fun t ht => by
        rw [show posR e (t + 1) = (posR e (t + 1), colR e (t + 1)).1 from rfl, hstep t]
        exact ruleStep_not_form_fst electRule _ _ _ _ ht)
  set t0 := Nat.find hex with ht0
  have hcol : ∀ t ≤ t0, ∀ i, colR e t i = colA := by
    intro t
    induction t with
    | zero => intro _ i; exact hA0 i
    | succ t ih =>
      intro ht i
      have hnot : ¬ Form (Finset.univ.image (posR e t)) := Nat.find_min hex (by omega)
      rw [show colR e (t + 1) = (posR e (t + 1), colR e (t + 1)).2 from rfl, hstep t]
      by_cases hi : i ∈ e.sched t
      · exact ruleStep_not_form_snd electRule _ _ _ _ hnot i hi
      · rw [ruleStep_snd_inactive _ _ _ _ _ i hi]
        exact ih (by omega) i
  obtain ⟨T, p, hT⟩ := alg2_gathers k (fun s => posR e (t0 + s)) (fun s => colR e (t0 + s))
    (fun s => e.sched (t0 + s)) (fun s => (e.adv (t0 + s)).frames) (fun s => hne _)
    (fun i s => by
      obtain ⟨t', ht', hi⟩ := hfair i (t0 + s)
      exact ⟨t' - t0, by omega, by rw [show t0 + (t' - t0) = t' by omega]; exact hi⟩)
    (Nat.find_spec hex) (fun i => hcol t0 le_rfl i)
    (fun s hs => by
      show (posR e (t0 + s + 1), colR e (t0 + s + 1)) = _
      rw [hstep (t0 + s)]
      exact ruleStep_form electRule _ _ _ _ hs)
  refine ⟨t0 + T, p, fun t ht i => ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  have := hT (T + d) (by omega) i
  simpa only [add_assoc] using this

/-! ## The generated row -/

/-- The readings of the model are not the event branch (SSYNC is a round scheduler). -/
theorem not_events :
    ¬ (Assemble.Plane.LocalUnawareLook.readings parts_fcom_ssync axes_fcom_ssync goal_fcom_ssync).events := by
  intro h
  have h1 : Assemble.Plane.PlaneScheduler.ssync = Assemble.Plane.PlaneScheduler.async := h.1
  cases h1

/-- The program is admitted on every instance. -/
theorem algU_admits (w : model_fcom_ssync.World) : model_fcom_ssync.admits algU w := by
  change (Assemble.Plane.Compose.uniformRun axes_fcom_ssync goal_fcom_ssync
      (Assemble.Plane.LocalUnawareLook.readings parts_fcom_ssync axes_fcom_ssync goal_fcom_ssync)
      (Assemble.Plane.LocalUnawareLook.admitsIdle parts_fcom_ssync axes_fcom_ssync goal_fcom_ssync rfl)
      algU () w.1.1).1 = w.1.1
  rw [run_eq w.1.1 w.2.1]

/-- **The program solves every admitted instance** of `model_fcom_ssync` (every team of at
least three robots, every start, robots may share points). -/
theorem algU_solves (w : model_fcom_ssync.World) : model_fcom_ssync.Solves algU w := by
  change (Assemble.Plane.Compose.modelOf axes_fcom_ssync goal_fcom_ssync
      (Assemble.Plane.LocalUnawareLook.readings parts_fcom_ssync axes_fcom_ssync goal_fcom_ssync)).Solves
    (Assemble.Plane.Compose.uniformRun axes_fcom_ssync goal_fcom_ssync
      (Assemble.Plane.LocalUnawareLook.readings parts_fcom_ssync axes_fcom_ssync goal_fcom_ssync)
      (Assemble.Plane.LocalUnawareLook.admitsIdle parts_fcom_ssync axes_fcom_ssync goal_fcom_ssync rfl)
      algU () w.1.1) w
  rw [run_eq w.1.1 w.2.1]
  refine (Assemble.Plane.Compose.solves_iff_runs (goal := goal_fcom_ssync) _ not_events _ _).mpr
    ⟨rfl, fun h e he => ?_⟩
  obtain ⟨h0, hs, hfr, hnf⟩ := he
  refine (Assemble.Plane.Compose.Parts.gathering_goalRun_none (X := parts_fcom_ssync)
    (goal := goal_fcom_ssync) (g := goal_fcom_ssync) e w.1.2.pattern rfl rfl).mpr ?_
  have hA0 : ∀ i, colR e 0 i = colA := by
    intro i
    show (e.conf 0 i).1.2 = colA
    rw [h0]
    rfl
  have hfr' : ∀ t i, ((e.adv t).frames i).similarity ∈ Common.Plane.chiralityFrames :=
    hfr
  exact program_gathers e hA0 hs (fun t i => mem_chiralityFrames_similarity.mp (hfr' t i)) hnf

/-- A world of the model: three robots on the spread start. -/
noncomputable def w₀ : model_fcom_ssync.World :=
  ⟨⟨3, Assemble.Plane.Compose.spreadInstance 3⟩, show 3 ≤ 3 from le_refl 3, trivial, trivial⟩

/-- **[Terai2023Gathering] Theorem 6 over the generated model**: one uniform program with at
most 3 colours gathers every admitted instance of `model_fcom_ssync`. -/
theorem terai_claim :
    ClaimT model_fcom_ssync Bound.finite (Bound.atMost (fun _ => 3)) Bound.finite Bound.finite := by
  refine ⟨algU, 0, ⟨w₀, algU_admits w₀, trivial⟩, fun w _ => ?_, trivial, trivial,
    fun w _ => algU_solves w⟩
  change (Assemble.Plane.Compose.modelOf axes_fcom_ssync goal_fcom_ssync
      (Assemble.Plane.LocalUnawareLook.readings parts_fcom_ssync axes_fcom_ssync goal_fcom_ssync)).colours
    (Assemble.Plane.Compose.uniformRun axes_fcom_ssync goal_fcom_ssync
      (Assemble.Plane.LocalUnawareLook.readings parts_fcom_ssync axes_fcom_ssync goal_fcom_ssync)
      (Assemble.Plane.LocalUnawareLook.admitsIdle parts_fcom_ssync axes_fcom_ssync goal_fcom_ssync rfl)
      algU () w.1.1) ≤ 3
  rw [run_eq w.1.1 w.2.1]
  exact le_refl 3

end MobilityMatters.Survey.Gathering.FcomSsyncTeraiRun
