module

public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncTime.DiLuna2017Mutual.Program
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsSsyncNonrigid.Hull.Step
public import MobilityMatters.Assemble.Plane.EventCycles

@[expose] public section

/-!
# Mutual visibility, Lights ASYNC rigid ([DiLuna2017Mutual]): the event runs of `containProg` as abstract runs

Hub task #1862.  An admitted event run of `Program.containProg` becomes a run of a small global
transition system: positions, lights and one phase per robot.  The frame the adversary picks at a
*Look* is used up at once: the abstract *Look* chooses an outcome the rules T0-T6 permit on the
global view (`Program.Allowed`), and the *Compute* shows its light and starts its move.  A robot
that terminates has the phase `done`, so it shows `Ext` and has no later event.

| source | Lean name | status |
|---|---|---|
| the abstract run (ASYNC, rigid, opaque, [DiLuna2017Mutual] sect. 2 p. 8) | `GS`, `GStep`, `IsRun` | DEFINED |
| every admitted event run is an abstract run with the same positions | `abs_step`, `isRun_abs` | PROVED |
| [DiLuna2017Mutual] Theorem 5.1 on abstract runs | `SolvesStmt` | PROVED in the main file (`DiLuna2017Mutual.lean`), as `LineStart.solves` |
| the row from `SolvesStmt` | `row_of_solves` | PROVED (CONDITIONAL: `SolvesStmt`), hence PROVED through `LineStart.solves` |
-/

namespace MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.DiLuna2017Mutual.Run

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.DiLuna2017Mutual.Program
open MobilityMatters.Survey.MutualVisibility.LightsSsyncNonrigid.Hull.Frame (Sim)
open MobilityMatters.Survey.MutualVisibility.LightsSsyncNonrigid.Hull.Step (rotT toGlobal_sub)

/-- The phase of a robot: idle, holding the outcome of its *Look* (`fin`: it will halt), moving
to a target, or halted. -/
inductive Ph where
  | idle : Ph
  | decided (out : Fin 3 × P) (fin : Bool) : Ph
  | moving (y : P) : Ph
  | done : Ph

/-- The global state: positions, lights, phases. -/
structure GS (k : ℕ) where
  pos : Fin k → P
  lt : Fin k → Fin 3
  ph : Fin k → Ph

open Classical in
/-- What robot `i` sees in global coordinates (own robot included). -/
noncomputable def view {k : ℕ} (c : Config k) (l : Fin k → Fin 3) (i : Fin k) :
    Finset (P × Fin 3) :=
  (Finset.univ.filter (fun j => j = i ∨ SeesOpaque c i j)).image (fun j => (c j, l j))

/-- One event of the abstract run. -/
inductive GStep {k : ℕ} (g : GS k) : GS k → Prop
  | stay : GStep g g
  | look (i : Fin k) (out : Fin 3 × P) (fin : Bool) (h : g.ph i = .idle)
      (ha : Allowed (g.pos i) (g.lt i) (view g.pos g.lt i) out)
      (hf : fin = true ↔ Halts (g.pos i) (g.lt i) (view g.pos g.lt i)) :
      GStep g ⟨g.pos, g.lt, Function.update g.ph i (.decided out fin)⟩
  | compute (i : Fin k) (out : Fin 3 × P) (h : g.ph i = .decided out false) :
      GStep g ⟨g.pos, Function.update g.lt i out.1, Function.update g.ph i (.moving out.2)⟩
  | finish (i : Fin k) (out : Fin 3 × P) (h : g.ph i = .decided out true) :
      GStep g ⟨g.pos, Function.update g.lt i out.1, Function.update g.ph i .done⟩
  | progress (i : Fin k) (y q : P) (h : g.ph i = .moving y) (hq : q ∈ segment ℝ (g.pos i) y) :
      GStep g ⟨Function.update g.pos i q, g.lt, g.ph⟩
  | arrive (i : Fin k) (y : P) (h : g.ph i = .moving y) :
      GStep g ⟨Function.update g.pos i y, g.lt, Function.update g.ph i .idle⟩

/-- **An abstract run** from the points `start`: all robots idle with light `Off`; every robot
halts or looks again and again. -/
structure IsRun {k : ℕ} (start : Config k) (g : ℕ → GS k) : Prop where
  init : g 0 = ⟨start, fun _ => cO, fun _ => .idle⟩
  step : ∀ t, GStep (g t) (g (t + 1))
  fair : ∀ i T, (∃ t, (g t).ph i = .done) ∨
    ∃ t ≥ T, (g t).ph i = .idle ∧ ∃ out fin, (g (t + 1)).ph i = .decided out fin

/-! ## The engine bridge -/

section Bridge

variable {k : ℕ} {inst : PlaneInstance k}

/-- The snapshot read as positions and lights, in the frame `F`: the engine's view. -/
noncomputable def loc (F : Frame) (cf : Fin k → P × Fin 3) (i : Fin k) : Finset (P × Fin 3) :=
  Common.Multiplicity.observe .none ((F.toLocal (cf i).1, (cf i).2) ::ₘ
      sightColoredRobots MobilityMatters.Plane.Visibility.unlimited
        (fun c i j => SeesOpaque c i j) F (fun j => (cf j).1) (fun j => (cf j).2) i)

theorem loc_image (F : Frame) (cf : Fin k → P × Fin 3) (i : Fin k) :
    img F.toGlobal (loc F cf i) = view (fun j => (cf j).1) (fun j => (cf j).2) i := by
  classical
  ext x
  unfold img loc view
  rw [Finset.mem_image, Finset.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [Common.Multiplicity.observe_none_mem, Multiset.mem_cons] at hy
    rcases hy with rfl | hy
    · exact ⟨i, by simp, by simp only [Frame.toGlobal_toLocal]⟩
    · obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.1 hy
      have hj' : j ∈ sightRobots MobilityMatters.Plane.Visibility.unlimited
          (fun c i j => SeesOpaque c i j) (fun j => (cf j).1) i := hj
      simp only [sightRobots, Finset.mem_filter] at hj'
      exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inr hj'.2⟩,
        by simp only [Frame.toGlobal_toLocal]⟩
  · rintro ⟨j, hj, rfl⟩
    refine ⟨(F.toLocal (cf j).1, (cf j).2), ?_, by simp only [Frame.toGlobal_toLocal]⟩
    rw [Common.Multiplicity.observe_none_mem, Multiset.mem_cons]
    by_cases hji : j = i
    · left; rw [hji]
    · right
      refine Multiset.mem_map.2 ⟨j, ?_, rfl⟩
      show j ∈ sightRobots MobilityMatters.Plane.Visibility.unlimited
        (fun c i j => SeesOpaque c i j) (fun j => (cf j).1) i
      simp only [sightRobots, visibleRobots, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨hji, trivial⟩, (Finset.mem_filter.1 hj).2.resolve_left hji⟩

/-- The outcome of a *Look* with frame `F` and snapshot `cf`, in global coordinates. -/
noncomputable def outOf (F : Frame) (cf : Fin k → P × Fin 3) (i : Fin k) : Fin 3 × P :=
  ((rule (F.toLocal (cf i).1) (cf i).2 (loc F cf i)).1,
    F.toGlobal (rule (F.toLocal (cf i).1) (cf i).2 (loc F cf i)).2)

/-- Whether that *Look* makes the robot halt. -/
noncomputable def finOf (F : Frame) (cf : Fin k → P × Fin 3) (i : Fin k) : Bool :=
  @decide (Halts (F.toLocal (cf i).1) (cf i).2 (loc F cf i)) (Classical.propDecidable _)

theorem sim_toGlobal (F : Frame) : Sim F.toGlobal (rotT F) F.scale⁻¹ :=
  ⟨inv_pos.2 F.scale_pos, toGlobal_sub F⟩

theorem outOf_allowed (F : Frame) (cf : Fin k → P × Fin 3) (i : Fin k) :
    Allowed (cf i).1 (cf i).2 (view (fun j => (cf j).1) (fun j => (cf j).2) i) (outOf F cf i) := by
  have h := allowed_sim (sim_toGlobal F) _ _ _ _
    (rule_allowed (F.toLocal (cf i).1) (cf i).2 (loc F cf i))
  rw [Frame.toGlobal_toLocal, loc_image] at h
  exact h

theorem finOf_iff (F : Frame) (cf : Fin k → P × Fin 3) (i : Fin k) :
    finOf F cf i = true ↔
      Halts (cf i).1 (cf i).2 (view (fun j => (cf j).1) (fun j => (cf j).2) i) := by
  unfold finOf
  rw [@decide_eq_true_iff _ (Classical.propDecidable _), ← halts_img (sim_toGlobal F), Frame.toGlobal_toLocal, loc_image]

open Classical in
/-- The abstract phase of robot `i` at time `t`. -/
noncomputable def absPh (r : Program.Run k inst) (t : ℕ) (i : Fin k) : Ph :=
  if ∃ s < t, r.HaltsAt s i then .done else
    match (r.state t).phase i with
    | .idle => .idle
    | .looked a cf => .decided (outOf ((show PlaneAdv k from a).frames i) cf i)
        (finOf ((show PlaneAdv k from a).frames i) cf i)
    | .moving y => .moving y

/-- The lights at time `t`. -/
noncomputable def ltAt (r : Program.Run k inst) (t : ℕ) : Fin k → Fin 3 :=
  fun j => ((r.state t).conf j).1.2

/-- The abstract state at time `t`. -/
noncomputable def absS (r : Program.Run k inst) (t : ℕ) : GS k :=
  ⟨r.posAt t, ltAt r t, absPh r t⟩

theorem eq_upd {β : Type*} {f f' : Fin k → β} {i : Fin k} {v : β} (h1 : f' i = v)
    (h2 : ∀ j, j ≠ i → f' j = f j) : f' = Function.update f i v := by
  funext j
  by_cases hj : j = i
  · subst hj; rw [Function.update_self, h1]
  · rw [Function.update_of_ne hj, h2 j hj]

/-- Termination at time `t`, read on the abstract outcome. -/
theorem haltsAt_iff (r : Program.Run k inst) (t : ℕ) (i : Fin k) :
    r.HaltsAt t i ↔ r.ev t = .compute i ∧ ∃ a cf, (r.state t).phase i = .looked a cf ∧
      finOf ((show PlaneAdv k from a).frames i) cf i = true :=
  ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩

theorem absPh_succ_of_not {r : Program.Run k inst} {t : ℕ} {i : Fin k} (h : ¬ r.HaltsAt t i) :
    (∃ s < t + 1, r.HaltsAt s i) ↔ ∃ s < t, r.HaltsAt s i := by
  constructor
  · rintro ⟨s, hs, h1⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hs with h2 | rfl
    · exact ⟨s, h2, h1⟩
    · exact absurd h1 h
  · rintro ⟨s, hs, h1⟩
    exact ⟨s, Nat.lt_succ_of_lt hs, h1⟩

/-- A robot without an event keeps its abstract phase. -/
theorem absPh_other {r : Program.Run k inst} {t : ℕ} {i : Fin k} (h : ¬ r.HaltsAt t i)
    (hp : (r.state (t + 1)).phase i = (r.state t).phase i) : absPh r (t + 1) i = absPh r t i := by
  unfold absPh
  rw [hp]
  by_cases h1 : ∃ s < t, r.HaltsAt s i
  · rw [ite_eq_left h1, ite_eq_left ((absPh_succ_of_not h).2 h1)]
  · rw [ite_eq_right h1, ite_eq_right (mt (absPh_succ_of_not h).1 h1)]

theorem absPh_live {r : Program.Run k inst} {t : ℕ} {i : Fin k} (h : ¬ ∃ s < t, r.HaltsAt s i) :
    absPh r t i = match (r.state t).phase i with
      | .idle => .idle
      | .looked a cf => .decided (outOf ((show PlaneAdv k from a).frames i) cf i)
          (finOf ((show PlaneAdv k from a).frames i) cf i)
      | .moving y => .moving y := by
  unfold absPh
  rw [ite_eq_right h]

/-- **Every event of an admitted run is an abstract event.** -/
theorem abs_step {r : Program.Run k inst} {d : PlaneEventCrash r} (hadm : RunAdmitted inst r d)
    (t : ℕ) : GStep (absS r t) (absS r (t + 1)) := by
  obtain ⟨-, -, -, -, hdead⟩ := hadm
  have hst : r.state (t + 1) = (r.state t).run _ _ (r.adv t) (r.ev t) := rfl
  have hlive : ∀ i, (r.ev t).robot = some i → ¬ ∃ s < t, r.HaltsAt s i := by
    rintro i hi ⟨s, hs, h⟩
    exact hdead i s h t hs hi
  have hnc : ∀ i, r.ev t ≠ .compute i → ¬ r.HaltsAt t i := fun i h h1 => h h1.2.1
  have hsame : r.state (t + 1) = r.state t → (∀ i, ¬ r.HaltsAt t i) →
      GStep (absS r t) (absS r (t + 1)) := by
    intro h1 h2
    have : absS r (t + 1) = absS r t := by
      unfold absS PlaneEventRun.posAt Assemble.PlaneEvents.ERun.pos ltAt
      rw [h1]
      congr 1
      funext i
      exact absPh_other (h2 i) (by rw [h1])
    rw [this]; exact .stay
  cases hev : r.ev t with
  | idle => exact hsame (by rw [hst, hev]; rfl) fun i => hnc i (by rw [hev]; exact nofun)
  | look i =>
    have hH : ∀ j, ¬ r.HaltsAt t j := fun j => hnc j (by rw [hev]; exact nofun)
    cases hph : (r.state t).phase i with
    | idle =>
      have h1 : r.state (t + 1) = { r.state t with
          phase := Function.update (r.state t).phase i (.looked (r.adv t) (r.state t).seen) } := by
        rw [hst, hev]; simp only [Assemble.PlaneEvents.EState.run, hph]
      have hl := hlive i (by rw [hev]; rfl)
      have hl' : ¬ ∃ s < t + 1, r.HaltsAt s i := by rwa [absPh_succ_of_not (hH i)]
      have h2 : absS r (t + 1) = ⟨(absS r t).pos, (absS r t).lt, Function.update (absS r t).ph i
          (.decided (outOf ((show PlaneAdv k from r.adv t).frames i) (r.state t).seen i)
            (finOf ((show PlaneAdv k from r.adv t).frames i) (r.state t).seen i))⟩ := by
        unfold absS PlaneEventRun.posAt Assemble.PlaneEvents.ERun.pos ltAt
        rw [h1]
        congr 1
        funext j
        by_cases hj : j = i
        · subst hj
          rw [Function.update_self, absPh_live hl', h1]
          simp only [Function.update_self]
        · rw [Function.update_of_ne hj]
          exact absPh_other (hH j) (by rw [h1]; exact Function.update_of_ne hj _ _)
      rw [h2]
      refine .look i _ _ ?_ ?_ ?_
      · show absPh r t i = _
        rw [absPh_live hl, hph]
      · exact outOf_allowed _ _ _
      · exact finOf_iff _ _ _
    | looked a cf =>
      exact hsame (by rw [hst, hev]; simp only [Assemble.PlaneEvents.EState.run, hph]) hH
    | moving y => exact hsame (by rw [hst, hev]; simp only [Assemble.PlaneEvents.EState.run, hph]) hH
  | compute i =>
    cases hph : (r.state t).phase i with
    | looked a cf =>
      have hl := hlive i (by rw [hev]; rfl)
      set F := (show PlaneAdv k from a).frames i with hF
      have hO : ∀ j, j ≠ i → ¬ r.HaltsAt t j := fun j hj => hnc j (by
        rw [hev]; intro h; injection h with h; exact hj h.symm)
      have hc : ∀ j, j ≠ i → (r.state (t + 1)).conf j = (r.state t).conf j := fun j hj => by
        rw [hst, hev]; simp only [Assemble.PlaneEvents.EState.run, hph]
        exact Function.update_of_ne hj _ _
      have hp : ∀ j, j ≠ i → (r.state (t + 1)).phase j = (r.state t).phase j := fun j hj => by
        rw [hst, hev]; simp only [Assemble.PlaneEvents.EState.run, hph, Function.update_of_ne hj]
      have hci : ((r.state (t + 1)).conf i).1 =
          (((r.state t).conf i).1.1, (outOf F cf i).1) := by
        rw [hst, hev]; simp only [Assemble.PlaneEvents.EState.run, hph]
        exact (congrArg Prod.fst (Function.update_self i _ (r.state t).conf)).trans rfl
      have hpi : (r.state (t + 1)).phase i = .moving (outOf F cf i).2 := by
        rw [hst, hev]; simp only [Assemble.PlaneEvents.EState.run, hph, Function.update_self]; rfl
      have hP : r.posAt (t + 1) = r.posAt t := by
        funext j
        show ((r.state (t + 1)).conf j).1.1 = ((r.state t).conf j).1.1
        by_cases hj : j = i
        · subst hj; rw [hci]
        · rw [hc j hj]
      have hL : ltAt r (t + 1) = Function.update (ltAt r t) i (outOf F cf i).1 :=
        eq_upd (congrArg Prod.snd hci) fun j hj => congrArg (fun x => x.1.2) (hc j hj)
      have hphi : (absS r t).ph i = .decided (outOf F cf i) (finOf F cf i) := by
        show absPh r t i = _
        rw [absPh_live hl, hph]
      cases hfin : finOf F cf i with
      | true =>
        have h2 : absS r (t + 1) = ⟨(absS r t).pos, Function.update (absS r t).lt i (outOf F cf i).1,
            Function.update (absS r t).ph i .done⟩ := by
          unfold absS
          rw [hP, hL]
          congr 1
          funext j
          by_cases hj : j = i
          · subst hj
            rw [Function.update_self]
            unfold absPh
            rw [ite_eq_left ⟨t, Nat.lt_succ_self t, (haltsAt_iff r t j).2 ⟨hev, a, cf, hph, hfin⟩⟩]
          · rw [Function.update_of_ne hj]
            exact absPh_other (hO j hj) (hp j hj)
        rw [h2]
        exact .finish i _ (by rw [hphi, hfin])
      | false =>
        have hni : ¬ r.HaltsAt t i := by
          rw [haltsAt_iff]
          rintro ⟨-, a', cf', h1, h3⟩
          rw [hph] at h1
          injection h1 with e1 e2
          subst e1; subst e2
          rw [hfin] at h3
          exact Bool.false_ne_true h3
        have h2 : absS r (t + 1) = ⟨(absS r t).pos, Function.update (absS r t).lt i (outOf F cf i).1,
            Function.update (absS r t).ph i (.moving (outOf F cf i).2)⟩ := by
          unfold absS
          rw [hP, hL]
          congr 1
          funext j
          by_cases hj : j = i
          · subst hj
            rw [Function.update_self, absPh_live (by rwa [absPh_succ_of_not hni]), hpi]
          · rw [Function.update_of_ne hj]
            exact absPh_other (hO j hj) (hp j hj)
        rw [h2]
        exact .compute i _ (by rw [hphi, hfin])
    | idle =>
      refine hsame (by rw [hst, hev]; simp only [Assemble.PlaneEvents.EState.run, hph]) fun j hj => ?_
      obtain ⟨h1, a, cf, h3, -⟩ := (haltsAt_iff r t j).1 hj
      rw [hev] at h1; injection h1 with h1; subst h1
      rw [hph] at h3; cases h3
    | moving y =>
      refine hsame (by rw [hst, hev]; simp only [Assemble.PlaneEvents.EState.run, hph]) fun j hj => ?_
      obtain ⟨h1, a, cf, h3, -⟩ := (haltsAt_iff r t j).1 hj
      rw [hev] at h1; injection h1 with h1; subst h1
      rw [hph] at h3; cases h3
  | progress i q =>
    have hH : ∀ j, ¬ r.HaltsAt t j := fun j => hnc j (by rw [hev]; exact nofun)
    cases hph : (r.state t).phase i with
    | moving y =>
      by_cases hq : (show P from q) ∈ segment ℝ (r.posAt t i) (show P from y)
      · have h1 : r.state (t + 1) = ⟨Function.update (r.state t).conf i
            ((q, ((r.state t).conf i).1.2), ((r.state t).conf i).2), (r.state t).phase⟩ := by
          rw [hst, hev]; simp only [Assemble.PlaneEvents.EState.run, hph]
          exact ite_eq_left hq
        have h2 : absS r (t + 1) = ⟨Function.update (absS r t).pos i q, (absS r t).lt,
            (absS r t).ph⟩ := by
          have hc : ∀ j, j ≠ i → (r.state (t + 1)).conf j = (r.state t).conf j := fun j hj => by
            rw [h1]; exact Function.update_of_ne hj _ _
          have hi : ((r.state (t + 1)).conf i).1 = (q, ((r.state t).conf i).1.2) := by
            rw [h1]; exact congrArg Prod.fst (Function.update_self i _ (r.state t).conf)
          have e1 : r.posAt (t + 1) = Function.update (r.posAt t) i q :=
            eq_upd (congrArg Prod.fst hi) fun j hj => congrArg (fun x => x.1.1) (hc j hj)
          have e2 : ltAt r (t + 1) = ltAt r t := by
            funext j
            by_cases hj : j = i
            · subst hj; have h9 := congrArg Prod.snd hi; exact h9
            · exact congrArg (fun x => x.1.2) (hc j hj)
          unfold absS
          rw [e1, e2]
          congr 1
          funext j
          exact absPh_other (hH j) (by rw [h1])
        rw [h2]
        refine .progress i y q ?_ hq
        show absPh r t i = _
        rw [absPh_live (hlive i (by rw [hev]; rfl)), hph]
      · refine hsame ?_ hH
        rw [hst, hev]; simp only [Assemble.PlaneEvents.EState.run, hph]
        exact ite_eq_right hq
    | idle => exact hsame (by rw [hst, hev]; simp only [Assemble.PlaneEvents.EState.run, hph]) hH
    | looked a cf => exact hsame (by rw [hst, hev]; simp only [Assemble.PlaneEvents.EState.run, hph]) hH
  | arrive i =>
    have hH : ∀ j, ¬ r.HaltsAt t j := fun j => hnc j (by rw [hev]; exact nofun)
    cases hph : (r.state t).phase i with
    | moving y =>
      have hl := hlive i (by rw [hev]; rfl)
      have h1 : r.state (t + 1) = ⟨Function.update (r.state t).conf i
            ((y, ((r.state t).conf i).1.2), ((r.state t).conf i).2),
            Function.update (r.state t).phase i .idle⟩ := by
        rw [hst, hev]; simp only [Assemble.PlaneEvents.EState.run, hph]
      have h2 : absS r (t + 1) = ⟨Function.update (absS r t).pos i y, (absS r t).lt,
          Function.update (absS r t).ph i .idle⟩ := by
        have hc : ∀ j, j ≠ i → (r.state (t + 1)).conf j = (r.state t).conf j := fun j hj => by
          rw [h1]; exact Function.update_of_ne hj _ _
        have hi : ((r.state (t + 1)).conf i).1 = (y, ((r.state t).conf i).1.2) := by
          rw [h1]; exact congrArg Prod.fst (Function.update_self i _ (r.state t).conf)
        have e1 : r.posAt (t + 1) = Function.update (r.posAt t) i y :=
          eq_upd (congrArg Prod.fst hi) fun j hj => congrArg (fun x => x.1.1) (hc j hj)
        have e2 : ltAt r (t + 1) = ltAt r t := by
          funext j
          by_cases hj : j = i
          · subst hj; have h9 := congrArg Prod.snd hi; exact h9
          · exact congrArg (fun x => x.1.2) (hc j hj)
        unfold absS
        rw [e1, e2]
        congr 1
        funext j
        by_cases hj : j = i
        · subst hj
          rw [Function.update_self, absPh_live (by rwa [absPh_succ_of_not (hH j)]), h1]
          simp only [Function.update_self]
        · rw [Function.update_of_ne hj]
          exact absPh_other (hH j) (by rw [h1]; exact Function.update_of_ne hj _ _)
      rw [h2]
      refine .arrive i y ?_
      show absPh r t i = _
      rw [absPh_live hl, hph]
    | idle => exact hsame (by rw [hst, hev]; simp only [Assemble.PlaneEvents.EState.run, hph]) hH
    | looked a cf => exact hsame (by rw [hst, hev]; simp only [Assemble.PlaneEvents.EState.run, hph]) hH

/-- **The bridge**: an admitted event run is an abstract run with the same positions. -/
theorem isRun_abs {r : Program.Run k inst} {d : PlaneEventCrash r} (hadm : RunAdmitted inst r d) :
    IsRun inst.start (absS r) := by
  refine ⟨?_, abs_step hadm, fun i T => ?_⟩
  · have h0 : r.c₀ = _ := hadm.1
    have h1 : absPh r 0 = fun _ => .idle := by
      funext i
      rw [absPh_live (by rintro ⟨s, hs, -⟩; exact absurd hs (Nat.not_lt_zero s))]
      rfl
    unfold absS
    rw [h1]
    show GS.mk (fun i => (r.c₀ i).1.1) (fun i => (r.c₀ i).1.2) _ = _
    rw [h0]
    rfl
  · obtain ⟨-, -, hcr, hfair, -⟩ := hadm
    by_cases hh : r.Halts i
    · obtain ⟨s, hs⟩ := hh
      refine Or.inl ⟨s + 1, ?_⟩
      show absPh r (s + 1) i = _
      unfold absPh
      rw [ite_eq_left ⟨s, Nat.lt_succ_self s, hs⟩]
    · right
      have hcr' : d.crashed = ∅ := (Set.ncard_eq_zero hcr.1).1 (Nat.le_zero.1 hcr.2)
      obtain ⟨a, b, ha, -, ⟨hev, hid⟩, -⟩ := Assemble.PlaneEvents.ERun.cycle_of_completes r
        (hfair i (by rw [hcr']; exact Set.notMem_empty i) hh) T
      have hn : ∀ t, ¬ ∃ s < t, r.HaltsAt s i := fun t ⟨s, _, hs⟩ => hh ⟨s, hs⟩
      refine ⟨a, ha, ?_, outOf ((show PlaneAdv k from r.adv a).frames i) (r.state a).seen i,
        finOf ((show PlaneAdv k from r.adv a).frames i) (r.state a).seen i, ?_⟩
      · show absPh r a i = _
        rw [absPh_live (hn a), hid]
      · show absPh r (a + 1) i = _
        have h1 : (r.state (a + 1)).phase i = .looked (r.adv a) (r.state a).seen := by
          show ((r.state a).run _ _ (r.adv a) (r.ev a)).phase i = _
          rw [hev]; simp only [Assemble.PlaneEvents.EState.run, hid, Function.update_self]
        rw [absPh_live (hn _), h1]

end Bridge

/-- **Safety and progress of the abstract runs.** -/
def SolvesStmt : Prop :=
  ∀ (k : ℕ) (start : Config k), 2 ≤ k → Function.Injective start → ∀ g : ℕ → GS k,
    IsRun start g → (∀ t, Function.Injective (g t).pos) ∧
      ∃ T, ∀ t ≥ T, (g t).pos = (g T).pos ∧ ∀ i j, i ≠ j → SeesOpaque (g T).pos i j

/-- **The row from the abstract statement.** -/
theorem row_of_solves (h : SolvesStmt) :
    Claims.mutual_visibility.obligation_DiLuna2017Mutual_lights_async_time_0_at_model := by
  refine row_of_stmts ?_ ?_
  · intro k inst hk hinj r d hadm t i _ j _ hij
    exact fun h1 => hij ((h k inst.start hk hinj _ (isRun_abs hadm)).1 t h1)
  · intro k inst hk hinj r d hadm
    obtain ⟨T, hT⟩ := (h k inst.start hk hinj _ (isRun_abs hadm)).2
    refine ⟨T, fun i t ht => congrFun (hT t ht).1 i, fun t ht i _ j _ hij => ?_⟩
    have h1 : r.posAt t = r.posAt T := (hT t ht).1
    rw [h1]
    exact (hT T le_rfl).2 i j hij

end MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.DiLuna2017Mutual.Run
