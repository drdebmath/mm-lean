module

public import MobilityMatters.Survey.Gathering.TwoRobotMirror
public import MobilityMatters.Plane.FrameDist

@[expose] public section

/-!
# Two FSTA robots on the line through them: the engine round of a "line program"

Shared infrastructure for the FSTA rendezvous solvers in the models with a unit of distance
(`proof/plane-unit-distance-fix.md`, Session 2): Algorithm 4 of [Flocchini2016Constant] (row 46,
`δ` known) and NS-FSTA-3-color of [Masuzawa2026Disorientation] (rows 49, 50, fixed unit).

A **line program** with `c` colours is a rule `ρ : ℝ → Fin c → Fin c × ℝ`: from the *locally
measured* distance `d` to the other robot and its own colour `a`, a robot takes the colour
`(ρ d a).1` and moves to `own + (ρ d a).2 • (other - own)` (its local coordinates).  The local
distance is `scale * dist` (`dist_toLocal`), and the destination is a point of the line through
the robots, which every frame preserves.  So one engine round is the **analytic round**
`lineRound` (`line_step`): an active robot `i` goes towards the global point
`x i + λ • (x j - x i)`, `λ = (ρ (sᵢ * |x i - x j|) aᵢ).2`, `sᵢ` the scale of its frame in that
round, with the movement of the axes (`moveTo`).

`solves_of_line`: an analytic convergence theorem for `lineRound` under fair SSYNC schedules and
the unit constraint on the scales discharges `Solves` in the fixed-team model
`compose (axesU .fsta mv .ssync u) goal (partsOf (axesU .fsta mv .ssync u) goal)`.
-/

namespace MobilityMatters.Survey.Gathering.TwoFstaLine

open Classical MobilityMatters MobilityMatters.Common MobilityMatters.Plane
  MobilityMatters.Assemble.Plane MobilityMatters.Formalization
  MobilityMatters.Survey.Gathering.Models MobilityMatters.Survey.Gathering.TwoRobotNormalised
  MobilityMatters.Survey.Gathering.TwoRobotMirror
open MobilityMatters.Assemble.Plane.Compose
open MobilityMatters.Assemble.Plane.SplitCheck (partsOf goalOf goalOf_gathering memoryOf_access)

/-! ## Frames are similarities -/

/-- A frame scales every distance by its unit. -/
theorem dist_toLocal (F : Frame) (x y : P) :
    dist (F.toLocal x) (F.toLocal y) = F.scale * dist x y := MobilityMatters.Survey.PatternFormation.Shared.frame_dist_toLocal F x y

/-- For every frame `F`, the map `F.toLocal` to local coordinates is injective, because `F.toGlobal`
undoes it. Used in `otherPos_view`. -/
theorem toLocal_injective' (F : Frame) : Function.Injective F.toLocal := by
  intro x y h
  have hg := congrArg F.toGlobal h
  simpa only [Frame.toGlobal_toLocal] using hg

/-- A frame maps the points of the line through two points to the same points of the line
through their images. -/
theorem toGlobal_line (F : Frame) (x y : P) (l : ℝ) :
    F.toGlobal (F.toLocal x + l • (F.toLocal y - F.toLocal x)) = x + l • (y - x) := by
  have h : F.toLocal x + l • (F.toLocal y - F.toLocal x) = F.toLocal (x + l • (y - x)) := by
    apply WithLp.ofLp_injective
    simp only [Frame.toLocal, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sub,
      WithLp.ofLp_toLp]
    rw [show x.ofLp + l • (y.ofLp - x.ofLp) - F.origin.ofLp =
      (x.ofLp - F.origin.ofLp) + l • ((y.ofLp - F.origin.ofLp) - (x.ofLp - F.origin.ofLp))
      by abel]
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sub]
    module
  rw [h, Frame.toGlobal_toLocal]

/-! ## The view and the program -/

/-- The FSTA view of a two-robot team with `c` colours, without multiplicity detection. -/
abbrev FView (c : ℕ) := LightView .none (Fin c) 2

/-- The other robot's local position: the seen position other than the robot's own (the own
position when the two robots share a point). -/
noncomputable def otherPos {c : ℕ} (v : FView c) : P :=
  if h : (v.seen.erase v.own).Nonempty then h.choose else v.own

/-- **The line program** of the rule `ρ`, with the fallback colour `a0` (never used: an FSTA
robot always reads its own colour). -/
noncomputable def lineCompute {c : ℕ} (ρ : ℝ → Fin c → Fin c × ℝ) (a0 : Fin c) (v : FView c) :
    (ℕ → Bool) × Fin c × P :=
  let o := otherPos v
  let a := v.ownLight.getD a0
  let r := ρ (dist v.own o) a
  (fun _ => false, r.1, v.own + r.2 • (o - v.own))

/-- The line program as an algorithm of the two-robot FSTA axes, starting with colour `a0`. -/
noncomputable def lineAlgo (mv : PlaneMovement) (sch : PlaneScheduler) (u : PlaneUnit) {c : ℕ}
    (ρ : ℝ → Fin c → Fin c × ℝ) (a0 : Fin c) : PlaneAlgo (axesU .fsta mv sch u) 2 where
  c := c
  init := fun _ => false
  initLight := a0
  compute := fun v => lineCompute ρ a0 v

/-- For every movement `mv`, scheduler `sch`, unit `u`, rule `ρ` and initial colour `a0`, the line
program `lineAlgo mv sch u ρ a0` is admissible for the parts of the FSTA axes and any `goal` whose
team is two (`ht`). Used to define `lineModelAlgo`. -/
theorem lineAlgo_admissible (mv : PlaneMovement) (sch : PlaneScheduler) (u : PlaneUnit) {c : ℕ}
    (ρ : ℝ → Fin c → Fin c × ℝ) (a0 : Fin c) (goal : PlaneGoal) (ht : goal.team = .two) :
    (partsOf (axesU .fsta mv sch u) goal).AlgoAdmissible (axesU .fsta mv sch u) goal (lineAlgo mv
        sch u ρ a0) := by
  refine ⟨planeLightSystem_fsta _ _ _ _ _, ?_, ?_⟩
  · intro s s' v
    rfl
  · rw [ht]; rfl

/-! ## One engine round -/

/-- Where a robot at `p` that heads for `D` stops, with the movement `mv` and the adversary's
travel `τ`. -/
noncomputable def moveTo : PlaneMovement → P → P → ℝ → P
  | .rigid, _, D, _ => D
  | .nonRigid δ, p, D, τ => stopPoint p D τ δ

/-- The global target of robot `i` in a round with the scale `s`. -/
noncomputable def target {c : ℕ} (ρ : ℝ → Fin c → Fin c × ℝ) (s : ℝ) (cfg : Fin 2 → P × Fin c)
    (i : Fin 2) : P :=
  (cfg i).1 + (ρ (s * dist (cfg i).1 (cfg (oth i)).1) (cfg i).2).2 • ((cfg (oth i)).1 - (cfg i).1)

/-- **The analytic round** of a line program: the active robots head for their targets, with the
scales `s` and the travels `τ` of the round. -/
noncomputable def lineRound (mv : PlaneMovement) {c : ℕ} (ρ : ℝ → Fin c → Fin c × ℝ)
    (A : Set (Fin 2)) (s τ : Fin 2 → ℝ) (cfg : Fin 2 → P × Fin c) : Fin 2 → P × Fin c :=
  fun i => if i ∈ A then
      (moveTo mv (cfg i).1 (target ρ (s i) cfg i) (τ i),
        (ρ (s i * dist (cfg i).1 (cfg (oth i)).1) (cfg i).2).1)
    else cfg i

section Step

variable {mv : PlaneMovement} {sch : PlaneScheduler} {u : PlaneUnit} {c : ℕ}
  (ρ : ℝ → Fin c → Fin c × ℝ) (a0 : Fin c)

/-- On the FSTA view, in the frame `F`, of a robot at `x` with colour `a` that sees a robot at `y`,
`otherPos` returns `F.toLocal y`. This holds also when `x = y`. Used in `lineCompute_view`. -/
theorem otherPos_view (F : Frame) (x y : P) (a : Fin c) :
    otherPos (⟨F.toLocal x, Multiplicity.observe .none (F.toLocal x ::ₘ {F.toLocal y}), some a,
      Multiplicity.observe .none (0 : Multiset (P × Fin c))⟩ : FView c) = F.toLocal y := by
  unfold otherPos
  by_cases hxy : x = y
  · subst hxy
    have : ((Multiplicity.observe .none (F.toLocal x ::ₘ {F.toLocal x}) : Finset P).erase
        (F.toLocal x)) = ∅ := by
      ext z; simp [Multiplicity.observe]
    simp only [this, Finset.not_nonempty_empty, dite_false]
  · have hl : F.toLocal x ≠ F.toLocal y := fun h => hxy (toLocal_injective' F h)
    have he : ((Multiplicity.observe .none (F.toLocal x ::ₘ {F.toLocal y}) : Finset P).erase
        (F.toLocal x)) = {F.toLocal y} := by
      ext z
      simp only [Multiplicity.observe, Finset.mem_erase, Multiset.mem_toFinset,
        Multiset.mem_cons, Multiset.mem_singleton, Finset.mem_singleton]
      constructor
      · rintro ⟨h1, h2 | h2⟩
        · exact absurd h2 h1
        · exact h2
      · rintro rfl; exact ⟨Ne.symm hl, Or.inr rfl⟩
    have hne : ((Multiplicity.observe .none (F.toLocal x ::ₘ {F.toLocal y}) : Finset P).erase
        (F.toLocal x)).Nonempty := by rw [he]; exact Finset.singleton_nonempty _
    rw [dif_pos hne]
    have key : ∀ z ∈ ((Multiplicity.observe .none (F.toLocal x ::ₘ {F.toLocal y}) : Finset P).erase
        (F.toLocal x)), z = F.toLocal y := by
      rw [he]; intro z hz; exact Finset.mem_singleton.1 hz
    exact key _ hne.choose_spec

/-- The line program on the view of a robot at `x` that sees a robot at `y`. -/
theorem lineCompute_view (F : Frame) (x y : P) (a : Fin c) :
    lineCompute ρ a0 (⟨F.toLocal x, Multiplicity.observe .none (F.toLocal x ::ₘ {F.toLocal y}),
      some a, Multiplicity.observe .none (0 : Multiset (P × Fin c))⟩ : FView c) =
      (fun _ => false, (ρ (F.scale * dist x y) a).1,
        F.toLocal x + (ρ (F.scale * dist x y) a).2 • (F.toLocal y - F.toLocal x)) := by
  simp only [lineCompute, otherPos_view, dist_toLocal, Option.getD_some]

/-- In the engine's system for the FSTA axes, robot `i` with the local destination `a` ends where
`moveTo mv` puts it: from its position towards the global point `(adv.frames i).toGlobal a`, with the
adversary's travel `adv.travel i`. It covers rigid and non-rigid `mv`. Used in `line_step`. -/
theorem sys_move {alg : PlaneAlgo (axesU .fsta mv sch u) 2} (adv : PlaneAdv 2)
    (pos : Fin 2 → P × Fin alg.c) (i : Fin 2) (a : P) :
    (PlaneAlgo.system (axesU .fsta mv sch u) alg).move adv pos i a =
      moveTo mv (pos i).1 ((adv.frames i).toGlobal a) (adv.travel i) := by
  cases mv <;> rfl

/-- The FSTA view of robot `i` in the engine. -/
theorem line_view (A : Set (Fin 2)) (adv : PlaneAdv 2)
    (cfg : Configuration (PlaneAlgo.system (axesU .fsta mv sch u) (lineAlgo mv sch u ρ a0))
      (planeState (axesU .fsta mv sch u).memory)) (i : Fin 2) :
    planeSnapshot.view (d := .none) (c := c) (n := 2) .own
        ((PlaneAlgo.system (axesU .fsta mv sch u) (lineAlgo mv sch u ρ a0)).look adv
          (fun j => (cfg j).1) i) =
      (⟨(adv.frames i).toLocal (cfg i).1.1,
        Multiplicity.observe .none ((adv.frames i).toLocal (cfg i).1.1 ::ₘ
          {(adv.frames i).toLocal (cfg (oth i)).1.1}), some (cfg i).1.2,
        Multiplicity.observe .none (0 : Multiset (P × Fin c))⟩ : FView c) := by
  have hvr : visibleRobots Visibility.unlimited (fun j => (cfg j).1.1) i = {oth i} :=
    visibleRobots_two _ i
  show (⟨(adv.frames i).toLocal (cfg i).1.1,
      Multiplicity.observe .none (visiblePositions .unlimited (adv.frames i)
        (fun j => (cfg j).1.1) i), some (cfg i).1.2,
      Multiplicity.observe .none (0 : Multiset (P × Fin c))⟩ : FView c) = _
  simp only [visiblePositions, hvr, Finset.singleton_val, Multiset.map_singleton]

/-- **One engine round of a line program is the analytic round** (positions and colours), with
the scales and the travels the adversary chose. -/
theorem line_step (A : Set (Fin 2)) (adv : PlaneAdv 2)
    (cfg : Configuration (PlaneAlgo.system (axesU .fsta mv sch u) (lineAlgo mv sch u ρ a0))
      (planeState (axesU .fsta mv sch u).memory)) :
    (fun i => (step (PlaneAlgo.system (axesU .fsta mv sch u) (lineAlgo mv sch u ρ a0))
        (PlaneAlgo.algorithm (axesU .fsta mv sch u) (lineAlgo mv sch u ρ a0)) A adv cfg i).1) =
      lineRound mv ρ A (fun i => (adv.frames i).scale) adv.travel (fun i => (cfg i).1) := by
  funext i
  by_cases hi : i ∈ A
  · have hc : (PlaneAlgo.algorithm (axesU .fsta mv sch u) (lineAlgo mv sch u ρ a0)).compute
        (cfg i).2 ((PlaneAlgo.system (axesU .fsta mv sch u) (lineAlgo mv sch u ρ a0)).look adv
          (fun j => (cfg j).1) i) =
        lineCompute ρ a0 (⟨(adv.frames i).toLocal (cfg i).1.1,
          Multiplicity.observe .none ((adv.frames i).toLocal (cfg i).1.1 ::ₘ
            {(adv.frames i).toLocal (cfg (oth i)).1.1}), some (cfg i).1.2,
          Multiplicity.observe .none (0 : Multiset (P × Fin c))⟩ : FView c) := by
      show lineCompute ρ a0 (planeSnapshot.view (d := .none) (c := c) (n := 2) .own
        ((PlaneAlgo.system (axesU .fsta mv sch u) (lineAlgo mv sch u ρ a0)).look adv
          (fun j => (cfg j).1) i)) = _
      rw [line_view ρ a0 A adv cfg i]
    simp only [step, if_pos hi, lineRound]
    rw [hc]
    erw [lineCompute_view ρ a0 (adv.frames i) (cfg i).1.1 (cfg (oth i)).1.1 (cfg i).1.2]
    erw [sys_move]
    simp only [hi, ↓reduceIte]
    exact Prod.ext (congrArg (fun z => moveTo mv (cfg i).1.1 z (adv.travel i))
      (toGlobal_line (adv.frames i) (cfg i).1.1 (cfg (oth i)).1.1 _)) rfl
  · simp only [step, hi, ↓reduceIte, lineRound]

end Step

/-! ## From the analytic round to the model -/

/-- **Analytic convergence** of a line program: every run of `lineRound` from the colour `a0`,
with a nonempty, fair active set in every round (SSYNC), scales that are positive and meet the
unit of distance `u`, and any travels, gathers. -/
def LineConverges (mv : PlaneMovement) (u : PlaneUnit) {c : ℕ} (ρ : ℝ → Fin c → Fin c × ℝ)
    (a0 : Fin c) : Prop :=
  ∀ (cf : ℕ → Fin 2 → P × Fin c) (σ : ℕ → Set (Fin 2)) (s τ : ℕ → Fin 2 → ℝ),
    (∀ i, (cf 0 i).2 = a0) → (∀ t, (σ t).Nonempty) → Schedule.RoundSchedule.Fair σ →
    u.Holds s → (∀ t i, 0 < s t i) →
    (∀ t, cf (t + 1) = lineRound mv ρ (σ t) (s t) (τ t) (cf t)) →
    Survey.Gathering.Gathers (fun t i => (cf t i).1)

/-- The line program as an algorithm of the fixed-team SSYNC model. -/
noncomputable def lineModelAlgo (mv : PlaneMovement) (u : PlaneUnit) {c : ℕ}
    (ρ : ℝ → Fin c → Fin c × ℝ) (a0 : Fin c) (goal : PlaneGoal) (ht : goal.team = .two) :
    (compose (axesU .fsta mv .ssync u) goal (partsOf (axesU .fsta mv .ssync u) goal)).Algo :=
  ⟨2, PlaneProgram.ofAlgo (lineAlgo mv .ssync u ρ a0),
    Parts.admissible_ofAlgo _ _ (lineAlgo_admissible mv .ssync u ρ a0 goal ht).1
      (lineAlgo_admissible mv .ssync u ρ a0 goal ht).2.1
      (lineAlgo_admissible mv .ssync u ρ a0 goal ht).2.2⟩

/-- **An analytic convergence theorem solves every instance** of the SSYNC model. -/
theorem solves_of_line {mv : PlaneMovement} {u : PlaneUnit} {c : ℕ}
    {ρ : ℝ → Fin c → Fin c × ℝ} {a0 : Fin c} (goal : PlaneGoal) (hg : goal.family = .gathering)
    (ht : goal.team = .two) (hconv : LineConverges mv u ρ a0)
    (w : (compose (axesU .fsta mv .ssync u) goal (partsOf (axesU .fsta mv .ssync u) goal)).World)
        (hw : w.1.1 = 2) :
    (compose (axesU .fsta mv .ssync u) goal (partsOf (axesU .fsta mv .ssync u) goal)).Solves
        (lineModelAlgo mv u ρ a0 goal ht) w := by
  have hev : ¬ ((partsOf (axesU .fsta mv .ssync u) goal).readings (axesU .fsta mv .ssync u)
      goal).events := fun h => by cases h.1
  refine (solves_iff_runs _ hev _ _).2 ⟨hw.symm, ?_⟩
  rintro h e ⟨he0, hs, hfr, hfl⟩
  have hnf : NoFaults e :=
    (Parts.none_holdsRun (partsOf (axesU .fsta mv .ssync u) goal) e rfl).1 hfl
  let e' := e.toExecution hnf
  have hfair : e'.sched.Fair := hs.2
  have hnon : ∀ t, (e'.sched t).Nonempty := hs.1
  have hunit : u.Holds (fun t i => ((e'.adv t).frames i).scale) := PlaneUnit.withUnit.holds hfr
  have hconv' := hconv (fun t i => (e'.conf t i).1) e'.sched
    (fun t i => ((e'.adv t).frames i).scale) (fun t i => (e'.adv t).travel i)
    (fun i => by
      show ((e.conf 0 i).1.2 : Fin c) = a0
      rw [he0]; rfl)
    hnon hfair hunit (fun t i => ((e'.adv t).frames i).scale_pos)
    (fun t => by
      rw [e'.step_eq t]
      exact line_step ρ a0 _ _ _)
  exact (Parts.gathering_goalRun_none (partsOf (axesU .fsta mv .ssync u) goal) e _
    (goalOf_gathering hg) rfl).2 hconv'

/-- **A converging line program with `c` colours meets the generated claim** "rendezvous with at
most `q ≥ c` colours" of the uniform SSYNC model. -/
theorem claimT_of_line {mv : PlaneMovement} {u : PlaneUnit} {c : ℕ}
    {ρ : ℝ → Fin c → Fin c × ℝ} {a0 : Fin c} (goal : PlaneGoal) (hg : goal.family = .gathering)
    (ht : goal.team = .two) (hconv : LineConverges mv u ρ a0) {q : ℕ} (hq : c ≤ q) :
    ClaimT (composeT (axesU .fsta mv .ssync u) goal (partsOf (axesU .fsta mv .ssync u) goal)
        (memoryOf_access _)) .finite (Bound.atMost (fun _ => q))
      .finite .finite :=
  TeamClass.claimT_finite_of_exact (TeamClass.assembleT_teamAt_two _ _ ht)
    (composeT_claim_exact_of_solver _ _ (lineModelAlgo mv u ρ a0 goal ht) q hq
      ⟨⟨⟨2, Compose.spreadInstance 2⟩, by rw [ht]; rfl, trivial, by
        show (goalOf goal).start _ _ _
        rw [goalOf_gathering hg]
        simp [Assumptions.Family.Gathering.Goal.meaning, axesU]⟩, rfl⟩
      (fun w hw => solves_of_line goal hg ht hconv w hw.symm))

end MobilityMatters.Survey.Gathering.TwoFstaLine
