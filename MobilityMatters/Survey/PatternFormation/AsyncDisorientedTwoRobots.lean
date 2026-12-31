module

public import MobilityMatters.Survey.PatternFormation.Models.AsyncDisoriented
public import MobilityMatters.Assemble.Plane.ComposeFacts
public import MobilityMatters.Formalization.Bound.PatternFormation.AsyncDisoriented

@[expose] public section

/-!
# Pattern formation without agreement on coordinates: two robots cannot form a point (hub task #927, split)

| Source | Lean name | Status |
| --- | --- | --- |
| [Flocchini2008Arbitrary] Thm 7.1 (§7 p.440), weakened to `QuestionT` | `lb_two_robots_point` | PROVED |

No algorithm of `model_async_disoriented` (any colours, any constant) solves every admitted instance:
two robots at distinct points with the pattern `{p, p}` already defeat it.

**The row.**  `Claims.pattern_formation.obligation_lb_Flocchini2008Arbitrary_async_disoriented_0_at_model`
is `QuestionT model_async_disoriented .finite .finite .finite .finite`: no uniform program and
constant meets the goal on every admitted instance.  It is weaker than Thm 7.1 (which exhibits a
regular `n`-gon start and a set pattern for every `n`); the coordinator's reading of task 305 makes
the row the negation of one algorithm solving everything, and one bad instance suffices.

**The proof** (frames `none`, after `Survey/Gathering/TwoRobotNormalised.lean`, whose normalised
frame `nf` is copied here so that the import closure stays small).  The instance is two robots at
`0` and `(1, 0)` and the pattern `{0, 0}` (card 2, a multiset: the variant allows multiplicities,
`patternSet = false`).  At every *Look* the adversary gives each robot the frame in which it is at
the origin and the other robot at `(1, 0)` (`nf`, scaling allowed: the unit is `variable`).  Both
robots then have the same view (oblivious, strong multiplicity: two points of multiplicity one), so
they compute one fixed local destination `D`.  If `D` is the other robot, both robots are activated
in every round (they swap); otherwise robot `0` and robot `1` are activated in turn, and the
active robot never lands on the other one.  Moves reach their destination (`travel = 1`).  So at
the start of every round the robots are at two distinct points (`confSeq_apart`).  The round
execution is an admitted fair event run of the model (`Compose.Parts.eventAdmitted_wrun`), and
the terminating goal would force the robots, stopped from some time `T`, to stand at one point at
`T`, hence at the start of round `T` (event time `6 T ≥ T`), which they do not.  The instance is
covered by every uniform program (`Compose.composeT_admits`), so no program solves every covered
instance.
-/

namespace MobilityMatters.Survey.PatternFormation.AsyncDisorientedTwoRobots

open MobilityMatters.Assemble.Plane
open MobilityMatters.Formalization
open MobilityMatters.Plane
open MobilityMatters.Survey.PatternFormation.Models

/-! ## The normalised frame (after `Survey/Gathering/TwoRobotNormalised.lean`) -/

/-- The point `(1, 0)`. -/
noncomputable def e1 : P := !₂[1, 0]

/-- The distance between `p` and `q`, written with coordinates. -/
noncomputable def rr (p q : P) : ℝ := Real.sqrt ((q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2)

/-- For two distinct points `p ≠ q` of the plane, the sum of squared coordinate differences `(q 0 - p 0)^2 + (q 1 - p 1)^2` is strictly positive. Proof: if it were nonpositive, both differences would vanish and `p = q`. -/
theorem sum_sq_pos {p q : P} (h : p ≠ q) : 0 < (q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 := by
  by_contra hle
  push Not at hle
  have h0 : q 0 - p 0 = 0 := by nlinarith [sq_nonneg (q 0 - p 0), sq_nonneg (q 1 - p 1)]
  have h1 : q 1 - p 1 = 0 := by nlinarith [sq_nonneg (q 0 - p 0), sq_nonneg (q 1 - p 1)]
  apply h
  ext k
  fin_cases k
  · simp; linarith
  · simp; linarith

/-- The coordinate distance `rr p q` between distinct points `p ≠ q` is strictly positive (square root of the positive `sum_sq_pos`). -/
theorem rr_pos {p q : P} (h : p ≠ q) : 0 < rr p q := Real.sqrt_pos.2 (sum_sq_pos h)

/-- The square of the distance: `rr p q * rr p q = (q 0 - p 0)^2 + (q 1 - p 1)^2`, for all `p q` (the radicand is nonnegative). -/
theorem rr_sq (p q : P) : rr p q * rr p q = (q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 :=
  Real.mul_self_sqrt (by positivity)

/-- **The normalised frame** of a robot at `p` that sees a robot at `q ≠ p`: the robot is at the
origin, the other robot at `(1, 0)`. -/
noncomputable def nf (p q : P) (h : p ≠ q) : Frame where
  origin := p
  scale := (rr p q)⁻¹
  scale_pos := inv_pos.2 (rr_pos h)
  R := !![(q 0 - p 0) / rr p q, (q 1 - p 1) / rr p q;
          -((q 1 - p 1) / rr p q), (q 0 - p 0) / rr p q]
  orthogonal := by
    have hr := rr_pos h
    have hs := rr_sq p q
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> nlinarith [hs]

/-- The normalised frame `nf p q h` of a robot at `p` (seeing a robot at `q ≠ p`) maps `p` to the origin: `(nf p q h).toLocal p = 0`. -/
theorem nf_toLocal_self (p q : P) (h : p ≠ q) : (nf p q h).toLocal p = 0 := by
  ext k
  fin_cases k <;> simp [Frame.toLocal, nf]

/-- The normalised frame `nf p q h` of a robot at `p` maps the other robot at `q ≠ p` to the point `e1 = (1, 0)`: `(nf p q h).toLocal q = e1`. This uses the unit scale `(rr p q)⁻¹` and the rotation towards `q`. -/
theorem nf_toLocal_other (p q : P) (h : p ≠ q) : (nf p q h).toLocal q = e1 := by
  have hr := rr_pos h
  have hs := rr_sq p q
  ext k
  fin_cases k <;> simp [Frame.toLocal, nf, dotProduct, Fin.sum_univ_two, e1]
  · field_simp
    nlinarith [hs]
  · right
    ring

theorem nf_toGlobal_e1 (p q : P) (h : p ≠ q) : (nf p q h).toGlobal e1 = q := by
  rw [← nf_toLocal_other p q h, Frame.toGlobal_toLocal]

theorem nf_toGlobal_eq_other (p q : P) (h : p ≠ q) (D : P) :
    (nf p q h).toGlobal D = q ↔ D = e1 := by
  constructor
  · intro hD
    have := congrArg (nf p q h).toLocal hD
    rwa [Frame.toLocal_toGlobal, nf_toLocal_other] at this
  · rintro rfl; exact nf_toGlobal_e1 p q h

/-- A frame with the robot at its origin and the global unit and axes (used only when the two
robots share a point, which never happens in the executions below). -/
noncomputable def idFrame (p : P) : Frame where
  origin := p
  scale := 1
  scale_pos := one_pos
  R := 1
  orthogonal := by simp

/-- The frame the adversary gives a robot at `p` that sees a robot at `q`. -/
noncomputable def frameAt (p q : P) : Frame := if h : p = q then idFrame p else nf p q h

theorem frameAt_of_ne {p q : P} (h : p ≠ q) : frameAt p q = nf p q h := by
  simp [frameAt, h]

/-- The other robot. -/
def oth (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0

theorem visibleRobots_two (pos : Fin 2 → P) (i : Fin 2) :
    visibleRobots .unlimited pos i = {oth i} := by
  ext j
  fin_cases i <;> fin_cases j <;> simp [visibleRobots, Visibility.Sees, SeesUnlimited, oth]

/-! ## The engine of the variant under the normalised adversary -/

/-- The configurations of the engine for a two-robot algorithm of the variant. -/
abbrev Cf (alg : PlaneAlgo axes_async_disoriented 2) :=
  Common.Configuration (PlaneAlgo.system axes_async_disoriented alg)
    (planeState axes_async_disoriented.memory)

/-- The normalised adversary: each robot sees itself at the origin and the other robot at
`(1, 0)`, and every move reaches its destination. -/
noncomputable def advOf (alg : PlaneAlgo axes_async_disoriented 2) (c : Cf alg) : PlaneAdv 2 :=
  ⟨fun i => frameAt (c i).1.1 (c (oth i)).1.1, fun _ => 1⟩

/-- The view of every robot under the normalised adversary: itself at the origin, and the two
points `0` and `(1, 0)` (each of multiplicity one). -/
noncomputable def V (alg : PlaneAlgo axes_async_disoriented 2) :
    planeView axes_async_disoriented.multiplicity.level axes_async_disoriented.memory.access
      alg.c 2 :=
  (⟨0, Common.Multiplicity.observe .strong (0 ::ₘ {e1})⟩ : View .strong)

/-- The local destination every robot computes under the normalised adversary. -/
noncomputable def D (alg : PlaneAlgo axes_async_disoriented 2) : P := (alg.compute (V alg)).2.2

theorem frameAt_self_other (alg : PlaneAlgo axes_async_disoriented 2) (c : Cf alg)
    (hne : (c 0).1.1 ≠ (c 1).1.1) (i : Fin 2) :
    (frameAt (c i).1.1 (c (oth i)).1.1).toLocal (c i).1.1 = 0 ∧
      (frameAt (c i).1.1 (c (oth i)).1.1).toLocal (c (oth i)).1.1 = e1 := by
  have h : (c i).1.1 ≠ (c (oth i)).1.1 := by
    fin_cases i
    · exact hne
    · exact Ne.symm hne
  rw [frameAt_of_ne h]
  exact ⟨nf_toLocal_self _ _ h, nf_toLocal_other _ _ h⟩

/-- **Both robots have the same view** under the normalised adversary. -/
theorem view_eq (alg : PlaneAlgo axes_async_disoriented 2) (c : Cf alg)
    (hne : (c 0).1.1 ≠ (c 1).1.1) (i : Fin 2) :
    planeSnapshot.view (d := axes_async_disoriented.multiplicity.level) (c := alg.c) (n := 2)
      axes_async_disoriented.memory.access
      ((PlaneAlgo.system axes_async_disoriented alg).look (advOf alg c) (fun j => (c j).1) i)
      = V alg := by
  obtain ⟨h1, h2⟩ := frameAt_self_other alg c hne i
  have hvr : visibleRobots Visibility.unlimited (fun j => (c j).1.1) i = {oth i} :=
    visibleRobots_two _ i
  show (⟨((advOf alg c).frames i).toLocal (c i).1.1,
      Common.Multiplicity.observe .strong (visiblePositions .unlimited ((advOf alg c).frames i)
        (fun j => (c j).1.1) i)⟩ : View .strong) = _
  simp only [visiblePositions, advOf, h1, hvr, Finset.singleton_val, Multiset.map_singleton, h2]
  rfl

/-- One round of an active robot: it ends at the global point of the destination `D alg` in its
normalised frame. -/
theorem step_active_pos (alg : PlaneAlgo axes_async_disoriented 2) (c : Cf alg)
    (hne : (c 0).1.1 ≠ (c 1).1.1) (A : Set (Fin 2)) (i : Fin 2) (hi : i ∈ A) :
    (Common.step (PlaneAlgo.system axes_async_disoriented alg)
        (PlaneAlgo.algorithm axes_async_disoriented alg) A (advOf alg c) c i).1.1 =
      (frameAt (c i).1.1 (c (oth i)).1.1).toGlobal (D alg) := by
  have hc : ((PlaneAlgo.algorithm axes_async_disoriented alg).compute (c i).2
      ((PlaneAlgo.system axes_async_disoriented alg).look (advOf alg c)
        (fun j => (c j).1) i)).2.2 = D alg := by
    show (alg.compute (planeSnapshot.view (d := axes_async_disoriented.multiplicity.level)
        (c := alg.c) (n := 2) axes_async_disoriented.memory.access
        ((PlaneAlgo.system axes_async_disoriented alg).look (advOf alg c)
          (fun j => (c j).1) i))).2.2 = _
    rw [view_eq alg c hne i]
    rfl
  simp only [Common.step, hi, ↓reduceIte]
  rw [hc]
  show stopPoint (c i).1.1 ((frameAt (c i).1.1 (c (oth i)).1.1).toGlobal (D alg)) 1 1 = _
  simp [stopPoint]

/-- The schedule of the adversary: both robots in every round when the destination is the other
robot (they swap), otherwise robot `0` and robot `1` in turn. -/
noncomputable def schedOf (alg : PlaneAlgo axes_async_disoriented 2) (t : ℕ) : Set (Fin 2) :=
  open Classical in
  if D alg = e1 then Set.univ else if t % 2 = 0 then {0} else {1}

/-- The configurations of the execution of the normalised adversary. -/
noncomputable def confSeq (alg : PlaneAlgo axes_async_disoriented 2) (c0 : Cf alg) : ℕ → Cf alg
  | 0 => c0
  | t + 1 => Common.step (PlaneAlgo.system axes_async_disoriented alg)
      (PlaneAlgo.algorithm axes_async_disoriented alg) (schedOf alg t)
      (advOf alg (confSeq alg c0 t)) (confSeq alg c0 t)

/-- **One round keeps the robots apart.** -/
theorem step_apart (alg : PlaneAlgo axes_async_disoriented 2) (c : Cf alg)
    (hne : (c 0).1.1 ≠ (c 1).1.1) (t : ℕ) :
    let c' := Common.step (PlaneAlgo.system axes_async_disoriented alg)
      (PlaneAlgo.algorithm axes_async_disoriented alg) (schedOf alg t) (advOf alg c) c
    (c' 0).1.1 ≠ (c' 1).1.1 := by
  intro c'
  have hF0 : frameAt (c 0).1.1 (c (oth 0)).1.1 = nf (c 0).1.1 (c 1).1.1 hne := frameAt_of_ne hne
  have hF1 : frameAt (c 1).1.1 (c (oth 1)).1.1 = nf (c 1).1.1 (c 0).1.1 (Ne.symm hne) :=
    frameAt_of_ne (Ne.symm hne)
  by_cases hD : D alg = e1
  · have hs : schedOf alg t = Set.univ := by simp [schedOf, hD]
    have a0 : (c' 0).1.1 = (c 1).1.1 := by
      show (Common.step _ _ (schedOf alg t) _ c 0).1.1 = _
      rw [step_active_pos alg c hne _ 0 (by rw [hs]; trivial), hF0, hD]
      exact nf_toGlobal_e1 _ _ _
    have a1 : (c' 1).1.1 = (c 0).1.1 := by
      show (Common.step _ _ (schedOf alg t) _ c 1).1.1 = _
      rw [step_active_pos alg c hne _ 1 (by rw [hs]; trivial), hF1, hD]
      exact nf_toGlobal_e1 _ _ _
    rw [a0, a1]
    exact Ne.symm hne
  · by_cases ht : t % 2 = 0
    · have hs : schedOf alg t = {0} := by simp [schedOf, hD, ht]
      have a0 : (c' 0).1.1 = (nf (c 0).1.1 (c 1).1.1 hne).toGlobal (D alg) := by
        show (Common.step _ _ (schedOf alg t) _ c 0).1.1 = _
        rw [step_active_pos alg c hne _ 0 (by rw [hs]; rfl), hF0]
      have a1 : c' 1 = c 1 := by
        show Common.step _ _ (schedOf alg t) _ c 1 = _
        exact Common.step_inactive _ _ _ _ c (by rw [hs]; decide)
      rw [a0, a1]
      exact fun h => hD ((nf_toGlobal_eq_other _ _ hne _).1 h)
    · have hs : schedOf alg t = {1} := by simp [schedOf, hD, ht]
      have a1 : (c' 1).1.1 = (nf (c 1).1.1 (c 0).1.1 (Ne.symm hne)).toGlobal (D alg) := by
        show (Common.step _ _ (schedOf alg t) _ c 1).1.1 = _
        rw [step_active_pos alg c hne _ 1 (by rw [hs]; rfl), hF1]
      have a0 : c' 0 = c 0 := by
        show Common.step _ _ (schedOf alg t) _ c 0 = _
        exact Common.step_inactive _ _ _ _ c (by rw [hs]; decide)
      rw [a0, a1]
      exact fun h => hD ((nf_toGlobal_eq_other _ _ (Ne.symm hne) _).1 h.symm)

/-- **Along the execution the robots stay apart.** -/
theorem confSeq_apart (alg : PlaneAlgo axes_async_disoriented 2) (c0 : Cf alg)
    (h0 : (c0 0).1.1 ≠ (c0 1).1.1) (t : ℕ) :
    (confSeq alg c0 t 0).1.1 ≠ (confSeq alg c0 t 1).1.1 := by
  induction t with
  | zero => exact h0
  | succ t ih => exact step_apart alg (confSeq alg c0 t) ih t

/-- The schedule is fair. -/
theorem schedOf_fair (alg : PlaneAlgo axes_async_disoriented 2) :
    Schedule.RoundSchedule.Fair (schedOf alg) := by
  intro a t
  by_cases hD : D alg = e1
  · exact ⟨t, le_rfl, by simp [schedOf, hD]⟩
  · fin_cases a
    · refine ⟨2 * t, by omega, ?_⟩
      simp [schedOf, hD]
    · refine ⟨2 * t + 1, by omega, ?_⟩
      simp [schedOf, hD]

/-! ## The instance and the failure -/

/-- The pattern: one point of multiplicity two. -/
noncomputable def pt2 : Multiset P := (0 : P) ::ₘ {0}

/-- Two robots at `0` and `(1, 0)`, to form a point of multiplicity two. -/
noncomputable def inst2 : PlaneInstance 2 := ⟨![0, e1], pt2⟩

theorem e1_ne_zero : e1 ≠ 0 := by
  intro h
  have := congrArg (fun v : P => v 0) h
  simp [e1] at this

theorem inst2_ne : inst2.start 0 ≠ inst2.start 1 := by
  simpa [inst2] using e1_ne_zero.symm

theorem inst2_injective : Function.Injective inst2.start := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · rfl
  · exact absurd hij inst2_ne
  · exact absurd hij.symm inst2_ne
  · rfl

/-- The instance is admitted by the model. -/
theorem wf_inst2 : (parts_async_disoriented.readings axes_async_disoriented
    goal_async_disoriented).wellFormed ⟨2, inst2⟩ :=
  ⟨(by show 2 ≤ 2; exact le_rfl), trivial, rfl, inst2_injective,
    fun h => absurd h (by decide)⟩

/-- A configuration similar to the point pattern has both robots at one point. -/
theorem eq_of_similar {c : Config 2} (h : Specs.SimilarTo c pt2) : c 0 = c 1 := by
  obtain ⟨σ, -, hσ⟩ := h
  have hm : ∀ i, c i = σ 0 := by
    intro i
    have hi : c i ∈ strongSnapshot c :=
      Multiset.mem_map.2 ⟨i, Finset.mem_univ_val i, rfl⟩
    rw [hσ] at hi
    obtain ⟨a, ha, hai⟩ := Multiset.mem_map.1 hi
    have : a = 0 := by
      simp only [pt2, Multiset.mem_cons, Multiset.mem_singleton, or_self] at ha
      exact ha
    rw [← hai, this]
  rw [hm 0, hm 1]

/-- **No program of the variant forms the point from two distinct points**: the normalised
adversary's round execution is an admitted fair event run in which the robots never stand at one
point at the start of a round, so they never stop at a point. -/
theorem not_solves_prog (prog : PlaneProgram axes_async_disoriented 2) :
    ¬ (parts_async_disoriented.events axes_async_disoriented).solves 2 prog ⟨2, inst2⟩ := by
  intro hs
  let alg := prog.at inst2.pattern
  let c0 : Cf alg := PlaneInstance.initialConf axes_async_disoriented alg rfl inst2
  have h0 : (c0 0).1.1 ≠ (c0 1).1.1 := inst2_ne
  let ex : Common.Execution (PlaneAlgo.system axes_async_disoriented alg)
      (PlaneAlgo.algorithm axes_async_disoriented alg) :=
    { conf := confSeq alg c0
      sched := schedOf alg
      adv := fun t => advOf alg (confSeq alg c0 t)
      step_eq := fun _ => rfl }
  let exW := ex.toW (Assemble.PlaneEvents.planePaths_plain
    (PlaneAlgo.noKeep_of_axes (axes := axes_async_disoriented) alg rfl))
  have hadm := Compose.Parts.eventAdmitted_wrun parts_async_disoriented (alg := alg)
    (by norm_num) rfl (PlaneAlgo.noHalt_of_axes alg rfl) exW rfl (schedOf_fair alg)
    (fun _ _ => Subgroup.mem_top _)
  have hev := hs rfl _ _ hadm
  have hg : GoalTerminating (PlaneEventRun.posAt (axes := axes_async_disoriented) exW.run)
      pt2 := hev
  obtain ⟨T, hstop, hsim⟩ := hg
  have hpos : ∀ i, PlaneEventRun.posAt (axes := axes_async_disoriented) exW.run (3 * 2 * T) i =
      (ex.conf T i).1.1 := fun i =>
    congrArg Prod.fst (congrFun (exW.run_seen (by norm_num) T) i)
  have hT : ∀ i, PlaneEventRun.posAt (axes := axes_async_disoriented) exW.run T i =
      (ex.conf T i).1.1 := fun i => by
    rw [← hpos i, hstop i (3 * 2 * T) (by omega)]
  apply confSeq_apart alg c0 h0 T
  have := eq_of_similar hsim
  rw [hT 0, hT 1] at this
  exact this

/-- **No per-team program of the variant solves the two-robot point instance.** -/
theorem not_solves_any (alg : (Compose.compose axes_async_disoriented goal_async_disoriented
    parts_async_disoriented).Algo) :
    ¬ (Compose.compose axes_async_disoriented goal_async_disoriented
      parts_async_disoriented).Solves alg ⟨⟨2, inst2⟩, wf_inst2⟩ := by
  rintro ⟨hk, hs⟩
  obtain ⟨k, prog, hprog⟩ := alg
  change k = 2 at hk
  subst hk
  have hev : (parts_async_disoriented.readings axes_async_disoriented
    goal_async_disoriented).events := ⟨rfl, rfl⟩
  simp only [hev, ↓reduceIte] at hs
  exact not_solves_prog prog hs

/-- **The lower-bound row of [Flocchini2008Arbitrary] Thm 7.1** (`QuestionT` = `¬ ClaimT`) at the
variant's own model. -/
theorem lb_two_robots_point :
    Claims.pattern_formation.obligation_lb_Flocchini2008Arbitrary_async_disoriented_0_at_model := by
  refine QuestionT.of_forall fun u C _ => ?_
  let w : model_async_disoriented.World := ⟨⟨2, inst2⟩, wf_inst2⟩
  refine ⟨w, ⟨Compose.composeT_admits parts_async_disoriented rfl u w, trivial⟩, ?_⟩
  exact not_solves_any _

end MobilityMatters.Survey.PatternFormation.AsyncDisorientedTwoRobots
