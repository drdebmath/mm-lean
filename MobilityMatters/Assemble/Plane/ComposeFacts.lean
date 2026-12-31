module

public import MobilityMatters.Assemble.Plane.Assumptions.Family.PatternFormation.Goal
public import MobilityMatters.Assemble.Plane.Assumptions.Family.UniformCircleFormation.Goal
public import MobilityMatters.Assemble.Plane.Assumptions.Family.Scattering.Goal
public import MobilityMatters.Assemble.Plane.Compose
public import MobilityMatters.Assemble.Plane.ComposeAdmissible
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.Plane.Assumptions.Family.Gathering.Goal
public import MobilityMatters.Assemble.Plane.Assumptions.PartsOf
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen

@[expose] public section

/-! # Facts about the readings of composed plane models

These facts quantify over the assumption parts themselves and take every meaning from the
parts; `Parts.uniform_admissible` matches on the axes only to choose the light-system lemma
(positionally, so it must be updated when an axis field is added). They do not depend on the
legacy assembler. No survey status is changed.
-/
namespace MobilityMatters.Assemble.Plane.Compose
open MobilityMatters.Common MobilityMatters.Formalization MobilityMatters.Plane


/-- The no-fault part reads precisely the absence of faults, independently of the axes. -/
theorem Parts.none_holdsRun (X : Parts) {axes : PlaneAxes} {goal : PlaneGoal}
    {k : ℕ} {a : PlaneAlgo axes k} (e : PlaneRun axes a)
    (hf : X.faults = Assumptions.Model.Faults.None.meaning) :
    (X.readings axes goal).faults k a e ↔ NoFaults e := by
  change X.faults.holds (X.faults.budget axes k) e ↔ _
  rw [hf]
  rfl

/-- The all-robots gathering reading is independent of fault witnesses whenever the
fault part preserves equal branches. All three standard fault meanings satisfy this law. -/
theorem Parts.holdsRun_all (X : Parts) {axes : PlaneAxes} {goal : PlaneGoal}
    {k : ℕ} {a : PlaneAlgo axes k} (e : PlaneRun axes a) (pattern : Multiset P)
    (hg : X.goal = Assumptions.Family.Gathering.Goal.meaning goal)
    (ha : goal.gatheringKind = .all)
    (hf : ∀ p : Prop, X.faults.ifNone p p ↔ p) :
    (X.readings axes goal).goalRun k a e pattern ↔
      gatheringHolds (fun t i => (e.conf t i).1.1) := by
  change X.goal.holdsRun X.faults e pattern ↔ _
  rw [hg]
  simpa only [Assumptions.Family.Gathering.Goal.meaning, ha] using
    hf (gatheringHolds (fun t i => (e.conf t i).1.1))

/-- With no faults, the gathering goal of the parts on a run is plain gathering, whatever the
gathering kind of the goal record. -/
theorem Parts.gathering_goalRun_none (X : Parts) {axes : PlaneAxes} {goal g : PlaneGoal}
    {k : ℕ} {a : PlaneAlgo axes k} (e : PlaneRun axes a) (pattern : Multiset P)
    (hg : X.goal = Assumptions.Family.Gathering.Goal.meaning g)
    (hf : X.faults = Assumptions.Model.Faults.None.meaning) :
    (X.readings axes goal).goalRun k a e pattern ↔
      gatheringHolds (fun t i => (e.conf t i).1.1) := by
  change X.goal.holdsRun X.faults e pattern ↔ _
  rw [hg, hf]
  rfl

/-- The idle algorithm is admitted by the parts on every team the family allows, when the parts'
light access is the core's (the algorithm form of `Parts.admitsIdle`). -/
theorem Parts.idle_algoAdmissible (X : Parts) {axes : PlaneAxes} {goal : PlaneGoal}
    (h : X.memory.access = axes.memory.access) {k : ℕ} (hk : TeamOk goal.team k) :
    X.AlgoAdmissible axes goal (idlePlaneAlgo axes k) :=
  ⟨by rw [h]; exact idlePlaneAlgo_lightConstraint axes k,
    X.algorithm.holds_of_stateBlind _ (idlePlaneAlgo_stateBlind axes k), hk⟩

/-- The spread-out instance uses only the type layer, with no assembler constraint. -/
noncomputable def spreadInstance (k : ℕ) : PlaneInstance k :=
  let start : Config k := fun i => WithLp.toLp 2 (![2 * ((i : ℕ) : ℝ), 0])
  ⟨start, Finset.univ.val.map start⟩


/-- Equal fault branches reduce to the plain family goal. -/
theorem Parts.scattering_holdsRun_all (X : Parts) {axes : PlaneAxes} {goal : PlaneGoal}
    {k : ℕ} {a : PlaneAlgo axes k} (e : PlaneRun axes a) (pattern : Multiset P)
    (hg : X.goal = Assumptions.Family.Scattering.Goal.meaning goal)
    (hf : ∀ p : Prop, X.faults.ifNone p p ↔ p) :
    (X.readings axes goal).goalRun k a e pattern ↔
      scatteringHolds goal.scatterRadius (fun t i => (e.conf t i).1.1) := by
  change X.goal.holdsRun X.faults e pattern ↔ _
  rw [hg]
  exact hf _

/-- Equal fault branches reduce to the plain family goal. -/
theorem Parts.uniformCircle_holdsRun_all (X : Parts) {axes : PlaneAxes} {goal : PlaneGoal}
    {k : ℕ} {a : PlaneAlgo axes k} (e : PlaneRun axes a) (pattern : Multiset P)
    (hg : X.goal = Assumptions.Family.UniformCircleFormation.Goal.meaning goal)
    (hf : ∀ p : Prop, X.faults.ifNone p p ↔ p) :
    (X.readings axes goal).goalRun k a e pattern ↔
      Survey.UniformCircleFormation.Goal (fun t i => (e.conf t i).1.1) := by
  change X.goal.holdsRun X.faults e pattern ↔ _
  rw [hg]
  exact hf _

/-- Equal fault branches reduce to the plain family goal. -/
theorem Parts.patternFormation_holdsRun_all (X : Parts) {axes : PlaneAxes} {goal : PlaneGoal}
    {k : ℕ} {a : PlaneAlgo axes k} (e : PlaneRun axes a) (pattern : Multiset P)
    (hg : X.goal = Assumptions.Family.PatternFormation.Goal.meaning goal)
    (hf : ∀ p : Prop, X.faults.ifNone p p ↔ p) :
    (X.readings axes goal).goalRun k a e pattern ↔
      patternFormationHolds goal.reading (fun t i => (e.conf t i).1.1) pattern := by
  change X.goal.holdsRun X.faults e pattern ↔ _
  rw [hg]
  exact hf _

/-! ## The team from the instance: transfers for `composeT` (15 Nov 2026)

The legacy `assembleT_*` transfers, proved over the parts: one per-team program of
`compose axes goal X` is uniformized (`Parts.uniformOf`) and run by the team of the instance in
`composeT axes goal X h`.  Where the legacy `assembleT_claim_exact_of_solver` took the instance from
the legacy `assemble_admits_instance`, the parts form asks for an admitted instance
(`hw₀`), since the parts' instance constraint is arbitrary. -/

section TeamTransfer

variable {axes : PlaneAxes} {goal : PlaneGoal} (X : Parts)
  (hacc : X.memory.access = axes.memory.access)

/-- The uniform run of a team the family allows has that team. -/
theorem Parts.uniformRun_allowed (u : UniformAlgo (X.readings axes goal) goal) (k : ℕ)
    (hk : TeamOk goal.team k) :
    (uniformRun axes goal (X.readings axes goal) (X.admitsIdle axes goal hacc) u () k).1 = k := by
  classical
  simp [uniformRun, hk]

/-- Every uniform program admits every well-formed instance of `composeT`. -/
theorem composeT_admits (u : (composeT axes goal X hacc).Algo)
    (w : (composeT axes goal X hacc).World) : (composeT axes goal X hacc).admits u w :=
  X.uniformRun_allowed hacc u w.1.1 w.2.1

/-- The uniformization of a per-team program of `compose axes goal X`. -/
noncomputable def Parts.uniformOf (alg : (compose axes goal X).Algo) :
    (composeT axes goal X hacc).Algo :=
  ⟨PlaneUniformProgram.ofProgram alg.2.1, X.uniform_admissible axes goal hacc _⟩

/-- On its original team, the uniformization of a per-team program runs that program. -/
theorem Parts.uniformRun_ofProgram (alg : (compose axes goal X).Algo) :
    uniformRun axes goal (X.readings axes goal) (X.admitsIdle axes goal hacc)
      (X.uniformOf hacc alg) () alg.1 = alg := by
  classical
  rcases alg with ⟨k, p, hp⟩
  simp [uniformRun, Parts.uniformOf, hp.2.2]
  congr 1

/-- An admitted solved instance remains solved after uniformizing its program. -/
theorem composeT_met_exact_of_old (alg : (compose axes goal X).Algo)
    (w : (compose axes goal X).World) (hw : (compose axes goal X).admits alg w)
    (hs : (compose axes goal X).Solves alg w) :
    QuestionOnT.Met (composeT axes goal X hacc) (fun _ => True) (Bound.exact alg.1) := by
  refine ⟨X.uniformOf hacc alg, 0, w, ⟨composeT_admits X hacc _ w, hw.symm⟩, trivial, ?_⟩
  change (compose axes goal X).Solves (uniformRun axes goal (X.readings axes goal)
    (X.admitsIdle axes goal hacc) (X.uniformOf hacc alg) () w.1.1) w
  rw [show w.1.1 = alg.1 from hw.symm, X.uniformRun_ofProgram hacc]
  exact hs

/-- A solver for one team gives a uniform-program claim on precisely that team, given an
admitted instance of the team. -/
theorem composeT_claim_exact_of_solver (alg : (compose axes goal X).Algo) (q : ℕ)
    (hc : (compose axes goal X).colours alg ≤ q)
    (hw₀ : ∃ w, (compose axes goal X).admits alg w)
    (hs : ∀ w, (compose axes goal X).admits alg w → (compose axes goal X).Solves alg w) :
    ClaimT (composeT axes goal X hacc) (Bound.exact alg.1) (Bound.atMost (fun _ => q))
      .finite .finite := by
  have hr := X.uniformRun_ofProgram hacc alg
  obtain ⟨w₀, hw₀⟩ := hw₀
  refine ⟨X.uniformOf hacc alg, 0, ⟨⟨w₀, composeT_admits X hacc _ w₀, hw₀.symm⟩, ?_, trivial,
    trivial, ?_⟩⟩
  · intro w hw
    change (compose axes goal X).colours (uniformRun axes goal (X.readings axes goal)
      (X.admitsIdle axes goal hacc) (X.uniformOf hacc alg) () w.1.1) ≤ q
    rw [show w.1.1 = alg.1 from hw.2, hr]
    exact hc
  · intro w hw
    change (compose axes goal X).Solves (uniformRun axes goal (X.readings axes goal)
      (X.admitsIdle axes goal hacc) (X.uniformOf hacc alg) () w.1.1) w
    rw [show w.1.1 = alg.1 from hw.2, hr]
    exact hs w hw.2.symm

/-- A per-team counterexample transfers to a uniform program on exactly that team. -/
theorem composeT_questionOnT_of_fixed (P : (compose axes goal X).World → Prop) (j : ℕ)
    (c b t : Bound (compose axes goal X).World)
    (h : ∀ alg : (compose axes goal X).Algo, (compose axes goal X).agents alg = j →
      (∃ w, (compose axes goal X).admits alg w ∧ P w) →
      ∃ w, (compose axes goal X).admits alg w ∧ P w ∧ ¬ (compose axes goal X).Solves alg w) :
    QuestionOnT (composeT axes goal X hacc) P (Bound.exact j) c b t := by
  classical
  refine QuestionOnT.of_forall fun u C hin => ?_
  obtain ⟨w₀, ⟨_, hj⟩, hp₀⟩ := hin
  have hj₀ : w₀.1.1 = j := hj
  have hjok : TeamOk goal.team j := hj₀ ▸ w₀.2.1
  let alg := uniformRun axes goal (X.readings axes goal) (X.admitsIdle axes goal hacc) u () j
  have halg : (compose axes goal X).agents alg = j := X.uniformRun_allowed hacc u j hjok
  have h₀ : (compose axes goal X).admits alg w₀ := by
    change alg.1 = w₀.1.1
    exact halg.trans hj₀.symm
  obtain ⟨w, hw, hp, hns⟩ := h alg halg ⟨w₀, h₀, hp₀⟩
  have hwj : w.1.1 = j := hw.symm.trans halg
  refine ⟨w, ⟨composeT_admits X hacc u w, hwj⟩, hp, ?_⟩
  change ¬ (compose axes goal X).Solves (uniformRun axes goal (X.readings axes goal)
    (X.admitsIdle axes goal hacc) u () w.1.1) w
  rw [hwj]
  exact hns

/-- An unbounded scoped impossibility of `compose` rules out every uniform program at each
fixed team. -/
theorem composeT_questionOnT_of_questionOn (P : (compose axes goal X).World → Prop) (j : ℕ)
    (c b t : Bound (compose axes goal X).World)
    (hq : QuestionOn (compose axes goal X) P .finite .finite .finite .finite) :
    QuestionOnT (composeT axes goal X hacc) P (Bound.exact j) c b t := by
  classical
  apply composeT_questionOnT_of_fixed X hacc P j c b t
  intro alg _ hin
  by_contra hn
  push Not at hn
  apply hq
  exact ⟨alg, trivial, trivial, trivial, trivial, hin, hn⟩

/-- A scoped impossibility of `compose` with a constant palette bound transfers at every fixed
team (the legacy `assembleT_questionOnT_colours_of_questionOn`, over the parts): on that class the
uniform run is one per-team program, so its palette bound at the inhabited witness bounds the
whole palette. -/
theorem composeT_questionOnT_colours_of_questionOn (P : (compose axes goal X).World → Prop)
    (j q : ℕ)
    (hq : QuestionOn (compose axes goal X) P .finite (Bound.atMost (fun _ => q)) .finite .finite) :
    QuestionOnT (composeT axes goal X hacc) P (Bound.exact j) (Bound.atMost (fun _ => q))
      .finite .finite := by
  classical
  rintro ⟨u, C, ⟨w₀, ⟨_, hj⟩, hp₀⟩, hc, -, -, hs⟩
  have hj₀ : w₀.1.1 = j := hj
  have hjok : TeamOk goal.team j := hj₀ ▸ w₀.2.1
  let alg := uniformRun axes goal (X.readings axes goal) (X.admitsIdle axes goal hacc) u () j
  have halg : (compose axes goal X).agents alg = j := X.uniformRun_allowed hacc u j hjok
  have h₀ : (compose axes goal X).admits alg w₀ := halg.trans hj₀.symm
  have hc₀ := hc w₀ ⟨⟨composeT_admits X hacc u w₀, hj⟩, hp₀⟩
  change (compose axes goal X).colours (uniformRun axes goal (X.readings axes goal)
    (X.admitsIdle axes goal hacc) u () w₀.1.1) ≤ q at hc₀
  rw [hj₀] at hc₀
  apply hq
  refine ⟨alg, trivial, (fun _ => hc₀), trivial, trivial, ⟨w₀, h₀, hp₀⟩, ?_⟩
  intro w hw hp
  have hwj : w.1.1 = j := hw.symm.trans halg
  have hs' := hs w ⟨⟨composeT_admits X hacc u w, hwj⟩, hp⟩
  change (compose axes goal X).Solves (uniformRun axes goal (X.readings axes goal)
    (X.admitsIdle axes goal hacc) u () w.1.1) w at hs'
  rw [hwj] at hs'
  exact hs'

/-- An unbounded impossibility of `compose` transfers to the full uniform team class. -/
theorem composeT_questionT_of_question (c b t : Bound (compose axes goal X).World)
    (hq : Question (compose axes goal X) .finite .finite .finite .finite) :
    QuestionT (composeT axes goal X hacc) .finite c b t := by
  classical
  refine QuestionT.of_forall fun u C hin => ?_
  obtain ⟨w₀, _⟩ := hin
  let j := w₀.1.1
  let alg := uniformRun axes goal (X.readings axes goal) (X.admitsIdle axes goal hacc) u () j
  have hjok : TeamOk goal.team j := w₀.2.1
  have halg : (compose axes goal X).agents alg = j := X.uniformRun_allowed hacc u j hjok
  have h₀ : (compose axes goal X).admits alg w₀ := halg
  have hfail : ∃ w, (compose axes goal X).admits alg w ∧ ¬ (compose axes goal X).Solves alg w := by
    by_contra hn
    push Not at hn
    exact hq ⟨alg, trivial, trivial, trivial, trivial, ⟨w₀, h₀⟩, hn⟩
  obtain ⟨w, hw, hns⟩ := hfail
  have hwj : w.1.1 = j := hw.symm.trans halg
  refine ⟨w, ⟨composeT_admits X hacc u w, trivial⟩, ?_⟩
  change ¬ (compose axes goal X).Solves (uniformRun axes goal (X.readings axes goal)
    (X.admitsIdle axes goal hacc) u () w.1.1) w
  rw [hwj]
  exact hns

end TeamTransfer

/-! ## Type-layer facts used by the migrated proofs (16 Nov 2026, task 90)

Facts about the type layer (`Core`, `EventCore`) only, copied verbatim from the legacy
`Assemble/Plane.lean` (`dist_planePoints`, `planePaths_self`, `idle_event_pos`). They keep their
names in the namespace `Compose` so migrated proofs can use them without the legacy engine. -/

/-- The **distance between two points on the line**: the point `a` on the first
axis and the point `b` on the first axis are at distance `|a - b|`. -/
theorem dist_planePoints (a b : ℝ) : dist (!₂[a, 0] : P) (!₂[b, 0] : P) = |a - b| := by
  have h2 : dist (!₂[a, 0] : P) (!₂[b, 0] : P) ^ 2 = (a - b) ^ 2 := by
    rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
    simp only [Fin.sum_univ_two]
    norm_num
  have h0 : 0 ≤ dist (!₂[a, 0] : P) (!₂[b, 0] : P) := dist_nonneg
  nlinarith [sq_abs (a - b), abs_nonneg (a - b),
    sq_nonneg (dist (!₂[a, 0] : P) (!₂[b, 0] : P) - |a - b|)]

/-- A path of the plane from a point to itself stays at the point. -/
theorem planePaths_self (axes : PlaneAxes) {k : ℕ} (alg : PlaneAlgo axes k) :
    ∀ x z, (MobilityMatters.Assemble.PlaneEvents.planePaths axes alg).on x x z → z = x := by
  intro x z h
  have h' : (show P from z) ∈ segment ℝ (show P from x) (show P from x) := h
  rw [segment_same] at h'
  exact h'

/-- **The idle program never moves in an event run.** -/
theorem idle_event_pos (axes : PlaneAxes) {k : ℕ} (r : PlaneEventRun axes (idlePlaneAlgo axes k))
    (t : ℕ) (i : Fin k) : r.posAt t i = r.posAt 0 i :=
  ((MobilityMatters.Assemble.PlaneEvents.ERun.pos_const r (idlePlaneAlgo_stay axes k)
    (planePaths_self axes _) t) i).1

/-! ## Round runs inside the event runs, over the parts (16 Nov 2026, task 90)

The legacy `PlaneEventAdmitted.wrun`, `PlaneEventSolves.holds_wround`,
`assemble_solves_holds_round` (`Assemble/Plane.lean`) and `PlaneEvents.gathers_of_event`
(`Assemble/PlaneAsync.lean`), proved over the parts for the gathering goal: the frames
constraint is the parts' (`Parts.framesOkRun`, the frames meaning's group with the unit of
distance of the axes), and the fault-free reading is the no-fault meaning's. -/

section EventRounds

open MobilityMatters.Schedule MobilityMatters.Assemble.PlaneEvents

variable {axes : PlaneAxes} {k : ℕ}

/-- A fair round execution with the plane's light, from `c₀` and with frames the parts allow, is
an event run admitted by fault-free parts, for a program that never terminates. -/
theorem Parts.eventAdmitted_wrun (X : Parts) {alg : PlaneAlgo axes k} (hk : 0 < k)
    (hnf : X.faults = Assumptions.Model.Faults.None.meaning) (hhalt : alg.NoHalt axes)
    {c₀ : Configuration (PlaneAlgo.system axes alg) (planeState axes.memory)}
    (ex : WExecution (PlaneAlgo.system axes alg) (PlaneAlgo.algorithm axes alg)
      (planePaths axes alg))
    (h0 : ex.conf 0 = c₀) (hfair : ex.sched.Fair) (hfr : X.framesOkRun axes alg ex.adv)
    (hev : X.scheduler.eventRun = none := by rfl) :
    X.eventAdmitted axes c₀ ex.run
      ⟨∅, fun _ => 0, fun i hi => absurd hi (Set.notMem_empty i)⟩ := by
  rw [X.eventAdmitted_of_none hev]
  refine ⟨h0, PlaneUnit.withUnit.map hfr
      (Assumptions.Model.FramePersistence.guard_map
        (ex.run_adv_ok (Ok := fun a => ∀ i,
          Frame.similarity ((show PlaneAdv k from a).frames i) ∈ X.frames.group.frames))
        (fun hc m i => by
          have hm := ex.run_adv_ok (Ok := fun a => ∀ i,
            Frame.similarity ((show PlaneAdv k from a).frames i) =
              Frame.similarity ((show PlaneAdv k from ex.adv 0).frames i))
            (fun t => hc t) m i
          have h0 := ex.run_adv_ok (Ok := fun a => ∀ i,
            Frame.similarity ((show PlaneAdv k from a).frames i) =
              Frame.similarity ((show PlaneAdv k from ex.adv 0).frames i))
            (fun t => hc t) 0 i
          exact hm.trans h0.symm))
      (fun m => m / (3 * k)), ?_,
    fun i _ _ T => ex.run_fair hk hfair i T,
    fun i t ht => absurd ⟨t, ht⟩ (PlaneEventRun.not_halts hhalt ex.run i)⟩
  rw [hnf]; exact AtMostFaulty.empty _

/-- **An event-level gathering solution of fault-free parts gathers every fair round execution
with the plane's light**, for a program that never terminates. -/
theorem Parts.events_solves_gathers_wround (X : Parts) {g : PlaneGoal}
    {prog : PlaneProgram axes k} {w : PlaneWorld} (hk : 0 < k)
    (hnf : X.faults = Assumptions.Model.Faults.None.meaning)
    (hg : X.goal = Assumptions.Family.Gathering.Goal.meaning g)
    (hhalt : (prog.at w.2.pattern).NoHalt axes)
    (hs : (X.events axes).solves k prog w) (h : w.1 = k)
    (ex : WExecution (PlaneAlgo.system axes (prog.at w.2.pattern))
      (PlaneAlgo.algorithm axes (prog.at w.2.pattern)) (planePaths axes (prog.at w.2.pattern)))
    (h0 : ex.conf 0 = PlaneInstance.initialConf axes (prog.at w.2.pattern) h w.2)
    (hfair : ex.sched.Fair) (hfr : X.framesOkRun axes _ ex.adv)
    (hevr : X.scheduler.eventRun = none := by rfl) :
    gatheringHolds (fun t i => (ex.conf t i).1.1) := by
  have hev := hs h _ _ (X.eventAdmitted_wrun hk hnf hhalt ex h0 hfair hfr hevr)
  have hev' : gatheringHolds (PlaneEventRun.posAt (axes := axes) ex.run) := by
    rw [hg, hnf] at hev; exact hev
  obtain ⟨T, p, hp⟩ := hev'
  refine ⟨T, p, fun t ht i => ?_⟩
  have h3 : PlaneEventRun.posAt (axes := axes) ex.run (3 * k * t) i = (ex.conf t i).1.1 :=
    congrArg Prod.fst (congrFun (ex.run_seen hk t) i)
  have hpt := hp (3 * k * t) (le_trans ht (Nat.le_mul_of_pos_left t (by omega : 0 < 3 * k))) i
  rw [h3] at hpt
  exact hpt

/-- **The model-level form** (the legacy `assemble_solves_holds_round`, gathering): under the
event semantics of fault-free parts with a gathering goal, a solution of an instance gathers every
fair round execution of the instance (a program that neither keeps its light nor terminates). -/
theorem compose_solves_gathers_round (X : Parts) {goal g : PlaneGoal}
    (hev : (X.readings axes goal).events)
    (hnf : X.faults = Assumptions.Model.Faults.None.meaning)
    (hg : X.goal = Assumptions.Family.Gathering.Goal.meaning g)
    (alg : (compose axes goal X).Algo) (w : (compose axes goal X).World)
    (hs : (compose axes goal X).Solves alg w) (hk : 0 < alg.1) (h : w.1.1 = alg.1)
    (ex : Execution (PlaneAlgo.system axes (alg.2.1.at w.1.2.pattern))
      (PlaneAlgo.algorithm axes (alg.2.1.at w.1.2.pattern)))
    (h0 : ex.conf 0 = PlaneInstance.initialConf axes (alg.2.1.at w.1.2.pattern) h w.1.2)
    (hfair : ex.sched.Fair) (hfr : X.framesOkRun axes _ ex.adv)
    (hkeep : axes.keepLight = false := by rfl) (hhalt : axes.terminate = false := by rfl)
    (hevr : X.scheduler.eventRun = none := by rfl) :
    gatheringHolds (fun t i => (ex.conf t i).1.1) := by
  obtain ⟨-, hs⟩ := hs
  simp only [hev, ↓reduceIte] at hs
  exact X.events_solves_gathers_wround hk hnf hg (PlaneAlgo.noHalt_of_axes _ hhalt) hs h
    (ex.toW (planePaths_plain (PlaneAlgo.noKeep_of_axes _ hkeep))) h0 hfair hfr hevr

/-- **Re-targeting a gathering row, over the parts** (the legacy `PlaneEvents.gathers_of_event`):
a proof that every fair event run of a plane algorithm from `c₀`, with frames of the parts' frames
group, gathers, discharges the gathering goal on every fault-free atomic-round ASYNC run
(`PlaneAsync.holdsRun`) with the parts' frames (a program that never keeps its light). -/
theorem Parts.gathers_of_event (X : Parts) {goal : PlaneGoal} (alg : PlaneAlgo axes k)
    (hk : 0 < k) (hkeep : alg.NoKeep axes)
    {c₀ : Configuration (PlaneAlgo.system axes alg) (planeState axes.memory)}
    (h : ∀ r : ERun (PlaneAlgo.system axes alg) (PlaneAlgo.algorithm axes alg)
        (planePaths axes alg), r.c₀ = c₀ → r.Fair →
        (∀ m i, Frame.similarity ((show PlaneAdv k from r.adv m).frames i) ∈
          X.frames.group.frames) → ∃ T, r.HoldsFrom (gatheredAt axes alg) T)
    (e : PlaneRun axes alg) (h0 : e.conf 0 = c₀) (hasync : PlaneAsync.holdsRun e)
    (hframes : (X.readings axes goal).frames k alg e) (hnf : NoFaults e) :
    gatheringHolds (fun t i => (e.conf t i).1.1) := by
  let ex := NoFaults.toExecution e hnf
  have hok : ∀ t i, Frame.similarity ((show PlaneAdv k from ex.adv t).frames i) ∈
      X.frames.group.frames := fun t i => X.frames_allowed hframes t i
  obtain ⟨T, p, hp⟩ := round_solves_of_event_ok (paths := planePaths axes alg)
    (Ok := fun a => ∀ i, Frame.similarity ((show PlaneAdv k from a).frames i) ∈
      X.frames.group.frames)
    (planePaths_plain hkeep) hk h ex h0 hasync.1 hok
  exact ⟨T, p, fun t ht i => hp t ht i⟩

end EventRounds

/-! ## Instances at every size, over the parts (16 Nov 2026, task 90)

Copies of the legacy `spreadConfigAt`, `spreadConfig`, `spreadPattern`, `connected_const`,
`TeamOk.pos` and `assemble_instances_exist` (`Assemble/Plane.lean`), with the same definitions,
so that the parts-level statements need not import the legacy engine.  The copies are equal to
the legacy ones by `rfl` (`Assemble/Plane/RestateCheck.lean`, `spreadConfigAt_eq` …). -/

section Instances

/-- The configuration of `n` robots on a line, three units apart, shifted by `δ`. -/
def spreadConfigAt {n : ℕ} (δ : ℝ) : Config n := fun i => !₂[δ + 3 * (i.val : ℝ), 0]

/-- The configuration of `n` robots on a line, three units apart. -/
def spreadConfig {n : ℕ} : Config n := spreadConfigAt 0

/-- The spread configuration is a fat one. -/
theorem fat_spreadConfigAt {n : ℕ} (δ : ℝ) : FatConfig (spreadConfigAt δ : Config n) := by
  intro i j hij
  simp only [spreadConfigAt]
  rw [dist_planePoints]
  have hne : i.val ≠ j.val := by
    intro h
    apply hij
    exact Fin.ext h
  have h1 : (1:ℝ) ≤ |(i.val : ℝ) - (j.val : ℝ)| := by
    rcases Nat.lt_or_ge i.val j.val with hlt | hge
    · have hle : (1:ℕ) + i.val ≤ j.val := by omega
      have hcast : (1:ℝ) + (i.val : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast hle
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have hle : (1:ℕ) + j.val ≤ i.val := by omega
      have hcast : (1:ℝ) + (j.val : ℝ) ≤ (i.val : ℝ) := by exact_mod_cast hle
      rw [abs_of_nonneg (by linarith)]
      linarith
  have h : |(δ + 3 * (i.val : ℝ)) - (δ + 3 * (j.val : ℝ))| =
      3 * |(i.val : ℝ) - (j.val : ℝ)| := by
    rw [show (δ + 3 * (i.val : ℝ)) - (δ + 3 * (j.val : ℝ)) =
      3 * ((i.val : ℝ) - (j.val : ℝ)) by ring, abs_mul, abs_of_pos (by norm_num)]
  rw [h]
  linarith

/-- The shifted spread configurations put the robots on distinct points. -/
theorem spreadConfigAt_injective {n : ℕ} (δ : ℝ) :
    Function.Injective (spreadConfigAt δ : Config n) := by
  intro i j h
  have h0 := congrArg (fun p : P => p 0) h
  simp [spreadConfigAt] at h0
  exact Fin.ext (by exact_mod_cast h0)

/-- The spread configuration puts the robots on distinct points. -/
theorem spreadConfig_injective {n : ℕ} : Function.Injective (spreadConfig : Config n) :=
  spreadConfigAt_injective 0

/-- The spread configuration is a fat one. -/
theorem fat_spreadConfig {n : ℕ} : FatConfig (spreadConfig : Config n) :=
  fat_spreadConfigAt 0

/-- The pattern of `n` points: the spread configuration itself. -/
def spreadPattern (n : ℕ) : Multiset P :=
  (Finset.univ : Finset (Fin n)).val.map (fun i => (spreadConfig : Config n) i)

/-- The spread pattern has as many points as there are robots. -/
theorem card_spreadPattern (n : ℕ) : (spreadPattern n).card = n := by
  simp [spreadPattern]

/-- The spread pattern has no point of multiplicity. -/
theorem nodup_spreadPattern (n : ℕ) : (spreadPattern n).Nodup :=
  Multiset.Nodup.map spreadConfig_injective (Finset.univ : Finset (Fin n)).nodup

/-- A co-located nonempty team has a connected visibility graph at every nonnegative radius. -/
theorem connected_const {n : ℕ} (hn : 0 < n) (V : ℝ) (hV : 0 ≤ V) (p : P) :
    (Survey.Scattering.visibilityGraph V (fun _ : Fin n => p)).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨0, hn⟩, fun j => ?_⟩
  by_cases h : (⟨0, hn⟩ : Fin n) = j
  · subst j; exact SimpleGraph.Reachable.rfl
  · apply SimpleGraph.Adj.reachable
    exact ⟨h, Or.inl (by simpa [Plane.SeesLimited] using hV)⟩

/-- A team the family admits is nonempty. -/
theorem teamOk_pos {t : Team} {k : ℕ} (h : TeamOk t k) : 0 < k := by
  cases t <;> simp [TeamOk, MobilityMatters.Problems.GatherAny,
      MobilityMatters.Problems.GatherTwo, MobilityMatters.Problems.GatherThreePlus] at h <;> omega

/-- **There is an instance at every size the family admits**, in the composed model of the
parts of every axes record and goal (the legacy `assemble_instances_exist`). -/
theorem compose_instances_exist (axes : PlaneAxes) (goal : PlaneGoal) (n : ℕ)
    (hn : TeamOk goal.team n) :
    ∃ w : (compose axes goal (SplitCheck.partsOf axes goal)).World, w.1.1 = n ∧
      (compose axes goal (SplitCheck.partsOf axes goal)).team w = n := by
  by_cases h : goal.family = .gathering ∧ axes.connectedGatheringStart = true
  · obtain ⟨hb, V, hv, hV⟩ := axes.connectedGatheringStart_valid h.2
    refine ⟨⟨⟨n, ⟨fun _ => 0, 0⟩⟩, ?_⟩, rfl, rfl⟩
    refine ⟨hn, ?_, ?_⟩
    · show (SplitCheck.bodyOf axes.body).holds _
      rw [hb]; trivial
    · show (SplitCheck.goalOf goal).start axes (SplitCheck.visibilityOf axes.visibility) _
      rw [SplitCheck.goalOf_gathering h.1]
      show if axes.connectedGatheringStart then _ else True
      rw [ite_eq_left_of_eq_true _ _ (eq_true h.2), hv]
      exact connected_const (teamOk_pos hn) V hV 0
  have hnot : goal.family = .gathering → axes.connectedGatheringStart = false := by
    intro hf
    cases hs : axes.connectedGatheringStart <;> simp_all
  -- k-grouping (hub task 122): the pattern carries the number of groups, here none
  by_cases hk : goal.family = .kGrouping
  · refine ⟨⟨⟨n, ⟨(spreadConfig : Config n), 0⟩⟩, ?_⟩, rfl, rfl⟩
    refine ⟨hn, ?_, ?_⟩
    · show (SplitCheck.bodyOf axes.body).holds _
      cases axes.body with
      | fat => exact fat_spreadConfig
      | point => trivial
    · show (SplitCheck.goalOf goal).start axes (SplitCheck.visibilityOf axes.visibility) _
      rw [SplitCheck.goalOf_kGrouping hk]
      exact ⟨spreadConfig_injective, by simp⟩
  refine ⟨⟨⟨n, ⟨(spreadConfig : Config n), spreadPattern n⟩⟩, ?_⟩, rfl, rfl⟩
  refine ⟨hn, ?_, ?_⟩
  · show (SplitCheck.bodyOf axes.body).holds _
    cases axes.body with
    | fat => exact fat_spreadConfig
    | point => trivial
  · show (SplitCheck.goalOf goal).start axes (SplitCheck.visibilityOf axes.visibility) _
    unfold SplitCheck.goalOf
    cases hf : goal.family with
    | gathering =>
        show if axes.connectedGatheringStart then _ else True
        simp [hnot hf]
    | patternFormation =>
        exact ⟨card_spreadPattern n, spreadConfig_injective, fun _ => nodup_spreadPattern n⟩
    | mutualVisibility => exact spreadConfig_injective
    | uniformCircle => exact spreadConfig_injective
    | scattering => trivial
    | kGrouping => exact absurd hf hk
    | convergence => trivial
    | circleFormation => exact spreadConfig_injective
    | universalPatternFormation =>
        exact ⟨nodup_spreadPattern n, by
          rw [card_spreadPattern]
          cases ht : goal.team <;> rw [ht] at hn <;>
            simp [TeamOk, MobilityMatters.Problems.GatherAny, MobilityMatters.Problems.GatherTwo,
              MobilityMatters.Problems.GatherThreePlus] at hn <;> omega,
          (card_spreadPattern n).le⟩

/-- **Every algorithm admits an instance** of its team (the legacy `assemble_admits_instance`). -/
theorem compose_admits_instance (axes : PlaneAxes) (goal : PlaneGoal)
    (alg : (compose axes goal (SplitCheck.partsOf axes goal)).Algo) :
    ∃ w : (compose axes goal (SplitCheck.partsOf axes goal)).World,
      (compose axes goal (SplitCheck.partsOf axes goal)).admits alg w := by
  obtain ⟨w, hw, _⟩ := compose_instances_exist axes goal alg.1 alg.2.2.2.2
  exact ⟨w, hw.symm⟩

end Instances

/-! ## The common compass frame, over the parts (16 Nov 2026, task 90)

A copy of the legacy `compassAdv` (`Assemble/Plane.lean`, equal by `rfl`), and the membership of
the compass frame in the frames group of every frames value, read by the frames meaning. -/

/-- The adversary's choice of the global axes for every robot, and the destination itself
(the legacy `compassAdv`). -/
def compassAdv (k : ℕ) : PlaneAdv k := ⟨fun _ => compassFrame, fun _ => 1⟩

/-- The compass frame is in the frames group of every frames value. -/
theorem framesOf_compassFrame_mem (fr : PlaneFrames) :
    compassFrame.similarity ∈ (SplitCheck.framesOf fr).group.frames := by
  cases fr with
  | none => exact Subgroup.mem_top _
  | chirality =>
      show compassFrame.similarity ∈ Common.Plane.chiralityFrames
      rw [mem_chiralityFrames_similarity]
      simp [compassFrame]
  | oneAxis =>
      show compassFrame.similarity ∈ Common.Plane.oneAxisFrames
      rw [Common.Plane.mem_oneAxisFrames]
      show (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 ∧ (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 1
      simp
  | compass =>
      show compassFrame.similarity ∈ Common.Plane.compassFrames
      rw [mem_compassFrames_similarity]
      rfl

end MobilityMatters.Assemble.Plane.Compose
