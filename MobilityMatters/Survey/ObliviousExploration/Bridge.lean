module

public import MobilityMatters.Survey.ObliviousExploration.Proofs
public import MobilityMatters.Survey.ObliviousExploration.Models.Ring
public import MobilityMatters.Survey.ObliviousExploration.Models.RingSsync
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Precondition
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Engine.Multiplicity.Weak
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Topology.RingWholeView.System

@[expose] public section

/-!
# The bridge from the papers' model to the generated model of the family `oblivious-exploration`

The papers [Flocchini2013Ring] and [Lamani2010Ring] are read in `Papers/Flocchini2013Ring.lean`
(`Explorable n k`: a protocol `Algo n`, the whole-ring view with multiplicities `0`, `1`, `2`,
unoriented, a synchronous adversary).  The generated model of the rings of the family is
composed from the meanings of its assumptions (`Topology/RingWholeView.lean`, S10; the old
engine's `obliviousRingModel`): the same whole-ring view, the multiplicity read through the
multiplicity detection's meaning, the orientation chosen by the adversary in every round
(`Adv := Fin k → Bool`), the start quantified in the task under the start policy.

**The bridge** (`explorable_of_task`): if a program `p` solves the terminating task on the ring
of `n ≥ 3` nodes, for parts with the weak multiplicity detection, the tower-free start policy, no
common chirality, towers, no faults and a scheduler that admits the fully synchronous executions,
then `Explorable n p.robots`.  The synchronous executions of the
paper's protocol `paperAlgo p n` are simulated by executions of the engine in which every
robot is activated in every round (a fully synchronous schedule is a fair asynchronous and a
semi-synchronous one: `Scheduler.Meaning.AdmitsFSync`).  The paper's *adversary choice of the
edge of a robot with a symmetric view* is the engine's orientation `adv t i`.

The bridge goes in one direction only: an impossibility of the paper's model is an
impossibility of the generated model.  It is used for the lower bounds.
-/

namespace MobilityMatters.Survey.ObliviousExploration.Bridge

open MobilityMatters.Formalization MobilityMatters.Common MobilityMatters.Schedule
open MobilityMatters.Assemble.GraphRobots
open MobilityMatters.Papers.Flocchini2013Ring
open MobilityMatters.Survey.ObliviousExploration.Proofs

/-- The view of the engine from a paper reading: `x ↦ a (x.val)`. -/
def toView (n : ℕ) (a : Reading) : RingView n := fun x => a x.val

/-- The paper's decision from the engine's action. -/
def decOfStep : RingStep → Dec
  | .stay => .stay
  | .forward => .fst
  | .backward => .snd

lemma Dec.swap_swap (d : Dec) : d.swap.swap = d := by cases d <;> rfl

/-- The paper's protocol of a program of the engine: on an ordered pair of readings, the
action of the program on the reading that comes first in a fixed well order, translated.
(The two readings of a view are exchanged by the orientation, which the adversary chooses.) -/
noncomputable def decFun (p : ObliviousRingProgram) (n : ℕ) (a b : Reading) : Dec := by
  classical
  exact if a = b ∨ WellOrderingRel a b then decOfStep (p.compute n (toView n a))
    else (decOfStep (p.compute n (toView n b))).swap

/-- The protocol of the papers' model that a program of the engine gives on `n` nodes. -/
noncomputable def paperAlgo (p : ObliviousRingProgram) (n : ℕ) : Algo n where
  dec := decFun p n
  consistent := by
    intro a b hab
    classical
    unfold decFun
    rcases trichotomous_of (WellOrderingRel (α := Reading)) a b with h | h | h
    · have h' : ¬ WellOrderingRel b a := asymm_of (WellOrderingRel (α := Reading)) h
      have hba : ¬ b = a := fun e => hab e.symm
      simp only [h, or_true, if_true, hab, hba, h', or_self, if_false]
    · exact absurd h hab
    · have h' : ¬ WellOrderingRel a b := asymm_of (WellOrderingRel (α := Reading)) h
      have hba : b = a ∨ WellOrderingRel b a := Or.inr h
      simp only [hab, h', or_self, if_false, hba, if_true]
      exact (Dec.swap_swap _).symm

variable {n k : ℕ}

/-- The orientation the adversary gives robot `i` when the paper's adversary says `d`. -/
noncomputable def chooseOrient (p : ObliviousRingProgram) (c : Config n k) (i : Fin k)
    (d : ZMod n) : Bool := by
  classical
  exact
    if readF c (c i) = readB c (c i) then
      (match p.compute n (toView n (readF c (c i))) with
       | .forward => decide (d = 1)
       | .backward => decide (d = -1)
       | .stay => true)
    else decide (WellOrderingRel (readF c (c i)) (readB c (c i)))

/-- The configuration of the engine of a placement. -/
def confOf (p : ObliviousRingProgram) (n : ℕ) (c : Config n p.robots) :
    Configuration (obliviousRingSystem n p.robots .weak) Unit :=
  fun i => ((c i, ()), ())

/-- The system of the oblivious robots on a ring with the weak multiplicity detection. -/
abbrev RS (n k : ℕ) := obliviousRingSystem n k .weak

lemma look_true [NeZero n] (c : Config n k) (adv : (RS n k).Adv) (i : Fin k)
    (h : adv i = true) :
    (RS n k).look adv (fun j => (c j, ())) i = toView n (readF c (c i)) := by
  funext x
  simp only [RS, obliviousRingSystem, multiplicityReading, toView, readF, mult, cnt, ringCount,
    h, ringSign, ZMod.natCast_zmod_val, one_mul]

lemma look_false [NeZero n] (c : Config n k) (adv : (RS n k).Adv) (i : Fin k)
    (h : adv i = false) :
    (RS n k).look adv (fun j => (c j, ())) i = toView n (readB c (c i)) := by
  funext x
  simp only [RS, obliviousRingSystem, multiplicityReading, toView, readB, mult, cnt, ringCount,
    h, ringSign, ZMod.natCast_zmod_val]
  rw [show c i + -1 * x = c i - x by ring]

lemma move_eq (c : Config n k) (adv : (RS n k).Adv) (i : Fin k) (act : RingStep) :
    (RS n k).move adv (fun j => (c j, ())) i act =
      match act with
      | .stay => c i
      | .forward => c i + ringSign n (adv i)
      | .backward => c i - ringSign n (adv i) := by
  cases act <;> rfl

lemma engine_move_eq [NeZero n] (p : ObliviousRingProgram) (c : Config n p.robots)
    (adv : (RS n p.robots).Adv) (i : Fin p.robots) (d : ZMod n) (hd : d = 1 ∨ d = -1)
    (hadv : adv i = chooseOrient p c i d) :
    (RS n p.robots).move adv (fun j => (c j, ())) i
      (p.compute n ((RS n p.robots).look adv (fun j => (c j, ())) i)) =
      moveOf (paperAlgo p n) c i d := by
  classical
  rw [move_eq]
  unfold chooseOrient at hadv
  by_cases hsym : readF c (c i) = readB c (c i)
  · simp only [hsym, ↓reduceIte] at hadv
    have hl : (RS n p.robots).look adv (fun j => (c j, ())) i =
        toView n (readB c (c i)) := by
      cases hv : adv i
      · exact look_false c adv i hv
      · rw [look_true c adv i hv, hsym]
    have hdec : decOf (paperAlgo p n) c i = decOfStep (p.compute n (toView n (readB c (c i)))) := by
      show decFun p n (readF c (c i)) (readB c (c i)) = _
      simp only [decFun, hsym, true_or, ↓reduceIte]
    rw [hl]
    unfold moveOf
    rw [hdec]
    have hf : ringSign n (decide (d = 1)) = d := by
      by_cases h : d = 1
      · simp [h, ringSign]
      · have : d = -1 := hd.resolve_left h
        rw [decide_eq_false h]; simp [ringSign, this]
    have hbk : ringSign n (decide (d = -1)) = -d := by
      by_cases h : d = -1
      · simp [h, ringSign]
      · have : d = 1 := hd.resolve_right h
        rw [decide_eq_false h]; simp [ringSign, this]
    cases hc : p.compute n (toView n (readB c (c i)))
    · simp [decOfStep, hsym]; rfl
    · rw [hc] at hadv
      simp only [decOfStep, hsym, ↓reduceIte]
      rw [hadv, hf]
    · rw [hc] at hadv
      simp only [decOfStep, hsym, ↓reduceIte]
      rw [hadv, hbk]; try (rw [sub_neg_eq_add])
  · simp only [hsym, ↓reduceIte] at hadv
    by_cases hr : WellOrderingRel (readF c (c i)) (readB c (c i))
    · have hv : adv i = true := by simpa [hr] using hadv
      have hl := look_true c adv i hv
      have hdec : decOf (paperAlgo p n) c i =
          decOfStep (p.compute n (toView n (readF c (c i)))) := by
        show decFun p n (readF c (c i)) (readB c (c i)) = _
        simp only [decFun, hr, or_true, ↓reduceIte]
      rw [hl]
      unfold moveOf
      rw [hdec]
      cases hc : p.compute n (toView n (readF c (c i))) <;>
        simp_all [decOfStep, ringSign] <;> first | rfl | (rw [sub_eq_add_neg]) | (rw [← sub_eq_add_neg])
    · have hv : adv i = false := by simpa [hr] using hadv
      have hl := look_false c adv i hv
      have hdec : decOf (paperAlgo p n) c i =
          (decOfStep (p.compute n (toView n (readB c (c i))))).swap := by
        show decFun p n (readF c (c i)) (readB c (c i)) = _
        simp only [decFun, hr, hsym, or_self, ↓reduceIte]
      rw [hl]
      unfold moveOf
      rw [hdec]
      cases hc : p.compute n (toView n (readB c (c i))) <;>
        simp_all [decOfStep, ringSign, Dec.swap] <;> first | rfl | (rw [sub_eq_add_neg]) | (rw [← sub_eq_add_neg])

/-- A decision other than `stay` changes the node of the robot. -/
lemma moveOf_ne_of_ne_stay [NeZero n] (hn : 2 ≤ n) {A : Algo n} {c : Config n k} {i : Fin k}
    (h : decOf A c i ≠ .stay) {d : ZMod n} (hd : d = 1 ∨ d = -1) : moveOf A c i d ≠ c i := by
  classical
  have h1 : (1 : ZMod n) ≠ 0 := one_ne_zero' hn
  have hd0 : d ≠ 0 := by
    rcases hd with rfl | rfl
    · exact h1
    · exact neg_ne_zero.mpr h1
  unfold moveOf
  cases hc : decOf A c i
  · exact absurd hc h
  · simp only [hc]
    split_ifs
    · intro e; exact hd0 (by linear_combination e)
    · intro e; exact h1 (by linear_combination e)
  · simp only [hc]
    split_ifs
    · intro e; exact hd0 (by linear_combination e)
    · intro e; exact h1 (by linear_combination -e)

/-- **The simulation**: a synchronous execution of the paper's protocol `paperAlgo p n` is the
trace of an execution of the engine in which every robot is activated in every round. -/
noncomputable def simExec [NeZero n] (p : ObliviousRingProgram)
    (e : FsyncExec (paperAlgo p n) p.robots) :
    Execution (RS n p.robots) (p.toAlgorithm n .weak) where
  conf t := confOf p n (e.pos t)
  sched _ := Set.univ
  adv t i := chooseOrient p (e.pos t) i (e.dir t i)
  step_eq := by
    intro t
    funext i
    have hm := engine_move_eq p (e.pos t) (fun i => chooseOrient p (e.pos t) i (e.dir t i)) i
      (e.dir t i) (e.dir_unit t i) rfl
    simp only [step, Set.mem_univ, if_true, confOf, ObliviousRingProgram.toAlgorithm]
    refine Prod.ext (Prod.ext ?_ rfl) rfl
    show e.pos (t + 1) i = _
    rw [e.step t i]
    exact hm.symm

/-- **The bridge**, over a generic multiplicity `d = weak`: if every execution of the engine
(from the tower-free start `e.pos 0`) meets the terminating goal, then the paper's protocol
explores. -/
theorem explorable_of_run (p : ObliviousRingProgram) (n : ℕ) (hn : 3 ≤ n)
    (h : ∀ pos : Fin p.robots → ZMod n, Function.Injective pos →
      ∀ ex : Execution (RS n p.robots) (p.toAlgorithm n .weak),
        ex.conf 0 = initialConfiguration (RS n p.robots) (p.toAlgorithm n .weak) pos →
        (∀ t, ex.sched t = Set.univ) →
        Survey.ObliviousExploration.TerminatingGoal ex.conf) :
    Explorable n p.robots := by
  haveI : NeZero n := ⟨by omega⟩
  refine ⟨paperAlgo p n, fun e he => ?_⟩
  have hg := h (e.pos 0) he (simExec p e) (by funext i; rfl) (fun _ => rfl)
  obtain ⟨hexpl, T, hT⟩ := hg
  refine ⟨fun x => ?_, T, fun i => ?_⟩
  · obtain ⟨t, r, hr⟩ := hexpl x
    exact ⟨t, r, hr⟩
  · by_contra hne
    have h1 : (simExec p e).conf (T + 1) = (simExec p e).conf T := hT (T + 1) (by omega)
    have h2 := congrArg (fun f => (f i).1.1) h1
    have h3 : e.pos (T + 1) i = e.pos T i := h2
    rw [e.step T i] at h3
    exact moveOf_ne_of_ne_stay (by omega) hne (e.dir_unit T i) h3

/-- The bridge, over a generic multiplicity detection `d`, which is the weak one. -/
theorem explorable_of_run_d (d : Multiplicity) (hd : d = .weak) (p : ObliviousRingProgram)
    (n : ℕ) (hn : 3 ≤ n)
    (h : ∀ pos : Fin p.robots → ZMod n, Function.Injective pos →
      ∀ ex : Execution (obliviousRingSystem n p.robots d) (p.toAlgorithm n d),
        ex.conf 0 = initialConfiguration (obliviousRingSystem n p.robots d) (p.toAlgorithm n d)
          pos → (∀ t, ex.sched t = Set.univ) →
        Survey.ObliviousExploration.TerminatingGoal ex.conf) :
    Explorable n p.robots := by
  subst hd
  exact explorable_of_run p n hn h

/-- **The bridge from the papers' model to the generated model**: a program that solves the
terminating task of `obliviousRingModel` on the ring of `w.n` nodes, for axes with the weak
multiplicity detection, the tower-free start, no common chirality, non-exclusive robots and a
scheduler other than the sequential one, is a protocol that explores in the papers' model
(`Explorable`).  The two models agree on the view (the whole ring, weak multiplicity, no
orientation), on the start (the adversary's tower-free one), on the goal (every node visited,
then the configuration is constant) and on the faults (the papers' runs are fault-free, and
every faults value admits the fault-free executions, `AdmitsFaultFree`); they differ in the
scheduler, and the inclusion goes the right way: the papers' synchronous executions are
executions of the semi-synchronous and of the asynchronous adversary.  The old statement over the
old engine's axes is derived in `Assemble/GraphRobots/SplitCheckProofs.lean`
(`old_explorable_of_task`). -/
theorem explorable_of_task (P : Assumptions.Model.Topology.RingWholeView.Parts)
    (hmult : P.multiplicity = Assumptions.Engine.Multiplicity.Weak.meaning)
    (hs : P.scheduler.AdmitsFSync)
    (hstart : P.start = Assumptions.Engine.Start.TowerFree.meaning)
    (hch : ¬ P.chirality.common)
    (hex : P.exclusivity = Assumptions.Engine.Exclusivity.Towers.meaning)
    (hfaults : P.faults.AdmitsFaultFree)
    (hgoal : P.goal = Assumptions.Family.Goal.ObliviousExploration.Terminating.meaning)
    (p : ObliviousRingProgram) (w : ObliviousRingInstance) (hk : 0 < p.robots)
    (h : Assumptions.Model.Topology.RingWholeView.task P p w) : Explorable w.n p.robots := by
  obtain ⟨sch, chi, exc, fau, cr, st, mul, gl⟩ := P
  dsimp only at hmult hs hstart hch hex hfaults hgoal
  subst hmult hstart hex hgoal
  haveI : Nonempty (Fin p.robots) := ⟨⟨0, hk⟩⟩
  refine explorable_of_run_d .weak rfl p w.n w.hn (fun pos hinj ex hex0 hsch => ?_)
  have hf := hfaults cr ex
  exact h pos hinj ex.toRelaxed hex0
    ⟨fun hc => absurd hc hch, trivial, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2⟩
    (hs ex hsch)

/-! ## The obligations, in the generated model restricted to a sub-family -/

/-- The axes of the variant `ring` of the generated model, with the weak multiplicity
detection of the papers (the generated file `Models.lean` still carries the strong one). -/
def axesRingW : GraphRobotAxes := { Models.axes_ring with multiplicity := .weak }

/-- The axes of the variant `ring-ssync`, with the weak multiplicity detection. -/
def axesRingSsyncW : GraphRobotAxes := { Models.axes_ring_ssync with multiplicity := .weak }

/-- The meanings of the assumptions of the variant `ring`, with the weak multiplicity detection
of the papers (`Engine/Multiplicity/Weak.lean`). -/
def partsRingW : Assumptions.Model.Topology.RingWholeView.Parts :=
  { Models.parts_ring with multiplicity := Assumptions.Engine.Multiplicity.Weak.meaning }

/-- The meanings of the assumptions of the variant `ring-ssync`, with the weak multiplicity
detection. -/
def partsRingSsyncW : Assumptions.Model.Topology.RingWholeView.Parts :=
  { Models.parts_ring_ssync with multiplicity := Assumptions.Engine.Multiplicity.Weak.meaning }

/-- The generated model of the variant `ring`, restricted to the rings whose size satisfies `Q`
(the survey's precondition of the lower bounds). -/
noncomputable def modelRingW (Q : ℕ → Prop) : Model :=
  restrictModel (Assumptions.Model.Topology.RingWholeView.assemble axesRingW Models.goal_ring partsRingW) Q
    (fun _ _ => True)

/-- The generated model of the variant `ring-ssync`, restricted to the rings of size `Q`. -/
noncomputable def modelRingSsyncW (Q : ℕ → Prop) : Model :=
  restrictModel
    (Assumptions.Model.Topology.RingWholeView.assemble axesRingSsyncW Models.goal_ring_ssync partsRingSsyncW) Q
    (fun _ _ => True)

theorem modelRingW_assumptions (Q : ℕ → Prop) :
    (modelRingW Q).assumptions = Claims.oblivious_exploration.assumptions_ring := by
  show axesToAssumptions axesRingW Models.goal_ring = _
  decide

theorem modelRingSsyncW_assumptions (Q : ℕ → Prop) :
    (modelRingSsyncW Q).assumptions = Claims.oblivious_exploration.assumptions_ring_ssync := by
  show axesToAssumptions axesRingSsyncW Models.goal_ring_ssync = _
  decide

theorem explorable_of_task_ring (p : ObliviousRingProgram) (w : ObliviousRingInstance)
    (hk : 0 < p.robots) (h : Assumptions.Model.Topology.RingWholeView.task partsRingW p w) :
    Explorable w.n p.robots :=
  explorable_of_task partsRingW rfl Assumptions.Family.Scheduler.Async.admitsFSync rfl
    Assumptions.Family.Chirality.None.not_common rfl
    Assumptions.Model.Faults.None.admitsFaultFree rfl p w hk h

theorem explorable_of_task_ring_ssync (p : ObliviousRingProgram) (w : ObliviousRingInstance)
    (hk : 0 < p.robots) (h : Assumptions.Model.Topology.RingWholeView.task partsRingSsyncW p w) :
    Explorable w.n p.robots :=
  explorable_of_task partsRingSsyncW rfl Assumptions.Family.Scheduler.SSync.admitsFSync rfl
    Assumptions.Family.Chirality.None.not_common rfl
    Assumptions.Model.Faults.None.admitsFaultFree rfl p w hk h

/-- **Fewer than five robots fail on every ring of `SixFamily`**, per instance, in the generated
model of the variant `ring` restricted to the sub-family: no admitted program with fewer than five
robots solves the terminating task on a ring of `n ≥ 12`, `6 ∣ n` nodes (the bridge to the papers'
model, `explorable_of_task_ring`).  The statement the obligation had before the audit of 24 Oct. -/
theorem lb_agents_ring_sixFamily_generated_perInstance (b : ℕ) (hb : b ≤ 5) :
    Needs (modelRingW SixFamily) (fun alg _ => (modelRingW SixFamily).agents alg) b := by
  intro alg w hadm hlt hsol
  have hsol' : Assumptions.Model.Topology.RingWholeView.task partsRingW alg w.1 := hsol
  have hadm' : 0 < (alg : ObliviousRingProgram).robots ∧ (alg : ObliviousRingProgram).robots < w.1.n :=
    hadm.1
  have hlt' : (alg : ObliviousRingProgram).robots < b := hlt
  exact not_explorable_lt_five (n := w.1.n) w.2 (by omega) (explorable_of_task_ring alg w.1 hadm'.1 hsol')

/-- **The same, for the variant `ring-ssync`.** -/
theorem lb_agents_ring_ssync_sixFamily_generated_perInstance (b : ℕ) (hb : b ≤ 5) :
    Needs (modelRingSsyncW SixFamily) (fun alg _ => (modelRingSsyncW SixFamily).agents alg) b := by
  intro alg w hadm hlt hsol
  have hsol' : Assumptions.Model.Topology.RingWholeView.task partsRingSsyncW alg w.1 := hsol
  have hadm' : 0 < (alg : ObliviousRingProgram).robots ∧ (alg : ObliviousRingProgram).robots < w.1.n :=
    hadm.1
  have hlt' : (alg : ObliviousRingProgram).robots < b := hlt
  exact not_explorable_lt_five (n := w.1.n) w.2 (by omega)
    (explorable_of_task_ring_ssync alg w.1 hadm'.1 hsol')

/-- **Row 4, in the generated model** (`ring`, restricted to `SixFamily`): no program with at
most four robots solves the terminating task on every ring of `n ≥ 12`, `6 ∣ n` nodes that it
admits (the uniform obligation of the audit of 24 Oct, from the per-instance bound above).
Named `_vacuous` by the rule of the lane: the generated asynchronous model has no formalised
program that meets the goal on any ring (the five-robot algorithm of [Lamani2010Ring] and the
seventeen-robot algorithm of [Flocchini2013Ring] are not formalised), so non-vacuity of the
model is not established; the non-vacuous discharge is `lb_agents_ring_lamani_sixFamily`
in `paperRingModel`. -/
theorem lb_agents_ring_lamani_sixFamily_generated_vacuous :
    Claims.oblivious_exploration.obligation_lb_Lamani2010Ring_ring_1
      (modelRingW SixFamily) (modelRingW_assumptions _) :=
  Needs.questionOn_agents (k := 4) (lb_agents_ring_sixFamily_generated_perInstance 5 le_rfl)

/-- **Row 10, in the generated model** (`ring-ssync`, restricted to `SixFamily`), as row 4.
Named `_vacuous` for the same reason. -/
theorem lb_agents_ring_ssync_lamani_sixFamily_generated_vacuous :
    Claims.oblivious_exploration.obligation_lb_Lamani2010Ring_ring_ssync_1
      (modelRingSsyncW SixFamily) (modelRingSsyncW_assumptions _) :=
  Needs.questionOn_agents (k := 4) (lb_agents_ring_ssync_sixFamily_generated_perInstance 5 le_rfl)

/-- The **one-robot program that never moves**: a program of the generated model with fewer
robots than the bound, admitted on every ring of more than one node (the smaller values of the
`Ω` bound exist on its witnesses). -/
def oneIdleProgram : ObliviousRingProgram where
  robots := 1
  initPos := fun _ _ _ => 0
  compute := fun _ _ => .stay

/-- The ring of `lcm(1, …, N + 512)` nodes is large: at least `N + 512` nodes, and `9 ≤ log₂`
of its size. -/
theorem lcmUpto_large (N : ℕ) :
    N + 512 ≤ Nat.lcmUpto (N + 512) ∧ 9 ≤ Nat.log2 (Nat.lcmUpto (N + 512)) := by
  have hdiv : N + 512 ∣ Nat.lcmUpto (N + 512) :=
    Finset.dvd_lcm (s := Finset.Icc 1 (N + 512)) (f := id)
      (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  have hle : N + 512 ≤ Nat.lcmUpto (N + 512) := Nat.le_of_dvd (Nat.lcmUpto_pos _) hdiv
  exact ⟨hle, (Nat.le_log2 (by omega)).mpr (by norm_num; omega)⟩

/-- **Row 5, in the generated model** (`ring`, restricted to `LcmFamily`): `Ω(log n)` agents on
infinitely many rings (`NeedsOmegaOften`, the obligation since the audit of 24 Oct), constant
`8`: the ring of `lcm(1, …, N + 512)` nodes, on which the one-robot program is admitted and below
the bound.  Named `_vacuous`, as row 4. -/
theorem lb_agents_ring_flocchini_lcmFamily_generated_vacuous :
    Claims.oblivious_exploration.obligation_lb_Flocchini2013Ring_ring_3
      (modelRingW LcmFamily) (modelRingW_assumptions _) := by
  refine ⟨8, by norm_num, fun N => ?_⟩
  obtain ⟨hle, hlog⟩ := lcmUpto_large N
  refine ⟨⟨⟨Nat.lcmUpto (N + 512), by omega⟩, N + 512, by omega, rfl⟩, ?_,
    ⟨oneIdleProgram, ⟨⟨Nat.one_pos, ?_⟩, trivial⟩, ?_⟩, ?_⟩
  · show N ≤ Nat.lcmUpto (N + 512)
    omega
  · show 1 < Nat.lcmUpto (N + 512)
    omega
  · show 8 * 1 < Nat.log2 (Nat.lcmUpto (N + 512))
    omega
  · intro alg hadm hlt hsol
    have hsol' : Assumptions.Model.Topology.RingWholeView.task partsRingW alg
        ⟨Nat.lcmUpto (N + 512), by omega⟩ := hsol
    have hadm' : 0 < (alg : ObliviousRingProgram).robots ∧
        (alg : ObliviousRingProgram).robots < Nat.lcmUpto (N + 512) := hadm.1
    have hex := explorable_of_task_ring alg ⟨Nat.lcmUpto (N + 512), by omega⟩ hadm'.1 hsol'
    have := log2_le_of_explorable_lcm hadm'.2 hex
    have hlt' : 8 * (alg : ObliviousRingProgram).robots < Nat.log2 (Nat.lcmUpto (N + 512)) := hlt
    omega

/-- **Row 11, in the generated model** (`ring-ssync`, restricted to `LcmFamily`). -/
theorem lb_agents_ring_ssync_flocchini_lcmFamily_generated_vacuous :
    Claims.oblivious_exploration.obligation_lb_Flocchini2013Ring_ring_ssync_3
      (modelRingSsyncW LcmFamily) (modelRingSsyncW_assumptions _) := by
  refine ⟨8, by norm_num, fun N => ?_⟩
  obtain ⟨hle, hlog⟩ := lcmUpto_large N
  refine ⟨⟨⟨Nat.lcmUpto (N + 512), by omega⟩, N + 512, by omega, rfl⟩, ?_,
    ⟨oneIdleProgram, ⟨⟨Nat.one_pos, ?_⟩, trivial⟩, ?_⟩, ?_⟩
  · show N ≤ Nat.lcmUpto (N + 512)
    omega
  · show 1 < Nat.lcmUpto (N + 512)
    omega
  · show 8 * 1 < Nat.log2 (Nat.lcmUpto (N + 512))
    omega
  · intro alg hadm hlt hsol
    have hsol' : Assumptions.Model.Topology.RingWholeView.task partsRingSsyncW alg
        ⟨Nat.lcmUpto (N + 512), by omega⟩ := hsol
    have hadm' : 0 < (alg : ObliviousRingProgram).robots ∧
        (alg : ObliviousRingProgram).robots < Nat.lcmUpto (N + 512) := hadm.1
    have hex := explorable_of_task_ring_ssync alg ⟨Nat.lcmUpto (N + 512), by omega⟩ hadm'.1 hsol'
    have := log2_le_of_explorable_lcm hadm'.2 hex
    have hlt' : 8 * (alg : ObliviousRingProgram).robots < Nat.log2 (Nat.lcmUpto (N + 512)) := hlt
    omega

/-! ### The bound "at least four" of [Devismes2013Probabilistic] (rows 3, 9) -/

/-- Row 3 in the generated model (`ring`, `SixFamily`); the uniform obligation, from the
per-instance bound; named `_vacuous` as row 4. -/
theorem lb_agents_ring_devismes_sixFamily_generated_vacuous :
    Claims.oblivious_exploration.obligation_lb_Devismes2013Probabilistic_ring_0
      (modelRingW SixFamily) (modelRingW_assumptions _) :=
  Needs.questionOn_agents (k := 3) (lb_agents_ring_sixFamily_generated_perInstance 4 (by norm_num))

/-- Row 9 in the generated model (`ring-ssync`, `SixFamily`); named `_vacuous` as row 4. -/
theorem lb_agents_ring_ssync_devismes_sixFamily_generated_vacuous :
    Claims.oblivious_exploration.obligation_lb_Devismes2013Probabilistic_ring_ssync_0
      (modelRingSsyncW SixFamily) (modelRingSsyncW_assumptions _) :=
  Needs.questionOn_agents (k := 3)
    (lb_agents_ring_ssync_sixFamily_generated_perInstance 4 (by norm_num))

end MobilityMatters.Survey.ObliviousExploration.Bridge
