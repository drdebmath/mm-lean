module

public import MobilityMatters.Survey.Gathering.AllMultiplicity
public import MobilityMatters.Survey.Gathering.Models.AsyncWeak
public import MobilityMatters.Survey.Gathering.Models.Assumptions.AsyncWeak

@[expose] public section

/-!
# Gathering, variant `async_weak`: the co-located starts, over the start sibling

Hub task #443 (rows of `gathering/async_weak`), after the accepted audit #254 (pilot of the plane
engine, rulings of 19 and 20 Nov 2026); retargeted to the start sibling by hub task #374 (engine
finding PE1, ruling of 25 Nov 2026).

**The model** (`Models/AsyncWeak.lean`): ASYNC as event runs (engine finding PE3), oblivious,
weak multiplicity detection, `frames = none` (similarities), non-rigid moves `.nonRigid 1`,
unlimited visibility, no faults, teams `≥ 3`, and **distinct starts** (`parts_async_weak` has
`startCondition := .distinct`, `PLANE_START_CONDITIONS`): the source [Cieliebak2012Gathering]
starts "in distinct locations" (§1.3 p. 832; proof of Thm 5.35, "since H is initial, it is still and plain by
definition").  **The start sibling** `model_async_weak_anyStart` (`PLANE_START_SIBLINGS`) has the
same axes, goal record and assumptions, composed from `parts_async_weak_anyStart`, the parts
with the start condition reset to `.any`: every start, robots on one point included.  [Agmon2006Fault] p. 58
notes that gathering is impossible from more than one multiplicity point; this file proves it
over the sibling.

**The counterexample.**  Four robots on the start `(2, 2)` (two at `(0, 0)`, two at `(1, 0)`).
Every observed point holds at least two robots, so the weak view is the view without
multiplicity detection with every point flagged `multiple` (`weak_observe_of_all_multiple`); the
two groups run as the robots of `Variants.Gathering.NoMultiplicity` (`look_G`, `step_G`) under
its fair SSYNC adversary with frames `±1` (similarities).  A fair round execution is an event run
of the ASYNC model (`Compose.compose_solves_gathers_round`, PE3), so a solver would gather on it,
which `NoMultiplicity.notGathered` refutes.  The group-reduction lemmas
(`weak_observe_of_all_multiple`, `visiblePositions_unlimited`, `valgW`, `posG`, `advG`, `look_G`,
`step_G`, `sg_sq`) are the axes-generic ones of the family lemma file `AllMultiplicity.lean` (hub
task #637), applied at `ax := axes_async_weak` (`allMultAxes_async_weak`, by `rfl`).  The start `(2, 2)` is not an instance of `model_async_weak` (`start4_not_distinct`).

| source | Lean name | status |
|---|---|---|
| survey optimality "colours tight, no colours" (`obligation_optimal_colours_async_weak`) over `model_async_weak` | -- | OPEN (FAITHFUL modulo PE3; NOT FORMALISED) |
| [Cieliebak2012Gathering] result (`obligation_Cieliebak2012Gathering_async_weak_0`) over `model_async_weak` | -- | OPEN (FAITHFUL modulo PE3; NOT FORMALISED) |
| the optimality row over the start sibling (co-located starts) | `not_obligation_optimal_colours_async_weak_anyStart` | **FALSE OVER THE SIBLING** (counterexample PROVED) |
| the result row over the start sibling (co-located starts) | `not_obligation_Cieliebak2012Gathering_async_weak_0_anyStart` | **FALSE OVER THE SIBLING** (counterexample PROVED) |
| no algorithm gathers from a start whose points all hold `≥ 2` robots ([Agmon2006Fault] p. 58), over the sibling | `not_solves_all_multiplicity`, `not_solves_world4` | **PROVED** (all algorithms of `model_async_weak_anyStart`) |
| the start `(2, 2)` is not a start of `model_async_weak` | `start4_not_distinct` | PROVED |
| the sibling has the variant's assumptions | `model_async_weak_anyStart_assumptions` | PROVED (`decide`) |
| `axes_async_weak` satisfies the hypotheses of `AllMultiplicity.lean` | `allMultAxes_async_weak` | PROVED (`rfl`) |

**Limits.**  Nothing here says a row is false for the source: over `model_async_weak` both rows
are the [Cieliebak2012Gathering] theorem (FAITHFUL modulo PE3), and that upper bound is NOT
FORMALISED.  The time question `open_async_weak_gathering_0` is text only.
-/


namespace MobilityMatters.Survey.Gathering.RowsAsyncWeak

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Schedule MobilityMatters.Formalization MobilityMatters.Plane
  MobilityMatters.Survey.Gathering.Models MobilityMatters.Variants.Gathering
open MobilityMatters.Assemble.Plane.Compose
open MobilityMatters.Survey.Gathering.Bridge (toP ofP ofP_toP toP_ofP toP_add toP_sub toP_smul
  toP_injective sframe sframe_toLocal sframe_toGlobal seenOf)
open MobilityMatters.Survey.Gathering.AllMultiplicity

open Classical


/-- `axes_async_weak` is of the form the lemmas of `AllMultiplicity.lean` are stated for
(oblivious, non-rigid `δ = 1`, weak multiplicity, unlimited visibility, transparent). -/
theorem allMultAxes_async_weak : allMultAxes axes_async_weak = axes_async_weak := rfl

/-- The start sibling has the assumptions of the variant (the start condition is read only by
`wellFormed`). -/
theorem model_async_weak_anyStart_assumptions :
    model_async_weak_anyStart.assumptions = Claims.gathering.assumptions_async_weak := by
  decide

/-- **No algorithm of the composed ASYNC model gathers from groups of at least two robots on at
least two points**: the groups run as the robots of `Variants.Gathering.NoMultiplicity` under its
SSYNC adversary, and a fair round execution is an event run of the model
(`compose_solves_gathers_round`). -/
theorem not_solves_groups {k m : ℕ} (prog : PlaneProgram axes_async_weak k)
    (hadm : parts_async_weak_anyStart.Admissible axes_async_weak goal_async_weak prog)
    (inst : PlaneInstance k)
    (hwf : parts_async_weak_anyStart.WellFormed axes_async_weak goal_async_weak ⟨k, inst⟩)
    (g : Fin k → Fin (m + 2)) (c0 : NoMultiplicity.Config (m + 2))
    (hinj : Function.Injective c0) (hsurj : Function.Surjective g)
    (hfib : ∀ i, ∃ j, j ≠ i ∧ g j = g i) (hstart : ∀ i, inst.start i = toP (c0 (g i))) :
    ¬ (compose axes_async_weak goal_async_weak parts_async_weak_anyStart).Solves ⟨k, prog, hadm⟩
      ⟨⟨k, inst⟩, hwf⟩ := by
  intro hS
  have hk : 0 < k := by
    obtain ⟨i⟩ : Nonempty (Fin k) := ⟨(hsurj 0).choose⟩
    exact Fin.pos i
  let alg := prog.at inst.pattern
  let alg' := valgW axes_async_weak alg
  have hsg := sg_sq m
  let sch : ℕ → Finset (Fin (m + 2)) :=
    fun t => NoMultiplicity.act alg' m t (NoMultiplicity.exec alg' m c0 t)
  have hfair : NoMultiplicity.Fair sch := NoMultiplicity.fair_exec (alg := alg') c0 hinj
  let ex : Execution (PlaneAlgo.system axes_async_weak alg) (PlaneAlgo.algorithm axes_async_weak alg) :=
    { conf := fun t => posG axes_async_weak alg g
        (NoMultiplicity.run alg' (NoMultiplicity.sg m) sch c0 t)
      sched := fun t => (↑(actG g (sch t)) : Set (Fin k))
      adv := fun t => advG g (NoMultiplicity.sg m) hsg
        (NoMultiplicity.run alg' (NoMultiplicity.sg m) sch c0 t)
      step_eq := fun t => by
        rw [NoMultiplicity.run]
        exact (step_G axes_async_weak alg g hsurj hfib _ _ _ _).symm }
  have hssync : IsSSync ex.sched := by
    refine ⟨fun t => ?_, fun i t => ?_⟩
    · obtain ⟨a, ha⟩ := hfair.nonempty t
      obtain ⟨i, rfl⟩ := hsurj a
      exact ⟨i, by simp [ex, actG, ha]⟩
    · obtain ⟨t', ht', h⟩ := hfair.infinitely (g i) t
      exact ⟨t', ht', by simp [ex, actG, h]⟩
  have h0 : ex.conf 0 = PlaneInstance.initialConf axes_async_weak alg rfl inst := by
    funext i
    show ((toP (c0 (g i)), ()), ()) = ((inst.start (Fin.cast rfl.symm i), alg.initLight), alg.init)
    simp [hstart]
    rfl
  have hres := compose_solves_gathers_round parts_async_weak_anyStart (g := goal_async_weak)
    ⟨rfl, rfl⟩ rfl rfl _ _ hS hk rfl ex h0 hssync.2 (fun t i => Subgroup.mem_top _)
  obtain ⟨T, p, hp⟩ := hres
  have hg' : NoMultiplicity.Gathered (NoMultiplicity.run alg' (NoMultiplicity.sg m) sch c0 T) := by
    intro a b
    obtain ⟨i, rfl⟩ := hsurj a
    obtain ⟨j, rfl⟩ := hsurj b
    have h1 : toP (NoMultiplicity.run alg' (NoMultiplicity.sg m) sch c0 T (g i)) = p :=
      hp T le_rfl i
    have h2 : toP (NoMultiplicity.run alg' (NoMultiplicity.sg m) sch c0 T (g j)) = p :=
      hp T le_rfl j
    exact toP_injective (h1.trans h2.symm)
  rw [NoMultiplicity.run_eq_exec] at hg'
  exact NoMultiplicity.notGathered (alg := alg') c0 hinj T hg'

/-- A start with at least two points, every one of which holds at least two robots. -/
def AllMultipleStart {k : ℕ} (s : Fin k → P) : Prop :=
  2 ≤ (Finset.univ.image s).card ∧ ∀ i, ∃ j, j ≠ i ∧ s j = s i

/-- The groups of a start whose points all hold at least two robots: the robot `i` is in the
group `g i` at the point `c0 (g i)`. -/
theorem groups_of_allMultiple {k : ℕ} (s : Fin k → P) (h : AllMultipleStart s) :
    ∃ (m : ℕ) (g : Fin k → Fin (m + 2)) (c0 : NoMultiplicity.Config (m + 2)),
      Function.Injective c0 ∧ Function.Surjective g ∧ (∀ i, ∃ j, j ≠ i ∧ g j = g i) ∧
      ∀ i, s i = toP (c0 (g i)) := by
  set S := Finset.univ.image s with hS
  obtain ⟨m, hm⟩ : ∃ m, S.card = m + 2 := ⟨S.card - 2, by have h2 : 2 ≤ S.card := h.1; omega⟩
  let e : S ≃ Fin (m + 2) := S.equivFin.trans (finCongr hm)
  have hmem : ∀ i, s i ∈ S := fun i => Finset.mem_image_of_mem s (Finset.mem_univ i)
  refine ⟨m, fun i => e ⟨s i, hmem i⟩, fun a => ofP (e.symm a).1, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    have h1 : (e.symm a).1 = (e.symm b).1 := by
      have := congrArg toP hab
      simpa using this
    exact e.symm.injective (Subtype.ext h1)
  · intro a
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (e.symm a).2
    refine ⟨i, ?_⟩
    have : (⟨s i, hmem i⟩ : S) = e.symm a := Subtype.ext hi
    show e ⟨s i, hmem i⟩ = a
    rw [this, Equiv.apply_symm_apply]
  · intro i
    obtain ⟨j, hj, hji⟩ := h.2 i
    exact ⟨j, hj, by simp [hji]⟩
  · intro i
    simp

/-- **Per instance**: no algorithm of `model_async_weak_anyStart` gathers from a start with at
least two points, each holding at least two robots (two multiplicity points, [Agmon2006Fault] p. 58). -/
theorem not_solves_all_multiplicity (u : model_async_weak_anyStart.Algo) (w : model_async_weak_anyStart.World)
    (hw : AllMultipleStart w.1.2.start) : ¬ model_async_weak_anyStart.Solves u w := by
  obtain ⟨⟨k, inst⟩, hwf⟩ := w
  have hk : TeamOk goal_async_weak.team k := hwf.1
  change ¬ (compose axes_async_weak goal_async_weak parts_async_weak_anyStart).Solves
    (uniformRun axes_async_weak goal_async_weak
      (parts_async_weak_anyStart.readings axes_async_weak goal_async_weak)
      (parts_async_weak_anyStart.admitsIdle axes_async_weak goal_async_weak rfl) u () k) ⟨⟨k, inst⟩, hwf⟩
  have hrun : uniformRun axes_async_weak goal_async_weak
      (parts_async_weak_anyStart.readings axes_async_weak goal_async_weak)
      (parts_async_weak_anyStart.admitsIdle axes_async_weak goal_async_weak rfl) u () k
        = ⟨k, u.1.run k, u.2 k hk⟩ := by
    unfold uniformRun
    exact dite_eq_left hk
  rw [hrun]
  obtain ⟨m, g, c0, hinj, hsurj, hfib, hstart⟩ := groups_of_allMultiple inst.start hw
  exact not_solves_groups (u.1.run k) (u.2 k hk) inst hwf g c0 hinj hsurj hfib hstart

/-- The start `(2, 2)`: two robots at `(0, 0)` and two at `(1, 0)`. -/
noncomputable def start4 : Fin 4 → P := fun i => toP (if (i : ℕ) < 2 then 0 else 1, 0)

/-- The instance of four robots on the start `(2, 2)`; the start sibling admits it (C2 of the
ruling of 25 Nov 2026 on hub task 374: `world4` is a `model_async_weak_anyStart.World`). -/
noncomputable def world4 : model_async_weak_anyStart.World :=
  ⟨⟨4, ⟨start4, 0⟩⟩, by
    refine ⟨show 3 ≤ 4 by norm_num, trivial, ?_⟩
    show (Assumptions.Family.Gathering.Goal.meaning goal_async_weak).start axes_async_weak _ _
    simp [Assumptions.Family.Gathering.Goal.meaning, axes_async_weak]⟩

/-- Both points of the start `(2, 2)` hold two robots. -/
theorem allMultiple_start4 : AllMultipleStart start4 := by
  have hne : start4 0 ≠ start4 2 := by
    intro h
    have := congrArg (fun q => (ofP q).1) h
    simp [start4] at this
  refine ⟨Finset.one_lt_card.2 ⟨start4 0, by simp, start4 2, by simp, hne⟩, ?_⟩
  intro i
  fin_cases i
  · exact ⟨1, by decide, by simp [start4]⟩
  · exact ⟨0, by decide, by simp [start4]⟩
  · exact ⟨3, by decide, by simp [start4]⟩
  · exact ⟨2, by decide, by simp [start4]⟩

/-- **No algorithm of `model_async_weak_anyStart` solves the instance `(2, 2)`**, which every
algorithm covers (team 4, class `finite`). -/
theorem not_solves_world4 (u : model_async_weak_anyStart.Algo) : ¬ model_async_weak_anyStart.Solves u world4 :=
  not_solves_all_multiplicity u world4 allMultiple_start4

/-- **Counterexample to the row `obligation_optimal_colours_async_weak`** over the start sibling
`model_async_weak_anyStart`: its upper half (`ClaimT` with `0` colours on every admitted instance)
fails at the start `(2, 2)`.  Over `model_async_weak` (distinct starts, hub task 374) the row is
open. -/
theorem not_obligation_optimal_colours_async_weak_anyStart :
    ¬ Claims.gathering.obligation_optimal_colours_async_weak model_async_weak_anyStart
      model_async_weak_assumptions := by
  rintro ⟨⟨u, C, -, -, -, -, hall⟩, -⟩
  exact not_solves_world4 u (hall world4 ⟨composeT_admits parts_async_weak_anyStart rfl u world4, trivial⟩)

/-- The same instance refutes the result row `obligation_Cieliebak2012Gathering_async_weak_0`
over the start sibling `model_async_weak_anyStart` (the audit's A1); over `model_async_weak` the
row is open. -/
theorem not_obligation_Cieliebak2012Gathering_async_weak_0_anyStart :
    ¬ Claims.gathering.obligation_Cieliebak2012Gathering_async_weak_0 model_async_weak_anyStart
      model_async_weak_assumptions := by
  rintro ⟨u, C, -, -, -, -, hall⟩
  exact not_solves_world4 u (hall world4 ⟨composeT_admits parts_async_weak_anyStart rfl u world4, trivial⟩)

/-- **The start `(2, 2)` is not a start of `model_async_weak`**: its robots `0` and `1` share a
point, and the variant's starts are distinct (`startCondition := .distinct`, hub task 374). -/
theorem start4_not_distinct :
    ¬ parts_async_weak.WellFormed axes_async_weak goal_async_weak ⟨4, ⟨start4, 0⟩⟩ := by
  intro h
  have hd : DistinctStart start4 := ((parts_async_weak.wellFormed_iff _ _ _).1 h).2.2.1
  have : start4 0 = start4 1 := by simp [start4]
  exact absurd (hd this) (by decide)

end MobilityMatters.Survey.Gathering.RowsAsyncWeak
