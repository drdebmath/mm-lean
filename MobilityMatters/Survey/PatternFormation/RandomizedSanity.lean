module

public import MobilityMatters.Survey.PatternFormation.Scope

@[expose] public section

/-!
# Pattern formation, randomized and randomized-chirality: idle sanity facts

Sanity facts of the corrected models `model_randomized` (`GoalTerminating`, multiset targets) and
`model_randomized_chirality` (set patterns, `.direct`), moved from the scratch of hub task #308
(`ownscratch/lane2/task308-step2/Sanity.lean`) into the library (hub task #1479). The idle program
meets the goal on one admitted start and fails on another, so neither model is vacuous nor trivial.
They document the models; no survey row depends on them.

| Source | Lean name | Status |
|---|---|---|
| #308 sanity: idle success, `model_randomized` | `randomized_admitted_idle_success` | PROVED |
| #308 sanity: idle success, `model_randomized_chirality` | `randomized_chirality_admitted_idle_success` | PROVED |
| #308 sanity: idle failure, `model_randomized` | `randomized_admitted_idle_failure` | PROVED |
| #308 sanity: idle failure, `model_randomized_chirality` | `randomized_chirality_admitted_idle_failure` | PROVED |

The failure witness: three robots at `(0,0), (1,0), (3,0)` with the target pattern
`{(0,0), (1,0), (-1,0)}` (equal spacing), which is not similar to the start; the idle program never
moves, so the pattern is never formed. Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace MobilityMatters.Survey.PatternFormation.RandomizedSanity

open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.PatternFormation.Models
open MobilityMatters.Survey.PatternFormation.Scope

/-- **Idle success, `model_randomized`**: some algorithm of the model is admitted on some world
and solves it. The witness is the one of `Scope.goal_met_T_of` for `axes_randomized` and
`goal_randomized` (fault-free, `terminating` reading, a team that admits two robots, point
robots): the idle program of two robots at `(0,0), (1,0)` with the same pattern, transferred
to the uniform model. The injectivity conjunct of `goal_met_T_of` is dropped. With
`randomized_admitted_idle_failure` it shows the model is neither vacuous nor trivial. -/
theorem randomized_admitted_idle_success :
    ∃ (alg : model_randomized.Algo) (w : model_randomized.World),
      model_randomized.admits alg w ∧ model_randomized.Solves alg w := by
  obtain ⟨alg, w, hadm, hsol, _⟩ :=
    goal_met_T_of axes_randomized goal_randomized rfl rfl (by decide)
      (fun h => nomatch h) (by show 2 ≤ 2; omega) trivial
  exact ⟨alg, w, hadm, hsol⟩

/-- **Idle success, `model_randomized_chirality`**: some algorithm of the model is admitted on
some world and solves it (`direct` reading, set patterns). It restates
`Scope.goal_met_randomized_chirality` (the idle program of two robots at `(0,0), (1,0)`) without
its injectivity conjunct; the counterpart of `randomized_chirality_admitted_idle_failure`. -/
theorem randomized_chirality_admitted_idle_success :
    ∃ (alg : model_randomized_chirality.Algo) (w : model_randomized_chirality.World),
      model_randomized_chirality.admits alg w ∧ model_randomized_chirality.Solves alg w := by
  obtain ⟨alg, w, hadm, hsol, _⟩ := goal_met_randomized_chirality
  exact ⟨alg, w, hadm, hsol⟩

open MobilityMatters MobilityMatters.Formalization MobilityMatters.Common MobilityMatters.Plane
open MobilityMatters.Assemble.Plane.Compose
open MobilityMatters.Assemble.Plane.SplitCheck (partsOf bodyOf memoryOf_access
  goalOf_patternFormation faultsOf_none)
open MobilityMatters.Specs

/-- The start of the failure witness: three robots at `(0,0), (1,0), (3,0)`. -/
noncomputable def unequalStart : Config 3 :=
  ![!₂[0, 0], !₂[1, 0], !₂[3, 0]]

/-- The target pattern of the failure witness: `(0,0), (1,0), (-1,0)`, three equally spaced
collinear points. -/
noncomputable def equalSpacing : Multiset P :=
  !₂[0, 0] ::ₘ !₂[1, 0] ::ₘ !₂[-1, 0] ::ₘ 0

/-- The three robots of `unequalStart` start on distinct points (compared by first coordinate);
this is the distinct-start condition of a well-formed instance. -/
private theorem unequalStart_injective : Function.Injective unequalStart := by
  intro i j hij
  have hx := congrArg (fun p : P => p 0) hij
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num [unequalStart] at hx

/-- `equalSpacing` has no point of multiplicity, so it is also an admitted pattern where the goal
reads patterns as sets (`patternSet`, as in `goal_randomized_chirality`). -/
private theorem equalSpacing_nodup : equalSpacing.Nodup := by
  classical
  simp only [equalSpacing, Multiset.nodup_cons, Multiset.mem_cons, Multiset.notMem_zero,
    Multiset.nodup_zero, or_false, not_false_eq_true, and_true]
  constructor
  · rintro (h | h) <;> have hx := congrArg (fun p : P => p 0) h <;> norm_num at hx
  · intro h
    have hx := congrArg (fun p : P => p 0) h
    norm_num at hx

/-- **The start is not similar to the pattern.** A similarity with ratio `r` would send the three
pattern points to three robots of `unequalStart`; the pattern's pairwise distances `1, 1, 2`
would become `r, r, 2r`, and no assignment of the start points (pairwise distances `1, 2, 3`)
realises them (case split on the robots, then `linarith`). -/
private theorem unequalStart_not_similar : ¬ SimilarTo unequalStart equalSpacing := by
  rintro ⟨f, ⟨r, hr, hd⟩, hm⟩
  have hlookup (p : P) (hp : p ∈ equalSpacing) : ∃ i, unequalStart i = f p := by
    have hmem : f p ∈ strongSnapshot unequalStart := by
      rw [hm]
      exact Multiset.mem_map_of_mem f hp
    obtain ⟨i, _, hi⟩ := Multiset.mem_map.mp hmem
    exact ⟨i, hi⟩
  obtain ⟨i, hi⟩ := hlookup !₂[0, 0] (by simp [equalSpacing])
  obtain ⟨j, hj⟩ := hlookup !₂[1, 0] (by simp [equalSpacing])
  obtain ⟨k, hk⟩ := hlookup !₂[-1, 0] (by simp [equalSpacing])
  have hij := hd !₂[0, 0] !₂[1, 0]
  have hik := hd !₂[0, 0] !₂[-1, 0]
  have hjk := hd !₂[1, 0] !₂[-1, 0]
  rw [← hi, ← hj] at hij
  rw [← hi, ← hk] at hik
  rw [← hj, ← hk] at hjk
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [unequalStart, dist_planePoints] at hij hik hjk <;> linarith

/-- **Idle failure, generic form.** In a composed uniform pattern-formation model whose axes are
fault-free, keep no light, never halt, have a variable unit and are not bounded-ASYNC, whose
goal uses the event runs, whose team admits three robots and whose body accepts
`unequalStart`, the idle program is admitted on the instance (`unequalStart`, `equalSpacing`)
but does not solve it. Proof: the home run of the idle program is an admitted event run
(fair, home frames allowed by `homeFrame_mem`, no faults); the idle program never moves
(`idle_event_pos`), so the goal would make `unequalStart` similar to `equalSpacing`
(`patternFormationHolds_similar`), contradicting `unequalStart_not_similar`. -/
private theorem idle_admitted_failure (axes : PlaneAxes) (goal : PlaneGoal)
    (hfl : axes.faults = .none) (hkeep : axes.keepLight = false)
    (hhalt : axes.terminate = false) (hunit : axes.unit = .variable) (hfam : goal.family = .patternFormation)
    (hT : TeamOk goal.team 3) (hb : (bodyOf axes.body).holds unequalStart)
    (hev : ((partsOf axes goal).readings axes goal).events)
    (hka : axes.scheduler.boundedAsync = false := by rfl) :
    ∃ (alg : (composeT axes goal (partsOf axes goal) (memoryOf_access _)).Algo)
      (w : (composeT axes goal (partsOf axes goal) (memoryOf_access _)).World),
      (composeT axes goal (partsOf axes goal) (memoryOf_access _)).admits alg w ∧
        ¬ (composeT axes goal (partsOf axes goal) (memoryOf_access _)).Solves alg w := by
  let parts := partsOf axes goal
  let inst : PlaneInstance 3 := ⟨unequalStart, equalSpacing⟩
  have hwf : parts.WellFormed axes goal ⟨3, inst⟩ :=
    wellFormed_pf hfam inst hT hb rfl unequalStart_injective (fun _ => equalSpacing_nodup)
  let alg : (compose axes goal parts).Algo :=
    ⟨3, PlaneProgram.ofAlgo (idlePlaneAlgo axes 3), parts.admitsIdle axes goal (memoryOf_access _) 3 hT⟩
  let w : (compose axes goal parts).World := ⟨⟨3, inst⟩, hwf⟩
  let u := parts.uniformOf (memoryOf_access _) alg
  refine ⟨u, w, composeT_admits _ _ u w, ?_⟩
  show ¬ (compose axes goal parts).Solves
    (uniformRun axes goal (parts.readings axes goal) (parts.admitsIdle axes goal (memoryOf_access _))
      u () (3 : ℕ)) w
  rw [parts.uniformRun_ofProgram (memoryOf_access _) alg]
  rintro ⟨-, hs⟩
  let palg := idlePlaneAlgo axes 3
  let c₀ := PlaneInstance.initialConf axes palg rfl inst
  let e := homeExec axes palg c₀
  have hn := PlaneAlgo.noHalt_of_axes palg hhalt
  let r := e.toW (Assemble.PlaneEvents.planePaths_plain (PlaneAlgo.noKeep_of_axes palg hkeep))
  change (if (parts.readings axes goal).events then
    (parts.readings axes goal).ev.solves alg.1 alg.2.1 w.1 else _) at hs
  rw [ite_eq_left hev] at hs
  have hfr : parts.framesOkRun axes palg r.adv := by
    unfold Parts.framesOkRun
    rw [hunit]
    exact fun _ _ => homeFrame_mem axes.frames _
  let run : PlaneEventRun axes palg := r.run
  have h := hs rfl run _ (parts.eventAdmitted_wrun (by decide : 0 < 3) (faultsOf_none hfl) hn r rfl
    (fun _ t => ⟨t, le_rfl, trivial⟩) hfr (hev := SplitCheck.schedulerOf_eventRun hka))
  rw [show parts.goal = _ from goalOf_patternFormation hfam,
    show parts.faults = _ from faultsOf_none hfl] at h
  change patternFormationHolds goal.reading run.posAt equalSpacing at h
  obtain ⟨t, ht⟩ := patternFormationHolds_similar _ _ _ h
  have hpos : run.posAt t = unequalStart := by
    funext i
    rw [idle_event_pos axes run t i]
    rfl
  exact unequalStart_not_similar (hpos ▸ ht)

/-- **Idle failure, `model_randomized`**: some algorithm is admitted on some world and does not
solve it. `idle_admitted_failure` instantiated at `axes_randomized`, `goal_randomized`
(the team `any` admits three robots; the event branch holds by `rfl`). -/
theorem randomized_admitted_idle_failure :
    ∃ (alg : model_randomized.Algo) (w : model_randomized.World),
      model_randomized.admits alg w ∧ ¬ model_randomized.Solves alg w :=
  idle_admitted_failure axes_randomized goal_randomized rfl rfl rfl rfl rfl
    (by show 2 ≤ 3; omega) trivial ⟨rfl, rfl⟩

/-- **Idle failure, `model_randomized_chirality`**: some algorithm is admitted on some world and
does not solve it. `idle_admitted_failure` instantiated at `axes_randomized_chirality`,
`goal_randomized_chirality`. -/
theorem randomized_chirality_admitted_idle_failure :
    ∃ (alg : model_randomized_chirality.Algo) (w : model_randomized_chirality.World),
      model_randomized_chirality.admits alg w ∧ ¬ model_randomized_chirality.Solves alg w :=
  idle_admitted_failure axes_randomized_chirality goal_randomized_chirality rfl rfl rfl rfl rfl
    (by show 2 ≤ 3; omega) trivial ⟨rfl, rfl⟩

end MobilityMatters.Survey.PatternFormation.RandomizedSanity
