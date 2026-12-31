module

public import MobilityMatters.Survey.Gathering.Bridge
public import MobilityMatters.Survey.Gathering.OneColourErasure
public import MobilityMatters.Survey.Gathering.SignedFrames
public import MobilityMatters.Survey.Gathering.Models.LightsSsync

@[expose] public section

/-!
# A one-colour SSYNC adversary with common chirality

This file transports the no-multiplicity SSYNC adversary to the actual full-light,
one-colour model.  The frames used by the adversary are signed scalar frames, which
have positive determinant and hence obey the chirality restriction.

The source execution is the `NoMultiplicity.exec` execution from
`Variants/Gathering/NoMultiplicity`; `OneColourErasure.liftExecution` then turns
it into an execution of the actual light algorithm without changing positions.

| Source | Lean theorem | Status |
|---|---|---|
| Prencipe2007Impossibility, Theorem 2, via `NoMultiplicity` | `counterexample` | PROVED: actual one-colour execution |
| Generated full-light SSYNC model | `not_solves` | PROVED: any injective admitted instance |

These execution and instance theorems do not establish global nonvacuity or
complete the survey colour-complexity obligation.
-/

namespace MobilityMatters.Survey.Gathering.OneColourAdversary

open Classical
open MobilityMatters
open MobilityMatters.Assemble.Plane
open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Plane
open MobilityMatters.Schedule
open MobilityMatters.Survey.Gathering
open MobilityMatters.Survey.Gathering.Bridge
open MobilityMatters.Survey.Gathering.Models
open MobilityMatters.Survey.Gathering.OneColourErasure
open MobilityMatters.Variants.Gathering

/-- Copy the erased program into the bridge's oblivious axes.  Frame restrictions
constrain executions, and do not alter the plane engine or the program. -/
noncomputable def sourceAlgo {k : ℕ} (alg : PlaneAlgo axes_lights_ssync k)
    (hc : alg.c = 1) : PlaneAlgo (axesI .anonymous) k where
  c := 1
  init := ()
  initLight := ()
  compute := (eraseAlgo axes_lights_ssync alg rfl rfl hc).compute

/-- For every injective initial configuration, the SSYNC adversary has an
actual execution of the one-colour light algorithm which never gathers.  Its
signed frames preserve common chirality at every round. -/
theorem counterexample {m : ℕ} (alg : PlaneAlgo axes_lights_ssync (m + 2))
    (hc : alg.c = 1) (inst : PlaneInstance (m + 2))
    (hinj : Function.Injective inst.start) :
    ∃ e : Execution (alg.system axes_lights_ssync) (alg.algorithm axes_lights_ssync),
      e.conf 0 = inst.initialConf axes_lights_ssync alg rfl ∧
      SSExec e ∧
      axes_lights_ssync.unit.withUnit
        (Common.FramesAllowed Common.Plane.Similarity
            Assumptions.Model.Frames.Chirality.meaning.group
          .selfInconsistent (m + 2) (fun t i => Frame.similarity ((e.toRun.adv t).frames i)))
        (fun t i => ((e.toRun.adv t).frames i).scale) ∧
      ¬ Gathers (fun t i => (e.conf t i).1.1) := by
  have : NeZero (m + 2) := ⟨by omega⟩
  let src := sourceAlgo alg hc
  let a := valg src
  let c0 : NoMultiplicity.Config (m + 2) := fun i => ofP (inst.start i)
  have hc0 : ∀ i, toP (c0 i) = inst.start i := fun _ => toP_ofP _
  have hinj' : Function.Injective c0 := fun i j h =>
    hinj (by rw [← hc0 i, ← hc0 j, h])
  have hsg : ∀ i, NoMultiplicity.sg m i * NoMultiplicity.sg m i = 1 := by
    intro i
    unfold NoMultiplicity.sg
    split_ifs <;> norm_num
  let sch : ℕ → Finset (Fin (m + 2)) := fun t =>
    NoMultiplicity.act a m t (NoMultiplicity.exec a m c0 t)
  have hfair : NoMultiplicity.Fair sch := NoMultiplicity.fair_exec (alg := a) c0 hinj'
  let ex : Execution (src.system (axesI .anonymous)) (src.algorithm (axesI .anonymous)) :=
    { conf := fun t => posEx src (NoMultiplicity.run a (NoMultiplicity.sg m) sch c0 t)
      sched := fun t => (↑(sch t) : Set (Fin (m + 2)))
      adv := fun t => advNM (NoMultiplicity.sg m) hsg
        (NoMultiplicity.run a (NoMultiplicity.sg m) sch c0 t)
      step_eq := fun t => by rw [NoMultiplicity.run, step_NM] }
  have hss : SSExec ex := by
    refine ⟨fun t => ?_, fun i t => ?_⟩
    · obtain ⟨i, hi⟩ := hfair.nonempty t
      exact ⟨i, Finset.mem_coe.2 hi⟩
    · obtain ⟨t', ht', hi⟩ := hfair.infinitely i t
      exact ⟨t', ht', Finset.mem_coe.2 hi⟩
  have hfr : (axesI .anonymous).unit.withUnit
      (Common.FramesAllowed Common.Plane.Similarity Assumptions.Model.Frames.Chirality.meaning.group
        .selfInconsistent (m + 2) (fun t i => Frame.similarity ((ex.toRun.adv t).frames i)))
      (fun t i => ((ex.toRun.adv t).frames i).scale) := by
    intro t i
    exact advNM_chirality_frame m (NoMultiplicity.sg m) hsg _ i
  have hbad : ¬ Gathers (fun t i => (ex.conf t i).1.1) := by
    rintro ⟨T, p, hp⟩
    have hg : NoMultiplicity.Gathered
        (NoMultiplicity.run a (NoMultiplicity.sg m) sch c0 T) := by
      intro i j
      exact toP_injective ((hp T le_rfl i).trans (hp T le_rfl j).symm)
    rw [NoMultiplicity.run_eq_exec] at hg
    exact NoMultiplicity.notGathered (alg := a) c0 hinj' T hg
  let erased := eraseAlgo axes_lights_ssync alg rfl rfl hc
  let ee : Execution (erased.system (eraseAxes axes_lights_ssync))
      (erased.algorithm (eraseAxes axes_lights_ssync)) := ex
  let e := liftExecution axes_lights_ssync alg rfl rfl hc ee
  refine ⟨e, ?_, liftExecution_ssync axes_lights_ssync alg rfl rfl hc ee hss,
    hfr, lift_non_gathering axes_lights_ssync alg rfl rfl hc ee hbad⟩
  apply liftExecution_initial axes_lights_ssync alg rfl rfl hc ee rfl inst
  funext i
  change ((toP (c0 i), ()), ()) = ((inst.start (Fin.cast rfl.symm i), ()), ())
  rw [hc0]
  rfl

/-- No admissible one-colour program solves an injective instance of the
actual full-light SSYNC model, with the model's common chirality and no faults.
The satisfiability of the full model and the survey complexity wrapper are
separate obligations. -/
theorem not_solves {m : ℕ} (alg : PlaneAlgo axes_lights_ssync (m + 2))
    (hc : alg.c = 1) (hadm : parts_lights_ssync.AlgoAdmissible axes_lights_ssync
        goal_lights_ssync alg)
    (inst : PlaneInstance (m + 2))
    (hwf : parts_lights_ssync.WellFormed axes_lights_ssync goal_lights_ssync ⟨m + 2, inst⟩)
    (hinj : Function.Injective inst.start) :
    ¬ (Compose.compose axes_lights_ssync goal_lights_ssync parts_lights_ssync).Solves
      ⟨m + 2, PlaneProgram.ofAlgo alg, (Compose.Parts.admissible_ofAlgo _ _ hadm.1
          hadm.2.1 hadm.2.2)⟩
      ⟨⟨m + 2, inst⟩, hwf⟩ := by
  rintro ⟨-, hs⟩
  obtain ⟨e, h0, hss, hfr, hbad⟩ := counterexample alg hc inst hinj
  have hres := hs rfl e.toRun h0 hss hfr
    ((Compose.Parts.none_holdsRun parts_lights_ssync e.toRun rfl).2 e.noFaults)
  exact hbad ((Compose.Parts.gathering_goalRun_none parts_lights_ssync (g := goal_lights_ssync)
      e.toRun _ rfl rfl).1 hres)


end MobilityMatters.Survey.Gathering.OneColourAdversary
