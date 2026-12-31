module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Knownchoices
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Activeindexcover
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Activeindexperiod
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Activeindexne
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Activeindexschedule
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Activationview
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Saferuninvariant
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Safesuccessor
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Selectframesafe
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Saferunfails

@[expose] public section

/-!
# The shared safe round-robin adversary of the `TAQOutRStayW{Far,In,Out}` branches

Task #6494. The three branches `HypercubeUPath3EndOutHighCOutTAQOutRStayWFar`, `...WIn` and
`...WOut` ([Cicerone2025Gathering] Corollary 1 p.8) ran the same adversary, each with its own copy
of the frame selection `selectFrame`, the activation order `activeIndex`, the run `safeRun`, the
execution `safeExecution` and the failure lemma `safeRunFails`.  They live here once.  The
predicate `SafeOrder` and the words `Word`, `oneFlip`, `twoFlips` are those of
`Shared.Safesuccessor`.

| Source | Lean name | Status |
| --- | --- | --- |
| helper (no survey claim) | `Shared.Tqoutrstaysafe.safeRunFails` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Tqoutrstaysafe

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs
open MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06
open MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Knownchoices hiding knownChoices
open MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Safesuccessor (Word oneFlip twoFlips SafeOrder)

/-- Thin application of the shared `Shared.Safesuccessor.safeSuccessor` (the definitions unfold to its statement). -/
theorem safeSuccessor {d : ℕ} {u : HRule} {m : Option (Fin d)}
    (hc : FrameChoices u m) {p q r : Word d} (hs : SafeOrder m p q r) :
    ∃ π, SafeOrder m q r (nextWord u p q r π) :=
  Shared.Safesuccessor.safeSuccessor hc hs

/-- Choose a frame for the current triple `p, q, r` under the frame choices `hc`: when `SafeOrder m p q r` holds, pick a frame supplied by `safeSuccessor`; otherwise use the identity permutation `1`. -/
noncomputable def selectFrame {d : ℕ} {u : HRule} {m : Option (Fin d)}
    (hc : FrameChoices u m) (p q r : Word d) : Equiv.Perm (Fin d) := by
  classical
  exact if hs : SafeOrder m p q r then Classical.choose (safeSuccessor hc hs) else 1

/-- The frame chosen by `selectFrame` preserves safety: after the active robot moves with that frame, the shifted triple is again a `SafeOrder` for `m`. -/
theorem selectFrameSafe {d : ℕ} {u : HRule} {m : Option (Fin d)}
    (hc : FrameChoices u m) {p q r : Word d} (hs : SafeOrder m p q r) :
    SafeOrder m q r (nextWord u p q r (selectFrame hc p q r)) := by
  exact Shared.Selectframesafe.selectFrameSafe_of_choose (SafeOrder m)
    (fun p q r π => nextWord u p q r π) (selectFrame hc)
    (fun _ _ _ hs => safeSuccessor hc hs)
    (fun _ _ _ hs => by unfold selectFrame; simp [hs]) hs

/-- The index of the robot activated at time `t` in the round-robin order over three robots, namely `t % 3` as an element of `Fin 3`. -/
def activeIndex (t : ℕ) : Fin 3 := ⟨t % 3, Nat.mod_lt _ (by decide)⟩

/-- Advancing by one or two steps changes the active robot. -/
theorem activeIndexNe (t n : ℕ) (hn : n = 1 ∨ n = 2) :
    activeIndex (t + n) ≠ activeIndex t :=
  Shared.Activeindexne.activeIndexNe_of_val activeIndex (fun _ => rfl) t n hn

/-- The activation schedule has period three. -/
theorem activeIndexPeriod (t : ℕ) : activeIndex (t + 3) = activeIndex t :=
  Shared.Activeindexperiod.activeIndexPeriod_of_val activeIndex (fun _ => rfl) t

/-- Every robot is one of the three robots activated at times `t`, `t + 1`, `t + 2`. -/
theorem activeIndexCover (t : ℕ) (j : Fin 3) :
    j = activeIndex t ∨ j = activeIndex (t + 1) ∨ j = activeIndex (t + 2) :=
  Shared.Activeindexcover.activeIndexCover_of_ne activeIndex t
    (activeIndexNe t 1 (Or.inl rfl)) (activeIndexNe t 2 (Or.inr rfl))
    (activeIndexNe (t + 1) 1 (Or.inl rfl)) j

/-- The schedule of the adversary; now `Shared.Activeindexschedule.activeIndexSchedule_of_val`. -/
theorem activeIndexSchedule :
    Models.axes_hypercube_rr.scheduler.allows Models.axes_hypercube_rr.order
      (fun t => ({activeIndex t} : Set (Fin 3))) :=
  Shared.Activeindexschedule.activeIndexSchedule_of_val activeIndex (fun _ => rfl)

/-- The view in activation order; now `Shared.Activationview.activationView_of_cover`. -/
theorem activationView {d : ℕ} (c : Fin 3 → Word d) (t : ℕ)
    (π : Equiv.Perm (Fin d)) :
    hview .none c (c (activeIndex t)) π =
      hview .none ![c (activeIndex t), c (activeIndex (t + 1)), c (activeIndex (t + 2))]
        (c (activeIndex t)) π :=
  Shared.Activationview.activationView_of_cover activeIndex c t π (activeIndexCover t)

/-- The run of the adversary: at time `t` the robot `activeIndex t` moves with the selected frame. -/
noncomputable def safeRun {d : ℕ} {u : HRule} {m : Option (Fin d)}
    (hc : FrameChoices u m) (st : Fin 3 → Word d) : ℕ → Fin 3 → Word d
  | 0 => st
  | t + 1 =>
    let c := safeRun hc st t
    let p := c (activeIndex t)
    let q := c (activeIndex (t + 1))
    let r := c (activeIndex (t + 2))
    Function.update c (activeIndex t) (nextWord u p q r (selectFrame hc p q r))

/-- The run keeps `SafeOrder` on the three consecutive positions in activation order. -/
theorem safeRunInvariant {d : ℕ} {u : HRule} {m : Option (Fin d)}
    (hc : FrameChoices u m) (st : Fin 3 → Word d) (hinit : SafeOrder m (st 0) (st 1) (st 2))
    (t : ℕ) :
    SafeOrder m (safeRun hc st t (activeIndex t)) (safeRun hc st t (activeIndex (t + 1)))
      (safeRun hc st t (activeIndex (t + 2))) := by
  exact Shared.Saferuninvariant.safeRunInvariant_of_step (SafeOrder m)
    (fun p q r => nextWord u p q r (selectFrame hc p q r)) activeIndex
    (fun t => activeIndexNe t 1 (Or.inl rfl)) (fun t => activeIndexNe t 2 (Or.inr rfl))
    activeIndexPeriod (fun _ _ _ hs => selectFrameSafe hc hs) (safeRun hc st)
    (fun _ => rfl) hinit t

/-- The round-robin execution of the rule `u` on the three robots that follows `safeRun`. -/
noncomputable def safeExecution {d : ℕ} {u : HRule} {m : Option (Fin d)}
    (hd : 1 ≤ d) (hc : FrameChoices u m) (st : Fin 3 → Word d) :
    HExecution Models.axes_hypercube_rr ⟨d, hd, 3, by decide, st⟩ u where
  pos := safeRun hc st
  active t := {activeIndex t}
  frame t _ := selectFrame hc (safeRun hc st t (activeIndex t))
    (safeRun hc st t (activeIndex (t + 1))) (safeRun hc st t (activeIndex (t + 2)))
  start := rfl
  step_active t j hj := by
    have hj' : j = activeIndex t := hj
    subst j
    rw [safeRun, Function.update_self]
    change _ = hdest _ _ (u.move d (hview .none _ _ _))
    unfold nextWord
    rw [activationView]
  step_idle t j hj := by
    have hj' : j ≠ activeIndex t := hj
    rw [safeRun, Function.update_of_ne hj']
  sched := activeIndexSchedule

/-- A safe initial triple never gathers: the rule `u` does not solve the three-robot instance. -/
theorem safeRunFails {d : ℕ} {u : HRule} {m : Option (Fin d)}
    (hd : 1 ≤ d) (hc : FrameChoices u m) (st : Fin 3 → Word d)
    (hinit : SafeOrder m (st 0) (st 1) (st 2)) :
    ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, 3, by decide, st⟩ := by
  exact Shared.Saferunfails.safeRunFails_of_invariant hd st (safeExecution hd hc st)
    activeIndex (fun p q r hs => hs.1) (fun t => safeRunInvariant hc st hinit t)

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Tqoutrstaysafe
