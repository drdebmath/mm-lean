module

public import MobilityMatters.Survey.Gathering.TwoColourAwareNative
public import MobilityMatters.Variants.Gathering.TwoColourAwareConvergence
public import MobilityMatters.Assemble.Plane.Compose
public import MobilityMatters.Assemble.Plane.ComposeFacts

@[expose] public section

/-!
Migration: concrete model and assumption readings below use the composed parts.
Their public statements are definitionally equal to the former concrete legacy readings.
Existing proof statuses are unchanged.

# The local-aware two-colour program solves the survey's model from onLDS starts

Source: Terai2023Gathering, Algorithm 1 and Lemmas 9--14 (PDF pp. 15--20), under
**local awareness**.  The native program `awarePlaneAlgorithm n` (two full
lights, every robot initialised A, the rule table of Algorithm 1 read on the
full colour supports) solves Gathering in the survey's model
`(Compose.compose axes_lights_ssync goal_lights_ssync parts_lights_ssync)` (SSYNC, fair, non-rigid moves with `δ = 1`, frames of
common chirality, team three-plus) on every instance whose start is onLDS,
that is, whose positions lie on one segment.

What is **not** claimed: the survey's row (`obligation_Terai2023Gathering_lights_ssync_0`,
"two colours suffice from every start") needs the Lemma 8 reduction
(ElectOneLDS with non-rigid moves) from arbitrary starts, which is not
formalised; and the paper's own local-unaware reading of Algorithm 1 is
refuted (`TwoColourCounterexampleModel.lean`).

| Source item | Lean declaration | Status |
|---|---|---|
| fair SSYNC native executions from an invariant configuration gather | `native_gathers` | PROVED |
| Algorithm 1 as an algorithm of the model | `awareAlgorithm` | DEFINED |
| onLDS input promise | `OnSegment` | DEFINED |
| Algorithm 1 under local awareness solves every onLDS instance (Lemmas 9--14) | `algorithm_solves` | PROVED |
| Theorem 5 from arbitrary starts (Lemma 8) | none | NOT STATED |
-/

namespace MobilityMatters.Survey.Gathering.TwoColourAwareSolves

open Classical MobilityMatters MobilityMatters.Common MobilityMatters.Plane
open MobilityMatters.Schedule MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.Gathering.Models
open MobilityMatters.Survey.Gathering.TwoColourAwareNative
open MobilityMatters.Variants.Gathering.TwoColourProgram

variable {n : ℕ}

/-- Every fair SSYNC execution of the native local-aware program from a
configuration satisfying the invariant gathers all robots at one point. -/
theorem native_gathers [NeZero n]
    (e : Execution ((awarePlaneAlgorithm n).system axes_lights_ssync)
      ((awarePlaneAlgorithm n).algorithm axes_lights_ssync))
    (hss : SSExec e) (h0 : Inv (fun i => (e.conf 0 i).1)) :
    ∃ T g, ∀ t ≥ T, ∀ i, (e.conf t i).1.1 = g := by
  apply aware_gathers hss.2 one_pos (fun t i => (e.conf t i).1) (fun t => (e.adv t).travel) _ h0
  intro t
  have hs := native_isAwareStep (e.sched t) (e.adv t) (e.conf t)
  rw [← e.step_eq t] at hs
  exact hs

/-- Algorithm 1 under local awareness as an algorithm of the model. -/
noncomputable def awareAlgorithm (n : ℕ) (hn : 3 ≤ n) : (Compose.compose axes_lights_ssync goal_lights_ssync parts_lights_ssync).Algo :=
  ⟨n, PlaneProgram.ofAlgo (awarePlaneAlgorithm n),
    Compose.Parts.admissible_ofAlgo parts_lights_ssync _ (awarePlaneAlgorithm_admissible n hn).1
      (awarePlaneAlgorithm_admissible n hn).2.1 (awarePlaneAlgorithm_admissible n hn).2.2⟩

/-- The input promise of Algorithm 1: the start is onLDS, that is, all the
positions lie on one segment. -/
def OnSegment {m : ℕ} (start : Fin m → P) : Prop := ∃ p q : P, ∀ i, start i ∈ segment ℝ p q

/-- **Algorithm 1 of Terai2023Gathering under local awareness solves Gathering**
in the survey's model `(Compose.compose axes_lights_ssync goal_lights_ssync parts_lights_ssync)` on every instance of its team whose
start is onLDS: arbitrary frames of common chirality, fair SSYNC activations,
non-rigid moves with `δ = 1`. -/
theorem algorithm_solves (hn : 3 ≤ n) (w : (Compose.compose axes_lights_ssync goal_lights_ssync parts_lights_ssync).World) (hw : w.1.1 = n)
    (hstart : OnSegment w.1.2.start) : (Compose.compose axes_lights_ssync goal_lights_ssync parts_lights_ssync).Solves (awareAlgorithm n hn) w := by
  refine ⟨hw.symm, ?_⟩
  intro h e he0 hs _hf hfl
  have hnf : NoFaults e := (Compose.Parts.none_holdsRun parts_lights_ssync e rfl).1 hfl
  have hn0 : (awareAlgorithm n hn).1 ≠ 0 := by
    show n ≠ 0
    omega
  have : NeZero (awareAlgorithm n hn).1 := ⟨hn0⟩
  obtain ⟨p, q, hpq⟩ := hstart
  have h0 : Inv (fun i => ((e.toExecution hnf).conf 0 i).1) := by
    refine inv_of_allA_segment (fun i => ?_) (p := p) (q := q) (fun i => ?_)
    · show ((e.conf 0 i).1).2 = A
      rw [he0]
      rfl
    · show ((e.conf 0 i).1).1 ∈ segment ℝ p q
      rw [he0]
      exact hpq _
  exact native_gathers (e.toExecution hnf) hs h0

end MobilityMatters.Survey.Gathering.TwoColourAwareSolves
