module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseHalfShortDepart
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseHalfShortHandoffFirst
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseHalfShortHandoffDisk
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseHalfShortHandoffOffline
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseHalfShortHandoffHalfDisk
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseHalfShortHandoffNoHalfCaseA
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseHalfShortHandoffSector
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseHalfShortHandoffRadial

@[expose] public section

/-!
# The first noncollinear Look after the two-robot turn

| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini2017Uniform, Lemma 5.3.6, pp. 61–62 | `halfShort_handoff` | PROVED (assembled from the seven helper lemmas of subtasks 1837–1843) |

The theorem is assembled from the helper lemmas `halfShort_handoff_first` (departure and the first effective
Look, with the position invariant), `halfShort_handoff_disk` (the disk does not move), `halfShort_handoff_offline`
(the mover is off the line), `halfShort_handoff_halfdisk` (`¬ IsCentral`, `IsHalfDisk`),
`halfShort_handoff_not_halfcaseA` (case A is excluded), `halfShort_handoff_sameSector` (the mover and the nominal
turn point share an open main sector) and `halfShort_handoff_radial` (frozen or `EarlyRadial` for every robot).
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

theorem halfShort_handoff {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} {target : View .none → P} (hT : GenSpec target W Fs Cr)
    (r : PlaneEventRun axes_async (localAlgo n target))
    (hI : ∀ t, Function.Injective (r.posAt t)) (hF : r.Fair)
    {t : ℕ} {v : P} {i : Fin n} {q : P} (hturn : HalfShortTurn r t v 2 i q) :
    ∃ u, t < u ∧
      (∀ s, t ≤ s → s < u → r.posAt s = r.posAt t) ∧
      ∃ t2, u ≤ t2 ∧
        (∃ j, r.ev t2 = .look j ∧ (r.state t2).phase j = .idle) ∧
        (∀ s, u ≤ s → s < t2 → ¬ ∃ j, r.ev s = .look j ∧ (r.state s).phase j = .idle) ∧
        ¬ IsCentral (cfgAt r t2) ∧ IsHalfDisk (cfgAt r t2) ∧
        (¬ ∃ w, IsPrincipalDir (cfgAt r t2) w ∧ HalfCaseA (cfgAt r t2) w) ∧
        ∀ j, pcPend r t2 j = r.posAt t2 j ∨
          EarlyRadial (cfgAt r t2) (r.posAt t2 j) (pcPend r t2 j) := by

  obtain ⟨u, hu, hfreeze, t2, hut, hlook, hmin, hpos, hpend, hpendi, hseg, hne, hcfg⟩ :=
    halfShort_handoff_first hn hT r hI hF hturn
  obtain ⟨hcenter, hradius⟩ := halfShort_handoff_disk r t2 hturn hpos hseg hne hcfg
  have hoff := halfShort_handoff_offline r t2 hturn hseg hne
  obtain ⟨hnc, hhd⟩ := halfShort_handoff_halfdisk r t2 hturn hcfg hcenter hradius hoff
  have hnA := halfShort_handoff_not_halfcaseA r t2 hturn hseg hne hcfg hcenter hradius hoff
  have hsame := halfShort_handoff_sameSector r t2 hturn hseg hne hcfg hoff
  have hrad := halfShort_handoff_radial r t2 hturn hpend hpendi hseg hne hcfg hcenter hradius hoff hsame
  exact ⟨u, hu, hfreeze, t2, hut, hlook, hmin, hnc, hhd, hnA, hrad⟩

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
