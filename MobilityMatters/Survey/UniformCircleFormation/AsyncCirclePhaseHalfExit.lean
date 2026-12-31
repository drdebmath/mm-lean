module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseCautious
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseRadial
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseHalfFill
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseHalfTurn
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseHalfLeave
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseHalfSingle
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseHalfShortRays

@[expose] public section

/-!
# Uniform circle formation in ASYNC: the general Half-disk phase ends frozen (Lemma 5.3.6, pp. 62-63)

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.3.6 pp. 61-63. Subtask of hub #1230.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.6 pp. 62-63, times t2-t4 | `half_disk_freezes` | PROVED from the three pieces below (PENDING while they are stubs) |
| p. 62, t2 to t3: case B fills the principal rays | `half_fill_rays` (hub #1650) | STATED ONLY (stub) |
| pp. 62-63, t3 to t4: lateral moves leave Half-disk | `half_lateral_exit` (hub #1651) | STATED ONLY (stub) |
| p. 63, from t4: Lemma 5.3.5 or 5.3.4 | `half_exit_freezes` (hub #1652) | STATED ONLY (stub) |
| p. 62, a principal ray with one robot | `half_fill_single` (new piece, 18 Dec) | STATED ONLY (stub) |
| pp. 61-62, case A ends with two robots per ray | `half_disk_short_ray_rays` (new piece, 18 Dec) | STATED ONLY (stub) |

Proof (coordinator restub of 18 Dec 2026, after the #1650 finding that case B can re-enter case A).
From a time with two robots on every principal ray (`RaysTwo`): `half_fill_rays` gives a final
freeze, an exit time `t4` (`HalfExitAt`) or a filled time `t3` (`HalfFilledAt`); from `t3`,
`half_lateral_exit` gives a final freeze or an exit time; from an exit time, `half_exit_freezes`
finishes. If some ray holds one robot at `t2`, `half_fill_single` gives a final freeze, an exit time,
a time with `RaysTwo`, or a case-A time; from a case-A time `half_disk_short_ray_rays` gives a final
freeze or a time with `RaysTwo`. Case A is re-entered at most once, so no termination measure is
needed.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

/-- Lemma 5.3.6 from time `t2` (pp. 62-63): Half-disk, not Central, not `HalfCaseA`, every robot
frozen or on an `EarlyRadial` leg. Procedure Half-disk fills the principal rays inside `SED/3`
(case B), then a lateral move leaves Half-disk; at the first Look that does not see Half-disk
(`t4`) Lemmas 5.3.5 / 5.3.4 finish. -/
theorem half_disk_freezes {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} (hR : RulesOk W Fs n) (hC : CritOk W Fs Cr n) {target : View .none → P}
    (hT : GenSpec target W Fs Cr) (r : PlaneEventRun axes_async (localAlgo n target))
    (hI : ∀ t, Function.Injective (r.posAt t)) (hF : r.Fair) {t2 : ℕ}
    (hc : ¬ IsCentral (cfgAt r t2)) (hh : IsHalfDisk (cfgAt r t2))
    (hA : ¬ ∃ v, IsPrincipalDir (cfgAt r t2) v ∧ HalfCaseA (cfgAt r t2) v)
    (htraj : ∀ i, pcPend r t2 i = r.posAt t2 i ∨
      EarlyRadial (cfgAt r t2) (r.posAt t2 i) (pcPend r t2 i))
    (hturn : OneTurn r t2) :
    ∃ t, t2 ≤ t ∧ FrozenAt r t ∧
      (IsRegular (cfgAt r t) ∨ IsPreRegular (cfgAt r t) ∨
        IsValid (cfgAt r t) ∨ IsInvalid (cfgAt r t)) := by
  have exit : ∀ t4, t2 ≤ t4 → HalfExitAt r t4 → ∃ t, t2 ≤ t ∧ FrozenAt r t ∧
      (IsRegular (cfgAt r t) ∨ IsPreRegular (cfgAt r t) ∨
        IsValid (cfgAt r t) ∨ IsInvalid (cfgAt r t)) := by
    intro t4 h24 hx
    obtain ⟨t, ht, hz, hcl⟩ := half_exit_freezes hn hR hC hT r hI hF hx
    exact ⟨t, h24.trans ht, hz, hcl⟩
  have main : ∀ s, t2 ≤ s → ¬ IsCentral (cfgAt r s) → IsHalfDisk (cfgAt r s) →
      (¬ ∃ v, IsPrincipalDir (cfgAt r s) v ∧ HalfCaseA (cfgAt r s) v) →
      (∀ i, pcPend r s i = r.posAt s i ∨ EarlyRadial (cfgAt r s) (r.posAt s i) (pcPend r s i)) →
      OneTurn r s → RaysTwo (cfgAt r s) → ∃ t, t2 ≤ t ∧ FrozenAt r t ∧
        (IsRegular (cfgAt r t) ∨ IsPreRegular (cfgAt r t) ∨
          IsValid (cfgAt r t) ∨ IsInvalid (cfgAt r t)) := by
    intro s h2s hc' hh' hA' htraj' hturn' hray'
    rcases half_fill_rays hn hR hC hT r hI hF hc' hh' hA' htraj' hturn' hray' with
      ⟨t, ht, hz, hcl⟩ | ⟨t4, h24, hx⟩ | ⟨t3, h23, hfill⟩
    · exact ⟨t, h2s.trans ht, hz, hcl⟩
    · exact exit t4 (h2s.trans h24) hx
    · rcases half_lateral_exit hn hR hC hT r hI hF hfill with ⟨t, ht, hz, hcl⟩ | ⟨t4, h34, hx⟩
      · exact ⟨t, h2s.trans (h23.trans ht), hz, hcl⟩
      · exact exit t4 (h2s.trans (h23.trans h34)) hx
  by_cases hray : RaysTwo (cfgAt r t2)
  · exact main t2 le_rfl hc hh hA htraj hturn hray
  rcases half_fill_single hn hR hC hT r hI hF hc hh hA htraj hturn hray with
    hfin | ⟨t4, h24, hx⟩ | ⟨s, h2s, hc', hh', hA', htraj', hturn', hray'⟩ |
      ⟨t1, h21, hc1, hA1, htraj1⟩
  · exact hfin
  · exact exit t4 h24 hx
  · exact main s h2s hc' hh' hA' htraj' hturn' hray'
  · rcases half_disk_short_ray_rays hn hR hC hT r hI hF hc1 hA1 htraj1 with
      ⟨t, ht, hz, hcl⟩ | ⟨s, h1s, hc', hh', hA', htraj', hturn', hray'⟩
    · exact ⟨t, h21.trans ht, hz, hcl⟩
    · exact main s (h21.trans h1s) hc' hh' hA' htraj' hturn' hray'

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
