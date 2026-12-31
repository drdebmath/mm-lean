module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseCautious
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseRadial
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseCoRadial
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseCentralExit
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseRadialHandOff
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseHalfShort
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseHalfExit

@[expose] public section

/-!
# Uniform circle formation in ASYNC: the Central and Half-disk phases end frozen (Lemma 5.3.6)

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.3.6 pp. 61-63.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.6 pp. 61-63 | `central_or_half_freezes` | PROVED |
| p. 61, Central to time `t1` | `central_exit` (hub #1295) | PROVED (imported) |
| pp. 61, 63, radial hand-off outside Half-disk | `radial_handoff_freezes` (hub #1296) | PROVED (imported) |
| p. 62, collinear with a short principal ray | `half_disk_short_ray_rays` (hub #1297, #4855) | PROVED (imported) |
| pp. 62-63, Half-disk from `t2` | `half_disk_freezes` (hub #1298) | PROVED (imported) |

Proof: a Regular or Pre-regular start is its own frozen time. A Central start reaches the first
non-Central time `t1` with every robot frozen or on a radial `EarlyRadial` leg (`central_exit`);
a frozen non-Central start is such a time. From there: Half-disk in `HalfCaseA` goes through
`half_disk_short_ray`, Half-disk otherwise through `half_disk_freezes`, and a non-Half-disk
hand-off through `radial_handoff_freezes`.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

/-- Lemma 5.3.6. A frozen Central or Half-disk configuration (`n > 4`) reaches a frozen Regular,
Pre-regular, Valid or Invalid configuration. The paper concludes Valid or Invalid, by procedures
Central and Half-disk and then Lemmas 5.3.5 and 5.3.4; Regular and Pre-regular are included
because those branches also discharge `early_phases_freeze`. -/
theorem central_or_half_freezes {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} (hR : RulesOk W Fs n) (hC : CritOk W Fs Cr n) {target : View .none → P}
    (hT : GenSpec target W Fs Cr) (r : PlaneEventRun axes_async (localAlgo n target))
    (hI : ∀ t, Function.Injective (r.posAt t)) (hF : r.Fair) {t0 : ℕ} (hz : FrozenAt r t0)
    (hch : IsCentral (cfgAt r t0) ∨ IsHalfDisk (cfgAt r t0)) :
    ∃ t, t0 ≤ t ∧ FrozenAt r t ∧
      (IsRegular (cfgAt r t) ∨ IsPreRegular (cfgAt r t) ∨
        IsValid (cfgAt r t) ∨ IsInvalid (cfgAt r t)) := by
  -- the class of the start is not needed: every branch is handled from the frozen start
  have hch0 : IsCentral (cfgAt r t0) ∨ IsHalfDisk (cfgAt r t0) := hch
  clear hch0 hch
  by_cases hrp : IsRegular (cfgAt r t0) ∨ IsPreRegular (cfgAt r t0)
  · rcases hrp with h | h
    · exact ⟨t0, le_rfl, hz, Or.inl h⟩
    · exact ⟨t0, le_rfl, hz, Or.inr (Or.inl h)⟩
  rw [not_or] at hrp
  -- from a radial hand-off at a non-Central time, finish by the Half-disk analysis or the hand-off
  have finish : ∀ t1, t0 ≤ t1 → ¬ IsCentral (cfgAt r t1) →
      (∀ i, pcPend r t1 i = r.posAt t1 i ∨
        (EarlyRadial (cfgAt r t1) (r.posAt t1 i) (pcPend r t1 i) ∧
          SameRay ℝ (pcPend r t1 i - center (cfgAt r t1))
            (r.posAt t1 i - center (cfgAt r t1)))) →
      ∃ t, t0 ≤ t ∧ FrozenAt r t ∧
        (IsRegular (cfgAt r t) ∨ IsPreRegular (cfgAt r t) ∨
          IsValid (cfgAt r t) ∨ IsInvalid (cfgAt r t)) := by
    intro t1 h01 hc1 htraj
    by_cases hh : IsHalfDisk (cfgAt r t1)
    · by_cases hA : ∃ v, IsPrincipalDir (cfgAt r t1) v ∧ HalfCaseA (cfgAt r t1) v
      · rcases half_disk_short_ray_rays hn hR hC hT r hI hF hc1 hA htraj with
          ⟨t, ht, hzt, hcl⟩ | ⟨t2, ht2, hc2, hh2, hA2, htraj2, hturn2, -⟩
        · exact ⟨t, h01.trans ht, hzt, hcl⟩
        · obtain ⟨t, ht, hzt, hcl⟩ :=
            half_disk_freezes hn hR hC hT r hI hF hc2 hh2 hA2 htraj2 hturn2
          exact ⟨t, h01.trans (ht2.trans ht), hzt, hcl⟩
      · obtain ⟨t, ht, hzt, hcl⟩ := half_disk_freezes hn hR hC hT r hI hF hc1 hh hA
          (fun i => (htraj i).imp_right And.left)
          (fun i _ _ hi _ => Or.inl (((htraj i).resolve_left hi).2))
        exact ⟨t, h01.trans ht, hzt, hcl⟩
    · obtain ⟨t, ht, hzt, hcl⟩ := radial_handoff_freezes hn hR hC hT r hI hF hc1 hh htraj
      exact ⟨t, h01.trans ht, hzt, hcl⟩
  by_cases hc : IsCentral (cfgAt r t0)
  · obtain ⟨t1, h01, hc1, htraj⟩ := central_exit hn hT r hI hF hz hc hrp.1 hrp.2
    exact finish t1 h01 hc1 htraj
  · exact finish t0 le_rfl hc fun i => Or.inl ((pc_frozen_iff r t0).mp hz i)


end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
