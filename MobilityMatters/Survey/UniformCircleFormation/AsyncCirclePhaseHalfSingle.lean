module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseHalfDefs
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseHalfSingleInv
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseHalfSingleArrive

@[expose] public section

/-!
# Uniform circle formation in ASYNC: a principal ray with a single robot (Lemma 5.3.6, p. 62)

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.3.6 pp. 61-62, and procedure Half-disk
(p. 36). Subtask of hub #1298 (coordinator restub of 18 Dec 2026, after the #1650 finding).

At `t2` some principal ray holds one robot only, its robot `e` on `SEC` (a principal ray always
holds the robot of `SEC` at its end), so it meets `SED/3` in no robot and procedure Half-disk runs
case B for it: the robot of smallest angular distance from `e`, closest to the centre, moves to the
point of the ray on `SEC/3` (p. 62: "s does not become co-radial until it actually reaches the
ray"; if both rays hold one robot, a second robot `s'` fills the other ray and they wait for each
other). When the movers have arrived, either the swarm is not collinear and every principal ray
holds two robots (`RaysTwo`), or the swarm is collinear with a ray of two robots, which is
procedure Half-disk's case A again (the five-robot run of #1650, 30 Nov). Case A then runs through
`half_disk_short_ray_rays`, which ends with `RaysTwo`: the loop runs at most once.

The run from `t2` (`hfs_run`) follows the invariant `HfsInv` of
`AsyncCirclePhaseHalfSingleInv.lean` (start `hfs_inv_start`, one event `hfs_inv_step`) and the fair
arrival `hfs_inv_arrive` of `AsyncCirclePhaseHalfSingleArrive.lean`; the helpers of this file were
moved there.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.6 p. 62, a principal ray with one robot | `half_fill_single` | PROVED (from `hfs_run`) |
| Lemma 5.3.6 p. 62, the run until the case-B movers arrive | `hfs_run` | PROVED (from `hfs_inv_start`, `hfs_inv_step`, `hfs_inv_arrive`, all proved) |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

/-- The run from `t2` (p. 62): the case-B movers walk to the points of their rays on `SEC/3`;
just after the last of them arrives, the swarm is not Central, Half-disk, every robot is frozen
or on an `EarlyRadial` leg, at most one leg turns, and every principal ray holds two robots. -/
theorem hfs_run {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} (_hR : RulesOk W Fs n) (_hC : CritOk W Fs Cr n) {target : View .none → P}
    (hT : GenSpec target W Fs Cr) (r : PlaneEventRun axes_async (localAlgo n target))
    (hI : ∀ t, Function.Injective (r.posAt t)) (hF : r.Fair) {t2 : ℕ}
    (hc : ¬ IsCentral (cfgAt r t2)) (hh : IsHalfDisk (cfgAt r t2))
    (hA : ¬ ∃ v, IsPrincipalDir (cfgAt r t2) v ∧ HalfCaseA (cfgAt r t2) v)
    (htraj : ∀ i, pcPend r t2 i = r.posAt t2 i ∨
      EarlyRadial (cfgAt r t2) (r.posAt t2 i) (pcPend r t2 i))
    (hturn : OneTurn r t2) (hone : ¬ RaysTwo (cfgAt r t2)) :
    ∃ T, t2 ≤ T ∧ ¬ IsCentral (cfgAt r T) ∧ IsHalfDisk (cfgAt r T) ∧
      (∀ i, pcPend r T i = r.posAt T i ∨
        EarlyRadial (cfgAt r T) (r.posAt T i) (pcPend r T i)) ∧
      OneTurn r T ∧ RaysTwo (cfgAt r T) := by
  obtain ⟨c, u, R, h0⟩ := hfs_inv_start hn r hI hc hh hA htraj hturn hone
  by_cases hex : ∃ T, t2 ≤ T ∧ HfsGoal r T
  · obtain ⟨T, hT2, g⟩ := hex
    exact ⟨T, hT2, g⟩
  · have hall : ∀ j, HfsInv r t2 c u R (t2 + j) := by
      intro j
      induction j with
      | zero => simpa using h0
      | succ j ih => exact hfs_inv_step hn hT r hI ih (fun g => hex ⟨t2 + j, Nat.le_add_right t2 j, g⟩)
    exact absurd (hfs_inv_arrive hn hT r hI hF (fun k hk => by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
      exact hall j)) hex

/-- Lemma 5.3.6 from `t2` when some principal ray holds a single robot (p. 62): the run freezes in
a final class, leaves Half-disk at a hand-off time `t4`, reaches a time `t2'` with the hypotheses
of `t2` and two robots on every principal ray, or reaches a frozen-or-radial case-A time `t1`
(the hypotheses of `half_disk_short_ray`). -/
theorem half_fill_single {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} (hR : RulesOk W Fs n) (hC : CritOk W Fs Cr n) {target : View .none → P}
    (hT : GenSpec target W Fs Cr) (r : PlaneEventRun axes_async (localAlgo n target))
    (hI : ∀ t, Function.Injective (r.posAt t)) (hF : r.Fair) {t2 : ℕ}
    (hc : ¬ IsCentral (cfgAt r t2)) (hh : IsHalfDisk (cfgAt r t2))
    (hA : ¬ ∃ v, IsPrincipalDir (cfgAt r t2) v ∧ HalfCaseA (cfgAt r t2) v)
    (htraj : ∀ i, pcPend r t2 i = r.posAt t2 i ∨
      EarlyRadial (cfgAt r t2) (r.posAt t2 i) (pcPend r t2 i))
    (hturn : OneTurn r t2) (hone : ¬ RaysTwo (cfgAt r t2)) :
    (∃ t, t2 ≤ t ∧ FrozenAt r t ∧
      (IsRegular (cfgAt r t) ∨ IsPreRegular (cfgAt r t) ∨
        IsValid (cfgAt r t) ∨ IsInvalid (cfgAt r t))) ∨
    (∃ t4, t2 ≤ t4 ∧ HalfExitAt r t4) ∨
    (∃ t2', t2 ≤ t2' ∧ ¬ IsCentral (cfgAt r t2') ∧ IsHalfDisk (cfgAt r t2') ∧
      (¬ ∃ v, IsPrincipalDir (cfgAt r t2') v ∧ HalfCaseA (cfgAt r t2') v) ∧
      (∀ i, pcPend r t2' i = r.posAt t2' i ∨
        EarlyRadial (cfgAt r t2') (r.posAt t2' i) (pcPend r t2' i)) ∧
      OneTurn r t2' ∧ RaysTwo (cfgAt r t2')) ∨
    ∃ t1, t2 ≤ t1 ∧ ¬ IsCentral (cfgAt r t1) ∧
      (∃ v, IsPrincipalDir (cfgAt r t1) v ∧ HalfCaseA (cfgAt r t1) v) ∧
      ∀ i, pcPend r t1 i = r.posAt t1 i ∨
        (EarlyRadial (cfgAt r t1) (r.posAt t1 i) (pcPend r t1 i) ∧
          SameRay ℝ (pcPend r t1 i - center (cfgAt r t1)) (r.posAt t1 i - center (cfgAt r t1))) := by
  obtain ⟨T, hT2, hcT, hhT, hlegT, hturnT, hraysT⟩ :=
    hfs_run hn hR hC hT r hI hF hc hh hA htraj hturn hone
  by_cases hAT : ∃ v, IsPrincipalDir (cfgAt r T) v ∧ HalfCaseA (cfgAt r T) v
  · refine Or.inr (Or.inr (Or.inr ⟨T, hT2, hcT, hAT, fun i => Or.inl ?_⟩))
    obtain ⟨v, hv, hAv⟩ := hAT
    rcases hlegT i with h | h
    · exact h
    · exact absurd h (hfs_caseA_frozen hv hAv hraysT (rif_mem r T i) hcT)
  · exact Or.inr (Or.inr (Or.inl ⟨T, hT2, hcT, hhT, hAT, hlegT, hturnT, hraysT⟩))

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
