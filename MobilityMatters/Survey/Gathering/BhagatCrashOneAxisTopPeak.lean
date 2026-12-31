module

public import MobilityMatters.Survey.Gathering.BhagatCrashOneAxisTopMono
public import MobilityMatters.Survey.Gathering.BhagatCrashOneAxisTopPeakStep
public import MobilityMatters.Survey.Gathering.BhagatCrashOneAxisTopPeakCount

@[expose] public section

/-!
# `GatheringObstructed`: after finite time no robot computes a target above its snapshot

Hub task #1221 piece ([Bhagat2016Faulttolerant] §4.3, Observation 2, Lemmas 5-7, Theorem 3
p.60-61): in an event run whose every *Compute* follows the global rule `hrule` of `bhagatProg`,
only finitely many *Compute* events start a peak move (rule (c), the only rule whose target is
above every point of the snapshot). From some time `T₀` on, every computed target is at most as
high as some point of the snapshot it was computed from.
-/

namespace MobilityMatters.Survey.Gathering.BhagatCrashOneAxisTopPeak

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Plane
open MobilityMatters.Survey.Gathering.BhagatCrashOneAxisProgram

theorem peak_eventually_none {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg)
    (hrule : ∀ t i a cf, r.ev t = .compute i → (r.state t).phase i = .looked a cf →
      ∃ (b : Bool) (τ : ℝ), (r.state (t + 1)).phase i =
        .moving (stopPoint (r.posAt t i)
          (bdestB b (r.posAt t i) (Finset.univ.image fun j => ((cf j).1 : P))) τ 1)) :
    ∃ T₀ : ℕ, ∀ t ≥ T₀, ∀ i a cf, r.ev t = .compute i → (r.state t).phase i = .looked a cf →
      ∀ y : P, (r.state (t + 1)).phase i = .moving y → ∃ j, y 1 ≤ BhagatCrashOneAxisTopMono.tmPt (cf j).1 1 := by
  classical
  by_cases hk : Nonempty (Fin k)
  · obtain ⟨i₀⟩ := hk
    obtain ⟨H0, xL, xR, hb⟩ := BhagatCrashOneAxisTopPeakDefs.tri_exists r i₀
    have hT : ∀ t, BhagatCrashOneAxisTopMono.TmInv r t := by
      intro t
      induction t with
      | zero => exact BhagatCrashOneAxisTopMono.tm_base r
      | succ t ih => exact (BhagatCrashOneAxisTopMono.tm_step r hrule t ih).2
    have hI : ∀ t, BhagatCrashOneAxisTopPeakDefs.PkInv r H0 xL xR t := by
      intro t
      induction t with
      | zero => exact BhagatCrashOneAxisTopPeakDefs.pk_base r hb
      | succ t ih => exact BhagatCrashOneAxisTopPeakStep.pk_step r hrule hb.1 t ih (hT t)
    choose T hTi using fun i =>
      BhagatCrashOneAxisTopPeakCount.robot_peaks_finite r hrule hb hI hT i
    refine ⟨Finset.univ.sup T, ?_⟩
    intro t ht i a cf hev hl y hy
    have hi : T i ≤ Finset.univ.sup T := Finset.le_sup (Finset.mem_univ i)
    exact hTi i t (hi.trans ht) a cf hev hl y hy
  · exact ⟨0, fun t _ i => (hk ⟨i⟩).elim⟩

end MobilityMatters.Survey.Gathering.BhagatCrashOneAxisTopPeak
