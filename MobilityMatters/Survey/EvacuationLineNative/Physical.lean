module

public import MobilityMatters.Assemble.Search.ComposeFacts
public import MobilityMatters.Survey.EvacuationLineNative.Plan

@[expose] public section

namespace MobilityMatters.Survey.EvacuationLine.Native

open MobilityMatters.Assemble.Search
open MobilityMatters.Assemble.Search.Compose
open MobilityMatters.Assemble.Search.Assumptions
open MobilityMatters.Search

/-!
Stated over the parts of the composed engine (`Compose.Parts`) since task 90 (16 Nov 2026):
`native_admissible` takes the meanings of the domain, speeds and faults in place of the values of
an axes record, plus the common start and the coin-free condition, which the reference engine
fixed.  The reference statement, for every axes record, is checked equivalent to it at the parts of
the axes in `Assemble/Search/RestateCheckCleanup.lean`.
-/

/-- Scalar physicality and native communication suffice for admissibility on
all well-formed line instances, independently of any claimed ratio or goal. -/
theorem native_admissible {k : ℕ}
    (γ : ℝ → Fin k → ℝ → ℝ) (ratio : ℝ) (P : Parts)
    (hline : P.domain = Family.Domain.Line.meaning)
    (hspeeds : P.speeds = Model.Speeds.Equal.meaning)
    (hfaults : P.faults = Model.Faults.None.meaning)
    (hrobots : P.robots.ok k)
    (scalarOrigin : ∀ x i, γ x i 0 = 0)
    (scalarEqualSpeeds : ∀ x, EqualSpeeds (γ x))
    (nativeCommOk : ∀ w w', WellFormed P w → WellFormed P w' →
      Compose.CommOk P (nativePlan γ ratio) w w')
    (hstart : P.goal.startOk = Goal.commonStart)
    (hcoins : P.algorithm.AdmitsCoinFree) :
    Admissible P (nativePlan γ ratio) := by
  refine ⟨hrobots, ?_, ?_, ?_, nativeCommOk, ?_,
    hcoins _ (fun _ _ _ _ _ => rfl), ?_⟩
  · intro w hw
    rw [hstart]
    intro r i
    have hd : Family.Domain.Line.meaning.ok w := hline ▸ hw.2.2.1
    rw [hd.2.2.2.1]
    change (!₂[γ (w.hidden 0) i 0, 0] : EuclideanSpace ℝ (Fin 2)) = 0
    have he := congrArg (fun x : ℝ => (!₂[x, 0] : EuclideanSpace ℝ (Fin 2)))
      (scalarOrigin (w.hidden 0) i)
    exact he.trans (by apply PiLp.ext; intro j; fin_cases j <;> rfl)
  · intro w _
    rw [hspeeds]
    change EqualSpeeds (fun i t =>
      (!₂[γ (w.hidden 0) i t, 0] : EuclideanSpace ℝ (Fin 2)))
    intro i s t hs hst
    rw [dist_line]
    simpa only [Real.dist_eq] using scalarEqualSpeeds (w.hidden 0) i s t hs hst
  · intro w hw r i t _
    have hd : Family.Domain.Line.meaning.ok w := hline ▸ hw.2.2.1
    rw [hd.2.2.1]
    change (!₂[γ (w.hidden 0) i t, 0] : EuclideanSpace ℝ (Fin 2)) 1 = 0
    rfl
  · intro w _
    rw [hfaults]
    change NoFaults (fun i t =>
      (!₂[γ (w.hidden 0) i t, 0] : EuclideanSpace ℝ (Fin 2)))
      w.hidden ((nativePlan γ ratio).reports w)
    intro i
    exact reports_reliable
      (γ := fun i t => (!₂[γ (w.hidden 0) i t, 0] : EuclideanSpace ℝ (Fin 2)))
      (fun _ _ => rfl) i
  · rw [hspeeds]
    intro _ i
    rfl

/-- Wireless causality of the scalar paths transfers to the native plan whenever
both actual hidden points lie on the horizontal axis. Coins are ignored. -/
theorem native_wireless_comm {k : ℕ}
    (γ : ℝ → Fin k → ℝ → ℝ) (ratio : ℝ)
    (hcausal : MobilityMatters.Specs.Causal γ)
    (w w' : SearchInstance)
    (hh : w.hidden 1 = 0) (hh' : w'.hidden 1 = 0) :
    CommOk .wireless (nativePlan γ ratio) w w' := by
  classical
  intro _ r i s hdiff
  have scalarDiff : γ (w.hidden 0) i s ≠ γ (w'.hidden 0) i s := by
    intro heq
    apply hdiff
    change (!₂[γ (w.hidden 0) i s, 0] : EuclideanSpace ℝ (Fin 2)) =
      !₂[γ (w'.hidden 0) i s, 0]
    rw [heq]
  have reached : MobilityMatters.Specs.Reached (γ (w.hidden 0)) (w.hidden 0) s ∨
      MobilityMatters.Specs.Reached (γ (w'.hidden 0)) (w'.hidden 0) s := by
    by_contra h
    have hn := not_or.mp h
    exact scalarDiff (hcausal (w.hidden 0) (w'.hidden 0) s hn.1 hn.2 i s le_rfl)
  rcases reached with hfirst | hsecond
  · obtain ⟨j, t, ht0, hts, hpos⟩ := hfirst
    have nativeFound : Found (nativePlan γ ratio) w j s := by
      refine ⟨t, ht0, hts, ?_⟩
      change (!₂[γ (w.hidden 0) j t, 0] : EuclideanSpace ℝ (Fin 2)) = w.hidden
      calc
        _ = !₂[w.hidden 0, 0] := by rw [hpos]
        _ = w.hidden := (hidden_eq_linePoint hh).symm
    exact ⟨j, s, ht0.trans hts, le_rfl, Or.inl ⟨le_rfl, nativeFound⟩⟩
  · obtain ⟨j, t, ht0, hts, hpos⟩ := hsecond
    have nativeFound : Found (nativePlan γ ratio) w' j s := by
      refine ⟨t, ht0, hts, ?_⟩
      change (!₂[γ (w'.hidden 0) j t, 0] : EuclideanSpace ℝ (Fin 2)) = w'.hidden
      calc
        _ = !₂[w'.hidden 0, 0] := by rw [hpos]
        _ = w'.hidden := (hidden_eq_linePoint hh').symm
    exact ⟨j, s, ht0.trans hts, le_rfl, Or.inr ⟨le_rfl, nativeFound⟩⟩

end MobilityMatters.Survey.EvacuationLine.Native
