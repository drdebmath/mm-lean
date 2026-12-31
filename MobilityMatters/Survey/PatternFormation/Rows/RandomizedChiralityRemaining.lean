module

public import MobilityMatters.Survey.PatternFormation.Rows.RandomizedChirality.Phases

@[expose] public section

/-!
# Pattern formation, `randomized-chirality`: [Yamauchi2014Randomized] Thm 5 (hub task #931)

Source: [Yamauchi2014Randomized] Theorem 5 (§4 p.151): "Algorithm `ψ_PF` forms any target pattern
from any initial configuration with probability 1", for `n ≥ 5` robots at distinct positions
(p.138), a target set of `n` points (p.141), ASYNC, non-rigid, common chirality and strict
progress (p.140).  `ψ_PF` composes the randomised symmetry breaking `ψ_SB` (§3) with `ψ_CWM` of
[Fujinaga2015Pattern] at a static terminal configuration of `ψ_SB` (pp.149–151).
Dispute kept: the proof of [Fujinaga2015Pattern] is disputed by [Cicerone2019Asynchronous] (p.1,
§1.1; hub task #308); by the coordinator's ruling of 8 Dec 2026 the deterministic phase follows
the route of [Cicerone2019Asynchronous] (gated on #1712/#1732).

The hand-written `ProbabilisticRows.yamauchi_thm5_statement` puts `∃ A` before `∀ F` with no `F`
in the view (defect found by #930); `yamauchi_thm5_repaired` below is the coordinator's repaired
shape (the program receives the pattern, uniform in `F`), to be replaced by the coordinator-owed
repair of `ProbabilisticRows.lean`.

## Table (source → Lean name → status)

| source | Lean | status |
|---|---|---|
| Yamauchi2014 Thm 5 (`obligation_Yamauchi2014Randomized_randomized_chirality_0`), repaired shape | `yamauchi_thm5_repaired` | STATED ONLY |
| Yamauchi2014, zero colours (`obligation_optimal_colours_randomized_chirality`) | `yamauchi_zero_colours_repaired` | STATED ONLY (same statement: a curve program has no light) |
| composition of the two phases (pp.149–151) | `comb_solves` | PROVED from `restart_settled` (piece, pending) |
| Thm 5 from the two phase lemmas | `yamauchi_thm5_repaired_of_phases` | PROVED (assembly; the phase lemmas `SBPhase`, `DetPhase` are NOT FORMALISED yet: `ψ_SB` and the deterministic phase are gated pieces) |
-/

namespace MobilityMatters.Survey.PatternFormation.RandomizedChiralityRemaining

open MeasureTheory
open MobilityMatters.Common
open MobilityMatters.Plane
open MobilityMatters.Specs
open MobilityMatters.Assemble.Plane.AsyncCoinRuns
open MobilityMatters.Assemble.Plane.CoinRuns (Coin CoinOutcome coinLaw ProbOne)
open MobilityMatters.Survey.PatternFormation.ProbabilisticRows
open MobilityMatters.Survey.PatternFormation.RandomizedChiralityPhases

/-- **[Yamauchi2014Randomized] Thm 5, repaired shape** (STATED ONLY): a program that receives the
pattern forms, with probability one, every set pattern `F` of `n ≥ 5` points from every start of
`n` distinct positions, against every adaptive adversary in Yamauchi's class. -/
def yamauchi_thm5_repaired : Prop :=
  ∃ A : Multiset P → CurveProgram .none, ∀ (F : Multiset P) (k : ℕ) (s : Config k) (δ : ℝ),
    StartY k s F → ∀ adv : CAdv k, AdmYamauchi k (A F) s δ adv →
      ProbOne (coinLaw k) (fun ω => GoalDirect (posRun (A F) adv s ω) F)

/-- **Zero colours** (`optimal_colours_randomized_chirality`): the same statement. -/
def yamauchi_zero_colours_repaired : Prop := yamauchi_thm5_repaired

/-- **Composition of the phases** (pp.149–151). -/
theorem comb_solves (Δ : Dispatch) (B : CurveProgram .none) (D : Multiset P → CurveProgram .none)
    (hB : SBPhase Δ B) (hD : DetPhase Δ D) (F : Multiset P) (k : ℕ) (s : Config k) (δ : ℝ)
    (hS : StartY k s F) (adv : CAdv k) (hadv : AdmYamauchi k (comb Δ B D F) s δ adv) :
    ProbOne (coinLaw k) (fun ω => GoalDirect (posRun (comb Δ B D F) adv s ω) F) := by
  have hagreeB : ∀ v τ, ¬ Δ.onView F v → comb Δ B D F v τ = B v τ := fun v τ h => by
    simp [comb, h]
  have hagreeD : ∀ v τ, Δ.onView F v → comb Δ B D F v τ = D F v τ := fun v τ h => by
    simp [comb, h]
  obtain ⟨S, hSm, h1, hG⟩ := hB F k s δ hS _ hagreeB adv hadv
  refine ⟨S, hSm, h1, fun ω hω => ?_⟩
  obtain ⟨T, hset, hon⟩ := hG ω hω
  obtain ⟨adv', ω', m, hadm, hpos⟩ := restart_settled hadv ω T hset
  obtain ⟨T₀, hT₀⟩ := hD F k _ δ hS.1 hS.2.2.1 hS.2.2.2 hon _ hagreeD adv' hadm ω'
  refine ⟨T + T₀, fun t ht => ?_⟩
  have h := hT₀ (m + (t - T)) (by omega)
  rw [hpos, show T + (t - T) = t by omega] at h
  exact h

/-- **Thm 5 from the two phase lemmas** (assembly). -/
theorem yamauchi_thm5_repaired_of_phases (Δ : Dispatch) (B : CurveProgram .none)
    (D : Multiset P → CurveProgram .none) (hB : SBPhase Δ B) (hD : DetPhase Δ D) :
    yamauchi_thm5_repaired :=
  ⟨comb Δ B D, fun F k s δ hS adv hadv => comb_solves Δ B D hB hD F k s δ hS adv hadv⟩

theorem yamauchi_zero_colours_repaired_of_phases (Δ : Dispatch) (B : CurveProgram .none)
    (D : Multiset P → CurveProgram .none) (hB : SBPhase Δ B) (hD : DetPhase Δ D) :
    yamauchi_zero_colours_repaired :=
  yamauchi_thm5_repaired_of_phases Δ B D hB hD

end MobilityMatters.Survey.PatternFormation.RandomizedChiralityRemaining
