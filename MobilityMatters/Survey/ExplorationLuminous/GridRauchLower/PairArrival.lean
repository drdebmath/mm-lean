module

public import MobilityMatters.Survey.ExplorationLuminous.GridRauchLower.PairMirror
public import MobilityMatters.Survey.ExplorationLuminous.GridRauchLower.PairInterior
public import MobilityMatters.Survey.ExplorationLuminous.GridRauchLower.ArrivalStart
public import MobilityMatters.Survey.ExplorationLuminous.GridRauchLower.ArrivalWall
public import MobilityMatters.Survey.ExplorationLuminous.GridRauchLower.ArrivalCorner

@[expose] public section

/-!
# Walls and corners: arrivals with a non-increasing potential (subtask of hub task 157)

[Rauch2021Chirality] Lemmas 3-7 and Theorem 1 (pp. 101-103), made rigorous for
`model_grid_fsync_perpetual`: the adversary's choice of side at a symmetric arrival on a wall
(Lemma 6) and the corner boxes (Lemma 7), packaged for the potential argument of `PairCore.lean`.
The tools: `CornerBoxes.lean` (good configurations, confinement, `good_sep`, `good_far`),
`PairMirror.lean` (mirror and translated runs), `PairInterior.lean` (interior gliders).

**How the proof goes.**  The arrivals are the configurations in the band (`InBand R`: near, a
robot within `R` of a wall) or in a corner box (`InCorner Cs`); the potential is `psiA` (read at
robot `0`) and `v y` is the diagonal node `(diagM Cb y, diagM Cb y)` (definitions in
`ArrivalDefs.lean`, subtask #161).  The constants are chosen in the order `R`, `Cs`, `Cb`, `N`, as
the maxima of the thresholds of the three subtasks: start (`arrivalStart`, #162: a near pair off the
band wins or reaches the band), wall step (`arrivalWallStep`, #163) and corner step
(`arrivalCornerStep`, #164), each giving `Good` or a segment `SegOK`.

| source | Lean name | status |
|---|---|---|
| [Rauch2021Chirality] Lemmas 3-7, pp. 101-103 | `pairArrivals` | PROVED (via `arrivalStart` #162, `arrivalWallStep` #163, `arrivalCornerStep` #164, definitions #161, all proved; standard axioms only) |
-/

namespace MobilityMatters.Survey.ExplorationLuminous.GridRauchLower

open MobilityMatters.Assemble.GridEgo
open MobilityMatters.Survey.ExplorationLuminous.Models

/-- The diagonal coordinate is at most `Cb + 5`. -/
theorem pairArr_diagM_le (Cb y : ℕ) : diagM Cb y ≤ Cb + 5 := by
  unfold diagM; split_ifs <;> omega

/-- **Arrivals at the walls with a non-increasing potential** ([Rauch2021Chirality] Lemmas 3-7,
pp. 101-103, made rigorous).  For every program of two robots there are a grid side `N ≥ 5`, a set
`Arr` of configurations (the *arrivals*), a potential `ψ` and nodes `v y` such that

* (start) from every configuration with the robots within distance `5` the adversary wins or
  reaches an arrival;
* (step) from every arrival the adversary wins, or plays a segment of positive length that ends in
  an arrival of potential not larger, during whose rounds `1, …, t` the node `v y` of the final
  potential `y` is empty.

`PairCore.lean` derives `pairCoreNear_proof` from this (`good_of_potential`). -/
theorem pairArrivals (alg : model_grid_fsync_perpetual.Algo) (h2 : alg.1.team = 2) :
    ∃ N, 5 ≤ N ∧ ∃ (Arr : Set (Cfg alg.1.program N N)) (ψ : Cfg alg.1.program N N → ℕ)
      (v : ℕ → Fin N × Fin N),
      (∀ c : Cfg alg.1.program N N,
        (∃ i j, i ≠ j ∧
          mNorm (gAx (pos alg.1.program N N c j) - gAx (pos alg.1.program N N c i)) ≤ 5) →
          Good alg.1.program N N c ∨ ∃ π t, polConf alg.1.program N N π c t ∈ Arr) ∧
      (∀ d ∈ Arr, Good alg.1.program N N d ∨
        ∃ π t, 0 < t ∧ polConf alg.1.program N N π d t ∈ Arr ∧
          ψ (polConf alg.1.program N N π d t) ≤ ψ d ∧
          ∀ s, 0 < s → s ≤ t → ∀ i,
            pos alg.1.program N N (polConf alg.1.program N N π d s) i ≠
              v (ψ (polConf alg.1.program N N π d t))) := by
  classical
  have hr : alg.1.program.robots = 2 := h2
  let i0 : Fin alg.1.program.robots := ⟨0, by omega⟩
  obtain ⟨Ra, hA⟩ := arrivalStart alg h2
  obtain ⟨Rb, hB⟩ := arrivalWallStep alg h2
  obtain ⟨Rc, hC⟩ := arrivalCornerStep alg h2
  set R := max Ra (max Rb Rc)
  obtain ⟨Na, hA⟩ := hA R (by omega)
  obtain ⟨Sb, hB⟩ := hB R (by omega)
  obtain ⟨Sc, hC⟩ := hC R (by omega)
  set Cs := max Sb Sc
  obtain ⟨Bb, hB⟩ := hB Cs (by omega)
  obtain ⟨Bc, hC⟩ := hC Cs (by omega)
  set Cb := max Bb Bc
  obtain ⟨Nb, hB⟩ := hB Cb (by omega)
  obtain ⟨Nc, hC⟩ := hC Cb (by omega)
  set N := max (max Na (max Nb Nc)) (Cb + 6)
  have hNm : ∀ y, diagM Cb y < N := fun y => by have := pairArr_diagM_le Cb y; omega
  refine ⟨N, by omega, {c | InBand alg.1.program N R c ∨ InCorner alg.1.program N Cs c},
    psiA alg.1.program N R Cs Cb i0, fun y => (⟨diagM Cb y, hNm y⟩, ⟨diagM Cb y, hNm y⟩), ?_, ?_⟩
  · intro c hc
    by_cases hb : InBand alg.1.program N R c
    · exact Or.inr ⟨fun _ _ _ => ⟨0, false⟩, 0, Or.inl hb⟩
    · rcases hA N (by omega) c hc hb with hg | ⟨π, t, ht⟩
      · exact Or.inl hg
      · exact Or.inr ⟨π, t, Or.inl ht⟩
  · intro d hd
    have hseg : Good alg.1.program N N d ∨ ∃ π t, SegOK alg.1.program N R Cs Cb i0 d π t := by
      by_cases hc : InCorner alg.1.program N Cs d
      · exact hC N (by omega) i0 d hc
      · exact hB N (by omega) i0 d (hd.resolve_right hc) hc
    rcases hseg with hg | ⟨π, t, ht0, hin, hψ, hav⟩
    · exact Or.inl hg
    · refine Or.inr ⟨π, t, ht0, hin, hψ, fun s hs hst i heq => hav s hs hst i ?_⟩
      rw [heq]
      exact ⟨rfl, rfl⟩

end MobilityMatters.Survey.ExplorationLuminous.GridRauchLower
