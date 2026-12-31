module

public import MobilityMatters.Techniques.Trajectories.Hits

@[expose] public section

/-!
# The first discovery of a point by a team of unit-speed robots

Shared proof of the `firstHit_spec` lemmas of `SquareBoundarySplit` and `TriangleBoundarySplit`
([Czyzowicz2015Wireless] strategies): for a team of `k` unit-speed trajectories, if some robot
reaches `e` at a time `≥ 0`, the infimum of the hit times is attained by one robot and lies
below every hit time.

| source | Lean name | status |
|---|---|---|
| shared helper of the two boundary strategies | `team_firstHit_spec` | PROVED |
-/

namespace MobilityMatters.Survey.EvacuationRows.Shared

open MobilityMatters.Search
open MobilityMatters.Survey.EvacuationDisk.WirelessLower (hit_spec)

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- **The first discovery of `e` by a team of unit-speed trajectories** is a discovery by one
robot and is at most every hit time. -/
theorem team_firstHit_spec {k : ℕ} {base : Fin k → ℝ → E} (hsp : ∀ i, SpeedBounded 1 (base i))
    {e : E} (hne : {t : ℝ | 0 ≤ t ∧ ∃ i, base i t = e}.Nonempty) :
    (∃ j, base j (sInf {t : ℝ | 0 ≤ t ∧ ∃ i, base i t = e}) = e) ∧
      ∀ t ∈ {t : ℝ | 0 ≤ t ∧ ∃ i, base i t = e}, sInf {t : ℝ | 0 ≤ t ∧ ∃ i, base i t = e} ≤ t := by
  classical
  choose! a ha0 hax hamin using
    fun i (h : ∃ t, 0 ≤ t ∧ base i t = e) => hit_spec (hsp i) h
  obtain ⟨t₀, ht₀, j₀, hj₀⟩ := hne
  let A := Finset.univ.filter (fun i : Fin k => ∃ t, 0 ≤ t ∧ base i t = e)
  have hA : A.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t₀, ht₀, hj₀⟩⟩
  obtain ⟨i₀, hi₀A, hi₀min⟩ := A.exists_min_image a hA
  have hi₀ : ∃ t, 0 ≤ t ∧ base i₀ t = e := (Finset.mem_filter.mp hi₀A).2
  have hleast : IsLeast {t : ℝ | 0 ≤ t ∧ ∃ i, base i t = e} (a i₀) := by
    refine ⟨⟨ha0 i₀ hi₀, i₀, hax i₀ hi₀⟩, ?_⟩
    rintro t ⟨ht0, i, hi⟩
    have hiA : i ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, t, ht0, hi⟩
    exact (hi₀min i hiA).trans (hamin i ⟨t, ht0, hi⟩ t ht0 hi)
  have hF := hleast.csInf_eq
  refine ⟨⟨i₀, ?_⟩, fun t ht => ?_⟩
  · rw [hF]; exact hax i₀ hi₀
  · rw [hF]; exact hleast.2 ht

end MobilityMatters.Survey.EvacuationRows.Shared
