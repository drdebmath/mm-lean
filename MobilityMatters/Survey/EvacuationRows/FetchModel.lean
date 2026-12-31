module

public import MobilityMatters.Assemble.Search.Fetch.Model
public import MobilityMatters.Formalization.Claims.Evacuation.FetchTwoWireless
public import MobilityMatters.Formalization.Claims.Evacuation.FetchTwoF2f

@[expose] public section

/-!
# Search-and-fetch with two robots: the models and the rows as the source states them

The generated models of `fetch-two-wireless` and `fetch-two-f2f` have one hidden point, so the
treasure is the exit.  The accepted engine `Assemble/Search/Fetch` (hub task #91) has the source's
problem: a treasure and an exit at two unknown points of the unit circle whose arc distance
`α ∈ [0, π]` is known; two robots start at the centre with speed `1`; the first robot at the
treasure picks it up, and must bring it to the exit.  This file puts the two variants' assumptions
on that engine and states Theorems 2.1 and 3.1 of [Georgiou2019SearchFetch] over it, one claim for
each value of the known arc distance.

| source | Lean name | status |
|---|---|---|
| [Georgiou2019SearchFetch] §1.1, pp. 2–3, 2-TE_w and 2-TE_f2f | `wirelessModel`, `f2fModel` | DEFINED |
| the assumptions of the two variants | `wirelessModel_assumptions`, `f2fModel_assumptions` | PROVED |
| some algorithm solves every placement at a given `α`; an admissible one solves none | `solver_exists`, `failing_exists` | PROVED |
| Theorem 2.1, p. 6 (row `fetch_two_wireless_0`), for `α ∈ [0, A]` | `WirelessRowUpTo A` | DEFINED; see `FetchRows.lean` |
| Theorem 3.1, p. 11 (row `fetch_two_f2f_0`), for `α ∈ [0, A]` | `F2fRowUpTo A` | DEFINED; see `FetchF2f.lean` |

Theorem 2.1 is `WirelessRowUpTo Real.pi`; `FetchRows.lean` refutes it and proves
`WirelessRowUpTo (2 * Real.pi / 3)`. Theorem 3.1 is `F2fRowUpTo Real.pi`, proved in
`FetchF2f.lean`.
-/

namespace MobilityMatters.Survey.EvacuationRows.Fetch

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search (Communication)
open MobilityMatters.Assemble.Search.Fetch

/-- The problem 2-TE_w: search-and-fetch with two wireless robots (§1.1, p. 2). -/
noncomputable def wirelessModel : Model :=
  fetchModel Claims.evacuation.assumptions_fetch_two_wireless .wireless

/-- The problem 2-TE_f2f: search-and-fetch with two face-to-face robots (§1.1, p. 3). -/
noncomputable def f2fModel : Model :=
  fetchModel Claims.evacuation.assumptions_fetch_two_f2f .f2f

/-- `wirelessModel` carries the recorded assumptions of `fetch-two-wireless`. -/
theorem wirelessModel_assumptions :
    wirelessModel.assumptions = Claims.evacuation.assumptions_fetch_two_wireless := rfl

/-- `f2fModel` carries the recorded assumptions of `fetch-two-f2f`. -/
theorem f2fModel_assumptions :
    f2fModel.assumptions = Claims.evacuation.assumptions_fetch_two_f2f := rfl

/-- Theorem 2.1 (p. 6) for the arc distances `α ∈ [0, A]`: for each of them some wireless
algorithm brings the treasure to the exit by time `1 + π - α + 4 sin (α / 2)`, wherever the two
points are. The source claims it for `A = π`. -/
def WirelessRowUpTo (A : ℝ) : Prop :=
  ∀ α : ℝ, 0 ≤ α → α ≤ A →
    RClaimAt wirelessModel Bound.finite Bound.finite Bound.finite
      (fun w => fetchArc w = α) (fun _ => 1 + Real.pi - α + 4 * Real.sin (α / 2))

/-- Theorem 3.1 (p. 11) for the arc distances `α ∈ [0, A]`: for each of them some face-to-face
algorithm brings the treasure to the exit by time `1 + π - α / 2 + 3 sin (α / 2)`. The source
claims it for `A = π`. -/
def F2fRowUpTo (A : ℝ) : Prop :=
  ∀ α : ℝ, 0 ≤ α → α ≤ A →
    RClaimAt f2fModel Bound.finite Bound.finite Bound.finite
      (fun w => fetchArc w = α) (fun _ => 1 + Real.pi - α / 2 + 3 * Real.sin (α / 2))

/-- **A solver exists** at every arc distance, in both communication models: two laps. -/
theorem solver_exists (asm : Assumptions) (c : Communication) {α : ℝ} (h0 : 0 ≤ α)
    (h1 : α ≤ Real.pi) :
    ∃ A : (fetchModel asm c).Algo, ∀ w : (fetchModel asm c).World,
      fetchArc w = α → (fetchModel asm c).Solves A w := by
  obtain ⟨A, -, h⟩ := slice_solvable asm c α h0 h1
  exact ⟨A, h⟩

/-- **An admissible algorithm that solves no placement**, for any deadline: both robots stay at
the centre. -/
theorem failing_exists (asm : Assumptions) (c : Communication) (d : ℝ) :
    ∃ A : (fetchModel asm c).Algo, (∀ α, A.1.T α = d) ∧
      ∀ w : (fetchModel asm c).World, ¬ (fetchModel asm c).Solves A w := by
  refine ⟨⟨⟨fun _ _ _ => 0, fun _ => d⟩, ⟨fun _ _ _ => rfl, ?_, ?_, ?_⟩⟩, fun _ => rfl,
    fun w h => idle_fails w d h⟩
  · intro w _ i s t _ _
    simp
  · intro w _ i t _
    simp
  · intro w w' _ _ _ i s _ hne
    exact absurd rfl hne

end MobilityMatters.Survey.EvacuationRows.Fetch
