module

public import MobilityMatters.Survey.LinearSearch.EmergingModels

@[expose] public section

/-!
# Admissibility of the slices of a strategy for an emerging target

The rows of `line-two-emerging` and `line-three-emerging` ([Georgiou2026Emerging], Theorems 3 and 9) use a
plan for each emergence time, and other motions only on instances that are not well formed.  The
admissibility of the slices is the same argument for both teams; it is proved here once (hub task #6783).

| Source | Lean name | Status |
|---|---|---|
| none (a step of the model, shared by the two rows) | `slice_admissible_of_eq` | PROVED |

The theorem is no survey row.  The team is the parameter `R`: the parts of the two variants differ only in it.
-/

namespace MobilityMatters.Survey.LinearSearch.Shared.SliceAdmissibleCommon

open MobilityMatters.Search
open MobilityMatters.Assemble.Search
open MobilityMatters.Survey.LinearSearch.EmergingModels

open Classical in
/-- **A slice is admissible if it moves as an admissible plan.**  Let `alg` be admissible for wireless
robots on the line, for a team `R`.  If the motions `m tau` ignore the coins and are those of `alg` on every
well-formed instance, then `alg` with the motions `m tau` is admissible.  A robot reports the target when it
is there for some emergence time `s`. -/
theorem slice_admissible_of_eq {R : Assumptions.Family.Robots.Meaning} {alg : SearchStrategy}
    (h : Compose.Admissible { parts_line_two_emerging with robots := R } alg)
    (m : ℝ → SearchInstance → (Fin alg.k → ℝ) → Fin alg.k → ℝ → EuclideanSpace ℝ (Fin 2))
    (tau : ℝ) (hc : ∀ w r r' i t, m tau w r i t = m tau w r' i t)
    (hg : ∀ w, Compose.WellFormed { parts_line_two_emerging with robots := R } w →
      m tau w = alg.γ w) :
    Compose.Admissible { parts_line_two_emerging with robots := R }
      { alg with
        γ := m tau
        reports := fun w i t =>
          if ∃ s : ℝ, m s w alg.coins i t = w.hidden then some w.hidden else none } := by
  obtain ⟨h1, h2, h3, h4, h5, -, -, h8⟩ := h
  refine ⟨h1, fun w hw r i => (congrFun (congrFun (congrFun (hg w hw) r) i) 0).trans (h2 w hw r i),
    fun w hw => ?_, fun w hw => ?_, fun w w' hw hw' hs r i s hne => ?_,
    fun w _ i => ⟨fun t hp => ite_eq_left ⟨tau, hp⟩, fun t y hy => ?_⟩,
    fun _ => hc, h8⟩
  · show EqualSpeeds (m tau w alg.coins)
    rw [hg w hw]
    exact h3 w hw
  · show ∀ r i t, 0 ≤ t → m tau w r i t ∈ w.domain
    rw [hg w hw]
    exact h4 w hw
  · have hne' : m tau w r i s ≠ m tau w' r i s := hne
    rw [hg w hw, hg w' hw'] at hne'
    obtain ⟨j, u, h0, hus, hn⟩ := h5 w w' hw hw' hs r i s hne'
    refine ⟨j, u, h0, hus, hn.imp ?_ ?_⟩ <;> rintro ⟨hl, t, ha, hb, hv⟩
    · exact ⟨hl, t, ha, hb, (congrFun (congrFun (congrFun (hg w hw) _) j) t).trans hv⟩
    · exact ⟨hl, t, ha, hb, (congrFun (congrFun (congrFun (hg w' hw') _) j) t).trans hv⟩
  · have hy' : (if ∃ s : ℝ, m s w alg.coins i t = w.hidden then some w.hidden else none) =
      some y := hy
    split_ifs at hy'
    exact (Option.some.inj hy').symm

end MobilityMatters.Survey.LinearSearch.Shared.SliceAdmissibleCommon
