module

public import MobilityMatters.Survey.TreasureHunt.Advice.TreeCode
public import MobilityMatters.Survey.TreasureHunt.Advice.TreePack
public import MobilityMatters.Survey.TreasureHunt.Advice.TreeExact
public import MobilityMatters.Survey.TreasureHunt.Advice.TreeScan

@[expose] public section

/-!
# Treasure hunt with advice on trees (hub task #3180)

For [Miller2015Tradeoffs] Thm 4.1 (p.14) we use the coordinator's 6 Dec 2026 reading
`D (log₂(e/C) + 1) + log₂ log₂ e`. The proof uses a different algorithm from the paper.
For `C < 4D`, encode exact ports with unary quotients. Otherwise, send a single index into
a family of colorings and one color per path level. Every off-path vertex that survives
the tests witnesses a collision at a fixed differing coordinate of its address. Averaging
over the shared index bounds the size of the retained tree. A depth-first tour suffices.

| Source | Lean | Status |
|---|---|---|
| Thm 4.1 p.14, corrected bound on the walk | `tree_core` | PROVED (from the proved pieces `port_colorings` #3715, `pack_colors` #3716, `exact_tree_search` #3717, `tree_coordinates` #3718, `sparse_row` #3719, `scan_tree` #3720) |
-/

namespace MobilityMatters.Survey.TreasureHunt.AdviceTreeCore

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.TreasureHunt.Models
open MobilityMatters.Survey.TreasureHunt.AdviceWalk

/-- **Thm 4.1, the walk**: a decoder family and a constant `K` such that every connected tree
instance `(w, C)` with `3 ≤ D ≤ C ≤ e` has advice of at most `K * millerTreeBound + K` bits on
which the walker hits the treasure within `C` traversals, with a bounded register. -/
theorem tree_core : ∃ (S : List Bool → Walker) (K : ℕ), ∀ w : GraphAgentInstance × ℕ,
    w.1.H.Connected → MillerTreeRange w →
    ∃ s : List Bool, s.length ≤ K * millerTreeBound w + K ∧ (S s).Hits w.1 w.2 := by
  obtain ⟨direct, hdirect⟩ := exact_tree_search
  obtain ⟨h, hq, hcollision⟩ := port_colorings
  obtain ⟨dec, hdec⟩ := pack_colors h hq
  obtain ⟨scan, hscan⟩ := scan_tree
  let S : List Bool → Walker := fun l => match l with
    | [] => direct []
    | false :: t => direct t
    | true :: t => scan (dec t).1 (dec t).2
  refine ⟨S, 65, ?_⟩
  intro w hconn hr
  by_cases hc : w.2 < 4 * millerD w
  · obtain ⟨l, hl, hit⟩ := hdirect w hconn hr hc
    exact ⟨false :: l, by rw [List.length_cons]; omega, hit⟩
  obtain ⟨a⟩ := tree_coordinates w.1 hr.2
  let m := Nat.log 2 (millerE w) + 2
  let b := Nat.log 2 (millerE w / w.2) + 5
  obtain ⟨s, hs, F, hF, hkeep⟩ :=
    sparse_row w hr (le_of_not_gt hc) a (h m b) (hcollision m b)
  obtain ⟨l, hl, hD, htest⟩ := hdec (millerD w) (millerE w) w.2
    hr.1.1 hr.1.2.1 hr.1.2.2 s hs (a.port w.1.treasure)
  change l.length ≤ 64 * millerTreeBound w + 64 at hl
  refine ⟨true :: l, by rw [List.length_cons]; omega, ?_⟩
  change (scan (dec l).1 (dec l).2).Hits w.1 w.2
  rw [hD]
  have ht : Retained w.1 a (millerD w) (dec l).2 w.1.treasure := by
    refine ⟨le_rfl, fun i hi => ?_⟩
    rw [htest i hi]
    simp
  have hsub : ∀ v, Retained w.1 a (millerD w) (dec l).2 v → v ∈ F := by
    intro v hv
    refine hkeep v ⟨hv.1, fun i hi => ?_⟩
    have ht' := hv.2 i hi
    rw [htest i (lt_of_lt_of_le hi hv.1)] at ht'
    exact ht'
  obtain ⟨hreg, j, hj, hcost⟩ := hscan _ _ w.1 a hr.2 ht F hsub
  exact ⟨hreg, j, hj, hcost.trans hF⟩

end MobilityMatters.Survey.TreasureHunt.AdviceTreeCore
