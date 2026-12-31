module

public import MobilityMatters.Survey.SubgraphCountingAgents.TrianglePhases

@[expose] public section

/-!
# identify ordered adjacent neighbour pairs with 3-cliques

| source | Lean name | status |
|---|---|---|
| [Chand2026Triangle] §V-B and Specs.trianglesAt | `trianglePairFormula` | PROVED |
-/

namespace MobilityMatters.Survey.SubgraphCountingAgents.TrianglePairIdentity

open MobilityMatters.Survey.SubgraphCountingAgents.TriangleSpec
open MobilityMatters.Survey.SubgraphCountingAgents.TrianglePhases

theorem trianglePairFormula :
    TrianglePairFormula := by
  classical
  intro w k home lab hHome hLab i
  unfold Specs.trianglesAt
  have memPairs (u z : Fin k) :
      (u, z) ∈ orderedPairs w home lab i ↔
        (w.H.Adj (home i) (home u) ∧ w.H.Adj (home i) (home z)) ∧
          lab u < lab z ∧ w.H.Adj (home u) (home z) := by
    simp [orderedPairs, homeNeighbours]
  let triangle (p : Fin k × Fin k) : Finset (Fin w.n) :=
    {home i, home p.1, home p.2}
  refine Finset.card_nbij triangle ?_ ?_ ?_
  · rintro ⟨u, z⟩ hp
    obtain ⟨⟨hiu, hiz⟩, _, huz⟩ := (memPairs u z).mp hp
    simp only [Finset.mem_coe, Finset.mem_filter, SimpleGraph.mem_cliqueFinset_iff]
    exact ⟨SimpleGraph.is3Clique_triple_iff.mpr ⟨hiu, hiz, huz⟩, Finset.mem_insert_self _ _⟩
  · rintro ⟨u, z⟩ hp ⟨u', z'⟩ hp' heq
    obtain ⟨⟨hiu, hiz⟩, hlt, huz⟩ := (memPairs u z).mp hp
    obtain ⟨_, hlt', _⟩ := (memPairs u' z').mp hp'
    change ({home i, home u, home z} : Finset (Fin w.n)) =
      {home i, home u', home z'} at heq
    have hu : home u ∈ ({home i, home u', home z'} : Finset (Fin w.n)) := by
      rw [← heq]
      simp
    have hz : home z ∈ ({home i, home u', home z'} : Finset (Fin w.n)) := by
      rw [← heq]
      simp
    have hu' : u = u' ∨ u = z' := by
      simpa [Finset.mem_insert, Finset.mem_singleton, hiu.ne.symm, hHome.1.eq_iff] using hu
    have hz' : z = u' ∨ z = z' := by
      simpa [Finset.mem_insert, Finset.mem_singleton, hiz.ne.symm, hHome.1.eq_iff] using hz
    rcases hu' with rfl | rfl <;> rcases hz' with hz' | hz'
    · exact (huz.ne (congrArg home hz'.symm)).elim
    · exact Prod.ext rfl hz'
    · rw [hz'] at hlt
      exact (Nat.lt_asymm hlt hlt').elim
    · exact (huz.ne (congrArg home hz'.symm)).elim
  · intro s hs
    simp only [Finset.mem_coe, Finset.mem_filter, SimpleGraph.mem_cliqueFinset_iff] at hs
    obtain ⟨hClique, hi⟩ := hs
    have hTwo : (s.erase (home i)).card = 2 := by
      rw [Finset.card_erase_of_mem hi, hClique.2]
    obtain ⟨a, b, hab, habSet⟩ := Finset.card_eq_two.mp hTwo
    obtain ⟨u, rfl⟩ := hHome.2 a
    obtain ⟨z, rfl⟩ := hHome.2 b
    have hSet : ({home i, home u, home z} : Finset (Fin w.n)) = s := by
      rw [← habSet, Finset.insert_erase hi]
    have hTriple : w.H.IsNClique 3 {home i, home u, home z} := by
      rw [hSet]
      exact hClique
    have hAdj := SimpleGraph.is3Clique_triple_iff.mp hTriple
    have hLabels : lab u ≠ lab z := hLab.ne (fun h => hab (congrArg home h))
    rcases lt_or_gt_of_ne hLabels with hlt | hgt
    · exact ⟨(u, z), (memPairs u z).mpr ⟨⟨hAdj.1, hAdj.2.1⟩, hlt, hAdj.2.2⟩, hSet⟩
    · refine ⟨(z, u), (memPairs z u).mpr ⟨⟨hAdj.2.1, hAdj.1⟩, hgt, hAdj.2.2.symm⟩, ?_⟩
      change ({home i, home z, home u} : Finset (Fin w.n)) = s
      rw [Finset.pair_comm (home z) (home u), hSet]

end MobilityMatters.Survey.SubgraphCountingAgents.TrianglePairIdentity
