module

public import MobilityMatters.Theorems.SilbotLesc.Defs
public import MobilityMatters.Theorems.SilbotLesc.ExistsCore

@[expose] public section

/-!
# LESC over SILBOT: a good configuration not in `5` has a particle that may expand

Hub task #940 (leader-election-amoebots / silbot), split piece "Exists".

[DAngelo2020Silent] Theorem 1 (p. 207624), property P1: "Each vertex in H, excluding those
corresponding to configurations in 5, has at least one outgoing expansion edge"; proof pp.
207624-5 ("in any deeply simply connected configuration there exists a CONTRACTED particle p
such that G(N1(p)) is connected and |N1(p)| ≤ 3", the envelope is a tree of polygons, a leaf
polygon has a particle that LESC expands; Figures 3-4 and the case analysis with the degree
test of lines 4-7).

Statement over the global rule `targets` (`Defs.lean`): a finite, nonempty, simply connected
set of contracted nodes that is not in `5` (not pairwise adjacent) has a node `p` with a target.
-/

namespace MobilityMatters.Survey.LeaderElectionAmoebots.SilbotLesc

open MobilityMatters MobilityMatters.Matter MobilityMatters.Assemble.Matter
open scoped Classical
noncomputable section

/-! ### The reduction of P1 to its topological core (`ExistsCore.lean`) -/

/-- In a connected configuration that is not in `5`, no particle sees a configuration in `5`:
a path leaving the clique `C ∩ Ball2 p` would stay within two hops of `p`. -/
theorem ex_not_locFinal {C : Set Node} (hconn : ConnectedShape C) (hF : ¬ Final C) {p : Node}
    (hp : p ∈ C) : ¬ LocFinal C p := by
  intro hL
  have hpB : p ∈ Ball2 p := (vb_mem_Ball2 _ _).2 (Or.inl rfl)
  have step : ∀ x y : Node, x ∈ C → x ∈ Ball2 p → lattice.Adj x y → y ∈ Ball2 p := by
    intro x y hx hxB hxy
    by_cases hxp : x = p
    · subst hxp
      exact (vb_mem_Ball2 _ _).2 (Or.inr (Or.inl hxy))
    · have hpx : lattice.Adj p x :=
        hL p (Set.mem_inter hp hpB) x (Set.mem_inter hx hxB) (Ne.symm hxp)
      exact (vb_mem_Ball2 _ _).2 (Or.inr (Or.inr ⟨x, hpx, hxy⟩))
  have hc : (lattice.induce C).Connected := hconn
  have hall : ∀ y : C, y.1 ∈ Ball2 p := by
    intro y
    have hr : (lattice.induce C).Reachable ⟨p, hp⟩ y := hc.preconnected _ _
    rw [SimpleGraph.reachable_iff_reflTransGen] at hr
    induction hr with
    | refl => exact hpB
    | tail _ hbc ih => exact step _ _ (Subtype.prop _) ih (SimpleGraph.induce_adj.mp hbc)
  exact hF ⟨⟨p, hp⟩, fun x hx y hy hxy =>
    hL x (Set.mem_inter hx (hall ⟨x, hx⟩)) y (Set.mem_inter hy (hall ⟨y, hy⟩)) hxy⟩

/-- In `ZMod 6`, no direction equals its successor: `e ≠ e + 1` for every `e`. -/
theorem ex_ne_succ : ∀ e : ZMod 6, e ≠ e + 1 := by decide

/-- The unit vectors of directions `a` and `a + 3` (opposite directions) sum to zero. -/
theorem ex_dir_opp : ∀ a : ZMod 6, dirVec a + dirVec (a + 3) = 0 := by decide

/-- The unit vectors of directions `a` and `a - 3` (opposite directions) sum to zero; the `a - 3` form of `ex_dir_opp`. -/
theorem ex_dir_opp' : ∀ a : ZMod 6, dirVec a + dirVec (a - 3) = 0 := by decide

/-- The unit vectors of directions `a` and `a + 2` sum to the unit vector of the direction `a + 1` between them. -/
theorem ex_dir_two : ∀ a : ZMod 6, dirVec a + dirVec (a + 2) = dirVec (a + 1) := by decide

/-- The unit vectors of directions `a` and `a - 2` sum to the unit vector of the direction `a - 1` between them. -/
theorem ex_dir_two' : ∀ a : ZMod 6, dirVec a + dirVec (a - 2) = dirVec (a - 1) := by decide

/-- A node with at most two contracted neighbours, two of them adjacent (consecutive directions
`e`, `e + 1`), is a node with an arc of size two: it has a target. -/
theorem ex_side_target {C : Set Node} (hconn : ConnectedShape C) (hF : ¬ Final C) {s : Node}
    (hs : s ∈ C) (e : ZMod 6) (h1 : s + dirVec e ∈ C) (h2 : s + dirVec (e + 1) ∈ C)
    (hdeg : deg C s ≤ 2) : s + dirVec e ∈ targets C s := by
  have hT : vbT C s = {e, e + 1} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro x hx
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · simpa [vbT] using h1
      · simpa [vbT] using h2
    · rw [Finset.card_pair (ex_ne_succ e)]
      exact hdeg
  have hN : N1 C s = {s + dirVec e, s + dirVec (e + 1)} := by
    rw [vb_N1_eq, hT]
    simp [Set.image_insert_eq]
  simp only [targets, Set.mem_ofPred_eq]
  refine ⟨hs, ex_not_locFinal hconn hF hs, Or.inl ⟨e, Or.inr hN, ?_⟩⟩
  rw [hN]
  simp

/-- **P1**: a good configuration that is not in `5` has a particle that LESC expands. -/
theorem exists_target {C : Set Node} (hC : Good C) (hF : ¬ Final C) :
    ∃ p q, q ∈ targets C p := by
  have hconn : ConnectedShape C := hC.2.2.1
  obtain ⟨p, hp, h⟩ := exists_good_node hC hF
  have hnot := ex_not_locFinal hconn hF hp
  rcases h with ⟨d, hd⟩ | ⟨d, hd, hdeg⟩
  · refine ⟨p, p + dirVec d, ?_⟩
    simp only [targets, Set.mem_ofPred_eq]
    refine ⟨hp, hnot, Or.inl ⟨d, hd, ?_⟩⟩
    rcases hd with h | h <;> rw [h] <;> simp
  · have hmem : ∀ x ∈ ({p + dirVec (d - 1), p + dirVec d, p + dirVec (d + 1)} : Set Node),
        x ∈ C := fun x hx => ((vb_mem_N1 C p x).1 (by rw [hd]; exact hx)).1
    have hs1 : p + dirVec (d - 1) ∈ C := hmem _ (by simp)
    have hq : p + dirVec d ∈ C := hmem _ (by simp)
    have hs2 : p + dirVec (d + 1) ∈ C := hmem _ (by simp)
    by_cases hd1 : deg C (p + dirVec (d - 1)) ≤ 2
    · refine ⟨p + dirVec (d - 1), _, ex_side_target hconn hF hs1 (d - 1 + 2) ?_ ?_ hd1⟩
      · rw [add_assoc, ex_dir_two, sub_add_cancel]
        exact hq
      · rw [add_assoc, show d - 1 + 2 + 1 = d - 1 + 3 by ring, ex_dir_opp, add_zero]
        exact hp
    by_cases hd2 : deg C (p + dirVec (d + 1)) ≤ 2
    · refine ⟨p + dirVec (d + 1), _, ex_side_target hconn hF hs2 (d + 1 - 3) ?_ ?_ hd2⟩
      · rw [add_assoc, ex_dir_opp', add_zero]
        exact hp
      · rw [add_assoc, show d + 1 - 3 + 1 = d + 1 - 2 by ring, ex_dir_two', add_sub_cancel_right]
        exact hq
    have hc : 3 < deg C (p + dirVec d) := by
      rcases hdeg with h | h | h
      · exact absurd h hd1
      · exact absurd h hd2
      · exact h
    refine ⟨p, p + dirVec d, ?_⟩
    simp only [targets, Set.mem_ofPred_eq]
    exact ⟨hp, hnot, Or.inr ⟨d, hd, rfl, by omega, hc, by omega⟩⟩

end

end MobilityMatters.Survey.LeaderElectionAmoebots.SilbotLesc
