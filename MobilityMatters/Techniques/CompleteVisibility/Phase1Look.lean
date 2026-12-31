module

public import MobilityMatters.Techniques.CompleteVisibility.Phase1Rules
public import MobilityMatters.Techniques.CompleteVisibility.Phase0

@[expose] public section

/-!
# Recover the local position set and marked corner set

| Source | Lean declarations | Status |
| --- | --- | --- |
| Sharma2016Complete, Phase 1; two-round endpoint construction in #1944 | Phase1Look | Proof obligations for the construction |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane

/-- Converting a vector to the global linear part of frame `F` and back to the local one returns the vector: `ph0LocLin F (ph0GlobLin F u) = u`. -/
theorem p1_locLin_globLin (F : Frame) (u : P) : ph0LocLin F (ph0GlobLin F u) = u := by
  have e := ph0_toLocal_add F (F.toGlobal 0) (ph0GlobLin F u)
  rw [← ph0_toGlobal_add] at e
  simpa [Frame.toLocal_toGlobal] using e.symm

/-- Converting a vector to the local linear part of frame `F` and back to the global one returns the vector: `ph0GlobLin F (ph0LocLin F u) = u`. -/
theorem p1_globLin_locLin (F : Frame) (u : P) : ph0GlobLin F (ph0LocLin F u) = u := by
  have e := ph0_toGlobal_add F (F.toLocal 0) (ph0LocLin F u)
  rw [← ph0_toLocal_add] at e
  simpa [Frame.toGlobal_toLocal] using e.symm

/-- Robot `j` is among the robots sighted by robot `i` under the opaque-lights visibility exactly when `j ≠ i` and `i` sees `j` through opaque bodies (`SeesOpaque`). -/
theorem p1_mem_sightRobots {k : ℕ} (p : Fin k → P) (i j : Fin k) :
    j ∈ sightRobots Visibility.unlimited
      (fun c i j => SeesOpaque c i j) p i ↔
      j ≠ i ∧ SeesOpaque p i j := by
  classical
  unfold sightRobots visibleRobots
  rw [Finset.mem_filter, Finset.mem_filter]
  constructor
  · rintro ⟨⟨-, hne, -⟩, hs⟩
    exact ⟨hne, hs⟩
  · rintro ⟨hne, hs⟩
    exact ⟨⟨Finset.mem_univ _, hne, trivial⟩, hs⟩

/-- A coloured position `w` is in the others-lights multiset of the view of robot `i` in frame `F` exactly when it is `i`'s own local position and light, or it is the local position and light of some other robot `j ≠ i` that `i` sees (`SeesOpaque`). -/
theorem p1_mem_others {k : ℕ} (F : Frame) (x : Fin k → P × Fin 2) (i : Fin k)
    (w : P × Fin 2) :
    w ∈ (viewOf F x i).othersLights ↔
      w = (F.toLocal (x i).1, (x i).2) ∨
        ∃ j, j ≠ i ∧ SeesOpaque (fun l => (x l).1) i j ∧
          (F.toLocal (x j).1, (x j).2) = w := by
  classical
  simp only [viewOf]
  rw [Common.Multiplicity.observe_none_mem, Multiset.mem_cons]
  unfold sightColoredRobots
  rw [Multiset.mem_map]
  constructor
  · rintro (h | ⟨j, hj, h⟩)
    · exact Or.inl h
    · obtain ⟨hne, hs⟩ := (p1_mem_sightRobots (fun l => (x l).1) i j).1 hj
      exact Or.inr ⟨j, hne, hs, h⟩
  · rintro (h | ⟨j, hne, hs, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨j, (p1_mem_sightRobots (fun l => (x l).1) i j).2 ⟨hne, hs⟩, h⟩

/-- The local-coordinate map `F.toLocal` of any frame `F` is an affine equivalence of the plane, i.e. there is `e : P ≃ᵃ[ℝ] P` agreeing with it everywhere. -/
theorem p1_frame_affine (F : Frame) :
    ∃ e : P ≃ᵃ[ℝ] P, ∀ z, e z = F.toLocal z := by
  let L : P ≃ₗ[ℝ] P := LinearEquiv.ofLinearMap (ph0LocLin F) (ph0GlobLin F)
    (LinearMap.ext (p1_locLin_globLin F)) (LinearMap.ext (p1_globLin_locLin F))
  refine ⟨{ toFun := F.toLocal, invFun := F.toGlobal, left_inv := Frame.toGlobal_toLocal F,
            right_inv := Frame.toLocal_toGlobal F, linear := L, map_vadd' := ?_ },
    fun _ => rfl⟩
  intro p u
  exact (ph0LocAff F).map_vadd p u

/-- The position set `p1Seen` recovered from the view of robot `i` is the image under `F.toLocal` of the global sight set `p1Sight` of `i` (which contains `i`'s own position). -/
theorem p1_view_positions {k : ℕ} (F : Frame) (x : Fin k → P × Fin 2) (i : Fin k) :
    (p1Seen (viewOf F x i) : Set P) =
      F.toLocal '' p1Sight (fun j => (x j).1) i := by
  classical
  have hcoe := ph0_seen_coe F x i
  have hown : (viewOf F x i).own ∈ ((viewOf F x i).seen : Set P) := by
    rw [hcoe]
    exact ⟨_, ⟨i, Or.inl rfl, rfl⟩, rfl⟩
  have e : (p1Seen (viewOf F x i) : Set P) = ((viewOf F x i).seen : Set P) := by
    unfold p1Seen
    rw [Finset.coe_insert]
    exact Set.insert_eq_of_mem hown
  exact e.trans hcoe

/-- If robot `i` does not have light `1` and sees every robot with light `1` (`SeesOpaque`), then the marked set `p1SeenMarked` recovered from its view is the image under `F.toLocal` of the global marked set `p1Marked x`. -/
theorem p1_view_marked {k : ℕ} (F : Frame) (x : Fin k → P × Fin 2) (i : Fin k)
    (hi : (x i).2 ≠ 1) (hsee : ∀ j, (x j).2 = 1 →
      SeesOpaque (fun l => (x l).1) i j) :
    (p1SeenMarked (viewOf F x i) : Set P) = F.toLocal '' (p1Marked x : Set P) := by
  classical
  ext z
  rw [Set.mem_image]
  constructor
  · intro hz
    rw [Finset.mem_coe] at hz
    unfold p1SeenMarked at hz
    rw [Finset.mem_image] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    rw [Finset.mem_filter] at hw
    obtain ⟨hw1, hw2⟩ := hw
    rcases (p1_mem_others F x i w).1 hw1 with rfl | ⟨j, hne, hs, rfl⟩
    · exact absurd hw2 hi
    · refine ⟨(x j).1, ?_, rfl⟩
      rw [Finset.mem_coe]
      unfold p1Marked
      rw [Finset.mem_image]
      exact ⟨j, by rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hw2⟩, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    rw [Finset.mem_coe] at hy
    unfold p1Marked at hy
    rw [Finset.mem_image] at hy
    obtain ⟨j, hj, rfl⟩ := hy
    rw [Finset.mem_filter] at hj
    have hj1 : (x j).2 = 1 := hj.2
    have hji : j ≠ i := fun h => hi (h ▸ hj1)
    rw [Finset.mem_coe]
    unfold p1SeenMarked
    rw [Finset.mem_image]
    refine ⟨(F.toLocal (x j).1, (x j).2), ?_, rfl⟩
    rw [Finset.mem_filter]
    exact ⟨(p1_mem_others F x i _).2 (Or.inr ⟨j, hji, hsee j hj1, rfl⟩), hj1⟩

end MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV
