module

public import MobilityMatters.Techniques.CompleteVisibility.Phase1Rules
public import MobilityMatters.Techniques.CompleteVisibility.Phase1Look
public import MobilityMatters.Techniques.CompleteVisibility.Phase1Edge
public import MobilityMatters.Techniques.CompleteVisibility.Phase1LandAffine
public import MobilityMatters.Techniques.CompleteVisibility.Phase1Endpoints

@[expose] public section

/-!
# Round two establishes the boundary invariant

| Source | Lean declarations | Status |
| --- | --- | --- |
| Sharma2016Complete, Phase 1; two-round endpoint construction in #1944 | Phase1Second | Proof obligations for the construction |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane

/-- One local round-one choice, converted back to the global frame. -/
theorem p1Second_choice (E : P1Code) {k : ℕ} (x : Fin k → P × Fin 2) (hx : P1AfterFirst x)
    (i : Fin k) (F : Frame) :
    if (x i).2 = 1 then F.toGlobal (p1Step1 E (viewOf F x i)).1 = (x i).1
    else P1Land E (p1Marked x) (x i).1 (F.toGlobal (p1Step1 E (viewOf F x i)).1) := by
  classical
  split
  · rename_i hm
    have hl : (viewOf F x i).ownLight = some 1 := by
      show some (x i).2 = some 1
      rw [hm]
    have hs : p1Step1 E (viewOf F x i) = ((viewOf F x i).own, 1) := by
      unfold p1Step1
      rw [if_pos hl]
    rw [hs]
    show F.toGlobal (F.toLocal (x i).1) = (x i).1
    exact Frame.toGlobal_toLocal F _
  · rename_i hm
    have hnc := hx.noncollinear
    obtain ⟨a, b, hab⟩ := p1_edge_exists _ hnc hx.exposed
    obtain ⟨e, he⟩ := p1_frame_affine F
    have hD : ((p1SeenMarked (viewOf F x i) : Finset P) : Set P) =
        e '' (p1Marked x : Set P) :=
      (p1_view_marked F x i hm (fun j hj => hx.visible i j hm hj)).trans
        (Set.image_congr fun z _ => (he z).symm)
    obtain ⟨q0, hq0⟩ := p1_land_exists E _ hnc a b hab (x i).1
    have h1 := (p1_land_image_iff E e _ _ hD (x i).1 q0).2 hq0
    simp only [he] at h1
    have hex : ∃ q, P1Land E (p1SeenMarked (viewOf F x i)) (viewOf F x i).own q :=
      ⟨F.toLocal q0, h1⟩
    have hl : ¬ (viewOf F x i).ownLight = some 1 := by
      show ¬ some (x i).2 = some 1
      simpa using hm
    have hs : p1Step1 E (viewOf F x i) = (Classical.choose hex, 0) := by
      unfold p1Step1
      rw [if_neg hl, dif_pos hex]
    rw [hs]
    have hq := Classical.choose_spec hex
    show P1Land E (p1Marked x) (x i).1 (F.toGlobal (Classical.choose hex))
    refine (p1_land_image_iff E e _ _ hD _ _).1 ?_
    rw [he, he, Frame.toLocal_toGlobal]
    exact hq

theorem p1_second_round (E : P1Code) {k : ℕ} (r : ClockedRun (p1Algo E) k)
    (h : P1AfterFirst (r.conf 1)) : OnBoundary k (fun i => (r.conf 2 i).1) := by
  refine p1_endpoints E (r.conf 1) (fun i => (r.conf 2 i).1) h ?_
  intro i
  have hf : r.conf 2 i =
      ((r.frames 1 i).toGlobal (p1Step1 E (viewOf (r.frames 1 i) (r.conf 1) i)).1,
        (p1Step1 E (viewOf (r.frames 1 i) (r.conf 1) i)).2) := by
    have h1 := r.follows 1 (by show (1 : ℕ) < 2; omega) i
    rw [show (p1Algo E).step 1 (viewOf (r.frames 1 i) (r.conf 1) i) =
        p1Step1 E (viewOf (r.frames 1 i) (r.conf 1) i) by simp [p1Algo]] at h1
    exact h1
  have hy : (r.conf 2 i).1 =
      (r.frames 1 i).toGlobal (p1Step1 E (viewOf (r.frames 1 i) (r.conf 1) i)).1 := by
    rw [hf]
  have key := p1Second_choice E (r.conf 1) h i (r.frames 1 i)
  beta_reduce
  rw [hy]
  exact key

end MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV
