module

public import MobilityMatters.Survey.Gathering.ThreeColourGeometry
public import MobilityMatters.Plane.CommonTargetContraction

@[expose] public section

/-!
# The homogeneous movement phase contracts in finitely many rounds

These lemmas concern actual non-rigid `stopPoint` moves towards the centre
of the occupied positions.  They provide the geometric part of the all-B
phase of the three-colour witness; reachability of the phases is separate.
-/

namespace MobilityMatters.Survey.Gathering.ThreeColourContraction

open Classical MobilityMatters.Plane
open MobilityMatters.Variants.Gathering.ThreeColourWitness
open MobilityMatters.Survey.Gathering.ThreeColourGeometry

noncomputable def positions (p : Fin 3 → P) : Finset P := Finset.univ.image p

theorem positions_nonempty (p : Fin 3 → P) : (positions p).Nonempty :=
  ⟨p 0, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩

/-- One simultaneous movement to the centre decreases any pairwise bound
by the actual minimum travel distance, including arbitrary legal interruptions. -/
theorem centre_move_contracts (p : Fin 3 → P) (τ : Fin 3 → ℝ)
    {D : ℝ} (hD : 0 ≤ D) (hbound : ∀ i j, dist (p i) (p j) ≤ D)
    (i j : Fin 3) :
    dist (stopPoint (p i) (centre (positions p)) (τ i) 1)
      (stopPoint (p j) (centre (positions p)) (τ j) 1) ≤ max (D - 1) 0 := by
  let H := convexHull ℝ (positions p : Set P)
  have hmem (k : Fin 3) : p k ∈ H :=
    subset_convexHull ℝ _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
  have hb : ∀ x ∈ H, ∀ y ∈ H, dist x y ≤ D := by
    intro x hx y hy
    obtain ⟨x', hx', y', hy', hxy⟩ := convexHull_exists_dist_ge2 hx hy
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx'
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hy'
    exact hxy.trans (hbound a b)
  exact stopPoint_common_target_contraction (convex_convexHull ℝ _)
    (hmem i) (hmem j) (centre_mem_hull (positions_nonempty p)) hD one_pos hb _ _

/-- Every finite three-robot configuration has a natural pairwise bound. -/
theorem natural_pairwise_bound (p : Fin 3 → P) :
    ∃ N : ℕ, ∀ i j, dist (p i) (p j) ≤ (N : ℝ) := by
  have h : ∀ i j, ∃ N : ℕ, dist (p i) (p j) ≤ (N : ℝ) := by
    intro i j
    obtain ⟨N, hN⟩ := exists_nat_gt (dist (p i) (p j))
    exact ⟨N, hN.le⟩
  choose N hN using h
  refine ⟨Finset.univ.sup (fun i => Finset.univ.sup (N i)), ?_⟩
  intro i j
  exact (hN i j).trans (by
    exact_mod_cast (Finset.le_sup (f := N i) (Finset.mem_univ j)).trans
      (Finset.le_sup (f := fun i => Finset.univ.sup (N i)) (Finset.mem_univ i)))

/-- Repeated homogeneous centre moves attain one point in finitely many moves.
This is a quantitative geometric lemma, not the full scheduler/phase theorem. -/
theorem centre_moves_attain (p : ℕ → Fin 3 → P) (τ : ℕ → Fin 3 → ℝ)
    (hstep : ∀ t i, p (t + 1) i =
      stopPoint (p t i) (centre (positions (p t))) (τ t i) 1) :
    ∃ T, ∀ i j, p T i = p T j := by
  obtain ⟨N, hN⟩ := natural_pairwise_bound (p 0)
  have hb : ∀ t i j, dist (p t i) (p t j) ≤ max ((N : ℝ) - t) 0 := by
    intro t
    induction t with
    | zero => simpa using hN
    | succ t ih =>
        intro i j
        rw [hstep t i, hstep t j]
        have h := centre_move_contracts (p t) (τ t) (le_max_right _ _) ih i j
        have he : max (max ((N : ℝ) - t) 0 - 1) 0 = max ((N : ℝ) - (t + 1)) 0 := by
          rcases le_total 0 ((N : ℝ) - t) with hh | hh
          · rw [max_eq_left hh]; congr 1; ring
          · rw [max_eq_right hh, max_eq_right (by norm_num)]
            rw [max_eq_right (by linarith)]
        simpa only [Nat.cast_add, Nat.cast_one, he] using h
  refine ⟨N, ?_⟩
  intro i j
  apply dist_eq_zero.mp
  exact le_antisymm (by simpa using hb N i j) dist_nonneg

end MobilityMatters.Survey.Gathering.ThreeColourContraction
