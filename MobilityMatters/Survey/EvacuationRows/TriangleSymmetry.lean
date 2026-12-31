module

public import MobilityMatters.Survey.EvacuationRows.TriangleTools

@[expose] public section

/-!
# Theorem 3.2 of [Chuangpishit2020Triangles]: the symmetries act on the family of runs

§5.3 and §5.4 of `proof/triangle-theorem32-design.md`.

* `triangleExit_iff`: the boundary of the triangle by its three supporting lines.
* `mirBC33` (`ρ`, the reflection in the axis through `A`) and `mirAC33` (`ρ'`, the reflection
  in the line `BE`): isometries, involutions, fixing the centroid, preserving the boundary.
* `transport33 V … σ e π`: the family of runs seen through an isometry `σ` of the plane that
  preserves the boundary, with the robots renamed by an involution `π`.  It is again a
  `VertexRuns`, with the same deadline, and `transport33_F` says that its first-discovery
  times are those of `V` at the image points.
* `Flag33`: the order of the first discoveries of the six marked points that defines Case 3b,
  and `Flag33.transport`.
-/

namespace MobilityMatters.Survey.EvacuationRows.TriangleTwoLower

open MobilityMatters.Search
open MobilityMatters.Survey.EvacuationRows.Cone
open MobilityMatters.Survey.EvacuationRows.FaceToFaceLower
open MobilityMatters.Survey.EvacuationPolygons
open MobilityMatters.Survey.EvacuationDisk.WirelessLower

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-! ## The boundary by its supporting lines -/

/-- `TriangleExit p` holds exactly when `p` lies in the closed unit triangle and on one of its three supporting lines: the base `p 1 = 0`, the left side `p 1 = √3 * p 0`, or the right side `p 1 = √3 * (1 - p 0)`. The first conjunct collects the three half-plane inequalities defining the triangle; the second says at least one of them is an equality. -/
theorem triangleExit_iff (p : E) : TriangleExit p ↔
    (0 ≤ p 1 ∧ p 1 ≤ Real.sqrt 3 * p 0 ∧ p 1 ≤ Real.sqrt 3 * (1 - p 0)) ∧
    (p 1 = 0 ∨ p 1 = Real.sqrt 3 * p 0 ∨ p 1 = Real.sqrt 3 * (1 - p 0)) := by
  constructor
  · intro hx
    have hmem : p ∈ unitTriangle := Polygons.isClosed_unitTriangle.frontier_subset hx
    have ha := unitTriangle_subset_above p hmem
    have hb := unitTriangle_subset_left p hmem
    have hc := unitTriangle_subset_right p hmem
    refine ⟨⟨ha, hb, hc⟩, ?_⟩
    by_contra hne
    push Not at hne
    obtain ⟨n1, n2, n3⟩ := hne
    have h1 : 0 < p 1 := lt_of_le_of_ne ha (Ne.symm n1)
    have h2 : p 1 < Real.sqrt 3 * p 0 := lt_of_le_of_ne hb n2
    have h4 : p 1 < Real.sqrt 3 * (1 - p 0) := lt_of_le_of_ne hc n3
    let U : Set E := {q | 0 < q 1 ∧ q 1 < Real.sqrt 3 * q 0 ∧ q 1 < Real.sqrt 3 * (1 - q 0)}
    have hU : IsOpen U := by
      have c0 : Continuous fun q : E => q 0 := by fun_prop
      have c1 : Continuous fun q : E => q 1 := by fun_prop
      exact (isOpen_lt continuous_const c1).inter ((isOpen_lt c1 (continuous_const.mul c0)).inter
        (isOpen_lt c1 (continuous_const.mul (continuous_const.sub c0))))
    have hsub : U ⊆ unitTriangle := fun q hq =>
      mem_unitTriangle_of_halfplanes hq.1.le hq.2.1.le hq.2.2.le
    exact hx.2 (interior_maximal hsub hU ⟨h1, h2, h4⟩)
  · rintro ⟨⟨ha, hb, hc⟩, h⟩
    open MobilityMatters.Survey.EvacuationRows.CentroidTwoLower in
    exact triangle_frontier_of_support (mem_unitTriangle_of_halfplanes ha hb hc) h

/-! ## The two reflections -/

/-- `ρ`: the reflection in the axis `x = 1/2` (through `A` and `F`). -/
noncomputable def mirBC33 (p : E) : E := !₂[1 - p 0, p 1]

/-- `ρ'`: the reflection in the line `BE`. -/
noncomputable def mirAC33 (p : E) : E :=
  !₂[p 0 / 2 + Real.sqrt 3 / 2 * p 1, Real.sqrt 3 / 2 * p 0 - p 1 / 2]

/-- The first coordinate of `mirBC33 p` (the reflection `ρ` in `x = 1/2`): the horizontal coordinate is reflected about `1/2`. -/
theorem mirBC33_0 (p : E) : mirBC33 p 0 = 1 - p 0 := rfl
/-- The second coordinate of `mirBC33 p`: the vertical coordinate is unchanged, since the axis `x = 1/2` is vertical. -/
theorem mirBC33_1 (p : E) : mirBC33 p 1 = p 1 := rfl
/-- The first coordinate of `mirAC33 p` (the reflection `ρ'` in the line `BE`): the formula of the reflection, applied to the first coordinate. -/
theorem mirAC33_0 (p : E) : mirAC33 p 0 = p 0 / 2 + Real.sqrt 3 / 2 * p 1 := rfl
/-- The second coordinate of `mirAC33 p` (the reflection `ρ'` in the line `BE`): the formula of the reflection, applied to the second coordinate. -/
theorem mirAC33_1 (p : E) : mirAC33 p 1 = Real.sqrt 3 / 2 * p 0 - p 1 / 2 := rfl

/-- `mirBC33` (the reflection `ρ`) is an isometry: it preserves the distance between any two points `p` and `q`. -/
theorem mirBC33_dist (p q : E) : dist (mirBC33 p) (mirBC33 q) = dist p q := by
  conv_rhs => rw [Polygons.pt_eta p, Polygons.pt_eta q]
  rw [Polygons.pt_eta (mirBC33 p), Polygons.pt_eta (mirBC33 q), Polygons.dist_pt,
    Polygons.dist_pt, mirBC33_0, mirBC33_1, mirBC33_0, mirBC33_1]
  congr 1
  ring

/-- `mirAC33` (the reflection `ρ'`) is an isometry: it preserves the distance between any two points `p` and `q`. -/
theorem mirAC33_dist (p q : E) : dist (mirAC33 p) (mirAC33 q) = dist p q := by
  conv_rhs => rw [Polygons.pt_eta p, Polygons.pt_eta q]
  rw [Polygons.pt_eta (mirAC33 p), Polygons.pt_eta (mirAC33 q), Polygons.dist_pt,
    Polygons.dist_pt, mirAC33_0, mirAC33_1, mirAC33_0, mirAC33_1]
  congr 1
  linear_combination ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) / 4 * Polygons.sqrt3_sq

/-- `mirBC33` (the reflection `ρ`) is an involution: applying it twice returns every point `p` to itself. -/
theorem mirBC33_invol (p : E) : mirBC33 (mirBC33 p) = p := by
  ext i; fin_cases i
  · change 1 - mirBC33 p 0 = p 0; rw [mirBC33_0]; ring
  · rfl

/-- `mirAC33` (the reflection `ρ'`) is an involution: applying it twice returns every point `p` to itself. -/
theorem mirAC33_invol (p : E) : mirAC33 (mirAC33 p) = p := by
  ext i; fin_cases i
  · change mirAC33 p 0 / 2 + Real.sqrt 3 / 2 * mirAC33 p 1 = p 0
    rw [mirAC33_0, mirAC33_1]
    linear_combination (p 0 / 4) * Polygons.sqrt3_sq
  · change Real.sqrt 3 / 2 * mirAC33 p 0 - mirAC33 p 1 / 2 = p 1
    rw [mirAC33_0, mirAC33_1]
    linear_combination (p 1 / 4) * Polygons.sqrt3_sq

/-- `mirBC33` (the reflection `ρ` in `x = 1/2`) fixes the centroid `triangleCentroid`, which lies on its axis. -/
theorem mirBC33_centroid : mirBC33 triangleCentroid = triangleCentroid := by
  rw [centroid33_eq]
  ext i; fin_cases i
  · change 1 - (1/2 : ℝ) = 1/2; norm_num
  · rfl

/-- `mirAC33` (the reflection `ρ'` in the line `BE`) fixes the centroid `triangleCentroid`, which lies on its axis. -/
theorem mirAC33_centroid : mirAC33 triangleCentroid = triangleCentroid := by
  rw [centroid33_eq]
  ext i; fin_cases i
  · change (1/2 : ℝ) / 2 + Real.sqrt 3 / 2 * (Real.sqrt 3 / 6) = 1/2
    linear_combination (1/12 : ℝ) * Polygons.sqrt3_sq
  · change Real.sqrt 3 / 2 * (1/2 : ℝ) - Real.sqrt 3 / 6 / 2 = Real.sqrt 3 / 6
    ring

/-- `mirBC33` (the reflection `ρ`) preserves the triangle boundary: if `h` says `p` is on the boundary (`TriangleExit p`), then its image is on the boundary too. -/
theorem mirBC33_exit {p : E} (h : TriangleExit p) : TriangleExit (mirBC33 p) := by
  rw [triangleExit_iff] at h ⊢
  rw [mirBC33_0, mirBC33_1]
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h
  refine ⟨⟨h1, by linarith, by linarith⟩, ?_⟩
  rcases h4 with h | h | h
  · left; exact h
  · right; right; rw [h]; ring
  · right; left; rw [h]

/-- `mirAC33` (the reflection `ρ'` in the line `BE`) preserves the triangle boundary: if `h` says `p` is on the boundary (`TriangleExit p`), then its image under `mirAC33` is on the boundary too. -/
theorem mirAC33_exit {p : E} (h : TriangleExit p) : TriangleExit (mirAC33 p) := by
  rw [triangleExit_iff] at h ⊢
  rw [mirAC33_0, mirAC33_1]
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h
  have hs := Polygons.sqrt3_sq
  have hs0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have k1 : Real.sqrt 3 / 2 * p 0 - p 1 / 2 = (Real.sqrt 3 * p 0 - p 1) / 2 := by ring
  have k2 : Real.sqrt 3 * (p 0 / 2 + Real.sqrt 3 / 2 * p 1) -
      (Real.sqrt 3 / 2 * p 0 - p 1 / 2) = 2 * p 1 := by
    linear_combination (p 1 / 2) * hs
  have k3 : Real.sqrt 3 * (1 - (p 0 / 2 + Real.sqrt 3 / 2 * p 1)) -
      (Real.sqrt 3 / 2 * p 0 - p 1 / 2) = Real.sqrt 3 * (1 - p 0) - p 1 := by
    linear_combination (-(p 1) / 2) * hs
  refine ⟨⟨by linarith, by linarith, by linarith⟩, ?_⟩
  rcases h4 with h | h | h
  · right; left; linarith
  · left; linarith
  · right; right; linarith

/-- `ρ` on the boundary. -/
noncomputable def mirBCb (p : Boundary33) : Boundary33 := ⟨mirBC33 p.val, mirBC33_exit p.property⟩

/-- `ρ'` on the boundary. -/
noncomputable def mirACb (p : Boundary33) : Boundary33 := ⟨mirAC33 p.val, mirAC33_exit p.property⟩

/-- `mirBCb` is the restriction of `mirBC33` (the reflection `ρ`) to the boundary `Boundary33`: its underlying point is `mirBC33 p.val`. Hence, applying `mirBC33` to `(mirBCb p).val` returns `p.val`, by the involution property `mirBC33_invol` of `mirBC33`. -/
theorem mirBCb_invol (p : Boundary33) : mirBC33 (mirBCb p).val = p.val := mirBC33_invol p.val
/-- `mirACb` is the restriction of `mirAC33` (the reflection `ρ'`) to the boundary `Boundary33`: its underlying point is `mirAC33 p.val`. Hence, applying `mirAC33` to `(mirACb p).val` returns `p.val`, by the involution property `mirAC33_invol` of `mirAC33`. -/
theorem mirACb_invol (p : Boundary33) : mirAC33 (mirACb p).val = p.val := mirAC33_invol p.val

/-- Two points of the plane with the same coordinates. -/
theorem pt_ext33 {p q : E} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i; fin_cases i
  · exact h0
  · exact h1

/-- The reflection `ρ` on the boundary fixes the marked point `a33`: `mirBCb a33 = a33`. The proof checks the two coordinates, using that the first coordinate of `a33` is `1/2`, which is fixed by `1 - ·`. -/
theorem mirBCb_a : mirBCb a33 = a33 :=
  Subtype.ext (pt_ext33 (by change 1 - (1/2 : ℝ) = 1/2; norm_num) rfl)
/-- The reflection `ρ` on the boundary swaps the marked points `b33` and `c33`: `mirBCb b33 = c33`. The proof checks the two coordinates, using that the first coordinate goes from `0` to `1 - 0 = 1`, while the second coordinate is unchanged. -/
theorem mirBCb_b : mirBCb b33 = c33 :=
  Subtype.ext (pt_ext33 (by change 1 - (0 : ℝ) = 1; norm_num) rfl)
/-- The reflection `ρ` on the boundary swaps the marked points `c33` and `b33`: `mirBCb c33 = b33`. The proof checks the two coordinates, using that the first coordinate goes from `1` to `1 - 1 = 0`, while the second coordinate is unchanged. -/
theorem mirBCb_c : mirBCb c33 = b33 :=
  Subtype.ext (pt_ext33 (by change 1 - (1 : ℝ) = 0; norm_num) rfl)
/-- The reflection `ρ` on the boundary swaps the marked points `d33` and `e33`: `mirBCb d33 = e33`. The proof checks the two coordinates, using that the first coordinate goes from `1/4` to `1 - 1/4 = 3/4`, while the second coordinate is unchanged. -/
theorem mirBCb_d : mirBCb d33 = e33 :=
  Subtype.ext (pt_ext33 (by change 1 - (1/4 : ℝ) = 3/4; norm_num) rfl)
/-- The reflection `ρ` on the boundary swaps the marked points `e33` and `d33`: `mirBCb e33 = d33`. The proof checks the two coordinates, using that the first coordinate goes from `3/4` to `1 - 3/4 = 1/4`, while the second coordinate is unchanged. -/
theorem mirBCb_e : mirBCb e33 = d33 :=
  Subtype.ext (pt_ext33 (by change 1 - (3/4 : ℝ) = 1/4; norm_num) rfl)
/-- The reflection `ρ` on the boundary fixes the marked point `f33`: `mirBCb f33 = f33`. The proof checks the two coordinates, using that the first coordinate of `f33` is `1/2`, which is fixed by `1 - ·`. -/
theorem mirBCb_f : mirBCb f33 = f33 :=
  Subtype.ext (pt_ext33 (by change 1 - (1/2 : ℝ) = 1/2; norm_num) rfl)

/-- The reflection `ρ'` on the boundary sends the marked point `a33` to `c33`: `mirACb a33 = c33`. The proof checks the two coordinates of `mirAC33` at `a33`, using `Real.sqrt 3 ^ 2 = 3`. -/
theorem mirACb_a : mirACb a33 = c33 := by
  apply Subtype.ext
  apply pt_ext33
  · change (1/2 : ℝ) / 2 + Real.sqrt 3 / 2 * (Real.sqrt 3 / 2) = 1
    linear_combination (1/4 : ℝ) * Polygons.sqrt3_sq
  · change Real.sqrt 3 / 2 * (1/2 : ℝ) - Real.sqrt 3 / 2 / 2 = 0
    ring
/-- The reflection `ρ'` on the boundary fixes the marked point `b33`: `mirACb b33 = b33`. The proof checks the two coordinates of `mirAC33` at `b33`, whose coordinates are both `0`. -/
theorem mirACb_b : mirACb b33 = b33 := by
  apply Subtype.ext
  apply pt_ext33
  · change (0 : ℝ) / 2 + Real.sqrt 3 / 2 * 0 = 0
    ring
  · change Real.sqrt 3 / 2 * (0 : ℝ) - 0 / 2 = 0
    ring
/-- The reflection `ρ'` on the boundary sends the marked point `c33` to `a33`: `mirACb c33 = a33`. The proof checks the two coordinates of `mirAC33` at `c33`, whose second coordinate is `0`. -/
theorem mirACb_c : mirACb c33 = a33 := by
  apply Subtype.ext
  apply pt_ext33
  · change (1 : ℝ) / 2 + Real.sqrt 3 / 2 * 0 = 1/2
    ring
  · change Real.sqrt 3 / 2 * (1 : ℝ) - 0 / 2 = Real.sqrt 3 / 2
    ring
theorem mirACb_d : mirACb d33 = f33 := by
  apply Subtype.ext
  apply pt_ext33
  · change (1/4 : ℝ) / 2 + Real.sqrt 3 / 2 * (Real.sqrt 3 / 4) = 1/2
    linear_combination (1/8 : ℝ) * Polygons.sqrt3_sq
  · change Real.sqrt 3 / 2 * (1/4 : ℝ) - Real.sqrt 3 / 4 / 2 = 0
    ring
theorem mirACb_e : mirACb e33 = e33 := by
  apply Subtype.ext
  apply pt_ext33
  · change (3/4 : ℝ) / 2 + Real.sqrt 3 / 2 * (Real.sqrt 3 / 4) = 3/4
    linear_combination (1/8 : ℝ) * Polygons.sqrt3_sq
  · change Real.sqrt 3 / 2 * (3/4 : ℝ) - Real.sqrt 3 / 4 / 2 = Real.sqrt 3 / 4
    ring
theorem mirACb_f : mirACb f33 = d33 := by
  apply Subtype.ext
  apply pt_ext33
  · change (1/2 : ℝ) / 2 + Real.sqrt 3 / 2 * 0 = 1/4
    ring
  · change Real.sqrt 3 / 2 * (1/2 : ℝ) - 0 / 2 = Real.sqrt 3 / 4
    ring

/-! ## The transport of a family of runs -/

/-- A meeting of `j` and `π i` is a meeting of `π j` and `i` after renaming the robots by the
involution `π` and moving the picture by `σ`. -/
theorem faceToFace_transport {γ : Fin 2 → ℝ → E} (σ : E → E) (π : Fin 2 → Fin 2)
    (hπ : ∀ i, π (π i) = i) {j i : Fin 2} {u s : ℝ} (h : FaceToFace γ j (π i) u s) :
    FaceToFace (fun i t => σ (γ (π i) t)) (π j) i u s := by
  rcases h with h | ⟨u', h1, h2, h3⟩
  · left; rw [h, hπ]
  · right; exact ⟨u', h1, h2, by show σ _ = σ _; rw [hπ, h3]⟩

/-- **The family of runs seen through `σ`, with the robots renamed by `π`.**  To run it with
the exit at `p`, run `V` with the exit at `e p` (the preimage of `p` under `σ`), look at the
picture through `σ`, and rename the robots. -/
noncomputable def transport33 (V : VertexRuns Boundary33 2) (hex : V.v = fun p => p.val)
    (hc : V.c = triangleCentroid) (σ : E → E) (e : Boundary33 → Boundary33) (π : Fin 2 → Fin 2)
    (hσ : ∀ p q, dist (σ p) (σ q) = dist p q) (hσe : ∀ p, σ (e p).val = p.val)
    (hσc : σ triangleCentroid = triangleCentroid) (hπ : ∀ i, π (π i) = i) :
    VertexRuns Boundary33 2 where
  v := fun p => p.val
  c := triangleCentroid
  ρ := V.ρ
  T := V.T
  run := fun p i t => σ (V.run (e p) (π i) t)
  speed := fun p i s t hs hst => by
    rw [hσ]; exact V.speed (e p) (π i) s t hs hst
  start := fun p i => by
    show σ (V.run (e p) (π i) 0) = triangleCentroid
    rw [V.start, hc, hσc]
  far := fun p => by
    have h := V.far (e p)
    rw [hc, hex] at h
    rw [← hσc, ← hσe p, hσ]
    exact h
  ρ_pos := V.ρ_pos
  causal := fun p q i s hne => by
    have hne' : V.run (e p) (π i) s ≠ V.run (e q) (π i) s :=
      fun h => hne (by show σ _ = σ _; rw [h])
    obtain ⟨j, u, hu0, hus, hff, hdisc⟩ := V.causal (e p) (e q) (π i) s hne'
    refine ⟨π j, u, hu0, hus, ?_, ?_⟩
    · rcases hff with h | h
      · left; exact faceToFace_transport σ π hπ h
      · right; exact faceToFace_transport σ π hπ h
    · rcases hdisc with ⟨h, h0, hu, hv⟩ | ⟨h, h0, hu, hv⟩
      · left; refine ⟨h, h0, hu, ?_⟩
        show σ (V.run (e p) (π (π j)) h) = p.val
        rw [hπ, hv, hex]; exact hσe p
      · right; refine ⟨h, h0, hu, ?_⟩
        show σ (V.run (e q) (π (π j)) h) = q.val
        rw [hπ, hv, hex]; exact hσe q
  reach := fun p i => by
    obtain ⟨t, ht0, htT, ht⟩ := V.reach (e p) (π i)
    refine ⟨t, ht0, htT, ?_⟩
    show σ (V.run (e p) (π i) t) = p.val
    rw [ht, hex]; exact hσe p
  k_pos := V.k_pos

section Transport

variable (V : VertexRuns Boundary33 2) (hex : V.v = fun p => p.val)
  (hc : V.c = triangleCentroid) (σ : E → E) (e : Boundary33 → Boundary33) (π : Fin 2 → Fin 2)
  (hσ : ∀ p q, dist (σ p) (σ q) = dist p q) (hσe : ∀ p, σ (e p).val = p.val)
  (hσc : σ triangleCentroid = triangleCentroid) (hπ : ∀ i, π (π i) = i)

theorem transport33_T : (transport33 V hex hc σ e π hσ hσe hσc hπ).T = V.T := rfl
theorem transport33_v :
    (transport33 V hex hc σ e π hσ hσe hσc hπ).v = fun p => p.val := rfl
theorem transport33_c : (transport33 V hex hc σ e π hσ hσe hσc hπ).c = triangleCentroid := rfl
theorem transport33_run (p : Boundary33) (i : Fin 2) (t : ℝ) :
    (transport33 V hex hc σ e π hσ hσe hσc hπ).run p i t = σ (V.run (e p) (π i) t) := rfl

/-- **The first discoveries of the transported family** are those of `V` at the preimages. -/
theorem transport33_F (p : Boundary33) :
    (transport33 V hex hc σ e π hσ hσe hσc hπ).F p = V.F (e p) := by
  obtain ⟨hF0, ⟨j, hj⟩, hFmin⟩ := V.F_spec (e p)
  apply F_eq_of_spec33 _ p (V.F (e p)) hF0
  · refine ⟨π j, ?_⟩
    show σ (V.run (e p) (π (π j)) (V.F (e p))) = p.val
    rw [hπ, hj, hex]
    exact hσe p
  · intro i t ht hit
    change σ (V.run (e p) (π i) t) = p.val at hit
    apply hFmin (π i) t ht
    rw [hex]
    have hd := hσ (V.run (e p) (π i) t) (e p).val
    rw [hit, hσe p, dist_self] at hd
    exact dist_eq_zero.mp hd.symm

/-- A finder of `e p` in the run of `A` for `V` is a finder of `p` for the transported
family, when `e` fixes `A`. -/
theorem transport33_hit (he : e a33 = a33) {i : Fin 2} {p : Boundary33}
    (h : V.run a33 (π i) (V.F (e p)) = (e p).val) :
    Hit33 (transport33 V hex hc σ e π hσ hσe hσc hπ) i p := by
  unfold Hit33
  rw [transport33_F, transport33_run, he, h, hσe]

end Transport

/-- The exchange of the two robots. -/
def swap2 : Fin 2 → Fin 2 := ![1, 0]

theorem swap2_invol (i : Fin 2) : swap2 (swap2 i) = i := by
  fin_cases i <;> rfl

theorem swap2_zero : swap2 0 = 1 := rfl
theorem swap2_one : swap2 1 = 0 := rfl

/-- `V^ρ`: the reflection in the axis through `A`. -/
noncomputable abbrev mirBCV (V : VertexRuns Boundary33 2) (hex : V.v = fun p => p.val)
    (hc : V.c = triangleCentroid) : VertexRuns Boundary33 2 :=
  transport33 V hex hc mirBC33 mirBCb id mirBC33_dist mirBCb_invol mirBC33_centroid
    (fun _ => rfl)

/-- `V^ρ'`: the reflection in the line `BE`. -/
noncomputable abbrev mirACV (V : VertexRuns Boundary33 2) (hex : V.v = fun p => p.val)
    (hc : V.c = triangleCentroid) : VertexRuns Boundary33 2 :=
  transport33 V hex hc mirAC33 mirACb id mirAC33_dist mirACb_invol mirAC33_centroid
    (fun _ => rfl)

/-- `V^{ρ, swap}`: the reflection in the axis through `A`, and the robots exchanged. -/
noncomputable abbrev mirBCswapV (V : VertexRuns Boundary33 2) (hex : V.v = fun p => p.val)
    (hc : V.c = triangleCentroid) : VertexRuns Boundary33 2 :=
  transport33 V hex hc mirBC33 mirBCb swap2 mirBC33_dist mirBCb_invol mirBC33_centroid
    swap2_invol

/-- `V^{id, swap}`: the robots exchanged. -/
noncomputable abbrev swapV (V : VertexRuns Boundary33 2) (hex : V.v = fun p => p.val)
    (hc : V.c = triangleCentroid) : VertexRuns Boundary33 2 :=
  transport33 V hex hc id id swap2 (fun _ _ => rfl) (fun _ => rfl) rfl swap2_invol

/-! ## §5.4 Flags -/

/-- `Flag33 V pa pb pc pd pe pf`: `pe` is found fifth and `pa` last among the six, and
`1 + y ≤ V.F pe < U`. -/
structure Flag33 (V : VertexRuns Boundary33 2) (pa pb pc pd pe pf : Boundary33) : Prop where
  b_le : V.F pb ≤ V.F pe
  c_le : V.F pc ≤ V.F pe
  d_le : V.F pd ≤ V.F pe
  f_le : V.F pf ≤ V.F pe
  e_le : V.F pe ≤ V.F pa
  e_lower : 1 + y33 ≤ V.F pe
  e_upper : V.F pe < U33

theorem Flag33.transport {V : VertexRuns Boundary33 2} {hex : V.v = fun p => p.val}
    {hc : V.c = triangleCentroid} {σ : E → E} {e : Boundary33 → Boundary33}
    {π : Fin 2 → Fin 2}
    {hσ : ∀ p q, dist (σ p) (σ q) = dist p q} {hσe : ∀ p, σ (e p).val = p.val}
    {hσc : σ triangleCentroid = triangleCentroid} {hπ : ∀ i, π (π i) = i}
    {pa pb pc pd pe pf : Boundary33}
    (H : Flag33 V (e pa) (e pb) (e pc) (e pd) (e pe) (e pf)) :
    Flag33 (transport33 V hex hc σ e π hσ hσe hσc hπ) pa pb pc pd pe pf := by
  constructor <;> simp only [transport33_F]
  · exact H.b_le
  · exact H.c_le
  · exact H.d_le
  · exact H.f_le
  · exact H.e_le
  · exact H.e_lower
  · exact H.e_upper

theorem MidpointVertex33.flag {V : VertexRuns Boundary33 2} (H : MidpointVertex33 V) :
    Flag33 V a33 b33 c33 d33 e33 f33 :=
  ⟨H.b_le, H.c_le, H.d_le, H.f_le, H.e_le, H.e_lower, H.e_upper⟩

theorem MidpointVertex33.of_flag {V : VertexRuns Boundary33 2} (hex : V.v = fun p => p.val)
    (hc : V.c = triangleCentroid) (H : Flag33 V a33 b33 c33 d33 e33 f33)
    (hE : Hit33 V 0 e33) : MidpointVertex33 V :=
  ⟨hex, hc, H.b_le, H.c_le, H.d_le, H.f_le, H.e_le, H.e_lower, H.e_upper, hE⟩

end MobilityMatters.Survey.EvacuationRows.TriangleTwoLower
