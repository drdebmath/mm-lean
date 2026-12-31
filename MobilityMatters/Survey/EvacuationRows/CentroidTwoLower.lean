module

public import MobilityMatters.Assemble.Search.ComposeFacts
public import MobilityMatters.Survey.EvacuationRows.CentroidTwo
public import MobilityMatters.Survey.Evacuation.Lemmas.DiskF2FRuns

@[expose] public section

/-!
# First-discovery lower bound for two robots in the triangle

On each side choose `n` equally spaced points, omitting the endpoint shared with
its successor. The resulting `3n` points are pairwise at least `1/n` apart in
Euclidean distance, including across a 60-degree corner. Every candidate is at
least `yc = √3/6` from the centroid.

For each candidate take its first discovery in its own run. Causality and
continuity make those positions agree with the run of the last-discovered
candidate up to each first discovery. Thus both robots together must visit all
`3n` points by time `T` in that one run. Packing their hit times yields
`3n / n ≤ 2 * (T - yc + 1/n)`. Letting `n` grow gives the exact bound
`T ≥ 3/2 + yc`, already for first discovery. The matching evacuation algorithm
is in `CentroidTwo.lean`. The model also has a solver and an admitted idle
algorithm of cost zero, exhibited below.

The packing count `counting_bound_points` (`k` unit-speed robots visit at most
`k (T - ρ + d)/d` points of a `d`-separated set at distance `≥ ρ`) is imported from the lemma
file `Survey/Evacuation/Lemmas/DiskF2FRuns.lean` (hub task 674), shared with the face-to-face
disk lower bounds.
-/

namespace MobilityMatters.Survey.EvacuationRows.CentroidTwoLower

open MobilityMatters.Search
open MobilityMatters.Assemble.Search
open MobilityMatters.Assemble.Search.Compose
open MobilityMatters.Assemble.Search.Assumptions
open MobilityMatters.Formalization
open MobilityMatters.Survey.Evacuation
open MobilityMatters.Survey.EvacuationPolygons
open MobilityMatters.Survey.EvacuationDisk
open MobilityMatters.Survey.EvacuationDisk.WirelessLower
open MobilityMatters.Survey.EvacuationRows.Polygons
open MobilityMatters.Survey.EvacuationRows.CentroidTwo
open MobilityMatters.Survey.Evacuation.LemmasDiskF2FRuns

local notation "E" => EuclideanSpace ℝ (Fin 2)


/-- The three corners already force this lower bound for two robots. -/
theorem centroid_corner_lower (A : Models.model_triangle_centroid_two_wireless.Algo)
    (hsol : ∀ w, Models.model_triangle_centroid_two_wireless.admits A w →
      Models.model_triangle_centroid_two_wireless.Solves A w) :
    1 + Real.sqrt 3 / 3 ≤ A.val.T := by
  have hadmOld : Admissible Models.parts_triangle_centroid_two_wireless A.val := A.property
  obtain ⟨hk, hstart, hspeed, -, hcomm, -, -, -⟩ := hadmOld
  change A.val.k = 2 at hk
  let inst : Fin 3 → SearchInstance := fun a =>
    polyInstance .triangle A.val.k triangleCentroid (triV a)
  have hwf : ∀ a, WellFormed Models.parts_triangle_centroid_two_wireless (inst a) := fun a =>
    polyInstance_wf (P := Models.parts_triangle_centroid_two_wireless) (Or.inl rfl) rfl hk (by first | exact hk | (change _ = _ at hk; omega))
      ⟨triV_frontier a, rfl, Finset.mem_singleton_self _, rfl⟩ trivial
      (fun h => nomatch h)
  let run : Fin 3 → Fin A.val.k → ℝ → E := fun a => A.val.γ (inst a) A.val.coins
  obtain ⟨a₀, -, hbound⟩ := corner_adversary (k := A.val.k) (by omega) Finset.univ
    Finset.univ_nonempty triV triangleCentroid (ρ := Real.sqrt 3 / 3) (T := A.val.T)
    (by positivity) run
    (fun a _ i => hstart _ (hwf a) _ i)
    (fun a _ i => hspeed _ (hwf a) i)
    (fun a _ => triV_dist_centroid a)
    (by
      intro a _ b _ s hs0 hna hnb i
      by_contra hne
      obtain ⟨j, u, hu0, hus, hfound⟩ :=
        CommOk.found_of_none rfl (hcomm _ _ (hwf a) (hwf b)) (polyInstance_sameShape _ _ _ _ _) A.val.coins i s hne
      rcases hfound with ⟨s', hs'0, hs'u, hs'⟩ | ⟨s', hs'0, hs'u, hs'⟩
      · exact hna j s' hs'0 (by linarith) hs'
      · exact hnb j s' hs'0 (by linarith) hs')
    (by
      intro a _ i
      have h : ∀ i : Fin A.val.k, i.val ∉ (inst a).faulty →
          ∃ t : ℝ, 0 ≤ t ∧ t ≤ A.val.T ∧
            ∃ e ∈ (inst a).exits, A.val.γ (inst a) A.val.coins i t = e :=
        hsol ⟨inst a, hwf a⟩ rfl
      obtain ⟨t, ht0, htT, e, he, het⟩ := h i (by simp [inst, polyInstance, instanceOf])
      have : e = triV a := by simpa [inst, polyInstance] using he
      exact ⟨t, ht0, htT, het.trans this⟩)
  obtain ⟨b, hb⟩ : ∃ b : Fin 3, b ≠ a₀ := ⟨a₀ + 1, by fin_cases a₀ <;> decide⟩
  have := hbound b (Finset.mem_univ _)
  rw [triV_dist a₀ b hb.symm] at this
  linarith

/-- Non-vacuous lower bound in the two-robot model from the three corners. -/
theorem centroid_corner_needs :
    RNeeds Models.model_triangle_centroid_two_wireless (1 + Real.sqrt 3 / 3) := by
  refine RNeeds.of_attained ?_
  intro A hsol
  let w : Models.model_triangle_centroid_two_wireless.World :=
    ⟨polyInstance .triangle 2 triangleCentroid triangleA,
      polyInstance_wf (P := Models.parts_triangle_centroid_two_wireless) (Or.inl rfl) rfl rfl (by norm_num)
        ⟨triangleVertex_mem_frontier.1, rfl, Finset.mem_singleton_self _, rfl⟩ trivial
      (fun h => nomatch h)⟩
  refine ⟨w, ?_⟩
  change 1 + Real.sqrt 3 / 3 ≤ A.val.dist.expect (fun _ => A.val.T)
  rw [SearchDistribution.expect_const]
  exact centroid_corner_lower A hsol

/-- A separated finite set of exits must all be visited in one common prefix. -/
theorem finite_discovery {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (v : ι → E) (ρ d : ℝ) (hρ : 0 < ρ) (hd : 0 < d)
    (hfront : ∀ a, TriangleExit (v a))
    (hcent : ∀ a, ρ ≤ dist triangleCentroid (v a))
    (hsep : ∀ a b, a ≠ b → d ≤ dist (v a) (v b))
    (A : Models.model_triangle_centroid_two_wireless.Algo)
    (hsol : ∀ w, Models.model_triangle_centroid_two_wireless.admits A w →
      Models.model_triangle_centroid_two_wireless.Solves A w) :
    (Fintype.card ι : ℝ) * d ≤ 2 * (A.val.T - ρ + d) := by
  classical
  have hadmOld : Admissible Models.parts_triangle_centroid_two_wireless A.val := A.property
  obtain ⟨hk, hstart, hspeed, -, hcomm, -, -, -⟩ := hadmOld
  change A.val.k = 2 at hk
  let inst : ι → SearchInstance := fun a =>
    polyInstance .triangle A.val.k triangleCentroid (v a)
  have hwf : ∀ a, WellFormed Models.parts_triangle_centroid_two_wireless (inst a) := fun a =>
    polyInstance_wf (P := Models.parts_triangle_centroid_two_wireless) (Or.inl rfl) rfl hk (by first | exact hk | (change _ = _ at hk; omega))
      ⟨hfront a, rfl, Finset.mem_singleton_self _, rfl⟩ trivial
      (fun h => nomatch h)
  let run : ι → Fin A.val.k → ℝ → E := fun a => A.val.γ (inst a) A.val.coins
  have solve : ∀ a i, ∃ t, 0 ≤ t ∧ t ≤ A.val.T ∧ run a i t = v a := by
    intro a i
    have h : ∀ i : Fin A.val.k, i.val ∉ (inst a).faulty →
        ∃ t : ℝ, 0 ≤ t ∧ t ≤ A.val.T ∧
          ∃ e ∈ (inst a).exits, A.val.γ (inst a) A.val.coins i t = e :=
      hsol ⟨inst a, hwf a⟩ rfl
    obtain ⟨t, ht0, htT, e, he, het⟩ := h i (by simp [inst, polyInstance, instanceOf])
    have : e = v a := by simpa [inst, polyInstance] using he
    exact ⟨t, ht0, htT, het.trans this⟩
  have hex : ∀ a, ∃ F : ℝ, 0 ≤ F ∧ (∃ i, run a i F = v a) ∧
      ∀ i t, 0 ≤ t → run a i t = v a → F ≤ t := fun a =>
    team_hit_spec (by omega) (fun i => hspeed _ (hwf a) i) (fun i => by
      obtain ⟨t, ht0, -, ht⟩ := solve a i
      exact ⟨t, ht0, ht⟩)
  choose F hF0 hFhit hFmin using hex
  have hFρ : ∀ a, ρ ≤ F a := by
    intro a
    obtain ⟨i, hi⟩ := hFhit a
    have h := hspeed _ (hwf a) i 0 (F a) le_rfl (hF0 a)
    change dist (run a i 0) (run a i (F a)) ≤ 1 * (F a - 0) at h
    have hs : run a i 0 = triangleCentroid := hstart _ (hwf a) _ i
    rw [hs, hi, one_mul, sub_zero] at h
    exact (hcent a).trans h
  have agree_first : ∀ a b, F a ≤ F b → ∀ i, run a i (F a) = run b i (F a) := by
    intro a b hab i
    apply agree_at_limit (hspeed _ (hwf a) i) (hspeed _ (hwf b) i) (by linarith [hFρ a])
    intro s hs0 hsF
    by_contra hne
    obtain ⟨j, u, hu0, hus, hfound⟩ :=
      CommOk.found_of_none rfl (hcomm _ _ (hwf a) (hwf b)) (polyInstance_sameShape _ _ _ _ _) A.val.coins i s hne
    rcases hfound with ⟨s', hs'0, hs'u, hs'⟩ | ⟨s', hs'0, hs'u, hs'⟩
    · have := hFmin a j s' hs'0 hs'; linarith
    · have := hFmin b j s' hs'0 hs'; linarith
  obtain ⟨q, -, hq⟩ := Finset.exists_max_image (Finset.univ : Finset ι) F Finset.univ_nonempty
  have hFqT : F q ≤ A.val.T := by
    have hi : Nonempty (Fin A.val.k) := ⟨⟨0, by omega⟩⟩
    obtain ⟨t, ht0, htT, ht⟩ := solve q (Classical.choice hi)
    exact (hFmin q _ t ht0 ht).trans htT
  let P : Finset E := Finset.univ.image v
  have hinj : Function.Injective v := by
    intro a b hab
    by_contra hne
    have h := hsep a b hne
    rw [hab, dist_self] at h
    linarith
  have hcard : P.card = Fintype.card ι := by
    simp [P, Finset.card_image_iff.mpr (Set.injOn_of_injective hinj)]
  have hp : P.Nonempty := Finset.univ_nonempty.image v
  have hb := counting_bound_points triangleCentroid ρ (run q)
    (fun i => hstart _ (hwf q) _ i) (fun i => hspeed _ (hwf q) i)
    P hp d hd
    (by
      intro x hx y hy hne
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hy
      exact hsep a b (fun h => hne (by rw [h])))
    (by
      intro x hx
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx
      exact hcent a)
    A.val.T (by linarith [hFρ q])
    (by
      intro x hx
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨i, hi⟩ := hFhit a
      have hle := hq a (Finset.mem_univ a)
      have hag := agree_first a q hle i
      rw [hi] at hag
      exact ⟨i, F a, hF0 a, le_trans hle hFqT, hag.symm⟩)
  rw [hcard, hk] at hb
  simpa using hb

/-- A point on a supporting line of the triangle belongs to its frontier. -/
theorem triangle_frontier_of_support {p : E} (hp : p ∈ unitTriangle)
    (heq : p 1 = 0 ∨ p 1 = Real.sqrt 3 * p 0 ∨
      p 1 = Real.sqrt 3 * (1 - p 0)) : p ∈ frontier unitTriangle := by
  refine ⟨subset_closure hp, ?_⟩
  intro hint
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hint
  obtain ⟨ε, hε, hball⟩ := hint
  rcases heq with h | h | h
  · let q : E := p + !₂[0, -(ε / 2)]
    have hq : q ∈ Metric.ball p ε := by
      rw [Metric.mem_ball, dist_comm]
      change dist p (p + !₂[0, -(ε / 2)]) < ε
      rw [dist_add_unit_y, abs_of_nonpos (by linarith)]
      linarith
    have hq0 := unitTriangle_subset_above q (hball hq)
    dsimp [q] at hq0
    simp only [PiLp.add_apply, coord_vec_y_one, h] at hq0
    linarith
  · let q : E := p + !₂[0, ε / 2]
    have hq : q ∈ Metric.ball p ε := by
      rw [Metric.mem_ball, dist_comm]
      change dist p (p + !₂[0, ε / 2]) < ε
      rw [dist_add_unit_y, abs_of_nonneg (by linarith)]
      linarith
    have hq0 := unitTriangle_subset_left q (hball hq)
    dsimp [q] at hq0
    simp only [PiLp.add_apply, coord_vec_y_zero, coord_vec_y_one, add_zero, h] at hq0
    linarith
  · let q : E := p + !₂[0, ε / 2]
    have hq : q ∈ Metric.ball p ε := by
      rw [Metric.mem_ball, dist_comm]
      change dist p (p + !₂[0, ε / 2]) < ε
      rw [dist_add_unit_y, abs_of_nonneg (by linarith)]
      linarith
    have hq0 := unitTriangle_subset_right q (hball hq)
    dsimp [q] at hq0
    simp only [PiLp.add_apply, coord_vec_y_zero, coord_vec_y_one, add_zero, h] at hq0
    linarith

/-- Equally spaced points on the three oriented sides, excluding each side's endpoint. -/
noncomputable def triangleGrid (n : ℕ) (a : Fin 3 × Fin n) : E :=
  let t : ℝ := (a.2.val : ℝ) / n
  if a.1 = 0 then !₂[t, 0]
  else if a.1 = 1 then !₂[1 - t / 2, Real.sqrt 3 * t / 2]
  else !₂[(1 - t) / 2, Real.sqrt 3 * (1 - t) / 2]

theorem grid_front {n : ℕ} (hn : 0 < n) (a : Fin 3 × Fin n) :
    TriangleExit (triangleGrid n a) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have ht0 : 0 ≤ (a.2.val : ℝ) / n := div_nonneg (Nat.cast_nonneg _) hn'.le
  have ht1 : (a.2.val : ℝ) / n ≤ 1 := by
    apply (div_le_one hn').2
    exact_mod_cast (Nat.le_of_lt a.2.isLt)
  have hs : 0 < Real.sqrt 3 := by positivity
  rcases a with ⟨i, j⟩
  fin_cases i <;> apply triangle_frontier_of_support
  all_goals simp only [triangleGrid, Fin.isValue, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte]
  case «0».heq => left; rfl
  case «1».heq => right; right; simp; ring
  case «2».heq => right; left; simp; ring
  all_goals apply mem_unitTriangle_of_halfplanes <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    nlinarith [mul_nonneg hs.le ht0, mul_nonneg hs.le (sub_nonneg.mpr ht1)]

/-- Every side point is at least the inradius from the centroid. -/
theorem grid_centroid {n : ℕ} (a : Fin 3 × Fin n) :
    yc ≤ dist triangleCentroid (triangleGrid n a) := by
  rcases a with ⟨i, j⟩
  fin_cases i <;> simp only [triangleGrid, Fin.isValue, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte]
  all_goals rw [triangleCentroid, dist_pt]
  all_goals apply Real.le_sqrt_of_sq_le
  all_goals unfold yc
  all_goals
    have hs := sqrt3_sq
    have hs2 : (Real.sqrt 3) ^ 2 * ((j.val : ℝ) / n) ^ 2 = 3 * ((j.val : ℝ) / n) ^ 2 := by rw [sqrt3_sq]
    have hs1 : (Real.sqrt 3) ^ 2 * ((j.val : ℝ) / n) = 3 * ((j.val : ℝ) / n) := by rw [sqrt3_sq]
    nlinarith [sq_nonneg ((j.val : ℝ) / n - 1 / 2)]

/-- Two points on sides meeting at 60 degrees are separated by the grid spacing. -/
theorem grid_quadratic {d x y : ℝ} (hd : 0 ≤ d) (hx : d ≤ x)
    (hy : 0 ≤ y) (hygrid : y = 0 ∨ d ≤ y) : d ^ 2 ≤ x ^ 2 - x * y + y ^ 2 := by
  rcases hygrid with rfl | hy'
  · nlinarith
  · nlinarith [sq_nonneg (x - y), sq_nonneg (x - d), sq_nonneg (y - d)]

/-- Distinct points of the perimeter grid are at least one grid spacing apart. -/
theorem grid_separated {n : ℕ} (hn : 0 < n) (a b : Fin 3 × Fin n) (hne : a ≠ b) :
    1 / (n : ℝ) ≤ dist (triangleGrid n a) (triangleGrid n b) := by
  rcases a with ⟨i, j⟩
  rcases b with ⟨k, l⟩
  set u : ℝ := (j.val : ℝ) / n
  set v : ℝ := (l.val : ℝ) / n
  set d : ℝ := 1 / (n : ℝ)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hd : 0 < d := by dsimp [d]; positivity
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have huend : d ≤ 1 - u := by
    have h : ((j.val : ℝ) + 1) ≤ n := by exact_mod_cast j.isLt
    dsimp [u, d]
    have h' : ((j.val : ℝ) + 1) / n ≤ 1 := (div_le_one hn').2 h
    rw [add_div] at h'
    linarith
  have hvend : d ≤ 1 - v := by
    have h : ((l.val : ℝ) + 1) ≤ n := by exact_mod_cast l.isLt
    dsimp [v, d]
    have h' : ((l.val : ℝ) + 1) / n ≤ 1 := (div_le_one hn').2 h
    rw [add_div] at h'
    linarith
  have hugrid : u = 0 ∨ d ≤ u := by
    by_cases h : j.val = 0
    · left; simp [u, h]
    · right
      have h' : (1 : ℝ) ≤ j.val := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr h)
      exact div_le_div_of_nonneg_right h' hn'.le
  have hvgrid : v = 0 ∨ d ≤ v := by
    by_cases h : l.val = 0
    · left; simp [v, h]
    · right
      have h' : (1 : ℝ) ≤ l.val := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr h)
      exact div_le_div_of_nonneg_right h' hn'.le
  have hdiff : j ≠ l → d ^ 2 ≤ (u - v) ^ 2 := by
    intro hjl
    have hne' : j.val ≠ l.val := fun h => hjl (Fin.ext h)
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · have h : ((j.val : ℝ) + 1) ≤ l.val := by exact_mod_cast hlt
      have h' : d ≤ v - u := by
        dsimp [d, u, v]
        rw [← sub_div]
        exact div_le_div_of_nonneg_right (by linarith) hn'.le
      nlinarith
    · have h : ((l.val : ℝ) + 1) ≤ j.val := by exact_mod_cast hgt
      have h' : d ≤ u - v := by
        dsimp [d, u, v]
        rw [← sub_div]
        exact div_le_div_of_nonneg_right (by linarith) hn'.le
      nlinarith
  have hsame : i = k → d ^ 2 ≤ (u - v) ^ 2 := by
    intro hik
    apply hdiff
    intro hjl
    apply hne
    cases hik
    cases hjl
    rfl
  have hq1 := grid_quadratic hd.le huend hv hvgrid
  have hq2 := grid_quadratic hd.le hvend hu hugrid
  have hs := sqrt3_sq
  have hsu : (Real.sqrt 3) ^ 2 * u = 3 * u := by rw [sqrt3_sq]
  have hsv : (Real.sqrt 3) ^ 2 * v = 3 * v := by rw [sqrt3_sq]
  have hsuu : (Real.sqrt 3) ^ 2 * u ^ 2 = 3 * u ^ 2 := by rw [sqrt3_sq]
  have hsvv : (Real.sqrt 3) ^ 2 * v ^ 2 = 3 * v ^ 2 := by rw [sqrt3_sq]
  have hsuv : (Real.sqrt 3) ^ 2 * (u * v) = 3 * (u * v) := by rw [sqrt3_sq]
  change d ≤ dist (triangleGrid n (i,j)) (triangleGrid n (k,l))
  fin_cases i <;> fin_cases k <;>
    simp only [triangleGrid, Fin.isValue, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte] <;>
    change d ≤ dist _ _ <;> rw [dist_pt] <;> apply Real.le_sqrt_of_sq_le
  all_goals first | (have hsame' := hsame rfl; nlinarith [hq1, hq2]) | nlinarith [hq1, hq2]

/-- With `n` intervals per side, the first discovery deadline is at least
`yc + 3/2 - 1/n`. -/
theorem grid_deadline {n : ℕ} (hn : 0 < n)
    (A : Models.model_triangle_centroid_two_wireless.Algo)
    (hsol : ∀ w, Models.model_triangle_centroid_two_wireless.admits A w →
      Models.model_triangle_centroid_two_wireless.Solves A w) :
    3 / 2 + yc - 1 / n ≤ A.val.T := by
  letI : Nonempty (Fin 3 × Fin n) := ⟨⟨0, ⟨0, hn⟩⟩⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hb := finite_discovery (triangleGrid n) yc (1 / (n : ℝ)) yc_pos (by positivity)
    (grid_front hn) grid_centroid (grid_separated hn) A hsol
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat] at hb
  have hninv : (n : ℝ) * (1 / (n : ℝ)) = 1 := by field_simp
  nlinarith

/-- Every solving algorithm has deadline at least `3/2 + √3/6`. -/
theorem centroid_deadline_lower (A : Models.model_triangle_centroid_two_wireless.Algo)
    (hsol : ∀ w, Models.model_triangle_centroid_two_wireless.admits A w →
      Models.model_triangle_centroid_two_wireless.Solves A w) :
    3 / 2 + Real.sqrt 3 / 6 ≤ A.val.T := by
  by_contra hc
  have hε : 0 < 3 / 2 + yc - A.val.T := by unfold yc; linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (3 / 2 + yc - A.val.T))
  have hn0 : 0 < n := by
    have hpos : 0 < 1 / (3 / 2 + yc - A.val.T) := by positivity
    have : (0 : ℝ) < n := lt_trans hpos hn
    exact_mod_cast this
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hsmall : 1 / (n : ℝ) < 3 / 2 + yc - A.val.T := by
    rw [div_lt_iff₀ hn']
    have h := (div_lt_iff₀ hε).mp hn
    nlinarith
  have hbound := grid_deadline hn0 A hsol
  linarith

/-- The survey's lower bound, over the generated two-robot model. -/
theorem Czyzowicz2015Wireless_triangle_centroid_two_wireless_lower :
    Claims.evacuation.obligation_lb_Czyzowicz2015Wireless_triangle_centroid_two_wireless_0
      Models.model_triangle_centroid_two_wireless
      Models.model_triangle_centroid_two_wireless_assumptions := by
  change RNeeds Models.model_triangle_centroid_two_wireless (3 / 2 + Real.sqrt 3 / 6)
  refine RNeeds.of_attained ?_
  intro A hsol
  let w : Models.model_triangle_centroid_two_wireless.World :=
    ⟨polyInstance .triangle 2 triangleCentroid triangleA,
      polyInstance_wf (P := Models.parts_triangle_centroid_two_wireless) (Or.inl rfl) rfl rfl (by norm_num)
        ⟨triangleVertex_mem_frontier.1, rfl, Finset.mem_singleton_self _, rfl⟩ trivial
      (fun h => nomatch h)⟩
  refine ⟨w, ?_⟩
  change 3 / 2 + Real.sqrt 3 / 6 ≤ A.val.dist.expect (fun _ => A.val.T)
  rw [SearchDistribution.expect_const]
  exact centroid_deadline_lower A hsol

/-- The optimality row: the matching algorithm and the first-discovery lower bound. -/
theorem optimal_time_triangle_centroid_two_wireless :
    Claims.evacuation.obligation_optimal_time_triangle_centroid_two_wireless
      Models.model_triangle_centroid_two_wireless
      Models.model_triangle_centroid_two_wireless_assumptions :=
  ⟨optimal_time_triangle_centroid_two_wireless_upper,
    Czyzowicz2015Wireless_triangle_centroid_two_wireless_lower⟩

/-- A solver exists for every instance it admits. -/
theorem centroid_solver_nonvacuous :
    ∃ A : Models.model_triangle_centroid_two_wireless.Algo,
      (∃ w, Models.model_triangle_centroid_two_wireless.admits A w) ∧
      ∀ w, Models.model_triangle_centroid_two_wireless.admits A w →
        Models.model_triangle_centroid_two_wireless.Solves A w := by
  refine ⟨centroidAlgo, ?_, fun w _ => centroidAlgo_solves w⟩
  exact ⟨CentroidTwo.centroidWorld, rfl⟩

/-- An admitted algorithm has cost zero, strictly below the bound. -/
theorem centroid_smaller_cost :
    ∃ A : Models.model_triangle_centroid_two_wireless.Algo,
      ∃ w, Models.model_triangle_centroid_two_wireless.admits A w ∧
        Models.model_triangle_centroid_two_wireless.cost A w = 0 := by
  let A : Models.model_triangle_centroid_two_wireless.Algo :=
    ⟨idleStrategy 2, idleStrategy_admissible Models.parts_triangle_centroid_two_wireless (show 2 = 2 from rfl) rfl
        (Or.inl rfl) triangle_startIn (Or.inl rfl) Model.Algorithm.Deterministic.admitsCoinFree⟩
  let w : Models.model_triangle_centroid_two_wireless.World :=
    ⟨polyInstance .triangle 2 triangleCentroid triangleA,
      polyInstance_wf (P := Models.parts_triangle_centroid_two_wireless) (Or.inl rfl) rfl rfl (by norm_num)
        ⟨triangleVertex_mem_frontier.1, rfl, Finset.mem_singleton_self _, rfl⟩ trivial
      (fun h => nomatch h)⟩
  refine ⟨A, w, rfl, ?_⟩
  change (idleStrategy 2).dist.expect (fun _ => (idleStrategy 2).T) = 0
  rw [SearchDistribution.expect_const]
  rfl

end MobilityMatters.Survey.EvacuationRows.CentroidTwoLower
