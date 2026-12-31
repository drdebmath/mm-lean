module

public import MobilityMatters.Assemble.Search.ComposeFacts
public import MobilityMatters.Search.TriangleSides
public import MobilityMatters.Techniques.Trajectories.Hits
public import Mathlib.Analysis.Normed.Affine.AddTorsor
public import Mathlib.Topology.MetricSpace.Thickening
public import MobilityMatters.Survey.EvacuationRows.TriangleGeneralUpper
public import MobilityMatters.Formalization.Bound.Evacuation.TriangleTwoWireless

@[expose] public section

/-!
# The lower bound `(a+b+c)/2` on every non-obtuse triangle (hub task 7978)

[Georgiou2026Triangle] (arXiv 2209.08544), Theorem 1, p. 4, the bound on the best start, proved in
the section "Lower Bounds": by the time `T` two unit-speed robots explore at most the length `2T`
of the boundary, so with `T < (a+b+c)/2` some point is unexplored and the exit is there.  The
argument does not use the start, so the bound holds for **every** start on the boundary, not only
for one start of each value of `startSplitOffset`.

The proof here is a finite form of it.  Take finitely many points of the boundary that are pairwise
at distance at least `δ`, about `(a+b+c)/δ` of them.  Among the runs with the exit at one of these
points, the one whose exit is found last visits all of them by the deadline `T`
(`one_run_visits_all`: before the first discovery the wireless robots cannot distinguish the
exits).  One robot visits at most `T/δ + 1` such points (`separated_card_le`).  With `δ → 0`,
`a + b + c ≤ 2T` (`total_length_le`).

| source | Lean name | status |
|---|---|---|
| the run whose exit is found last visits every candidate exit | `one_run_visits_all` | PROVED |
| `k` unit-speed robots visit at most `k(T/δ+1)` points pairwise `δ` apart | `separated_card_le` | PROVED |
| `k` wireless robots need the time (total length)`/k` for three segments | `total_length_le` | PROVED |
| [Georgiou2026Triangle] Theorem 1, lower bound, from every start | `lower_shapeBound_general` | PROVED |
| [Georgiou2026Triangle] Theorem 1, lower bound, the row | `obligation_lb_Georgiou2026Triangle_triangle_two_wireless_0_at_model` | PROVED |
| the optimality row, with the upper row of `TriangleGeneralUpper.lean` (hub task 7977) | `obligation_optimal_time_triangle_two_wireless_at_model` | PROVED |

The file imports the proof file of the upper row only for the optimality row, which is the pair of
the two bounds.
-/

namespace MobilityMatters.Survey.EvacuationRows.TriangleGeneralLower

open MobilityMatters.Search
open MobilityMatters.Assemble.Search
open MobilityMatters.Assemble.Search.Compose
open MobilityMatters.Assemble.Search.Assumptions
open MobilityMatters.Formalization
open MobilityMatters.Survey.Evacuation
open MobilityMatters.Survey.EvacuationDisk.WirelessLower (team_hit_spec agree_at_limit)

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-! ## 1. One run visits every candidate exit -/

/-- **The run whose exit is found last visits every candidate exit by the deadline**: two runs
agree until one of the two exits is found. -/
theorem one_run_visits_all {k : ℕ} (hk : 0 < k) {ι : Type*} [Finite ι] [Nonempty ι]
    (v : ι → E) (c : E) {T : ℝ} (run : ι → Fin k → ℝ → E)
    (start : ∀ a i, run a i 0 = c) (speed : ∀ a i, SpeedBounded 1 (run a i))
    (agree : ∀ a b s, 0 ≤ s → (∀ j u, 0 ≤ u → u ≤ s → run a j u ≠ v a) →
      (∀ j u, 0 ≤ u → u ≤ s → run b j u ≠ v b) → ∀ i, run a i s = run b i s)
    (solve : ∀ a i, ∃ t, 0 ≤ t ∧ t ≤ T ∧ run a i t = v a) :
    ∃ a₀, ∀ b, ∃ i t, 0 ≤ t ∧ t ≤ T ∧ run a₀ i t = v b := by
  have hex : ∀ a, ∃ F : ℝ, 0 ≤ F ∧ (∃ i, run a i F = v a) ∧
      ∀ i t, 0 ≤ t → run a i t = v a → F ≤ t := fun a =>
    team_hit_spec hk (speed a) (fun i => by
      obtain ⟨t, ht0, -, ht⟩ := solve a i
      exact ⟨t, ht0, ht⟩)
  choose F hF0 hFhit hFmin using hex
  obtain ⟨a₀, hmax⟩ := Finite.exists_max F
  refine ⟨a₀, fun b => ?_⟩
  obtain ⟨i, hi⟩ := hFhit b
  obtain ⟨t, ht0, htT, ht⟩ := solve b i
  refine ⟨i, F b, hF0 b, (hFmin b i t ht0 ht).trans htT, ?_⟩
  rw [← hi]
  rcases (hF0 b).eq_or_lt with h0 | hpos
  · rw [← h0, start, start]
  · refine agree_at_limit (speed a₀ i) (speed b i) hpos fun s hs0 hs => ?_
    refine agree a₀ b s hs0 ?_ ?_ i
    · intro j u hu0 hus hu
      have := hFmin a₀ j u hu0 hu
      linarith [hmax b]
    · intro j u hu0 hus hu
      have := hFmin b j u hu0 hu
      linarith

/-! ## 2. The number of separated points that a team visits -/

/-- **A team of `k` unit-speed robots visits at most `k (T/δ + 1)` points pairwise at distance
at least `δ`** by the time `T`. -/
theorem separated_card_le {k : ℕ} {ι : Type*} [Fintype ι] (v : ι → E) {T δ : ℝ} (hδ : 0 < δ)
    (hT : 0 ≤ T) (γ : Fin k → ℝ → E) (speed : ∀ i, SpeedBounded 1 (γ i))
    (sep : ∀ a b, a ≠ b → δ ≤ dist (v a) (v b))
    (hit : ∀ b, ∃ i t, 0 ≤ t ∧ t ≤ T ∧ γ i t = v b) :
    (Fintype.card ι : ℝ) * δ ≤ k * (T + δ) := by
  choose r t ht0 htT ht using hit
  have hclose : ∀ a b, r a = r b → ⌊t a / δ⌋₊ = ⌊t b / δ⌋₊ → t a ≤ t b → a = b := by
    intro a b hr hfl hab
    by_contra hne
    have h1 := sep a b hne
    have h2 := speed (r a) (t a) (t b) (ht0 a) hab
    rw [ht a, hr, ht b] at h2
    have h3 : t b / δ < ⌊t b / δ⌋₊ + 1 := Nat.lt_floor_add_one _
    have h4 : (⌊t a / δ⌋₊ : ℝ) ≤ t a / δ := Nat.floor_le (div_nonneg (ht0 a) hδ.le)
    rw [hfl] at h4
    have h5 : t b / δ < t a / δ + 1 := by linarith
    rw [div_add_one hδ.ne', div_lt_div_iff_of_pos_right hδ] at h5
    linarith
  let f : ι → Fin k × Fin (⌊T / δ⌋₊ + 1) := fun b =>
    (r b, ⟨⌊t b / δ⌋₊, Nat.lt_succ_of_le
      (Nat.floor_le_floor (div_le_div_of_nonneg_right (htT b) hδ.le))⟩)
  have hf : Function.Injective f := by
    intro a b hab
    have hr : r a = r b := congrArg Prod.fst hab
    have hfl : ⌊t a / δ⌋₊ = ⌊t b / δ⌋₊ := congrArg (fun p => p.2.val) hab
    rcases le_total (t a) (t b) with h | h
    · exact hclose a b hr hfl h
    · exact (hclose b a hr.symm hfl.symm h).symm
  have hcard := Fintype.card_le_of_injective f hf
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hcard
  have hcard' : (Fintype.card ι : ℝ) ≤ k * (⌊T / δ⌋₊ + 1) := by exact_mod_cast hcard
  have hfl : (⌊T / δ⌋₊ : ℝ) * δ ≤ T :=
    (le_div_iff₀ hδ).1 (Nat.floor_le (div_nonneg hT hδ.le))
  calc (Fintype.card ι : ℝ) * δ ≤ k * (⌊T / δ⌋₊ + 1) * δ :=
        mul_le_mul_of_nonneg_right hcard' hδ.le
    _ = k * (⌊T / δ⌋₊ * δ + δ) := by ring
    _ ≤ k * (T + δ) := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg k)

/-! ## 3. The time for three segments -/

/-- Three segments with disjoint interiors are uniformly apart away from their end points. -/
theorem segments_apart (U W : Fin 3 → E)
    (hdisj : ∀ i j, i ≠ j → ∀ s t : ℝ, 0 < s → s < 1 → 0 < t → t < 1 →
      (AffineMap.lineMap (U i) (W i) s : E) ≠ AffineMap.lineMap (U j) (W j) t)
    {η : ℝ} (hη : 0 < η) :
    ∃ d : ℝ, 0 < d ∧ ∀ i j, i ≠ j → ∀ s ∈ Set.Icc η (1 - η), ∀ t ∈ Set.Icc η (1 - η),
      d ≤ dist (AffineMap.lineMap (U i) (W i) s : E) (AffineMap.lineMap (U j) (W j) t) := by
  have hcomp : ∀ i, IsCompact ((fun s : ℝ => (AffineMap.lineMap (U i) (W i) s : E)) ''
      Set.Icc η (1 - η)) := fun i =>
    isCompact_Icc.image (AffineMap.lineMap_continuous (p := U i) (q := W i))
  have hpair : ∀ p : Fin 3 × Fin 3, ∃ d : ℝ, 0 < d ∧ (p.1 ≠ p.2 →
      ∀ s ∈ Set.Icc η (1 - η), ∀ t ∈ Set.Icc η (1 - η),
        d ≤ dist (AffineMap.lineMap (U p.1) (W p.1) s : E)
          (AffineMap.lineMap (U p.2) (W p.2) t)) := by
    rintro ⟨i, j⟩
    by_cases hij : i = j
    · exact ⟨1, one_pos, fun h => absurd hij h⟩
    · have hd : Disjoint ((fun s : ℝ => (AffineMap.lineMap (U i) (W i) s : E)) ''
          Set.Icc η (1 - η)) ((fun s : ℝ => (AffineMap.lineMap (U j) (W j) s : E)) ''
          Set.Icc η (1 - η)) := by
        rw [Set.disjoint_left]
        rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, hst⟩
        exact hdisj i j hij s t (by linarith [hs.1]) (by linarith [hs.2]) (by linarith [ht.1])
          (by linarith [ht.2]) hst.symm
      obtain ⟨d, hd0, hd⟩ := hd.exists_thickenings (hcomp i) (hcomp j).isClosed
      refine ⟨d, hd0, fun _ s hs t ht => ?_⟩
      by_contra hlt
      refine Set.disjoint_left.1 hd
        (Metric.self_subset_thickening hd0 _ (Set.mem_image_of_mem _ hs)) ?_
      exact Metric.mem_thickening_iff.2 ⟨_, Set.mem_image_of_mem _ ht, lt_of_not_ge hlt⟩
  choose d hd0 hd using hpair
  obtain ⟨p, hp⟩ := Finite.exists_min d
  exact ⟨d p, hd0 p, fun i j hij s hs t ht => (hp (i, j)).trans (hd (i, j) hij s hs t ht)⟩

/-- **A team of `k` wireless unit-speed robots needs the time `(L₀ + L₁ + L₂)/k`** when the exit
is on one of three segments of the lengths `L₀, L₁, L₂` with disjoint interiors. -/
theorem total_length_le {k : ℕ} (hk : 0 < k) (U W : Fin 3 → E) (hL : ∀ i, 0 < dist (U i) (W i))
    (hdisj : ∀ i j, i ≠ j → ∀ s t : ℝ, 0 < s → s < 1 → 0 < t → t < 1 →
      (AffineMap.lineMap (U i) (W i) s : E) ≠ AffineMap.lineMap (U j) (W j) t)
    (S : Set E) (hS : ∀ i, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (AffineMap.lineMap (U i) (W i) t : E) ∈ S)
    (c : E) {T : ℝ} (run : E → Fin k → ℝ → E)
    (start : ∀ e ∈ S, ∀ i, run e i 0 = c) (speed : ∀ e ∈ S, ∀ i, SpeedBounded 1 (run e i))
    (agree : ∀ e ∈ S, ∀ e' ∈ S, ∀ s, 0 ≤ s → (∀ j u, 0 ≤ u → u ≤ s → run e j u ≠ e) →
      (∀ j u, 0 ≤ u → u ≤ s → run e' j u ≠ e') → ∀ i, run e i s = run e' i s)
    (solve : ∀ e ∈ S, ∀ i, ∃ t, 0 ≤ t ∧ t ≤ T ∧ run e i t = e) :
    ∑ i, dist (U i) (W i) ≤ k * T := by
  set P : ℝ := ∑ i, dist (U i) (W i) with hP
  have hP0 : 0 < P := Finset.sum_pos (fun i _ => hL i) ⟨0, Finset.mem_univ _⟩
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hT : 0 ≤ T := by
    obtain ⟨t, h0, h1, -⟩ := solve _ (hS 0 0 le_rfl zero_le_one) ⟨0, hk⟩
    exact h0.trans h1
  -- the bound for separated points at distance `δ`, `η` away from the end points
  have main : ∀ η : ℝ, 0 < η → η < 1 / 2 → (1 - 2 * η) * P ≤ k * T := by
    intro η hη hη2
    obtain ⟨d, hd0, hd⟩ := segments_apart U W hdisj hη
    refine le_of_forall_pos_le_add fun ε hε => ?_
    let δ : ℝ := min d (ε / k)
    have hδ : 0 < δ := lt_min hd0 (div_pos hε hk')
    have hδε : k * δ ≤ ε := by
      have : δ ≤ ε / k := min_le_right _ _
      rw [le_div_iff₀ hk'] at this
      linarith
    let N : Fin 3 → ℕ := fun i => ⌊(1 - 2 * η) * dist (U i) (W i) / δ⌋₊
    let ι := Σ i : Fin 3, Fin (N i + 1)
    let par : ι → ℝ := fun q => η + (q.2.val : ℝ) * δ / dist (U q.1) (W q.1)
    have hpar : ∀ q : ι, par q ∈ Set.Icc η (1 - η) := by
      rintro ⟨i, n⟩
      have hLi := hL i
      have h1 : (n.val : ℝ) ≤ (1 - 2 * η) * dist (U i) (W i) / δ := by
        have h2 : (n.val : ℝ) ≤ (N i : ℝ) := by exact_mod_cast Nat.lt_succ_iff.1 n.2
        exact h2.trans (Nat.floor_le (div_nonneg (mul_nonneg (by linarith) hLi.le) hδ.le))
      rw [le_div_iff₀ hδ] at h1
      have h3 : (n.val : ℝ) * δ / dist (U i) (W i) ≤ 1 - 2 * η := (div_le_iff₀ hLi).2 h1
      have h4 : 0 ≤ (n.val : ℝ) * δ / dist (U i) (W i) := by positivity
      exact ⟨by show η ≤ η + _; linarith, by show η + _ ≤ 1 - η; linarith⟩
    let v : ι → E := fun q => AffineMap.lineMap (U q.1) (W q.1) (par q)
    have hvS : ∀ q, v q ∈ S := fun q =>
      hS q.1 _ (by linarith [(hpar q).1]) (by linarith [(hpar q).2])
    have hsep : ∀ q q' : ι, q ≠ q' → δ ≤ dist (v q) (v q') := by
      rintro ⟨i, n⟩ ⟨j, m⟩ hne
      by_cases hij : i = j
      · subst hij
        have hnm : (n.val : ℤ) - m.val ≠ 0 := by
          intro h
          apply hne
          have : n = m := Fin.ext (by omega)
          rw [this]
        have h1 : (1 : ℝ) ≤ |(n.val : ℝ) - m.val| := by
          exact_mod_cast Int.one_le_abs hnm
        have hLi := hL i
        show δ ≤ dist (AffineMap.lineMap (U i) (W i) (η + (n.val : ℝ) * δ / dist (U i) (W i)) : E)
          (AffineMap.lineMap (U i) (W i) (η + (m.val : ℝ) * δ / dist (U i) (W i)))
        rw [dist_lineMap_lineMap, Real.dist_eq,
          show η + (n.val : ℝ) * δ / dist (U i) (W i) - (η + (m.val : ℝ) * δ / dist (U i) (W i)) =
            ((n.val : ℝ) - m.val) * (δ / dist (U i) (W i)) by ring,
          abs_mul, abs_of_pos (div_pos hδ hLi), mul_assoc, div_mul_cancel₀ _ hLi.ne']
        nlinarith
      · exact (min_le_left _ _).trans (hd i j hij _ (hpar ⟨i, n⟩) _ (hpar ⟨j, m⟩))
    have : Nonempty ι := ⟨⟨0, 0⟩⟩
    obtain ⟨q₀, hq₀⟩ := one_run_visits_all hk v c (T := T) (fun q => run (v q))
      (fun q => start _ (hvS q)) (fun q => speed _ (hvS q))
      (fun q q' => agree _ (hvS q) _ (hvS q')) (fun q => solve _ (hvS q))
    have hcard := separated_card_le v hδ hT (run (v q₀)) (speed _ (hvS q₀)) hsep hq₀
    have hN : (1 - 2 * η) * P ≤ (Fintype.card ι : ℝ) * δ := by
      rw [Fintype.card_sigma, hP, Finset.mul_sum, Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Fintype.card_fin, ← div_le_iff₀ hδ]
      push_cast
      exact (Nat.lt_floor_add_one _).le
    calc (1 - 2 * η) * P ≤ k * (T + δ) := hN.trans hcard
      _ = k * T + k * δ := by ring
      _ ≤ k * T + ε := by linarith
  by_contra hlt
  have hgap : 0 < P - k * T := by linarith [lt_of_not_ge hlt]
  have h0 : 0 ≤ k * T := mul_nonneg hk'.le hT
  have hη := main ((P - k * T) / (4 * P)) (by positivity)
    (by rw [div_lt_div_iff₀ (by positivity) two_pos]; linarith)
  have : (1 - 2 * ((P - k * T) / (4 * P))) * P = P - (P - k * T) / 2 := by
    field_simp; ring
  linarith

/-! ## 4. The three sides of the triangle -/

section Sides

variable {a b c : ℝ}

/-- The first end points `A, B, C` of the sides `AB, BC, CA`. -/
noncomputable def sideU (a b c : ℝ) : Fin 3 → E := ![!₂[0, 0], !₂[c, 0], apex a b c]

/-- The second end points `B, C, A` of the sides `AB, BC, CA`. -/
noncomputable def sideW (a b c : ℝ) : Fin 3 → E := ![!₂[c, 0], apex a b c, !₂[0, 0]]

/-- A point of the side `AB`. -/
theorem side_zero (t : ℝ) :
    (AffineMap.lineMap (sideU a b c 0) (sideW a b c 0) t : E) = !₂[t * c, 0] := by
  ext i; fin_cases i <;> simp [sideU, sideW, AffineMap.lineMap_apply]

/-- A point of the side `BC`. -/
theorem side_one (t : ℝ) : (AffineMap.lineMap (sideU a b c 1) (sideW a b c 1) t : E) =
    !₂[c + t * (apexX a b c - c), t * apexY a b c] := by
  ext i; fin_cases i <;> simp [sideU, sideW, apex, AffineMap.lineMap_apply, add_comm]

/-- A point of the side `CA`. -/
theorem side_two (t : ℝ) : (AffineMap.lineMap (sideU a b c 2) (sideW a b c 2) t : E) =
    !₂[(1 - t) * apexX a b c, (1 - t) * apexY a b c] := by
  ext i; fin_cases i <;> simp [sideU, sideW, apex, AffineMap.lineMap_apply] <;> ring

/-- **The points of the three sides are on the boundary.** -/
theorem side_mem_frontier (h : NonObtuseSides a b c) (i : Fin 3) (t : ℝ) (h0 : 0 ≤ t)
    (h1 : t ≤ 1) : (AffineMap.lineMap (sideU a b c i) (sideW a b c i) t : E) ∈
      frontier (canonTriangle a b c) := by
  have hy := apexY_pos h
  have hc := h.c_pos
  fin_cases i
  · show (AffineMap.lineMap (sideU a b c 0) (sideW a b c 0) t : E) ∈ _
    rw [side_zero]
    exact base_mem_frontier h (by positivity) (by nlinarith)
  · show (AffineMap.lineMap (sideU a b c 1) (sideW a b c 1) t : E) ∈ _
    rw [side_one]
    refine mem_frontier_of_exit (v := !₂[apexY a b c, c - apexX a b c]) ?_ ?_
    · rw [mem_canonTriangle h]
      show 0 ≤ t * apexY a b c ∧ apexX a b c * (t * apexY a b c) ≤
        apexY a b c * (c + t * (apexX a b c - c)) ∧
        (c - apexX a b c) * (t * apexY a b c) ≤ apexY a b c * (c - (c + t * (apexX a b c - c)))
      refine ⟨by positivity, ?_, le_of_eq (by ring)⟩
      have : 0 ≤ apexY a b c * (c * (1 - t)) :=
        mul_nonneg hy.le (mul_nonneg hc.le (by linarith))
      linarith
    · intro s hs hmem
      have h3 : (c - apexX a b c) * (t * apexY a b c + s * (c - apexX a b c)) ≤
          apexY a b c * (c - (c + t * (apexX a b c - c) + s * apexY a b c)) :=
        ((mem_canonTriangle h _).1 hmem).2.2
      have : 0 < s * (apexY a b c ^ 2 + (c - apexX a b c) ^ 2) := by positivity
      linarith
  · show (AffineMap.lineMap (sideU a b c 2) (sideW a b c 2) t : E) ∈ _
    rw [side_two]
    refine mem_frontier_of_exit (v := !₂[-apexY a b c, apexX a b c]) ?_ ?_
    · rw [mem_canonTriangle h]
      show 0 ≤ (1 - t) * apexY a b c ∧ apexX a b c * ((1 - t) * apexY a b c) ≤
        apexY a b c * ((1 - t) * apexX a b c) ∧
        (c - apexX a b c) * ((1 - t) * apexY a b c) ≤ apexY a b c * (c - (1 - t) * apexX a b c)
      refine ⟨mul_nonneg (by linarith) hy.le, le_of_eq (by ring), ?_⟩
      have : 0 ≤ apexY a b c * (c * t) := by positivity
      linarith
    · intro s hs hmem
      have h2 : apexX a b c * ((1 - t) * apexY a b c + s * apexX a b c) ≤
          apexY a b c * ((1 - t) * apexX a b c + s * -apexY a b c) :=
        ((mem_canonTriangle h _).1 hmem).2.1
      have : 0 < s * (apexY a b c ^ 2 + apexX a b c ^ 2) := by positivity
      linarith

/-- **The sides have disjoint interiors.** -/
theorem sides_disjoint (h : NonObtuseSides a b c) (i j : Fin 3) (hij : i ≠ j) (s t : ℝ)
    (hs0 : 0 < s) (hs1 : s < 1) (ht0 : 0 < t) (ht1 : t < 1) :
    (AffineMap.lineMap (sideU a b c i) (sideW a b c i) s : E) ≠
      AffineMap.lineMap (sideU a b c j) (sideW a b c j) t := by
  have hy := apexY_pos h
  have hc := h.c_pos
  have h01 : ∀ s t : ℝ, 0 < t → (AffineMap.lineMap (sideU a b c 0) (sideW a b c 0) s : E) ≠
      AffineMap.lineMap (sideU a b c 1) (sideW a b c 1) t := by
    intro s t ht he
    rw [side_zero, side_one] at he
    have h1 : (0 : ℝ) = t * apexY a b c := congrArg (fun p : E => p 1) he
    exact (mul_pos ht hy).ne h1
  have h02 : ∀ s t : ℝ, t < 1 → (AffineMap.lineMap (sideU a b c 0) (sideW a b c 0) s : E) ≠
      AffineMap.lineMap (sideU a b c 2) (sideW a b c 2) t := by
    intro s t ht he
    rw [side_zero, side_two] at he
    have h1 : (0 : ℝ) = (1 - t) * apexY a b c := congrArg (fun p : E => p 1) he
    exact (mul_pos (by linarith) hy).ne h1
  have h12 : ∀ s t : ℝ, s < 1 → (AffineMap.lineMap (sideU a b c 1) (sideW a b c 1) s : E) ≠
      AffineMap.lineMap (sideU a b c 2) (sideW a b c 2) t := by
    intro s t hs he
    rw [side_one, side_two] at he
    have h0 : c + s * (apexX a b c - c) = (1 - t) * apexX a b c :=
      congrArg (fun p : E => p 0) he
    have h1 : s * apexY a b c = (1 - t) * apexY a b c := congrArg (fun p : E => p 1) he
    have h2 : s = 1 - t := mul_right_cancel₀ hy.ne' h1
    rw [← h2] at h0
    have : 0 < c * (1 - s) := mul_pos hc (by linarith)
    linarith
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact h01 s t ht0
  · exact h02 s t ht1
  · exact (h01 t s hs0).symm
  · exact absurd rfl hij
  · exact h12 s t hs1
  · exact (h02 t s hs1).symm
  · exact (h12 t s ht1).symm
  · exact absurd rfl hij

/-- The lengths of the sides `AB, BC, CA` are `c, a, b`. -/
theorem side_lengths (h : NonObtuseSides a b c) :
    dist (sideU a b c 0) (sideW a b c 0) = c ∧ dist (sideU a b c 1) (sideW a b c 1) = a ∧
      dist (sideU a b c 2) (sideW a b c 2) = b :=
  ⟨dist_A_B h, dist_B_apex h, (dist_comm _ _).trans (dist_A_apex h)⟩

end Sides

/-! ## 5. The rows -/

/-- **[Georgiou2026Triangle] Theorem 1 (lower bound), from every start**: the time of an algorithm
that solves its instances is at least `(a+b+c)/2` on every non-obtuse triangle and from every
start on its boundary. -/
theorem lower_shapeBound_general (alg : Models.model_triangle_two_wireless.Algo)
    (hsol : ∀ w : Models.model_triangle_two_wireless.World,
      Models.model_triangle_two_wireless.admits alg w →
        Models.model_triangle_two_wireless.Solves alg w)
    (w₀ : Models.model_triangle_two_wireless.World)
    (hw₀ : Models.model_triangle_two_wireless.admits alg w₀) :
    ((triSides w₀.1.domain).1 + (triSides w₀.1.domain).2.1 + (triSides w₀.1.domain).2.2) / 2 ≤
      alg.1.shapeBound w₀.1.domain w₀.1.start := by
  obtain ⟨hk, hstart, hspeed, -, hcomm, -, -, -⟩ := alg.2
  have hk2 : alg.1.k = 2 := hk
  have hwf₀ : WellFormed Models.parts_triangle_two_wireless w₀.1 := w₀.2
  have hfaulty : w₀.1.faulty = ∅ :=
    Finset.card_eq_zero.mp (Nat.le_zero.mp hwf₀.card_faulty)
  obtain ⟨hs, hD⟩ := Family.Domain.TriangleBoundaryGeneral.sides_spec hwf₀.2.2.1
  let inst : E → SearchInstance := fun e => { w₀.1 with hidden := e, exits := {e} }
  have hwf : ∀ e ∈ frontier w₀.1.domain, WellFormed Models.parts_triangle_two_wireless (inst e) := by
    intro e he
    obtain ⟨h1, -, ⟨⟨hshape, hst, -⟩, -, hsides⟩, h4, h5, h6, h7, -⟩ := hwf₀
    refine ⟨h1, ?_, ⟨⟨hshape, hst, he⟩, Finset.mem_singleton_self _, hsides⟩, h4, h5, h6, h7, ?_⟩
    · show ({e} : Finset E).card = 1
      simp
    · exact fun h => nomatch h
  have key := total_length_le (k := alg.1.k) (by omega)
    (sideU (triSides w₀.1.domain).1 (triSides w₀.1.domain).2.1 (triSides w₀.1.domain).2.2)
    (sideW (triSides w₀.1.domain).1 (triSides w₀.1.domain).2.1 (triSides w₀.1.domain).2.2)
    (by
      obtain ⟨h0, h1, h2⟩ := side_lengths hs
      intro i
      fin_cases i
      · exact h0.symm ▸ hs.c_pos
      · exact h1.symm ▸ hs.a_pos
      · exact h2.symm ▸ hs.b_pos)
    (sides_disjoint hs) (frontier w₀.1.domain)
    (fun i t h0 h1 => by
      have := side_mem_frontier hs i t h0 h1
      rwa [← hD] at this)
    w₀.1.start (T := alg.1.shapeBound w₀.1.domain w₀.1.start)
    (fun e => alg.1.γ (inst e) alg.1.coins)
    (fun e he j => hstart _ (hwf e he) _ j)
    (fun e he j => hspeed _ (hwf e he) j)
    (by
      intro e he e' he' s _ hni hnj r
      by_contra hne
      obtain ⟨l, u, -, hus, hfound⟩ :=
        CommOk.found_of_none rfl (hcomm _ _ (hwf e he) (hwf e' he')) (by simp [SameShape, inst])
          alg.1.coins r s hne
      rcases hfound with ⟨s', hs'0, hs'u, hs'⟩ | ⟨s', hs'0, hs'u, hs'⟩
      · exact hni l s' hs'0 (by linarith) hs'
      · exact hnj l s' hs'0 (by linarith) hs')
    (by
      intro e he r
      have h : ∀ r : Fin alg.1.k, r.val ∉ (inst e).faulty →
          ∃ t : ℝ, 0 ≤ t ∧ t ≤ alg.1.shapeBound w₀.1.domain w₀.1.start ∧
            ∃ x ∈ (inst e).exits, alg.1.γ (inst e) alg.1.coins r t = x :=
        hsol ⟨inst e, hwf e he⟩ hw₀
      obtain ⟨t, ht0, htT, x, hx, hxt⟩ := h r (by simp [inst, hfaulty])
      have : x = e := by simpa [inst] using hx
      exact ⟨t, ht0, htT, hxt.trans this⟩)
  obtain ⟨h0, h1, h2⟩ := side_lengths hs
  rw [Fin.sum_univ_three, h0, h1, h2, hk2] at key
  push_cast at key
  linarith

/-- **[Georgiou2026Triangle] Theorem 1 (lower bound)**: `(a+b+c)/2` on every non-obtuse triangle,
for every value of `(a, b, c, startSplitOffset)`, exactly as generated. -/
theorem obligation_lb_Georgiou2026Triangle_triangle_two_wireless_0_at_model :
    Claims.evacuation.obligation_lb_Georgiou2026Triangle_triangle_two_wireless_0_at_model := by
  intro alg hsol w₀ hw₀ _ ε hε
  refine ⟨w₀, hw₀, rfl, ?_⟩
  have h1 := lower_shapeBound_general alg hsol w₀ hw₀
  have h2 : Models.model_triangle_two_wireless.cost alg w₀ =
      alg.1.shapeBound w₀.1.domain w₀.1.start := by
    show alg.1.dist.expect (fun _ => measureOf Models.parts_triangle_two_wireless alg.1 w₀.1) = _
    rw [SearchDistribution.expect_const]
    rfl
  rw [h2]
  show ((triSides w₀.1.domain).1 + (triSides w₀.1.domain).2.1 + (triSides w₀.1.domain).2.2) / 2
    - ε ≤ _
  linarith

/-- **The optimality row**: the time `(a+b+c)/2` is tight when the algorithm chooses the start,
exactly as generated: the upper row (hub task 7977) and the lower row. -/
theorem obligation_optimal_time_triangle_two_wireless_at_model :
    Claims.evacuation.obligation_optimal_time_triangle_two_wireless_at_model :=
  ⟨TriangleGeneralUpper.obligation_Georgiou2026Triangle_triangle_two_wireless_1_at_model,
    obligation_lb_Georgiou2026Triangle_triangle_two_wireless_0_at_model⟩

#print axioms obligation_lb_Georgiou2026Triangle_triangle_two_wireless_0_at_model
#print axioms obligation_optimal_time_triangle_two_wireless_at_model

end MobilityMatters.Survey.EvacuationRows.TriangleGeneralLower
