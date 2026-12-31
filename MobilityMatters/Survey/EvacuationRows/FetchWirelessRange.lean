module

public import MobilityMatters.Survey.EvacuationRows.FetchRows
public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-!
# Search-and-fetch with two wireless robots, `2π/3 < α ≤ π` (hub task #7409)

[Georgiou2019SearchFetch] Theorem 2.1 (p. 6) claims the time `1 + π - α + 4 sin (α / 2)` for every known arc
distance `α ∈ [0, π]` of treasure and exit.  `FetchRows.lean` proves it for `α ≤ 2π/3` and refutes it at `α = π`.

**It is false for every `α ∈ [2.7, π]`** (`wireless_range_lower`), for every algorithm.  Let `x` be a search time.
In a run in which nothing is found before `1 + x`, each robot is within `x / 2` of its position at time `1 + x / 2`.
So there are six points `θ + k α / 3`, `k = 0, …, 5`, that no robot has visited by then (`hexagon_far`).  They form
three placements `{k, k + 3}`.  The point of a placement that is found first is the exit; the other one, the
treasure, must be reached by time `M = 1 + π - α + 2 sin (α / 2)`.  If all three are found after `1 + x`, then for two
of them the point found first and one point of the other are within `M - 1 - x` (`PairFind.dist_le`), and for two of
the three placements these are points at distance at least `2 sin (α / 3)`, which is more (`range_numbers`).

**Both searches of Algorithm 1 fail for every `α ∈ (2π/3, π)`, whatever the robots do after the first find.**
* The source's own search for `α > 2π/3` (p. 8, Step 1: antipodal points, same direction): `antipodal_search_fails`.
  The placement: the exit at the arc `x` from the start of the finder, `x` just below `α`, and the treasure at `x - α`.
  The source's analysis assumes `x ≤ π - α` (p. 8).
* The search of `FetchRows.lean`, the source's for `α ≤ 2π/3` (one point, opposite directions):
  `opposite_search_fails`.  The exit is at `x`, just above `π - α`; the treasure can be at `x + α` or at `x - α`; the
  finder is too late for both, and the other robot cannot visit both.

So a proof of the claim for some `α > 2π/3` would need another search.  None exists: the claim is false for every
`α ∈ (2π/3, π]` (`fetchWirelessTwoTimes_lower`, `FetchWirelessTwoTimes.lean`, #7432).

**Worst times**, computed (not proved) on a grid of 3000 search times.  "best": the exit is found first and the robots
then move as well as possible, a lower bound for the search; "Alg. 1": the moves of Algorithm 1, p. 8, with the
candidates that are already searched left out.  The moves of `wireless_upTo` attain the claim for `α ≤ 2π/3`; for
`α > 2π/3` they miss some placements altogether.

| `α` | claim | opposite, best | antipodal, best | Alg. 1 |
|---|---|---|---|---|
| 2.0944 | 5.511 | 5.511 | 5.825 | 5.825 |
| 2.10 | 5.511 | 5.515 | 5.830 | 5.830 |
| 2.20 | 5.506 | 5.582 | 5.889 | 5.889 |
| 2.50 | 5.438 | 5.688 | 6.028 | 6.028 |
| 2.70 | 5.345 | 5.673 | 6.089 | 6.089 |
| 3.00 | 5.132 | 5.462 | 6.136 | 6.136 |

| source | Lean name | status |
|---|---|---|
| [Georgiou2019SearchFetch] Theorem 2.1, p. 6, at one `α ∈ [2.7, π]` | `WirelessRowAt α`, `not_wirelessRowAt` | FALSE; hypotheses `27/10 ≤ α`, `α ≤ π` |
| the same up to `A`, for any `A ≥ 2.7` | `not_wirelessRowUpTo` | FALSE; hypothesis `27/10 ≤ A` |
| the lower bound for one algorithm | `wireless_range_lower` | PROVED (ours); hypotheses: admissible, solves every placement at `α` |
| Algorithm 1, p. 8, for `α > 2π/3`: its search misses the claimed time | `antipodal_search_fails` | PROVED (ours); hypotheses `π/2 < α ≤ π`, the robots follow the search until the first find |
| the opposite search misses the claimed time | `opposite_search_fails` | PROVED (ours); hypotheses `2π/3 < α < π`, the robots follow the search until the first find |
| both hypotheses on the search can be met | `exists_follower_baseline`, `exists_follower_antipodal` | PROVED |
| Theorem 2.1 for `2π/3 < α < 2.7` | — | FALSE, proved later: `fetchWirelessTwoTimes_lower` (`FetchWirelessTwoTimes.lean`, #7432) |
-/

namespace MobilityMatters.Survey.EvacuationRows.FetchWirelessRange

open MobilityMatters.Formalization
open MobilityMatters.Search (SpeedBounded)
open MobilityMatters.Assemble.Search.Fetch
open MobilityMatters.Survey.EvacuationRows.Fetch
open MobilityMatters.Survey.EvacuationDisk (circlePoint dist_circlePoint_sq dist_circlePoint_le)
open MobilityMatters.Techniques.Geometry.UnitCircle (exists_angle)
open MobilityMatters.Survey.EvacuationDisk.WirelessLower (agree_at_limit)
open MobilityMatters.Survey.EvacuationDisk.TwoWireless (sign baseline)
open MobilityMatters.Survey.EvacuationDisk.TwoWireless.Motion
  (baseline_origin baseline_speedBounded norm_baseline_le)
open MobilityMatters.Survey.EvacuationDisk.ThreeSector.Motion
  (norm_circlePoint speedBounded_concat dist_smul_unit)

local notation "Point" => EuclideanSpace ℝ (Fin 2)

/-- Theorem 2.1 of [Georgiou2019SearchFetch] (p. 6) at the arc distance `α`. -/
def WirelessRowAt (α : ℝ) : Prop :=
  RClaimAt wirelessModel Bound.finite Bound.finite Bound.finite
    (fun w => fetchArc w = α) (fun _ => 1 + Real.pi - α + 4 * Real.sin (α / 2))

/-- The row up to `A` is the row at every `α ∈ [0, A]`. -/
theorem wirelessRowUpTo_iff (A : ℝ) :
    WirelessRowUpTo A ↔ ∀ α : ℝ, 0 ≤ α → α ≤ A → WirelessRowAt α := Iff.rfl

/-! ## The first find at a placement -/

/-- Exchanging the treasure and the exit gives a placement. -/
theorem wf_symm {p q : Point} {α : ℝ} (h : (⟨q, p, α⟩ : FetchInstance).WellFormed) :
    (⟨p, q, α⟩ : FetchInstance).WellFormed :=
  ⟨h.2.1, h.1, h.2.2.1, h.2.2.2.1, (dist_comm q p).trans h.2.2.2.2⟩

/-- In the run with the exit `e` and the treasure `t`, robot `i` is at `e` at time `Y`, nothing is visited before,
and some robot is at `t` early enough to carry the treasure to `e` by the claimed time. -/
structure PairFind (A : FetchStrategy) (α : ℝ) (e t : Point) (i : Fin 2) (Y : ℝ) : Prop where
  wf : (⟨t, e, α⟩ : FetchInstance).WellFormed
  nonneg : 0 ≤ Y
  hit : A.γ ⟨t, e, α⟩ i Y = e
  clear : Clear A ⟨t, e, α⟩ Y
  carrier : ∃ r s, Y ≤ s ∧ s ≤ 1 + Real.pi - α + 2 * Real.sin (α / 2) ∧ A.γ ⟨t, e, α⟩ r s = t

/-- An algorithm that meets the claimed time has a first find at every placement, for one of the two labellings. -/
theorem exists_pairFind {A : FetchStrategy} (hA : A.Admissible .wireless) {α : ℝ}
    (hT : A.T α ≤ 1 + Real.pi - α + 4 * Real.sin (α / 2))
    (hS : ∀ w : FetchInstance, w.WellFormed → w.α = α → A.Delivers w (A.T α)) {p q : Point}
    (hw : (⟨q, p, α⟩ : FetchInstance).WellFormed) :
    ∃ i Y, PairFind A α p q i Y ∨ PairFind A α q p i Y := by
  have main : ∀ x y : Point, (⟨y, x, α⟩ : FetchInstance).WellFormed → ∃ Y, 0 ≤ Y ∧
      (∃ j, A.γ ⟨y, x, α⟩ j Y = y ∨ A.γ ⟨y, x, α⟩ j Y = x) ∧ Clear A ⟨y, x, α⟩ Y ∧
      ∃ r s, Y ≤ s ∧ s ≤ 1 + Real.pi - α + 2 * Real.sin (α / 2) ∧ A.γ ⟨y, x, α⟩ r s = y := by
    intro x y hw
    obtain ⟨r, t₁, t₂, h0, h12, h2, hp, -, hq⟩ := hS _ hw rfl
    change A.γ ⟨y, x, α⟩ r t₁ = y at hp
    change A.γ ⟨y, x, α⟩ r t₂ = x at hq
    obtain ⟨Y, hY0, hYhit, hYmin⟩ := exists_first_visit (γ := A.γ ⟨y, x, α⟩)
      (fun j => hA.speedBounded hw j) (p := y) (q := x) ⟨t₁, h0, r, Or.inl hp⟩
    refine ⟨Y, hY0, hYhit, hYmin, r, t₁, ?_, ?_, hp⟩
    · by_contra hlt
      exact (hYmin r t₁ h0 (not_le.mp hlt)).1 hp
    · have h := hA.speedBounded hw r t₁ t₂ h0 h12
      have hd : dist x y = 2 * Real.sin (α / 2) := hw.2.2.2.2
      rw [hp, hq, dist_comm, hd] at h
      linarith
  have hw' := wf_symm hw
  obtain ⟨Y, hY0, ⟨j, hj⟩, hC, hcar⟩ := main p q hw
  rcases hj with hj | hj
  · obtain ⟨Y', hY0', ⟨j', hj'⟩, hC', hcar'⟩ := main q p hw'
    have hYY : Y ≤ Y' := by
      by_contra hlt
      have hlt := not_le.mp hlt
      have hag := agree_of_clear hA hw hw' rfl hY0' (fun i v hv hvY => hC i v hv (hvY.trans hlt))
        hC' j' Y' hY0' le_rfl
      have hc := hC j' Y' hY0' hlt
      rw [hag] at hc
      rcases hj' with h | h
      · exact hc.2 h
      · exact hc.1 h
    have hCY : Clear A ⟨p, q, α⟩ Y := fun i v hv hvY => hC' i v hv (hvY.trans_le hYY)
    have hag := agree_of_clear hA hw hw' rfl hY0 hC hCY j Y hY0 le_rfl
    obtain ⟨r, s, hs, hs', hr⟩ := hcar'
    exact ⟨j, Y, Or.inr ⟨hw', hY0, by rw [← hag]; exact hj, hCY, r, s, hYY.trans hs, hs', hr⟩⟩
  · exact ⟨j, Y, Or.inl ⟨hw, hY0, hj, hC, hcar⟩⟩

/-- **Finds are close.**  Of two finds at times `Y ≤ Y'`, the second after `1 + π - α`: the found points are close if
one robot makes both; otherwise the point found first is close to the treasure of the other placement. -/
theorem PairFind.dist_le {A : FetchStrategy} (hA : A.Admissible .wireless) {α : ℝ} {e t e' t' : Point}
    {i i' : Fin 2} {Y Y' : ℝ} (h : PairFind A α e t i Y) (h' : PairFind A α e' t' i' Y') (hYY : Y ≤ Y')
    (hlate : 1 + Real.pi - α < Y') :
    (i = i' → dist e e' ≤ 1 + Real.pi - α + 2 * Real.sin (α / 2) - Y) ∧
      (i ≠ i' → dist e t' ≤ 1 + Real.pi - α + 2 * Real.sin (α / 2) - Y) := by
  have hag := agree_of_clear hA h.wf h'.wf rfl h.nonneg h.clear
    (fun j v hv hvY => h'.clear j v hv (hvY.trans_le hYY)) i Y h.nonneg le_rfl
  have hi : A.γ ⟨t', e', α⟩ i Y = e := by rw [← hag]; exact h.hit
  obtain ⟨r, s, hs, hs', hr⟩ := h'.carrier
  constructor
  · rintro rfl
    have hd := hA.speedBounded h'.wf i Y Y' h.nonneg hYY
    rw [hi, h'.hit] at hd
    linarith
  · intro hne
    by_cases hri : r = i
    · subst hri
      have hd := hA.speedBounded h'.wf r Y s h.nonneg (hYY.trans hs)
      rw [hi, hr] at hd
      linarith
    · exfalso
      have hri' : r = i' := by omega
      subst hri'
      have hd := hA.speedBounded h'.wf r Y' s h'.nonneg hs
      have hc : dist e' t' = 2 * Real.sin (α / 2) := h'.wf.2.2.2.2
      rw [h'.hit, hr, hc] at hd
      linarith

/-! ## Six points far from both robots -/

/-- `cos x < cos h` for `x` between `h` and `2π - h`. -/
theorem cos_lt_of_mem {h x : ℝ} (h0 : 0 ≤ h) (h1 : h < x) (h2 : x < 2 * Real.pi - h) :
    Real.cos x < Real.cos h := by
  rcases le_total x Real.pi with hx | hx
  · exact Real.cos_lt_cos_of_nonneg_of_le_pi h0 hx h1
  · rw [← Real.cos_two_pi_sub x]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi h0 (by linarith) (by linarith)

/-- An angle with cosine at least `cos h` is within `h` of a multiple of `2π`. -/
theorem exists_turn {h y : ℝ} (h0 : 0 ≤ h) (hy : Real.cos h ≤ Real.cos y) :
    ∃ n : ℤ, |y - n * (2 * Real.pi)| ≤ h := by
  refine ⟨round (y / (2 * Real.pi)), ?_⟩
  obtain ⟨t, ht⟩ : ∃ t, t = y - (round (y / (2 * Real.pi)) : ℤ) * (2 * Real.pi) := ⟨_, rfl⟩
  rw [← ht]
  have hπ := Real.two_pi_pos
  have h1 : |t| ≤ Real.pi := by
    have e : t = (y / (2 * Real.pi) - (round (y / (2 * Real.pi)) : ℤ)) * (2 * Real.pi) := by
      rw [ht, sub_mul, div_mul_cancel₀ _ hπ.ne']
    rw [e, abs_mul, abs_of_pos hπ]
    have h2 := mul_le_mul_of_nonneg_right (abs_sub_round (y / (2 * Real.pi))) hπ.le
    linarith
  have h2 : Real.cos |t| = Real.cos y := by rw [Real.cos_abs, ht, Real.cos_sub_int_mul_two_pi]
  by_contra hlt
  have h3 := Real.cos_lt_cos_of_nonneg_of_le_pi h0 h1 (not_le.mp hlt)
  linarith

/-- **Six points `θ + k α / 3` can be turned away from two arcs of half-width `h`**: put the first arc into the
largest gap; if the second arc covers a point, turn until it just does not. -/
theorem exists_hexagon {α h : ℝ} (h0 : 0 < h) (h1 : 2 * h < α / 3)
    (h2 : 4 * h < 2 * Real.pi - 5 * (α / 3)) (a b : ℝ) :
    ∃ θ : ℝ, ∀ k : ℕ, k ≤ 5 → Real.cos (θ + k * (α / 3) - a) < Real.cos h ∧
      Real.cos (θ + k * (α / 3) - b) < Real.cos h := by
  obtain ⟨g, g0, g1, g2⟩ : ∃ g, h < g ∧ g + h < α / 3 ∧ 3 * g + h < 2 * Real.pi - 5 * (α / 3) := by
    have p1 : 0 < min (α / 3 - 2 * h) (2 * Real.pi - 5 * (α / 3) - 4 * h) :=
      lt_min (by linarith) (by linarith)
    have p2 := min_le_left (α / 3 - 2 * h) (2 * Real.pi - 5 * (α / 3) - 4 * h)
    have p3 := min_le_right (α / 3 - 2 * h) (2 * Real.pi - 5 * (α / 3) - 4 * h)
    exact ⟨h + min (α / 3 - 2 * h) (2 * Real.pi - 5 * (α / 3) - 4 * h) / 4, by linarith, by linarith,
      by linarith⟩
  have hk : ∀ k : ℕ, k ≤ 5 → 0 ≤ (k : ℝ) * (α / 3) ∧ (k : ℝ) * (α / 3) ≤ 5 * (α / 3) := fun k hk =>
    ⟨mul_nonneg (Nat.cast_nonneg k) (by linarith),
      mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by linarith)⟩
  by_cases hb : ∀ k : ℕ, k ≤ 5 → Real.cos (a + g + k * (α / 3) - b) < Real.cos h
  · refine ⟨a + g, fun k hk5 => ⟨?_, hb k hk5⟩⟩
    obtain ⟨k1, k2⟩ := hk k hk5
    exact cos_lt_of_mem h0.le (by linarith) (by linarith)
  · simp only [not_forall, not_lt] at hb
    obtain ⟨k, hk5, hb⟩ := hb
    obtain ⟨n, hn⟩ := exists_turn h0.le hb
    obtain ⟨n1, n2⟩ := abs_le.mp hn
    refine ⟨a + g + (g - (a + g + k * (α / 3) - b - n * (2 * Real.pi))), fun m hm5 => ⟨?_, ?_⟩⟩
    · obtain ⟨k1, k2⟩ := hk m hm5
      exact cos_lt_of_mem h0.le (by linarith) (by linarith)
    · have e : a + g + (g - (a + g + k * (α / 3) - b - n * (2 * Real.pi))) + m * (α / 3) - b =
          g + ((m : ℝ) - k) * (α / 3) + n * (2 * Real.pi) := by ring
      rw [e, Real.cos_add_int_mul_two_pi]
      rcases le_or_gt k m with hkm | hkm
      · have h5 := hk (m - k) (by omega)
        rw [Nat.cast_sub hkm] at h5
        exact cos_lt_of_mem h0.le (by linarith [h5.1]) (by linarith [h5.2])
      · have h5 := hk (k - m) (by omega)
        rw [Nat.cast_sub hkm.le] at h5
        have h6 : 1 * (α / 3) ≤ ((k : ℝ) - m) * (α / 3) := by
          refine mul_le_mul_of_nonneg_right ?_ (by linarith)
          have h7 : (m : ℝ) + 1 ≤ k := by exact_mod_cast hkm
          linarith
        have e' : ((m : ℝ) - k) * (α / 3) = -(((k : ℝ) - m) * (α / 3)) := by ring
        rw [← Real.cos_neg, e']
        exact cos_lt_of_mem h0.le (by linarith) (by linarith [h5.2])

/-- The points of the circle within `ρ < sin h` of `q` are within the angle `h` of the direction of `q`. -/
theorem exists_direction (q : Point) {ρ h : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < Real.sin h) :
    ∃ a : ℝ, ∀ φ : ℝ, Real.cos (φ - a) < Real.cos h → ρ < dist (circlePoint φ) q := by
  obtain ⟨a, r, hr, hq⟩ : ∃ a r : ℝ, 0 ≤ r ∧ q = r • circlePoint a := by
    by_cases h0 : q = 0
    · exact ⟨0, 0, le_rfl, by rw [h0, zero_smul]⟩
    · have hn : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr h0
      have hs : ‖q‖⁻¹ • q ∈ Metric.sphere (0 : Point) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
      obtain ⟨a, -, -, ha⟩ := exists_angle _ hs
      change circlePoint a = ‖q‖⁻¹ • q at ha
      exact ⟨a, ‖q‖, norm_nonneg _, by rw [ha, smul_smul, mul_inv_cancel₀ hn, one_smul]⟩
  refine ⟨a, fun φ hφ => ?_⟩
  have hd : dist (circlePoint φ) q ^ 2 = 1 + r ^ 2 - 2 * r * Real.cos (φ - a) := by
    rw [hq, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq]
    simp only [PiLp.smul_apply, smul_eq_mul, EvacuationDisk.circlePoint_zero,
      EvacuationDisk.circlePoint_one, sq_abs]
    have h1 := Real.cos_sq_add_sin_sq φ
    have h2 := Real.cos_sq_add_sin_sq a
    rw [Real.cos_sub φ a]
    linear_combination h1 + r ^ 2 * h2
  by_contra hlt
  have h4 : dist (circlePoint φ) q ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ dist_nonneg (not_lt.mp hlt) 2
  have h5 : ρ ^ 2 < Real.sin h ^ 2 := pow_lt_pow_left₀ hρ hρ0 two_ne_zero
  have h6 := mul_le_mul_of_nonneg_left hφ.le hr
  nlinarith [Real.sin_sq_add_cos_sq h, sq_nonneg (r - Real.cos h)]

/-- The points at the angles `θ + k α / 3`. -/
noncomputable def hex (θ α : ℝ) (k : ℕ) : Point := circlePoint (θ + k * (α / 3))

/-- The points `k` and `k + 3` are a placement at arc distance `α`. -/
theorem hex_wf (θ : ℝ) {α : ℝ} (h0 : 0 ≤ α) (hπ : α ≤ Real.pi) (k : ℕ) :
    (⟨hex θ α (k + 3), hex θ α k, α⟩ : FetchInstance).WellFormed := by
  refine ⟨norm_circlePoint _, norm_circlePoint _, h0, hπ, ?_⟩
  exact chord_eq (Or.inr (by push_cast; ring)) (by linarith) (by linarith)

/-- Points whose indices differ by `2` or `4` are at distance at least `2 sin (α / 3)`. -/
theorem hex_far {θ α : ℝ} (h0 : 0 ≤ α) (hπ : α ≤ Real.pi) {m n : ℕ}
    (h : n = m + 2 ∨ n = m + 4 ∨ m = n + 2 ∨ m = n + 4) :
    2 * Real.sin (α / 3) ≤ dist (hex θ α m) (hex θ α n) := by
  have h4 : 2 * Real.sin (α / 3) ≤ 2 * Real.sin (2 * (α / 3)) := by
    have h5 := half_le_cos (u := α / 3) (by linarith) (by linarith)
    have h6 : 0 ≤ Real.sin (α / 3) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    rw [Real.sin_two_mul]
    nlinarith
  rcases h with rfl | rfl | rfl | rfl
  · exact (chord_eq (θ := α / 3) (Or.inr (by push_cast; ring)) (by linarith) (by linarith)).ge
  · exact h4.trans
      (chord_eq (θ := 2 * (α / 3)) (Or.inr (by push_cast; ring)) (by linarith) (by linarith)).ge
  · exact (chord_eq (θ := α / 3) (Or.inl (by push_cast; ring)) (by linarith) (by linarith)).ge
  · exact h4.trans
      (chord_eq (θ := 2 * (α / 3)) (Or.inl (by push_cast; ring)) (by linarith) (by linarith)).ge

/-- **Six points far from two positions.** -/
theorem hexagon_far {α ρ h : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < Real.sin h) (h0 : 0 < h) (h1 : 2 * h < α / 3)
    (h2 : 4 * h < 2 * Real.pi - 5 * (α / 3)) (q : Fin 2 → Point) :
    ∃ θ : ℝ, ∀ k : ℕ, k ≤ 5 → ∀ i, ρ < dist (hex θ α k) (q i) := by
  obtain ⟨a, ha⟩ := exists_direction (q 0) hρ0 hρ
  obtain ⟨b, hb⟩ := exists_direction (q 1) hρ0 hρ
  obtain ⟨θ, hθ⟩ := exists_hexagon h0 h1 h2 a b
  exact ⟨θ, fun k hk => Fin.forall_fin_two.mpr ⟨ha _ (hθ k hk).1, hb _ (hθ k hk).2⟩⟩

/-! ## Runs in which nothing is found for a long time -/

/-- Nothing is found before time `1`. -/
theorem clear_one {A : FetchStrategy} (hA : A.Admissible .wireless) {w : FetchInstance}
    (hw : w.WellFormed) : Clear A w 1 := by
  intro j v hv hv1
  have h := hA.speedBounded hw j 0 v le_rfl hv
  rw [hA.start w hw j, dist_zero_left] at h
  constructor
  · intro he
    rw [he, hw.1] at h
    linarith
  · intro he
    rw [he, hw.2.1] at h
    linarith

/-- **A placement far from the robots' positions at time `1 + y / 2` stays unfound until `1 + y / 2 + ρ`.** -/
theorem clear_extend {A : FetchStrategy} (hA : A.Admissible .wireless) {w w' : FetchInstance}
    (hw : w.WellFormed) (hw' : w'.WellFormed) (hα : w.α = w'.α) {y ρ : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ 2 * ρ)
    (hc : Clear A w (1 + y)) (hT : ∀ i, ρ < dist w'.treasure (A.γ w i (1 + y / 2)))
    (hE : ∀ i, ρ < dist w'.exit (A.γ w i (1 + y / 2))) : Clear A w' (1 + y / 2 + ρ) := by
  intro j v hv hvu
  by_contra hno
  have hno' : A.γ w' j v = w'.treasure ∨ A.γ w' j v = w'.exit := by
    by_contra h
    exact hno ⟨fun h1 => h (Or.inl h1), fun h1 => h (Or.inr h1)⟩
  obtain ⟨Y, hY0, ⟨i, hi⟩, hmin⟩ := exists_first_visit (γ := A.γ w')
    (fun j => hA.speedBounded hw' j) (p := w'.treasure) (q := w'.exit) ⟨v, hv, j, hno'⟩
  have hYv : Y ≤ v := by
    by_contra hlt
    exact hno (hmin j v hv (not_le.mp hlt))
  have hY1 : 1 ≤ Y := by
    by_contra hlt
    have h := clear_one hA hw' i Y hY0 (not_le.mp hlt)
    exact hi.elim h.1 h.2
  obtain ⟨e, he, hfar⟩ : ∃ e, A.γ w' i Y = e ∧ ρ < dist e (A.γ w i (1 + y / 2)) := by
    rcases hi with h | h
    · exact ⟨_, h, hT i⟩
    · exact ⟨_, h, hE i⟩
  rcases le_total Y (1 + y) with h | h
  · have hag := agree_of_clear hA hw hw' hα hY0 (fun j v h0 h1 => hc j v h0 (h1.trans_le h)) hmin
      i Y hY0 le_rfl
    rw [he] at hag
    have h1 := hA.speed w hw i Y (1 + y / 2) hY0 (by linarith)
    rw [hag] at h1
    have h2 : |Y - (1 + y / 2)| ≤ y / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  · have hag := agree_of_clear hA hw hw' hα (by linarith : (0 : ℝ) ≤ 1 + y) hc
      (fun j v h0 h1 => hmin j v h0 (h1.trans_le h)) i (1 + y / 2) (by linarith) (by linarith)
    have h1 := hA.speedBounded hw' i (1 + y / 2) Y (by linarith) (by linarith)
    rw [he, ← hag, dist_comm] at h1
    linarith

/-- **Some placement is not found before `1 + 2 ρ (1 - 2⁻ⁿ)`.** -/
theorem exists_clear {A : FetchStrategy} (hA : A.Admissible .wireless) {α ρ h : ℝ} (hα0 : 0 ≤ α)
    (hαπ : α ≤ Real.pi) (hρ0 : 0 ≤ ρ) (hρ : ρ < Real.sin h) (h0 : 0 < h) (h1 : 2 * h < α / 3)
    (h2 : 4 * h < 2 * Real.pi - 5 * (α / 3)) (n : ℕ) :
    ∃ w : FetchInstance, w.WellFormed ∧ w.α = α ∧ Clear A w (1 + 2 * ρ * (1 - (1 / 2 : ℝ) ^ n)) := by
  induction n with
  | zero =>
    refine ⟨_, hex_wf 0 hα0 hαπ 0, rfl, ?_⟩
    have e : 1 + 2 * ρ * (1 - (1 / 2 : ℝ) ^ 0) = 1 := by norm_num
    rw [e]
    exact clear_one hA (hex_wf 0 hα0 hαπ 0)
  | succ n ih =>
    obtain ⟨w, hw, hα, hc⟩ := ih
    have p0 : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
    have p1 : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    obtain ⟨θ, hθ⟩ := hexagon_far hρ0 hρ h0 h1 h2
      (fun i => A.γ w i (1 + 2 * ρ * (1 - (1 / 2 : ℝ) ^ n) / 2))
    have hy0 : 0 ≤ 2 * ρ * (1 - (1 / 2 : ℝ) ^ n) := mul_nonneg (by linarith) (by linarith)
    have hy : 2 * ρ * (1 - (1 / 2 : ℝ) ^ n) ≤ 2 * ρ := by nlinarith
    have h3 := clear_extend hA hw (hex_wf θ hα0 hαπ 0) hα hy0 hy hc
      (fun i => hθ 3 (by norm_num) i) (fun i => hθ 0 (by norm_num) i)
    refine ⟨_, hex_wf θ hα0 hαπ 0, rfl, ?_⟩
    have e : 1 + 2 * ρ * (1 - (1 / 2 : ℝ) ^ n) / 2 + ρ = 1 + 2 * ρ * (1 - (1 / 2 : ℝ) ^ (n + 1)) := by
      rw [pow_succ]; ring
    rw [← e]
    exact h3

/-! ## The numbers -/

/-- **The constants for `α ∈ [2.7, π]`**: the arc `h`, the radius `ρ` and the search time `x`. -/
theorem range_numbers {α : ℝ} (h1 : 27 / 10 ≤ α) (h2 : α ≤ Real.pi) :
    ∃ ρ h x : ℝ, 0 ≤ ρ ∧ ρ < Real.sin h ∧ 0 < h ∧ 2 * h < α / 3 ∧ 4 * h < 2 * Real.pi - 5 * (α / 3) ∧
      Real.pi - α < x ∧ 0 ≤ x ∧ x ≤ 2 * ρ * (1 - (1 / 2 : ℝ) ^ 10) ∧
      Real.pi - α + 2 * Real.sin (α / 2) - x < 2 * Real.sin (α / 3) := by
  have hπ1 := Real.pi_lt_d4
  have hπ2 := Real.pi_gt_d4
  norm_num at hπ1 hπ2
  obtain ⟨ε, hε⟩ : ∃ ε, ε = Real.pi - α := ⟨_, rfl⟩
  obtain rfl : α = Real.pi - ε := by linarith
  have e0 : 0 ≤ ε := by linarith
  have e1 : ε ≤ 4416 / 10000 := by linarith
  refine ⟨2505 / 10000 + 386 / 1000 * ε, 26 / 100 + 416 / 1000 * ε, 5 / 10 + 77 / 100 * ε, by linarith, ?_,
    by linarith, by linarith, by linarith, by linarith, by linarith, by norm_num; linarith, ?_⟩
  · obtain ⟨H, hH⟩ : ∃ H, H = 26 / 100 + 416 / 1000 * ε := ⟨_, rfl⟩
    rw [← hH]
    have a0 : 26 / 100 ≤ H := by linarith
    have a1 : H ≤ 444 / 1000 := by linarith
    have hs := Real.sin_ge_sub_cube (x := H) (by linarith)
    have hq : H ^ 2 ≤ 704 / 1000 * H - 11544 / 100000 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr a0) (sub_nonneg.mpr a1)]
    have hc : H ^ 3 ≤ 3802 / 10000 * H - 812 / 10000 := by
      have hc1 := mul_le_mul_of_nonneg_left hq (by linarith : 0 ≤ H)
      have hc2 : H ^ 3 = H * H ^ 2 := by ring
      nlinarith
    linarith
  · have s1 : Real.sin ((Real.pi - ε) / 2) = 1 - 2 * Real.sin (ε / 4) ^ 2 := by
      rw [show (Real.pi - ε) / 2 = Real.pi / 2 - 2 * (ε / 4) by ring, Real.sin_pi_div_two_sub,
        Real.cos_two_mul]
      linarith [Real.sin_sq_add_cos_sq (ε / 4)]
    have s2 : 249 / 1000 * ε ≤ Real.sin (ε / 4) := by
      have h3 := Real.sin_ge_sub_cube (x := ε / 4) (by linarith)
      have h4 : ε ^ 2 ≤ 2 / 10 := by nlinarith
      have h5 : ε ^ 3 ≤ 2 / 10 * ε := by
        have h6 := mul_le_mul_of_nonneg_left h4 e0
        have h7 : ε ^ 3 = ε * ε ^ 2 := by ring
        linarith
      have h8 : (ε / 4) ^ 3 / 6 = ε ^ 3 / 384 := by ring
      rw [h8] at h3
      linarith
    have s3 : (249 / 1000 * ε) ^ 2 ≤ Real.sin (ε / 4) ^ 2 :=
      pow_le_pow_left₀ (by linarith) s2 2
    have s4 : 2 * Real.sin ((Real.pi - ε) / 3) =
        Real.sqrt 3 * Real.cos (ε / 3) - Real.sin (ε / 3) := by
      rw [show (Real.pi - ε) / 3 = Real.pi / 3 - ε / 3 by ring, Real.sin_sub, Real.sin_pi_div_three,
        Real.cos_pi_div_three]
      ring
    have s5 : (1732 / 1000 : ℝ) ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
    have s6 := Real.one_sub_sq_div_two_le_cos (x := ε / 3)
    have s7 : Real.sin (ε / 3) ≤ ε / 3 := Real.sin_le (by linarith)
    have s8 : 1732 / 1000 * (1 - (ε / 3) ^ 2 / 2) ≤ Real.sqrt 3 * Real.cos (ε / 3) :=
      mul_le_mul s5 s6 (by nlinarith) (Real.sqrt_nonneg _)
    rw [s1, s4]
    nlinarith [sq_nonneg (ε - 4416 / 10000)]

/-! ## The lower bound -/

/-- The index of the found point (`b = false`: the first point) of the placement `j`. -/
abbrev ix (j : ℕ) (b : Bool) : ℕ := cond b (j + 3) j

/-- **Theorem 2.1 of [Georgiou2019SearchFetch] fails at every `α ∈ [2.7, π]`**: every algorithm for two wireless
robots that solves all placements at the arc distance `α` needs more than the claimed time. -/
theorem wireless_range_lower {A : FetchStrategy} (hA : A.Admissible .wireless) {α : ℝ}
    (h1 : 27 / 10 ≤ α) (h2 : α ≤ Real.pi)
    (hS : ∀ w : FetchInstance, w.WellFormed → w.α = α → A.Delivers w (A.T α)) :
    1 + Real.pi - α + 4 * Real.sin (α / 2) < A.T α := by
  by_contra hT
  have hT := not_lt.mp hT
  obtain ⟨ρ, h, x, hρ0, hρ, hh0, hh1, hh2, hx1, hx0, hx2, hR⟩ := range_numbers h1 h2
  have hα0 : 0 ≤ α := by linarith
  obtain ⟨w₀, hw₀, hα₀, hC⟩ := exists_clear hA hα0 h2 hρ0 hρ hh0 hh1 hh2 10
  have hC₀ : Clear A w₀ (1 + x) := fun j v hv hvx => hC j v hv (by linarith)
  have hρx : x ≤ 2 * ρ := by
    norm_num at hx2
    linarith
  obtain ⟨θ, hθ⟩ := hexagon_far hρ0 hρ hh0 hh1 hh2 (fun i => A.γ w₀ i (1 + x / 2))
  -- each of the three placements is found late
  have hlate : ∀ {m n : ℕ} {i : Fin 2} {Y : ℝ}, m ≤ 5 → n ≤ 5 →
      PairFind A α (hex θ α m) (hex θ α n) i Y → 1 + x ≤ Y := by
    intro m n i Y hm hn hf
    by_contra hlt
    have hc := clear_extend hA hw₀ hf.wf hα₀ hx0 hρx hC₀ (fun i => hθ n hn i) (fun i => hθ m hm i)
    exact (hc i Y hf.nonneg (by linarith [not_le.mp hlt])).2 hf.hit
  have hfind : ∀ j : ℕ, j ≤ 2 → ∃ (b : Bool) (i : Fin 2) (Y : ℝ),
      PairFind A α (hex θ α (ix j b)) (hex θ α (ix j (!b))) i Y ∧ 1 + x ≤ Y := by
    intro j hj
    obtain ⟨i, Y, hf | hf⟩ := exists_pairFind hA hT hS (hex_wf θ hα0 h2 j)
    · exact ⟨false, i, Y, hf, hlate (by omega) (by omega) hf⟩
    · exact ⟨true, i, Y, hf, hlate (by omega) (by omega) hf⟩
  -- two finds are close
  have link : ∀ {e t e' t' : Point} {i i' : Fin 2} {Y Y' : ℝ}, PairFind A α e t i Y → 1 + x ≤ Y →
      PairFind A α e' t' i' Y' → 1 + x ≤ Y' →
      (i = i' → dist e e' < 2 * Real.sin (α / 3)) ∧
        (i ≠ i' → dist e t' < 2 * Real.sin (α / 3) ∨ dist t e' < 2 * Real.sin (α / 3)) := by
    intro e t e' t' i i' Y Y' hf hY hf' hY'
    rcases le_total Y Y' with hYY | hYY
    · obtain ⟨l1, l2⟩ := hf.dist_le hA hf' hYY (by linarith)
      exact ⟨fun hi => by linarith [l1 hi], fun hi => Or.inl (by linarith [l2 hi])⟩
    · obtain ⟨l1, l2⟩ := hf'.dist_le hA hf hYY (by linarith)
      refine ⟨fun hi => ?_, fun hi => Or.inr ?_⟩
      · rw [dist_comm]
        linarith [l1 hi.symm]
      · rw [dist_comm]
        linarith [l2 (Ne.symm hi)]
  have far : ∀ {m n : ℕ}, (n = m + 2 ∨ n = m + 4 ∨ m = n + 2 ∨ m = n + 4) →
      ¬ dist (hex θ α m) (hex θ α n) < 2 * Real.sin (α / 3) := fun hmn =>
    not_lt.mpr (hex_far hα0 h2 hmn)
  obtain ⟨b₀, i₀, Y₀, f₀, l₀⟩ := hfind 0 (by norm_num)
  obtain ⟨b₁, i₁, Y₁, f₁, l₁⟩ := hfind 1 (by norm_num)
  obtain ⟨b₂, i₂, Y₂, f₂, l₂⟩ := hfind 2 (by norm_num)
  have h01 : i₀ = i₁ ↔ b₀ = b₁ := by
    have l := link f₀ l₀ f₁ l₁
    constructor
    · intro hi
      have hd := l.1 hi
      cases b₀ <;> cases b₁ <;> first | rfl | exact absurd hd (far (by decide))
    · intro hb
      by_contra hi
      rcases l.2 hi with hd | hd <;> cases b₀ <;> cases b₁ <;>
        first | exact absurd hb (by decide) | exact absurd hd (far (by decide))
  have h12 : i₁ = i₂ ↔ b₁ = b₂ := by
    have l := link f₁ l₁ f₂ l₂
    constructor
    · intro hi
      have hd := l.1 hi
      cases b₁ <;> cases b₂ <;> first | rfl | exact absurd hd (far (by decide))
    · intro hb
      by_contra hi
      rcases l.2 hi with hd | hd <;> cases b₁ <;> cases b₂ <;>
        first | exact absurd hb (by decide) | exact absurd hd (far (by decide))
  have h02 : i₀ = i₂ ↔ b₀ ≠ b₂ := by
    have l := link f₀ l₀ f₂ l₂
    constructor
    · intro hi
      have hd := l.1 hi
      cases b₀ <;> cases b₂ <;> first | exact (by decide) | exact absurd hd (far (by decide))
    · intro hb
      by_contra hi
      rcases l.2 hi with hd | hd <;> cases b₀ <;> cases b₂ <;>
        first | exact absurd rfl hb | exact absurd hd (far (by decide))
  clear f₀ f₁ f₂ link hlate hfind
  cases b₀ <;> cases b₁ <;> cases b₂ <;> simp at h01 h12 h02 <;> omega

/-- **The wireless row is false at every `α ∈ [2.7, π]`.** -/
theorem not_wirelessRowAt {α : ℝ} (h1 : 27 / 10 ≤ α) (h2 : α ≤ Real.pi) : ¬ WirelessRowAt α := by
  intro h
  obtain ⟨⟨A, hA⟩, -, -, -, -, hsol⟩ := h
  have hS : ∀ w : FetchInstance, w.WellFormed → w.α = α → A.Delivers w (A.T α) := by
    intro w hw hα
    have hd : A.Delivers w (A.T w.α) := (hsol ⟨w, hw⟩ trivial hα).1
    rwa [hα] at hd
  have hw := hex_wf 0 (by linarith : 0 ≤ α) h2 0
  have hcost : A.T α ≤ 1 + Real.pi - α + 4 * Real.sin (α / 2) := (hsol ⟨_, hw⟩ trivial rfl).2
  linarith [wireless_range_lower hA h1 h2 hS]

/-- **The wireless row up to `A` is false for every `A ≥ 2.7`.** -/
theorem not_wirelessRowUpTo {A : ℝ} (hA : 27 / 10 ≤ A) : ¬ WirelessRowUpTo A := fun h =>
  not_wirelessRowAt le_rfl (by linarith [Real.pi_gt_three]) (h (27 / 10) (by norm_num) hA)

/-! ## Algorithms with a fixed search -/

/-- At the arc distance `α` the robots of `A` follow the search `S` until the first find. -/
def Follows (A : FetchStrategy) (α : ℝ) (S : Fin 2 → ℝ → Point) : Prop :=
  ∀ w : FetchInstance, w.WellFormed → w.α = α → ∀ v, 0 ≤ v →
    (∀ j u, 0 ≤ u → u < v → S j u ≠ w.treasure ∧ S j u ≠ w.exit) → ∀ j, A.γ w j v = S j v

/-- **The search of Algorithm 1 for `α > 2π/3`** ([Georgiou2019SearchFetch] p. 8, Step 1): the robots walk to two
antipodal points and then along the circle in the same direction. -/
noncomputable def antipodalSearch (j : Fin 2) (t : ℝ) : Point :=
  if t ≤ 1 then t • circlePoint (Real.pi * (j : ℕ)) else circlePoint (Real.pi * (j : ℕ) + (t - 1))

/-- On the circle robot `j` is at the angle `π j + y` at time `1 + y`. -/
theorem antipodal_add (j : Fin 2) {y : ℝ} (hy : 0 ≤ y) :
    antipodalSearch j (1 + y) = circlePoint (Real.pi * (j : ℕ) + y) := by
  unfold antipodalSearch
  rcases hy.eq_or_lt with rfl | hy
  · rw [add_zero, ite_eq_left le_rfl, one_smul, add_zero]
  · rw [ite_eq_right (by linarith), add_sub_cancel_left]

/-- Both robots start at the centre. -/
theorem antipodal_origin (j : Fin 2) : antipodalSearch j 0 = 0 := by
  unfold antipodalSearch
  rw [ite_eq_left zero_le_one, zero_smul]

/-- The search has speed `1`. -/
theorem antipodal_speedBounded (j : Fin 2) : SpeedBounded 1 (antipodalSearch j) := by
  unfold antipodalSearch
  refine speedBounded_concat zero_le_one ?_ ?_ ?_
  · intro s t _ hst
    rw [one_mul, dist_smul_unit (norm_circlePoint _), abs_of_nonpos (sub_nonpos.mpr hst)]
    linarith
  · intro s t _ hst
    have h := dist_circlePoint_le (Real.pi * (j : ℕ) + (s - 1)) (Real.pi * (j : ℕ) + (t - 1))
    rw [show Real.pi * ((j : ℕ) : ℝ) + (s - 1) - (Real.pi * ((j : ℕ) : ℝ) + (t - 1)) = s - t by ring,
      abs_of_nonpos (sub_nonpos.mpr hst)] at h
    rw [one_mul]
    linarith
  · rw [one_smul, sub_self, add_zero]

/-- The search stays in the disk. -/
theorem norm_antipodal_le (j : Fin 2) {t : ℝ} (ht : 0 ≤ t) : ‖antipodalSearch j t‖ ≤ 1 := by
  unfold antipodalSearch
  split_ifs with h
  · rw [norm_smul, norm_circlePoint, mul_one, Real.norm_eq_abs, abs_of_nonneg ht]
    exact h
  · exact (norm_circlePoint _).le

/-- The search visits every point of the circle. -/
theorem antipodal_visits {p : Point} (hp : ‖p‖ = 1) : ∃ j t, 0 ≤ t ∧ antipodalSearch j t = p := by
  obtain ⟨θ, h0, -, hθ⟩ := exists_angle p (mem_sphere_zero_iff_norm.mpr hp)
  change circlePoint θ = p at hθ
  by_cases h : θ ≤ Real.pi
  · refine ⟨0, 1 + θ, by linarith, ?_⟩
    rw [antipodal_add 0 h0, ← hθ]
    simp
  · have h := not_le.mp h
    refine ⟨1, 1 + (θ - Real.pi), by linarith, ?_⟩
    rw [antipodal_add 1 (by linarith), ← hθ]
    simp

/-! ### Such algorithms exist -/

/-- The time of the first find of the search `S`. -/
noncomputable def stopTime (S : Fin 2 → ℝ → Point) (w : FetchInstance) : ℝ :=
  sInf {t | 0 ≤ t ∧ ∃ j, S j t = w.treasure ∨ S j t = w.exit}

/-- The first find: when it is, and that nothing is found before it. -/
theorem stopTime_spec {S : Fin 2 → ℝ → Point} (hS : ∀ j, SpeedBounded 1 (S j)) {w : FetchInstance}
    (hv : ∃ j t, 0 ≤ t ∧ S j t = w.treasure) :
    0 ≤ stopTime S w ∧ (∃ j, S j (stopTime S w) = w.treasure ∨ S j (stopTime S w) = w.exit) ∧
      ∀ j v, 0 ≤ v → v < stopTime S w → S j v ≠ w.treasure ∧ S j v ≠ w.exit := by
  obtain ⟨j₀, t₀, h0, hj₀⟩ := hv
  obtain ⟨Y, hY0, hY, hmin⟩ := exists_first_visit (γ := S) hS (p := w.treasure) (q := w.exit)
    ⟨t₀, h0, j₀, Or.inl hj₀⟩
  have hl : IsLeast {t | 0 ≤ t ∧ ∃ j, S j t = w.treasure ∨ S j t = w.exit} Y := by
    refine ⟨⟨hY0, hY⟩, ?_⟩
    rintro t ⟨ht0, j, hj⟩
    by_contra hlt
    have h := hmin j t ht0 (not_le.mp hlt)
    exact hj.elim h.1 h.2
  have he : stopTime S w = Y := hl.csInf_eq
  rw [he]
  exact ⟨hY0, hY, hmin⟩

/-- The algorithm that follows `S` and stops at the first find. -/
noncomputable def stopFetch (S : Fin 2 → ℝ → Point) : FetchStrategy where
  γ w j t := S j (min t (stopTime S w))
  T _ := 0

/-- If two runs differ, the earlier first find was news. -/
theorem stop_news {S : Fin 2 → ℝ → Point} (hS : ∀ j, SpeedBounded 1 (S j)) {w w' : FetchInstance}
    (hv : ∃ j t, 0 ≤ t ∧ S j t = w.treasure) (hv' : ∃ j t, 0 ≤ t ∧ S j t = w'.treasure)
    (hF : stopTime S w ≤ stopTime S w') {i : Fin 2} {s : ℝ}
    (hne : (stopFetch S).γ w i s ≠ (stopFetch S).γ w' i s) : (stopFetch S).WirelessNews w w' s := by
  obtain ⟨h0, ⟨j, hj⟩, hmin⟩ := stopTime_spec hS hv
  obtain ⟨-, -, hmin'⟩ := stopTime_spec hS hv'
  have hrun : ∀ z k t, t ≤ stopTime S z → (stopFetch S).γ z k t = S k t := by
    intro z k t ht
    change S k (min t (stopTime S z)) = S k t
    rw [min_eq_left ht]
  have hs : stopTime S w < s := by
    by_contra hle
    have hle := not_lt.mp hle
    exact hne (by rw [hrun w i s hle, hrun w' i s (hle.trans hF)])
  have hlt : stopTime S w < stopTime S w' := by
    refine lt_of_le_of_ne hF fun he => hne ?_
    change S i (min s (stopTime S w)) = S i (min s (stopTime S w'))
    rw [he]
  refine ⟨j, stopTime S w, h0, hs.le, fun v _ hv => ?_, fun hobs => ?_⟩
  · rw [hrun w j v hv, hrun w' j v (hv.trans hF)]
  · have hn := hmin' j _ h0 hlt
    have hav : (stopFetch S).TreasureAvailable w (stopTime S w) := by
      intro k v hv hvu
      rw [hrun w k v hvu.le]
      exact (hmin k v hv hvu).1
    have g1 := hrun w j _ le_rfl
    have g2 := hrun w' j _ hF
    rcases hj with hj | hj
    · have h := congrArg Prod.fst hobs
      simp only [FetchStrategy.observe, decide_eq_decide, g1, g2] at h
      exact hn.1 (h.mp ⟨hj, hav⟩).1
    · have h := congrArg Prod.snd hobs
      simp only [FetchStrategy.observe, decide_eq_decide, g1, g2] at h
      exact hn.2 (h.mp hj)

/-- **Every search of speed `1` that visits the whole circle is followed by an admissible algorithm.** -/
theorem exists_follower {S : Fin 2 → ℝ → Point} (hS : ∀ j, SpeedBounded 1 (S j)) (h0 : ∀ j, S j 0 = 0)
    (hn : ∀ j t, 0 ≤ t → ‖S j t‖ ≤ 1) (hv : ∀ p : Point, ‖p‖ = 1 → ∃ j t, 0 ≤ t ∧ S j t = p) :
    ∃ A : FetchStrategy, A.Admissible .wireless ∧ ∀ α, Follows A α S := by
  have hF : ∀ w : FetchInstance, w.WellFormed → 0 ≤ stopTime S w := fun w hw =>
    (stopTime_spec hS (hv _ hw.1)).1
  refine ⟨stopFetch S, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro w hw i
    change S i (min 0 (stopTime S w)) = 0
    rw [min_eq_left (hF w hw), h0]
  · intro w hw i s t hs ht
    change dist (S i (min s (stopTime S w))) (S i (min t (stopTime S w))) ≤ |s - t|
    have hd : ∀ a b, 0 ≤ a → 0 ≤ b → dist (S i a) (S i b) ≤ |a - b| := by
      intro a b ha hb
      rcases le_total a b with h | h
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
        simpa using hS i a b ha h
      · rw [abs_of_nonneg (sub_nonneg.mpr h), dist_comm]
        simpa using hS i b a hb h
    refine (hd _ _ (le_min hs (hF w hw)) (le_min ht (hF w hw))).trans ?_
    refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)]
  · intro w hw i t ht
    exact hn i _ (le_min ht (hF w hw))
  · intro w w' hw hw' _ i s _ hne
    rcases le_total (stopTime S w) (stopTime S w') with h | h
    · exact stop_news hS (hv _ hw.1) (hv _ hw'.1) h hne
    · obtain ⟨j, u, hu0, hus, hag, hobs⟩ := stop_news hS (hv _ hw'.1) (hv _ hw.1) h (Ne.symm hne)
      exact ⟨j, u, hu0, hus, fun v hv hvu => (hag v hv hvu).symm, Ne.symm hobs⟩
  · intro α w hw _ v hv0 hclear j
    obtain ⟨hf0, ⟨k, hk⟩, -⟩ := stopTime_spec hS (hv _ hw.1)
    change S j (min v (stopTime S w)) = S j v
    rw [min_eq_left]
    by_contra hlt
    have h := hclear k _ hf0 (not_le.mp hlt)
    exact hk.elim h.1 h.2

/-- The opposite search is followed by an admissible algorithm. -/
theorem exists_follower_baseline :
    ∃ A : FetchStrategy, A.Admissible .wireless ∧ ∀ α, Follows A α baseline :=
  exists_follower baseline_speedBounded baseline_origin (fun j _ ht => norm_baseline_le j ht)
    fun p hp => by
      obtain ⟨j, t, h0, -, h⟩ := baseline_visits hp
      exact ⟨j, t, h0, h⟩

/-- The antipodal search is followed by an admissible algorithm. -/
theorem exists_follower_antipodal :
    ∃ A : FetchStrategy, A.Admissible .wireless ∧ ∀ α, Follows A α antipodalSearch :=
  exists_follower antipodal_speedBounded antipodal_origin (fun j _ ht => norm_antipodal_le j ht)
    fun _ hp => antipodal_visits hp

/-! ### What a search has not seen -/

/-- Points of the circle at angles that differ by less than a full turn are different. -/
theorem circle_ne {a b : ℝ} (h0 : a - b ≠ 0) (h1 : -(2 * Real.pi) < a - b) (h2 : a - b < 2 * Real.pi) :
    circlePoint a ≠ circlePoint b := by
  intro he
  have h := dist_circlePoint_sq a b
  rw [he, dist_self] at h
  exact h0 ((Real.cos_eq_one_iff_of_lt_of_lt h1 h2).mp (by linarith))

/-- A search that is at the angle `φ j y` at time `1 + y` has not been at the angle `b` before `1 + x`. -/
theorem search_avoids {S : Fin 2 → ℝ → Point} (hS : ∀ j, SpeedBounded 1 (S j)) (h0 : ∀ j, S j 0 = 0)
    {φ : Fin 2 → ℝ → ℝ} (hφ : ∀ j y, 0 ≤ y → S j (1 + y) = circlePoint (φ j y)) {b x : ℝ}
    (h : ∀ j y, 0 ≤ y → y < x →
      φ j y - b ≠ 0 ∧ -(2 * Real.pi) < φ j y - b ∧ φ j y - b < 2 * Real.pi) :
    ∀ j v, 0 ≤ v → v < 1 + x → S j v ≠ circlePoint b := by
  intro j v hv hvx
  rcases lt_or_ge v 1 with h1 | h1
  · intro he
    have hs := hS j 0 v le_rfl hv
    rw [h0, dist_zero_left, he, norm_circlePoint] at hs
    linarith
  · obtain ⟨c1, c2, c3⟩ := h j (v - 1) (by linarith) (by linarith)
    have hp := hφ j (v - 1) (by linarith)
    rw [add_sub_cancel] at hp
    rw [hp]
    exact circle_ne c1 c2 c3

/-- A robot that delivers by the claimed time is at the treasure early. -/
theorem reach_of_delivers {A : FetchStrategy} (hA : A.Admissible .wireless) {w : FetchInstance}
    (hw : w.WellFormed) {d : ℝ} (h : A.Delivers w d) :
    ∃ r s, 0 ≤ s ∧ s + 2 * Real.sin (w.α / 2) ≤ d ∧ A.γ w r s = w.treasure := by
  obtain ⟨r, t₁, t₂, h0, h12, h2, hp, -, hq⟩ := h
  have hs := hA.speedBounded hw r t₁ t₂ h0 h12
  rw [hp, hq, dist_comm, hw.2.2.2.2] at hs
  exact ⟨r, t₁, h0, by linarith, hp⟩

/-- **The antipodal search misses the claimed time for every `α ∈ (π/2, π]`**, whatever the robots do after the
first find.  For `α > 2π/3` it is the search of Algorithm 1 of [Georgiou2019SearchFetch] (p. 8). -/
theorem antipodal_search_fails {A : FetchStrategy} (hA : A.Admissible .wireless) {α : ℝ}
    (h1 : Real.pi / 2 < α) (h2 : α ≤ Real.pi) (hF : Follows A α antipodalSearch) :
    ∃ w : FetchInstance, w.WellFormed ∧ w.α = α ∧
      ¬ A.Delivers w (1 + Real.pi - α + 4 * Real.sin (α / 2)) := by
  have hπ := Real.pi_pos
  -- the slack
  have e := Real.sin_sub_sin (α / 2) (Real.pi / 2 - α / 2)
  rw [Real.sin_pi_div_two_sub, show (α / 2 - (Real.pi / 2 - α / 2)) / 2 = α / 2 - Real.pi / 4 by ring,
    show (α / 2 + (Real.pi / 2 - α / 2)) / 2 = Real.pi / 4 by ring] at e
  have s0 : 0 < Real.sin (α / 2 - Real.pi / 4) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have s1 : Real.sin (α / 2 - Real.pi / 4) < α / 2 - Real.pi / 4 := Real.sin_lt (by linarith)
  have s2 : 0 < Real.cos (Real.pi / 4) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have s3 := Real.cos_le_one (Real.pi / 4)
  have s4 : 0 < Real.sin (α / 2 - Real.pi / 4) * Real.cos (Real.pi / 4) := mul_pos s0 s2
  have s5 : Real.sin (α / 2 - Real.pi / 4) * Real.cos (Real.pi / 4) ≤ Real.sin (α / 2 - Real.pi / 4) := by
    nlinarith
  obtain ⟨ζ, z0, z1, z2⟩ : ∃ ζ, 0 < ζ ∧ ζ < α ∧
      ζ < 2 * α - Real.pi + 2 * Real.cos (α / 2) - 2 * Real.sin (α / 2) := by
    have p1 : 0 < min α (2 * α - Real.pi + 2 * Real.cos (α / 2) - 2 * Real.sin (α / 2)) :=
      lt_min (by linarith) (by linarith)
    have p2 := min_le_left α (2 * α - Real.pi + 2 * Real.cos (α / 2) - 2 * Real.sin (α / 2))
    have p3 := min_le_right α (2 * α - Real.pi + 2 * Real.cos (α / 2) - 2 * Real.sin (α / 2))
    exact ⟨min α (2 * α - Real.pi + 2 * Real.cos (α / 2) - 2 * Real.sin (α / 2)) / 2, by linarith,
      by linarith, by linarith⟩
  obtain ⟨x, hx⟩ : ∃ x, x = α - ζ := ⟨_, rfl⟩
  have hw : (⟨circlePoint (x - α), circlePoint x, α⟩ : FetchInstance).WellFormed :=
    ⟨norm_circlePoint _, norm_circlePoint _, by linarith, h2,
      chord_eq (Or.inl (by ring)) (by linarith) (by linarith)⟩
  refine ⟨_, hw, rfl, fun hD => ?_⟩
  -- nothing is found before the exit at time `1 + x`
  have av : ∀ b, (∀ y, 0 ≤ y → y < x → y - b ≠ 0 ∧ -(2 * Real.pi) < y - b ∧ y - b < 2 * Real.pi) →
      (∀ y, 0 ≤ y → y < x → Real.pi + y - b ≠ 0 ∧ -(2 * Real.pi) < Real.pi + y - b ∧
        Real.pi + y - b < 2 * Real.pi) →
      ∀ j v, 0 ≤ v → v < 1 + x → antipodalSearch j v ≠ circlePoint b := by
    intro b c0 c1
    refine search_avoids antipodal_speedBounded antipodal_origin
      (φ := fun j y => Real.pi * (j : ℕ) + y) (fun j y hy => antipodal_add j hy) ?_
    refine Fin.forall_fin_two.mpr ⟨fun y y0 y1 => ?_, fun y y0 y1 => ?_⟩
    · simpa using c0 y y0 y1
    · simpa using c1 y y0 y1
  have hT := av (x - α)
    (fun y y0 y1 => ⟨by intro h; linarith, by linarith, by linarith⟩)
    (fun y y0 y1 => ⟨by intro h; linarith, by linarith, by linarith⟩)
  have hE := av x
    (fun y y0 y1 => ⟨by intro h; linarith, by linarith, by linarith⟩)
    (fun y y0 y1 => ⟨by intro h; linarith, by linarith, by linarith⟩)
  have hx0 : 0 ≤ x := by linarith
  have hrun : ∀ v, 0 ≤ v → v ≤ 1 + x → ∀ j,
      A.γ ⟨circlePoint (x - α), circlePoint x, α⟩ j v = antipodalSearch j v := fun v v0 v1 =>
    hF _ hw rfl v v0 fun j u u0 u1 => ⟨hT j u u0 (by linarith), hE j u u0 (by linarith)⟩
  obtain ⟨r, s, s0', hs, hr⟩ := reach_of_delivers hA hw hD
  change s + 2 * Real.sin (α / 2) ≤ _ at hs
  change A.γ _ r s = circlePoint (x - α) at hr
  have hsx : 1 + x ≤ s := by
    by_contra hlt
    have hlt := not_le.mp hlt
    rw [hrun s s0' hlt.le] at hr
    exact hT r s s0' hlt hr
  have hd := hA.speedBounded hw r (1 + x) s (by linarith) hsx
  rw [hr, hrun _ (by linarith) le_rfl, antipodal_add r hx0] at hd
  obtain rfl | rfl : r = 0 ∨ r = 1 := by omega
  · have hc : dist (circlePoint (Real.pi * ((0 : Fin 2) : ℕ) + x)) (circlePoint (x - α)) =
        2 * Real.sin (α / 2) :=
      chord_eq (Or.inl (by simp; ring)) (by linarith) (by linarith)
    rw [hc] at hd
    linarith
  · have hc : dist (circlePoint (Real.pi * ((1 : Fin 2) : ℕ) + x)) (circlePoint (x - α)) =
        2 * Real.sin (α / 2 + Real.pi / 2) :=
      chord_eq (Or.inl (by simp; ring)) (by linarith) (by linarith)
    rw [hc, Real.sin_add_pi_div_two] at hd
    linarith

/-! ### The opposite search -/

/-- Two placements with the same exit: the runs agree until a robot of the first run is at one of the treasures. -/
theorem agree_of_quiet {A : FetchStrategy} (hA : A.Admissible .wireless) {w w' : FetchInstance}
    (hw : w.WellFormed) (hw' : w'.WellFormed) (hα : w.α = w'.α) (hE : w.exit = w'.exit) {u : ℝ}
    (hu : 0 ≤ u)
    (h : ∀ j v, 0 ≤ v → v < u → A.γ w j v ≠ w.treasure ∧ A.γ w j v ≠ w'.treasure) (j : Fin 2) :
    A.Agree w w' j u := by
  have hlt : ∀ s, 0 ≤ s → s < u → A.γ w j s = A.γ w' j s := by
    intro s hs hsu
    by_contra hne
    obtain ⟨i, r, hr0, hrs, hag, hobs⟩ := hA.information w w' hw hw' hα j s hs hne
    have h1 := h i r hr0 (hrs.trans_lt hsu)
    have h2 := hag r hr0 le_rfl
    rw [h2] at h1
    exact hobs (by simp [FetchStrategy.observe, h2, h1.1, h1.2, hE])
  intro v hv hvu
  rcases hvu.lt_or_eq with hvu | rfl
  · exact hlt v hv hvu
  · rcases hv.eq_or_lt with h0 | h0
    · rw [← h0, hA.start w hw j, hA.start w' hw' j]
    · exact agree_at_limit (hA.speedBounded hw j) (hA.speedBounded hw' j) h0 hlt

/-- The slack: `2 sin (3α/2 - π) + 2 sin α - 2 sin (α/2) = 4 sin (α/2) cos (α/2) (1 - 2 cos (α/2)) > 0`. -/
theorem opposite_slack {α : ℝ} (h1 : 2 * Real.pi / 3 < α) (h2 : α < Real.pi) :
    ∃ ζ, 0 < ζ ∧ ζ < 3 * α / 2 - Real.pi ∧ ζ < 2 * Real.sin α ∧
      ζ < 2 * Real.sin (3 * α / 2 - Real.pi) + 2 * Real.sin α - 2 * Real.sin (α / 2) := by
  have hπ := Real.pi_pos
  have p1 : 0 < 3 * α / 2 - Real.pi := by linarith
  have p2 : 0 < 2 * Real.sin α := by
    have := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < α) h2
    linarith
  have p3 : 0 < 2 * Real.sin (3 * α / 2 - Real.pi) + 2 * Real.sin α - 2 * Real.sin (α / 2) := by
    have c0 : 0 < Real.cos (α / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have c1 : Real.cos (α / 2) < 1 / 2 := by
      rw [← Real.cos_pi_div_three]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
    have c2 : 0 < Real.sin (α / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have a1 : Real.sin α = 2 * Real.sin (α / 2) * Real.cos (α / 2) := by
      rw [← Real.sin_two_mul]
      congr 1
      ring
    have a2 : Real.sin (3 * α / 2 - Real.pi) =
        -(3 * Real.sin (α / 2) - 4 * Real.sin (α / 2) ^ 3) := by
      rw [Real.sin_sub_pi, ← Real.sin_three_mul]
      congr 2
      ring
    have a3 : 2 * Real.sin (3 * α / 2 - Real.pi) + 2 * Real.sin α - 2 * Real.sin (α / 2) =
        4 * (Real.sin (α / 2) * Real.cos (α / 2)) * (1 - 2 * Real.cos (α / 2)) := by
      rw [a1, a2]
      linear_combination 8 * Real.sin (α / 2) * Real.sin_sq_add_cos_sq (α / 2)
    rw [a3]
    exact mul_pos (mul_pos (by norm_num) (mul_pos c2 c0)) (by linarith)
  obtain ⟨m, hm⟩ : ∃ m, m = min (min (3 * α / 2 - Real.pi) (2 * Real.sin α))
      (2 * Real.sin (3 * α / 2 - Real.pi) + 2 * Real.sin α - 2 * Real.sin (α / 2)) := ⟨_, rfl⟩
  have m0 : 0 < m := by rw [hm]; exact lt_min (lt_min p1 p2) p3
  have m1 : m ≤ 3 * α / 2 - Real.pi := by
    rw [hm]; exact (min_le_left _ _).trans (min_le_left _ _)
  have m2 : m ≤ 2 * Real.sin α := by rw [hm]; exact (min_le_left _ _).trans (min_le_right _ _)
  have m3 : m ≤ 2 * Real.sin (3 * α / 2 - Real.pi) + 2 * Real.sin α - 2 * Real.sin (α / 2) := by
    rw [hm]; exact min_le_right _ _
  exact ⟨m / 2, by linarith, by linarith, by linarith, by linarith⟩

/-- The sine falls by at most `ζ` over a step `ζ`. -/
theorem sin_sub_ge (a : ℝ) {ζ : ℝ} (h : 0 ≤ ζ) : Real.sin a - ζ ≤ Real.sin (a - ζ) := by
  have h1 := Real.abs_sin_sub_sin_le a (a - ζ)
  rw [sub_sub_cancel, abs_of_nonneg h] at h1
  linarith [(abs_le.mp h1).2]

/-- **The opposite search misses the claimed time for every `α ∈ (2π/3, π)`**, whatever the robots do after the
first find.  It is the search of Algorithm 1 of [Georgiou2019SearchFetch] for `α ≤ 2π/3` and of `wireless_upTo`. -/
theorem opposite_search_fails {A : FetchStrategy} (hA : A.Admissible .wireless) {α : ℝ}
    (h1 : 2 * Real.pi / 3 < α) (h2 : α < Real.pi) (hF : Follows A α baseline) :
    ∃ w : FetchInstance, w.WellFormed ∧ w.α = α ∧
      ¬ A.Delivers w (1 + Real.pi - α + 4 * Real.sin (α / 2)) := by
  by_contra hno
  have hD : ∀ w : FetchInstance, w.WellFormed → w.α = α →
      A.Delivers w (1 + Real.pi - α + 4 * Real.sin (α / 2)) := fun w hw ha =>
    by_contra fun h => hno ⟨w, hw, ha, h⟩
  have hπ := Real.pi_pos
  obtain ⟨ζ, z0, z1, z2, z3⟩ := opposite_slack h1 h2
  obtain ⟨x, hx⟩ : ∃ x, x = Real.pi - α + ζ := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by linarith
  have hxα : x < α / 2 := by linarith
  have hwB : (⟨circlePoint (x + α), circlePoint x, α⟩ : FetchInstance).WellFormed :=
    ⟨norm_circlePoint _, norm_circlePoint _, by linarith, h2.le,
      chord_eq (Or.inr (by ring)) (by linarith) (by linarith)⟩
  have hwC : (⟨circlePoint (x - α), circlePoint x, α⟩ : FetchInstance).WellFormed :=
    ⟨norm_circlePoint _, norm_circlePoint _, by linarith, h2.le,
      chord_eq (Or.inl (by ring)) (by linarith) (by linarith)⟩
  have g0 : sign 0 = 1 := by simp [sign]
  have g1 : sign 1 = -1 := by simp [sign]
  -- nothing is found before the exit at time `1 + x`
  have av : ∀ b, (∀ y, 0 ≤ y → y < x → y - b ≠ 0 ∧ -(2 * Real.pi) < y - b ∧ y - b < 2 * Real.pi) →
      (∀ y, 0 ≤ y → y < x → -y - b ≠ 0 ∧ -(2 * Real.pi) < -y - b ∧ -y - b < 2 * Real.pi) →
      ∀ j v, 0 ≤ v → v < 1 + x → baseline j v ≠ circlePoint b := by
    intro b c0 c1
    refine search_avoids baseline_speedBounded baseline_origin
      (φ := fun j y => sign j * y) (fun j y hy => baseline_add j hy) ?_
    refine Fin.forall_fin_two.mpr ⟨fun y y0 y1 => ?_, fun y y0 y1 => ?_⟩
    · simpa only [g0, one_mul] using c0 y y0 y1
    · simpa only [g1, neg_one_mul] using c1 y y0 y1
  have hE := av x
    (fun y y0 y1 => ⟨by intro h; linarith, by linarith, by linarith⟩)
    (fun y y0 y1 => ⟨by intro h; linarith, by linarith, by linarith⟩)
  have hB := av (x + α)
    (fun y y0 y1 => ⟨by intro h; linarith, by linarith, by linarith⟩)
    (fun y y0 y1 => ⟨by intro h; linarith, by linarith, by linarith⟩)
  have hC := av (x - α)
    (fun y y0 y1 => ⟨by intro h; linarith, by linarith, by linarith⟩)
    (fun y y0 y1 => ⟨by intro h; linarith, by linarith, by linarith⟩)
  have runB : ∀ v, 0 ≤ v → v ≤ 1 + x → ∀ j,
      A.γ ⟨circlePoint (x + α), circlePoint x, α⟩ j v = baseline j v := fun v v0 v1 =>
    hF _ hwB rfl v v0 fun j u u0 u1 => ⟨hB j u u0 (by linarith), hE j u u0 (by linarith)⟩
  have runC : ∀ v, 0 ≤ v → v ≤ 1 + x → ∀ j,
      A.γ ⟨circlePoint (x - α), circlePoint x, α⟩ j v = baseline j v := fun v v0 v1 =>
    hF _ hwC rfl v v0 fun j u u0 u1 => ⟨hC j u u0 (by linarith), hE j u u0 (by linarith)⟩
  have q0 : baseline 0 (1 + x) = circlePoint x := by rw [baseline_add 0 hx0, g0, one_mul]
  have q1 : baseline 1 (1 + x) = circlePoint (-x) := by rw [baseline_add 1 hx0, g1, neg_one_mul]
  -- the chords
  have dEB : dist (circlePoint x) (circlePoint (x + α)) = 2 * Real.sin (α / 2) :=
    chord_eq (Or.inr (by ring)) (by linarith) (by linarith)
  have dEC : dist (circlePoint x) (circlePoint (x - α)) = 2 * Real.sin (α / 2) :=
    chord_eq (Or.inl (by ring)) (by linarith) (by linarith)
  have dBC : dist (circlePoint (x + α)) (circlePoint (x - α)) = 2 * Real.sin α :=
    chord_eq (Or.inl (by ring)) (by linarith) h2.le
  have dDB : dist (circlePoint (-x)) (circlePoint (x + α)) = 2 * Real.sin (x + α / 2) :=
    chord_eq (Or.inr (by ring)) (by linarith) (by linarith)
  have dDC : dist (circlePoint (-x)) (circlePoint (x - α)) = 2 * Real.sin (α / 2 - x) :=
    chord_eq (Or.inl (by ring)) (by linarith) (by linarith)
  have cB : Real.sin (α / 2) - ζ ≤ Real.sin (x + α / 2) := by
    have h := sin_sub_ge (α / 2) z0.le
    rwa [← Real.sin_pi_sub (α / 2 - ζ), show Real.pi - (α / 2 - ζ) = x + α / 2 by rw [hx]; ring] at h
  have cC : Real.sin (3 * α / 2 - Real.pi) - ζ ≤ Real.sin (α / 2 - x) := by
    have h := sin_sub_ge (3 * α / 2 - Real.pi) z0.le
    rwa [show 3 * α / 2 - Real.pi - ζ = α / 2 - x by rw [hx]; ring] at h
  -- a robot is at the treasure early, in both runs
  obtain ⟨rB, sB, sB0, sB1, hrB⟩ := reach_of_delivers hA hwB (hD _ hwB rfl)
  obtain ⟨rC, sC, sC0, sC1, hrC⟩ := reach_of_delivers hA hwC (hD _ hwC rfl)
  change sB + 2 * Real.sin (α / 2) ≤ _ at sB1
  change sC + 2 * Real.sin (α / 2) ≤ _ at sC1
  change A.γ _ rB sB = circlePoint (x + α) at hrB
  change A.γ _ rC sC = circlePoint (x - α) at hrC
  -- the first visit to a candidate, the same in both runs
  obtain ⟨Z, hZ0, ⟨i, hi⟩, hmin⟩ := exists_first_visit
    (γ := A.γ ⟨circlePoint (x + α), circlePoint x, α⟩) (fun j => hA.speedBounded hwB j)
    (p := circlePoint (x + α)) (q := circlePoint (x - α)) ⟨sB, sB0, rB, Or.inl hrB⟩
  have hZB : Z ≤ sB := by
    by_contra hlt
    exact (hmin rB sB sB0 (not_le.mp hlt)).1 hrB
  have hZx : 1 + x ≤ Z := by
    by_contra hlt
    have hlt := not_le.mp hlt
    rw [runB Z hZ0 hlt.le] at hi
    exact hi.elim (hB i Z hZ0 hlt) (hC i Z hZ0 hlt)
  have hag := agree_of_quiet hA hwB hwC rfl rfl hZ0 hmin
  have hZC : Z ≤ sC := by
    by_contra hlt
    have hlt := not_le.mp hlt
    have h := hag rC sC sC0 hlt.le
    rw [hrC] at h
    exact (hmin rC sC sC0 hlt).2 h
  have hx1 : (0 : ℝ) ≤ 1 + x := by linarith
  -- the finder is too late
  have nofB : ∀ s, 1 + x ≤ s → s ≤ sB →
      A.γ ⟨circlePoint (x + α), circlePoint x, α⟩ 0 s ≠ circlePoint (x + α) ∧
      A.γ ⟨circlePoint (x + α), circlePoint x, α⟩ 0 s ≠ circlePoint (x - α) := by
    intro s hs hs'
    have hd := hA.speedBounded hwB 0 (1 + x) s hx1 hs
    rw [runB _ hx1 le_rfl, q0] at hd
    constructor
    · intro he
      rw [he, dEB] at hd
      linarith
    · intro he
      rw [he, dEC] at hd
      linarith
  have nofC : ∀ s, 1 + x ≤ s → s ≤ sC →
      A.γ ⟨circlePoint (x - α), circlePoint x, α⟩ 0 s ≠ circlePoint (x - α) := by
    intro s hs hs' he
    have hd := hA.speedBounded hwC 0 (1 + x) s hx1 hs
    rw [runC _ hx1 le_rfl, q0, he, dEC] at hd
    linarith
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · exact hi.elim (nofB Z hZx hZB).1 (nofB Z hZx hZB).2
  have hd := hA.speedBounded hwB 1 (1 + x) Z hx1 hZx
  rw [runB _ hx1 le_rfl, q1] at hd
  rcases hi with hi | hi
  · -- the other robot is at `x + α` first; in the second run it must still go to `x - α`
    rw [hi, dDB] at hd
    obtain rfl | rfl : rC = 0 ∨ rC = 1 := by omega
    · exact nofC sC (hZx.trans hZC) le_rfl hrC
    · have hd' := hA.speedBounded hwC 1 Z sC hZ0 hZC
      rw [← hag 1 Z hZ0 le_rfl, hi, hrC, dBC] at hd'
      linarith
  · -- the other robot is at `x - α` first; in the first run it must still go to `x + α`
    rw [hi, dDC] at hd
    obtain rfl | rfl : rB = 0 ∨ rB = 1 := by omega
    · exact (nofB sB (hZx.trans hZB) le_rfl).1 hrB
    · have hd' := hA.speedBounded hwB 1 Z sB hZ0 hZB
      rw [hi, hrB, dist_comm, dBC] at hd'
      linarith

end MobilityMatters.Survey.EvacuationRows.FetchWirelessRange

#print axioms MobilityMatters.Survey.EvacuationRows.FetchWirelessRange.wireless_range_lower
#print axioms MobilityMatters.Survey.EvacuationRows.FetchWirelessRange.not_wirelessRowUpTo
#print axioms MobilityMatters.Survey.EvacuationRows.FetchWirelessRange.antipodal_search_fails
#print axioms MobilityMatters.Survey.EvacuationRows.FetchWirelessRange.opposite_search_fails
