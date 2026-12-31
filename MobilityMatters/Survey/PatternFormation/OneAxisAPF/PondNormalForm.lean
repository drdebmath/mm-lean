module

public import MobilityMatters.Survey.PatternFormation.OneAxisAPF.PondDesign
public import MobilityMatters.Survey.PatternFormation.Shared.DistSqCoordinates

@[expose] public section

/-!
# Every duplicate-free pattern with two points has a normal form

Hub task 6944: obligation 1 (`NormalFormObl`) of the design in `PondDesign.lean` (hub task 6924).
The normal form belongs to **our own (repaired) program in the spirit of Algorithm Pond**
([Flocchini2008Arbitrary] §5.2, pp. 425-434), *not* to the printed one.  A pattern may be replaced
by a rotated copy because similarity allows "translation, rotation, scaling, or flipping"
([Flocchini2008Arbitrary] p. 416; `Specs.IsSimilarity`).

**Proof.**  Map `(x, y)` to `(σ (x - m y), y + m x)` with `σ = 1` or `σ = -1` (`turn`): a rotation
and scaling by `√(1 + m²)`, followed for `σ = -1` by the exchange of East and West.  For each pair of
distinct points at most one `m` gives equal ordinates and at most one gives equal abscissae.  So some
`m` gives neither, for all pairs of the finite pattern.  Then the bottom and the top image have
different abscissae, and `σ` puts the bottom one on the left.

| source | Lean name | status |
|---|---|---|
| the map is a similarity, [Flocchini2008Arbitrary] p. 416 | `turn_isSimilarity` | PROVED (hypothesis: `σ * σ = 1`) |
| coordinates of the map | `turn_apply0`, `turn_apply1` | PROVED (no hypothesis) |
| own: the lowest point has rank `0` | `abF_bottom` | PROVED (hypotheses: distinct ordinates, `B` lowest) |
| own: the highest point has rank `card - 1` | `abF_top` | PROVED (hypotheses: distinct ordinates, no repeated point, `T` highest) |
| own: a slope that separates all ordinates and all abscissae | `exists_slope` | PROVED (no hypothesis) |
| own: obligation 1 of hub task 6924 | `normalFormObl` | PROVED (no hypothesis; `NormalFormObl` itself assumes `F.Nodup` and `2 ≤ F.card`) |

No survey row is booked by this file.
-/

namespace MobilityMatters.Survey.PatternFormation.OneAxisAPF

open Classical MobilityMatters.Plane

namespace PondDesign

open Pod Shared

/-- The rotation and scaling `(x, y) ↦ (x - m y, y + m x)`, with the abscissa multiplied by `σ`
(`σ = -1` exchanges East and West). -/
noncomputable def turn (σ m : ℝ) (p : P) : P := pt (σ * (p 0 - m * p 1)) (p 1 + m * p 0)

/-- The abscissa of `turn σ m p`. -/
theorem turn_apply0 (σ m : ℝ) (p : P) : turn σ m p 0 = σ * (p 0 - m * p 1) := by
  unfold turn
  exact pt_apply0 _ (p 1 + m * p 0)

/-- The ordinate of `turn σ m p`. -/
theorem turn_apply1 (σ m : ℝ) (p : P) : turn σ m p 1 = p 1 + m * p 0 := by
  unfold turn
  exact pt_apply1 (σ * (p 0 - m * p 1)) _

/-- The map `turn` is a similarity of ratio `√(1 + m²)`. -/
theorem turn_isSimilarity {σ : ℝ} (hσ : σ * σ = 1) (m : ℝ) : Specs.IsSimilarity (turn σ m) := by
  have hm : (0 : ℝ) < 1 + m ^ 2 := by positivity
  refine ⟨√(1 + m ^ 2), Real.sqrt_pos.mpr hm, fun x y => ?_⟩
  refine (sq_eq_sq₀ dist_nonneg (by positivity)).mp ?_
  rw [mul_pow, Real.sq_sqrt hm.le, dist_sq_coordinates, dist_sq_coordinates]
  rw [turn_apply0, turn_apply0, turn_apply1, turn_apply1]
  linear_combination ((x 0 - m * x 1) - (y 0 - m * y 1)) ^ 2 * hσ

/-- With pairwise distinct ordinates, `abF G 0` is the abscissa of the lowest point. -/
theorem abF_bottom {G : Multiset P} (hd : ∀ p ∈ G, ∀ q ∈ G, p 1 = q 1 → p = q) {B : P}
    (hB : B ∈ G) (hmin : ∀ v ∈ G, B 1 ≤ v 1) : abF G 0 = B 0 := by
  have h : ∃ q, q ∈ G ∧ (G.filter (fun v => v 1 < q 1)).card = 0 :=
    ⟨B, hB, by
      rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
      exact fun v hv => not_lt.mpr (hmin v hv)⟩
  unfold abF
  rw [dite_eq_left h]
  obtain ⟨hq, hc⟩ := choose_spec h
  rw [Multiset.card_eq_zero, Multiset.filter_eq_nil] at hc
  rw [hd _ hq _ hB (le_antisymm (not_lt.mp (hc B hB)) (hmin _ hq))]

/-- With pairwise distinct ordinates and no repeated point, `abF G (G.card - 1)` is the abscissa of
the highest point. -/
theorem abF_top {G : Multiset P} (hd : ∀ p ∈ G, ∀ q ∈ G, p 1 = q 1 → p = q) (hnd : G.Nodup)
    {T : P} (hT : T ∈ G) (hmax : ∀ v ∈ G, v 1 ≤ T 1) : abF G (G.card - 1) = T 0 := by
  have hcard : (G.erase T).card = G.card - 1 := by
    rw [Multiset.card_erase_of_mem hT, Nat.pred_eq_sub_one]
  have h : ∃ q, q ∈ G ∧ (G.filter (fun v => v 1 < q 1)).card = G.card - 1 := by
    refine ⟨T, hT, ?_⟩
    rw [← hcard, hnd.erase_eq_filter]
    refine congrArg _ (Multiset.filter_congr fun v hv => ⟨?_, fun hne => ?_⟩)
    · rintro hlt rfl
      exact lt_irrefl _ hlt
    · exact lt_of_le_of_ne (hmax v hv) fun he => hne (hd v hv T hT he)
  unfold abF
  rw [dite_eq_left h]
  obtain ⟨hq, hc⟩ := choose_spec h
  set q := choose h
  by_contra hne
  have hqT : q 1 < T 1 :=
    lt_of_le_of_ne (hmax q hq) fun he => hne (by rw [hd q hq T hT he])
  have hle : G.filter (fun v => v 1 < q 1) ≤ (G.erase T).erase q := by
    refine (Multiset.le_iff_subset (hnd.filter _)).mpr fun v hv => ?_
    obtain ⟨hv, hlt⟩ := Multiset.mem_filter.mp hv
    refine ((hnd.erase T).mem_erase_iff).mpr ⟨?_, hnd.mem_erase_iff.mpr ⟨?_, hv⟩⟩
    · rintro rfl
      exact lt_irrefl _ hlt
    · rintro rfl
      exact lt_asymm hqT hlt
  have hmem : q ∈ G.erase T :=
    hnd.mem_erase_iff.mpr ⟨fun he => hne (by rw [he]), hq⟩
  have h1 := Multiset.card_le_card hle
  have h2 := Multiset.card_erase_lt_of_mem hmem
  omega

/-- Some slope `m` separates the ordinates `y + m x` and the abscissae `x - m y` of all pairs of
distinct points of a finite pattern. -/
theorem exists_slope (F : Multiset P) : ∃ m : ℝ, ∀ p ∈ F, ∀ q ∈ F, p ≠ q →
    p 1 + m * p 0 ≠ q 1 + m * q 0 ∧ p 0 - m * p 1 ≠ q 0 - m * q 1 := by
  obtain ⟨m, hm⟩ := Infinite.exists_notMem_finset
    ((F.toFinset ×ˢ F.toFinset).image (fun z : P × P => (z.2 1 - z.1 1) / (z.1 0 - z.2 0)) ∪
      (F.toFinset ×ˢ F.toFinset).image (fun z : P × P => (z.1 0 - z.2 0) / (z.1 1 - z.2 1)))
  rw [Finset.mem_union, not_or] at hm
  refine ⟨m, fun p hp q hq hne => ?_⟩
  have hz : (p, q) ∈ F.toFinset ×ˢ F.toFinset :=
    Finset.mem_product.mpr ⟨Multiset.mem_toFinset.mpr hp, Multiset.mem_toFinset.mpr hq⟩
  constructor
  · intro he
    by_cases h0 : p 0 = q 0
    · exact hne (P_ext h0 (by rw [h0] at he; linarith))
    · refine hm.1 (Finset.mem_image.mpr ⟨(p, q), hz, ?_⟩)
      exact (div_eq_iff (sub_ne_zero.mpr h0)).mpr (by linarith)
  · intro he
    by_cases h1 : p 1 = q 1
    · exact hne (P_ext (by rw [h1] at he; linarith) h1)
    · refine hm.2 (Finset.mem_image.mpr ⟨(p, q), hz, ?_⟩)
      exact (div_eq_iff (sub_ne_zero.mpr h1)).mpr (by linarith)

/-- **Obligation 1 of the design (hub task 6924).**  Every pattern without repeated points and with
at least two points has a normal form: a similar copy with pairwise distinct ordinates whose bottom
point is strictly left of its top point. -/
theorem normalFormObl : NormalFormObl := by
  intro F hnd hcard
  obtain ⟨m, hm⟩ := exists_slope F
  have hF : F.toFinset.Nonempty := by
    obtain ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < F.card)
    exact ⟨a, Multiset.mem_toFinset.mpr ha⟩
  obtain ⟨B, hB, hmin⟩ := F.toFinset.exists_min_image (fun p : P => p 1 + m * p 0) hF
  obtain ⟨T, hT, hmax⟩ := F.toFinset.exists_max_image (fun p : P => p 1 + m * p 0) hF
  simp only [Multiset.mem_toFinset] at hB hmin hT hmax
  -- the bottom and the top point differ, since there are two points and no equal ordinates
  have hBT : B ≠ T := by
    rintro rfl
    have hall : ∀ v ∈ F, v = B := fun v hv => by
      by_contra hne
      exact (hm v hv B hB hne).1 (le_antisymm (hmax v hv) (hmin v hv))
    have := Multiset.card_le_card
      ((Multiset.le_iff_subset hnd).mpr fun v hv => Multiset.mem_singleton.mpr (hall v hv))
    rw [Multiset.card_singleton] at this
    omega
  obtain ⟨σ, hσ, hlt⟩ : ∃ σ : ℝ, σ * σ = 1 ∧ σ * (B 0 - m * B 1) < σ * (T 0 - m * T 1) := by
    rcases lt_or_gt_of_ne (hm B hB T hT hBT).2 with h | h
    · exact ⟨1, by norm_num, by linarith⟩
    · exact ⟨-1, by norm_num, by linarith⟩
  have hd : ∀ p ∈ F.map (turn σ m), ∀ q ∈ F.map (turn σ m), p 1 = q 1 → p = q := by
    intro p hp q hq he
    obtain ⟨p', hp', rfl⟩ := Multiset.mem_map.mp hp
    obtain ⟨q', hq', rfl⟩ := Multiset.mem_map.mp hq
    by_contra hne
    rw [turn_apply1, turn_apply1] at he
    exact (hm p' hp' q' hq' fun h => hne (by rw [h])).1 he
  have hnd' : (F.map (turn σ m)).Nodup := by
    refine hnd.map_on fun p hp q hq he => ?_
    by_contra hne
    have h1 : turn σ m p 1 = turn σ m q 1 := by rw [he]
    rw [turn_apply1, turn_apply1] at h1
    exact (hm p hp q hq hne).1 h1
  refine ⟨F.map (turn σ m), ⟨turn σ m, turn_isSimilarity hσ m, rfl⟩, hd, ?_⟩
  rw [abF_bottom hd (Multiset.mem_map_of_mem _ hB), abF_top hd hnd' (Multiset.mem_map_of_mem _ hT)]
  · rw [turn_apply0, turn_apply0]
    exact hlt
  · intro v hv
    obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hv
    rw [turn_apply1, turn_apply1]
    exact hmax w hw
  · intro v hv
    obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hv
    rw [turn_apply1, turn_apply1]
    exact hmin w hw

end PondDesign

end MobilityMatters.Survey.PatternFormation.OneAxisAPF
