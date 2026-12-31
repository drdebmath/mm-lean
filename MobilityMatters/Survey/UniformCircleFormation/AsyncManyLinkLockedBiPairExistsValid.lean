module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkLockedGap
public import MobilityMatters.Survey.UniformCircleFormation.Shared.ChxDotPos

@[expose] public section

/-!
# Lemma 5.3.12, Bi-aperiodic locked case: E(M) ∪ R' is Valid on its SEC

Source: [Flocchini2017Uniform] (arXiv version), finish-set definition p. 30 (Bi-aperiodic
branch), Proposition 4.1.20 and Lemma 5.3.12 pp. 68-69. Subtask of #1050.

Proof notes. Write `u = r - c`. The antipodal pair `c ± u` lies in no strict half-plane through
`c`, so by `lcl_sed_iff` the circle `(c, ρ)` is the smallest enclosing disk (`center = c`,
`radius = ρ`). Distinct points at the same distance from `c` are never on one ray
(`SameRay.eq_of_norm_eq`), so the set is not Co-radial. A principal direction `w` would give
`cross w u = 0`, hence `dot v w = 0` (`mllbe_id2`), and then `cross w a · |v|² = -dot v a · cross v w`
(`mllbe_id1`) for every `a`: the points of `E` strictly on both sides of the line `dot v (· - c) = 0`
give opposite signs, unless `cross v w = 0`, which with `dot v w = 0` forces `w = 0`
(`mllbe_id3`). All points lie on the SEC, so the set is Waiting (no point in `SED/3`, no internal
point), hence Valid. The reflection in `v` swaps `c ± u` and maps `E` onto `E`; the two new points
have `dot v (· - c) = 0`, so the negative filter is that of `E`.

| Source | Lean name | Status |
| --- | --- | --- |
| finish set p. 30 (E(M) ∪ R' is Valid, same SEC, same axis) | `mllbe_valid` | PROVED |
| helpers (planar dot/cross identities) | `mllbe_dot_comm`, `mllbe_dot_neg`, `mllbe_id1`, `mllbe_id2`, `mllbe_id3`, `mllbe_dot_pos` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- The planar dot product is symmetric: `dot u v = dot v u`. -/
theorem mllbe_dot_comm (u v : P) : dot u v = dot v u := by
  unfold dot; ring

/-- The dot product is odd in its second argument: `dot v (-u) = -dot v u`. -/
theorem mllbe_dot_neg (v u : P) : dot v (-u) = -dot v u := by
  unfold dot; simp; ring

/-- Planar identity: `cross w a * |v|² + dot v a * cross v w = dot v w * cross v a` (with `|v|² = dot v v`). -/
theorem mllbe_id1 (v w a : P) :
    cross w a * dot v v + dot v a * cross v w = dot v w * cross v a := by
  unfold cross dot; ring

/-- Planar identity: `dot v w * |u|² = dot v u * dot w u + cross v u * cross w u` (with `|u|² = dot u u`). -/
theorem mllbe_id2 (v w u : P) :
    dot v w * dot u u = dot v u * dot w u + cross v u * cross w u := by
  unfold cross dot; ring

/-- Lagrange identity in the plane: `|w|² * |v|² = dot v w ^ 2 + cross v w ^ 2`. -/
theorem mllbe_id3 (v w : P) : dot w w * dot v v = dot v w ^ 2 + cross v w ^ 2 := by
  unfold cross dot; ring

/-- A nonzero vector has positive self dot product: `v ≠ 0 → 0 < dot v v`. -/
theorem mllbe_dot_pos {v : P} (hv : v ≠ 0) : 0 < dot v v :=
  ucf_dot_pos hv

/-- Points on the circle `(c, ρ)`, symmetric in the line through `c` with direction `v`, with
two points strictly on the negative side of the perpendicular line through `c` and one strictly on
the positive side, together with an antipodal pair on that perpendicular line, form a Valid set on
its `SEC` with centre `c` and radius `ρ`, symmetric in the same line. -/
theorem mllbe_valid {E : Finset P} {c r v : P} {ρ : ℝ} (hρ : 0 < ρ)
    (hE : ∀ x ∈ E, dist x c = ρ) (hr : dist r c = ρ) (hv : v ≠ 0)
    (hrv : dot v (r - c) = 0)
    (himg : E.image (reflect c v) = E)
    (hlow : (E.filter fun x => dot v (x - c) < 0).card = 2)
    (hpos : ∃ x ∈ E, 0 < dot v (x - c)) (hcard : 4 ≤ E.card)
    (hrE : r ∉ E) (hr'E : c - (r - c) ∉ E) :
    IsValid (E ∪ {r, c - (r - c)}) ∧ center (E ∪ {r, c - (r - c)}) = c ∧
      radius (E ∪ {r, c - (r - c)}) = ρ ∧
      (∀ x ∈ E ∪ {r, c - (r - c)}, OnSEC (E ∪ {r, c - (r - c)}) x) ∧
      IsAxis (E ∪ {r, c - (r - c)}) v ∧
      ((E ∪ {r, c - (r - c)}).filter fun x => dot v (x - c) < 0).card = 2 ∧
      6 ≤ (E ∪ {r, c - (r - c)}).card := by
  set S := E ∪ {r, c - (r - c)} with hSdef
  have hr'c : c - (r - c) - c = -(r - c) := by abel
  have hu0 : r - c ≠ 0 := by
    intro h
    rw [dist_eq_norm, h, norm_zero] at hr
    linarith
  have hrr' : r ≠ c - (r - c) := by
    intro h
    apply hu0
    have h2 : r - c = -(r - c) := by
      conv_lhs => rw [h]
      exact hr'c
    have h3 : (2 : ℝ) • (r - c) = 0 := by rw [two_smul]; nth_rewrite 2 [h2]; exact add_neg_cancel _
    exact (smul_eq_zero.1 h3).resolve_left two_ne_zero
  have hdist : ∀ x ∈ S, dist x c = ρ := by
    intro x hx
    rcases Finset.mem_union.1 hx with h | h
    · exact hE x h
    · rcases Finset.mem_insert.1 h with h | h
      · rw [h]; exact hr
      · rw [Finset.mem_singleton.1 h, dist_eq_norm, hr'c, norm_neg, ← dist_eq_norm]; exact hr
  have hrS : r ∈ S := Finset.mem_union_right _ (Finset.mem_insert_self _ _)
  have hr'S : c - (r - c) ∈ S :=
    Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hSED : IsSED S c ρ := by
    rw [lcl_sed_iff hdist]
    rintro ⟨d, hd⟩
    have h1 := hd r hrS
    have h2 := hd _ hr'S
    rw [hr'c, mllbe_dot_neg] at h2
    linarith
  obtain ⟨hc, hrad⟩ := isSED_unique (isSED_center ⟨r, hrS⟩) hSED
  have hon : ∀ x ∈ S, OnSEC S x := by
    intro x hx
    unfold OnSEC
    rw [hc, hrad]
    exact hdist x hx
  -- cardinality
  have hdisj : E ∩ {r, c - (r - c)} = ∅ := by
    rw [← Finset.disjoint_iff_inter_eq_empty, Finset.disjoint_left]
    intro x hx hx2
    rcases Finset.mem_insert.1 hx2 with h | h
    · exact hrE (h ▸ hx)
    · exact hr'E (Finset.mem_singleton.1 h ▸ hx)
  have hcardS : S.card = E.card + 2 := by
    have := Finset.card_union_add_card_inter E {r, c - (r - c)}
    rw [hdisj, Finset.card_empty, add_zero, Finset.card_pair hrr'] at this
    rw [hSdef]; exact this
  -- not co-radial
  have hCo : ¬ IsCoRadial S := by
    rintro ⟨x, hx, y, hy, hxy, hray⟩
    rw [hc] at hray
    apply hxy
    have hn : ‖x - c‖ = ‖y - c‖ := by
      rw [← dist_eq_norm, ← dist_eq_norm, hdist x hx, hdist y hy]
    have := hray.eq_of_norm_eq hn
    exact sub_left_injective this
  -- the two sides
  obtain ⟨a, haE, ha⟩ : ∃ a ∈ E, dot v (a - c) < 0 := by
    have hne : (E.filter fun x => dot v (x - c) < 0).Nonempty := by
      rw [← Finset.card_pos, hlow]; norm_num
    obtain ⟨a, ha⟩ := hne
    exact ⟨a, (Finset.mem_filter.1 ha).1, (Finset.mem_filter.1 ha).2⟩
  obtain ⟨b, hbE, hb⟩ := hpos
  have hvv := mllbe_dot_pos hv
  have huu := mllbe_dot_pos hu0
  -- not a Half-disk
  have hH : ¬ IsHalfDisk S := by
    rintro ⟨w, hw0, hw⟩
    rw [hc] at hw
    have h1 := hw r hrS
    have h2 := hw _ hr'S
    rw [hr'c] at h2
    have hneg : cross w (-(r - c)) = -cross w (r - c) := by unfold cross; simp; ring
    rw [hneg] at h2
    have hwu : cross w (r - c) = 0 := by linarith
    have hvw : dot v w = 0 := by
      have := mllbe_id2 v w (r - c)
      rw [hrv, hwu] at this
      simp only [zero_mul, mul_zero, add_zero] at this
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · linarith
    have ia := mllbe_id1 v w (a - c)
    have ib := mllbe_id1 v w (b - c)
    rw [hvw, zero_mul] at ia ib
    have hwa := hw a (Finset.mem_union_left _ haE)
    have hwb := hw b (Finset.mem_union_left _ hbE)
    have hww := mllbe_dot_pos hw0
    have i3 := mllbe_id3 v w
    rw [hvw] at i3
    rcases lt_trichotomy (cross v w) 0 with hs | hs | hs
    · nlinarith
    · rw [hs] at i3; nlinarith
    · nlinarith
  refine ⟨⟨by omega, hCo, hH, Or.inr ⟨?_, ?_⟩⟩, hc, hrad, hon, ⟨hv, ?_⟩, ?_, by omega⟩
  · intro x hx h3
    unfold InInt3 at h3
    rw [hc, hrad, hdist x hx] at h3
    linarith
  · intro x hx
    exact absurd (hon x (Finset.mem_filter.1 hx).1) (Finset.mem_filter.1 hx).2
  · rw [hc, hSdef, Finset.image_union, himg, Finset.image_insert, Finset.image_singleton]
    have e1 : reflect c v r = c - (r - c) := by
      unfold reflect
      rw [mllbe_dot_comm (r - c) v, hrv]
      simp
    have e2 : reflect c v (c - (r - c)) = r := by
      unfold reflect
      rw [hr'c, mllbe_dot_comm (-(r - c)) v, mllbe_dot_neg, hrv]
      simp only [neg_zero, mul_zero, zero_div, zero_smul, add_zero, sub_neg_eq_add]
      abel
    rw [e1, e2, Finset.pair_comm]
  · rw [hSdef, Finset.filter_union]
    have h0 : ({r, c - (r - c)} : Finset P).filter (fun x => dot v (x - c) < 0) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x hx
      rcases Finset.mem_insert.1 hx with h | h
      · rw [h, hrv]; exact lt_irrefl 0
      · rw [Finset.mem_singleton.1 h, hr'c, mllbe_dot_neg, hrv, neg_zero]; exact lt_irrefl 0
    rw [h0, Finset.union_empty, hlow]

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
