module

public import MobilityMatters.Techniques.CompleteVisibility.Phase2.EndsDecoder
public import MobilityMatters.Techniques.CompleteVisibility.Phase2.Scout

@[expose] public section

/-!
# Phase 2, round 2: EndsGood is invariant under a change of frame

Hub task #2074 split (Sharma et al. 2016, pp. 339–342).
-/

namespace MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV

open MobilityMatters.Plane

/-!
| Source | Lean | Status |
| --- | --- | --- |
| Sharma et al. (2016), pp. 339–342 (frame independence of the endpoint decoder) | `endsGood_frame` | PROVED |

`endsGood_frame` is a lemma of the library's Phase 2 construction (hub #2074), not a numbered
theorem of the paper. `Frame.toLocal` is an injective, surjective affine map (`efAff`, linear part
`scLoc`); side pairs, lines, the snapshot and the side relations are transported along it.
-/

/-- `Frame.toLocal` as an affine map of the plane. -/
noncomputable def efAff (F : Frame) : P →ᵃ[ℝ] P where
  toFun := F.toLocal
  linear := scLoc F
  map_vadd' x v := by
    have h := sc_toLocal_sub F (v + x) x
    rw [add_sub_cancel_right] at h
    show F.toLocal (v + x) = scLoc F v + F.toLocal x
    rw [← h, sub_add_cancel]

/-- The affine map `efAff F` is injective, because `Frame.toLocal` is (`sc_toLocal_injective`). -/
theorem ef_inj (F : Frame) : Function.Injective (efAff F) :=
  fun _ _ h => sc_toLocal_injective F h

/-- `Frame.toLocal` is surjective: for every point `m` of the plane there is `x` with `F.toLocal x = m`. The proof applies surjectivity of the linear part `scLoc F` to `m - F.toLocal 0`. -/
theorem ef_surj (F : Frame) (m : P) : ∃ x, F.toLocal x = m := by
  obtain ⟨w, hw⟩ := sc_scLoc_surj F (m - F.toLocal 0)
  refine ⟨w, ?_⟩
  have h := sc_toLocal_sub F w 0
  rw [sub_zero, hw] at h
  exact sub_left_inj.1 h

/-- The line through the local images `F.toLocal x` and `F.toLocal y` is the image under `efAff F` of the line through `x` and `y`. -/
theorem ef_line (F : Frame) (x y : P) :
    line[ℝ, F.toLocal x, F.toLocal y] = (line[ℝ, x, y]).map (efAff F) := by
  rw [AffineSubspace.map_span, Set.image_pair]
  rfl

/-- For an affine subspace `L`, the local image `F.toLocal z` of a point lies in `L.map (efAff F)` if and only if `z ∈ L` (by injectivity of `efAff F`). -/
theorem ef_mem (F : Frame) (L : AffineSubspace ℝ P) (z : P) :
    F.toLocal z ∈ L.map (efAff F) ↔ z ∈ L := by
  rw [AffineSubspace.mem_map]
  constructor
  · rintro ⟨y, hy, hyz⟩
    have h2 : y = z := ef_inj F hyz
    exact h2 ▸ hy
  · intro hz
    exact ⟨z, hz, rfl⟩

/-- Membership in the snapshot transported along `F.toLocal` (position mapped, colour kept): `(F.toLocal x, c)` lies in the image of `S` if and only if `(x, c) ∈ S`. -/
theorem ef_S (F : Frame) {dq : DecidableEq (P × Fin 4)} (S : Finset (P × Fin 4)) (x : P)
    (c : Fin 4) :
    (F.toLocal x, c) ∈ S.image (fun w => (F.toLocal w.1, w.2)) ↔ (x, c) ∈ S := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨w1, w2⟩, hw, he⟩
    simp only [Prod.mk.injEq] at he
    obtain ⟨h1, rfl⟩ := he
    rwa [← sc_toLocal_injective F h1]
  · intro h
    exact ⟨(x, c), h, rfl⟩

/-- The transported snapshot has `F.toLocal x` among its `endsStat` positions (colours 0 and 1) if and only if `x ∈ endsStat S`. -/
theorem ef_stat (F : Frame) {dq : DecidableEq (P × Fin 4)} (S : Finset (P × Fin 4)) (x : P) :
    F.toLocal x ∈ endsStat (S.image (fun w => (F.toLocal w.1, w.2))) ↔ x ∈ endsStat S :=
  or_congr (ef_S F S x 0) (ef_S F S x 1)

/-- `EndsSidePair` is invariant under a change of frame: for the transported origin, snapshot and points `F.toLocal x`, `F.toLocal y`, it holds if and only if `EndsSidePair o S x y` holds. It uses `ef_line`, `ef_mem`, `ef_stat` and that weak opposite sides are preserved by the injective affine map. -/
theorem ef_pair (F : Frame) {dq : DecidableEq (P × Fin 4)} (o : P) (S : Finset (P × Fin 4))
    (x y : P) :
    EndsSidePair (F.toLocal o) (S.image (fun w => (F.toLocal w.1, w.2)))
        (F.toLocal x) (F.toLocal y) ↔ EndsSidePair o S x y := by
  have hall : (∀ z ∈ endsStat (S.image (fun w => (F.toLocal w.1, w.2))),
        ((line[ℝ, x, y]).map (efAff F)).WOppSide (F.toLocal o) z) ↔
      ∀ z ∈ endsStat S, (line[ℝ, x, y]).WOppSide o z := by
    constructor
    · intro h z hz
      exact (ef_inj F).wOppSide_map_iff.1 (h (F.toLocal z) ((ef_stat F S z).2 hz))
    · intro h z' hz'
      obtain ⟨z, rfl⟩ := ef_surj F z'
      exact (ef_inj F).wOppSide_map_iff.2 (h z ((ef_stat F S z).1 hz'))
  unfold EndsSidePair
  rw [ef_stat, ef_stat, ef_line, ef_mem, (sc_toLocal_injective F).ne_iff, hall]

open Classical in
/-- The decoder's hypotheses are invariant under a change of frame (a similarity, possibly
reflecting). -/
theorem endsGood_frame (F : Frame) {o : P} {S : Finset (P × Fin 4)} {a b : P}
    (h : EndsGood o S a b) :
    EndsGood (F.toLocal o) (S.image fun w => (F.toLocal w.1, w.2))
      (F.toLocal a) (F.toLocal b) := by
  obtain ⟨L, ⟨x, y, hxy⟩, hL, hab, ha, hb, h0, ha0, hlast⟩ := h
  refine ⟨L.map (efAff F), ⟨F.toLocal x, F.toLocal y, (ef_pair F o S x y).2 hxy⟩, ?_,
    (sc_toLocal_injective F).ne hab, (ef_mem F L a).2 ha, (ef_mem F L b).2 hb, ?_,
    (ef_S F S a 0).2 ha0, ?_⟩
  · intro x' y' hp
    obtain ⟨u, rfl⟩ := ef_surj F x'
    obtain ⟨v, rfl⟩ := ef_surj F y'
    rw [ef_line, hL u v ((ef_pair F o S u v).1 hp)]
  · intro x' hx' hxL
    obtain ⟨u, rfl⟩ := ef_surj F x'
    rcases h0 u ((ef_S F S u 0).1 hx') ((ef_mem F L u).1 hxL) with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rcases hlast with hb0 | ⟨z, hz2, hzo, hzs, hbz, huniq⟩
    · exact Or.inl ((ef_S F S b 0).2 hb0)
    · refine Or.inr ⟨F.toLocal z, (ef_S F S z 2).2 hz2, (sc_toLocal_injective F).ne hzo,
        (ef_inj F).sSameSide_map_iff.2 hzs, ?_, ?_⟩
      · rw [ef_line]
        exact (ef_mem F _ b).2 hbz
      · intro z' hz' hzo' hss
        obtain ⟨w, rfl⟩ := ef_surj F z'
        rw [huniq w ((ef_S F S w 2).1 hz') (fun hw => hzo' (congrArg F.toLocal hw))
          ((ef_inj F).sSameSide_map_iff.1 hss)]

end MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV
