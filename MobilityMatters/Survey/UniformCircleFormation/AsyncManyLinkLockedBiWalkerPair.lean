module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkLockedClasses
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LcPrev
public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupMlbwSeqNe
public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupMlbwOtherNeighbour

@[expose] public section

/-!
# An unlocking class of a locked Bi-aperiodic set has two points

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.3.12 p. 69 with Prop. 4.1.18. Subtask of #1045 (Lemma 5.3.12, Bi-aperiodic
locked case). Proof: reflection in the axis of `lcl_bi_axis` (a frame of negative determinant,
`fc_next_refl`) reverses the clockwise order, so a fixed point of the axis consecutive to one point
of the non-movable pair is consecutive to both; with `|S| ≥ 5` this is impossible
(`mlbw_other_neighbour`, a thin application of the shared `dupmlbw_other_neighbour`).

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.12 p. 69 with Prop. 4.1.18 | `mllb_unlocking_class_two` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- For a set `S` that is not co-radial, a point `x ∈ S` and `0 < i < |S|`, the `i`-th clockwise successor of `x` is different from `x`. -/
private theorem mlbw_seq_ne {S : Finset P} (hC : ¬ IsCoRadial S) {x : P} (hx : x ∈ S)
    {i : ℕ} (hi : 0 < i) (hcard : i < S.card) : cwSeq S x i ≠ x :=
  dupmlbw_seq_ne hC hx hi hcard

/-- For a set `S` that is not co-radial and `x ∈ S`, the clockwise successor of the `(|S| - 1)`-th successor of `x` is `x` itself, so that point is the clockwise predecessor of `x`. -/
private theorem mlbw_prev_spec {S : Finset P} (hC : ¬ IsCoRadial S) {x : P} (hx : x ∈ S) :
    cwNext S (cwSeq S x (S.card - 1)) = x := ucf_lc_prev hC hx

/-- For a set `S` that is not co-radial, the clockwise successor map `cwNext S` is injective on `S`. -/
private theorem mlbw_next_inj {S : Finset P} (hC : ¬ IsCoRadial S)
    {x y : P} (hx : x ∈ S) (hy : y ∈ S) (he : cwNext S x = cwNext S y) : x = y :=
  dupmlbw_next_inj hC hx hy he

/-- `Consecutive S` is symmetric: if `x` and `y` are consecutive in `S`, so are `y` and `x`. -/
private theorem mlbw_consecutive_symm {S : Finset P} {x y : P} (h : Consecutive S x y) :
    Consecutive S y x := ⟨h.1.symm, h.2.symm⟩

/-- In a Valid set `S` (so `|S| ≥ 5` and not co-radial), if `q` and `p` are consecutive, then `p` has exactly one other neighbour `r`: it is consecutive to `p`, differs from `q`, is not consecutive to `q`, and every point of `S` consecutive to `p` other than `q` equals `r`. -/
private theorem mlbw_other_neighbour {S : Finset P} (hS : IsValid S) {q p : P}
    (hq : q ∈ S) (hp : p ∈ S) (hqp : Consecutive S q p) :
    ∃ r ∈ S, Consecutive S p r ∧ r ≠ q ∧ ¬ Consecutive S q r ∧
      ∀ z ∈ S, Consecutive S p z → z ≠ q → z = r :=
  dupmlbw_other_neighbour hS hq hp hqp



/-- Reflection in an axis reverses the clockwise order: it maps the clockwise successor of `y`
to the clockwise predecessor of the image of `y`. -/
theorem mlbw_reflect_next {S : Finset P} (hS : IsValid S) {v : P} (hv : IsAxis S v)
    {y : P} (hy : y ∈ S) :
    cwNext S (reflect (center S) v (cwNext S y)) = reflect (center S) v y := by
  have hs : dot v v ≠ 0 := by rw [← inner_eq_dot]; exact inner_self_ne_zero.2 hv.1
  have hne : S.Nonempty := Finset.card_pos.1 (by have := hS.1; omega)
  have hF := fc_next_refl (mlgFrame (center S) (mlgRef v v) (mlgRef_orth hs rfl)) hne hS.2.1
    (mlgRef_det hs rfl) hy
  have hfun : (mlgFrame (center S) (mlgRef v v) (mlgRef_orth hs rfl)).toLocal =
      reflect (center S) v := funext (mlgRef_reflect hs)
  rw [hfun, hv.2] at hF
  exact hF

/-- In a locked Bi-aperiodic Valid set on its `SEC`, an unlocking class is a reflection pair, not a
single point on the axis (a point on the axis consecutive to the non-movable pair `{p, q}` would be
consecutive to both, so the set would have three points). -/
theorem mllb_unlocking_class_two {S C : Finset P} (hS : IsValid S)
    (hsec : ∀ x ∈ S, OnSEC S x) (hbi : alphaMin S = betaMin S) (hu : IsUnlocking S C) :
    2 ≤ C.card := by
  obtain ⟨hl, hmov, x, hxC, y, hy, hxy, hynm⟩ := hu
  obtain ⟨p, -, q, -, hpq, -, -, huniq⟩ := locked_bi_nonmovable hS hsec hl hbi
  have hBi : IsBiAperiodic S := ⟨locked_sec_aperiodic hS hsec hl, hbi⟩
  obtain ⟨v, hv, hcl⟩ := lcl_bi_axis hS hsec hBi
  obtain ⟨z, -, hCz⟩ := hmov.1
  have hxC' : x ∈ analogyClass S z := hCz ▸ hxC
  have hxS : x ∈ S := (Finset.mem_filter.1 hxC').1
  have hCx : analogyClass S x = C := (fc_analogy_uniq S z x hxC').trans hCz.symm
  by_contra hlt
  rw [not_le] at hlt
  have hCsing : C = {x} := Finset.eq_singleton_iff_unique_mem.2
    ⟨hxC, fun w hw => Finset.card_le_one.1 (by omega) w hw x hxC⟩
  have hxcl : analogyClass S x = {x} := hCx.trans hCsing
  have hRx : reflect (center S) v x = x := by
    have hm : reflect (center S) v x ∈ analogyClass S x := by rw [hcl x hxS]; simp
    rw [hxcl] at hm
    exact Finset.mem_singleton.1 hm
  have hycl : analogyClass S y = {p, q} := huniq y hy hynm
  have hyR : analogyClass S y = {y, reflect (center S) v y} := hcl y hy
  have hRyS : reflect (center S) v y ∈ S := by
    have hm : reflect (center S) v y ∈ analogyClass S y := by rw [hyR]; simp
    exact (Finset.mem_filter.1 hm).1
  have hRyne : reflect (center S) v y ≠ y := by
    intro h
    have h1 : analogyClass S y = {y} := by rw [hyR, h]; simp
    have hp' : p ∈ ({y} : Finset P) := by rw [← h1, hycl]; simp
    have hq' : q ∈ ({y} : Finset P) := by rw [← h1, hycl]; simp
    exact hpq.1 ((Finset.mem_singleton.1 hp').trans (Finset.mem_singleton.1 hq').symm)
  have hcons : Consecutive S y (reflect (center S) v y) := by
    have hy' : y ∈ ({p, q} : Finset P) := by rw [← hycl, hyR]; simp
    have hRy' : reflect (center S) v y ∈ ({p, q} : Finset P) := by rw [← hycl, hyR]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy' hRy'
    rcases hy' with h1 | h1 <;> rcases hRy' with h2 | h2
    · exact absurd (h2.trans h1.symm) hRyne
    · rw [h2, h1]; exact hpq
    · rw [h2, h1]; exact mlbw_consecutive_symm hpq
    · exact absurd (h2.trans h1.symm) hRyne
  have hxnot : x ∉ analogyClass S y := by
    intro hm
    have he := fc_analogy_uniq S y x hm
    rw [hxcl, hycl] at he
    have hp' : p ∈ ({x} : Finset P) := by rw [he]; simp
    have hq' : q ∈ ({x} : Finset P) := by rw [he]; simp
    exact hpq.1 ((Finset.mem_singleton.1 hp').trans (Finset.mem_singleton.1 hq').symm)
  have hxRy : x ≠ reflect (center S) v y := fun h => hxnot (by rw [hyR, h]; simp)
  have hxRycons : Consecutive S (reflect (center S) v y) x := by
    refine ⟨hxRy.symm, ?_⟩
    rcases hxy.2 with h | h
    · left
      have hn := mlbw_reflect_next hS hv hxS
      rw [h, hRx] at hn
      exact hn
    · right
      have hn := mlbw_reflect_next hS hv hy
      rw [h, hRx] at hn
      exact hn
  obtain ⟨r, -, -, -, hnc, huniqr⟩ :=
    mlbw_other_neighbour hS hRyS hy (mlbw_consecutive_symm hcons)
  have hxr : x = r := huniqr x hxS (mlbw_consecutive_symm hxy) hxRy
  exact hnc (hxr ▸ hxRycons)

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
