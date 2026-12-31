module

public import MobilityMatters.Survey.PatternFormation.OneAxisAPF.PondDesign

@[expose] public section

/-!
# The serialised one-axis rule is equivariant under translations and positive scalings

Hub task 6945, obligation 2 of the design of hub task 6924 (`PondDesign.lean`).  The rule `pondDest`
is **our own (repaired) program in the spirit of Algorithm Pond** ([Flocchini2008Arbitrary] §5.2,
pp. 425-434), *not* the printed one.  No survey row is booked here.

**Proof** (model: `Pod.podDest_equivariant`).  Every class is defined by order and distance data, so
it is preserved by `aff s a : x ↦ s • x + a` with `0 < s` (the lemmas `…_img`).  `PondDesign.lean` builds its targets with `PatternFormation.pt`, not with
`Pod.pt`; `aff_pt` is the image lemma for it.  Every robot that the
rule chooses is unique (the lemmas `…_unique`), so the choice for the image configuration is the image
of the choice.  Uniqueness needs neither `IsNF` nor `F.Nodup`: two robots tied in height and in
distance from the axis are equal or mirror images, and the classes that allow such a tie exclude
mirror images or fix the side; in class 1 the order is lexicographic in height and abscissa.  A
configuration of at most one robot is in class 0 for every pattern (`matched_of_small`), so in the
classes 1 to 5 the robots other than the mover form a nonempty set.

| Source | Lean name | Status |
| --- | --- | --- |
| own program; no common origin and unit, [Flocchini2008Arbitrary] §5 | `pondDest_equivariant` | PROVED (only hypothesis: `0 < s`; every `F`, `S`, `p`, `a`) |
| obligation 2 of `PondDesign.lean` | `equivariantObl` | PROVED (no hypothesis) |
| the movers of the classes 0, 1, 3, 5 and the robot of `kap` are unique | `isTopU_unique`, `isBotU_unique`, `isFix_unique` (hypothesis `σ ≠ 0`), `isUp_unique`, `isSide_unique`, `isKap_unique` | PROVED |

**Import closure**: 63 files (`PondDesign.lean` alone counts 62); up to 66 allowed by the brief of
hub task 6945.
-/

namespace MobilityMatters.Survey.PatternFormation.OneAxisAPF

open Classical MobilityMatters.Plane

namespace PondDesign

open Pod

/-! ## Uniqueness of the chosen robots -/

/-- Two robots at the same height and distance from the axis `x = c` are equal or mirror images. -/
theorem eq_or_mir {c : ℝ} {u v : P} (hy : u 1 = v 1) (h : |u 0 - c| = |v 0 - c|) :
    u = v ∨ mir c v = u := by
  rcases abs_eq_abs.mp h with h | h
  · exact Or.inl (P_ext (by linarith) hy)
  · exact Or.inr (P_ext (by simp only [mir, pt_apply0]; linarith)
      (by simp only [mir, pt_apply1]; exact hy.symm))

/-- The robot that decides the canonical side is unique. -/
theorem isKap_unique {c : ℝ} {X : Finset P} {u v : P} (h1 : IsKap c X u) (h2 : IsKap c X v) :
    u = v := by
  obtain ⟨hu, hum, hub⟩ := h1
  obtain ⟨hv, hvm, hvb⟩ := h2
  have hh : u 1 = v 1 ∧ |u 0 - c| = |v 0 - c| := by
    rcases hub v hv hvm with e1 | ⟨e1, f1⟩ <;> rcases hvb u hu hum with e2 | ⟨e2, f2⟩
    · exfalso; linarith
    · exfalso; linarith
    · exfalso; linarith
    · exact ⟨e2, le_antisymm f2 f1⟩
  rcases eq_or_mir hh.1 hh.2 with h | h
  · exact h
  · exact absurd (h ▸ hu) hvm

/-- The only top robot is unique. -/
theorem isTopU_unique {S : Finset P} {u v : P} (h1 : IsTopU S u) (h2 : IsTopU S v) : u = v := by
  by_contra hne
  linarith [h1.2 v h2.1 (Ne.symm hne), h2.2 u h1.1 hne]

/-- The only bottom robot is unique. -/
theorem isBotU_unique {S : Finset P} {u v : P} (h1 : IsBotU S u) (h2 : IsBotU S v) : u = v := by
  by_contra hne
  linarith [h1.2 v h2.1 (Ne.symm hne), h2.2 u h1.1 hne]

/-- The order `lexLe σ` is antisymmetric for `σ ≠ 0`. -/
theorem lexLe_antisymm {σ : ℝ} (hσ : σ ≠ 0) {p q : P} (h1 : lexLe σ p q) (h2 : lexLe σ q p) :
    p = q := by
  rcases h1 with h1 | ⟨h1, k1⟩ <;> rcases h2 with h2 | ⟨h2, k2⟩
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exact P_ext (mul_left_cancel₀ hσ (le_antisymm k1 k2)) h1

/-- The mover of class 1 is unique. -/
theorem isFix_unique {G : Multiset P} {S : Finset P} {σ : ℝ} (hσ : σ ≠ 0) {u v : P}
    (h1 : IsFix G S σ u) (h2 : IsFix G S σ v) : u = v := by
  obtain ⟨hu, h1⟩ := h1
  obtain ⟨hv, h2⟩ := h2
  rcases h1 with ⟨a1, b1⟩ | ⟨c1, d1, e1⟩ <;> rcases h2 with ⟨a2, b2⟩ | ⟨c2, d2, e2⟩
  · exact lexLe_antisymm hσ (b2 u hu a1) (b1 v hv a2)
  · exfalso; linarith [c2 u hu]
  · exfalso; linarith [c1 v hv]
  · exact lexLe_antisymm hσ (e1 v hv d2) (e2 u hu d1)

/-- The mover of class 3 is unique. -/
theorem isUp_unique {S : Finset P} {u v : P} (h1 : IsUp S u) (h2 : IsUp S v) : u = v := by
  obtain ⟨hu, hum, hub⟩ := h1
  obtain ⟨hv, hvm, hvb⟩ := h2
  have hu' := Finset.mem_filter.mp hu
  have hv' := Finset.mem_filter.mp hv
  rcases eq_or_mir (hu'.2.trans hv'.2.symm) (le_antisymm (hvb u hu hum) (hub v hv hvm)) with h | h
  · exact h
  · exact absurd (h ▸ hu'.1) hvm

/-- The mover of class 5 is unique. -/
theorem isSide_unique {S : Finset P} {u v : P} (h1 : IsSide S u) (h2 : IsSide S v) : u = v := by
  obtain ⟨-, hu, hus, hub⟩ := h1
  obtain ⟨-, hv, hvs, hvb⟩ := h2
  have hy : u 1 = v 1 := (Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm
  have hside : ax S < u 0 ↔ ax S < v 0 := hus.trans hvs.symm
  rcases abs_eq_abs.mp (le_antisymm (hvb u hu hus) (hub v hv hvs)) with h | h
  · exact P_ext (by linarith) hy
  · rcases lt_trichotomy (u 0) (ax S) with h3 | h3 | h3
    · exfalso; linarith [hside.mpr (by linarith)]
    · exact P_ext (by linarith) hy
    · exfalso; linarith [hside.mp h3]

/-! ## Images of the sides, heights and classes -/

/-- `aff s a` acts coordinatewise on the points `PatternFormation.pt x y` of the targets in
`PondDesign.lean` (`Pod.pt_aff` is the same fact for `Pod.pt`). -/
theorem aff_pt (s : ℝ) (a : P) (x y : ℝ) : aff s a (pt x y) = pt (s * x + a 0) (s * y + a 1) :=
  P_ext (by simp [aff_apply, pt]) (by simp [aff_apply, pt])

section Img

variable {s : ℝ} (hs : 0 < s) (a : P)

/-- A unique robot chosen in the image is the image of the robot chosen before. -/
theorem choose_img {Q Q' : P → Prop} (hQ : ∀ x, Q' (aff s a x) ↔ Q x)
    (hu : ∀ u v, Q' u → Q' v → u = v) (h' : ∃ x, Q' x) (h : ∃ x, Q x) :
    choose h' = aff s a (choose h) :=
  hu _ _ (choose_spec h') ((hQ _).mpr (choose_spec h))

include hs

/-- Order of the abscissae towards the side `σ`, strict. -/
theorem side_lt (σ x y c : ℝ) : σ * (s * x + c) < σ * (s * y + c) ↔ σ * x < σ * y := by
  rw [show σ * (s * x + c) = s * (σ * x) + σ * c by ring,
    show σ * (s * y + c) = s * (σ * y) + σ * c by ring, sc_lt hs]

/-- Order of the abscissae towards the side `σ`, weak. -/
theorem side_le (σ x y c : ℝ) : σ * (s * x + c) ≤ σ * (s * y + c) ↔ σ * x ≤ σ * y := by
  rw [show σ * (s * x + c) = s * (σ * x) + σ * c by ring,
    show σ * (s * y + c) = s * (σ * y) + σ * c by ring, sc_le hs]

/-- The robot that decides the canonical side is carried to its image. -/
theorem isKap_img (X : Finset P) (c : ℝ) (u : P) :
    IsKap (s * c + a 0) (X.image (aff s a)) (aff s a u) ↔ IsKap c X u := by
  unfold IsKap
  simp only [mem_img hs a, forall_img, mir_aff, aff_apply, sc_lt hs, sc_eq hs, sc_abs hs, sm_le hs]

/-- The canonical side is unchanged by `aff s a`. -/
theorem kap_img (X : Finset P) (c : ℝ) :
    kap (s * c + a 0) (X.image (aff s a)) = kap c X := by
  have hx := exists_img hs a _ _ (isKap_img hs a X c)
  unfold kap
  by_cases h : ∃ u, IsKap c X u
  · have h' := hx.mpr h
    rw [dite_eq_left h', dite_eq_left h,
      choose_img a (isKap_img hs a X c) (fun _ _ => isKap_unique) h' h]
    simp only [aff_apply, sc_lt hs]
  · rw [dite_eq_right (fun h' => h (hx.mp h')), dite_eq_right h]

/-- The side of an abscissa is unchanged by `aff s a`. -/
theorem side_img (X : Finset P) (c x : ℝ) :
    side (s * c + a 0) (X.image (aff s a)) (s * x + a 0) = side c X x := by
  unfold side
  simp only [kap_img hs a, sc_lt hs]

/-- Being the only top robot is preserved. -/
theorem isTopU_img (S : Finset P) (T : P) :
    IsTopU (S.image (aff s a)) (aff s a T) ↔ IsTopU S T := by
  unfold IsTopU
  simp only [mem_img hs a, forall_img, ne_eq, (aff_inj hs a).eq_iff, aff_apply, sc_lt hs]

/-- Being the only bottom robot is preserved. -/
theorem isBotU_img (S : Finset P) (B : P) :
    IsBotU (S.image (aff s a)) (aff s a B) ↔ IsBotU S B := by
  unfold IsBotU
  simp only [mem_img hs a, forall_img, ne_eq, (aff_inj hs a).eq_iff, aff_apply, sc_lt hs]

/-- The target heights are scaled and shifted like the ordinates. -/
theorem tH_img (G : Multiset P) {S : Finset P} (hS : S.Nonempty) (i : ℕ) :
    tH G (S.image (aff s a)) i = s * tH G S i + a 1 := by
  unfold tH; rw [yB_img hs a hS, yT_img hs a hS]; ring

/-- Class 0 is preserved. -/
theorem matched_img (G : Multiset P) {S : Finset P} (hS : S.Nonempty) :
    Matched G (S.image (aff s a)) ↔ Matched G S := by
  unfold Matched
  simp only [forall_img, rk_img hs a, tH_img hs a G hS, aff_apply, sc_eq hs, (aff_inj hs a).eq_iff]

/-- The places of class 0 are scaled and shifted like the abscissae. -/
theorem xPlace_img (G : Multiset P) (S : Finset P) (T B : P) (i : ℕ) :
    xPlace G (S.image (aff s a)) (aff s a T) (aff s a B) i = s * xPlace G S T B i + a 0 := by
  unfold xPlace
  simp only [aff_apply, side_img hs a]; ring

/-- The lexicographic rank is unchanged. -/
theorem lexRk_img (S : Finset P) (σ : ℝ) (p : P) :
    lexRk (S.image (aff s a)) σ (aff s a p) = lexRk S σ p := by
  unfold lexRk
  rw [Finset.filter_image, Finset.card_image_of_injective _ (aff_inj hs a)]
  congr 1
  exact Finset.filter_congr (fun x _ => by
    simp only [aff_apply, sc_lt hs, sc_eq hs, side_lt hs])

/-- The lexicographic order is preserved. -/
theorem lexLe_img (σ : ℝ) (p q : P) : lexLe σ (aff s a p) (aff s a q) ↔ lexLe σ p q := by
  unfold lexLe
  simp only [aff_apply, sc_lt hs, sc_eq hs, side_le hs]

/-- The target height of class 1 is scaled and shifted like the ordinates. -/
theorem hT_img (G : Multiset P) {S : Finset P} (hS : S.Nonempty) (σ : ℝ) (p : P) :
    hT G (S.image (aff s a)) σ (aff s a p) = s * hT G S σ p + a 1 := by
  unfold hT; rw [lexRk_img hs a, tH_img hs a G hS]

/-- The mover of class 1 is carried to its image. -/
theorem isFix_img (G : Multiset P) {S : Finset P} (hS : S.Nonempty) (σ : ℝ) (r : P) :
    IsFix G (S.image (aff s a)) σ (aff s a r) ↔ IsFix G S σ r := by
  unfold IsFix
  simp only [mem_img hs a, forall_img, hT_img hs a G hS, lexLe_img hs a, aff_apply, sc_lt hs,
    sc_le hs]

/-- The anchor of class 1 is carried to its image, if at least two robots are present. -/
theorem isAnchor_img (G : Multiset P) {S : Finset P} (hE : ∀ u, (S.erase u).Nonempty) (T : P) :
    IsAnchor G (S.image (aff s a)) (aff s a T) ↔ IsAnchor G S T := by
  unfold IsAnchor
  rw [isTopU_img hs a, ← Finset.image_erase (aff_inj hs a), yT_img hs a (hE T),
    yB_img hs a (hE T), xR_img hs a (hE T), xL_img hs a (hE T), aff_apply, aff_apply]
  refine and_congr Iff.rfl (and_congr ?_ (or_congr ?_ ?_))
  · rw [← sm_le hs (yT (S.erase T) - yB (S.erase T))]
    constructor <;> intro h <;> linarith
  · rw [← sm_le hs (xR (S.erase T) + (T 1 - yB (S.erase T)))]
    constructor <;> intro h <;> linarith
  · rw [← sm_le hs (T 0)]
    constructor <;> intro h <;> linarith

/-- The side of the anchor is unchanged. -/
theorem anchorSide_img {S : Finset P} {T : P} (hE : (S.erase T).Nonempty) :
    anchorSide (S.image (aff s a)) (aff s a T) = anchorSide S T := by
  unfold anchorSide
  rw [← Finset.image_erase (aff_inj hs a), ax_img hs a hE, aff_apply]
  simp only [sc_lt hs]

/-- The mover of class 3 is carried to its image. -/
theorem isUp_img {S : Finset P} (hS : S.Nonempty) (u : P) :
    IsUp (S.image (aff s a)) (aff s a u) ↔ IsUp S u := by
  unfold IsUp
  simp only [top_img hs a, mem_img hs a, forall_img, ax_img hs a hS, mir_aff, aff_apply, sc_abs hs,
    sm_le hs]

/-- The mover of class 5 is carried to its image. -/
theorem isSide_img {S : Finset P} (hS : S.Nonempty) (u : P) :
    IsSide (S.image (aff s a)) (aff s a u) ↔ IsSide S u := by
  unfold IsSide
  simp only [top_img hs a, mem_img hs a, forall_img, ax_img hs a hS, kap_img hs a, aff_apply,
    sc_lt hs, sc_abs hs, sm_le hs]

/-! ## Images of the targets -/

/-- The height `yUp` is scaled and shifted like the ordinates (also if `ratY` is `0`). -/
theorem yUp_img (G : Multiset P) {X : Finset P} (hX : X.Nonempty) :
    yUp G (X.image (aff s a)) = s * yUp G X + a 1 := by
  unfold yUp
  rw [yB_img hs a hX, yT_img hs a hX, wd_img hs a hX]
  by_cases h : yB X < yT X
  · rw [ite_eq_left ((sc_lt hs _ _ _).mpr h), ite_eq_left h]; ring
  · rw [ite_eq_right (fun h' => h ((sc_lt hs _ _ _).mp h')), ite_eq_right h]; ring

/-- The corner `upPt` of the anchored region is carried to its image. -/
theorem upPt_img (G : Multiset P) {X : Finset P} (hX : X.Nonempty) (σ : ℝ) :
    upPt G (X.image (aff s a)) σ = aff s a (upPt G X σ) := by
  unfold upPt
  rw [yUp_img hs a G hX, xR_img hs a hX, xL_img hs a hX, yB_img hs a hX, aff_pt]
  by_cases h : 0 < σ
  · rw [ite_eq_left h, ite_eq_left h]; congr 1; ring
  · rw [ite_eq_right h, ite_eq_right h]; congr 1; ring

/-- The target `qPt` of class 2 is carried to its image. -/
theorem qPt_img {S : Finset P} {u : P} (hS : S.Nonempty) (hE : (S.erase u).Nonempty) (σ : ℝ) :
    qPt (S.image (aff s a)) (aff s a u) σ = aff s a (qPt S u σ) := by
  unfold qPt
  rw [← Finset.image_erase (aff_inj hs a), ax_img hs a hS, theta_img hs a, ystar_img hs a hE hS,
    aff_pt]
  congr 1; ring

/-- The side for the middle axis is unchanged. -/
theorem axSide_img {S : Finset P} (hS : S.Nonempty) (u : P) :
    axSide (S.image (aff s a)) (aff s a u 0) = axSide S (u 0) := by
  unfold axSide; rw [ax_img hs a hS, aff_apply, side_img hs a]

/-! ## The rule -/

/-- One class of the rule: if the class and its move commute with `aff s a`, the chosen robot is
unique, and the later classes commute, so does the whole case distinction. -/
theorem dite_img {Q Q' : P → Prop} (f f' : P → Option (P × P)) {g g' : Option (P × P)}
    (hQ : ∀ x, Q' (aff s a x) ↔ Q x) (hu : ∀ u v, Q' u → Q' v → u = v)
    (hf : ∀ x, f' (aff s a x) = (f x).map (fun ut => (aff s a ut.1, aff s a ut.2)))
    (hg : g' = g.map (fun ut => (aff s a ut.1, aff s a ut.2))) :
    (if h : ∃ x, Q' x then f' (choose h) else g') =
      (if h : ∃ x, Q x then f (choose h) else g).map
        (fun ut => (aff s a ut.1, aff s a ut.2)) := by
  have hx := exists_img hs a _ _ hQ
  by_cases h : ∃ x, Q x
  · have h' := hx.mpr h
    rw [dite_eq_left h', dite_eq_left h, choose_img a hQ hu h' h, hf]
  · rw [dite_eq_right (fun h' => h (hx.mp h')), dite_eq_right h, hg]

/-- The mover and its target in the classes 1 to 5 are carried to their images, if at least two
robots are present. -/
theorem pondMove_img (G : Multiset P) {S : Finset P} (hE : ∀ u, (S.erase u).Nonempty) :
    pondMove G (S.image (aff s a)) =
      (pondMove G S).map (fun ut => (aff s a ut.1, aff s a ut.2)) := by
  have hS : S.Nonempty := (hE 0).mono (Finset.erase_subset _ _)
  have her : ∀ u, (S.image (aff s a)).erase (aff s a u) = (S.erase u).image (aff s a) :=
    fun u => (Finset.image_erase (aff_inj hs a) S u).symm
  have hup : ∀ u σ, upPt G ((S.image (aff s a)).erase (aff s a u)) σ =
      aff s a (upPt G (S.erase u) σ) := fun u σ => by rw [her, upPt_img hs a G (hE u)]
  unfold pondMove
  refine dite_img hs a
    (fun T => if h2 : ∃ r, IsFix G S (anchorSide S T) r then
      some (choose h2, pt ((choose h2) 0) (hT G S (anchorSide S T) (choose h2))) else none)
    (fun T => if h2 : ∃ r, IsFix G (S.image (aff s a)) (anchorSide (S.image (aff s a)) T) r then
      some (choose h2, pt ((choose h2) 0)
        (hT G (S.image (aff s a)) (anchorSide (S.image (aff s a)) T) (choose h2))) else none)
    (isAnchor_img hs a G hE) (fun _ _ h1 h2 => isTopU_unique h1.1 h2.1) (fun T => ?_) ?_
  · have hσ : anchorSide S T ≠ 0 := by unfold anchorSide; split_ifs <;> norm_num
    simp only [anchorSide_img hs a (hE T)]
    refine dite_img hs a
      (fun r => some (r, pt (r 0) (hT G S (anchorSide S T) r)))
      (fun r => some (r, pt (r 0) (hT G (S.image (aff s a)) (anchorSide S T) r)))
      (isFix_img hs a G hS _) (fun _ _ => isFix_unique hσ) (fun r => ?_) rfl
    simp only [omap, aff_pt, hT_img hs a G hS, aff_apply]
  refine dite_img hs a
    (fun u => some (u, qPt S u (axSide S (u 0))))
    (fun u => some (u, qPt (S.image (aff s a)) u (axSide (S.image (aff s a)) (u 0))))
    (IsQ_img hs a hS) (fun _ _ => IsQ_unique) (fun u => ?_) ?_
  · simp only [omap, axSide_img hs a hS, qPt_img hs a hS (hE u)]
  refine dite_img hs a
    (fun u => some (u, upPt G (S.erase u) (axSide S (u 0))))
    (fun u => some (u, upPt G ((S.image (aff s a)).erase u) (axSide (S.image (aff s a)) (u 0))))
    (isUp_img hs a hS) (fun _ _ => isUp_unique) (fun u => ?_) ?_
  · simp only [omap, axSide_img hs a hS, hup]
  refine dite_img hs a
    (fun u => some (u, if Bsym (ax S) (S.erase u) then qPt S u (axSide S (u 0))
      else upPt G (S.erase u) (axSide S (u 0))))
    (fun u => some (u, if Bsym (ax (S.image (aff s a))) ((S.image (aff s a)).erase u) then
        qPt (S.image (aff s a)) u (axSide (S.image (aff s a)) (u 0))
      else upPt G ((S.image (aff s a)).erase u) (axSide (S.image (aff s a)) (u 0))))
    (IsBrk_img hs a hS) (fun _ _ => IsBrk_unique) (fun u => ?_) ?_
  · have hB : Bsym (ax (S.image (aff s a))) ((S.image (aff s a)).erase (aff s a u)) ↔
        Bsym (ax S) (S.erase u) := by rw [her, ax_img hs a hS]; exact Bsym_img hs a _ _
    by_cases hc : Bsym (ax S) (S.erase u)
    · simp only [omap, ite_eq_left (hB.mpr hc), ite_eq_left hc, axSide_img hs a hS,
        qPt_img hs a hS (hE u)]
    · simp only [omap, ite_eq_right (fun h => hc (hB.mp h)), ite_eq_right hc, axSide_img hs a hS,
        hup]
  refine dite_img hs a
    (fun u => some (u, upPt G (S.erase u) (kap (ax S) S)))
    (fun u => some (u, upPt G ((S.image (aff s a)).erase u)
      (kap (ax (S.image (aff s a))) (S.image (aff s a)))))
    (isSide_img hs a hS) (fun _ _ => isSide_unique) (fun u => ?_) rfl
  simp only [omap, ax_img hs a hS, kap_img hs a, hup]

/-- The destinations of class 0 are carried to their images. -/
theorem matchDest_img (G : Multiset P) (S : Finset P) (T B p : P) :
    matchDest G (S.image (aff s a)) (aff s a T) (aff s a B) (aff s a p) =
      aff s a (matchDest G S T B p) := by
  unfold matchDest
  simp only [xPlace_img hs a, rk_img hs a, aff_apply, ne_eq, sc_eq hs, (aff_inj hs a).eq_iff]
  split_ifs <;> simp only [aff_pt]

end Img

/-- A configuration of at most one robot is in class 0, for every pattern. -/
theorem matched_of_small (G : Multiset P) {S : Finset P} {u : P} (h : S.erase u = ∅) :
    Matched G S := by
  have hall : ∀ p ∈ S, p = u := fun p hp => by
    by_contra hne
    have : p ∈ S.erase u := Finset.mem_erase.mpr ⟨hne, hp⟩
    rw [h] at this; exact absurd this (Finset.notMem_empty p)
  refine ⟨fun p hp q hq _ => (hall p hp).trans (hall q hq).symm, fun p hp => ?_⟩
  obtain ⟨b, hb, hbe⟩ := exists_lo ⟨p, hp⟩ 1
  obtain ⟨t, ht, hte⟩ := exists_hi ⟨p, hp⟩ 1
  have h1 : yB S = p 1 := by rw [hall p hp, ← hall b hb]; exact hbe.symm
  have h2 : yT S = p 1 := by rw [hall p hp, ← hall t ht]; exact hte.symm
  unfold tH; rw [h1, h2]; ring

/-- The rule for a pattern in normal form commutes with `aff s a`, for every multiset `G`. -/
theorem destNF_img {s : ℝ} (hs : 0 < s) (a : P) (G : Multiset P) (S : Finset P) (p : P) :
    destNF G (S.image (aff s a)) (aff s a p) = aff s a (destNF G S p) := by
  by_cases hM : Matched G S
  · have hM' : Matched G (S.image (aff s a)) := by
      rcases S.eq_empty_or_nonempty with rfl | hS
      · rw [Finset.image_empty]; exact hM
      · exact (matched_img hs a G hS).mpr hM
    unfold destNF
    rw [ite_eq_left hM', ite_eq_left hM]
    have hT := exists_img hs a _ _ (isTopU_img hs a S)
    have hB := exists_img hs a _ _ (isBotU_img hs a S)
    by_cases h : (∃ T, IsTopU S T) ∧ ∃ B, IsBotU S B
    · have h' : (∃ T, IsTopU (S.image (aff s a)) T) ∧ ∃ B, IsBotU (S.image (aff s a)) B :=
        ⟨hT.mpr h.1, hB.mpr h.2⟩
      rw [dite_eq_left h', dite_eq_left h,
        choose_img a (isTopU_img hs a S) (fun _ _ => isTopU_unique) h'.1 h.1,
        choose_img a (isBotU_img hs a S) (fun _ _ => isBotU_unique) h'.2 h.2,
        matchDest_img hs a]
    · rw [dite_eq_right (fun h' => h ⟨hT.mp h'.1, hB.mp h'.2⟩), dite_eq_right h]
  · have hE : ∀ u, (S.erase u).Nonempty := fun u =>
      Finset.nonempty_iff_ne_empty.mpr (fun h => hM (matched_of_small G h))
    have hS : S.Nonempty := (hE 0).mono (Finset.erase_subset _ _)
    unfold destNF
    rw [ite_eq_right (fun h => hM ((matched_img hs a G hS).mp h)), ite_eq_right hM,
      pondMove_img hs a G hE]
    cases pondMove G S with
    | none => rfl
    | some ut =>
      simp only [omap, (aff_inj hs a).eq_iff]
      split_ifs <;> rfl

/-- **The rule is equivariant** under translations and positive scalings, for every pattern `F`
(also with repeated points or without a normal form), every finite set `S` and every point `p`. -/
theorem pondDest_equivariant (F : Multiset P) (S : Finset P) (p a : P) (s : ℝ) (hs : 0 < s) :
    pondDest F (S.image (fun x => s • x + a)) (s • p + a) = s • pondDest F S p + a :=
  destNF_img hs a (nf F) S p

/-- **Obligation 2** of the design (`PondDesign.EquivariantObl`). -/
theorem equivariantObl : EquivariantObl := pondDest_equivariant

end PondDesign

end MobilityMatters.Survey.PatternFormation.OneAxisAPF
