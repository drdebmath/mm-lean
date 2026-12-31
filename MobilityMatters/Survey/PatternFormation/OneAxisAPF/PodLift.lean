module

public import MobilityMatters.Survey.PatternFormation.OneAxisAPF.PodRule

@[expose] public section

/-!
# Algorithm Pod certificate: classes 2, 3, 4 (a robot rises above the others and goes to a tangent axis) (hub task 1758, split)

See `PodRule.lean` for the rule, its classes (`podKind`), `podGood` and `podMeasure`
([Flocchini2008Arbitrary] §5.3, Algorithm Pod serialised; design note on hub task 1758).
-/

namespace MobilityMatters.Survey.PatternFormation.OneAxisAPF

open Classical MobilityMatters.Plane

namespace Pod

/-- The target for a robot `u` in a configuration `S` that is leaving the middle axis. It is the point at height `ystar S u`, with abscissa `ax S - theta (ax S) (S.erase u)` when `u 0 < ax S`, and `ax S + theta (ax S) (S.erase u)` otherwise; thus the abscissa is displaced from the middle axis `ax S` by `theta (ax S) (S.erase u)`, on the side determined by the comparison of `u 0` with `ax S`. -/
noncomputable def liftQTarget (S : Finset P) (u : P) : P :=
  pt (if u 0 < ax S then ax S - theta (ax S) (S.erase u)
      else ax S + theta (ax S) (S.erase u)) (ystar S u)

/-- The target for a robot `u` in a configuration `S` that is going to a tangent axis. It is the point at height `ystar S u`, with abscissa `tanX S u`: `xR S` when `ax S < u 0`, and `xL S` otherwise. -/
noncomputable def liftTanTarget (S : Finset P) (u : P) : P :=
  pt (tanX S u) (ystar S u)

/-- Unpacks the case `podKind S = 2`: the width `wd S` is nonzero, there is no marker (no `v` with `IsMk S v`), and there is a robot `u` with `IsQ S u`. This is the branch of `podKind` reached after the width and marker cases and before the `IsTP` and `IsBU` cases. -/
theorem liftKindTwo {S : Finset P} (hk : podKind S = 2) :
    wd S ≠ 0 ∧ (¬ ∃ v, IsMk S v) ∧ ∃ u, IsQ S u := by
  unfold podKind at hk
  split_ifs at hk <;> simp_all

/-- Unpacks the case `podKind S = 3`: the width `wd S` is nonzero, there is no marker (no `v` with `IsMk S v`), there is no `IsQ` robot, and there is a robot `u` with `IsTP S u`. This is the branch of `podKind` reached after the width, marker and `IsQ` cases and before the `IsBU` case. -/
theorem liftKindThree {S : Finset P} (hk : podKind S = 3) :
    wd S ≠ 0 ∧ (¬ ∃ v, IsMk S v) ∧ (¬ ∃ v, IsQ S v) ∧ ∃ u, IsTP S u := by
  unfold podKind at hk
  split_ifs at hk <;> simp_all

/-- Unpacks the case `podKind S = 4`: the width `wd S` is nonzero, there is no marker (no `v` with `IsMk S v`), there is no `IsQ` robot, there is no `IsTP` robot, and there is a robot `u` with `IsBU S u`. This is the branch of `podKind` reached after the width, marker, `IsQ` and `IsTP` cases. -/
theorem liftKindFour {S : Finset P} (hk : podKind S = 4) :
    wd S ≠ 0 ∧ (¬ ∃ v, IsMk S v) ∧ (¬ ∃ v, IsQ S v) ∧
      (¬ ∃ v, IsTP S v) ∧ ∃ u, IsBU S u := by
  unfold podKind at hk
  split_ifs at hk <;> simp_all

/-- When `wd S ≠ 0`, there is no marker, and `u` satisfies `IsQ S u`, the Pod move `podMove F S` selects `u` (the unique such robot) and sends it to `liftQTarget S u`. The pattern `F` does not enter this branch of `podMove`. -/
theorem liftMoveQ (F : Multiset P) {S : Finset P} {u : P} (hw : wd S ≠ 0)
    (hm : ¬ ∃ v, IsMk S v) (hu : IsQ S u) :
    podMove F S = some (u, liftQTarget S u) := by
  have h : ∃ v, IsQ S v := ⟨u, hu⟩
  have he : choose h = u := IsQ_unique (Classical.choose_spec h) hu
  simp only [podMove, if_neg hw, dif_neg hm, dif_pos h, he, liftQTarget]

/-- When `wd S ≠ 0`, there is no marker, there is no `IsQ` robot, and `u` satisfies `IsTP S u`, the Pod move `podMove F S` selects `u` (the unique such robot) and sends it to `liftTanTarget S u`. The pattern `F` does not enter this branch of `podMove`. -/
theorem liftMoveTP (F : Multiset P) {S : Finset P} {u : P} (hw : wd S ≠ 0)
    (hm : ¬ ∃ v, IsMk S v) (hq : ¬ ∃ v, IsQ S v) (hu : IsTP S u) :
    podMove F S = some (u, liftTanTarget S u) := by
  have h : ∃ v, IsTP S v := ⟨u, hu⟩
  have he : choose h = u := IsTP_unique (Classical.choose_spec h) hu
  simp only [podMove, if_neg hw, dif_neg hm, dif_neg hq, dif_pos h, he, liftTanTarget]

/-- When `wd S ≠ 0`, there is no marker, there is no `IsQ` robot, there is no `IsTP` robot, and `u` satisfies `IsBU S u`, the Pod move `podMove F S` selects `u` (the unique such robot) and sends it to `liftTanTarget S u`. The pattern `F` does not enter this branch of `podMove`. -/
theorem liftMoveBU (F : Multiset P) {S : Finset P} {u : P} (hw : wd S ≠ 0)
    (hm : ¬ ∃ v, IsMk S v) (hq : ¬ ∃ v, IsQ S v) (ht : ¬ ∃ v, IsTP S v)
    (hu : IsBU S u) :
    podMove F S = some (u, liftTanTarget S u) := by
  have h : ∃ v, IsBU S v := ⟨u, hu⟩
  have he : choose h = u := IsBU_unique (Classical.choose_spec h) hu
  simp only [podMove, if_neg hw, dif_neg hm, dif_neg hq, dif_neg ht, dif_pos h, he,
    liftTanTarget]

/-- When `wd S ≠ 0`, `u` is a marker (`IsMk S u`), and `u 1 < ystar S u`, the Pod move `podMove F S` selects `u` (the unique such robot) and sends it vertically upward, keeping its abscissa `u 0`, to the point `pt (u 0) (ystar S u)`. The pattern `F` does not enter this branch of `podMove`. -/
theorem liftMoveMarker (F : Multiset P) {S : Finset P} {u : P} (hw : wd S ≠ 0)
    (hu : IsMk S u) (hy : u 1 < ystar S u) :
    podMove F S = some (u, pt (u 0) (ystar S u)) := by
  have h : ∃ v, IsMk S v := ⟨u, hu⟩
  have he : choose h = u := IsMk_unique (Classical.choose_spec h) hu
  simp only [podMove, if_neg hw, dif_pos h, he, if_pos hy]

/-- Membership in the top row: `u ∈ top S` holds exactly when `u ∈ S` and `u 1 = yT S`, the maximum ordinate of `S`. -/
theorem liftTopMem {S : Finset P} {u : P} :
    u ∈ top S ↔ u ∈ S ∧ u 1 = yT S := by
  unfold top
  exact Finset.mem_filter

/-- If `u ∈ S` and `wd S ≠ 0`, then the width `wd S` is strictly positive. Indeed `xL S ≤ u 0 ≤ xR S` gives `xL S ≤ xR S`, so `wd S = xR S - xL S` is nonnegative and, by `hw`, not zero. -/
theorem liftWidthPos {S : Finset P} {u : P} (hu : u ∈ S) (hw : wd S ≠ 0) :
    0 < wd S := by
  have hl : xL S ≤ u 0 := lo_le hu 0
  have hr : u 0 ≤ xR S := le_hi hu 0
  exact lt_of_le_of_ne (sub_nonneg.mpr (hl.trans hr)) (Ne.symm hw)

/-- A point `q` on the segment from `u` to `d` is a convex combination of `u` and `d`: there are `a b : ℝ`, both nonnegative and summing to `1`, with `q i = a * u i + b * d i` for every coordinate `i : Fin 2`. Moreover `q ≠ d` forces `a > 0`, and `q ≠ u` forces `b > 0`. -/
theorem liftSegmentWeights {u d q : P} (hq : q ∈ segment ℝ u d) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧
      (∀ i : Fin 2, q i = a * u i + b * d i) ∧
      (q ≠ d → 0 < a) ∧ (q ≠ u → 0 < b) := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hq
  refine ⟨a, b, ha, hb, hab, ?_, ?_, ?_⟩
  · intro i
    simp
  · intro h
    by_contra ha'
    have ha0 : a = 0 := le_antisymm (le_of_not_gt ha') ha
    have hb1 : b = 1 := by linarith
    exact h (by simp [ha0, hb1])
  · intro h
    by_contra hb'
    have hb0 : b = 0 := le_antisymm (le_of_not_gt hb') hb
    have ha1 : a = 1 := by linarith
    exact h (by simp [ha1, hb0])

/-- The endpoint `d` lies on the segment from `u` to `d`, as the convex combination with weights `0` on `u` and `1` on `d`. -/
theorem liftRightEndpoint (u d : P) : d ∈ segment ℝ u d := by
  exact ⟨0, 1, le_rfl, zero_le_one, zero_add 1, by simp⟩

/-- A convex combination with nonnegative weights `a` and `b` summing to `1` is bounded above by `z` when both `x` and `y` are at most `z`. -/
theorem liftMixLe {a b x y z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : x ≤ z) (hy : y ≤ z) : a * x + b * y ≤ z := by
  nlinarith only [mul_nonneg ha (sub_nonneg.mpr hx), mul_nonneg hb (sub_nonneg.mpr hy),
    congrArg (fun t : ℝ => t * z) hab]

/-- A convex combination with nonnegative weights `a` and `b` summing to `1` is bounded below by `z` when both `x` and `y` are at least `z`. -/
theorem liftLeMix {a b x y z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : z ≤ x) (hy : z ≤ y) : z ≤ a * x + b * y := by
  nlinarith only [mul_nonneg ha (sub_nonneg.mpr hx), mul_nonneg hb (sub_nonneg.mpr hy),
    congrArg (fun t : ℝ => t * z) hab]

/-- If the weight `a` on the strictly smaller term `x < z` is positive and the other weight `b` is nonnegative with `y ≤ z`, then the convex combination `a * x + b * y` is strictly below `z`. -/
theorem liftMixLt {a b x y z : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : x < z) (hy : y ≤ z) : a * x + b * y < z := by
  nlinarith only [mul_pos ha (sub_pos.mpr hx), mul_nonneg hb (sub_nonneg.mpr hy),
    congrArg (fun t : ℝ => t * z) hab]

/-- If the weight `b` on the strictly larger term `y > z` is positive and the other weight `a` is nonnegative with `x ≥ z`, then the convex combination `a * x + b * y` is strictly above `z`. -/
theorem liftLtMix {a b x y z : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hab : a + b = 1)
    (hx : z ≤ x) (hy : z < y) : z < a * x + b * y := by
  nlinarith only [mul_nonneg ha (sub_nonneg.mpr hx), mul_pos hb (sub_pos.mpr hy),
    congrArg (fun t : ℝ => t * z) hab]

/-- Let `z = a * x + b * y` be a convex combination with nonnegative weights summing to `1`, where `x` and `y` are both different from `A` and lie on the same side of `A` (`y < A ↔ x < A`). Then `z` lies on that same side of `A`, `z ≠ A`, and the distance from `A` adds with the same weights: `|z - A| = a * |x - A| + b * |y - A|`. -/
theorem liftMixSide {a b A x y z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hz : z = a * x + b * y) (hx : x ≠ A) (hy : y ≠ A) (hs : y < A ↔ x < A) :
    (z < A ↔ x < A) ∧ z ≠ A ∧ |z - A| = a * |x - A| + b * |y - A| := by
  by_cases h : x < A
  · have hy' := hs.mpr h
    have hz' : z < A := by
      rw [hz]
      exact (liftMixLe ha hb hab (le_max_left x y) (le_max_right x y)).trans_lt
        (max_lt_iff.mpr ⟨h, hy'⟩)
    refine ⟨iff_of_true hz' h, ne_of_lt hz', ?_⟩
    rw [abs_of_neg (sub_neg.mpr hz'), abs_of_neg (sub_neg.mpr h),
      abs_of_neg (sub_neg.mpr hy')]
    nlinarith only [hz, congrArg (fun t : ℝ => t * A) hab]
  · have hx' : A < x := lt_of_le_of_ne (le_of_not_gt h) hx.symm
    have hy' : A < y := lt_of_le_of_ne (le_of_not_gt (fun hy' => h (hs.mp hy'))) hy.symm
    have hz' : A < z := by
      rw [hz]
      exact (lt_min_iff.mpr ⟨hx', hy'⟩).trans_le
        (liftLeMix ha hb hab (min_le_left x y) (min_le_right x y))
    refine ⟨iff_of_false (not_lt_of_ge hz'.le) h, ne_of_gt hz', ?_⟩
    rw [abs_of_pos (sub_pos.mpr hz'), abs_of_pos (sub_pos.mpr hx'),
      abs_of_pos (sub_pos.mpr hy')]
    nlinarith only [hz, congrArg (fun t : ℝ => t * A) hab]

/-- Replacing `u` by `q` in `S` preserves the horizontal data. Given `u ∈ S`, `q ∉ S.erase u`, and `q 0` between `xL S` and `xR S`, together with `keepL` and `keepR` (if `u` attains the left, resp. right, extreme abscissa, then so does `q`), the new configuration `T = insert q (S.erase u)` has the same `xL`, `xR`, `ax` and `wd` as `S`, erasing `q` from `T` recovers `S.erase u`, and `ystar T q = ystar S u`. -/
theorem liftReplaceData {S : Finset P} {u q : P} (hu : u ∈ S) (hq : q ∉ S.erase u)
    (hl : xL S ≤ q 0) (hr : q 0 ≤ xR S)
    (keepL : u 0 = xL S → q 0 = xL S) (keepR : u 0 = xR S → q 0 = xR S) :
    let T := insert q (S.erase u)
    xL T = xL S ∧ xR T = xR S ∧ ax T = ax S ∧ wd T = wd S ∧
      T.erase q = S.erase u ∧ ystar T q = ystar S u := by
  let T := insert q (S.erase u)
  change xL T = xL S ∧ xR T = xR S ∧ ax T = ax S ∧ wd T = wd S ∧
    T.erase q = S.erase u ∧ ystar T q = ystar S u
  have hqT : q ∈ T := Finset.mem_insert_self _ _
  have hpT {p : P} (hp : p ∈ T) : p = q ∨ p ∈ S := by
    rcases Finset.mem_insert.mp hp with h | h
    · exact Or.inl h
    · exact Or.inr (Finset.mem_erase.mp h).2
  have hL : xL T = xL S := by
    obtain ⟨p, hp, he⟩ := exists_lo ⟨q, hqT⟩ 0
    obtain ⟨r, hrS, hre⟩ := exists_lo ⟨u, hu⟩ 0
    change p 0 = xL T at he
    change r 0 = xL S at hre
    apply le_antisymm
    · by_cases h : r = u
      · calc
          xL T ≤ q 0 := lo_le hqT 0
          _ = xL S := keepL (by simpa only [h] using hre)
      · have hm : r ∈ T := Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h, hrS⟩)
        calc
          xL T ≤ r 0 := lo_le hm 0
          _ = xL S := hre
    · rw [← he]
      rcases hpT hp with h | h
      · simpa only [h] using hl
      · exact lo_le h 0
  have hR : xR T = xR S := by
    obtain ⟨p, hp, he⟩ := exists_hi ⟨q, hqT⟩ 0
    obtain ⟨r, hrS, hre⟩ := exists_hi ⟨u, hu⟩ 0
    change p 0 = xR T at he
    change r 0 = xR S at hre
    apply le_antisymm
    · rw [← he]
      rcases hpT hp with h | h
      · simpa only [h] using hr
      · exact le_hi h 0
    · by_cases h : r = u
      · calc
          xR S = q 0 := (keepR (by simpa only [h] using hre)).symm
          _ ≤ xR T := le_hi hqT 0
      · have hm : r ∈ T := Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h, hrS⟩)
        calc
          xR S = r 0 := hre.symm
          _ ≤ xR T := le_hi hm 0
  have hE : T.erase q = S.erase u := by
    ext p
    constructor
    · intro hp
      obtain ⟨hn, hm⟩ := Finset.mem_erase.mp hp
      exact (Finset.mem_insert.mp hm).resolve_left hn
    · intro hp
      exact Finset.mem_erase.mpr ⟨fun h => hq (h ▸ hp), Finset.mem_insert_of_mem hp⟩
  have hA : ax T = ax S := by
    change (xL T + xR T) / 2 = (xL S + xR S) / 2
    rw [hL, hR]
  have hW : wd T = wd S := by
    change xR T - xL T = xR S - xL S
    rw [hL, hR]
  have hY : ystar T q = ystar S u := by
    change yT (T.erase q) + wd T = yT (S.erase u) + wd S
    rw [hE, hW]
  exact ⟨hL, hR, hA, hW, hE, hY⟩

/-- If `q ∈ S` and every other point `v ∈ S` has strictly smaller ordinate than `q`, then `q` is the unique top-row point: `top S = {q}`. -/
theorem liftTopUnique {S : Finset P} {q : P} (hq : q ∈ S)
    (hhigh : ∀ v ∈ S, v ≠ q → v 1 < q 1) : top S = {q} := by
  have hqy : q 1 = yT S := by
    refine le_antisymm (show q 1 ≤ yT S from le_hi hq 1) ?_
    obtain ⟨v, hv, hy⟩ := exists_hi ⟨q, hq⟩ 1
    calc
      yT S = v 1 := hy.symm
      _ ≤ q 1 := by
        by_cases he : v = q
        · exact le_of_eq (congrArg (fun p : P => p 1) he)
        · exact (hhigh v hv he).le
  ext v
  rw [liftTopMem, Finset.mem_singleton]
  constructor
  · rintro ⟨hv, hy⟩
    by_contra hn
    exact (ne_of_lt (hhigh v hv hn)) (hy.trans hqy.symm)
  · rintro rfl
    exact ⟨hq, hqy⟩

/-- If `q 1` exceeds `yT X`, the maximum ordinate of `X`, then inserting `q` makes it the unique top-row point: `top (insert q X) = {q}`. -/
theorem liftTopAbove {X : Finset P} {q : P} (hy : yT X < q 1) :
    top (insert q X) = {q} := by
  refine liftTopUnique (Finset.mem_insert_self _ _) ?_
  intro v hv hn
  have hx := (Finset.mem_insert.mp hv).resolve_left hn
  exact (show v 1 ≤ yT X from le_hi hx 1).trans_lt hy

/-- The mirror `mir A q` of `q` across the vertical line through abscissa `A` differs from `q` whenever `q 0 ≠ A`. -/
theorem liftMirrorNe {A : ℝ} {q : P} (hq : q 0 ≠ A) : mir A q ≠ q := by
  intro he
  have hx := congrArg (fun p : P => p 0) he
  simp only [mir, pt_apply0] at hx
  exact hq (by linarith)

/-- If `q` is the unique top-row point of `T` (`top T = {q}`) and `q 0 ≠ ax T`, then the mirror of `q` across the middle axis `ax T` is not in `T`: it would have the same ordinate, hence also lie in the top row, contradicting uniqueness. -/
theorem liftMirrorAbsent {T : Finset P} {q : P} (ht : top T = {q}) (hq : q 0 ≠ ax T) :
    mir (ax T) q ∉ T := by
  intro hm
  have hqt : q ∈ top T := by simp only [ht, Finset.mem_singleton]
  have hy : mir (ax T) q 1 = q 1 := pt_apply1 _ _
  have hmt := liftTopMem.mpr ⟨hm, hy.trans (liftTopMem.mp hqt).2⟩
  exact liftMirrorNe hq (by simpa only [ht, Finset.mem_singleton] using hmt)

/-- If `q` is the unique top-row point of `T` (`top T = {q}`) and `q` is not an `IsQ` robot of `T`, then `T` has no `IsQ` robot at all. -/
theorem liftNoQOfTop {T : Finset P} {q : P} (ht : top T = {q}) (hn : ¬ IsQ T q) :
    ¬ ∃ v, IsQ T v := by
  rintro ⟨v, hv⟩
  by_cases he : v = q
  · exact hn (he ▸ hv)
  have hqt : q ∈ top T := by simp only [ht, Finset.mem_singleton]
  obtain ⟨hq, hqy⟩ := liftTopMem.mp hqt
  have hte : top (T.erase v) = {q} := by
    refine liftTopUnique (Finset.mem_erase.mpr ⟨Ne.symm he, hq⟩) ?_
    intro p hp hpq
    have hpT := (Finset.mem_erase.mp hp).2
    have hpy : p 1 ≤ yT T := le_hi hpT 1
    apply lt_of_le_of_ne (by simpa only [← hqy] using hpy)
    intro hy
    have hpt := liftTopMem.mpr ⟨hpT, hy.trans hqy⟩
    exact hpq (by simpa only [ht, Finset.mem_singleton] using hpt)
  have hcard := hv.2.2.2.1
  rw [hte, Finset.card_singleton] at hcard
  omega

theorem liftNoMarkerOfSym {X : Finset P} {q : P}
    (hn : ¬ OnTan (insert q X) q) (hB : Bsym (ax (insert q X)) X) :
    ¬ ∃ v, IsMk (insert q X) v := by
  rintro ⟨v, hv, hTan, hMir⟩
  obtain ⟨hvm, hvy⟩ := liftTopMem.mp hv
  have hvX : v ∈ X := (Finset.mem_insert.mp hvm).resolve_left (fun he => hn (he ▸ hTan))
  obtain ⟨p, hp, hpy⟩ := exists_hi ⟨v, hvX⟩ 1
  have hy : yT X ≤ v 1 := by
    calc
      yT X = p 1 := hpy.symm
      _ ≤ yT (insert q X) := le_hi (Finset.mem_insert_of_mem hp) 1
      _ = v 1 := hvy.symm
  have hvt := liftTopMem.mpr ⟨hvX, le_antisymm (le_hi hvX 1) hy⟩
  exact hMir (Finset.mem_insert_of_mem (hB.2 v hvt).2)

theorem liftTPOfTop {T : Finset P} {q : P} (ht : top T = {q})
    (hn : ¬ OnTan T q) (hq : q 0 ≠ ax T) : IsTP T q := by
  refine ⟨by simp only [ht, Finset.mem_singleton], hn, hq, liftMirrorAbsent ht hq, ?_⟩
  intro v hv _ _ _
  have he : v = q := by simpa only [ht, Finset.mem_singleton] using hv
  subst v
  exact le_rfl

theorem liftQPath (F : Multiset P) {S : Finset P} {u q : P} (hw : wd S ≠ 0)
    (hu : IsQ S u) (hq : q ∈ segment ℝ u (liftQTarget S u)) :
    let T := insert q (S.erase u)
    q ∉ S.erase u ∧
      (q ≠ liftQTarget S u → podKind T = 2 ∧ podMove F T = some (q, liftQTarget S u)) ∧
      (q = liftQTarget S u → podKind T = 3) := by
  let X := S.erase u
  let T := insert q X
  let d := liftQTarget S u
  change q ∉ X ∧ (q ≠ d → podKind T = 2 ∧ podMove F T = some (q, d)) ∧
    (q = d → podKind T = 3)
  obtain ⟨hum, hu0, hclose, hB⟩ := hu
  change |u 0 - ax S| < theta (ax S) X at hclose
  change Bsym (ax S) X at hB
  have hθ : 0 < theta (ax S) X := (abs_nonneg _).trans_lt hclose
  have hwp := liftWidthPos hum hw
  have hax : ax S = (xL S + xR S) / 2 := rfl
  have hwd : wd S = xR S - xL S := rfl
  have hθw : theta (ax S) X ≤ wd S / 4 := by
    have hcard : 0 < (top X).card := by
      have := hB.1
      omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hcard
    have hvX := (liftTopMem.mp hv).1
    have hvS := (Finset.mem_erase.mp hvX).2
    have hl : xL S ≤ v 0 := lo_le hvS 0
    have hr : v 0 ≤ xR S := le_hi hvS 0
    have hd : |v 0 - ax S| ≤ wd S / 2 :=
      abs_le.mpr ⟨by linarith only [hax, hwd, hl], by linarith only [hax, hwd, hr]⟩
    linarith only [hd, theta_le hvX (hB.2 v hv).1]
  have hdx : (d 0 < ax S ↔ u 0 < ax S) ∧ d 0 ≠ ax S ∧
      |d 0 - ax S| = theta (ax S) X := by
    by_cases h : u 0 < ax S
    · have he : d 0 = ax S - theta (ax S) X := by
        simp only [d, liftQTarget, if_pos h, pt_apply0, X]
      have hd : d 0 < ax S := by linarith only [he, hθ]
      refine ⟨iff_of_true hd h, ne_of_lt hd, ?_⟩
      rw [abs_of_neg (sub_neg.mpr hd)]
      linarith only [he]
    · have he : d 0 = ax S + theta (ax S) X := by
        simp only [d, liftQTarget, if_neg h, pt_apply0, X]
      have hd : ax S < d 0 := by linarith only [he, hθ]
      refine ⟨iff_of_false (not_lt_of_ge hd.le) h, ne_of_gt hd, ?_⟩
      rw [abs_of_pos (sub_pos.mpr hd)]
      linarith only [he]
  obtain ⟨a, b, ha, hb, hab, hcoord, hap, _⟩ := liftSegmentWeights (d := d) hq
  obtain ⟨hside, hq0, habs⟩ := liftMixSide ha hb hab (hcoord 0) hu0 hdx.2.1 hdx.1
  have hdist : |q 0 - ax S| ≤ theta (ax S) X := by
    rw [habs, hdx.2.2]
    exact liftMixLe ha hb hab hclose.le le_rfl
  have hfree : q ∉ X := by
    intro hm
    linarith only [hdist, theta_le hm hq0, hθ]
  have inside {p : P} (hp : |p 0 - ax S| ≤ theta (ax S) X) :
      xL S < p 0 ∧ p 0 < xR S := by
    obtain ⟨hl, hr⟩ := abs_le.mp hp
    constructor <;> linarith only [hl, hr, hθw, hax, hwd, hwp]
  obtain ⟨hul, hur⟩ := inside hclose.le
  obtain ⟨hql, hqr⟩ := inside hdist
  obtain ⟨hL, hR, hA, hW, hE, hY⟩ :=
    liftReplaceData hum hfree hql.le hqr.le
      (fun h => ((ne_of_gt hul) h).elim) (fun h => ((ne_of_lt hur) h).elim)
  change xL T = xL S at hL
  change xR T = xR S at hR
  change ax T = ax S at hA
  change wd T = wd S at hW
  change T.erase q = X at hE
  change ystar T q = ystar S u at hY
  have hwT : wd T ≠ 0 := by simpa only [hW] using hw
  have hq0T : q 0 ≠ ax T := by simpa only [hA] using hq0
  have hTan : ¬ OnTan T q := by
    rintro (hl | hr)
    · exact (ne_of_gt hql) (hl.trans hL)
    · exact (ne_of_lt hqr) (hr.trans hR)
  have hBT : Bsym (ax T) X := by simpa only [hA] using hB
  have hnM : ¬ ∃ v, IsMk T v := liftNoMarkerOfSym hTan hBT
  refine ⟨hfree, ?_, ?_⟩
  · intro hn
    have hlt : |q 0 - ax S| < theta (ax S) X := by
      rw [habs, hdx.2.2]
      exact liftMixLt (hap hn) hb hab hclose le_rfl
    have hQ : IsQ T q := by
      refine ⟨Finset.mem_insert_self _ _, hq0T, ?_, ?_⟩
      · change |q 0 - ax T| < theta (ax T) (T.erase q)
        rwa [hA, hE]
      · change Bsym (ax T) (T.erase q)
        rwa [hE]
    have htarget : liftQTarget T q = d := by
      change
        pt (if q 0 < ax T then ax T - theta (ax T) (T.erase q)
          else ax T + theta (ax T) (T.erase q)) (ystar T q) =
        pt (if u 0 < ax S then ax S - theta (ax S) X
          else ax S + theta (ax S) X) (ystar S u)
      rw [hA, hE, hY]
      by_cases h : u 0 < ax S
      · simp only [if_pos h, if_pos (hside.mpr h)]
      · simp only [if_neg h, if_neg (fun hq' => h (hside.mp hq'))]
    refine ⟨?_, by simpa only [htarget] using liftMoveQ F hwT hnM hQ⟩
    simp only [podKind, if_neg hwT, if_neg hnM, if_pos (show ∃ v, IsQ T v from ⟨q, hQ⟩)]
  · intro he
    have hy : q 1 = yT X + wd S := by
      simp only [he, d, liftQTarget, pt_apply1, ystar, X]
    have ht : top T = {q} := liftTopAbove (by linarith only [hy, hwp])
    have hnQ : ¬ ∃ v, IsQ T v := liftNoQOfTop ht (by
      intro hQ
      have h := hQ.2.2.1
      change |q 0 - ax T| < theta (ax T) (T.erase q) at h
      rw [hA, hE, he, hdx.2.2] at h
      exact (lt_irrefl _) h)
    have hTP := liftTPOfTop ht hTan hq0T
    simp only [podKind, if_neg hwT, if_neg hnM, if_neg hnQ,
      if_pos (show ∃ v, IsTP T v from ⟨q, hTP⟩)]

theorem liftTanPath (F : Multiset P) {S : Finset P} {u q : P} (hw : wd S ≠ 0)
    (hu : u ∈ top S) (hu0 : u 0 ≠ ax S) (hnQ : ¬ IsQ S u)
    (hRises : OnTan S u → u 1 < ystar S u)
    (hq : q ∈ segment ℝ u (liftTanTarget S u)) :
    let T := insert q (S.erase u)
    q ∉ S.erase u ∧
      (q ≠ u → q ≠ liftTanTarget S u →
        podKind T ≤ 4 ∧ podMove F T = some (q, liftTanTarget S u)) ∧
      (q = liftTanTarget S u → IsMk T q ∧ wd T ≠ 0 ∧ ystar T q = q 1) := by
  let X := S.erase u
  let T := insert q X
  let d := liftTanTarget S u
  change q ∉ X ∧ (q ≠ u → q ≠ d → podKind T ≤ 4 ∧ podMove F T = some (q, d)) ∧
    (q = d → IsMk T q ∧ wd T ≠ 0 ∧ ystar T q = q 1)
  obtain ⟨hum, huy⟩ := liftTopMem.mp hu
  have hwp := liftWidthPos hum hw
  have hul : xL S ≤ u 0 := lo_le hum 0
  have hur : u 0 ≤ xR S := le_hi hum 0
  have hax : ax S = (xL S + xR S) / 2 := rfl
  have hwd : wd S = xR S - xL S := rfl
  have hlA : xL S < ax S := by linarith only [hax, hwd, hwp]
  have hAr : ax S < xR S := by linarith only [hax, hwd, hwp]
  have hd0 : d 0 = tanX S u := pt_apply0 _ _
  have hdY : d 1 = ystar S u := pt_apply1 _ _
  have hdX : yT X < d 1 := by
    have h : d 1 = yT X + wd S := hdY
    linarith only [h, hwp]
  have hd : (d 0 < ax S ↔ u 0 < ax S) ∧ d 0 ≠ ax S ∧
      |u 0 - ax S| ≤ |d 0 - ax S| ∧ OnTan S d := by
    by_cases h : ax S < u 0
    · have he : d 0 = xR S := by simp only [hd0, tanX, if_pos h]
      have hr : ax S < d 0 := by simpa only [he] using hAr
      refine ⟨iff_of_false (not_lt_of_ge hr.le) (not_lt_of_ge h.le), ne_of_gt hr, ?_, Or.inr he⟩
      rw [abs_of_pos (sub_pos.mpr h), abs_of_pos (sub_pos.mpr hr)]
      linarith only [hur, he]
    · have he : d 0 = xL S := by simp only [hd0, tanX, if_neg h]
      have hl : u 0 < ax S := lt_of_le_of_ne (le_of_not_gt h) hu0
      have hdl : d 0 < ax S := by simpa only [he] using hlA
      refine ⟨iff_of_true hdl hl, ne_of_lt hdl, ?_, Or.inl he⟩
      rw [abs_of_neg (sub_neg.mpr hl), abs_of_neg (sub_neg.mpr hdl)]
      linarith only [hul, he]
  obtain ⟨a, b, ha, hb, hab, hcoord, hap, hbp⟩ := liftSegmentWeights (d := d) hq
  obtain ⟨hside, hq0, habs⟩ := liftMixSide ha hb hab (hcoord 0) hu0 hd.2.1 hd.1
  have hdist : |u 0 - ax S| ≤ |q 0 - ax S| := by
    rw [habs]
    exact liftLeMix ha hb hab le_rfl hd.2.2.1
  have hdlr : xL S ≤ d 0 ∧ d 0 ≤ xR S := by
    rcases hd.2.2.2 with hl | hr
    · rw [hl]
      exact ⟨le_rfl, hul.trans hur⟩
    · rw [hr]
      exact ⟨hul.trans hur, le_rfl⟩
  have hql : xL S ≤ q 0 := by
    rw [hcoord 0]
    exact liftLeMix ha hb hab hul hdlr.1
  have hqr : q 0 ≤ xR S := by
    rw [hcoord 0]
    exact liftMixLe ha hb hab hur hdlr.2
  have hyu : yT X ≤ u 1 := by
    obtain ⟨v, hv, hy⟩ := exists_hi (erase_ne hw u) 1
    calc
      yT X = v 1 := hy.symm
      _ ≤ yT S := le_hi (Finset.mem_erase.mp hv).2 1
      _ = u 1 := huy.symm
  have hAbove (hne : q ≠ u) : yT X < q 1 := by
    rw [hcoord 1]
    exact liftLtMix ha (hbp hne) hab hyu hdX
  have hfree : q ∉ X := by
    intro hm
    have hne := (Finset.mem_erase.mp hm).1
    exact (not_lt_of_ge (show q 1 ≤ yT X from le_hi hm 1)) (hAbove hne)
  have keepL (h : u 0 = xL S) : q 0 = xL S := by
    have he : d 0 = xL S := by
      simp only [hd0, tanX, h, if_neg (not_lt_of_ge hlA.le)]
    rw [hcoord 0, h, he, ← add_mul, hab, one_mul]
  have keepR (h : u 0 = xR S) : q 0 = xR S := by
    have he : d 0 = xR S := by simp only [hd0, tanX, h, if_pos hAr]
    rw [hcoord 0, h, he, ← add_mul, hab, one_mul]
  obtain ⟨hL, hR, hA, hW, hE, hY⟩ := liftReplaceData hum hfree hql hqr keepL keepR
  change xL T = xL S at hL
  change xR T = xR S at hR
  change ax T = ax S at hA
  change wd T = wd S at hW
  change T.erase q = X at hE
  change ystar T q = ystar S u at hY
  have hwT : wd T ≠ 0 := by simpa only [hW] using hw
  have hq0T : q 0 ≠ ax T := by simpa only [hA] using hq0
  refine ⟨hfree, ?_, ?_⟩
  · intro hqu hqd
    have ht : top T = {q} := liftTopAbove (hAbove hqu)
    have hright : ax T < q 0 ↔ ax S < u 0 := by
      rw [hA]
      constructor
      · intro h
        by_contra hn
        exact (not_lt_of_ge h.le) (hside.mpr (lt_of_le_of_ne (le_of_not_gt hn) hu0))
      · intro h
        exact lt_of_le_of_ne (le_of_not_gt (fun hh => (not_lt_of_ge h.le) (hside.mp hh))) hq0.symm
    have hTan : tanX T q = tanX S u := by
      by_cases h : ax S < u 0
      · simp only [tanX, if_pos h, if_pos (hright.mpr h), hR]
      · simp only [tanX, if_neg h, if_neg (fun hq' => h (hright.mp hq')), hL]
    by_cases hqt : OnTan T q
    · have hqx : q 0 = d 0 := by
        have he : q 0 = tanX T q := by
          change q 0 = (if ax T < q 0 then xR T else xL T)
          rcases hqt with hl | hr
          · have h : ¬ ax T < q 0 := by
              rw [hA, hl, hL]
              exact not_lt_of_ge hlA.le
            simpa only [if_neg h] using hl
          · have h : ax T < q 0 := by
              rwa [hA, hr, hR]
            simpa only [if_pos h] using hr
        exact he.trans (hTan.trans hd0.symm)
      have huTan : OnTan S u := by
        have hh := hcoord 0
        rw [hqx] at hh
        have hz : a * (u 0 - d 0) = 0 := by
          nlinarith only [hh, congrArg (fun t : ℝ => t * d 0) hab]
        have he := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (hap hqd).ne')
        rcases hd.2.2.2 with hl | hr
        · exact Or.inl (he.trans hl)
        · exact Or.inr (he.trans hr)
      have hUp : q 1 < ystar T q := by
        rw [hY, ← hdY, hcoord 1]
        exact liftMixLt (hap hqd) hb hab (by simpa only [hdY] using hRises huTan) le_rfl
      have hM : IsMk T q :=
        ⟨by simp only [ht, Finset.mem_singleton], hqt, liftMirrorAbsent ht hq0T⟩
      have hk : podKind T = 1 := by
        simp only [podKind, if_neg hwT, if_pos (show ∃ v, IsMk T v from ⟨q, hM⟩)]
      have htarget : pt (q 0) (ystar T q) = d :=
        P_ext ((pt_apply0 _ _).trans hqx) ((pt_apply1 _ _).trans (hY.trans hdY.symm))
      exact ⟨by omega, by simpa only [htarget] using liftMoveMarker F hwT hM hUp⟩
    · have hnM : ¬ ∃ v, IsMk T v := by
        rintro ⟨v, hv, hvTan, -⟩
        have he : v = q := by simpa only [ht, Finset.mem_singleton] using hv
        exact hqt (he ▸ hvTan)
      have hnQT : ¬ ∃ v, IsQ T v := liftNoQOfTop ht (by
        intro hQ
        have hclose := hQ.2.2.1
        have hsym := hQ.2.2.2
        change |q 0 - ax T| < theta (ax T) (T.erase q) at hclose
        change Bsym (ax T) (T.erase q) at hsym
        rw [hA, hE] at hclose hsym
        exact hnQ ⟨hum, hu0, hdist.trans_lt hclose, hsym⟩)
      have hTP := liftTPOfTop ht hqt hq0T
      have hk : podKind T = 3 := by
        simp only [podKind, if_neg hwT, if_neg hnM, if_neg hnQT,
          if_pos (show ∃ v, IsTP T v from ⟨q, hTP⟩)]
      have htarget : liftTanTarget T q = d := by
        change pt (tanX T q) (ystar T q) = pt (tanX S u) (ystar S u)
        rw [hTan, hY]
      exact ⟨by omega, by simpa only [htarget] using liftMoveTP F hwT hnM hnQT hTP⟩
  · intro he
    have hy : q 1 = d 1 := congrArg (fun p : P => p 1) he
    have ht : top T = {q} := liftTopAbove (by simpa only [hy] using hdX)
    have hTan : OnTan T q := by
      change q 0 = xL T ∨ q 0 = xR T
      rw [hL, hR, he]
      exact hd.2.2.2
    exact ⟨⟨by simp only [ht, Finset.mem_singleton], hTan, liftMirrorAbsent ht hq0T⟩,
      hwT, hY.trans (hy.trans hdY).symm⟩

theorem liftBUHeight {S : Finset P} {u : P} (hw : wd S ≠ 0) (hu : IsBU S u) :
    u 0 ≠ ax S ∧ u 1 < ystar S u := by
  have htop := hu.2.2.1
  obtain ⟨h0, hm⟩ := hu.1.2 u htop
  have hx : mir (ax S) u ∈ S.erase u := Finset.mem_erase.mpr ⟨liftMirrorNe h0, hm⟩
  have hy : mir (ax S) u 1 = u 1 := pt_apply1 _ _
  have hle : u 1 ≤ yT (S.erase u) := by
    rw [← hy]
    exact le_hi hx 1
  have hwp := liftWidthPos (liftTopMem.mp htop).1 hw
  refine ⟨h0, ?_⟩
  unfold ystar
  linarith only [hle, hwp]

theorem liftTargetIndex {F : Multiset P} {n : ℕ} {c : Fin n → P} {m : Fin n} {d : P}
    (hc : Function.Injective c) (hm : podMove F (Finset.univ.image c) = some (c m, d))
    (i : Fin n) : tgt podRule F c i true = if i = m then d else c i := by
  change podDest F (Finset.univ.image c) (c i) = _
  rw [podDest_of_some hm]
  by_cases hi : i = m
  · subst i
    simp
  · have hn : c i ≠ c m := fun he => hi (hc he)
    simp only [Prod.fst, Prod.snd, if_neg hi, if_neg hn]

theorem liftEraseIndex {n : ℕ} {c : Fin n → P} {i m : Fin n}
    (hc : Function.Injective c) (hi : i ≠ m) : c i ∈ (Finset.univ.image c).erase (c m) :=
  Finset.mem_erase.mpr ⟨fun h => hi (hc h), Finset.mem_image_of_mem c (Finset.mem_univ i)⟩

theorem liftReplaceConfig {n : ℕ} {c c' : Fin n → P} {m : Fin n}
    (hc : Function.Injective c) (hf : ∀ i, i ≠ m → c' i = c i)
    (hn : c' m ∉ (Finset.univ.image c).erase (c m)) :
    Function.Injective c' ∧
      Finset.univ.image c' = insert (c' m) ((Finset.univ.image c).erase (c m)) := by
  constructor
  · intro i j hij
    by_cases hi : i = m
    · subst i
      by_contra hj
      apply hn
      rw [hij, hf j (Ne.symm hj)]
      exact liftEraseIndex hc (Ne.symm hj)
    · by_cases hj : j = m
      · subst j
        exfalso
        apply hn
        rw [← hij, hf i hi]
        exact liftEraseIndex hc hi
      · exact hc ((hf i hi).symm.trans (hij.trans (hf j hj)))
  · ext p
    constructor
    · intro hp
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
      by_cases he : i = m
      · subst i
        exact Finset.mem_insert_self _ _
      · rw [hf i he]
        exact Finset.mem_insert_of_mem (liftEraseIndex hc he)
    · intro hp
      rcases Finset.mem_insert.mp hp with he | hp
      · exact Finset.mem_image.mpr ⟨m, Finset.mem_univ m, he.symm⟩
      · obtain ⟨hnp, hpm⟩ := Finset.mem_erase.mp hp
        obtain ⟨i, hi, he⟩ := Finset.mem_image.mp hpm
        have him : i ≠ m := fun h => hnp (he.symm.trans (congrArg c h))
        exact Finset.mem_image.mpr ⟨i, hi, (hf i him).trans he⟩

theorem liftKeepConfig {F : Multiset P} {n : ℕ} {c c' : Fin n → P} {m : Fin n} {d : P}
    (hc : Function.Injective c) (hk : podKind (Finset.univ.image c) ≤ 4)
    (hm : podMove F (Finset.univ.image c) = some (c m, d)) (hI : BatchInter podRule F c c')
    (hpath : ∀ q ∈ segment ℝ (c m) d, q ≠ c m → q ≠ d →
      q ∉ (Finset.univ.image c).erase (c m) ∧
        podKind (insert q ((Finset.univ.image c).erase (c m))) ≤ 4 ∧
        podMove F (insert q ((Finset.univ.image c).erase (c m))) = some (q, d)) :
    podGood c' ∧ ∀ i, tgt podRule F c' i true = tgt podRule F c i true := by
  have ht := liftTargetIndex hc hm
  have htm : tgt podRule F c m true = d := by
    rw [ht m, if_pos (rfl : m = m)]
  have htFixed (i : Fin n) (hi : i ≠ m) : tgt podRule F c i true = c i := by
    rw [ht i, if_neg hi]
  have hf : ∀ i, i ≠ m → c' i = c i := by
    intro i hi
    have hs := hI.1 i
    change c' i ∈ segment ℝ (c i) (tgt podRule F c i true) at hs
    rw [htFixed i hi, segment_same] at hs
    exact Set.mem_singleton_iff.mp hs
  have hseg : c' m ∈ segment ℝ (c m) d := by
    rw [← htm]
    exact hI.1 m
  have hnd : c' m ≠ d := by
    obtain ⟨i, hi⟩ := hI.2
    by_cases he : i = m
    · subst i
      rwa [htm] at hi
    · exact (hi ((hf i he).trans (htFixed i he).symm)).elim
  by_cases he : c' m = c m
  · have hcc : c' = c := by
      funext i
      by_cases hi : i = m
      · simpa only [hi] using he
      · exact hf i hi
    subst c'
    exact ⟨⟨hc, hk⟩, fun _ => rfl⟩
  · obtain ⟨hn, hk', hm'⟩ := hpath (c' m) hseg he hnd
    obtain ⟨hc', hS⟩ := liftReplaceConfig hc hf hn
    have hmove : podMove F (Finset.univ.image c') = some (c' m, d) := by rwa [hS]
    refine ⟨⟨hc', by rwa [hS]⟩, ?_⟩
    intro i
    rw [liftTargetIndex hc' hmove i, ht i]
    by_cases hi : i = m
    · simp only [if_pos hi]
    · simpa only [if_neg hi] using hf i hi

theorem liftNextConfig {F : Multiset P} {n : ℕ} {c : Fin n → P} {m : Fin n} {d : P}
    (hc : Function.Injective c) (hm : podMove F (Finset.univ.image c) = some (c m, d))
    (hn : d ∉ (Finset.univ.image c).erase (c m)) :
    Function.Injective (fun i => tgt podRule F c i true) ∧
      Finset.univ.image (fun i => tgt podRule F c i true) =
        insert d ((Finset.univ.image c).erase (c m)) := by
  have ht := liftTargetIndex hc hm
  have htm : tgt podRule F c m true = d := by
    rw [ht m, if_pos (rfl : m = m)]
  have hf : ∀ i, i ≠ m → tgt podRule F c i true = c i := by
    intro i hi
    rw [ht i, if_neg hi]
  have hn' : tgt podRule F c m true ∉ (Finset.univ.image c).erase (c m) := by
    rwa [htm]
  obtain ⟨hi, hS⟩ := liftReplaceConfig (c' := fun i => tgt podRule F c i true) hc hf hn'
  change Finset.univ.image (fun i => tgt podRule F c i true) =
    insert (tgt podRule F c m true) ((Finset.univ.image c).erase (c m)) at hS
  rw [htm] at hS
  exact ⟨hi, hS⟩

theorem liftPlainMeasure (F : Multiset P) {n : ℕ} {c : Fin n → P}
    (hk : podKind (Finset.univ.image c) ≠ 0) (hm : ¬ ∃ u, IsMk (Finset.univ.image c) u) :
    podMeasure F c = if podKind (Finset.univ.image c) = 2 then 3 * n + 4 else 3 * n + 3 := by
  simp only [podMeasure, if_neg hk, dif_neg hm]

theorem liftMarkerMeasure (F : Multiset P) {n : ℕ} {c : Fin n → P} {u : P}
    (hc : Function.Injective c) (hw : wd (Finset.univ.image c) ≠ 0)
    (hu : IsMk (Finset.univ.image c) u) (hy : ystar (Finset.univ.image c) u ≤ u 1) :
    podMeasure F c ≤ 2 * n + 1 := by
  have hm : ∃ v, IsMk (Finset.univ.image c) v := ⟨u, hu⟩
  have he : choose hm = u := IsMk_unique (Classical.choose_spec hm) hu
  have hk : podKind (Finset.univ.image c) = 1 := by
    simp only [podKind, if_neg hw, if_pos hm]
  have hk0 : podKind (Finset.univ.image c) ≠ 0 := by omega
  have hcard : ((Finset.univ.image c).filter (fun p => p 0 ≠ u 0)).card ≤ n := by
    calc
      _ ≤ (Finset.univ.image c).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = n := by simp [Finset.card_image_of_injective _ hc]
  simp only [podMeasure, if_neg hk0, dif_pos hm, he, if_neg (not_lt_of_ge hy)]
  omega

theorem liftNextTanConfig (F : Multiset P) {n : ℕ} {c : Fin n → P} {m : Fin n}
    (hc : Function.Injective c)
    (hk : podKind (Finset.univ.image c) = 3 ∨ podKind (Finset.univ.image c) = 4)
    (hw : wd (Finset.univ.image c) ≠ 0) (hm : ¬ ∃ v, IsMk (Finset.univ.image c) v)
    (hu : c m ∈ top (Finset.univ.image c)) (hu0 : c m 0 ≠ ax (Finset.univ.image c))
    (hnQ : ¬ IsQ (Finset.univ.image c) (c m))
    (hRises : OnTan (Finset.univ.image c) (c m) → c m 1 < ystar (Finset.univ.image c) (c m))
    (hmove : podMove F (Finset.univ.image c) =
      some (c m, liftTanTarget (Finset.univ.image c) (c m))) :
    podGood (fun i => tgt podRule F c i true) ∧
      podMeasure F (fun i => tgt podRule F c i true) < podMeasure F c := by
  let d := liftTanTarget (Finset.univ.image c) (c m)
  let c' := fun i => tgt podRule F c i true
  obtain ⟨hfree, _, hend⟩ := liftTanPath F hw hu hu0 hnQ hRises (liftRightEndpoint (c m) d)
  obtain ⟨hMk, hwT, hyT⟩ := hend rfl
  obtain ⟨hc', hS⟩ := liftNextConfig hc hmove hfree
  change Finset.univ.image c' = insert d ((Finset.univ.image c).erase (c m)) at hS
  have hMk' : IsMk (Finset.univ.image c') d := by rwa [hS]
  have hw' : wd (Finset.univ.image c') ≠ 0 := by rwa [hS]
  have hy' : ystar (Finset.univ.image c') d = d 1 := by rwa [hS]
  have hk' : podKind (Finset.univ.image c') = 1 := by
    simp only [podKind, if_neg hw', if_pos (show ∃ v, IsMk (Finset.univ.image c') v from ⟨d, hMk'⟩)]
  have hm' : podMeasure F c' ≤ 2 * n + 1 := liftMarkerMeasure F hc' hw' hMk' hy'.le
  have hk0 : podKind (Finset.univ.image c) ≠ 0 := by omega
  have hk2 : podKind (Finset.univ.image c) ≠ 2 := by omega
  have hm0 : podMeasure F c = 3 * n + 3 := by
    rw [liftPlainMeasure F hk0 hm, if_neg hk2]
  change podGood c' ∧ podMeasure F c' < podMeasure F c
  refine ⟨⟨hc', hk'.le.trans (by decide)⟩, ?_⟩
  rw [hm0]
  omega

/-- **`keep`, class 2** (a robot leaves the middle axis): every unfinished intermediate configuration of
the batch is good and gives every robot its target in `c`. -/
theorem pod_keep_Q (F : Multiset P) (hnd : F.Nodup) (hodd : Odd F.card) (hv : VerticalPattern F) {n : ℕ}
    (hn : F.card = n) (c : Fin n → P) (hc : Function.Injective c)
    (hk : podKind (Finset.univ.image c) = 2) (c' : Fin n → P) (hI : BatchInter podRule F c c') :
    podGood c' ∧ ∀ i, tgt podRule F c' i true = tgt podRule F c i true := by
  obtain ⟨hw, hm, u, hu⟩ := liftKindTwo hk
  obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hu.1
  apply liftKeepConfig hc (by omega) (liftMoveQ F hw hm hu) hI
  intro q hq _ hndest
  obtain ⟨hfree, hkeep, _⟩ := liftQPath F hw hu hq
  obtain ⟨hkq, hmove⟩ := hkeep hndest
  exact ⟨hfree, by omega, hmove⟩

/-- **`next`, class 2** (a robot leaves the middle axis): when the batch is done, the configuration is good and of
smaller measure. -/
theorem pod_next_Q (F : Multiset P) (hnd : F.Nodup) (hodd : Odd F.card) (hv : VerticalPattern F) {n : ℕ}
    (hn : F.card = n) (c : Fin n → P) (hc : Function.Injective c)
    (hk : podKind (Finset.univ.image c) = 2) (hmv : ∃ i, tgt podRule F c i true ≠ c i) :
    podGood (fun i => tgt podRule F c i true) ∧
      podMeasure F (fun i => tgt podRule F c i true) < podMeasure F c := by
  obtain ⟨hw, hm, u, hu⟩ := liftKindTwo hk
  obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hu.1
  let d := liftQTarget (Finset.univ.image c) (c m)
  let c' := fun i => tgt podRule F c i true
  obtain ⟨hfree, _, hend⟩ := liftQPath F hw hu (liftRightEndpoint (c m) d)
  obtain ⟨hc', hS⟩ := liftNextConfig hc (liftMoveQ F hw hm hu) hfree
  change Finset.univ.image c' = insert d ((Finset.univ.image c).erase (c m)) at hS
  have hk' : podKind (Finset.univ.image c') = 3 := by
    rw [hS]
    exact hend rfl
  obtain ⟨_, hm', _, _⟩ := liftKindThree hk'
  have hk0 : podKind (Finset.univ.image c) ≠ 0 := by omega
  have hk'0 : podKind (Finset.univ.image c') ≠ 0 := by omega
  have hk'2 : podKind (Finset.univ.image c') ≠ 2 := by omega
  have hfirst : podMeasure F c = 3 * n + 4 := by
    rw [liftPlainMeasure F hk0 hm, if_pos hk]
  have hlast : podMeasure F c' = 3 * n + 3 := by
    rw [liftPlainMeasure F hk'0 hm', if_neg hk'2]
  change podGood c' ∧ podMeasure F c' < podMeasure F c
  refine ⟨⟨hc', hk'.le.trans (by decide)⟩, ?_⟩
  rw [hlast, hfirst]
  omega

/-- **`keep`, class 3** (the identifiable top robot goes to its tangent axis): every unfinished intermediate configuration of
the batch is good and gives every robot its target in `c`. -/
theorem pod_keep_TP (F : Multiset P) (hnd : F.Nodup) (hodd : Odd F.card) (hv : VerticalPattern F) {n : ℕ}
    (hn : F.card = n) (c : Fin n → P) (hc : Function.Injective c)
    (hk : podKind (Finset.univ.image c) = 3) (c' : Fin n → P) (hI : BatchInter podRule F c c') :
    podGood c' ∧ ∀ i, tgt podRule F c' i true = tgt podRule F c i true := by
  obtain ⟨hw, hm, hnQ, u, hu⟩ := liftKindThree hk
  obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp (liftTopMem.mp hu.1).1
  apply liftKeepConfig hc (by omega) (liftMoveTP F hw hm hnQ hu) hI
  intro q hq hqu hqd
  obtain ⟨hfree, hkeep, _⟩ := liftTanPath F hw hu.1 hu.2.2.1
    (fun h => hnQ ⟨c m, h⟩) (fun h => (hu.2.1 h).elim) hq
  exact ⟨hfree, hkeep hqu hqd⟩

/-- **`next`, class 3** (the identifiable top robot goes to its tangent axis): when the batch is done, the configuration is good and of
smaller measure. -/
theorem pod_next_TP (F : Multiset P) (hnd : F.Nodup) (hodd : Odd F.card) (hv : VerticalPattern F) {n : ℕ}
    (hn : F.card = n) (c : Fin n → P) (hc : Function.Injective c)
    (hk : podKind (Finset.univ.image c) = 3) (hmv : ∃ i, tgt podRule F c i true ≠ c i) :
    podGood (fun i => tgt podRule F c i true) ∧
      podMeasure F (fun i => tgt podRule F c i true) < podMeasure F c := by
  obtain ⟨hw, hm, hnQ, u, hu⟩ := liftKindThree hk
  obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp (liftTopMem.mp hu.1).1
  exact liftNextTanConfig F hc (Or.inl hk) hw hm hu.1 hu.2.2.1
    (fun h => hnQ ⟨c m, h⟩) (fun h => (hu.2.1 h).elim) (liftMoveTP F hw hm hnQ hu)

/-- **`keep`, class 4** (the top robot of the majority side goes to its tangent axis): every unfinished intermediate configuration of
the batch is good and gives every robot its target in `c`. -/
theorem pod_keep_BU (F : Multiset P) (hnd : F.Nodup) (hodd : Odd F.card) (hv : VerticalPattern F) {n : ℕ}
    (hn : F.card = n) (c : Fin n → P) (hc : Function.Injective c)
    (hk : podKind (Finset.univ.image c) = 4) (c' : Fin n → P) (hI : BatchInter podRule F c c') :
    podGood c' ∧ ∀ i, tgt podRule F c' i true = tgt podRule F c i true := by
  obtain ⟨hw, hm, hnQ, hnTP, u, hu⟩ := liftKindFour hk
  obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp (liftTopMem.mp hu.2.2.1).1
  obtain ⟨hu0, hy⟩ := liftBUHeight hw hu
  apply liftKeepConfig hc (by omega) (liftMoveBU F hw hm hnQ hnTP hu) hI
  intro q hq hqu hqd
  obtain ⟨hfree, hkeep, _⟩ := liftTanPath F hw hu.2.2.1 hu0 (fun h => hnQ ⟨c m, h⟩) (fun _ => hy) hq
  exact ⟨hfree, hkeep hqu hqd⟩

/-- **`next`, class 4** (the top robot of the majority side goes to its tangent axis): when the batch is done, the configuration is good and of
smaller measure. -/
theorem pod_next_BU (F : Multiset P) (hnd : F.Nodup) (hodd : Odd F.card) (hv : VerticalPattern F) {n : ℕ}
    (hn : F.card = n) (c : Fin n → P) (hc : Function.Injective c)
    (hk : podKind (Finset.univ.image c) = 4) (hmv : ∃ i, tgt podRule F c i true ≠ c i) :
    podGood (fun i => tgt podRule F c i true) ∧
      podMeasure F (fun i => tgt podRule F c i true) < podMeasure F c := by
  obtain ⟨hw, hm, hnQ, hnTP, u, hu⟩ := liftKindFour hk
  obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp (liftTopMem.mp hu.2.2.1).1
  obtain ⟨hu0, hy⟩ := liftBUHeight hw hu
  exact liftNextTanConfig F hc (Or.inr hk) hw hm hu.2.2.1 hu0
    (fun h => hnQ ⟨c m, h⟩) (fun _ => hy) (liftMoveBU F hw hm hnQ hnTP hu)

end Pod

end MobilityMatters.Survey.PatternFormation.OneAxisAPF
