module

public import MobilityMatters.Survey.PatternFormation.OneAxisAPF.PodRule
public import MobilityMatters.Survey.PatternFormation.OneAxisAPF.PodV

@[expose] public section

/-!
# Algorithm Pod certificate: bit invariance (`agree`) and the final configuration (`final`) (hub task 1758, split)

See `PodRule.lean` for the rule, its classes (`podKind`), `podGood` and `podMeasure`
([Flocchini2008Arbitrary] §5.3, Algorithm Pod serialised; design note on hub task 1758).
-/

namespace MobilityMatters.Survey.PatternFormation.OneAxisAPF

open Classical MobilityMatters.Plane

namespace Pod

/-! ## Proof (hub task 1774)

| Source | Lean name | Status |
| --- | --- | --- |
| [Flocchini2008Arbitrary] §5.3: the classes 0-4 of Algorithm Pod use only the North axis and distances to the middle axis, never the East direction (only the symmetry break, class 5, does) | `af_podMove` | PROVED (helper: `flipEast` maps the mover and target of every class 0-4 to those of the flipped set) |
| transport under `flipEast` of the box, axis, `theta`, `Bsym`, `lam ↔ rho`, ranks, `tY`, `ystar`, `tanX` and the class predicates | `af_xL` … `af_IsBU` | PROVED (helpers) |
| bit invariance on good configurations | `pod_agree` | PROVED |
| every class 1-4 has a mover whose target differs from its place; a class 0 set with no `LastFix` mover has every robot on its target | `af_moves`, `af_gat` | PROVED (helpers) |
| §5.3, App. B `LastFix`, Property 5.1: the final configuration is the image of `F` under `(x, y) ↦ (xL + s(x - f.x), yB + s(y - f_0))`, `s = (yT - yB)/(f_last - f_0) > 0` (`s = 1` for one robot) | `pod_final` | PROVED |
-/


/-- The East (0th) coordinate of `flipEast x` is the negation of `x`'s: the East reflection reverses the East direction. -/
theorem af_fl0 (x : P) : flipEast x 0 = -x 0 := by simp [flipEast]
/-- The North (1st) coordinate is unchanged by `flipEast`: the reflection is only in the East direction. -/
theorem af_fl1 (x : P) : flipEast x 1 = x 1 := by simp [flipEast]

/-- `flipEast` sends the point `pt x y` to `pt (-x) y`, negating its East coordinate and keeping its North coordinate, by `af_fl0` and `af_fl1`. -/
theorem af_fl_pt (x y : ℝ) : flipEast (pt x y) = pt (-x) y :=
  P_ext (by rw [af_fl0, pt_apply0, pt_apply0]) (by rw [af_fl1, pt_apply1, pt_apply1])

/-- `flipEast` is injective: it is an involution (`flipEast_flipEast`), so `flipEast x = flipEast y` gives `x = y` by flipping both sides. -/
theorem af_fl_inj : Function.Injective flipEast := fun x y h => by
  rw [← flipEast_flipEast x, h, flipEast_flipEast]

/-- Membership transports along the injective `flipEast`: `flipEast x` lies in the image of `S` exactly when `x` lies in `S`. -/
theorem af_mem {S : Finset P} {x : P} : flipEast x ∈ S.image flipEast ↔ x ∈ S :=
  af_fl_inj.mem_finset_image

/-- Existential transport along `flipEast`: if `Q` at a flipped point is equivalent to `R` at the original point for every `x` (hypothesis `h`), then some point satisfies `Q` exactly when some point satisfies `R`, flipping witnesses in both directions. -/
theorem af_exists (Q R : P → Prop) (h : ∀ x, Q (flipEast x) ↔ R x) :
    (∃ y, Q y) ↔ ∃ x, R x := by
  constructor
  · rintro ⟨y, hy⟩; exact ⟨flipEast y, (h _).mp (by rwa [flipEast_flipEast])⟩
  · rintro ⟨x, hx⟩; exact ⟨_, (h x).mpr hx⟩

/-- Flipping a finite set twice restores it: `flipEast` is an involution, so the double image of `S` is `S` itself. -/
theorem af_invol (S : Finset P) : (S.image flipEast).image flipEast = S := by
  rw [Finset.image_image]
  have : flipEast ∘ flipEast = id := funext flipEast_flipEast
  rw [this, Finset.image_id]

/-- Negating both sides of a difference does not change its absolute value: `|-a - -b| = |a - b|`, since `-a - -b = -(a - b)`. -/
theorem af_nsub (a b : ℝ) : |-a - -b| = |a - b| := by
  rw [show -a - -b = -(a - b) by ring, abs_neg]

/-- The least East coordinate of the flipped set is the negation of the greatest East coordinate of `S`: negation reverses order, so the old maximum becomes the new minimum (both sides are `0` when `S` is empty). -/
theorem af_lo0 (S : Finset P) : lo 0 (S.image flipEast) = -hi 0 S := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [lo, hi]
  obtain ⟨q, hq, hqe⟩ := exists_hi hS 0
  obtain ⟨p', hp', hpe⟩ := exists_lo (hS.image flipEast) 0
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hp'
  apply le_antisymm
  · have := lo_le (Finset.mem_image_of_mem flipEast hq) 0
    rw [af_fl0] at this; linarith
  · rw [← hpe, af_fl0]; have := le_hi hp 0; linarith

/-- The greatest East coordinate of the flipped set is the negation of the least East coordinate of `S`: negation reverses order, so the old minimum becomes the new maximum (both sides are `0` when `S` is empty). -/
theorem af_hi0 (S : Finset P) : hi 0 (S.image flipEast) = -lo 0 S := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [lo, hi]
  obtain ⟨q, hq, hqe⟩ := exists_lo hS 0
  obtain ⟨p', hp', hpe⟩ := exists_hi (hS.image flipEast) 0
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hp'
  apply le_antisymm
  · rw [← hpe, af_fl0]; have := lo_le hp 0; linarith
  · have := le_hi (Finset.mem_image_of_mem flipEast hq) 0
    rw [af_fl0] at this; linarith

/-- The least North coordinate is unchanged by `flipEast`, which fixes every North coordinate (`af_fl1`); both sides are `0` when `S` is empty. -/
theorem af_lo1 (S : Finset P) : lo 1 (S.image flipEast) = lo 1 S := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [lo]
  obtain ⟨q, hq, hqe⟩ := exists_lo hS 1
  obtain ⟨p', hp', hpe⟩ := exists_lo (hS.image flipEast) 1
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hp'
  apply le_antisymm
  · have := lo_le (Finset.mem_image_of_mem flipEast hq) 1
    rw [af_fl1] at this; linarith
  · rw [← hpe, af_fl1]; exact lo_le hp 1

/-- The greatest North coordinate is unchanged by `flipEast`, which fixes every North coordinate (`af_fl1`); both sides are `0` when `S` is empty. -/
theorem af_hi1 (S : Finset P) : hi 1 (S.image flipEast) = hi 1 S := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [hi]
  obtain ⟨q, hq, hqe⟩ := exists_hi hS 1
  obtain ⟨p', hp', hpe⟩ := exists_hi (hS.image flipEast) 1
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hp'
  apply le_antisymm
  · rw [← hpe, af_fl1]; exact le_hi hp 1
  · have := le_hi (Finset.mem_image_of_mem flipEast hq) 1
    rw [af_fl1] at this; linarith

/-- The leftmost East coordinate `xL` of the flipped set is the negation of the rightmost East coordinate `xR` of `S`: `flipEast` negates every East coordinate, so the old maximum becomes the new minimum. No hypothesis is needed; both sides are `0` for the empty set. Reduces to `af_lo0`. -/
theorem af_xL (S : Finset P) : xL (S.image flipEast) = -xR S := af_lo0 S
/-- The rightmost East coordinate `xR` of the flipped set is the negation of the leftmost East coordinate `xL` of `S`: negation reverses order, so the old minimum becomes the new maximum. No hypothesis is needed; both sides are `0` for the empty set. Reduces to `af_hi0`. -/
theorem af_xR (S : Finset P) : xR (S.image flipEast) = -xL S := af_hi0 S
/-- The bottom North coordinate `yB` is unchanged by `flipEast`, since the reflection fixes every North coordinate. No hypothesis is needed; both sides are `0` for the empty set. Reduces to `af_lo1`. -/
theorem af_yB (S : Finset P) : yB (S.image flipEast) = yB S := af_lo1 S
/-- The top North coordinate `yT` is unchanged by `flipEast`, since the reflection fixes every North coordinate. No hypothesis is needed; both sides are `0` for the empty set. Reduces to `af_hi1`. -/
theorem af_yT (S : Finset P) : yT (S.image flipEast) = yT S := af_hi1 S

/-- The middle axis `ax`, the midpoint `(xL + xR) / 2`, is negated by `flipEast`: the flipped extremes are `-xR` and `-xL` by `af_xL` and `af_xR`, whose midpoint is `-ax`. No hypothesis is needed. -/
theorem af_ax (S : Finset P) : ax (S.image flipEast) = -ax S := by
  unfold ax; rw [af_xL, af_xR]; ring

/-- The width `wd`, namely `xR - xL`, is invariant under `flipEast`: the flipped extremes `-xL` and `-xR` differ by the same amount as the original extremes. No hypothesis is needed. -/
theorem af_wd (S : Finset P) : wd (S.image flipEast) = wd S := by
  unfold wd; rw [af_xL, af_xR]; ring

/-- The top row `top X`, the robots with North coordinate `yT X`, is transported by `flipEast` as an image: `yT` is unchanged and North coordinates are fixed, so a robot is in the top row of the flipped set exactly when its preimage is in the top row of `X`. No hypothesis is needed. -/
theorem af_top (X : Finset P) : top (X.image flipEast) = (top X).image flipEast := by
  unfold top
  rw [af_yT, Finset.filter_image]
  simp only [af_fl1]

/-- Being on a tangent axis is preserved under flipping: `OnTan` says the East coordinate equals `xL` or `xR`, and `flipEast` negates the coordinate while swapping the two extremes, so `flipEast p` is on a tangent axis of the flipped set exactly when `p` is on a tangent axis of `S`. No hypothesis is needed. -/
theorem af_OnTan (S : Finset P) (p : P) :
    OnTan (S.image flipEast) (flipEast p) ↔ OnTan S p := by
  unfold OnTan; rw [af_xL, af_xR, af_fl0, neg_inj, neg_inj, or_comm]

/-- Reflection about a vertical axis commutes with the East flip when the axis is negated: `mir (-a) (flipEast v)` negates the North-preserving reflection of `v` about `x = a`, since `2 * (-a) - (-v 0) = -(2 * a - v 0)` and the North coordinate is unchanged. No hypothesis is needed. -/
theorem af_mir (a : ℝ) (v : P) : mir (-a) (flipEast v) = flipEast (mir a v) :=
  P_ext (by simp only [mir, pt_apply0, af_fl0]; ring) (by simp only [mir, pt_apply1, af_fl1])

/-- `theta (-c)` of the flipped set equals `theta c` of `X`: `theta` is half the least `|p 0 - a|` over points off the axis `x = a`, flipping negates both the axis position `c` and every East coordinate, so the filtered sets correspond and every absolute difference is unchanged. No hypothesis is needed; both sides are `0` when no point lies off the axis. -/
theorem af_theta (X : Finset P) (c : ℝ) : theta (-c) (X.image flipEast) = theta c X := by
  unfold theta
  have hf : (X.image flipEast).filter (fun p => p 0 ≠ -c) =
      (X.filter (fun p => p 0 ≠ c)).image flipEast := by
    rw [Finset.filter_image]; congr 1
    exact Finset.filter_congr (fun x _ => by rw [af_fl0, ne_eq, ne_eq, neg_inj])
  rw [hf]
  by_cases hY : (X.filter (fun p => p 0 ≠ c)).Nonempty
  · rw [dite_eq_left (hY.image _), dite_eq_left hY, ← Finset.inf'_comp_eq_image hY]
    congr 1
    apply Finset.inf'_congr _ rfl
    intro x _
    simp only [Function.comp_apply, af_fl0, af_nsub]
  · rw [dite_eq_right (by
        intro h; obtain ⟨y, hy⟩ := h
        obtain ⟨x, hx, -⟩ := Finset.mem_image.mp hy; exact hY ⟨x, hx⟩), dite_eq_right hY]

/-- Top-row symmetry transports under flipping: `Bsym a X` says the top row has at least two robots, none on `x = a`, and is mirror-symmetric in `X`. Flipping preserves the top row and its cardinality, negates East coordinates, and sends reflection about `x = c` to reflection about `x = -c` by `af_mir`, so `Bsym (-c)` holds for the flipped set exactly when `Bsym c` holds for `X`. No hypothesis is needed. -/
theorem af_Bsym (X : Finset P) (c : ℝ) : Bsym (-c) (X.image flipEast) ↔ Bsym c X := by
  unfold Bsym
  rw [af_top, Finset.card_image_of_injective _ af_fl_inj, forall_img]
  simp only [af_fl0, ne_eq, neg_inj, af_mir, af_mem]

/-- Filtering transports along the injective `flipEast`: if `Q` at a flipped point is equivalent to `R` at the original point for every `x` (hypothesis `h`), then the `Q`-filter of the image of `S` has the same cardinality as the `R`-filter of `S`, since the filters correspond under `flipEast` and the image does not identify distinct points. -/
theorem af_card_filter (S : Finset P) (Q R : P → Prop) (h : ∀ x, Q (flipEast x) ↔ R x) :
    ((S.image flipEast).filter Q).card = (S.filter R).card := by
  rw [Finset.filter_image, Finset.card_image_of_injective _ af_fl_inj]
  congr 1
  exact Finset.filter_congr (fun x _ => h x)

theorem af_lam (S : Finset P) : lam (S.image flipEast) = rho S := by
  unfold lam rho; rw [af_ax]
  exact af_card_filter S _ _ (fun x => by rw [af_fl0]; exact neg_lt_neg_iff)

theorem af_rho (S : Finset P) : rho (S.image flipEast) = lam S := by
  unfold lam rho; rw [af_ax]
  exact af_card_filter S _ _ (fun x => by rw [af_fl0]; exact neg_lt_neg_iff)

theorem af_rk (S : Finset P) (p : P) : rk (S.image flipEast) (flipEast p) = rk S p := by
  unfold rk
  exact af_card_filter S _ _ (fun x => by rw [af_fl1, af_fl1])

theorem af_tY (F : Multiset P) (S : Finset P) (p : P) :
    tY F (S.image flipEast) (flipEast p) = tY F S p := by
  unfold tY; rw [af_rk, af_yB, af_yT]

theorem af_ystar (S : Finset P) (u : P) : ystar (S.image flipEast) (flipEast u) = ystar S u := by
  unfold ystar; rw [← Finset.image_erase af_fl_inj, af_yT, af_wd]

theorem af_tanX (S : Finset P) {p : P} (hp : p 0 ≠ ax S) :
    tanX (S.image flipEast) (flipEast p) = -tanX S p := by
  unfold tanX; rw [af_ax, af_xL, af_xR, af_fl0]
  rcases lt_or_gt_of_ne hp with h | h
  · rw [ite_eq_left (by linarith), ite_eq_right (by linarith)]
  · rw [ite_eq_right (by linarith), ite_eq_left h]

theorem af_IsLF (F : Multiset P) (S : Finset P) (r : P) :
    IsLF F (S.image flipEast) (flipEast r) ↔ IsLF F S r := by
  unfold IsLF
  simp only [af_mem, forall_img, af_tY, af_fl1]

theorem af_IsMk (S : Finset P) (u : P) : IsMk (S.image flipEast) (flipEast u) ↔ IsMk S u := by
  unfold IsMk
  simp only [af_top, af_mem, af_OnTan, af_ax, af_mir]

theorem af_IsGat (S : Finset P) (u r : P) :
    IsGat (S.image flipEast) (flipEast u) (flipEast r) ↔ IsGat S u r := by
  unfold IsGat
  simp only [af_mem, forall_img, af_fl0, af_fl1, ne_eq, neg_inj, af_nsub]

theorem af_IsQ (S : Finset P) (u : P) : IsQ (S.image flipEast) (flipEast u) ↔ IsQ S u := by
  unfold IsQ
  rw [← Finset.image_erase af_fl_inj]
  simp only [af_mem, af_ax, af_fl0, ne_eq, neg_inj, af_nsub, af_theta, af_Bsym]

theorem af_IsTP (S : Finset P) (u : P) : IsTP (S.image flipEast) (flipEast u) ↔ IsTP S u := by
  unfold IsTP
  simp only [af_top, af_mem, forall_img, af_OnTan, af_ax, af_fl0, ne_eq, neg_inj, af_mir, af_nsub]

theorem af_side {a b c : ℝ} (ha : a ≠ c) (hb : b ≠ c) (h : -c < -a ↔ -c < -b) :
    (c < a ↔ c < b) := by
  rcases lt_or_gt_of_ne ha with ha' | ha' <;> rcases lt_or_gt_of_ne hb with hb' | hb'
  · constructor <;> intro h1 <;> linarith
  · exfalso; linarith [h.mp (by linarith)]
  · exfalso; linarith [h.mpr (by linarith)]
  · constructor <;> intro h1 <;> linarith

theorem af_IsBU_of (S : Finset P) (u : P) (hu : IsBU S u) :
    IsBU (S.image flipEast) (flipEast u) := by
  obtain ⟨hB, hne, hut, hside, hmax⟩ := hu
  have hu0 : u 0 ≠ ax S := (hB.2 u hut).1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [af_ax]; exact (af_Bsym S _).mpr hB
  · rw [af_lam, af_rho]; exact fun h => hne h.symm
  · rw [af_top]; exact Finset.mem_image_of_mem _ hut
  · rw [af_lam, af_rho, af_ax, af_fl0]
    rcases lt_or_gt_of_ne hu0 with h | h
    · have : ¬ lam S < rho S := fun h' => absurd (hside.mp h') (by linarith)
      constructor
      · intro _; linarith
      · intro _; omega
    · have := hside.mpr h
      constructor
      · intro h'; omega
      · intro h'; linarith
  · rw [af_top]
    intro v hv hs
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    rw [af_ax, af_fl0, af_fl0] at hs ⊢
    rw [af_nsub, af_nsub]
    exact hmax w hw (af_side (hB.2 w hw).1 hu0 hs)

theorem af_IsBU (S : Finset P) (u : P) : IsBU (S.image flipEast) (flipEast u) ↔ IsBU S u := by
  constructor
  · intro h
    have := af_IsBU_of _ _ h
    rwa [af_invol, flipEast_flipEast] at this
  · exact af_IsBU_of S u

theorem af_podMove (F : Multiset P) {S : Finset P} (hk : podKind S ≤ 4) :
    podMove F (S.image flipEast) =
      (podMove F S).map (fun ut => (flipEast ut.1, flipEast ut.2)) := by
  unfold podMove
  by_cases hw : wd S = 0
  · have hw' : wd (S.image flipEast) = 0 := by rw [af_wd, hw]
    rw [ite_eq_left hw', ite_eq_left hw]
    by_cases h : ∃ r, IsLF F S r
    · have hu := Classical.choose_spec h
      have h' : ∃ r, IsLF F (S.image flipEast) r := ⟨_, (af_IsLF F S _).mpr hu⟩
      have e : choose h' = flipEast (choose h) :=
        IsLF_unique hw' (Classical.choose_spec h') ((af_IsLF F S _).mpr hu)
      rw [dite_eq_left h', dite_eq_left h, e]
      simp only [omap, af_tY, af_fl0, af_fl_pt]
    · rw [dite_eq_right (fun hh => h ((af_exists _ _ (fun x => af_IsLF F S x)).mp hh)), dite_eq_right h]; rfl
  · have hw' : wd (S.image flipEast) ≠ 0 := by rw [af_wd]; exact hw
    rw [ite_eq_right hw', ite_eq_right hw]
    by_cases h : ∃ u, IsMk S u
    · have hu := Classical.choose_spec h
      have h' : ∃ u, IsMk (S.image flipEast) u := ⟨_, (af_IsMk S _).mpr hu⟩
      have e : choose h' = flipEast (choose h) :=
        IsMk_unique (Classical.choose_spec h') ((af_IsMk S _).mpr hu)
      rw [dite_eq_left h', dite_eq_left h, e]
      have hy : flipEast (choose h) 1 < ystar (S.image flipEast) (flipEast (choose h)) ↔
          choose h 1 < ystar S (choose h) := by rw [af_fl1, af_ystar]
      by_cases hc : choose h 1 < ystar S (choose h)
      · rw [ite_eq_left (hy.mpr hc), ite_eq_left hc]
        simp only [omap, af_fl0, af_ystar, af_fl_pt]
      · rw [ite_eq_right (fun h0 => hc (hy.mp h0)), ite_eq_right hc]
        by_cases h2 : ∃ r, IsGat S (choose h) r
        · have hr := Classical.choose_spec h2
          have h2' : ∃ r, IsGat (S.image flipEast) (flipEast (choose h)) r :=
            ⟨_, (af_IsGat S _ _).mpr hr⟩
          have e2 : choose h2' = flipEast (choose h2) :=
            IsGat_unique ((af_IsMk S _).mpr hu) (Classical.choose_spec h2') ((af_IsGat S _ _).mpr hr)
          rw [dite_eq_left h2', dite_eq_left h2, e2, ← Finset.image_erase af_fl_inj]
          simp only [omap, af_yB, af_fl0, af_fl1, af_fl_pt]
        · rw [dite_eq_right (fun hh => h2 ((af_exists _ _ (fun x => af_IsGat S (choose h) x)).mp hh)),
            dite_eq_right h2]; rfl
    · rw [dite_eq_right (fun hh => h ((af_exists _ _ (fun x => af_IsMk S x)).mp hh)), dite_eq_right h]
      by_cases hq : ∃ u, IsQ S u
      · have hu := Classical.choose_spec hq
        have hq' : ∃ u, IsQ (S.image flipEast) u := ⟨_, (af_IsQ S _).mpr hu⟩
        have e : choose hq' = flipEast (choose hq) :=
          IsQ_unique (Classical.choose_spec hq') ((af_IsQ S _).mpr hu)
        rw [dite_eq_left hq', dite_eq_left hq, e]
        have hne : choose hq 0 ≠ ax S := hu.2.1
        rw [← Finset.image_erase af_fl_inj, af_ax, af_theta, af_ystar, af_fl0]
        rcases lt_or_gt_of_ne hne with hc | hc
        · rw [ite_eq_right (by linarith), ite_eq_left hc]
          simp only [omap, af_fl_pt, Option.some.injEq, Prod.mk.injEq, true_and]
          congr 1; ring
        · rw [ite_eq_left (by linarith), ite_eq_right (by linarith)]
          simp only [omap, af_fl_pt, Option.some.injEq, Prod.mk.injEq, true_and]
          congr 1; ring
      · rw [dite_eq_right (fun hh => hq ((af_exists _ _ (fun x => af_IsQ S x)).mp hh)), dite_eq_right hq]
        by_cases ht : ∃ u, IsTP S u
        · have hu := Classical.choose_spec ht
          have ht' : ∃ u, IsTP (S.image flipEast) u := ⟨_, (af_IsTP S _).mpr hu⟩
          have e : choose ht' = flipEast (choose ht) :=
            IsTP_unique (Classical.choose_spec ht') ((af_IsTP S _).mpr hu)
          rw [dite_eq_left ht', dite_eq_left ht, e]
          simp only [omap, af_tanX S hu.2.2.1, af_ystar, af_fl_pt]
        · rw [dite_eq_right (fun hh => ht ((af_exists _ _ (fun x => af_IsTP S x)).mp hh)), dite_eq_right ht]
          by_cases hb : ∃ u, IsBU S u
          · have hu := Classical.choose_spec hb
            have hb' : ∃ u, IsBU (S.image flipEast) u := ⟨_, (af_IsBU S _).mpr hu⟩
            have e : choose hb' = flipEast (choose hb) :=
              IsBU_unique (Classical.choose_spec hb') ((af_IsBU S _).mpr hu)
            rw [dite_eq_left hb', dite_eq_left hb, e]
            have hu0 : choose hb 0 ≠ ax S := (hu.1.2 _ hu.2.2.1).1
            simp only [omap, af_tanX S hu0, af_ystar, af_fl_pt]
          · exfalso
            apply absurd hk
            unfold podKind
            rw [ite_eq_right hw, ite_eq_right h, ite_eq_right hq, ite_eq_right ht, ite_eq_right hb]
            omega

/-- **`agree`**: on a good configuration the target does not depend on the East bit. -/
theorem pod_agree (F : Multiset P) (hnd : F.Nodup) (hodd : Odd F.card) (hv : VerticalPattern F) {n : ℕ}
    (hn : F.card = n) (c : Fin n → P) (hG : podGood c) (i : Fin n) :
    tgt podRule F c i false = tgt podRule F c i true := by
  change flipEast (podDest F ((Finset.univ.image c).image flipEast) (flipEast (c i))) =
    podDest F (Finset.univ.image c) (c i)
  have hm := af_podMove F hG.2
  cases h : podMove F (Finset.univ.image c) with
  | none =>
    rw [podDest_of_none (by rw [hm, h]; rfl), podDest_of_none h, flipEast_flipEast]
  | some ut =>
    rw [podDest_of_some (ut := (flipEast ut.1, flipEast ut.2)) (by rw [hm, h]; rfl),
      podDest_of_some h]
    by_cases hp : c i = ut.1
    · simp [hp, flipEast_flipEast]
    · simp [hp, af_fl_inj.eq_iff, flipEast_flipEast]

theorem af_gat {S : Finset P} (hw : wd S ≠ 0) (u : P) : ∃ r, IsGat S u r := by
  have hSn : S.Nonempty := (erase_ne hw (0 : P)).mono (Finset.erase_subset _ _)
  obtain ⟨p, hp, hpe⟩ := exists_lo hSn 0
  obtain ⟨q, hq, hqe⟩ := exists_hi hSn 0
  have hD : (S.filter (fun v => v 0 ≠ u 0)).Nonempty := by
    by_cases h : p 0 = u 0
    · refine ⟨q, Finset.mem_filter.mpr ⟨hq, fun h' => hw ?_⟩⟩
      show hi 0 S - lo 0 S = 0
      rw [← hpe, ← hqe, h, h', sub_self]
    · exact ⟨p, Finset.mem_filter.mpr ⟨hp, h⟩⟩
  obtain ⟨r0, hr0, hmin⟩ := (S.filter (fun v => v 0 ≠ u 0)).exists_min_image
    (fun v => |v 0 - u 0|) hD
  obtain ⟨r, hr, hmax⟩ := ((S.filter (fun v => v 0 ≠ u 0)).filter
    (fun v => |v 0 - u 0| = |r0 0 - u 0|)).exists_max_image (fun v => v 1)
    ⟨r0, Finset.mem_filter.mpr ⟨hr0, rfl⟩⟩
  obtain ⟨hrD, hreq⟩ := Finset.mem_filter.mp hr
  obtain ⟨hrS, hr0'⟩ := Finset.mem_filter.mp hrD
  refine ⟨r, hrS, hr0', fun v hv hv0 => ?_⟩
  have hvD : v ∈ S.filter (fun v => v 0 ≠ u 0) := Finset.mem_filter.mpr ⟨hv, hv0⟩
  have hle : |r0 0 - u 0| ≤ |v 0 - u 0| := hmin v hvD
  rcases lt_or_eq_of_le hle with h | h
  · left; rw [hreq]; exact h
  · right; exact ⟨by rw [hreq, h], hmax v (Finset.mem_filter.mpr ⟨hvD, h.symm⟩)⟩

theorem af_moves (F : Multiset P) {S : Finset P} (hk : podKind S ≤ 4)
    (h : wd S ≠ 0 ∨ ∃ r, IsLF F S r) :
    ∃ ut, podMove F S = some ut ∧ ut.1 ∈ S ∧ ut.2 ≠ ut.1 := by
  unfold podMove
  by_cases hw : wd S = 0
  · rw [ite_eq_left hw]
    have hL : ∃ r, IsLF F S r := h.resolve_left (not_not.mpr hw)
    rw [dite_eq_left hL]
    have hs := Classical.choose_spec hL
    refine ⟨_, rfl, hs.1, fun e => ?_⟩
    have e1 : tY F S (choose hL) = choose hL 1 := by
      have := congrArg (fun z : P => z 1) e; simpa only [pt_apply1] using this
    rcases hs.2 with ⟨h1, -⟩ | ⟨-, h2, -⟩ <;> linarith
  · rw [ite_eq_right hw]
    have hSn : S.Nonempty := (erase_ne hw (0 : P)).mono (Finset.erase_subset _ _)
    have hwpos : 0 < wd S := by
      obtain ⟨p, hp⟩ := hSn
      have h1 : xL S ≤ p 0 := lo_le hp 0
      have h2 : p 0 ≤ xR S := le_hi hp 0
      have h3 : 0 ≤ wd S := by unfold wd; linarith
      exact lt_of_le_of_ne h3 (Ne.symm hw)
    by_cases hM : ∃ u, IsMk S u
    · rw [dite_eq_left hM]
      have hu := Classical.choose_spec hM
      have huS : choose hM ∈ S := (Finset.mem_filter.mp hu.1).1
      by_cases hy : choose hM 1 < ystar S (choose hM)
      · rw [ite_eq_left hy]
        refine ⟨_, rfl, huS, fun e => ?_⟩
        have e1 : ystar S (choose hM) = choose hM 1 := by
          have := congrArg (fun z : P => z 1) e; simpa only [pt_apply1] using this
        linarith
      · rw [ite_eq_right hy]
        have hG := af_gat hw (choose hM)
        rw [dite_eq_left hG]
        have hr := Classical.choose_spec hG
        refine ⟨_, rfl, hr.1, fun e => hr.2.1 ?_⟩
        have e0 : choose hM 0 = choose hG 0 := by
          have := congrArg (fun z : P => z 0) e; simpa only [pt_apply0] using this
        exact e0.symm
    · rw [dite_eq_right hM]
      by_cases hQ : ∃ u, IsQ S u
      · rw [dite_eq_left hQ]
        have hu := Classical.choose_spec hQ
        refine ⟨_, rfl, hu.1, fun e => ?_⟩
        have e0 := congrArg (fun z : P => z 0) e
        simp only [pt_apply0] at e0
        obtain ⟨-, h0, ht, -⟩ := hu
        split_ifs at e0 with hc
        · rw [abs_of_neg (sub_neg.mpr hc)] at ht; linarith
        · have hc' : ax S < choose hQ 0 := lt_of_le_of_ne (not_lt.mp hc) (Ne.symm h0)
          rw [abs_of_pos (sub_pos.mpr hc')] at ht; linarith
      · rw [dite_eq_right hQ]
        by_cases hT : ∃ u, IsTP S u
        · rw [dite_eq_left hT]
          have hu := Classical.choose_spec hT
          refine ⟨_, rfl, (Finset.mem_filter.mp hu.1).1, fun e => hu.2.1 ?_⟩
          have e0 := congrArg (fun z : P => z 0) e
          simp only [pt_apply0] at e0
          unfold tanX at e0
          split_ifs at e0
          · exact Or.inr e0.symm
          · exact Or.inl e0.symm
        · rw [dite_eq_right hT]
          by_cases hB : ∃ u, IsBU S u
          · rw [dite_eq_left hB]
            have hu := Classical.choose_spec hB
            obtain ⟨hBs, -, hut, -, -⟩ := hu
            have hu0 := (hBs.2 _ hut).1
            have hmir := (hBs.2 _ hut).2
            have hutop := Finset.mem_filter.mp hut
            have hmne : mir (ax S) (choose hB) ≠ choose hB := fun e => hu0 (by
              have := congrArg (fun z : P => z 0) e
              simp only [mir, pt_apply0] at this; linarith)
            have hle : mir (ax S) (choose hB) 1 ≤ yT (S.erase (choose hB)) :=
              le_hi (Finset.mem_erase.mpr ⟨hmne, hmir⟩) 1
            simp only [mir, pt_apply1] at hle
            refine ⟨_, rfl, hutop.1, fun e => ?_⟩
            have e1 := congrArg (fun z : P => z 1) e
            simp only [pt_apply1] at e1
            unfold ystar at e1
            linarith
          · exfalso
            apply absurd hk
            unfold podKind
            rw [ite_eq_right hw, ite_eq_right hM, ite_eq_right hQ, ite_eq_right hT, ite_eq_right hB]
            omega

/-- **`final`**: a good configuration in which nobody moves is similar to the pattern
(`LastFix` done; every other class has a mover). -/
theorem pod_final (F : Multiset P) (hnd : F.Nodup) (hodd : Odd F.card) (hv : VerticalPattern F) {n : ℕ}
    (hn : F.card = n) (c : Fin n → P) (hG : podGood c)
    (hfix : ∀ i, tgt podRule F c i true = c i) : Specs.SimilarTo c F := by
  have hc := hG.1
  have hn1 : 0 < n := by rw [← hn]; exact hodd.pos
  have hfix' : ∀ i, podDest F (Finset.univ.image c) (c i) = c i := fun i => hfix i
  have hmemS : ∀ i, c i ∈ Finset.univ.image c := fun i => Finset.mem_image_of_mem c (Finset.mem_univ i)
  have hno : ¬ (wd (Finset.univ.image c) ≠ 0 ∨ ∃ r, IsLF F (Finset.univ.image c) r) := by
    intro h
    obtain ⟨ut, hm, hmem, hne⟩ := af_moves F hG.2 h
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hmem
    have := hfix' i
    rw [podDest_of_some hm, ite_eq_left hi] at this
    exact hne (this.trans hi)
  push Not at hno
  obtain ⟨hw, hnoLF⟩ := hno
  have hall : ∀ v ∈ Finset.univ.image c, v 1 = tY F (Finset.univ.image c) v := by
    by_contra hcon
    push Not at hcon
    obtain ⟨w, hwS, hwne⟩ := hcon
    by_cases hlow : ∃ v ∈ Finset.univ.image c, v 1 < tY F (Finset.univ.image c) v
    · obtain ⟨r, hr, hmax⟩ := ((Finset.univ.image c).filter
        (fun v => v 1 < tY F (Finset.univ.image c) v)).exists_max_image (fun v => v 1)
        (by obtain ⟨v, hv, h⟩ := hlow; exact ⟨v, Finset.mem_filter.mpr ⟨hv, h⟩⟩)
      obtain ⟨hrS, hrl⟩ := Finset.mem_filter.mp hr
      exact hnoLF r ⟨hrS, Or.inl ⟨hrl, fun v hv hvl => hmax v (Finset.mem_filter.mpr ⟨hv, hvl⟩)⟩⟩
    · push Not at hlow
      obtain ⟨r, hr, hmin⟩ := ((Finset.univ.image c).filter
        (fun v => tY F (Finset.univ.image c) v < v 1)).exists_min_image (fun v => v 1)
        ⟨w, Finset.mem_filter.mpr ⟨hwS, lt_of_le_of_ne (hlow w hwS) (fun e => hwne e.symm)⟩⟩
      obtain ⟨hrS, hrl⟩ := Finset.mem_filter.mp hr
      exact hnoLF r ⟨hrS, Or.inr ⟨hlow, hrl, fun v hv hvl => hmin v (Finset.mem_filter.mpr ⟨hv, hvl⟩)⟩⟩
  obtain ⟨fs, hfs⟩ : ∃ f, f ∈ F := Multiset.card_pos_iff_exists_mem.mp (by omega)
  have hfy : ∀ j < n, ∃ f ∈ F, f 1 = fy F j := by
    intro j hj
    have hlen : ((F.map (fun q => q 1)).sort (· ≤ ·)).length = n := by
      rw [Multiset.length_sort, Multiset.card_map, hn]
    have hmem : ((F.map (fun q => q 1)).sort (· ≤ ·))[j]'(by omega) ∈ F.map (fun q => q 1) :=
      by
        have h := List.getElem_mem (l := (F.map (fun q => q 1)).sort (· ≤ ·)) (by omega : j < _)
        rwa [Multiset.mem_sort] at h
    obtain ⟨f, hf, hfe⟩ := Multiset.mem_map.mp hmem
    refine ⟨f, hf, ?_⟩
    show f 1 = ((F.map (fun q => q 1)).sort (· ≤ ·)).getD j 0
    rw [List.getD_eq_getElem _ _ (by omega)]; exact hfe
  obtain ⟨s, hs, hsy⟩ : ∃ s : ℝ, 0 < s ∧ ∀ j < n,
      (fy F j - fy F 0) * (yT (Finset.univ.image c) - yB (Finset.univ.image c)) /
        (fy F (F.card - 1) - fy F 0) = (fy F j - fy F 0) * s := by
    by_cases h2 : 2 ≤ n
    · have m0 := hmemS ⟨0, by omega⟩
      have m1 := hmemS ⟨1, by omega⟩
      have hne : c ⟨0, by omega⟩ ≠ c ⟨1, by omega⟩ := fun e => by
        have := hc e; simp [Fin.ext_iff] at this
      have hy : c ⟨0, by omega⟩ 1 ≠ c ⟨1, by omega⟩ 1 := fun e =>
        hne (P_ext (by rw [V_x hw m0, V_x hw m1]) e)
      have a0 : yB (Finset.univ.image c) ≤ c ⟨0, by omega⟩ 1 := lo_le m0 1
      have a1 : yB (Finset.univ.image c) ≤ c ⟨1, by omega⟩ 1 := lo_le m1 1
      have b0 : c ⟨0, by omega⟩ 1 ≤ yT (Finset.univ.image c) := le_hi m0 1
      have b1 : c ⟨1, by omega⟩ 1 ≤ yT (Finset.univ.image c) := le_hi m1 1
      have hH : 0 < yT (Finset.univ.image c) - yB (Finset.univ.image c) := by
        rcases lt_or_gt_of_ne hy with h | h <;> linarith
      have hD : 0 < fy F (F.card - 1) - fy F 0 :=
        sub_pos.mpr (fy_strict hnd hv (by omega) (by omega))
      exact ⟨_, div_pos hH hD, fun j _ => mul_div_assoc _ _ _⟩
    · refine ⟨1, one_pos, fun j hj => ?_⟩
      have : j = 0 := by omega
      subst this; simp
  set a : P := pt (xL (Finset.univ.image c) - s * fs 0) (yB (Finset.univ.image c) - s * fy F 0)
    with ha
  refine ⟨aff s a, ⟨s, hs, fun x y => ?_⟩, ?_⟩
  · show dist (s • x + a) (s • y + a) = s * dist x y
    rw [dist_add_right, dist_smul₀, Real.norm_eq_abs, abs_of_pos hs]
  · have hsub : Finset.univ.val.map c ≤ F.map (aff s a) := by
      rw [Multiset.le_iff_subset (Multiset.Nodup.map hc Finset.univ.nodup)]
      intro x hx
      obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hx
      rw [Multiset.mem_map]
      have hj := rk_lt_n hc i
      obtain ⟨f, hf, hf1⟩ := hfy _ hj
      refine ⟨f, hf, P_ext ?_ ?_⟩
      · rw [aff_apply, ha, pt_apply0, hv f hf fs hfs, V_x hw (hmemS i)]; ring
      · rw [aff_apply, ha, pt_apply1, hall _ (hmemS i)]
        unfold tY
        rw [hsy _ hj, hf1]; ring
    show Finset.univ.val.map c = F.map (aff s a)
    exact Multiset.eq_of_le_of_card_le hsub (by simp [hn])

end Pod

end MobilityMatters.Survey.PatternFormation.OneAxisAPF
