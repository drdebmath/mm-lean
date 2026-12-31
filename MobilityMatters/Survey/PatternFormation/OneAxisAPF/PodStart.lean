module

public import MobilityMatters.Survey.PatternFormation.OneAxisAPF.PodRule

@[expose] public section

/-!
# Algorithm Pod certificate: every start is good or a symmetry break (hub task 1758, split)

See `PodRule.lean` for the rule, its classes (`podKind`), `podGood` and `podMeasure`
([Flocchini2008Arbitrary] §5.3, Algorithm Pod serialised; design note on hub task 1758).
-/

namespace MobilityMatters.Survey.PatternFormation.OneAxisAPF

open Classical MobilityMatters.Plane

namespace Pod

/-- Helpers of `pod_start` (hub task 1778). Status table:

| Source | Lean name | Status |
| --- | --- | --- |
| [Flocchini2008Arbitrary] §5.3 Algorithm Pod, GetUnbalanced2 lines 3-7, Lemma 5.11 (symmetry break, n odd) | `pod_start` | PROVED |
| class 5 has an axis robot (n odd, BU fails so lam = rho) | `ps_brk_exists` | PROVED (helper) |
| `Bsym(S\m)` fails only if `m` is topmost | `ps_case` | PROVED (helper) |
| break towards `ax ± θ` (intermediates class 2, end class 3) | `ps_coreA` | PROVED (helper) |
| break towards the tangent (intermediates class 3, end class 1) | `ps_coreB` | PROVED (helper) |
| class predicates under `flipEast` (bit `false`) | `ps_IsMk_fl`, `ps_IsQ_fl`, `ps_IsTP_fl`, `ps_BU_iff`, `ps_IsBrk_fl` | PROVED (helper) |

`flipEast` negates the abscissa. -/
theorem ps_fl0 (x : P) : flipEast x 0 = -(x 0) := by simp [flipEast]
/-- The ordinate (coordinate `1`) of a point is unchanged by `flipEast`, the reflection in the common North axis, which only negates the abscissa. -/
theorem ps_fl1 (x : P) : flipEast x 1 = x 1 := by simp [flipEast]

/-- `flipEast` is injective: reflecting a point in the North axis is invertible (reflecting twice returns the original point), so distinct points have distinct reflections. -/
theorem ps_fl_inj : Function.Injective flipEast := fun x y h => by
  rw [← flipEast_flipEast x, h, flipEast_flipEast]

/-- Membership in the image of a finset under `flipEast` is equivalent to membership of the unreflected point: `flipEast x` lies in `X.image flipEast` exactly when `x` lies in `X`, using injectivity of `flipEast`. -/
theorem ps_mem_fl {X : Finset P} {x : P} : flipEast x ∈ X.image flipEast ↔ x ∈ X :=
  ps_fl_inj.mem_finset_image

/-- The abscissa of the mirror image `mir a v` of `v` in the vertical axis `x = a` is `2 * a - v 0`: the axis abscissa `a` is the midpoint of `v 0` and the reflected abscissa. -/
theorem ps_mir0 (a : ℝ) (v : P) : mir a v 0 = 2 * a - v 0 := pt_apply0 _ _
/-- The ordinate (coordinate `1`) of the mirror image `mir a v` of `v` in the vertical axis `x = a` is unchanged: the reflection only alters the abscissa. -/
theorem ps_mir1 (a : ℝ) (v : P) : mir a v 1 = v 1 := pt_apply1 _ _

/-- If some point of `X` has `i`-th coordinate `v` and every point of `X` has `i`-th coordinate at least `v`, then `v` is the least `i`-th coordinate `lo i X` of `X`. -/
theorem ps_lo_eq {X : Finset P} {i : Fin 2} {v : ℝ} (h1 : ∃ p ∈ X, p i = v)
    (h2 : ∀ p ∈ X, v ≤ p i) : lo i X = v := by
  obtain ⟨p, hp, rfl⟩ := h1
  apply le_antisymm (lo_le hp i)
  obtain ⟨q, hq, e⟩ := exists_lo ⟨p, hp⟩ i
  rw [← e]; exact h2 q hq

/-- If some point of `X` has `i`-th coordinate `v` and every point of `X` has `i`-th coordinate at most `v`, then `v` is the greatest `i`-th coordinate `hi i X` of `X`. -/
theorem ps_hi_eq {X : Finset P} {i : Fin 2} {v : ℝ} (h1 : ∃ p ∈ X, p i = v)
    (h2 : ∀ p ∈ X, p i ≤ v) : hi i X = v := by
  obtain ⟨p, hp, rfl⟩ := h1
  apply le_antisymm _ (le_hi hp i)
  obtain ⟨q, hq, e⟩ := exists_hi ⟨p, hp⟩ i
  rw [← e]; exact h2 q hq

/-- The least abscissa of the `flipEast` image of `X` is the negated greatest abscissa of `X`: reflecting negates every abscissa, so minima and maxima swap (the empty case gives `0` on both sides). -/
theorem ps_lo_fl0 (X : Finset P) : lo 0 (X.image flipEast) = -hi 0 X := by
  rcases X.eq_empty_or_nonempty with rfl | hX
  · simp [lo, hi]
  · obtain ⟨p, hp, e⟩ := exists_hi hX 0
    apply ps_lo_eq ⟨flipEast p, Finset.mem_image_of_mem _ hp, by rw [ps_fl0, e]⟩
    intro q hq
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
    rw [ps_fl0]; linarith [le_hi hx 0]

/-- The greatest abscissa of the `flipEast` image of `X` is the negated least abscissa of `X`: reflecting negates every abscissa, so maxima and minima swap (the empty case gives `0` on both sides). -/
theorem ps_hi_fl0 (X : Finset P) : hi 0 (X.image flipEast) = -lo 0 X := by
  rcases X.eq_empty_or_nonempty with rfl | hX
  · simp [lo, hi]
  · obtain ⟨p, hp, e⟩ := exists_lo hX 0
    apply ps_hi_eq ⟨flipEast p, Finset.mem_image_of_mem _ hp, by rw [ps_fl0, e]⟩
    intro q hq
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
    rw [ps_fl0]; linarith [lo_le hx 0]

/-- The greatest ordinate of the `flipEast` image of `X` equals that of `X`: `flipEast` preserves every ordinate, so the maximum ordinate is unchanged (including the empty case, where both sides are `0`). -/
theorem ps_hi_fl1 (X : Finset P) : hi 1 (X.image flipEast) = hi 1 X := by
  rcases X.eq_empty_or_nonempty with rfl | hX
  · simp [hi]
  · obtain ⟨p, hp, e⟩ := exists_hi hX 1
    apply ps_hi_eq ⟨flipEast p, Finset.mem_image_of_mem _ hp, by rw [ps_fl1, e]⟩
    intro q hq
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
    rw [ps_fl1]; exact le_hi hx 1

/-- The leftmost abscissa `xL` of the `flipEast` image of `X` is the negated rightmost abscissa `xR` of `X`, since `xL X = lo 0 X` and `xR X = hi 0 X` and reflection negates abscissae. -/
theorem ps_xL_fl (X : Finset P) : xL (X.image flipEast) = -xR X := ps_lo_fl0 X
/-- The rightmost abscissa `xR` of the `flipEast` image of `X` is the negated leftmost abscissa `xL` of `X`, since `xR X = hi 0 X` and `xL X = lo 0 X` and reflection negates abscissae. -/
theorem ps_xR_fl (X : Finset P) : xR (X.image flipEast) = -xL X := ps_hi_fl0 X
/-- The top ordinate `yT` is unchanged by reflecting the configuration in the North axis: `flipEast` preserves every ordinate, so the maximum ordinate (or `0` for the empty set) is the same for `X.image flipEast` as for `X`. -/
theorem ps_yT_fl (X : Finset P) : yT (X.image flipEast) = yT X := ps_hi_fl1 X

/-- The middle axis `ax` is negated by reflecting the configuration in the North axis: reflection swaps the leftmost and rightmost abscissae and negates them, so the midpoint `(xL + xR) / 2` becomes its negative. -/
theorem ps_ax_fl (X : Finset P) : ax (X.image flipEast) = -ax X := by
  unfold ax; rw [ps_xL_fl, ps_xR_fl]; ring

/-- The width `wd` is unchanged by reflecting the configuration in the North axis: the rightmost and leftmost abscissae are swapped and negated, so their difference `xR - xL` is preserved. -/
theorem ps_wd_fl (X : Finset P) : wd (X.image flipEast) = wd X := by
  unfold wd; rw [ps_xL_fl, ps_xR_fl]; ring

/-- The top row `top` of the reflected configuration is the reflection of the top row of `X`: membership requires the greatest ordinate `yT`, which is preserved by `flipEast`, so the topmost points of `X.image flipEast` are exactly the reflections of the topmost points of `X`. -/
theorem ps_top_fl (X : Finset P) : top (X.image flipEast) = (top X).image flipEast := by
  unfold top
  rw [ps_yT_fl, Finset.filter_image]
  congr 1

/-- Being on a tangent axis is preserved under reflection, with the point reflected as well: `flipEast p` is on a tangent axis of `X.image flipEast` exactly when `p` is on a tangent axis of `X`, since the leftmost and rightmost abscissae are swapped and negated and the abscissa of `p` is negated. -/
theorem ps_OnTan_fl (X : Finset P) (p : P) :
    OnTan (X.image flipEast) (flipEast p) ↔ OnTan X p := by
  unfold OnTan; rw [ps_xL_fl, ps_xR_fl, ps_fl0, neg_inj, neg_inj]; exact or_comm

/-- Mirroring and reflecting commute, with the axis negated: mirroring the reflected point `flipEast v` in the axis `x = -c` gives the same point as reflecting (by `flipEast`) the mirror of `v` in the axis `x = c`, because both send the abscissa `v 0` to `v 0 - 2 * c` and leave the ordinate unchanged. -/
theorem ps_mir_fl (c : ℝ) (v : P) : mir (-c) (flipEast v) = flipEast (mir c v) :=
  P_ext (by simp only [mir, ps_fl0, pt_apply0]; ring) (by simp only [mir, ps_fl1, pt_apply1])

/-- Negating both endpoints does not change the distance between two real numbers: `|-x - -y|` equals `|x - y|`, since `-x - -y = -(x - y)` and the absolute value removes the outer sign. -/
theorem ps_absneg (x y : ℝ) : |-x - -y| = |x - y| := by
  rw [show -x - -y = -(x - y) by ring, abs_neg]

/-- The clearance `theta` is unchanged when the axis is negated and the configuration is reflected: the points off the axis correspond under `flipEast`, their distances to the axis are preserved, so half the least such distance (or `0` when no point is off the axis) is the same for `(-c, X.image flipEast)` as for `(c, X)`. -/
theorem ps_theta_fl (c : ℝ) (X : Finset P) : theta (-c) (X.image flipEast) = theta c X := by
  unfold theta
  have hf : (X.image flipEast).filter (fun p => p 0 ≠ -c) =
      (X.filter (fun p => p 0 ≠ c)).image flipEast := by
    rw [Finset.filter_image]; congr 1
    exact Finset.filter_congr (fun x _ => by simp only [ps_fl0, ne_eq, neg_inj])
  rw [hf]
  by_cases hY : (X.filter (fun p => p 0 ≠ c)).Nonempty
  · rw [dite_eq_left (hY.image _), dite_eq_left hY, Finset.inf'_image]
    have hfun : ((fun p : P => |p 0 - -c|) ∘ flipEast) = fun p => |p 0 - c| :=
      funext fun p => by simp only [Function.comp, ps_fl0, ps_absneg]
    simp only [hfun]
  · rw [dite_eq_right (fun h => hY (by
        obtain ⟨y, hy⟩ := h
        obtain ⟨x, hx, -⟩ := Finset.mem_image.mp hy
        exact ⟨x, hx⟩)), dite_eq_right hY]

/-- Top-row symmetry `Bsym` is preserved under reflection when the axis is negated: the reflected top row has the same cardinality, none of its points lies on `x = -c`, and each point's mirror in `x = -c` lies in the reflected configuration exactly when the original point's mirror in `x = c` lies in `X`. -/
theorem ps_Bsym_fl (c : ℝ) (X : Finset P) : Bsym (-c) (X.image flipEast) ↔ Bsym c X := by
  unfold Bsym
  rw [ps_top_fl, Finset.card_image_of_injective _ ps_fl_inj, forall_img]
  simp only [ps_fl0, ne_eq, neg_inj, ps_mir_fl, ps_mem_fl]

/-- Reflecting swaps the two sides of the middle axis: the number `lam` of points strictly left of `ax` in `X.image flipEast` is the number `rho` of points strictly right of `ax` in `X`, since `ax` is negated and each abscissa is negated. -/
theorem ps_lam_fl (S : Finset P) : lam (S.image flipEast) = rho S := by
  unfold lam rho
  rw [ps_ax_fl, Finset.filter_image, Finset.card_image_of_injective _ ps_fl_inj]
  congr 1
  exact Finset.filter_congr (fun x _ => by simp only [ps_fl0, neg_lt_neg_iff])

/-- Reflecting swaps the two sides of the middle axis: the number `rho` of points strictly right of `ax` in `X.image flipEast` is the number `lam` of points strictly left of `ax` in `X`, since `ax` is negated and each abscissa is negated. -/
theorem ps_rho_fl (S : Finset P) : rho (S.image flipEast) = lam S := by
  unfold lam rho
  rw [ps_ax_fl, Finset.filter_image, Finset.card_image_of_injective _ ps_fl_inj]
  congr 1
  exact Finset.filter_congr (fun x _ => by simp only [ps_fl0, neg_lt_neg_iff])

/-- The target height `ystar` is unchanged under reflection, with the distinguished point reflected as well: erasing `flipEast u` from the reflected configuration gives the reflection of `S.erase u`, and both `yT` and `wd` are preserved, so `ystar (S.image flipEast) (flipEast u) = yT (S.erase u) + wd S`. -/
theorem ps_ystar_fl (S : Finset P) (u : P) :
    ystar (S.image flipEast) (flipEast u) = ystar S u := by
  unfold ystar; rw [← Finset.image_erase ps_fl_inj, ps_yT_fl, ps_wd_fl]

/-- The marker class `IsMk` is preserved under reflection in the North axis: `u` is a marker (top-row, on a tangent axis, mirror image absent) of `S.image flipEast` reflected, exactly when `u` is a marker of `S`, since `flipEast` sends top rows to top rows, tangent axes to tangent axes and negates the middle axis. -/
theorem ps_IsMk_fl (S : Finset P) (u : P) : IsMk (S.image flipEast) (flipEast u) ↔ IsMk S u := by
  unfold IsMk
  rw [ps_top_fl, ps_mem_fl, ps_OnTan_fl, ps_ax_fl, ps_mir_fl, ps_mem_fl]

/-- The `IsQ` class is preserved under reflection in the North axis: `u` is off the middle axis, strictly closer to it than `theta` of the remaining robots, and the remaining top row is `Bsym`, for the reflected configuration exactly when the same holds for `S`, since `flipEast` negates abscissae and the axis and preserves ordinates, `theta` and `Bsym`. -/
theorem ps_IsQ_fl (S : Finset P) (u : P) : IsQ (S.image flipEast) (flipEast u) ↔ IsQ S u := by
  unfold IsQ
  rw [← Finset.image_erase ps_fl_inj]
  simp only [ps_mem_fl, ps_ax_fl, ps_fl0, ne_eq, neg_inj, ps_absneg, ps_theta_fl, ps_Bsym_fl]

/-- The `IsTP` class is preserved under reflection in the North axis: `u` is a top-row robot off a tangent axis and off the middle axis, with mirror image absent and farthest from the axis among such robots, for the reflected configuration exactly when the same holds for `S`, since `flipEast` preserves top rows and tangent membership, negates the axis and distances to it, and commutes with mirroring. -/
theorem ps_IsTP_fl (S : Finset P) (u : P) : IsTP (S.image flipEast) (flipEast u) ↔ IsTP S u := by
  unfold IsTP
  simp only [ps_top_fl, ps_mem_fl, forall_img, ps_OnTan_fl, ps_ax_fl, ps_fl0, ne_eq, neg_inj,
    ps_mir_fl, ps_absneg]

/-- The symmetry-break class `IsBrk` is preserved under reflection in the North axis: `m` lies on the middle axis and is topmost among robots on that axis, for the reflected configuration exactly when the same holds for `S`, since `flipEast` negates the axis and every abscissa and preserves every ordinate. -/
theorem ps_IsBrk_fl (S : Finset P) (m : P) : IsBrk (S.image flipEast) (flipEast m) ↔ IsBrk S m := by
  unfold IsBrk
  simp only [ps_mem_fl, forall_img, ps_ax_fl, ps_fl0, ps_fl1, neg_inj]

/-- A `BU` robot exists exactly when the top row is `Bsym` and the configuration unbalanced. -/
theorem ps_BU_iff (S : Finset P) : (∃ u, IsBU S u) ↔ Bsym (ax S) S ∧ lam S ≠ rho S := by
  constructor
  · rintro ⟨u, h1, h2, -⟩; exact ⟨h1, h2⟩
  · rintro ⟨hB, hl⟩
    obtain ⟨v, hv⟩ : (top S).Nonempty := Finset.card_pos.mp (by have := hB.1; omega)
    obtain ⟨hv0, hvm⟩ := hB.2 v hv
    have hvm' : mir (ax S) v ∈ top S :=
      Finset.mem_filter.mpr ⟨hvm, by rw [ps_mir1]; exact (Finset.mem_filter.mp hv).2⟩
    have hAne : ((top S).filter (fun w => (ax S < w 0 ↔ lam S < rho S))).Nonempty := by
      by_cases hs : (ax S < v 0 ↔ lam S < rho S)
      · exact ⟨v, Finset.mem_filter.mpr ⟨hv, hs⟩⟩
      · refine ⟨mir (ax S) v, Finset.mem_filter.mpr ⟨hvm', ?_⟩⟩
        rw [ps_mir0]
        have e : ax S < 2 * ax S - v 0 ↔ ¬ ax S < v 0 :=
          ⟨fun h h' => by linarith, fun h => by
            rcases lt_or_gt_of_ne hv0 with h' | h'
            · linarith
            · exact absurd h' h⟩
        rw [e]; tauto
    obtain ⟨u, hu, hmax⟩ := Finset.exists_max_image _ (fun w => |w 0 - ax S|) hAne
    obtain ⟨hut, hus⟩ := Finset.mem_filter.mp hu
    exact ⟨u, hB, hl, hut, hus.symm,
      fun w hw hws => hmax w (Finset.mem_filter.mpr ⟨hw, hws.trans hus⟩)⟩

/-- From one witness `v` in the top row that is off both tangent axes and off the middle axis and whose mirror image is absent, some robot is `IsTP`: take a robot satisfying those conditions and farthest from the middle axis (maximising `|w 0 - ax S|` over the filtered top row), which then dominates every other such robot. -/
theorem ps_TP_of {S : Finset P} {v : P} (hv : v ∈ top S) (h1 : ¬ OnTan S v) (h2 : v 0 ≠ ax S)
    (h3 : mir (ax S) v ∉ S) : ∃ u, IsTP S u := by
  obtain ⟨u, hu, hmax⟩ := Finset.exists_max_image
    ((top S).filter (fun w => ¬ OnTan S w ∧ w 0 ≠ ax S ∧ mir (ax S) w ∉ S))
    (fun w => |w 0 - ax S|) ⟨v, Finset.mem_filter.mpr ⟨hv, h1, h2, h3⟩⟩
  obtain ⟨hut, hu1, hu2, hu3⟩ := Finset.mem_filter.mp hu
  exact ⟨u, hut, hu1, hu2, hu3, fun w hw a b c => hmax w (Finset.mem_filter.mpr ⟨hw, a, b, c⟩)⟩

/-- If `S` has no marker and no `IsTP` robot, then every top-row robot `v` off the middle axis has its mirror image in `S`: otherwise `v` would itself be a marker if it were on a tangent axis, or a witness for `ps_TP_of` (and hence an `IsTP` robot) if it were not. -/
theorem ps_top_mir {S : Finset P} (hMk : ¬ ∃ u, IsMk S u) (hTP : ¬ ∃ u, IsTP S u) {v : P}
    (hv : v ∈ top S) (h0 : v 0 ≠ ax S) : mir (ax S) v ∈ S := by
  by_contra h
  by_cases ht : OnTan S v
  · exact hMk ⟨v, hv, ht, h⟩
  · exact hTP (ps_TP_of hv ht h0 h)

/-- If `S` is nonempty, has no marker and no `IsTP` robot, and no top-row robot lies on the middle axis, then the top row is `Bsym` about `ax S`: every top-row robot is off the axis and has its mirror image in `S` by `ps_top_mir`, and the topmost robot and its (distinct, since it is off the axis) mirror give at least two top-row robots. -/
theorem ps_Bsym_of {S : Finset P} (hMk : ¬ ∃ u, IsMk S u) (hTP : ¬ ∃ u, IsTP S u)
    (hS : S.Nonempty) (hax : ∀ v ∈ top S, v 0 ≠ ax S) : Bsym (ax S) S := by
  obtain ⟨v, hv, hve⟩ := exists_hi hS 1
  have hvt : v ∈ top S := Finset.mem_filter.mpr ⟨hv, hve⟩
  refine ⟨?_, fun w hw => ⟨hax w hw, ps_top_mir hMk hTP hw (hax w hw)⟩⟩
  have hm := ps_top_mir hMk hTP hvt (hax v hvt)
  have hmt : mir (ax S) v ∈ top S := Finset.mem_filter.mpr ⟨hm, by rw [ps_mir1]; exact hve⟩
  have hne : mir (ax S) v ≠ v := fun h => hax v hvt (by
    have := congrArg (fun z : P => z 0) h
    simp only [ps_mir0] at this; linarith)
  exact Finset.one_lt_card.mpr ⟨_, hmt, _, hvt, hne⟩

/-- Counting `S` by abscissa relative to the middle axis: the number of robots equals those strictly left of `ax S` (`lam`), plus those strictly right (`rho`), plus those exactly on the axis. -/
theorem ps_card_split (S : Finset P) :
    S.card = lam S + rho S + (S.filter (fun p => p 0 = ax S)).card := by
  have h1 := Finset.card_filter_add_card_filter_not (s := S) (fun p : P => p 0 < ax S)
  have h2 := Finset.card_filter_add_card_filter_not (s := S.filter (fun p : P => ¬ p 0 < ax S))
    (fun p : P => ax S < p 0)
  rw [Finset.filter_filter, Finset.filter_filter] at h2
  have e1 : S.filter (fun p => ¬ p 0 < ax S ∧ ax S < p 0) = S.filter (fun p => ax S < p 0) :=
    Finset.filter_congr (fun x _ => ⟨fun h => h.2, fun h => ⟨not_lt.mpr h.le, h⟩⟩)
  have e2 : S.filter (fun p => ¬ p 0 < ax S ∧ ¬ ax S < p 0) = S.filter (fun p => p 0 = ax S) :=
    Finset.filter_congr (fun x _ => ⟨fun h => le_antisymm (not_lt.mp h.2) (not_lt.mp h.1),
      fun h => ⟨by rw [h]; exact lt_irrefl _, by rw [h]; exact lt_irrefl _⟩⟩)
  rw [e1, e2] at h2
  unfold lam rho; omega

/-- **A symmetry-break mover exists** in a class-5 configuration of an odd number of robots. -/
theorem ps_brk_exists {S : Finset P} (hw : wd S ≠ 0) (hMk : ¬ ∃ u, IsMk S u)
    (hTP : ¬ ∃ u, IsTP S u) (hBU : ¬ ∃ u, IsBU S u) (hodd : Odd S.card) : ∃ m, IsBrk S m := by
  have hS : S.Nonempty := (erase_ne hw (0 : P)).mono (Finset.erase_subset _ _)
  by_cases hax : ∃ v ∈ top S, v 0 = ax S
  · obtain ⟨v, hv, hv0⟩ := hax
    have hv' := Finset.mem_filter.mp hv
    exact ⟨v, hv'.1, hv0, fun w hw _ => by rw [hv'.2]; exact le_hi hw 1⟩
  · push Not at hax
    have hB : Bsym (ax S) S := ps_Bsym_of hMk hTP hS hax
    have hl : lam S = rho S := by
      by_contra h; exact hBU ((ps_BU_iff S).mpr ⟨hB, h⟩)
    have hne : (S.filter (fun p => p 0 = ax S)).Nonempty := by
      rw [← Finset.card_pos]
      by_contra h0
      have hc := ps_card_split S
      exact (Nat.not_even_iff_odd.mpr hodd) ⟨rho S, by omega⟩
    obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image _ (fun p => p 1) hne
    have hm' := Finset.mem_filter.mp hm
    exact ⟨m, hm'.1, hm'.2, fun w hw hw0 => hmax w (Finset.mem_filter.mpr ⟨hw, hw0⟩)⟩

/-- Without a `Bsym` top row after `m` leaves, `m` is the topmost robot. -/
theorem ps_case {S : Finset P} (hMk : ¬ ∃ u, IsMk S u) (hTP : ¬ ∃ u, IsTP S u) {m : P}
    (hm : IsBrk S m) (hB : ¬ Bsym (ax S) (S.erase m)) : ∀ v ∈ S, v 1 ≤ m 1 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨v, hv, hvm⟩ := hcon
  have hS : S.Nonempty := ⟨v, hv⟩
  have hvT : v 1 ≤ yT S := le_hi hv 1
  have hax : ∀ w ∈ top S, w 0 ≠ ax S := fun w hw hw0 => by
    have h1 := hm.2.2 w (Finset.mem_filter.mp hw).1 hw0
    have h2 : w 1 = yT S := (Finset.mem_filter.mp hw).2
    linarith
  have hBS := ps_Bsym_of hMk hTP hS hax
  apply hB
  obtain ⟨t, ht, hte⟩ := exists_hi hS 1
  have htm : t ≠ m := fun h => by
    rw [h] at hte
    have : m 1 = yT S := hte
    linarith
  have hyT : yT (S.erase m) = yT S :=
    ps_hi_eq (i := 1) ⟨t, Finset.mem_erase.mpr ⟨htm, ht⟩, hte⟩
      (fun p hp => le_hi (Finset.mem_erase.mp hp).2 1)
  have htop : top (S.erase m) = top S := by
    unfold top; rw [hyT]; ext u
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨⟨-, hu⟩, h⟩; exact ⟨hu, h⟩
    · rintro ⟨hu, h⟩
      refine ⟨⟨fun e => ?_, hu⟩, h⟩
      rw [e] at h; linarith
  refine ⟨by rw [htop]; exact hBS.1, fun w hw => ?_⟩
  rw [htop] at hw
  obtain ⟨h0, hmir⟩ := hBS.2 w hw
  refine ⟨h0, Finset.mem_erase.mpr ⟨fun e => h0 ?_, hmir⟩⟩
  have := congrArg (fun z : P => z 0) e
  simp only [ps_mir0] at this; rw [hm.2.1] at this; linarith

/-- Any configuration with `wd S = 0`, or with a marker, `IsQ`, `IsTP` or `IsBU` robot, has class `podKind S ≤ 4`: only a configuration in none of these cases falls through to class `5`, the symmetry break. -/
theorem ps_kind_le {S : Finset P} (h : wd S = 0 ∨ (∃ u, IsMk S u) ∨ (∃ u, IsQ S u) ∨
    (∃ u, IsTP S u) ∨ (∃ u, IsBU S u)) : podKind S ≤ 4 := by
  unfold podKind
  split_ifs <;> first | omega | (exfalso; rcases h with h | h | h | h | h <;> contradiction)

/-- In a class-`5` configuration (`wd S ≠ 0` and no marker, `IsQ`, `IsTP` or `IsBU` robot), the move is the symmetry break by the given break robot `m`: `m` goes to `pt (ax S + theta (ax S) (S.erase m)) (ystar S m)` when the remaining robots have a `Bsym` top row, and to `pt (xR S) (ystar S m)` (the east tangent) otherwise. -/
theorem ps_move5 (F : Multiset P) {S : Finset P} (hw : wd S ≠ 0) (hMk : ¬ ∃ u, IsMk S u)
    (hQ : ¬ ∃ u, IsQ S u) (hTP : ¬ ∃ u, IsTP S u) (hBU : ¬ ∃ u, IsBU S u) {m : P}
    (hm : IsBrk S m) :
    podMove F S = some (m, if Bsym (ax S) (S.erase m) then
      pt (ax S + theta (ax S) (S.erase m)) (ystar S m) else pt (xR S) (ystar S m)) := by
  have h5 : ∃ m, IsBrk S m := ⟨m, hm⟩
  have e : choose h5 = m := IsBrk_unique (Classical.choose_spec h5) hm
  unfold podMove
  rw [ite_eq_right hw, dite_eq_right hMk, dite_eq_right hQ, dite_eq_right hTP, dite_eq_right hBU, dite_eq_left h5, e]

/-- In a class-`2` configuration (`wd X ≠ 0`, no marker, and the given `IsQ` robot `q`), `podMove` sends `q` to distance `theta (ax X) (X.erase q)` from the middle axis on `q`'s own side, at height `ystar X q`; the `if q 0 < ax X` branch picks the west (`ax X - theta`) or east (`ax X + theta`) side. -/
theorem ps_moveQ (F : Multiset P) {X : Finset P} (hw : wd X ≠ 0) (hMk : ¬ ∃ u, IsMk X u)
    {q : P} (hq : IsQ X q) :
    podMove F X = some (q, pt (if q 0 < ax X then ax X - theta (ax X) (X.erase q)
      else ax X + theta (ax X) (X.erase q)) (ystar X q)) := by
  have h2 : ∃ u, IsQ X u := ⟨q, hq⟩
  have e : choose h2 = q := IsQ_unique (Classical.choose_spec h2) hq
  unfold podMove
  rw [ite_eq_right hw, dite_eq_right hMk, dite_eq_left h2, e]

/-- In a class-`3` configuration (`wd X ≠ 0`, no marker, no `IsQ` robot, and the given `IsTP` robot `q`), `podMove` sends `q` to its side's tangent axis, `tanX X q` (east `xR X` if `q` is right of `ax X`, west `xL X` otherwise), at height `ystar X q`. -/
theorem ps_moveTP (F : Multiset P) {X : Finset P} (hw : wd X ≠ 0) (hMk : ¬ ∃ u, IsMk X u)
    (hQ : ¬ ∃ u, IsQ X u) {q : P} (hq : IsTP X q) :
    podMove F X = some (q, pt (tanX X q) (ystar X q)) := by
  have h2 : ∃ u, IsTP X u := ⟨q, hq⟩
  have e : choose h2 = q := IsTP_unique (Classical.choose_spec h2) hq
  unfold podMove
  rw [ite_eq_right hw, dite_eq_right hMk, dite_eq_right hQ, dite_eq_left h2, e]

theorem ps_seg {x y q : P} (h : q ∈ segment ℝ x y) (h1 : q ≠ x) (h2 : q ≠ y) :
    ∃ b : ℝ, 0 < b ∧ b < 1 ∧ q 0 = x 0 + b * (y 0 - x 0) ∧ q 1 = x 1 + b * (y 1 - x 1) := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := h
  have ha' : a = 1 - b := by linarith
  subst ha'
  refine ⟨b, lt_of_le_of_ne hb (fun e => h1 ?_), lt_of_le_of_ne (by linarith) (fun e => h2 ?_),
    ?_, ?_⟩
  · subst e; simp
  · subst e; simp
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

theorem ps_theta_pos {X : Finset P} {c : ℝ} {v : P} (hv : v ∈ X) (hv0 : v 0 ≠ c) :
    0 < theta c X := by
  unfold theta
  have hm : v ∈ X.filter (fun p => p 0 ≠ c) := Finset.mem_filter.mpr ⟨hv, hv0⟩
  rw [dite_eq_left ⟨v, hm⟩]
  apply div_pos _ two_pos
  obtain ⟨q, hq, hqe⟩ := (X.filter (fun p => p 0 ≠ c)).exists_mem_eq_inf' ⟨v, hm⟩
    (fun p => |p 0 - c|)
  rw [hqe]; exact abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hq).2)

theorem ps_wd_pos {S : Finset P} {m : P} (hw : wd S ≠ 0) (hmS : m ∈ S) : 0 < wd S := by
  have h1 : xL S ≤ m 0 := lo_le hmS 0
  have h2 : m 0 ≤ xR S := le_hi hmS 0
  have : 0 ≤ wd S := by unfold wd; linarith
  exact lt_of_le_of_ne this (Ne.symm hw)

theorem ps_abs_le {S : Finset P} {p : P} (hp : p ∈ S) : |p 0 - ax S| ≤ wd S / 2 := by
  have h1 : xL S ≤ p 0 := lo_le hp 0
  have h2 : p 0 ≤ xR S := le_hi hp 0
  rw [abs_le]; unfold ax wd; constructor <;> linarith

theorem ps_box {S : Finset P} {m p : P} (hm : m ∈ S) (hmL : xL S < m 0) (hmR : m 0 < xR S)
    (hpL : xL S ≤ p 0) (hpR : p 0 ≤ xR S) :
    xL (insert p (S.erase m)) = xL S ∧ xR (insert p (S.erase m)) = xR S := by
  have hS : S.Nonempty := ⟨m, hm⟩
  obtain ⟨l, hl, hle⟩ := exists_lo hS 0
  obtain ⟨r, hr, hre⟩ := exists_hi hS 0
  have hlm : l ≠ m := fun e => by
    rw [e] at hle
    have : m 0 = xL S := hle
    linarith
  have hrm : r ≠ m := fun e => by
    rw [e] at hre
    have : m 0 = xR S := hre
    linarith
  constructor
  · apply ps_lo_eq (i := 0) ⟨l, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hlm, hl⟩), hle⟩
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact hpL
    · exact lo_le (Finset.mem_erase.mp hq).2 0
  · apply ps_hi_eq (i := 0) ⟨r, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hrm, hr⟩), hre⟩
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact hpR
    · exact le_hi (Finset.mem_erase.mp hq).2 0

theorem ps_frame {S : Finset P} {m p : P} (hw : wd S ≠ 0) (hmS : m ∈ S) (hm0 : m 0 = ax S)
    (hp : |p 0 - ax S| ≤ wd S / 2) :
    xL (insert p (S.erase m)) = xL S ∧ xR (insert p (S.erase m)) = xR S ∧
    ax (insert p (S.erase m)) = ax S ∧ wd (insert p (S.erase m)) = wd S := by
  have hwp := ps_wd_pos hw hmS
  have hxL : xL S = ax S - wd S / 2 := by unfold ax wd; ring
  have hxR : xR S = ax S + wd S / 2 := by unfold ax wd; ring
  rw [abs_le] at hp
  obtain ⟨h1, h2⟩ := ps_box hmS (by linarith) (by linarith) (by linarith) (by linarith)
  exact ⟨h1, h2, by unfold ax; rw [h1, h2], by unfold wd; rw [h1, h2]⟩

theorem ps_notTan {S : Finset P} {m p : P} (hw : wd S ≠ 0) (hmS : m ∈ S) (hm0 : m 0 = ax S)
    (hp : |p 0 - ax S| < wd S / 2) : ¬ OnTan (insert p (S.erase m)) p := by
  obtain ⟨fL, fR, -, -⟩ := ps_frame hw hmS hm0 hp.le
  have hxL : xL S = ax S - wd S / 2 := by unfold ax wd; ring
  have hxR : xR S = ax S + wd S / 2 := by unfold ax wd; ring
  rw [abs_lt] at hp
  unfold OnTan; rw [fL, fR, hxL, hxR]
  rintro (h | h) <;> linarith

theorem ps_yT_above {R : Finset P} {p : P} (h : ∀ u ∈ R, u 1 < p 1) : yT (insert p R) = p 1 :=
  ps_hi_eq (i := 1) ⟨p, Finset.mem_insert_self p R, rfl⟩ (fun q hq => by
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact le_refl _
    · exact (h q hq).le)

theorem ps_top_above {R : Finset P} {p : P} (h : ∀ u ∈ R, u 1 < p 1) :
    ∀ u ∈ top (insert p R), u = p := by
  intro u hu
  obtain ⟨hu1, hu2⟩ := Finset.mem_filter.mp hu
  rw [ps_yT_above h] at hu2
  rcases Finset.mem_insert.mp hu1 with e | hu1
  · exact e
  · exact absurd hu2 (h u hu1).ne

theorem ps_mem_top_above {R : Finset P} {p : P} (h : ∀ u ∈ R, u 1 < p 1) :
    p ∈ top (insert p R) :=
  Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, (ps_yT_above h).symm⟩

theorem ps_mir_notin {R : Finset P} {p : P} {a : ℝ} (hp0 : p 0 ≠ a) (h : ∀ u ∈ R, u 1 < p 1) :
    mir a p ∉ insert p R := by
  intro hm
  rcases Finset.mem_insert.mp hm with e | e
  · have := congrArg (fun z : P => z 0) e
    simp only [ps_mir0] at this
    exact hp0 (by linarith)
  · have := h _ e; rw [ps_mir1] at this; exact lt_irrefl _ this

/-- The symmetry break when the others have a `Bsym` top row: `m` goes to distance `θ` from
the middle axis on the side `e`, above everybody; intermediates are class 2, the end class 3. -/
theorem ps_coreA (F : Multiset P) {S : Finset P} {m : P} (hw : wd S ≠ 0) (hmS : m ∈ S)
    (hm0 : m 0 = ax S) (hB : Bsym (ax S) (S.erase m)) {e : ℝ} (he : e = 1 ∨ e = -1) {T : P}
    (hT : T = pt (ax S + e * theta (ax S) (S.erase m)) (ystar S m)) :
    T ≠ m ∧ T ∉ S.erase m ∧ podKind (insert T (S.erase m)) ≤ 4 ∧
    ∀ q ∈ segment ℝ m T, q ≠ m → q ≠ T → q ∉ S.erase m ∧
      podKind (insert q (S.erase m)) ≤ 4 ∧ podMove F (insert q (S.erase m)) = some (q, T) := by
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = theta (ax S) (S.erase m) := ⟨_, rfl⟩
  rw [← hθ] at hT
  have hwp := ps_wd_pos hw hmS
  have hY : ystar S m = yT (S.erase m) + wd S := rfl
  have hR : ∀ u ∈ S.erase m, u 1 ≤ yT (S.erase m) := fun u hu => le_hi hu 1
  obtain ⟨v, hv⟩ : (top (S.erase m)).Nonempty := Finset.card_pos.mp (by have := hB.1; omega)
  have hv0 := (hB.2 v hv).1
  have hvR := (Finset.mem_filter.mp hv).1
  have hθpos : 0 < θ := by rw [hθ]; exact ps_theta_pos hvR hv0
  have hθle : θ ≤ |v 0 - ax S| / 2 := by rw [hθ]; exact theta_le hvR hv0
  have hvin := ps_abs_le (Finset.mem_of_mem_erase hvR)
  have hfar : ∀ u ∈ S.erase m, u 0 ≠ ax S → 2 * θ ≤ |u 0 - ax S| := fun u hu hu0 => by
    have := theta_le hu hu0; rw [← hθ] at this; linarith
  have he1 : ∀ t : ℝ, |e * t| = |t| := fun t => by rcases he with rfl | rfl <;> simp
  have he0 : e ≠ 0 := by rcases he with rfl | rfl <;> norm_num
  have hT0 : T 0 = ax S + e * θ := by rw [hT, pt_apply0]
  have hT1 : T 1 = yT (S.erase m) + wd S := by rw [hT, pt_apply1, hY]
  have hTabs : |T 0 - ax S| = θ := by
    rw [hT0, show ax S + e * θ - ax S = e * θ by ring, he1, abs_of_pos hθpos]
  have hTm : T ≠ m := fun h => by
    have h0 : T 0 = m 0 := by rw [h]
    rw [h0, hm0, sub_self, abs_zero] at hTabs; linarith
  have hTR : ∀ u ∈ S.erase m, u 1 < T 1 := fun u hu => by rw [hT1]; linarith [hR u hu]
  have hTnR : T ∉ S.erase m := fun h => lt_irrefl _ (hTR T h)
  have hTlt : |T 0 - ax S| < wd S / 2 := by rw [hTabs]; linarith
  have hT0ne : T 0 ≠ ax S := fun h => by
    rw [h, sub_self, abs_zero] at hTabs; linarith
  obtain ⟨-, -, fa, -⟩ := ps_frame hw hmS hm0 hTlt.le
  have hTP : IsTP (insert T (S.erase m)) T := by
    refine ⟨ps_mem_top_above hTR, ps_notTan hw hmS hm0 hTlt, by rw [fa]; exact hT0ne,
      by rw [fa]; exact ps_mir_notin hT0ne hTR, ?_⟩
    intro u hu _ _ _; rw [ps_top_above hTR u hu]
  refine ⟨hTm, hTnR, ps_kind_le (Or.inr (Or.inr (Or.inr (Or.inl ⟨T, hTP⟩)))), ?_⟩
  intro q hq hqm hqT
  obtain ⟨b, hb0, hb1, hq0, -⟩ := ps_seg hq hqm hqT
  rw [hT0, hm0] at hq0
  have hqd : q 0 - ax S = b * (e * θ) := by rw [hq0]; ring
  have hqabs : |q 0 - ax S| = b * θ := by
    rw [hqd, abs_mul, he1, abs_of_pos hb0, abs_of_pos hθpos]
  have hbθ : 0 < b * θ := mul_pos hb0 hθpos
  have hqlt : |q 0 - ax S| < θ := by rw [hqabs]; nlinarith
  have hq0ne : q 0 ≠ ax S := fun h => by
    rw [h, sub_self, abs_zero] at hqabs; linarith
  have hqR : q ∉ S.erase m := fun h => by
    have := hfar q h hq0ne; linarith
  have hqw : |q 0 - ax S| < wd S / 2 := by linarith
  obtain ⟨-, -, ga, gw⟩ := ps_frame hw hmS hm0 hqw.le
  have hQ : IsQ (insert q (S.erase m)) q := by
    refine ⟨Finset.mem_insert_self _ _, by rw [ga]; exact hq0ne, ?_, ?_⟩
    · rw [ga, Finset.erase_insert hqR, ← hθ]; exact hqlt
    · rw [ga, Finset.erase_insert hqR]; exact hB
  have hnoMk : ¬ ∃ u, IsMk (insert q (S.erase m)) u := by
    rintro ⟨u, hut, hutan, hmir⟩
    by_cases hu : u = q
    · subst hu; exact ps_notTan hw hmS hm0 hqw hutan
    · have hu1 := Finset.mem_filter.mp hut
      have huR : u ∈ S.erase m := (Finset.mem_insert.mp hu1.1).resolve_left hu
      have hutop : u ∈ top (S.erase m) := by
        refine Finset.mem_filter.mpr ⟨huR, le_antisymm (hR u huR) ?_⟩
        obtain ⟨t, ht, hte⟩ := exists_hi (erase_ne hw m) 1
        have h3 := le_hi (Finset.mem_insert_of_mem ht : t ∈ insert q (S.erase m)) 1
        have e1 : u 1 = hi 1 (insert q (S.erase m)) := hu1.2
        have e2 : yT (S.erase m) = hi 1 (S.erase m) := rfl
        linarith
      apply hmir; rw [ga]; exact Finset.mem_insert_of_mem (hB.2 u hutop).2
  have hmv := ps_moveQ F (by rw [gw]; exact hw) hnoMk hQ
  refine ⟨hqR, ps_kind_le (Or.inr (Or.inr (Or.inl ⟨q, hQ⟩))), ?_⟩
  have hys : ystar (insert q (S.erase m)) q = ystar S m := by
    unfold ystar; rw [Finset.erase_insert hqR, gw]
  have hif : (if q 0 < ax S then ax S - θ else ax S + θ) = ax S + e * θ := by
    rcases he with rfl | rfl
    · rw [ite_eq_right (not_lt.mpr (by linarith))]; ring
    · rw [ite_eq_left (by linarith)]; ring
  rw [hmv, ga, Finset.erase_insert hqR, ← hθ, hys, hif, hT]

/-- The symmetry break when `m` is alone on top: `m` goes to the tangent axis on the side `e`;
intermediates are class 3, the end class 1. -/
theorem ps_coreB (F : Multiset P) {S : Finset P} {m : P} (hw : wd S ≠ 0) (hmS : m ∈ S)
    (hm0 : m 0 = ax S) (htop : ∀ v ∈ S, v 1 ≤ m 1) (hB : ¬ Bsym (ax S) (S.erase m)) {e : ℝ}
    (he : e = 1 ∨ e = -1) {T : P} (hT : T = pt (ax S + e * (wd S / 2)) (ystar S m)) :
    T ≠ m ∧ T ∉ S.erase m ∧ podKind (insert T (S.erase m)) ≤ 4 ∧
    ∀ q ∈ segment ℝ m T, q ≠ m → q ≠ T → q ∉ S.erase m ∧
      podKind (insert q (S.erase m)) ≤ 4 ∧ podMove F (insert q (S.erase m)) = some (q, T) := by
  have hwp := ps_wd_pos hw hmS
  have hY : ystar S m = yT (S.erase m) + wd S := rfl
  have hR : ∀ u ∈ S.erase m, u 1 ≤ yT (S.erase m) := fun u hu => le_hi hu 1
  have hYm : yT (S.erase m) ≤ m 1 := by
    obtain ⟨t, ht, hte⟩ := exists_hi (erase_ne hw m) 1
    have := htop t (Finset.mem_of_mem_erase ht)
    have e2 : yT (S.erase m) = hi 1 (S.erase m) := rfl
    linarith
  have he1 : ∀ t : ℝ, |e * t| = |t| := fun t => by rcases he with rfl | rfl <;> simp
  have hxL : xL S = ax S - wd S / 2 := by unfold ax wd; ring
  have hxR : xR S = ax S + wd S / 2 := by unfold ax wd; ring
  have hT0 : T 0 = ax S + e * (wd S / 2) := by rw [hT, pt_apply0]
  have hT1 : T 1 = yT (S.erase m) + wd S := by rw [hT, pt_apply1, hY]
  have hTabs : |T 0 - ax S| = wd S / 2 := by
    rw [hT0, show ax S + e * (wd S / 2) - ax S = e * (wd S / 2) by ring, he1,
      abs_of_pos (by linarith)]
  have hT0ne : T 0 ≠ ax S := fun h => by
    rw [h, sub_self, abs_zero] at hTabs; linarith
  have hTm : T ≠ m := fun h => hT0ne (by rw [h, hm0])
  have hTR : ∀ u ∈ S.erase m, u 1 < T 1 := fun u hu => by rw [hT1]; linarith [hR u hu]
  have hTnR : T ∉ S.erase m := fun h => lt_irrefl _ (hTR T h)
  obtain ⟨fL, fR, fa, -⟩ := ps_frame hw hmS hm0 hTabs.le
  have hMk : IsMk (insert T (S.erase m)) T := by
    refine ⟨ps_mem_top_above hTR, ?_, by rw [fa]; exact ps_mir_notin hT0ne hTR⟩
    unfold OnTan; rw [fL, fR, hxL, hxR, hT0]
    rcases he with rfl | rfl
    · right; ring
    · left; ring
  refine ⟨hTm, hTnR, ps_kind_le (Or.inr (Or.inl ⟨T, hMk⟩)), ?_⟩
  intro q hq hqm hqT
  obtain ⟨b, hb0, hb1, hq0, hq1⟩ := ps_seg hq hqm hqT
  rw [hT0, hm0] at hq0
  rw [hT1] at hq1
  have hqd : q 0 - ax S = b * (e * (wd S / 2)) := by rw [hq0]; ring
  have hbw : 0 < b * (wd S / 2) := mul_pos hb0 (by linarith)
  have hqabs : |q 0 - ax S| = b * (wd S / 2) := by
    rw [hqd, abs_mul, he1, abs_of_pos hb0, abs_of_pos (by linarith : (0:ℝ) < wd S / 2)]
  have hqlt : |q 0 - ax S| < wd S / 2 := by rw [hqabs]; nlinarith
  have hq0ne : q 0 ≠ ax S := fun h => by
    rw [h, sub_self, abs_zero] at hqabs; linarith
  have hqR : ∀ u ∈ S.erase m, u 1 < q 1 := fun u hu => by
    have h1 := hR u hu
    have h2 : 0 ≤ (1 - b) * (m 1 - yT (S.erase m)) := mul_nonneg (by linarith) (by linarith)
    have h3 := mul_pos hb0 hwp
    rw [hq1]; nlinarith
  have hqnR : q ∉ S.erase m := fun h => lt_irrefl _ (hqR q h)
  obtain ⟨gL, gR, ga, gw⟩ := ps_frame hw hmS hm0 hqlt.le
  have hntan := ps_notTan hw hmS hm0 hqlt
  have htq := ps_top_above hqR
  have hTPq : IsTP (insert q (S.erase m)) q := by
    refine ⟨ps_mem_top_above hqR, hntan, by rw [ga]; exact hq0ne,
      by rw [ga]; exact ps_mir_notin hq0ne hqR, fun u hu _ _ _ => by rw [htq u hu]⟩
  have hnoMk : ¬ ∃ u, IsMk (insert q (S.erase m)) u := by
    rintro ⟨u, hut, hutan, -⟩; rw [htq u hut] at hutan; exact hntan hutan
  have hnoQ : ¬ ∃ u, IsQ (insert q (S.erase m)) u := by
    rintro ⟨u, -, -, -, hBs⟩
    rw [ga] at hBs
    by_cases huq : u = q
    · subst huq; rw [Finset.erase_insert hqnR] at hBs; exact hB hBs
    · have hqin : q ∈ (insert q (S.erase m)).erase u :=
        Finset.mem_erase.mpr ⟨Ne.symm huq, Finset.mem_insert_self _ _⟩
      have hall : ∀ x ∈ top ((insert q (S.erase m)).erase u), x = q := by
        intro x hx
        obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
        by_contra hxq
        have hxR : x ∈ S.erase m :=
          (Finset.mem_insert.mp (Finset.mem_of_mem_erase hx1)).resolve_left hxq
        have h1 := le_hi hqin 1
        have h2 : x 1 = hi 1 ((insert q (S.erase m)).erase u) := hx2
        linarith [hqR x hxR]
      have hc : (top ((insert q (S.erase m)).erase u)).card ≤ 1 :=
        Finset.card_le_one.mpr (fun a ha c hc => by rw [hall a ha, hall c hc])
      have := hBs.1; omega
  have hmv := ps_moveTP F (by rw [gw]; exact hw) hnoMk hnoQ hTPq
  refine ⟨hqnR, ps_kind_le (Or.inr (Or.inr (Or.inr (Or.inl ⟨q, hTPq⟩)))), ?_⟩
  have hys : ystar (insert q (S.erase m)) q = ystar S m := by
    unfold ystar; rw [Finset.erase_insert hqnR, gw]
  have htan : tanX (insert q (S.erase m)) q = ax S + e * (wd S / 2) := by
    unfold tanX; rw [ga, gR, gL, hxL, hxR]
    rcases he with rfl | rfl
    · rw [ite_eq_left (by linarith)]; ring
    · rw [ite_eq_right (not_lt.mpr (by linarith))]; ring
  rw [hmv, hys, htan, hT]

/-- The symmetry-break target on the side `e` (`1`: East, `-1`: West). -/
noncomputable def psT (S : Finset P) (m : P) (e : ℝ) : P :=
  if Bsym (ax S) (S.erase m) then pt (ax S + e * theta (ax S) (S.erase m)) (ystar S m)
  else pt (ax S + e * (wd S / 2)) (ystar S m)

theorem ps_core (F : Multiset P) {S : Finset P} {m : P} (hw : wd S ≠ 0)
    (hMk : ¬ ∃ u, IsMk S u) (hTP : ¬ ∃ u, IsTP S u) (hm : IsBrk S m) {e : ℝ}
    (he : e = 1 ∨ e = -1) :
    psT S m e ≠ m ∧ psT S m e ∉ S.erase m ∧ podKind (insert (psT S m e) (S.erase m)) ≤ 4 ∧
    ∀ q ∈ segment ℝ m (psT S m e), q ≠ m → q ≠ psT S m e → q ∉ S.erase m ∧
      podKind (insert q (S.erase m)) ≤ 4 ∧
      podMove F (insert q (S.erase m)) = some (q, psT S m e) := by
  by_cases hB : Bsym (ax S) (S.erase m)
  · exact ps_coreA F hw hm.1 hm.2.1 hB he (by unfold psT; rw [ite_eq_left hB])
  · exact ps_coreB F hw hm.1 hm.2.1 (ps_case hMk hTP hm hB) hB he (by unfold psT; rw [ite_eq_right hB])

theorem ps_img_update {n : ℕ} {c : Fin n → P} (hc : Function.Injective c) (m : Fin n) (p : P) :
    Finset.univ.image (Function.update c m p) = insert p ((Finset.univ.image c).erase (c m)) := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase]
  constructor
  · rintro ⟨i, rfl⟩
    by_cases hi : i = m
    · subst hi; left; exact Function.update_self _ _ _
    · right; rw [Function.update_of_ne hi]; exact ⟨fun h => hi (hc h), i, rfl⟩
  · rintro (rfl | ⟨hx, i, rfl⟩)
    · exact ⟨m, Function.update_self _ _ _⟩
    · exact ⟨i, by rw [Function.update_of_ne (fun h => hx (by rw [h]))]⟩

theorem ps_inj_update {n : ℕ} {c : Fin n → P} (hc : Function.Injective c) (m : Fin n) {p : P}
    (hp : p ∉ (Finset.univ.image c).erase (c m)) : Function.Injective (Function.update c m p) := by
  have hmem : ∀ j, j ≠ m → c j ∈ (Finset.univ.image c).erase (c m) := fun j hj =>
    Finset.mem_erase.mpr ⟨fun h => hj (hc h), Finset.mem_image_of_mem c (Finset.mem_univ j)⟩
  intro i j hij
  by_cases hi : i = m <;> by_cases hj : j = m
  · rw [hi, hj]
  · subst hi
    rw [Function.update_self, Function.update_of_ne hj] at hij
    rw [hij] at hp; exact absurd (hmem j hj) hp
  · subst hj
    rw [Function.update_self, Function.update_of_ne hi] at hij
    rw [← hij] at hp; exact absurd (hmem i hi) hp
  · rw [Function.update_of_ne hi, Function.update_of_ne hj] at hij; exact hc hij

/-- **`start`**: a configuration of distinct points is good, or it is a symmetry break: the
topmost robot `m` on the middle axis moves to its local East (class 2 or 3 while it moves),
everybody else stays. -/
theorem pod_start (F : Multiset P) (hnd : F.Nodup) (hodd : Odd F.card) (hv : VerticalPattern F) {n : ℕ}
    (hn : F.card = n) (c : Fin n → P) (hc : Function.Injective c) :
    podGood c ∨ ∃ m, (∀ i, i ≠ m → ∀ b, tgt podRule F c i b = c i) ∧ ∀ b,
      tgt podRule F c m b ≠ c m ∧ podGood (Function.update c m (tgt podRule F c m b)) ∧
      ∀ q ∈ segment ℝ (c m) (tgt podRule F c m b), q ≠ c m → q ≠ tgt podRule F c m b →
        podGood (Function.update c m q) ∧
        tgt podRule F (Function.update c m q) m true = tgt podRule F c m b ∧
        ∀ i, i ≠ m → tgt podRule F (Function.update c m q) i true = c i := by
  by_cases hk : podKind (Finset.univ.image c) ≤ 4
  · exact Or.inl ⟨hc, hk⟩
  right
  set S := Finset.univ.image c with hS
  have hw : wd S ≠ 0 := fun h => hk (ps_kind_le (Or.inl h))
  have hMk : ¬ ∃ u, IsMk S u := fun h => hk (ps_kind_le (Or.inr (Or.inl h)))
  have hQ : ¬ ∃ u, IsQ S u := fun h => hk (ps_kind_le (Or.inr (Or.inr (Or.inl h))))
  have hTP : ¬ ∃ u, IsTP S u := fun h => hk (ps_kind_le (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  have hBU : ¬ ∃ u, IsBU S u := fun h => hk (ps_kind_le (Or.inr (Or.inr (Or.inr (Or.inr h)))))
  have hcard : S.card = n := by
    rw [hS, Finset.card_image_of_injective _ hc, Finset.card_univ, Fintype.card_fin]
  obtain ⟨m0, hm0⟩ := ps_brk_exists hw hMk hTP hBU (by rw [hcard, ← hn]; exact hodd)
  obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp hm0.1
  -- the flipped configuration (bit `false`) is a symmetry break too, with mover `flipEast (c m)`
  have hw' : wd (S.image flipEast) ≠ 0 := by rw [ps_wd_fl]; exact hw
  have hMk' : ¬ ∃ u, IsMk (S.image flipEast) u := fun ⟨u, hu⟩ =>
    hMk ⟨flipEast u, (ps_IsMk_fl S (flipEast u)).mp (by rw [flipEast_flipEast]; exact hu)⟩
  have hQ' : ¬ ∃ u, IsQ (S.image flipEast) u := fun ⟨u, hu⟩ =>
    hQ ⟨flipEast u, (ps_IsQ_fl S (flipEast u)).mp (by rw [flipEast_flipEast]; exact hu)⟩
  have hTP' : ¬ ∃ u, IsTP (S.image flipEast) u := fun ⟨u, hu⟩ =>
    hTP ⟨flipEast u, (ps_IsTP_fl S (flipEast u)).mp (by rw [flipEast_flipEast]; exact hu)⟩
  have hBU' : ¬ ∃ u, IsBU (S.image flipEast) u := by
    rw [ps_BU_iff, ps_ax_fl, ps_Bsym_fl, ps_lam_fl, ps_rho_fl]
    rw [ps_BU_iff] at hBU
    exact fun ⟨h1, h2⟩ => hBU ⟨h1, Ne.symm h2⟩
  have hm' : IsBrk (S.image flipEast) (flipEast (c m)) := (ps_IsBrk_fl S _).mpr hm0
  have hmv := ps_move5 F hw hMk hQ hTP hBU hm0
  have hmv' := ps_move5 F hw' hMk' hQ' hTP' hBU' hm'
  have ht_true : tgt podRule F c m true = psT S (c m) 1 := by
    show podDest F S (c m) = _
    rw [podDest_of_some hmv]; dsimp only; rw [ite_eq_left rfl]; unfold psT
    by_cases hB : Bsym (ax S) (S.erase (c m))
    · rw [ite_eq_left hB, ite_eq_left hB, one_mul]
    · rw [ite_eq_right hB, ite_eq_right hB]; congr 1; unfold ax wd; ring
  have ht_false : tgt podRule F c m false = psT S (c m) (-1) := by
    show flipEast (podDest F (S.image flipEast) (flipEast (c m))) = _
    rw [podDest_of_some hmv']; dsimp only
    rw [ite_eq_left rfl, ← Finset.image_erase ps_fl_inj, ps_ax_fl, ps_Bsym_fl, ps_theta_fl,
      ps_ystar_fl, ps_xR_fl]
    unfold psT
    by_cases hB : Bsym (ax S) (S.erase (c m))
    · rw [ite_eq_left hB, ite_eq_left hB]
      apply P_ext
      · simp only [ps_fl0, pt_apply0]; ring
      · simp only [ps_fl1, pt_apply1]
    · rw [ite_eq_right hB, ite_eq_right hB]
      apply P_ext
      · simp only [ps_fl0, pt_apply0]; unfold ax wd; ring
      · simp only [ps_fl1, pt_apply1]
  have hoth : ∀ i, i ≠ m → ∀ b, tgt podRule F c i b = c i := by
    intro i hi b
    have hne : c i ≠ c m := fun h => hi (hc h)
    cases b
    · show flipEast (podDest F (S.image flipEast) (flipEast (c i))) = c i
      rw [podDest_of_some hmv']; dsimp only
      rw [ite_eq_right (fun h => hne (ps_fl_inj h)), flipEast_flipEast]
    · show podDest F S (c i) = c i
      rw [podDest_of_some hmv]; dsimp only
      rw [ite_eq_right hne]
  refine ⟨m, hoth, fun b => ?_⟩
  obtain ⟨e, he, hte⟩ : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ tgt podRule F c m b = psT S (c m) e := by
    cases b
    · exact ⟨-1, Or.inr rfl, ht_false⟩
    · exact ⟨1, Or.inl rfl, ht_true⟩
  rw [hte]
  obtain ⟨h1, h2, h3, h4⟩ := ps_core F hw hMk hTP hm0 he
  refine ⟨h1, ⟨ps_inj_update hc m h2, by rw [ps_img_update hc]; exact h3⟩,
    fun q hq hqm hqT => ?_⟩
  obtain ⟨g1, g2, g3⟩ := h4 q hq hqm hqT
  refine ⟨⟨ps_inj_update hc m g1, by rw [ps_img_update hc]; exact g2⟩, ?_, ?_⟩
  · show podDest F (Finset.univ.image (Function.update c m q)) (Function.update c m q m) = _
    rw [ps_img_update hc, Function.update_self, podDest_of_some g3]; dsimp only
    rw [ite_eq_left rfl]
  · intro i hi
    show podDest F (Finset.univ.image (Function.update c m q)) (Function.update c m q i) = _
    rw [ps_img_update hc, Function.update_of_ne hi, podDest_of_some g3]; dsimp only
    have hci : c i ∈ S.erase (c m) :=
      Finset.mem_erase.mpr ⟨fun h => hi (hc h), Finset.mem_image_of_mem c (Finset.mem_univ i)⟩
    rw [ite_eq_right (fun (h : c i = q) => g1 (h ▸ hci))]

end Pod

end MobilityMatters.Survey.PatternFormation.OneAxisAPF
