module

public import MobilityMatters.Survey.PatternFormation.OneAxisAPF.PondDesign
public import MobilityMatters.Survey.PatternFormation.OneAxisAPF.PodV
public import MobilityMatters.Survey.PatternFormation.OneAxisAPF.PodStart

@[expose] public section

/-!
# The horizontal batches of the serialised one-axis rule (class 0)

Hub task 6947: obligation 5 (`PhaseObl 0`) of the design in `PondDesign.lean` (hub task 6924).  The
rule and its invariant are **our own (repaired) program in the spirit of Algorithm Pond**
([Flocchini2008Arbitrary] §5.2, pp. 425-434), *not* the printed one.

**Proof.**  In class 0 the heights are distinct and in the ratios of the normal form `G = nf F`.
Every robot moves horizontally, so at *every* combination of stops the heights, the ranks, the top
robot `T`, the bottom robot `B` and the class are the same, and no two robots meet.  The places depend
on the heights, on the abscissa of `B` (which never moves, `ratX G 0 = 0`) and on the side of `T`.
* First batch (`T` alone): `T` goes to the side `σ` of `B` on which it already is, or to the side
  `kap` if it is straight above `B`.  So it is strictly on the side `σ` at every point of its leg but
  possibly the first, and the frame is the same.  `kap` is not `0`, because a good configuration with
  distinct heights is not on one vertical line; so the local East is never used and both East bits
  give the same target.
* Second batch (all others together): `T` and `B` stay, off a common vertical line; so the frame
  is the same at every combination of stops.
The joint batch, which the tests of hub task 6924 sampled only, is thus covered at all real stops.

| source | Lean name | status |
|---|---|---|
| own: the robot that decides `kap` exists and is unique at distinct heights | `exists_isKap`, `kap_of_isKap` | PROVED (hypotheses: distinct heights; for existence a robot off the axis) |
| own: the side is `1` or `-1` and changes sign with the East bit | `side_flip` | PROVED (hypotheses: distinct heights; the abscissa or some robot is off the axis) |
| own: heights in the ratios of the pattern survive horizontal moves | `IsMatch.congr` | PROVED (hypothesis: equal heights) |
| own: the target in class 0, for both East bits | `ptgt_matched` | PROVED (hypotheses: `IsMatch`, `n` points in the normal form, not all robots on the axis of `B`) |
| own: the top of the normal form is to the right of its bottom | `ratX_top_pos` | PROVED (hypotheses: `F.Nodup`, `IsNF F (nf F)`, at least 2 points) |
| own: obligation 5 of hub task 6924 | `phaseObl_zero` | PROVED (no hypothesis; `PhaseObl 0` itself assumes `F.Nodup`, `IsNF F (nf F)`, `3 ≤ n`, `Odd n`, `F.card = n`, `pondGood c`, class 0) |

The oddness of `n` is not used.  No survey row is booked by this file.

**Import closure**: 65 files (`PondDesign.lean` alone is 62; up to 66 allowed by the brief of hub
task 6947).
-/

namespace MobilityMatters.Survey.PatternFormation.OneAxisAPF

open Classical MobilityMatters.Plane

namespace PondDesign

open Pod

/-! ## The canonical side at distinct heights -/

/-- A robot on the axis is its own mirror image. -/
theorem mir_of_on_axis {a : ℝ} {v : P} (h : v 0 = a) : mir a v = v :=
  P_ext (by rw [ps_mir0, h]; ring) (ps_mir1 a v)

/-- At distinct heights, a robot off the axis `x = a` gives a robot that decides `kap`. -/
theorem exists_isKap {S : Finset P} (hd : ∀ p ∈ S, ∀ q ∈ S, p 1 = q 1 → p = q) {a : ℝ}
    (h : ∃ u ∈ S, u 0 ≠ a) : ∃ w, IsKap a S w := by
  obtain ⟨u, hu, hua⟩ := h
  obtain ⟨w, hw, hmax⟩ := (S.filter (fun p => p 0 ≠ a)).exists_max_image (fun p => p 1)
    ⟨u, Finset.mem_filter.mpr ⟨hu, hua⟩⟩
  obtain ⟨hwS, hwa⟩ := Finset.mem_filter.mp hw
  refine ⟨w, hwS, fun hm => hwa ?_, fun v hv hvm => ?_⟩
  · have e := congrArg (fun p : P => p 0) (hd _ hm _ hwS (ps_mir1 a w))
    simp only [ps_mir0] at e
    linarith
  · have hva : v 0 ≠ a := fun e => hvm (by rw [mir_of_on_axis e]; exact hv)
    rcases lt_or_eq_of_le (hmax v (Finset.mem_filter.mpr ⟨hv, hva⟩)) with hlt | he
    · exact Or.inl hlt
    · exact Or.inr ⟨he, by rw [hd v hv w hwS he]⟩

/-- The robot that decides `kap` is off the axis. -/
theorem IsKap.off_axis {a : ℝ} {S : Finset P} {w : P} (hw : IsKap a S w) : w 0 ≠ a :=
  fun e => hw.2.1 (by rw [mir_of_on_axis e]; exact hw.1)

/-- At distinct heights `kap` is the side of the robot that decides it. -/
theorem kap_of_isKap {S : Finset P} (hd : ∀ p ∈ S, ∀ q ∈ S, p 1 = q 1 → p = q) {a : ℝ} {w : P}
    (hw : IsKap a S w) : kap a S = if a < w 0 then 1 else -1 := by
  have hex : ∃ u, IsKap a S u := ⟨w, hw⟩
  have hc := choose_spec hex
  have e : choose hex = w := by
    refine hd _ hc.1 _ hw.1 ?_
    rcases hc.2.2 w hw.1 hw.2.1 with h1 | h1
    · rcases hw.2.2 _ hc.1 hc.2.1 with h2 | h2
      · exact absurd h1 (lt_asymm h2)
      · exact h2.1
    · exact h1.1.symm
  unfold kap
  rw [dite_eq_left hex, e]

/-- The deciding robot of the reflected configuration is the reflected one. -/
theorem isKap_flip (a : ℝ) (S : Finset P) (w : P) :
    IsKap (-a) (S.image flipEast) (flipEast w) ↔ IsKap a S w := by
  unfold IsKap
  simp only [forall_img, ps_mem_fl, ps_mir_fl, ps_fl0, ps_fl1, ps_absneg]

/-- The reflection keeps distinct heights. -/
theorem heights_flip {S : Finset P} (hd : ∀ p ∈ S, ∀ q ∈ S, p 1 = q 1 → p = q) :
    ∀ p ∈ S.image flipEast, ∀ q ∈ S.image flipEast, p 1 = q 1 → p = q := by
  intro p hp q hq e
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hq
  rw [ps_fl1, ps_fl1] at e
  rw [hd x hx y hy e]

/-- At distinct heights the side is `1` or `-1` and changes its sign under the reflection, unless the
abscissa and all robots are on the axis. -/
theorem side_flip {S : Finset P} (hd : ∀ p ∈ S, ∀ q ∈ S, p 1 = q 1 → p = q) {a x : ℝ}
    (h : x ≠ a ∨ ∃ u ∈ S, u 0 ≠ a) : (side a S x = 1 ∨ side a S x = -1) ∧
      side (-a) (S.image flipEast) (-x) = -side a S x := by
  rcases lt_trichotomy x a with hx | rfl | hx
  · have h1 : ¬ a < x := not_lt.mpr hx.le
    have h2 : -a < -x := neg_lt_neg hx
    unfold side
    rw [ite_eq_right h1, ite_eq_left hx, ite_eq_left h2]
    norm_num
  · obtain ⟨w, hw⟩ := exists_isKap hd (h.resolve_left (fun h => h rfl))
    have k1 := kap_of_isKap hd hw
    have k2 := kap_of_isKap (heights_flip hd) ((isKap_flip x S w).mpr hw)
    rw [ps_fl0] at k2
    unfold side
    rw [ite_eq_right (lt_irrefl _), ite_eq_right (lt_irrefl _), ite_eq_right (lt_irrefl _), ite_eq_right (lt_irrefl _),
      k1, k2]
    rcases lt_or_gt_of_ne hw.off_axis with hlt | hlt
    · have h1 : ¬ x < w 0 := not_lt.mpr hlt.le
      have h2 : -x < -w 0 := neg_lt_neg hlt
      rw [ite_eq_right h1, ite_eq_left h2]
      norm_num
    · have h2 : ¬ -x < -w 0 := not_lt.mpr (neg_lt_neg hlt).le
      rw [ite_eq_left hlt, ite_eq_right h2]
      norm_num
  · have h1 : ¬ -a < -x := not_lt.mpr (neg_lt_neg hx).le
    have h2 : -x < -a := neg_lt_neg hx
    unfold side
    rw [ite_eq_left hx, ite_eq_right h1, ite_eq_left h2]
    norm_num

/-- A point on the side `σ` of the axis has side `σ`. -/
theorem side_of_pos {a x σ : ℝ} (S : Finset P) (hσ : σ = 1 ∨ σ = -1) (h : 0 < σ * (x - a)) :
    side a S x = σ := by
  unfold side
  rcases hσ with rfl | rfl
  · rw [ite_eq_left (by linarith)]
  · have h1 : x < a := by linarith
    rw [ite_eq_right (not_lt.mpr h1.le), ite_eq_left h1]

/-- A point is never strictly on the side opposite to its side. -/
theorem side_mul_nonneg (a x : ℝ) (S : Finset P) : 0 ≤ side a S x * (x - a) := by
  rcases lt_trichotomy x a with hx | rfl | hx
  · unfold side; rw [ite_eq_right (not_lt.mpr hx.le), ite_eq_left hx]; linarith
  · rw [sub_self, mul_zero]
  · unfold side; rw [ite_eq_left hx]; linarith

/-! ## Good configurations with distinct heights -/

/-- A good configuration is not on one vertical line. -/
theorem exists_off_of_good {n : ℕ} {c : Fin n → P} (hG : pondGood c) (a : ℝ) :
    ∃ i, c i 0 ≠ a := by
  by_contra hall
  push Not at hall
  apply hG.2
  have hS : ∀ p ∈ Finset.univ.image c, p 0 = a := by
    intro p hp
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
    exact hall i
  unfold kap
  refine dite_eq_right ?_
  rintro ⟨u, hu⟩
  have hne : (Finset.univ.image c).Nonempty := ⟨u, hu.1⟩
  obtain ⟨p, hp, hpe⟩ := exists_lo hne 0
  obtain ⟨q, hq, hqe⟩ := exists_hi hne 0
  have e1 : xL (Finset.univ.image c) = a := by rw [← hS p hp]; exact hpe.symm
  have e2 : xR (Finset.univ.image c) = a := by rw [← hS q hq]; exact hqe.symm
  refine hu.off_axis ?_
  rw [hS u hu.1]
  unfold ax
  rw [e1, e2]
  ring

/-- Distinct heights and two different abscissae make a configuration good. -/
theorem good_of_ne {n : ℕ} {c : Fin n → P} (hy : ∀ i j, c i 1 = c j 1 → i = j) {i j : Fin n}
    (hij : c i 0 ≠ c j 0) : pondGood c := by
  refine ⟨fun i j e => hy i j (by rw [e]), ?_⟩
  have hd : ∀ p ∈ Finset.univ.image c, ∀ q ∈ Finset.univ.image c, p 1 = q 1 → p = q := by
    intro p hp q hq e
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hq
    rw [hy k l e]
  have hex : ∃ u ∈ Finset.univ.image c, u 0 ≠ ax (Finset.univ.image c) := by
    by_cases h : c i 0 = ax (Finset.univ.image c)
    · exact ⟨c j, Finset.mem_image_of_mem c (Finset.mem_univ j), fun e => hij (h.trans e.symm)⟩
    · exact ⟨c i, Finset.mem_image_of_mem c (Finset.mem_univ i), h⟩
  obtain ⟨w, hw⟩ := exists_isKap hd hex
  rw [kap_of_isKap hd hw]
  split_ifs <;> norm_num

/-! ## Configurations of class 0 -/

/-- `c` is of class 0 for the pattern `G`, with top robot `t` and bottom robot `b`. -/
structure IsMatch (G : Multiset P) {n : ℕ} (c : Fin n → P) (t b : Fin n) : Prop where
  /-- The heights are pairwise distinct. -/
  hy : ∀ i j, c i 1 = c j 1 → i = j
  /-- `t` is the only top robot. -/
  top : ∀ i, i ≠ t → c i 1 < c t 1
  /-- `b` is the only bottom robot. -/
  bot : ∀ i, i ≠ b → c b 1 < c i 1
  /-- The heights are in the ratios of the pattern. -/
  matched : Matched G (Finset.univ.image c)

namespace IsMatch

variable {G : Multiset P} {n : ℕ} {c c' : Fin n → P} {t b : Fin n}

/-- The robots of a class 0 configuration have distinct positions. -/
theorem inj (h : IsMatch G c t b) : Function.Injective c := fun i j e => h.hy i j (by rw [e])

/-- The top robot, as a point. -/
theorem isTopU (h : IsMatch G c t b) : IsTopU (Finset.univ.image c) (c t) := by
  refine ⟨Finset.mem_image_of_mem c (Finset.mem_univ t), fun v hv hne => ?_⟩
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv
  exact h.top i fun e => hne (by rw [e])

/-- The bottom robot, as a point. -/
theorem isBotU (h : IsMatch G c t b) : IsBotU (Finset.univ.image c) (c b) := by
  refine ⟨Finset.mem_image_of_mem c (Finset.mem_univ b), fun v hv hne => ?_⟩
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv
  exact h.bot i fun e => hne (by rw [e])

/-- The top ordinate. -/
theorem yT_eq_top (h : IsMatch G c t b) : yT (Finset.univ.image c) = c t 1 := by
  refine yT_eq h.isTopU.1 fun q hq => ?_
  by_cases e : q = c t
  · rw [e]
  · exact (h.isTopU.2 q hq e).le

/-- The bottom ordinate. -/
theorem yB_eq_bot (h : IsMatch G c t b) : yB (Finset.univ.image c) = c b 1 := by
  refine yB_eq h.isBotU.1 fun q hq => ?_
  by_cases e : q = c b
  · rw [e]
  · exact (h.isBotU.2 q hq e).le

/-- The ranks read the heights only. -/
theorem rk_congr (h : IsMatch G c t b) (he : ∀ i, c' i 1 = c i 1) (i : Fin n) :
    rk (Finset.univ.image c') (c' i) = rk (Finset.univ.image c) (c i) := by
  have hi' : Function.Injective c' := fun i j e => h.hy i j (by rw [← he, ← he, e])
  rw [rk_c hi', rk_c h.inj]
  simp only [he]

/-- Horizontal moves keep the class 0, the top robot and the bottom robot. -/
theorem congr (h : IsMatch G c t b) (he : ∀ i, c' i 1 = c i 1) : IsMatch G c' t b := by
  have hy' : ∀ i j, c' i 1 = c' j 1 → i = j := fun i j e => h.hy i j (by rw [← he, ← he, e])
  have htop : ∀ i, i ≠ t → c' i 1 < c' t 1 := fun i hi => by rw [he, he]; exact h.top i hi
  have hbot : ∀ i, i ≠ b → c' b 1 < c' i 1 := fun i hi => by rw [he, he]; exact h.bot i hi
  refine ⟨hy', htop, hbot, ?_, ?_⟩
  · intro p hp q hq e
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hq
    rw [hy' k l e]
  · intro p hp
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
    have hT : yT (Finset.univ.image c') = c' t 1 := by
      refine yT_eq (Finset.mem_image_of_mem c' (Finset.mem_univ t)) fun q hq => ?_
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hq
      by_cases e : j = t
      · rw [e]
      · exact (htop j e).le
    have hB : yB (Finset.univ.image c') = c' b 1 := by
      refine yB_eq (Finset.mem_image_of_mem c' (Finset.mem_univ b)) fun q hq => ?_
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hq
      by_cases e : j = b
      · rw [e]
      · exact (hbot j e).le
    have hm := h.matched.2 (c i) (Finset.mem_image_of_mem c (Finset.mem_univ i))
    unfold tH at hm ⊢
    rw [h.yT_eq_top, h.yB_eq_bot] at hm
    rw [hT, hB, he, he, he, h.rk_congr he]
    exact hm

/-- The top robot has rank `n - 1`. -/
theorem rk_top (h : IsMatch G c t b) : rk (Finset.univ.image c) (c t) = n - 1 := by
  have e : Finset.univ.filter (fun j => c j 1 < c t 1) = Finset.univ.erase t := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    exact ⟨fun hj e => by rw [e] at hj; exact lt_irrefl _ hj, h.top j⟩
  rw [rk_c h.inj, e, Finset.card_erase_of_mem (Finset.mem_univ t), Finset.card_fin]

/-- The bottom robot has rank `0`. -/
theorem rk_bot (h : IsMatch G c t b) : rk (Finset.univ.image c) (c b) = 0 := by
  rw [rk_c h.inj, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j _
  by_cases e : j = b
  · rw [e]; exact lt_irrefl _
  · exact lt_asymm (h.bot j e)

end IsMatch

/-- Every configuration of distinct positions in class 0 has a top and a bottom robot. -/
theorem exists_isMatch {G : Multiset P} {n : ℕ} (hn : 0 < n) {c : Fin n → P}
    (hc : Function.Injective c) (hm : Matched G (Finset.univ.image c)) :
    ∃ t b, IsMatch G c t b := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hy : ∀ i j, c i 1 = c j 1 → i = j := fun i j e =>
    hc (hm.1 _ (Finset.mem_image_of_mem c (Finset.mem_univ i)) _
      (Finset.mem_image_of_mem c (Finset.mem_univ j)) e)
  obtain ⟨t, ht⟩ := Finite.exists_max (fun i => c i 1)
  obtain ⟨b, hb⟩ := Finite.exists_min (fun i => c i 1)
  exact ⟨t, b, hy, fun i hi => lt_of_le_of_ne (ht i) fun e => hi (hy _ _ e),
    fun i hi => lt_of_le_of_ne (hb i) fun e => hi (hy _ _ e).symm, hm⟩

/-! ## The targets in class 0 -/

/-- The target for the East bit `true`: the top robot first, then all the others. -/
theorem ptgt_matched_true {F : Multiset P} {n : ℕ} {c : Fin n → P} {t b : Fin n}
    (h : IsMatch (nf F) c t b) (hn : (nf F).card = n) (i : Fin n) :
    ptgt F c i true =
      if c t 0 ≠ xPlace (nf F) (Finset.univ.image c) (c t) (c b) (n - 1) then
        if i = t then pt (xPlace (nf F) (Finset.univ.image c) (c t) (c b) (n - 1)) (c t 1) else c i
      else pt (xPlace (nf F) (Finset.univ.image c) (c t) (c b)
        (rk (Finset.univ.image c) (c i))) (c i 1) := by
  have hex : (∃ T, IsTopU (Finset.univ.image c) T) ∧ ∃ B, IsBotU (Finset.univ.image c) B :=
    ⟨⟨_, h.isTopU⟩, ⟨_, h.isBotU⟩⟩
  have e1 : choose hex.1 = c t := by
    by_contra hne
    exact lt_asymm (h.isTopU.2 _ (choose_spec hex.1).1 hne)
      ((choose_spec hex.1).2 _ h.isTopU.1 (Ne.symm hne))
  have e2 : choose hex.2 = c b := by
    by_contra hne
    exact lt_asymm (h.isBotU.2 _ (choose_spec hex.2).1 hne)
      ((choose_spec hex.2).2 _ h.isBotU.1 (Ne.symm hne))
  show destNF (nf F) (Finset.univ.image c) (c i) = _
  unfold destNF
  rw [ite_eq_left h.matched, dite_eq_left hex, e1, e2]
  unfold matchDest
  rw [hn]
  simp only [h.inj.eq_iff]

/-- The reflection of the point `(-x, y)` is `(x, y)`. -/
theorem flipEast_pt_neg (x y : ℝ) : flipEast (pt (-x) y) = pt x y :=
  P_ext (by rw [ps_fl0]; simp [pt]) (by rw [ps_fl1]; simp [pt])

/-- The place is reflected with the configuration. -/
theorem xPlace_flip (G : Multiset P) {S : Finset P} {T B : P}
    (hs : side (-(B 0)) (S.image flipEast) (-(T 0)) = -side (B 0) S (T 0)) (k : ℕ) :
    xPlace G (S.image flipEast) (flipEast T) (flipEast B) k = -xPlace G S T B k := by
  unfold xPlace
  rw [ps_fl0, ps_fl0, ps_fl1, ps_fl1, hs]
  ring

/-- **The target in class 0** for both East bits, if not all robots are straight above the bottom
robot. -/
theorem ptgt_matched {F : Multiset P} {n : ℕ} {c : Fin n → P} {t b : Fin n}
    (h : IsMatch (nf F) c t b) (hn : (nf F).card = n) (hne : ∃ j, c j 0 ≠ c b 0) (i : Fin n)
    (e : Bool) : ptgt F c i e =
      if c t 0 ≠ xPlace (nf F) (Finset.univ.image c) (c t) (c b) (n - 1) then
        if i = t then pt (xPlace (nf F) (Finset.univ.image c) (c t) (c b) (n - 1)) (c t 1) else c i
      else pt (xPlace (nf F) (Finset.univ.image c) (c t) (c b)
        (rk (Finset.univ.image c) (c i))) (c i 1) := by
  cases e with
  | true => exact ptgt_matched_true h hn i
  | false =>
    obtain ⟨j, hj⟩ := hne
    have hs := (side_flip (x := c t 0) h.matched.1
      (Or.inr ⟨c j, Finset.mem_image_of_mem c (Finset.mem_univ j), hj⟩)).2
    have hh : ∀ i, (fun i => flipEast (c i)) i 1 = c i 1 := fun i => ps_fl1 _
    have key := ptgt_matched_true (h.congr hh) hn i
    have hr := h.rk_congr hh i
    have himg : Finset.univ.image (fun i => flipEast (c i)) =
        (Finset.univ.image c).image flipEast := by rw [Finset.image_image]; rfl
    have e0 : ptgt F c i false = flipEast (ptgt F (fun i => flipEast (c i)) i true) := by
      show flipEast (pondDest F ((Finset.univ.image c).image flipEast) (flipEast (c i))) =
        flipEast (pondDest F (Finset.univ.image (fun i => flipEast (c i))) (flipEast (c i)))
      rw [himg]
    rw [e0, key, hr, himg]
    simp only [xPlace_flip (nf F) hs, ps_fl0, ps_fl1, ne_eq, neg_inj]
    split_ifs
    · exact flipEast_pt_neg _ _
    · exact flipEast_pt_neg _ _
    · exact flipEast_flipEast _

/-- The place of a rank depends on the heights, the bottom robot and the side of the top robot. -/
theorem xPlace_congr (G : Multiset P) {S S' : Finset P} {T T' B B' : P} (hT : T' 1 = T 1)
    (hB : B' = B) (hs : side (B 0) S' (T' 0) = side (B 0) S (T 0)) (k : ℕ) :
    xPlace G S' T' B' k = xPlace G S T B k := by
  subst hB
  unfold xPlace
  rw [hs, hT]

/-- The place of rank `0` is that of the bottom robot. -/
theorem xPlace_zero (G : Multiset P) (S : Finset P) (T B : P) : xPlace G S T B 0 = B 0 := by
  unfold xPlace ratX
  rw [sub_self, zero_div, mul_zero, zero_mul, add_zero]

/-! ## The normal form -/

/-- The normal form has as many points as the pattern. -/
theorem card_of_isNF {F G : Multiset P} (h : IsNF F G) : G.card = F.card := by
  obtain ⟨⟨ρ, -, rfl⟩, -⟩ := h
  exact Multiset.card_map _ _

/-- With pairwise distinct ordinates and no repeated point the ordinates increase with the rank. -/
theorem fy_strict_of_heights {G : Multiset P} (hnd : G.Nodup)
    (hd : ∀ p ∈ G, ∀ q ∈ G, p 1 = q 1 → p = q) {i j : ℕ} (hij : i < j) (hj : j < G.card) :
    fy G i < fy G j := by
  have hv : VerticalPattern (G.map (fun p => Pod.pt 0 (p 1))) := by
    intro x hx y hy
    obtain ⟨p, -, rfl⟩ := Multiset.mem_map.mp hx
    obtain ⟨q, -, rfl⟩ := Multiset.mem_map.mp hy
    rw [pt_apply0, pt_apply0]
  have hnd' : (G.map (fun p => Pod.pt 0 (p 1))).Nodup := by
    refine hnd.map_on fun p hp q hq e => hd p hp q hq ?_
    have e1 := congrArg (fun x : P => x 1) e
    simpa only [pt_apply1] using e1
  have hf : ∀ k, fy (G.map (fun p => Pod.pt 0 (p 1))) k = fy G k := by
    intro k
    unfold fy
    rw [Multiset.map_map]
    simp only [Function.comp_def, pt_apply1]
  have := fy_strict hnd' hv hij (by rw [Multiset.card_map]; exact hj)
  rwa [hf, hf] at this

/-- In the normal form the top point is to the right of the bottom point. -/
theorem ratX_top_pos {F : Multiset P} (hnd : F.Nodup) (hF : IsNF F (nf F)) (h2 : 2 ≤ F.card) :
    0 < ratX (nf F) ((nf F).card - 1) := by
  have hcard := card_of_isNF hF
  obtain ⟨⟨ρ, ⟨r, hr, hρ⟩, hG⟩, hd, hab⟩ := hF
  have hinj : Function.Injective ρ := by
    intro x y e
    have h1 := hρ x y
    rw [e, dist_self] at h1
    exact dist_eq_zero.mp ((mul_eq_zero.mp h1.symm).resolve_left hr.ne')
  have hndG : (nf F).Nodup := by rw [hG]; exact hnd.map hinj
  unfold ratX
  exact div_pos (sub_pos.mpr hab)
    (sub_pos.mpr (fy_strict_of_heights hndG hd (by omega) (by omega)))

/-! ## The two batches -/

/-- In class 0 the measure is at least `1` if somebody moves and `2` if the top robot moves; it is
at most `1` if the top robot stays. -/
theorem measure_matched {F : Multiset P} {n : ℕ} {c : Fin n → P} {t b : Fin n}
    (h : IsMatch (nf F) c t b) :
    ((∀ i, ptgt F c i true = c i) → pondMeasure F c = 0) ∧
    (ptgt F c t true = c t → pondMeasure F c ≤ 1) ∧
    ((∃ i, ptgt F c i true ≠ c i) → 1 ≤ pondMeasure F c) ∧
    (ptgt F c t true ≠ c t → pondMeasure F c = 2) := by
  have hk : pondKind (nf F) (Finset.univ.image c) = 0 := by
    unfold pondKind; rw [ite_eq_left h.matched]
  unfold pondMeasure
  rw [ite_eq_left hk]
  refine ⟨fun h0 => ite_eq_left h0, fun ht => ?_, fun hm => ?_, fun ht => ?_⟩
  · have hno : ¬ ∃ i, IsTopU (Finset.univ.image c) (c i) ∧ ptgt F c i true ≠ c i := by
      rintro ⟨i, hi, hmv⟩
      have : i = t := by
        by_contra hne
        exact lt_asymm (h.top i hne) (hi.2 _ h.isTopU.1 fun e => hne (h.inj e).symm)
      exact hmv (this ▸ ht)
    rw [ite_eq_right hno]
    split_ifs <;> omega
  · obtain ⟨i, hi⟩ := hm
    rw [ite_eq_right fun h0 => hi (h0 i)]
    split_ifs <;> omega
  · rw [ite_eq_right fun h0 => ht (h0 t), ite_eq_left ⟨t, h.isTopU, ht⟩]

/-- **Obligation 5 of the design (hub task 6924)**: the horizontal batches of class 0 keep their
targets at every combination of stops and for both East bits, and end in a good configuration of
smaller measure. -/
theorem phaseObl_zero : PhaseObl 0 := by
  intro F n hnd hF h3 _ hcard c hG hk
  have hm : Matched (nf F) (Finset.univ.image c) := by
    by_contra hno
    unfold pondKind at hk
    rw [ite_eq_right hno] at hk
    split_ifs at hk
  obtain ⟨t, b, h⟩ := exists_isMatch (by omega) hG.1 hm
  have hn : (nf F).card = n := (card_of_isNF hF).trans hcard
  have hrat : 0 < ratX (nf F) (n - 1) := by
    have := ratX_top_pos hnd hF (by omega)
    rwa [hn] at this
  have htb : b ≠ t := by
    intro e
    have h0 := h.rk_top
    rw [← e, h.rk_bot] at h0
    omega
  have hH : 0 < c t 1 - c b 1 := sub_pos.mpr (h.top b htb)
  have hoff := exists_off_of_good hG (c b 0)
  have T := ptgt_matched h hn hoff
  obtain ⟨j, hj⟩ := hoff
  have hσ := (side_flip (x := c t 0) h.matched.1
    (Or.inr ⟨c j, Finset.mem_image_of_mem c (Finset.mem_univ j), hj⟩)).1
  have hσn := side_mul_nonneg (c b 0) (c t 0) (Finset.univ.image c)
  have hq : xPlace (nf F) (Finset.univ.image c) (c t) (c b) (n - 1) = c b 0 +
      side (c b 0) (Finset.univ.image c) (c t 0) * (ratX (nf F) (n - 1) * (c t 1 - c b 1)) := by
    unfold xPlace; ring
  have hδ := mul_pos hrat hH
  have hz := xPlace_zero (nf F) (Finset.univ.image c) (c t) (c b)
  have hpl := fun (S' : Finset P) (T' B' : P) (h1 : T' 1 = c t 1) (h2 : B' = c b)
    (h3 : side (c b 0) S' (T' 0) = side (c b 0) (Finset.univ.image c) (c t 0)) =>
    xPlace_congr (nf F) h1 h2 h3
  -- the target heights
  have hdy : ∀ i, ptgt F c i true 1 = c i 1 := by
    intro i
    rw [T i true]
    split_ifs with h1 h2
    · rw [h2]; simp [pt]
    · rfl
    · simp [pt]
  have hseg : ∀ c', PInter F c c' → ∀ i, c' i 1 = c i 1 := by
    intro c' hI i
    obtain ⟨r, s, -, -, hrs, e⟩ := hI.1 i
    have e1 : r * c i 1 + s * ptgt F c i true 1 = c' i 1 := by rw [← e]; simp
    rw [← e1, hdy, ← add_mul, hrs, one_mul]
  generalize side (c b 0) (Finset.univ.image c) (c t 0) = σ at hσ hσn hq hpl
  generalize xPlace (nf F) (Finset.univ.image c) (c t) (c b) = X at T hq hz hpl
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hqb : 0 < σ * (X (n - 1) - c b 0) := by
    have : σ * (X (n - 1) - c b 0) = σ * σ * (ratX (nf F) (n - 1) * (c t 1 - c b 1)) := by
      rw [hq]; ring
    rw [this, hσσ, one_mul]; exact hδ
  have hqne : X (n - 1) ≠ c b 0 := by
    intro e; rw [e, sub_self, mul_zero] at hqb; exact lt_irrefl _ hqb
  -- the targets at a configuration with the same heights, bottom robot and side
  have key : ∀ c' : Fin n → P, (∀ i, c' i 1 = c i 1) → c' b = c b →
      0 < σ * (c' t 0 - c b 0) → ∀ i e, ptgt F c' i e =
        if c' t 0 ≠ X (n - 1) then if i = t then pt (X (n - 1)) (c t 1) else c' i
        else pt (X (rk (Finset.univ.image c) (c i))) (c i 1) := by
    intro c' he hb hs i e
    have hside := side_of_pos (Finset.univ.image c') hσ hs
    have hne : c' t 0 ≠ c' b 0 := by
      rw [hb]; intro e0; rw [e0, sub_self, mul_zero] at hs; exact lt_irrefl _ hs
    rw [ptgt_matched (h.congr he) hn ⟨t, hne⟩ i e, h.rk_congr he, he, he]
    simp only [hpl (Finset.univ.image c') (c' t) (c' b) (he t) hb hside]
  by_cases hT : c t 0 = X (n - 1)
  · -- second batch: all robots but the top one
    have D : ∀ i e, ptgt F c i e = pt (X (rk (Finset.univ.image c) (c i))) (c i 1) :=
      fun i e => by rw [T i e, ite_eq_right (not_not.mpr hT)]
    have hDb : ptgt F c b true = c b := by
      rw [D, h.rk_bot, hz]; exact P_ext (by simp [pt]) (by simp [pt])
    have hDt : ptgt F c t true = c t := by
      rw [D, h.rk_top, ← hT]; exact P_ext (by simp [pt]) (by simp [pt])
    have hfix : ∀ c' : Fin n → P, (∀ i, c' i 1 = c i 1) → c' b = c b → c' t = c t →
        ∀ i e, ptgt F c' i e = ptgt F c i true := by
      intro c' he hb ht i e
      rw [key c' he hb (by rw [ht, hT]; exact hqb), ht, ite_eq_right (not_not.mpr hT), D]
    refine ⟨fun c' hI i e => ?_, fun hmv => ?_⟩
    · have hst : ∀ k, ptgt F c k true = c k → c' k = c k := by
        intro k hk'
        have := hI.1 k
        rw [hk', segment_same] at this
        exact this
      exact hfix c' (hseg c' hI) (hst b hDb) (hst t hDt) i e
    · have hd := hfix (fun i => ptgt F c i true) hdy hDb hDt
      have hM := h.congr (c' := fun i => ptgt F c i true) hdy
      refine ⟨good_of_ne hM.hy (i := t) (j := b) ?_, ?_⟩
      · show ptgt F c t true 0 ≠ ptgt F c b true 0
        rw [hDt, hDb, hT]; exact hqne
      · rw [(measure_matched hM).1 fun i => hd i true]
        exact (measure_matched h).2.2.1 hmv
  · -- first batch: the top robot
    have D : ∀ i e, ptgt F c i e = if i = t then pt (X (n - 1)) (c t 1) else c i :=
      fun i e => by rw [T i e, ite_eq_left hT]
    have hDt : ptgt F c t true = pt (X (n - 1)) (c t 1) := by rw [D, ite_eq_left rfl]
    have hDo : ∀ i, i ≠ t → ptgt F c i true = c i := fun i hi => by rw [D, ite_eq_right hi]
    have hDt0 : ptgt F c t true 0 = X (n - 1) := by rw [hDt]; simp [pt]
    refine ⟨fun c' hI i e => ?_, fun _ => ?_⟩
    · have hst : ∀ k, k ≠ t → c' k = c k := by
        intro k hk'
        have := hI.1 k
        rw [hDo k hk', segment_same] at this
        exact this
      by_cases hcc : c' t = c t
      · have : c' = c := funext fun k => by
          by_cases hk' : k = t
          · rw [hk', hcc]
          · exact hst k hk'
        rw [this, D, D]
      · obtain ⟨r, s, hr, hs, hrs, e⟩ := hI.1 t
        have e0 : c' t 0 = r * c t 0 + s * ptgt F c t true 0 := by rw [← e]; simp
        have he := hseg c' hI
        have hs0 : 0 < s := by
          refine lt_of_le_of_ne hs fun hs0 => hcc (P_ext ?_ (he t))
          have hr1 : r = 1 := by linarith
          rw [e0, ← hs0, hr1]; ring
        have hpos : 0 < σ * (c' t 0 - c b 0) := by
          have : σ * (c' t 0 - c b 0) =
              r * (σ * (c t 0 - c b 0)) + s * (σ * (X (n - 1) - c b 0)) := by
            rw [e0, hDt0]; linear_combination (σ * c b 0) * hrs
          rw [this]
          exact add_pos_of_nonneg_of_pos (mul_nonneg hr hσn) (mul_pos hs0 hqb)
        have hnq : c' t 0 ≠ X (n - 1) := by
          intro e1
          obtain ⟨k, hk'⟩ := hI.2
          by_cases hkt : k = t
          · subst hkt
            exact hk' (P_ext (by rw [e1, hDt0]) (by rw [he, hdy]))
          · exact hk' (by rw [hst k hkt, hDo k hkt])
        rw [key c' he (hst b htb) hpos, ite_eq_left hnq, D]
        by_cases hi : i = t
        · rw [ite_eq_left hi, ite_eq_left hi]
        · rw [ite_eq_right hi, ite_eq_right hi, hst i hi]
    · have hM := h.congr (c' := fun i => ptgt F c i true) hdy
      refine ⟨good_of_ne hM.hy (i := t) (j := b) ?_, ?_⟩
      · show ptgt F c t true 0 ≠ ptgt F c b true 0
        rw [hDt0, hDo b htb]; exact hqne
      · have h2 : pondMeasure F c = 2 := (measure_matched h).2.2.2 fun e => hT (by
          rw [← hDt0, e])
        have h1 : pondMeasure F (fun i => ptgt F c i true) ≤ 1 := by
          refine (measure_matched hM).2.1 ?_
          rw [key _ hdy (hDo b htb) (by rw [hDt0]; exact hqb), ite_eq_right (not_not.mpr hDt0),
            h.rk_top]
          exact hDt.symm
        omega

end PondDesign

end MobilityMatters.Survey.PatternFormation.OneAxisAPF
