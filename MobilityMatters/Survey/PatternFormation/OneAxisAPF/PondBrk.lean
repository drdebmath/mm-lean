module

public import MobilityMatters.Survey.PatternFormation.OneAxisAPF.PondMatched

@[expose] public section

/-!
# The serialised one-axis rule, class 4: the breaking robot (`PhaseObl 4`)

Hub task 6951, obligation 9 of the design in `PondDesign.lean` (hub task 6924).  The rule is **our own
(repaired) program in the spirit of Algorithm Pond** ([Flocchini2008Arbitrary] §5.2, pp. 425-434),
*not* the printed one.  No survey row is booked here.

**Argument.**  In class 4 the topmost robot `m` on the middle axis `x = a` moves; let `X` be the other
robots and `σ` the canonical side (`kap`, not `0` in a good configuration).

* *The top row of `X` is mirror-symmetric off the axis* (`Bsym a X`).  The target is `qPt`, at distance
  `theta` from the axis.  At every interior point of the leg the middle axis is unchanged and the
  mover is closer to it than `theta`: it is the leaving robot (`IsQ`, class 2), with the same target.
* *Otherwise* `m` is the only top robot (`brk_above`), and the target is the corner `upPt`.  At every
  interior point `q` the mover is the only top robot and is off the new middle axis on the side `σ`,
  so it is the robot of class 3 (`IsUp`) with the same target, unless a smaller class applies.  Class 1
  needs a point of the anchored region, which contains no point of the leg but its end.  Class 0 needs
  the mover at the height `yUp` (`brk_unmatched`); it has this height before the end only on a
  horizontal leg, and then the start was already in class 0.  Class 2 would need the mover closer to the
  new middle axis than half of an extreme robot (`brk_not_isQ`).

At the end of both legs the mover is the only top robot and is off the middle axis: the configuration is
good and not in class 4, and the measure falls below `n + 6`.  For the East bit `false` the same
descriptions are applied to the flipped set.

| Source | Lean name | Status |
| --- | --- | --- |
| own program: outside the symmetric case the breaking robot is the only top robot | `brk_above` | PROVED (helper; hypotheses `IsBrk S m`, no `IsUp`, not `Bsym`) |
| own program: only the height `yUp` completes the heights of the others | `brk_unmatched` | PROVED (helper; hypotheses `G.Nodup`, distinct ordinates in `G`, `3 ≤ G.card`, `X.card + 1 = G.card`, start not matched) |
| own program: mover and target at the start and on the legs | `brk_dest_on`, `brk_dest_off`, `brk_dest_sym`, `brk_dest_leaving` | PROVED (helpers) |
| own program: the leg to `qPt` | `brk_leg_q` | PROVED (helper) |
| own program: the leg to `upPt` | `brk_leg_up` | PROVED (helper) |
| own program, in the spirit of [Flocchini2008Arbitrary] §5.2, pp. 425-434: `Cert.keep` and `Cert.next` in class 4 | `phaseObl_four : PhaseObl 4` | PROVED (own rule, not the printed algorithm) |

**Hypotheses.**  Those inside `PhaseObl 4`: `F.Nodup`, `IsNF F (nf F)`, `3 ≤ n`, `Odd n`, `F.card = n`,
`pondGood c` and `pondKind (nf F) (image of c) = 4`.  There is no other hypothesis; `Odd n` is not used.

**Import closure**: over the general budget of 60, because `PondDesign.lean` alone counts 62; the brief of
task 6951 allows up to 66.  `PondMatched.lean` is imported for its reflection lemmas and the strict
order of the ordinates of a normal form.  `PondLeaving.lean` would exceed 66, so its exclusion of the
classes 0 and 1 near a symmetric top row is proved again here for the start on the axis (`brk_low`,
private).
-/

namespace MobilityMatters.Survey.PatternFormation.OneAxisAPF

open Classical MobilityMatters.Plane

namespace PondDesign

open Pod

/-! ## Extreme coordinates after adding a robot -/

private theorem brk_pt0 (x y : ℝ) : pt x y 0 = x := Pod.pt_apply0 x y

private theorem brk_pt1 (x y : ℝ) : pt x y 1 = y := Pod.pt_apply1 x y

private theorem brk_fl_pt (x y : ℝ) : flipEast (pt x y) = pt (-x) y :=
  P_ext (by rw [ps_fl0, brk_pt0, brk_pt0]) (by rw [ps_fl1, brk_pt1, brk_pt1])

private theorem brk_hi_insert {X : Finset P} (hX : X.Nonempty) (q : P) (i : Fin 2) :
    hi i (insert q X) = max (q i) (hi i X) := by
  obtain ⟨p, hp, e⟩ := exists_hi hX i
  apply ps_hi_eq
  · rcases le_total (q i) (hi i X) with h | h
    · exact ⟨p, Finset.mem_insert_of_mem hp, by rw [max_eq_right h, e]⟩
    · exact ⟨q, Finset.mem_insert_self _ _, by rw [max_eq_left h]⟩
  · intro v hv
    rcases Finset.mem_insert.mp hv with hv | hv
    · rw [hv]; exact le_max_left _ _
    · exact (le_hi hv i).trans (le_max_right _ _)

private theorem brk_lo_insert {X : Finset P} (hX : X.Nonempty) (q : P) (i : Fin 2) :
    lo i (insert q X) = min (q i) (lo i X) := by
  obtain ⟨p, hp, e⟩ := exists_lo hX i
  apply ps_lo_eq
  · rcases le_total (q i) (lo i X) with h | h
    · exact ⟨q, Finset.mem_insert_self _ _, by rw [min_eq_left h]⟩
    · exact ⟨p, Finset.mem_insert_of_mem hp, by rw [min_eq_right h, e]⟩
  · intro v hv
    rcases Finset.mem_insert.mp hv with hv | hv
    · rw [hv]; exact min_le_left _ _
    · exact (min_le_right _ _).trans (lo_le hv i)

private theorem brk_ax_insert {X : Finset P} (hX : X.Nonempty) (q : P) :
    ax (insert q X) = (min (q 0) (xL X) + max (q 0) (xR X)) / 2 := by
  have h1 : xL (insert q X) = min (q 0) (xL X) := brk_lo_insert hX q 0
  have h2 : xR (insert q X) = max (q 0) (xR X) := brk_hi_insert hX q 0
  unfold ax
  rw [h1, h2]

private theorem brk_xL_le_xR {X : Finset P} (hX : X.Nonempty) : xL X ≤ xR X := by
  obtain ⟨v, hv⟩ := hX
  exact (lo_le hv 0).trans (le_hi hv 0)

/-- A robot on the middle axis can be removed without moving this axis. -/
private theorem brk_axis {X : Finset P} (hX : X.Nonempty) {m : P} (h : m 0 = ax (insert m X)) :
    xL X ≤ m 0 ∧ m 0 ≤ xR X ∧ ax X = m 0 := by
  have hLR := brk_xL_le_xR hX
  rw [brk_ax_insert hX] at h
  unfold ax
  rcases le_total (m 0) (xL X) with h1 | h1 <;> rcases le_total (m 0) (xR X) with h2 | h2 <;>
    simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, h1, h2] at h <;>
    refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- A robot off the middle axis of the others is on the same side of the new middle axis. -/
private theorem brk_off {X : Finset P} (hX : X.Nonempty) (q : P) :
    (ax X < q 0 → ax (insert q X) < q 0) ∧ (q 0 < ax X → q 0 < ax (insert q X)) := by
  have hLR := brk_xL_le_xR hX
  rw [brk_ax_insert hX]
  unfold ax
  constructor <;> intro h <;>
  rcases le_total (q 0) (xL X) with h1 | h1 <;> rcases le_total (q 0) (xR X) with h2 | h2 <;>
    simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, h1, h2] <;> linarith

/-- If the top row of the others is not mirror-symmetric for their middle axis, a robot off this axis
is not a leaving robot. -/
theorem brk_not_isQ {X : Finset P} (hX : X.Nonempty) (hB : ¬ Bsym (ax X) X) {q : P} (hq : q ∉ X) :
    ¬ IsQ (insert q X) q := by
  rintro ⟨-, h0, hθ, hB'⟩
  rw [Finset.erase_insert hq] at hθ hB'
  have hLR := brk_xL_le_xR hX
  have key : ∀ v ∈ X, v 0 - ax (insert q X) = -(q 0 - ax (insert q X)) → False := by
    intro v hv e
    have hv0 : v 0 ≠ ax (insert q X) := by
      intro h; apply h0; linarith
    have := theta_le hv hv0
    rw [e, abs_neg] at this
    have := abs_nonneg (q 0 - ax (insert q X))
    linarith
  have hax := brk_ax_insert hX q
  rcases lt_or_ge (q 0) (xL X) with h1 | h1
  · obtain ⟨v, hv, e⟩ := exists_hi hX 0
    have e' : v 0 = xR X := e
    rw [min_eq_left h1.le, max_eq_right (h1.le.trans hLR)] at hax
    exact key v hv (by rw [hax, e']; ring)
  · rcases lt_or_ge (xR X) (q 0) with h2 | h2
    · obtain ⟨v, hv, e⟩ := exists_lo hX 0
      have e' : v 0 = xL X := e
      rw [min_eq_right h1, max_eq_left h2.le] at hax
      exact key v hv (by rw [hax, e']; ring)
    · rw [min_eq_right h1, max_eq_right h2] at hax
      exact hB (by rw [show ax X = ax (insert q X) from hax.symm]; exact hB')

/-! ## The exchange of East and West -/

private theorem brk_yB_fl (X : Finset P) : yB (X.image flipEast) = yB X := by
  rcases X.eq_empty_or_nonempty with rfl | hX
  · rw [Finset.image_empty]
  · obtain ⟨p, hp, e⟩ := exists_lo hX 1
    exact ps_lo_eq (i := 1) ⟨_, ps_mem_fl.mpr hp, by rw [ps_fl1, e]; rfl⟩
      ((forall_img _ _ _).mpr fun v hv => by rw [ps_fl1]; exact lo_le hv 1)

private theorem brk_rk_fl (S : Finset P) (p : P) : rk (S.image flipEast) (flipEast p) = rk S p := by
  unfold rk
  rw [Finset.filter_image, Finset.card_image_of_injective _ ps_fl_inj]
  simp only [ps_fl1]

private theorem brk_matched_fl (G : Multiset P) (S : Finset P) :
    Matched G (S.image flipEast) ↔ Matched G S := by
  unfold Matched tH
  simp only [forall_img, ps_fl1, brk_rk_fl, brk_yB_fl, ps_yT_fl, ps_fl_inj.eq_iff]

private theorem brk_kap_unique {a : ℝ} {X : Finset P} {u v : P} (h1 : IsKap a X u)
    (h2 : IsKap a X v) : u = v := by
  obtain ⟨hu, hum, hub⟩ := h1
  obtain ⟨hv, hvm, hvb⟩ := h2
  have e : u 1 = v 1 ∧ |u 0 - a| = |v 0 - a| := by
    rcases hub v hv hvm with h | ⟨h, h'⟩ <;> rcases hvb u hu hum with g | ⟨g, g'⟩
    · exfalso; linarith
    · exfalso; linarith
    · exfalso; linarith
    · exact ⟨g, le_antisymm g' h'⟩
  rcases abs_eq_abs.mp e.2 with h | h
  · exact P_ext (by linarith) e.1
  · refine absurd ?_ hvm
    have : mir a v = u := P_ext (by rw [ps_mir0]; linarith) (by rw [ps_mir1]; exact e.1.symm)
    rw [this]; exact hu

private theorem brk_kap_fl (a : ℝ) (X : Finset P) : kap (-a) (X.image flipEast) = -kap a X := by
  unfold kap
  by_cases h : ∃ u, IsKap a X u
  · have h' : ∃ u, IsKap (-a) (X.image flipEast) u :=
      ⟨_, (isKap_flip a X _).mpr (Classical.choose_spec h)⟩
    have e : choose h' = flipEast (choose h) :=
      brk_kap_unique (Classical.choose_spec h') ((isKap_flip a X _).mpr (Classical.choose_spec h))
    rw [dite_eq_left h', dite_eq_left h, e, ps_fl0]
    rcases lt_or_gt_of_ne (IsKap.off_axis (Classical.choose_spec h)) with g | g
    · rw [ite_eq_left (by linarith), ite_eq_right (by linarith), neg_neg]
    · rw [ite_eq_right (by linarith), ite_eq_left g]
  · have h' : ¬ ∃ u, IsKap (-a) (X.image flipEast) u := by
      rintro ⟨u, hu⟩
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hu.1
      exact h ⟨v, (isKap_flip a X v).mp hu⟩
    rw [dite_eq_right h', dite_eq_right h, neg_zero]

private theorem brk_kap_val {a : ℝ} {X : Finset P} (h : kap a X ≠ 0) :
    kap a X = 1 ∨ kap a X = -1 := by
  unfold kap at h ⊢
  split_ifs at h ⊢
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact absurd rfl h

private theorem brk_axSide_on {S : Finset P} (hk : kap (ax S) S ≠ 0) {x : ℝ} (hx : x = ax S) :
    axSide S x = kap (ax S) S := by
  unfold axSide side
  rw [hx, ite_eq_right (lt_irrefl _), ite_eq_right (lt_irrefl _), ite_eq_right hk]

private theorem brk_axSide_fl {S : Finset P} (hk : kap (ax S) S ≠ 0) {m : P} (hm : m 0 = ax S) :
    axSide (S.image flipEast) (flipEast m 0) = -axSide S (m 0) := by
  have e : kap (ax (S.image flipEast)) (S.image flipEast) = -kap (ax S) S := by
    rw [ps_ax_fl, brk_kap_fl]
  rw [brk_axSide_on hk hm, brk_axSide_on (by rw [e]; exact neg_ne_zero.mpr hk)
    (by rw [ps_fl0, ps_ax_fl, hm]), e]

private theorem brk_upPt_fl (G : Multiset P) (X : Finset P) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    upPt G (X.image flipEast) (-σ) = flipEast (upPt G X σ) := by
  have hy : yUp G (X.image flipEast) = yUp G X := by
    unfold yUp; rw [brk_yB_fl, ps_yT_fl, ps_wd_fl]
  unfold upPt
  rw [hy, brk_fl_pt, brk_yB_fl, ps_xR_fl, ps_xL_fl]
  congr 1
  rcases hσ with rfl | rfl
  · rw [ite_eq_right (by norm_num), ite_eq_left (by norm_num)]; ring
  · rw [ite_eq_left (by norm_num), ite_eq_right (by norm_num)]; ring

private theorem brk_qPt_fl (S : Finset P) (u : P) (σ : ℝ) :
    qPt (S.image flipEast) (flipEast u) (-σ) = flipEast (qPt S u σ) := by
  unfold qPt
  rw [brk_fl_pt, ← Finset.image_erase ps_fl_inj, ps_ax_fl, ps_theta_fl, ps_ystar_fl]
  congr 1; ring

/-- `σ` is the side of the abscissa `x` for the axis `x = a`, and `x` is off this axis. -/
def BrkSgn (a x σ : ℝ) : Prop := (σ = 1 ∧ a < x) ∨ (σ = -1 ∧ x < a)

private theorem brk_sgn_fl {S : Finset P} {q : P} {σ : ℝ} (h : BrkSgn (ax S) (q 0) σ) :
    BrkSgn (ax (S.image flipEast)) (flipEast q 0) (-σ) := by
  rw [ps_ax_fl, ps_fl0]
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · exact Or.inr ⟨rfl, neg_lt_neg h⟩
  · exact Or.inl ⟨neg_neg _, neg_lt_neg h⟩

private theorem brk_axSide_off {S : Finset P} {x σ : ℝ} (h : BrkSgn (ax S) x σ) :
    axSide S x = σ := by
  unfold axSide side
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · rw [ite_eq_left h]
  · rw [ite_eq_right h.not_gt, ite_eq_left h]

/-- The targets of all robots for both East bits, when one robot moves. -/
private theorem brk_ptgt {F : Multiset P} {n : ℕ} {c : Fin n → P} {m : Fin n} {S : Finset P}
    {u D : P} (hc : Function.Injective c) (hS : Finset.univ.image c = S) (hu : c m = u)
    (h1 : ∀ p, pondDest F S p = if p = u then D else p)
    (h2 : ∀ p, pondDest F (S.image flipEast) p = if p = flipEast u then flipEast D else p)
    (i : Fin n) (b : Bool) : ptgt F c i b = if i = m then D else c i := by
  cases b
  · change flipEast (pondDest F ((Finset.univ.image c).image flipEast) (flipEast (c i))) = _
    rw [hS, h2]
    by_cases hi : i = m
    · rw [ite_eq_left (by rw [hi, hu]), ite_eq_left hi, flipEast_flipEast]
    · rw [ite_eq_right (fun h => hi (hc ((ps_fl_inj h).trans hu.symm))), ite_eq_right hi,
        flipEast_flipEast]
  · change pondDest F (Finset.univ.image c) (c i) = _
    rw [hS, h1]
    by_cases hi : i = m
    · rw [ite_eq_left (by rw [hi, hu]), ite_eq_left hi]
    · rw [ite_eq_right (fun h => hi (hc (h.trans hu.symm))), ite_eq_right hi]

/-! ## Heights -/

private theorem brk_ratY {G : Multiset P} (hnd : G.Nodup)
    (hd : ∀ p ∈ G, ∀ q ∈ G, p 1 = q 1 → p = q) (h3 : 3 ≤ G.card) :
    0 < ratY G (G.card - 2) ∧ ratY G (G.card - 2) < 1 := by
  have h1 := fy_strict_of_heights hnd hd (i := 0) (j := G.card - 2) (by omega) (by omega)
  have h2 := fy_strict_of_heights hnd hd (i := G.card - 2) (j := G.card - 1) (by omega) (by omega)
  unfold ratY
  exact ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

private theorem brk_yUp_gt {G : Multiset P} (hr : 0 < ratY G (G.card - 2) ∧ ratY G (G.card - 2) < 1)
    {X : Finset P} (hw : 0 < wd X) : yT X < yUp G X := by
  unfold yUp
  split_ifs with h
  · have : yT X - yB X < (yT X - yB X) / ratY G (G.card - 2) := by
      rw [lt_div_iff₀ hr.1]
      nlinarith [hr.2]
    linarith
  · linarith

private theorem brk_rk_insert {X : Finset P} {q p : P} (h : p 1 ≤ q 1) :
    rk (insert q X) p = (X.filter (fun v => v 1 < p 1)).card := by
  unfold rk
  rw [Finset.filter_insert, ite_eq_right h.not_gt]

private theorem brk_tH_insert (G : Multiset P) {X : Finset P} (hX : X.Nonempty) {q : P}
    (hq : ∀ v ∈ X, v 1 < q 1) (i : ℕ) :
    tH G (insert q X) i = yB X + ratY G i * (q 1 - yB X) := by
  have hB : yB (insert q X) = yB X := by
    obtain ⟨v, hv⟩ := hX
    have h1 : yB (insert q X) = min (q 1) (yB X) := brk_lo_insert ⟨v, hv⟩ q 1
    have h2 : yB X ≤ v 1 := lo_le hv 1
    rw [h1, min_eq_right (h2.trans (hq v hv).le)]
  unfold tH
  rw [hB, ps_yT_above hq]

/-- If a robot `q` above `X` completes the heights of `X` to those of the pattern, its height is
`yUp`; so if this happens only when the robot `m` above `X` has this height too, then `q` does not
complete `X` unless `m` does. -/
theorem brk_unmatched {G : Multiset P} (hnd : G.Nodup)
    (hd : ∀ p ∈ G, ∀ q ∈ G, p 1 = q 1 → p = q) (h3 : 3 ≤ G.card) {X : Finset P}
    (hcard : X.card + 1 = G.card) {m q : P} (hm : ∀ v ∈ X, v 1 < m 1) (hq : ∀ v ∈ X, v 1 < q 1)
    (hS : ¬ Matched G (insert m X)) (hqm : q 1 = yUp G X → m 1 = yUp G X) :
    ¬ Matched G (insert q X) := by
  intro hM
  have hr := (brk_ratY hnd hd h3).1
  have hX : X.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨w, hw, hwe⟩ := exists_hi hX 1
  have hwT : w 1 = yT X := hwe
  have hfil : X.filter (fun v => v 1 < w 1) = X.erase w := by
    ext v
    rw [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hv, h⟩
      exact ⟨fun e => by rw [e] at h; exact lt_irrefl _ h, hv⟩
    · rintro ⟨hne, hv⟩
      refine ⟨hv, lt_of_le_of_ne (by rw [hwe]; exact le_hi hv 1) fun e => hne ?_⟩
      exact hM.1 v (Finset.mem_insert_of_mem hv) w (Finset.mem_insert_of_mem hw) e
  have hrk : rk (insert q X) w = G.card - 2 := by
    rw [brk_rk_insert (hq w hw).le, hfil, Finset.card_erase_of_mem hw]; omega
  have hh := hM.2 w (Finset.mem_insert_of_mem hw)
  rw [hrk, brk_tH_insert G hX hq] at hh
  have hlt : yB X < yT X := by
    obtain ⟨v, hv⟩ : (X.erase w).Nonempty :=
      Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hw]; omega)
    rw [← hfil] at hv
    obtain ⟨hvX, hvw⟩ := Finset.mem_filter.mp hv
    have : yB X ≤ v 1 := lo_le hvX 1
    linarith
  have hqy : q 1 = yUp G X := by
    unfold yUp
    rw [ite_eq_left hlt, show yT X - yB X = ratY G (G.card - 2) * (q 1 - yB X) by linarith,
      mul_div_cancel_left₀ _ hr.ne']
    ring
  have e : q 1 = m 1 := hqy.trans (hqm hqy).symm
  have hH : ∀ i, tH G (insert m X) i = tH G (insert q X) i := by
    intro i; rw [brk_tH_insert G hX hm, brk_tH_insert G hX hq, e]
  apply hS
  refine ⟨fun p hp r hr' h => ?_, fun p hp => ?_⟩
  · rcases Finset.mem_insert.mp hp with hp | hp <;> rcases Finset.mem_insert.mp hr' with hr' | hr'
    · rw [hp, hr']
    · have := hm r hr'
      rw [hp] at h; linarith
    · have := hm p hp
      rw [hr'] at h; linarith
    · exact hM.1 p (Finset.mem_insert_of_mem hp) r (Finset.mem_insert_of_mem hr') h
  · rcases Finset.mem_insert.mp hp with hp | hp
    · have := hM.2 q (Finset.mem_insert_self _ _)
      rw [brk_rk_insert le_rfl] at this
      rw [hp, brk_rk_insert le_rfl, hH, ← e]
      exact this
    · have := hM.2 p (Finset.mem_insert_of_mem hp)
      rw [brk_rk_insert (hq p hp).le] at this
      rw [brk_rk_insert (hm p hp).le, hH]
      exact this

/-! ## The mover is the only top robot -/

/-- `q` is above all robots of `X`, outside the anchored regions, does not complete the heights of `X`,
and is not a leaving robot: the classes 0, 1 and 2 are excluded. -/
structure BrkFree (G : Multiset P) (X : Finset P) (q : P) : Prop where
  /-- There are other robots. -/
  ne : X.Nonempty
  /-- `q` is the only top robot. -/
  above : ∀ v ∈ X, v 1 < q 1
  /-- `q` is not in the western anchored region. -/
  left : xL X - (q 1 - yB X) < q 0
  /-- `q` is not in the eastern anchored region. -/
  right : q 0 < xR X + (q 1 - yB X)
  /-- The heights are not those of the pattern. -/
  unmatched : ¬ Matched G (insert q X)
  /-- `q` is not leaving the middle axis. -/
  noQ : ¬ IsQ (insert q X) q

private theorem BrkFree.notMem {G : Multiset P} {X : Finset P} {q : P} (h : BrkFree G X q) :
    q ∉ X := fun hq => lt_irrefl _ (h.above q hq)

private theorem BrkFree.flip {G : Multiset P} {X : Finset P} {q : P} (h : BrkFree G X q) :
    BrkFree G (X.image flipEast) (flipEast q) where
  ne := h.ne.image _
  above := (forall_img _ _ _).mpr fun v hv => by rw [ps_fl1, ps_fl1]; exact h.above v hv
  left := by rw [ps_xL_fl, brk_yB_fl, ps_fl0, ps_fl1]; linarith [h.right]
  right := by rw [ps_xR_fl, brk_yB_fl, ps_fl0, ps_fl1]; linarith [h.left]
  unmatched := by rw [← Finset.image_insert, brk_matched_fl]; exact h.unmatched
  noQ := by rw [← Finset.image_insert, ps_IsQ_fl]; exact h.noQ

private theorem BrkFree.noAnchor {G : Multiset P} {X : Finset P} {q : P} (h : BrkFree G X q) :
    ¬ ∃ T, IsAnchor G (insert q X) T := by
  rintro ⟨T, ⟨hT, hTop⟩, -, hout⟩
  have e : T = q := by
    rcases Finset.mem_insert.mp hT with hT | hT
    · exact hT
    · have h1 := h.above T hT
      have h2 := hTop q (Finset.mem_insert_self _ _) (fun e => h.notMem (by rw [e]; exact hT))
      linarith
  rw [e, Finset.erase_insert h.notMem] at hout
  have h1 := h.left
  have h2 := h.right
  rcases hout with hout | hout <;> linarith

private theorem BrkFree.noLeaving {G : Multiset P} {X : Finset P} {q : P} (h : BrkFree G X q) :
    ¬ ∃ u, IsQ (insert q X) u := by
  rintro ⟨u, hu⟩
  by_cases e : u = q
  · rw [e] at hu; exact h.noQ hu
  · have hB := hu.2.2.2.1
    rw [Finset.erase_insert_of_ne (Ne.symm e)] at hB
    have hab : ∀ v ∈ X.erase u, v 1 < q 1 := fun v hv => h.above v (Finset.mem_of_mem_erase hv)
    obtain ⟨v, hv, w, hw, hne⟩ := Finset.one_lt_card.mp (Nat.lt_of_succ_le hB)
    exact hne ((ps_top_above hab v hv).trans (ps_top_above hab w hw).symm)

/-- The only top robot, off the middle axis, is the robot of class 3. -/
private theorem brk_isUp {X : Finset P} {q : P} (hq : ∀ v ∈ X, v 1 < q 1)
    (h0 : q 0 ≠ ax (insert q X)) : IsUp (insert q X) q :=
  ⟨ps_mem_top_above hq, ps_mir_notin h0 hq,
    fun v hv _ => (congrArg (fun w : P => |w 0 - ax (insert q X)|) (ps_top_above hq v hv)).le⟩

private theorem brk_kap_ne {X : Finset P} {q : P} (hq : ∀ v ∈ X, v 1 < q 1)
    (h0 : q 0 ≠ ax (insert q X)) : kap (ax (insert q X)) (insert q X) ≠ 0 := by
  have hK : ∃ u, IsKap (ax (insert q X)) (insert q X) u := by
    refine ⟨q, Finset.mem_insert_self _ _, ps_mir_notin h0 hq, fun v hv _ => ?_⟩
    rcases Finset.mem_insert.mp hv with hv | hv
    · rw [hv]; exact Or.inr ⟨rfl, le_rfl⟩
    · exact Or.inl (hq v hv)
  unfold kap
  rw [dite_eq_left hK]
  split_ifs <;> norm_num

/-- The rule when the only top robot is off the middle axis: it goes to `upPt` on its side. -/
theorem brk_dest_off (F : Multiset P) {X : Finset P} {q : P} (h : BrkFree (nf F) X q) {σ : ℝ}
    (hσ : BrkSgn (ax (insert q X)) (q 0) σ) (p : P) :
    pondDest F (insert q X) p = if p = q then upPt (nf F) X σ else p := by
  have h0 : q 0 ≠ ax (insert q X) := by
    rcases hσ with ⟨-, h⟩ | ⟨-, h⟩
    · exact h.ne'
    · exact h.ne
  have hU : ∃ u, IsUp (insert q X) u := ⟨q, brk_isUp h.above h0⟩
  have he : choose hU = q := ps_top_above h.above _ (Classical.choose_spec hU).1
  have hm : pondMove (nf F) (insert q X) = some (q, upPt (nf F) X σ) := by
    unfold pondMove
    rw [dite_eq_right h.noAnchor, dite_eq_right h.noLeaving, dite_eq_left hU, he,
      brk_axSide_off hσ, Finset.erase_insert h.notMem]
  unfold pondDest destNF
  rw [ite_eq_right h.unmatched, hm]

/-- The rule when the only top robot is on the middle axis and the top row of the others is not
mirror-symmetric: it goes to `upPt` on the canonical side. -/
theorem brk_dest_on (F : Multiset P) {X : Finset P} {m : P} (h : BrkFree (nf F) X m)
    (h0 : m 0 = ax (insert m X)) (hB : ¬ Bsym (ax (insert m X)) X) (p : P) :
    pondDest F (insert m X) p =
      if p = m then upPt (nf F) X (axSide (insert m X) (m 0)) else p := by
  have hU : ¬ ∃ u, IsUp (insert m X) u := by
    rintro ⟨u, hu, hmu, -⟩
    rw [ps_top_above h.above u hu, mir_of_on_axis h0] at hmu
    exact hmu (Finset.mem_insert_self _ _)
  have hK : ∃ u, IsBrk (insert m X) u := by
    refine ⟨m, Finset.mem_insert_self _ _, h0, fun v hv _ => ?_⟩
    rcases Finset.mem_insert.mp hv with hv | hv
    · rw [hv]
    · exact (h.above v hv).le
  have he : choose hK = m := by
    obtain ⟨h1, -, h3⟩ := Classical.choose_spec hK
    rcases Finset.mem_insert.mp h1 with h1 | h1
    · exact h1
    · have := h3 m (Finset.mem_insert_self _ _) h0
      have := h.above _ h1
      linarith
  have hm : pondMove (nf F) (insert m X) =
      some (m, upPt (nf F) X (axSide (insert m X) (m 0))) := by
    unfold pondMove
    rw [dite_eq_right h.noAnchor, dite_eq_right h.noLeaving, dite_eq_right hU, dite_eq_left hK, he,
      Finset.erase_insert h.notMem, ite_eq_right hB]
  unfold pondDest destNF
  rw [ite_eq_right h.unmatched, hm]

/-! ## The top row of the others is mirror-symmetric -/

private theorem brk_top_mem {X : Finset P} {v : P} (h : v ∈ top X) : v ∈ X ∧ v 1 = yT X :=
  Finset.mem_filter.mp h

private theorem brk_low (G : Multiset P) {S : Finset P} {u : P} {a : ℝ} (hB : Bsym a (S.erase u))
    (hu : |u 0 - a| ≤ theta a (S.erase u)) : ¬ Matched G S ∧ ¬ ∃ T, IsAnchor G S T := by
  obtain ⟨v, hv, w, hw, hne⟩ := Finset.one_lt_card.mp (Nat.lt_of_succ_le hB.1)
  obtain ⟨hvX, hvy⟩ := brk_top_mem hv
  obtain ⟨hwX, hwy⟩ := brk_top_mem hw
  have hvS := Finset.mem_of_mem_erase hvX
  have hwS := Finset.mem_of_mem_erase hwX
  refine ⟨fun hM => hne (hM.1 v hvS w hwS (hvy.trans hwy.symm)), ?_⟩
  rintro ⟨T, ⟨hT, hTop⟩, -, hout⟩
  by_cases hTu : T = u
  · rw [hTu] at hout hTop
    obtain ⟨hv0, hmv⟩ := hB.2 v hv
    have hθ := theta_le hvX hv0
    have hpos : 0 < |v 0 - a| := abs_pos.mpr (sub_ne_zero.mpr hv0)
    have h1 : v 1 < u 1 := hTop v hvS (Finset.ne_of_mem_erase hvX)
    have h2 : yB (S.erase u) ≤ v 1 := lo_le hvX 1
    have hvL : xL (S.erase u) ≤ v 0 := lo_le hvX 0
    have hvR : v 0 ≤ xR (S.erase u) := le_hi hvX 0
    have hmL : xL (S.erase u) ≤ mir a v 0 := lo_le hmv 0
    have hmR : mir a v 0 ≤ xR (S.erase u) := le_hi hmv 0
    rw [ps_mir0] at hmL hmR
    obtain ⟨hl, hr⟩ := abs_lt.mp (show |u 0 - a| < |v 0 - a| by linarith)
    rcases abs_cases (v 0 - a) with ⟨he, -⟩ | ⟨he, -⟩ <;> rw [he] at hl hr <;>
      rcases hout with h | h <;> linarith
  · have hle : T 1 ≤ yT (S.erase u) := le_hi (Finset.mem_erase.mpr ⟨hTu, hT⟩) 1
    by_cases hvT : v = T
    · have := hTop w hwS (fun h => hne (hvT.trans h.symm))
      linarith
    · have := hTop v hvS hvT
      linarith

/-- The rule when a robot is leaving the middle axis: it goes to `qPt` on its side. -/
theorem brk_dest_leaving (F : Multiset P) {S : Finset P} {q : P} (hQ : IsQ S q) {σ : ℝ}
    (hσ : BrkSgn (ax S) (q 0) σ) (p : P) :
    pondDest F S p = if p = q then qPt S q σ else p := by
  obtain ⟨hM, hA⟩ := brk_low (nf F) hQ.2.2.2 hQ.2.2.1.le
  have hE : ∃ u, IsQ S u := ⟨q, hQ⟩
  have he : choose hE = q := IsQ_unique (Classical.choose_spec hE) hQ
  have hm : pondMove (nf F) S = some (q, qPt S q σ) := by
    unfold pondMove
    rw [dite_eq_right hA, dite_eq_left hE, he, brk_axSide_off hσ]
  unfold pondDest destNF
  rw [ite_eq_right hM, hm]

/-- The rule for a breaking robot when the top row of the others is mirror-symmetric: it goes to `qPt`
on the canonical side. -/
theorem brk_dest_sym (F : Multiset P) {S : Finset P} {m : P} (hm : IsBrk S m)
    (hB : Bsym (ax S) (S.erase m)) (hnQ : ¬ ∃ u, IsQ S u) (p : P) :
    pondDest F S p = if p = m then qPt S m (axSide S (m 0)) else p := by
  obtain ⟨v, hv⟩ : (top (S.erase m)).Nonempty := Finset.card_pos.mp (by have := hB.1; omega)
  obtain ⟨hM, hA⟩ := brk_low (nf F) hB (by
    rw [hm.2.1, sub_self, abs_zero]
    exact (ps_theta_pos (brk_top_mem hv).1 (hB.2 v hv).1).le)
  have hU : ¬ ∃ u, IsUp S u := by
    rintro ⟨u, hu, hmu, -⟩
    obtain ⟨huS, huy⟩ := brk_top_mem hu
    by_cases e : u = m
    · rw [e, mir_of_on_axis hm.2.1] at hmu
      exact hmu hm.1
    · have huX : u ∈ S.erase m := Finset.mem_erase.mpr ⟨e, huS⟩
      have h1 : u 1 ≤ yT (S.erase m) := le_hi huX 1
      obtain ⟨w, hw, hwe⟩ := exists_hi ⟨u, huX⟩ 1
      have h2 : w 1 ≤ yT S := le_hi (Finset.mem_of_mem_erase hw) 1
      have h3 : w 1 = yT (S.erase m) := hwe
      have hut : u ∈ top (S.erase m) := Finset.mem_filter.mpr ⟨huX, by linarith⟩
      exact hmu (Finset.mem_of_mem_erase (hB.2 u hut).2)
  have hK : ∃ u, IsBrk S u := ⟨m, hm⟩
  have he : choose hK = m := by
    obtain ⟨h1, h2, h3⟩ := Classical.choose_spec hK
    exact P_ext (h2.trans hm.2.1.symm) (le_antisymm (hm.2.2 _ h1 h2) (h3 m hm.1 hm.2.1))
  have hmv : pondMove (nf F) S = some (m, qPt S m (axSide S (m 0))) := by
    unfold pondMove
    rw [dite_eq_right hA, dite_eq_right hnQ, dite_eq_right hU, dite_eq_left hK, he, ite_eq_left hB]
  unfold pondDest destNF
  rw [ite_eq_right hM, hmv]

/-! ## The two legs -/

/-- The leg to `qPt`: the end is above the others and off the middle axis, and at every interior point
the mover meets no robot and keeps its target, for both East bits. -/
theorem brk_leg_q (F : Multiset P) {S : Finset P} {m : P} (hw : wd S ≠ 0) (hmS : m ∈ S)
    (hm0 : m 0 = ax S) (hB : Bsym (ax S) (S.erase m)) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    (∀ v ∈ S.erase m, v 1 < qPt S m σ 1) ∧
    qPt S m σ 0 ≠ ax (insert (qPt S m σ) (S.erase m)) ∧
    ∀ q ∈ segment ℝ m (qPt S m σ), q ≠ m → q ≠ qPt S m σ → q ∉ S.erase m ∧
      (∀ p, pondDest F (insert q (S.erase m)) p = if p = q then qPt S m σ else p) ∧
      ∀ p, pondDest F ((insert q (S.erase m)).image flipEast) p =
        if p = flipEast q then flipEast (qPt S m σ) else p := by
  obtain ⟨w, hwt⟩ : (top (S.erase m)).Nonempty := Finset.card_pos.mp (by have := hB.1; omega)
  have hwX := (brk_top_mem hwt).1
  have hθ0 : 0 < theta (ax S) (S.erase m) := ps_theta_pos hwX (hB.2 w hwt).1
  have hθ1 : theta (ax S) (S.erase m) ≤ wd S / 2 := by
    have h1 := theta_le hwX (hB.2 w hwt).1
    have h2 := ps_abs_le (Finset.mem_of_mem_erase hwX)
    have h3 := ps_wd_pos hw hmS
    linarith
  have hD0 : qPt S m σ 0 = ax S + σ * theta (ax S) (S.erase m) := brk_pt0 _ _
  have hD1 : qPt S m σ 1 = yT (S.erase m) + wd S := brk_pt1 _ _
  have habs : ∀ b : ℝ, 0 ≤ b →
      |b * (σ * theta (ax S) (S.erase m))| = b * theta (ax S) (S.erase m) := by
    intro b hb
    rcases hσ with rfl | rfl
    · rw [one_mul, abs_of_nonneg (mul_nonneg hb hθ0.le)]
    · rw [neg_one_mul, mul_neg, abs_neg, abs_of_nonneg (mul_nonneg hb hθ0.le)]
  refine ⟨fun v hv => ?_, ?_, fun q hq hqm hqD => ?_⟩
  · have h1 : v 1 ≤ yT (S.erase m) := le_hi hv 1
    have h3 := ps_wd_pos hw hmS
    rw [hD1]; linarith
  · have h1 := habs 1 zero_le_one
    rw [one_mul, one_mul] at h1
    rw [(ps_frame hw hmS hm0 (by rw [hD0, add_sub_cancel_left, h1]; exact hθ1)).2.2.1, hD0]
    rcases hσ with rfl | rfl <;> intro h <;> linarith
  · obtain ⟨b, hb0, hb1, e0, -⟩ := ps_seg hq hqm hqD
    have ed : q 0 - ax S = b * (σ * theta (ax S) (S.erase m)) := by
      rw [e0, hD0, hm0]; ring
    have hd : |q 0 - ax S| = b * theta (ax S) (S.erase m) := by rw [ed, habs b hb0.le]
    have hlt : b * theta (ax S) (S.erase m) < theta (ax S) (S.erase m) := by nlinarith
    have hbθ := mul_pos hb0 hθ0
    have hsgn : BrkSgn (ax S) (q 0) σ := by
      rcases hσ with rfl | rfl
      · exact Or.inl ⟨rfl, by linarith⟩
      · exact Or.inr ⟨rfl, by linarith⟩
    have hq0 : q 0 ≠ ax S := by
      intro h; rw [h, sub_self, abs_zero] at hd; linarith
    have hqX : q ∉ S.erase m := by
      intro h
      have := theta_le h hq0
      rw [hd] at this; linarith
    obtain ⟨-, -, hax, hwd⟩ := ps_frame hw hmS hm0 (p := q) (by rw [hd]; linarith)
    have hQ : IsQ (insert q (S.erase m)) q := by
      refine ⟨Finset.mem_insert_self _ _, ?_, ?_, ?_⟩
      · rw [hax]; exact hq0
      · rw [hax, Finset.erase_insert hqX, hd]; exact hlt
      · rw [hax, Finset.erase_insert hqX]; exact hB
    have hsgn' : BrkSgn (ax (insert q (S.erase m))) (q 0) σ := by rw [hax]; exact hsgn
    have hT : qPt (insert q (S.erase m)) q σ = qPt S m σ := by
      unfold qPt ystar
      rw [Finset.erase_insert hqX, hax, hwd]
    refine ⟨hqX, fun p => ?_, fun p => ?_⟩
    · rw [brk_dest_leaving F hQ hsgn', hT]
    · rw [brk_dest_leaving F ((ps_IsQ_fl _ _).mpr hQ) (brk_sgn_fl hsgn'), brk_qPt_fl, hT]

/-- The leg to `upPt` from the middle axis: the end is above the others and off the middle axis, and at
every interior point the mover meets no robot and keeps its target, for both East bits. -/
theorem brk_leg_up {F : Multiset P} (hnd : (nf F).Nodup)
    (hd : ∀ p ∈ nf F, ∀ q ∈ nf F, p 1 = q 1 → p = q) (h3 : 3 ≤ (nf F).card) {X : Finset P}
    (hcard : X.card + 1 = (nf F).card) (hw : 0 < wd X) {m : P} (hm0 : m 0 = ax X)
    (hm : ∀ v ∈ X, v 1 < m 1) (hS : ¬ Matched (nf F) (insert m X)) (hB : ¬ Bsym (ax X) X)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    (∀ v ∈ X, v 1 < upPt (nf F) X σ 1) ∧
    upPt (nf F) X σ 0 ≠ ax (insert (upPt (nf F) X σ) X) ∧
    ∀ q ∈ segment ℝ m (upPt (nf F) X σ), q ≠ m → q ≠ upPt (nf F) X σ → q ∉ X ∧
      (∀ p, pondDest F (insert q X) p = if p = q then upPt (nf F) X σ else p) ∧
      ∀ p, pondDest F ((insert q X).image flipEast) p =
        if p = flipEast q then flipEast (upPt (nf F) X σ) else p := by
  have hX : X.Nonempty := Finset.card_pos.mp (by omega)
  have hY := brk_yUp_gt (brk_ratY hnd hd h3) hw
  have hw' : 0 < xR X - xL X := hw
  have haxX : ax X = (xL X + xR X) / 2 := rfl
  have hvY : ∀ v ∈ X, v 1 < yUp (nf F) X := fun v hv => lt_of_le_of_lt (le_hi hv 1) hY
  obtain ⟨w, hwX⟩ := hX
  have hyB : yB X ≤ w 1 := lo_le hwX 1
  have hBm : yB X < m 1 := lt_of_le_of_lt hyB (hm w hwX)
  have hBY : yB X < yUp (nf F) X := lt_of_le_of_lt hyB (hvY w hwX)
  have hD1 : upPt (nf F) X σ 1 = yUp (nf F) X := brk_pt1 _ _
  have hD0 : (σ = 1 ∧ upPt (nf F) X σ 0 = xR X + (yUp (nf F) X - yB X)) ∨
      (σ = -1 ∧ upPt (nf F) X σ 0 = xL X - (yUp (nf F) X - yB X)) := by
    rcases hσ with rfl | rfl
    · exact Or.inl ⟨rfl, (brk_pt0 _ _).trans (ite_eq_left (by norm_num))⟩
    · exact Or.inr ⟨rfl, (brk_pt0 _ _).trans (ite_eq_right (by norm_num))⟩
  refine ⟨fun v hv => by rw [hD1]; exact hvY v hv, ?_, fun q hq hqm hqD => ?_⟩
  · rcases hD0 with ⟨-, h⟩ | ⟨-, h⟩
    · exact ((brk_off ⟨w, hwX⟩ _).1 (by rw [h]; linarith)).ne'
    · exact ((brk_off ⟨w, hwX⟩ _).2 (by rw [h]; linarith)).ne
  · obtain ⟨b, hb0, hb1, e0, e1⟩ := ps_seg hq hqm hqD
    rw [hD1] at e1
    have hb' : 0 < 1 - b := sub_pos.mpr hb1
    have hab : ∀ v ∈ X, v 1 < q 1 := by
      intro v hv
      have h1 := mul_pos hb' (sub_pos.mpr (hm v hv))
      have h2 := mul_pos hb0 (sub_pos.mpr (hvY v hv))
      rw [e1]; linarith
    have hqX : q ∉ X := fun h => lt_irrefl _ (hab q h)
    have hBq : yB X < q 1 := lt_of_le_of_lt hyB (hab w hwX)
    have hreg := mul_pos hb' (show 0 < (xR X - xL X) / 2 + (m 1 - yB X) by linarith)
    have hsg : BrkSgn (ax X) (q 0) σ ∧ xL X - (q 1 - yB X) < q 0 ∧
        q 0 < xR X + (q 1 - yB X) := by
      rcases hD0 with ⟨hs, h⟩ | ⟨hs, h⟩ <;> rw [h, hm0] at e0
      · have hp := mul_pos hb0
          (show 0 < xR X + (yUp (nf F) X - yB X) - ax X by linarith)
        refine ⟨Or.inl ⟨hs, by linarith⟩, by linarith, ?_⟩
        rw [e0, e1]; rw [haxX]; linarith
      · have hp := mul_pos hb0
          (show 0 < ax X - (xL X - (yUp (nf F) X - yB X)) by linarith)
        refine ⟨Or.inr ⟨hs, by linarith⟩, ?_, by linarith⟩
        rw [e0, e1]; rw [haxX]; linarith
    obtain ⟨hs, hl, hr⟩ := hsg
    have hs' : BrkSgn (ax (insert q X)) (q 0) σ := by
      rcases hs with ⟨h, h'⟩ | ⟨h, h'⟩
      · exact Or.inl ⟨h, (brk_off ⟨w, hwX⟩ q).1 h'⟩
      · exact Or.inr ⟨h, (brk_off ⟨w, hwX⟩ q).2 h'⟩
    have hfree : BrkFree (nf F) X q := by
      refine ⟨⟨w, hwX⟩, hab, hl, hr, ?_, brk_not_isQ ⟨w, hwX⟩ hB hqX⟩
      refine brk_unmatched hnd hd h3 hcard hm hab hS fun h => ?_
      have h1 : (1 - b) * (yUp (nf F) X - m 1) = 0 := by rw [e1] at h; linarith
      rcases mul_eq_zero.mp h1 with h1 | h1 <;> linarith
    refine ⟨hqX, brk_dest_off F hfree hs', fun p => ?_⟩
    have := brk_dest_off F hfree.flip (σ := -σ)
      (by rw [← Finset.image_insert]; exact brk_sgn_fl hs') p
    rw [← Finset.image_insert, brk_upPt_fl _ _ hσ] at this
    exact this

/-! ## The start and the end of the leg -/

private theorem brk_kind {G : Multiset P} {S : Finset P} (hk : pondKind G S = 4) :
    ¬ Matched G S ∧ (¬ ∃ T, IsAnchor G S T) ∧ (¬ ∃ u, IsQ S u) ∧ (¬ ∃ u, IsUp S u) ∧
      ∃ m, IsBrk S m := by
  unfold pondKind at hk
  split_ifs at hk <;>
    first
    | omega
    | exact ⟨by assumption, by assumption, by assumption, by assumption, by assumption⟩

/-- If the top row of the others is not mirror-symmetric, the breaking robot is the only top robot. -/
theorem brk_above {S : Finset P} {m : P} (hm : IsBrk S m) (hU : ¬ ∃ u, IsUp S u)
    (hB : ¬ Bsym (ax S) (S.erase m)) : ∀ v ∈ S.erase m, v 1 < m 1 := by
  have hmir : ∀ v ∈ top S, mir (ax S) v ∈ S := by
    intro v hv
    by_contra h
    obtain ⟨u, hu, hmax⟩ := ((top S).filter (fun p => mir (ax S) p ∉ S)).exists_max_image
      (fun p => |p 0 - ax S|) ⟨v, Finset.mem_filter.mpr ⟨hv, h⟩⟩
    obtain ⟨hu1, hu2⟩ := Finset.mem_filter.mp hu
    exact hU ⟨u, hu1, hu2, fun p hp hpm => hmax p (Finset.mem_filter.mpr ⟨hp, hpm⟩)⟩
  intro v hv
  by_contra hle
  have hle : m 1 ≤ v 1 := not_lt.mp hle
  have hvT : v 1 ≤ yT (S.erase m) := le_hi hv 1
  obtain ⟨w, hw, hwe⟩ := exists_hi ⟨v, hv⟩ 1
  have hwT : w 1 = yT (S.erase m) := hwe
  have hyT : yT S = yT (S.erase m) := by
    apply le_antisymm
    · obtain ⟨p, hp, hpe⟩ := exists_hi ⟨m, hm.1⟩ 1
      have hpe' : p 1 = yT S := hpe
      rw [← hpe']
      by_cases e : p = m
      · rw [e]; linarith
      · exact le_hi (Finset.mem_erase.mpr ⟨e, hp⟩) 1
    · rw [← hwT]; exact le_hi (Finset.mem_of_mem_erase hw) 1
  have key : ∀ z ∈ top (S.erase m), z 0 ≠ ax S ∧ mir (ax S) z ∈ S.erase m := by
    intro z hz
    obtain ⟨hzX, hzy⟩ := brk_top_mem hz
    have hzS := Finset.mem_of_mem_erase hzX
    have hz0 : z 0 ≠ ax S := by
      intro h
      have h1 := hm.2.2 z hzS h
      exact Finset.ne_of_mem_erase hzX (P_ext (h.trans hm.2.1.symm) (by linarith))
    refine ⟨hz0, Finset.mem_erase.mpr ⟨fun e => hz0 ?_, hmir z ?_⟩⟩
    · have h1 := ps_mir0 (ax S) z
      rw [e, hm.2.1] at h1; linarith
    · exact Finset.mem_filter.mpr ⟨hzS, by rw [hyT]; exact hzy⟩
  have hwt : w ∈ top (S.erase m) := Finset.mem_filter.mpr ⟨hw, hwT⟩
  obtain ⟨hw0, hwm⟩ := key w hwt
  apply hB
  refine ⟨Finset.one_lt_card.mpr ⟨w, hwt, mir (ax S) w,
    Finset.mem_filter.mpr ⟨hwm, by rw [ps_mir1]; exact hwT⟩, fun e => hw0 ?_⟩, key⟩
  have h1 := ps_mir0 (ax S) w
  rw [← e] at h1; linarith

private theorem brk_width {S : Finset P} (hk : kap (ax S) S ≠ 0) : wd S ≠ 0 := by
  intro hw
  apply hk
  unfold kap
  refine dite_eq_right ?_
  rintro ⟨u, hu⟩
  have hl : xL S ≤ u 0 := lo_le hu.1 0
  have hr : u 0 ≤ xR S := le_hi hu.1 0
  have hw' : xR S - xL S = 0 := hw
  apply hu.off_axis
  change u 0 = (xL S + xR S) / 2
  linarith

private theorem brk_measure (F : Multiset P) {n : ℕ} (c : Fin n → P)
    (hk : pondKind (nf F) (Finset.univ.image c) ≠ 4) : pondMeasure F c < n + 6 := by
  have hoff : offHeight (nf F) (Finset.univ.image c) ≤ n := by
    unfold offHeight
    split_ifs
    · refine (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans ?_)
      rw [Finset.card_univ, Fintype.card_fin]
    · exact Nat.zero_le _
  unfold pondMeasure
  split_ifs <;> omega

/-- `Cert.keep` and `Cert.next` for one robot `m` of class 4 whose leg to `D` keeps its target and ends
above the others, off the middle axis. -/
private theorem brk_core {F : Multiset P} {n : ℕ} {c : Fin n → P} {m : Fin n} {D : P}
    (hc : Function.Injective c) (hk : pondKind (nf F) (Finset.univ.image c) = 4)
    (hst : ∀ i b, ptgt F c i b = if i = m then D else c i)
    (hab : ∀ v ∈ (Finset.univ.image c).erase (c m), v 1 < D 1)
    (hD0 : D 0 ≠ ax (insert D ((Finset.univ.image c).erase (c m))))
    (hint : ∀ q ∈ segment ℝ (c m) D, q ≠ c m → q ≠ D → q ∉ (Finset.univ.image c).erase (c m) ∧
      (∀ p, pondDest F (insert q ((Finset.univ.image c).erase (c m))) p = if p = q then D else p) ∧
      ∀ p, pondDest F ((insert q ((Finset.univ.image c).erase (c m))).image flipEast) p =
        if p = flipEast q then flipEast D else p) :
    (∀ c', PInter F c c' → ∀ i b, ptgt F c' i b = ptgt F c i true) ∧
    ((∃ i, ptgt F c i true ≠ c i) → pondGood (fun i => ptgt F c i true) ∧
      pondMeasure F (fun i => ptgt F c i true) < pondMeasure F c) := by
  constructor
  · intro c' hI i b
    have hf : ∀ i, i ≠ m → c' i = c i := by
      intro i hi
      have hs := hI.1 i
      rw [hst i true, ite_eq_right hi, segment_same] at hs
      exact Set.mem_singleton_iff.mp hs
    have hseg : c' m ∈ segment ℝ (c m) D := by
      have hs := hI.1 m
      rwa [hst m true, ite_eq_left rfl] at hs
    have hnd : c' m ≠ D := by
      obtain ⟨j, hj⟩ := hI.2
      rw [hst j true] at hj
      by_cases he : j = m
      · rwa [ite_eq_left he, he] at hj
      · rw [ite_eq_right he] at hj
        exact (hj (hf j he)).elim
    have hcc : c' = Function.update c m (c' m) := by
      funext j
      by_cases hj : j = m
      · rw [hj, Function.update_self]
      · rw [Function.update_of_ne hj, hf j hj]
    by_cases hqm : c' m = c m
    · rw [hqm, Function.update_eq_self] at hcc
      rw [hcc, hst i b, hst i true]
    · obtain ⟨hq, h1, h2⟩ := hint _ hseg hqm hnd
      have hinj : Function.Injective c' := by rw [hcc]; exact ps_inj_update hc m hq
      have himg : Finset.univ.image c' =
          insert (c' m) ((Finset.univ.image c).erase (c m)) := by
        conv_lhs => rw [hcc]
        exact ps_img_update hc m _
      rw [brk_ptgt hinj himg rfl h1 h2 i b, hst i true]
      by_cases hi : i = m
      · rw [ite_eq_left hi, ite_eq_left hi]
      · rw [ite_eq_right hi, ite_eq_right hi, hf i hi]
  · intro _
    have hcc : (fun i => ptgt F c i true) = Function.update c m D := by
      funext j
      rw [hst j true]
      by_cases hj : j = m
      · rw [ite_eq_left hj, hj, Function.update_self]
      · rw [ite_eq_right hj, Function.update_of_ne hj]
    have hinj : Function.Injective (Function.update c m D) :=
      ps_inj_update hc m fun h => lt_irrefl _ (hab D h)
    have himg := ps_img_update hc m D
    rw [hcc]
    refine ⟨⟨hinj, by rw [himg]; exact brk_kap_ne hab hD0⟩, ?_⟩
    have hU : ∃ u, IsUp (insert D ((Finset.univ.image c).erase (c m))) u :=
      ⟨D, brk_isUp hab hD0⟩
    have hlt := brk_measure F (Function.update c m D) (by
      rw [himg]
      unfold pondKind
      split_ifs <;> omega)
    have hcm : pondMeasure F c = n + 6 := by
      unfold pondMeasure
      rw [hk]
      simp
    rw [hcm]; exact hlt

/-- **Obligation 9 of the design**: `Cert.keep` and `Cert.next` in class 4, the breaking robot. -/
theorem phaseObl_four : PhaseObl 4 := by
  intro F n hF hNF h3 _ hn c hG hk
  obtain ⟨hc, hkap⟩ := hG
  obtain ⟨hM, -, hnQ, hU, u, hu⟩ := brk_kind hk
  obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp hu.1
  have hσ : axSide (Finset.univ.image c) (c m 0) = 1 ∨
      axSide (Finset.univ.image c) (c m 0) = -1 := by
    rw [brk_axSide_on hkap hu.2.1]; exact brk_kap_val hkap
  have hw := brk_width hkap
  have hfl := brk_axSide_fl hkap hu.2.1
  by_cases hB : Bsym (ax (Finset.univ.image c)) ((Finset.univ.image c).erase (c m))
  · obtain ⟨h1, h2, h3⟩ := brk_leg_q F hw hu.1 hu.2.1 hB hσ
    refine brk_core hc hk (brk_ptgt hc rfl rfl (brk_dest_sym F hu hB hnQ) fun p => ?_) h1 h2 h3
    have hB' : Bsym (ax ((Finset.univ.image c).image flipEast))
        (((Finset.univ.image c).image flipEast).erase (flipEast (c m))) := by
      rw [ps_ax_fl, ← Finset.image_erase ps_fl_inj, ps_Bsym_fl]; exact hB
    have hnQ' : ¬ ∃ u, IsQ ((Finset.univ.image c).image flipEast) u := by
      rintro ⟨v, hv⟩
      obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp hv.1
      exact hnQ ⟨z, (ps_IsQ_fl _ _).mp hv⟩
    rw [brk_dest_sym F ((ps_IsBrk_fl _ _).mpr hu) hB' hnQ', hfl, brk_qPt_fl]
  · have hab := brk_above hu hU hB
    have hGc : (nf F).card = n := (card_of_isNF hNF).trans hn
    obtain ⟨⟨ρ, hρ, hGρ⟩, hd, -⟩ := hNF
    have hSc : (Finset.univ.image c).card = n := by
      rw [Finset.card_image_of_injective _ hc, Finset.card_univ, Fintype.card_fin]
    have hXc : ((Finset.univ.image c).erase (c m)).card + 1 = (nf F).card := by
      rw [Finset.card_erase_of_mem hu.1]; omega
    have hins := Finset.insert_erase hu.1
    have hX : ((Finset.univ.image c).erase (c m)).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨hL, hR, hax⟩ := brk_axis hX (m := c m) (by rw [hins]; exact hu.2.1)
    have haxS : ax ((Finset.univ.image c).erase (c m)) = ax (Finset.univ.image c) :=
      hax.trans hu.2.1
    have hwX : 0 < wd ((Finset.univ.image c).erase (c m)) := by
      have h1 : xL (insert (c m) ((Finset.univ.image c).erase (c m))) =
          min (c m 0) (xL ((Finset.univ.image c).erase (c m))) := brk_lo_insert hX _ 0
      have h2 : xR (insert (c m) ((Finset.univ.image c).erase (c m))) =
          max (c m 0) (xR ((Finset.univ.image c).erase (c m))) := brk_hi_insert hX _ 0
      rw [hins, min_eq_right hL] at h1
      rw [hins, max_eq_right hR] at h2
      have h3 := ps_wd_pos hw hu.1
      unfold wd at h3 ⊢
      rw [← h1, ← h2]; exact h3
    obtain ⟨r, hr, hsim⟩ := hρ
    have hnd : (nf F).Nodup := by
      rw [hGρ]
      refine hF.map fun x y e => ?_
      have h1 := hsim x y
      rw [e, dist_self] at h1
      exact dist_eq_zero.mp ((mul_eq_zero.mp h1.symm).resolve_left hr.ne')
    have hfree : BrkFree (nf F) ((Finset.univ.image c).erase (c m)) (c m) := by
      obtain ⟨v, hv⟩ := hX
      have h1 : yB ((Finset.univ.image c).erase (c m)) ≤ v 1 := lo_le hv 1
      have h2 := hab v hv
      refine ⟨⟨v, hv⟩, hab, by linarith, by linarith, by rw [hins]; exact hM, ?_⟩
      rw [hins]; exact fun h => hnQ ⟨_, h⟩
    obtain ⟨h1, h2, h4⟩ := brk_leg_up (F := F) hnd hd (by omega) hXc hwX hax.symm hab
      (by rw [hins]; exact hM) (by rw [haxS]; exact hB) hσ
    refine brk_core hc hk (brk_ptgt hc rfl rfl (fun p => ?_) fun p => ?_) h1 h2 h4
    · have := brk_dest_on F hfree (by rw [hins]; exact hu.2.1) (by rw [hins]; exact hB) p
      rwa [hins] at this
    · have := brk_dest_on F hfree.flip
        (by rw [← Finset.image_insert, hins, ps_fl0, ps_ax_fl, hu.2.1])
        (by rw [← Finset.image_insert, hins, ps_ax_fl, ps_Bsym_fl]; exact hB) p
      rw [← Finset.image_insert, hins, hfl, brk_upPt_fl _ _ hσ] at this
      exact this

end PondDesign

end MobilityMatters.Survey.PatternFormation.OneAxisAPF
