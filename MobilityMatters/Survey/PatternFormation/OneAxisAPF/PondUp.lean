module

public import MobilityMatters.Survey.PatternFormation.OneAxisAPF.PondDesign
public import MobilityMatters.Survey.PatternFormation.OneAxisAPF.PodAgreeFinal
public import MobilityMatters.Survey.PatternFormation.OneAxisAPF.PodStart

@[expose] public section

/-!
# The serialised one-axis rule: the leg to `upPt` (`PhaseObl 3` and `PhaseObl 5`)

Hub task 6950, obligation 8 of the design in `PondDesign.lean` (hub task 6924).  The rule is **our own
(repaired) program in the spirit of Algorithm Pond** ([Flocchini2008Arbitrary] §5.2, pp. 425-434),
*not* the printed one.  No survey row is booked here.

**The leg.**  A top robot `u` goes to the corner `Q = upPt G X σ` of the anchored region over the
other robots `X`, on the side `σ`.  `UpLeg G X u σ` collects what is needed of the start of the leg.
At every point `q` strictly inside the leg (`upLeg_mid`):
* `q` is above all robots of `X`, and strictly on the side `σ` of the middle axis, so it is the robot
  of class 3 (`IsUp`) and keeps the target `Q`;
* the heights are not matched: only the height of `Q` completes the heights of `X`, and `q` has that
  height only if `u` has it, and then the start was matched already;
* there is no anchor: the anchored region is an intersection of half-planes with `Q` on the
  boundary of each, so it is entered at `Q` or the start was in it;
* class 2 is not entered: if `q` were closer to the axis than half of every other robot off the
  axis, it would be inside the horizontal range of `X`, the axis would be that of the start, and `u`
  was at least as close to it.  So `u` was in class 2 already, or on the axis below a symmetric row.
At `Q` the mover is the anchor of class 1 (`upLeg_end`).

`UpLeg` allows a start on the middle axis, for `PhaseObl 4`: see `UpLeg.of_axis`.

| Source | Lean name | Status |
| --- | --- | --- |
| own program, class 3 of `pondDest` | `phaseObl_three : PhaseObl 3` | PROVED (no hypothesis) |
| own program, class 5 of `pondDest` | `phaseObl_five : PhaseObl 5` | PROVED (no hypothesis) |
| own program, inner points of a leg to `upPt` | `upLeg_mid` | PROVED (hypotheses: `UpLeg` and an inner point) |
| own program, end of a leg to `upPt` | `upLeg_end` | PROVED (hypothesis: `UpLeg`) |
| own program, the batch of one robot going to `upPt` | `upLeg_batch` | PROVED (hypotheses: `UpLeg`, distinct positions, the targets at the start of the batch) |
| own program, starts of a leg | `UpLeg.of_top`, `UpLeg.of_axis` | PROVED (hypotheses: a top robot, the classes 0 to 2 excluded, and those named in the statements) |
| own program, targets in class 3 | `UpClass.dest`, `UpClass.ptgt_eq` | PROVED (hypothesis: `UpClass`) |

**Hypotheses of `PhaseObl`** (`PondDesign.lean`): `F.Nodup`, `IsNF F (nf F)`, `3 ≤ n`, `Odd n`,
`F.card = n`, `pondGood c` and the class of `c`.  `Odd n` is not used.

**Import closure**: 66 files (hub task 7787, `scripts/check_closure.py` counts 67
including this file; the `Shared.DupAgIskapUnique` import is dropped, so it is back at the
pre-#7778 figure). The shared facts `up_eq_or_mir`, `up_IsKap_unique` and `up_noAxis` are
thin applications of the `pondDesign_…` lemmas proved in `PondDesign.lean`.
-/

namespace MobilityMatters.Survey.PatternFormation.OneAxisAPF

open Classical MobilityMatters.Plane

namespace PondDesign

open Pod

/-! ## Points and extents -/

private theorem up_pt0 (x y : ℝ) : pt x y 0 = x := Pod.pt_apply0 x y

private theorem up_pt1 (x y : ℝ) : pt x y 1 = y := Pod.pt_apply1 x y

private theorem up_fl_pt (x y : ℝ) : flipEast (pt x y) = pt (-x) y :=
  P_ext (by rw [af_fl0, up_pt0, up_pt0]) (by rw [af_fl1, up_pt1, up_pt1])

private theorem up_hi_ins {X : Finset P} (hX : X.Nonempty) (u : P) (i : Fin 2) :
    hi i (insert u X) = max (u i) (hi i X) := by
  apply ps_hi_eq
  · rcases le_total (u i) (hi i X) with h | h
    · obtain ⟨p, hp, e⟩ := exists_hi hX i
      exact ⟨p, Finset.mem_insert_of_mem hp, by rw [max_eq_right h, e]⟩
    · exact ⟨u, Finset.mem_insert_self _ _, (max_eq_left h).symm⟩
  · intro p hp
    rcases Finset.mem_insert.mp hp with h | h
    · rw [h]; exact le_max_left _ _
    · exact (le_hi h i).trans (le_max_right _ _)

private theorem up_lo_ins {X : Finset P} (hX : X.Nonempty) (u : P) (i : Fin 2) :
    lo i (insert u X) = min (u i) (lo i X) := by
  apply ps_lo_eq
  · rcases le_total (u i) (lo i X) with h | h
    · exact ⟨u, Finset.mem_insert_self _ _, (min_eq_left h).symm⟩
    · obtain ⟨p, hp, e⟩ := exists_lo hX i
      exact ⟨p, Finset.mem_insert_of_mem hp, by rw [min_eq_right h, e]⟩
  · intro p hp
    rcases Finset.mem_insert.mp hp with h | h
    · rw [h]; exact min_le_left _ _
    · exact (min_le_right _ _).trans (lo_le h i)

private theorem up_yT_ins {X : Finset P} (hX : X.Nonempty) (u : P) :
    yT (insert u X) = max (u 1) (yT X) := up_hi_ins hX u 1

private theorem up_yB_ins {X : Finset P} (hX : X.Nonempty) (u : P) :
    yB (insert u X) = min (u 1) (yB X) := up_lo_ins hX u 1

private theorem up_ax_ins {X : Finset P} (hX : X.Nonempty) (u : P) :
    ax (insert u X) = (min (u 0) (xL X) + max (u 0) (xR X)) / 2 := by
  have h1 : xL (insert u X) = min (u 0) (xL X) := up_lo_ins hX u 0
  have h2 : xR (insert u X) = max (u 0) (xR X) := up_hi_ins hX u 0
  unfold ax; rw [h1, h2]

private theorem up_BT {X : Finset P} (hX : X.Nonempty) : yB X ≤ yT X := by
  obtain ⟨z, hz⟩ := hX
  have h1 : yB X ≤ z 1 := lo_le hz 1
  have h2 : z 1 ≤ yT X := le_hi hz 1
  exact h1.trans h2

private theorem up_LR {X : Finset P} (hX : X.Nonempty) : xL X ≤ xR X := by
  obtain ⟨z, hz⟩ := hX
  have h1 : xL X ≤ z 0 := lo_le hz 0
  have h2 : z 0 ≤ xR X := le_hi hz 0
  exact h1.trans h2

private theorem up_flat {X : Finset P} (h : yB X = yT X) {v : P} (hv : v ∈ X) : v 1 = yT X := by
  have h1 : yB X ≤ v 1 := lo_le hv 1
  have h2 : v 1 ≤ yT X := le_hi hv 1
  linarith

/-- The height `yUp` over the bottom of `X`: above `X`, and the only one completing the heights. -/
private theorem up_height {G : Multiset P} {X : Finset P} (h2 : 2 ≤ X.card)
    (r0 : 0 < ratY G (G.card - 2)) (r1 : ratY G (G.card - 2) < 1) :
    yT X - yB X < yUp G X - yB X ∧
      yT X - yB X ≤ ratY G (G.card - 2) * (yUp G X - yB X) ∧
      (yB X < yT X → ratY G (G.card - 2) * (yUp G X - yB X) = yT X - yB X) := by
  have hX : X.Nonempty := Finset.card_pos.mp (by omega)
  unfold yUp
  by_cases h : yB X < yT X
  · rw [ite_eq_left h]
    have e : ratY G (G.card - 2) * (yB X + (yT X - yB X) / ratY G (G.card - 2) - yB X) =
        yT X - yB X := by
      rw [add_sub_cancel_left]; exact mul_div_cancel₀ _ r0.ne'
    refine ⟨?_, e.ge, fun _ => e⟩
    rw [add_sub_cancel_left, lt_div_iff₀ r0]
    nlinarith
  · have hE : yB X = yT X := le_antisymm (up_BT hX) (not_lt.mp h)
    obtain ⟨p, hp, q, hq, hne⟩ := Finset.one_lt_card.mp h2
    have hx : p 0 ≠ q 0 := fun e => hne (P_ext e (by rw [up_flat hE hp, up_flat hE hq]))
    have a1 : xL X ≤ p 0 := lo_le hp 0
    have a2 : p 0 ≤ xR X := le_hi hp 0
    have a3 : xL X ≤ q 0 := lo_le hq 0
    have a4 : q 0 ≤ xR X := le_hi hq 0
    have hw : 0 < wd X := by
      unfold wd
      rcases lt_or_gt_of_ne hx with g | g <;> linarith
    rw [ite_eq_right h]
    refine ⟨by linarith, ?_, fun g => absurd g h⟩
    have : 0 ≤ ratY G (G.card - 2) * (yT X + wd X - yB X) := mul_nonneg r0.le (by linarith)
    linarith

/-! ## The exchange of East and West -/

private theorem up_Matched_fl (G : Multiset P) (S : Finset P) :
    Matched G (S.image flipEast) ↔ Matched G S := by
  unfold Matched tH
  simp only [forall_img, af_fl1, af_rk, af_yB, af_yT, af_fl_inj.eq_iff]

private theorem up_IsAnchor_fl (G : Multiset P) (S : Finset P) (T : P) :
    IsAnchor G (S.image flipEast) (flipEast T) ↔ IsAnchor G S T := by
  unfold IsAnchor IsTopU
  rw [← Finset.image_erase af_fl_inj]
  simp only [af_mem, forall_img, ne_eq, af_fl_inj.eq_iff, af_yT, af_yB, af_xR, af_xL, af_fl0, af_fl1]
  constructor
  · rintro ⟨h1, h2, h3 | h3⟩
    · exact ⟨h1, h2, Or.inr (by linarith)⟩
    · exact ⟨h1, h2, Or.inl (by linarith)⟩
  · rintro ⟨h1, h2, h3 | h3⟩
    · exact ⟨h1, h2, Or.inr (by linarith)⟩
    · exact ⟨h1, h2, Or.inl (by linarith)⟩

private theorem up_IsUp_fl (S : Finset P) (u : P) :
    IsUp (S.image flipEast) (flipEast u) ↔ IsUp S u := by
  unfold IsUp
  simp only [af_top, af_mem, forall_img, af_ax, af_mir, af_fl0, af_nsub]

private theorem up_upPt_fl (G : Multiset P) (X : Finset P) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    upPt G (X.image flipEast) (-σ) = flipEast (upPt G X σ) := by
  have hy : yUp G (X.image flipEast) = yUp G X := by
    unfold yUp; rw [af_yB, af_yT, af_wd]
  unfold upPt
  rw [hy, up_fl_pt, af_yB, af_xR, af_xL]
  congr 1
  rcases hσ with h | h <;> rw [h]
  · rw [ite_eq_right (by norm_num), ite_eq_left (by norm_num)]; ring
  · rw [ite_eq_left (by norm_num), ite_eq_right (by norm_num)]; ring

private theorem up_eq_or_mir {a : ℝ} {u v : P} (h1 : u 1 = v 1) (h : |u 0 - a| = |v 0 - a|) :
    u = v ∨ mir a v = u :=
  pondDesign_eq_or_mir h1 h

private theorem up_IsUp_unique {S : Finset P} {u v : P} (h1 : IsUp S u) (h2 : IsUp S v) : u = v := by
  have hu := Finset.mem_filter.mp h1.1
  have hv := Finset.mem_filter.mp h2.1
  rcases up_eq_or_mir (hu.2.trans hv.2.symm)
    (le_antisymm (h2.2.2 u h1.1 h1.2.1) (h1.2.2 v h2.1 h2.2.1)) with h | h
  · exact h
  · exact absurd (h ▸ hu.1) h2.2.1

private theorem up_mir_axis {a : ℝ} {v : P} (h : v 0 = a) : mir a v = v :=
  P_ext (by rw [ps_mir0, h]; ring) (ps_mir1 a v)

/-! ## The class of the mover on the leg -/

/-- `S` is in class 3 with the mover `w`, which is on the side `σ` of the middle axis. -/
structure UpClass (G : Multiset P) (S : Finset P) (w : P) (σ : ℝ) : Prop where
  unmatched : ¬ Matched G S
  noAnchor : ¬ ∃ T, IsAnchor G S T
  noQ : ¬ ∃ v, IsQ S v
  isUp : IsUp S w
  sgn : σ = 1 ∨ σ = -1
  side : 0 < σ * (w 0 - ax S)

/-- `UpClass` under the exchange of East and West. -/
theorem UpClass.flip {G : Multiset P} {S : Finset P} {w : P} {σ : ℝ} (C : UpClass G S w σ) :
    UpClass G (S.image flipEast) (flipEast w) (-σ) where
  unmatched := fun h => C.unmatched ((up_Matched_fl G S).mp h)
  noAnchor := fun h => C.noAnchor ((af_exists _ _ (up_IsAnchor_fl G S)).mp h)
  noQ := fun h => C.noQ ((af_exists _ _ (af_IsQ S)).mp h)
  isUp := (up_IsUp_fl S w).mpr C.isUp
  sgn := by rcases C.sgn with h | h <;> rw [h] <;> norm_num
  side := by have := C.side; rw [af_fl0, af_ax]; linarith

/-- In class 3 the mover goes to `upPt` on its side, and nobody else moves. -/
theorem UpClass.dest {G : Multiset P} {S : Finset P} {w : P} {σ : ℝ} (C : UpClass G S w σ) (p : P) :
    destNF G S p = if p = w then upPt G (S.erase w) σ else p := by
  have h : ∃ u, IsUp S u := ⟨w, C.isUp⟩
  have e : choose h = w := up_IsUp_unique (choose_spec h) C.isUp
  have hs : axSide S (w 0) = σ := by
    have h0 := C.side
    unfold axSide PondDesign.side
    rcases C.sgn with h | h <;> rw [h] at h0 ⊢
    · rw [ite_eq_left (by linarith)]
    · rw [ite_eq_right (by linarith), ite_eq_left (by linarith)]
  have hm : pondMove G S = some (w, upPt G (S.erase w) σ) := by
    unfold pondMove
    rw [dite_eq_right C.noAnchor, dite_eq_right C.noQ, dite_eq_left h, e, hs]
  unfold destNF
  rw [ite_eq_right C.unmatched, hm]

/-- The global targets, from the rule in both East-agreeing readings. -/
private theorem up_ptgt {F : Multiset P} {n : ℕ} {c : Fin n → P} (hc : Function.Injective c)
    {i : Fin n} {Q : P}
    (h1 : ∀ p, destNF (nf F) (Finset.univ.image c) p = if p = c i then Q else p)
    (h2 : ∀ p, destNF (nf F) ((Finset.univ.image c).image flipEast) p =
      if p = flipEast (c i) then flipEast Q else p) (j : Fin n) (b : Bool) :
    ptgt F c j b = if j = i then Q else c j := by
  cases b
  · show flipEast (destNF (nf F) ((Finset.univ.image c).image flipEast) (flipEast (c j))) = _
    rw [h2]
    by_cases e : j = i
    · rw [e, ite_eq_left rfl, ite_eq_left rfl, flipEast_flipEast]
    · rw [ite_eq_right (fun g => e (hc (af_fl_inj g))), ite_eq_right e, flipEast_flipEast]
  · show destNF (nf F) (Finset.univ.image c) (c j) = _
    rw [h1]
    by_cases e : j = i
    · rw [e, ite_eq_left rfl, ite_eq_left rfl]
    · rw [ite_eq_right (fun g => e (hc g)), ite_eq_right e]

/-- In class 3 the global targets do not depend on the East bit. -/
theorem UpClass.ptgt_eq {F : Multiset P} {n : ℕ} {c : Fin n → P} (hc : Function.Injective c)
    {i : Fin n} {σ : ℝ} (C : UpClass (nf F) (Finset.univ.image c) (c i) σ) (j : Fin n) (b : Bool) :
    ptgt F c j b =
      if j = i then upPt (nf F) ((Finset.univ.image c).erase (c i)) σ else c j := by
  refine up_ptgt hc C.dest (fun p => ?_) j b
  rw [C.flip.dest, ← Finset.image_erase af_fl_inj, up_upPt_fl _ _ C.sgn]

/-! ## The start of a leg -/

/-- What a leg of `u` to `upPt G X σ` over the other robots `X` needs of its start `insert u X`: `u` is
a top robot, on the side `σ` of the middle axis or on it; the heights are not matched, `u` is not
an anchor (`far`) and not leaving the axis (`notQ`), and if `u` is on the axis then the top row of
`X` is not symmetric. -/
structure UpLeg (G : Multiset P) (X : Finset P) (u : P) (σ : ℝ) : Prop where
  two : 2 ≤ X.card
  card : G.card = X.card + 1
  rpos : 0 < ratY G (G.card - 2)
  rlt : ratY G (G.card - 2) < 1
  sgn : σ = 1 ∨ σ = -1
  notMem : u ∉ X
  top : yT X ≤ u 1
  side : 0 ≤ σ * (u 0 - ax (insert u X))
  unmatched : ¬ Matched G (insert u X)
  far : yT X - yB X ≤ ratY G (G.card - 2) * (u 1 - yB X) →
    σ * u 0 < (if 0 < σ then xR X else -xL X) + (u 1 - yB X)
  notQ : ¬ IsQ (insert u X) u
  onAxis : u 0 = ax (insert u X) → ¬ Bsym (ax (insert u X)) X

/-- `UpLeg` under the exchange of East and West. -/
theorem UpLeg.flip {G : Multiset P} {X : Finset P} {u : P} {σ : ℝ} (L : UpLeg G X u σ) :
    UpLeg G (X.image flipEast) (flipEast u) (-σ) := by
  have e : insert (flipEast u) (X.image flipEast) = (insert u X).image flipEast :=
    (Finset.image_insert _ _ _).symm
  have hc : (X.image flipEast).card = X.card := Finset.card_image_of_injective _ af_fl_inj
  refine ⟨by rw [hc]; exact L.two, by rw [hc]; exact L.card, L.rpos, L.rlt, ?_,
    fun h => L.notMem (af_mem.mp h), by rw [af_yT, af_fl1]; exact L.top, ?_, ?_, ?_, ?_, ?_⟩
  · rcases L.sgn with h | h <;> rw [h] <;> norm_num
  · have := L.side; rw [e, af_fl0, af_ax]; linarith
  · rw [e, up_Matched_fl]; exact L.unmatched
  · rw [af_yT, af_yB, af_fl1, af_fl0, af_xR, af_xL, neg_neg]
    intro h
    have := L.far h
    rcases L.sgn with g | g <;> rw [g] at this ⊢
    · rw [ite_eq_left (by norm_num)] at this
      rw [ite_eq_right (by norm_num)]; linarith
    · rw [ite_eq_right (by norm_num)] at this
      rw [ite_eq_left (by norm_num)]; linarith
  · rw [e, af_IsQ]; exact L.notQ
  · rw [e, af_ax, af_fl0, af_Bsym]
    exact fun h => L.onAxis (neg_injective h)

/-- `Matched` reads a robot outside `X` only through its height. -/
private theorem up_matched_congr {G : Multiset P} {X : Finset P} (hX : X.Nonempty) {u q : P}
    (hu : u ∉ X) (hq : q ∉ X) (e : u 1 = q 1) (hM : Matched G (insert q X)) :
    Matched G (insert u X) := by
  have hT : yT (insert u X) = yT (insert q X) := by rw [up_yT_ins hX, up_yT_ins hX, e]
  have hB : yB (insert u X) = yB (insert q X) := by rw [up_yB_ins hX, up_yB_ins hX, e]
  have hr : ∀ p, rk (insert u X) p = rk (insert q X) p := by
    intro p
    unfold rk
    rw [Finset.filter_insert, Finset.filter_insert, e]
    split_ifs
    · rw [Finset.card_insert_of_notMem (fun h => hu (Finset.mem_filter.mp h).1),
        Finset.card_insert_of_notMem (fun h => hq (Finset.mem_filter.mp h).1)]
    · rfl
  have hqm := Finset.mem_insert_self q X
  refine ⟨fun p hp p' hp' h => ?_, fun p hp => ?_⟩
  · rcases Finset.mem_insert.mp hp with g | g <;> rcases Finset.mem_insert.mp hp' with g' | g'
    · rw [g, g']
    · refine absurd ?_ hq
      rw [hM.1 q hqm p' (Finset.mem_insert_of_mem g') (by rw [← e, ← g, h])]; exact g'
    · refine absurd ?_ hq
      rw [hM.1 q hqm p (Finset.mem_insert_of_mem g) (by rw [← e, ← g', h])]; exact g
    · exact hM.1 p (Finset.mem_insert_of_mem g) p' (Finset.mem_insert_of_mem g') h
  · have ht : ∀ k, tH G (insert u X) k = tH G (insert q X) k := fun k => by unfold tH; rw [hT, hB]
    rw [ht, hr]
    rcases Finset.mem_insert.mp hp with g | g
    · have hk : rk (insert q X) p = rk (insert q X) q := by unfold rk; rw [g, e]
      rw [hk, g, e]; exact hM.2 q hqm
    · exact hM.2 p (Finset.mem_insert_of_mem g)

/-! ## Inner points of a leg -/

/-- The inner points of a leg to the East. -/
private theorem up_east {G : Multiset P} {X : Finset P} {u q : P} (L : UpLeg G X u 1) {t : ℝ}
    (t0 : 0 < t) (t1 : t < 1) (h0 : q 0 = u 0 + t * (upPt G X 1 0 - u 0))
    (h1 : q 1 = u 1 + t * (upPt G X 1 1 - u 1)) : UpClass G (insert q X) q 1 := by
  have hX : X.Nonempty := Finset.card_pos.mp (by have := L.two; omega)
  have hBT := up_BT hX
  have hLR := up_LR hX
  obtain ⟨hhD, -, hcapE⟩ := up_height L.two L.rpos L.rlt
  have e0 : upPt G X 1 0 = xR X + (yUp G X - yB X) := by
    unfold upPt; rw [up_pt0, ite_eq_left one_pos]
  have e1 : upPt G X 1 1 = yB X + (yUp G X - yB X) := by
    unfold upPt; rw [up_pt1]; ring
  rw [e0] at h0
  rw [e1] at h1
  generalize yUp G X - yB X = h at h0 h1 hhD hcapE
  have s1 : 0 < 1 - t := by linarith
  have rpos := L.rpos
  have htop := L.top
  have habove : yT X < q 1 := by
    nlinarith [mul_pos t0 (show 0 < yB X + h - yT X by linarith),
      mul_nonneg s1.le (show 0 ≤ u 1 - yT X by linarith)]
  have hab : ∀ v ∈ X, v 1 < q 1 := fun v hv => by
    have : v 1 ≤ yT X := le_hi hv 1
    linarith
  have hqX : q ∉ X := fun g => lt_irrefl _ (hab q g)
  have axu := up_ax_ins hX u
  have axq := up_ax_ins hX q
  have hside : ax (insert u X) ≤ u 0 := by have := L.side; linarith
  have huL : xL X ≤ u 0 := by
    by_contra hc
    have hc := not_le.mp hc
    rw [axu, min_eq_left hc.le, max_eq_right (by linarith)] at hside
    linarith
  have hqL : xL X < q 0 := by
    nlinarith [mul_pos t0 (show 0 < xR X + h - xL X by linarith),
      mul_nonneg s1.le (show 0 ≤ u 0 - xL X by linarith)]
  have hqR : q 0 ≤ xR X → u 0 < q 0 ∧ ax (insert q X) = ax X ∧ ax (insert u X) = ax X := by
    intro hq
    have hu : u 0 < q 0 := by
      by_contra hc
      have hc := not_lt.mp hc
      have g1 : xR X + h - u 0 ≤ 0 := by
        by_contra hh
        nlinarith [mul_pos t0 (not_le.mp hh)]
      nlinarith [mul_nonneg s1.le (show 0 ≤ u 0 - (xR X + h) by linarith)]
    refine ⟨hu, ?_, ?_⟩
    · rw [axq, min_eq_right hqL.le, max_eq_right hq]; rfl
    · rw [axu, min_eq_right huL, max_eq_right (by linarith)]; rfl
  have hside' : ax (insert q X) < q 0 := by
    rcases le_or_gt (q 0) (xR X) with hq | hq
    · obtain ⟨a, b, c⟩ := hqR hq
      rw [b, ← c]; linarith
    · rw [axq, min_eq_right hqL.le, max_eq_left hq.le]; linarith
  refine ⟨fun hM => ?_, ?_, ?_, ⟨ps_mem_top_above hab, ps_mir_notin hside'.ne' hab,
    fun v hv _ => by rw [ps_top_above hab v hv]⟩, Or.inl rfl, by linarith⟩
  · -- the heights are not matched
    obtain ⟨p, hp, hpe⟩ := exists_hi hX 1
    have hpT : p 1 = yT X := hpe
    have hD : yB X < yT X := by
      refine lt_of_le_of_ne hBT fun e => ?_
      obtain ⟨a, ha, b, hb, hne⟩ := Finset.one_lt_card.mp L.two
      exact hne (hM.1 a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb)
        (by rw [up_flat e ha, up_flat e hb]))
    have hrk : rk (insert q X) p = G.card - 2 := by
      have hf : (insert q X).filter (fun v => v 1 < p 1) = X.erase p := by
        ext v
        rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨g | g, hl⟩
          · rw [g] at hl; exact absurd hl (not_lt.mpr (hab p hp).le)
          · exact ⟨fun e => by rw [e] at hl; exact lt_irrefl _ hl, g⟩
        · rintro ⟨hne, hv⟩
          have hle : v 1 ≤ yT X := le_hi hv 1
          exact ⟨Or.inr hv, lt_of_le_of_ne (by rw [hpT]; exact hle) fun e =>
            hne (hM.1 v (Finset.mem_insert_of_mem hv) p (Finset.mem_insert_of_mem hp) e)⟩
      unfold rk
      rw [hf, Finset.card_erase_of_mem hp, L.card]; omega
    have hpM := hM.2 p (Finset.mem_insert_of_mem hp)
    rw [hrk] at hpM
    unfold tH at hpM
    rw [up_yB_ins hX, up_yT_ins hX, min_eq_right (by linarith), max_eq_left habove.le, hpT] at hpM
    have hE := hcapE hD
    have hq1 : q 1 = yB X + h := mul_left_cancel₀ rpos.ne' (by linarith)
    have hu1 : u 1 = q 1 := by
      apply mul_left_cancel₀ s1.ne'
      rw [hq1] at h1 ⊢
      linarith
    exact L.unmatched (up_matched_congr hX L.notMem hqX hu1 hM)
  · -- there is no anchor
    rintro ⟨T, hT⟩
    have hTq : T = q := by
      rcases Finset.mem_insert.mp hT.1.1 with g | g
      · exact g
      · exact absurd (hT.1.2 q (Finset.mem_insert_self _ _) (fun e => hqX (by rw [e]; exact g)))
          (not_lt.mpr (hab T g).le)
    rw [hTq] at hT
    obtain ⟨-, hc, hf⟩ := hT
    rw [Finset.erase_insert hqX] at hc hf
    have hbe : xR X + (q 1 - yB X) ≤ q 0 := hf.resolve_right (fun g => by linarith)
    have h2 : xR X + (u 1 - yB X) ≤ u 0 := by
      by_contra hn
      nlinarith [mul_pos s1 (show 0 < xR X + (u 1 - yB X) - u 0 by linarith [not_le.mp hn])]
    have h3 : yT X - yB X ≤ ratY G (G.card - 2) * (u 1 - yB X) := by
      rcases hBT.lt_or_eq with hD | hD
      · have hE := hcapE hD
        have g1 : h ≤ q 1 - yB X := by
          by_contra hn
          nlinarith [mul_pos rpos (sub_pos.mpr (not_le.mp hn))]
        have g2 : h ≤ u 1 - yB X := by
          by_contra hn
          nlinarith [mul_pos s1 (sub_pos.mpr (not_le.mp hn))]
        have := mul_le_mul_of_nonneg_left g2 rpos.le
        linarith
      · have : 0 ≤ ratY G (G.card - 2) * (u 1 - yB X) := mul_nonneg rpos.le (by linarith)
        linarith
    have h4 := L.far h3
    rw [ite_eq_left one_pos] at h4
    linarith
  · -- class 2 is not entered
    rintro ⟨v, hv⟩
    have hvq : v = q := by
      by_contra hne
      have h2 := hv.2.2.2.1
      rw [Finset.erase_insert_of_ne (Ne.symm hne)] at h2
      have g := ps_top_above (R := X.erase v) (p := q) (fun w hw => hab w (Finset.mem_of_mem_erase hw))
      have : (top (insert q (X.erase v))).card ≤ 1 :=
        Finset.card_le_one.mpr (fun a ha b hb => (g a ha).trans (g b hb).symm)
      omega
    rw [hvq] at hv
    obtain ⟨-, -, hvt, hvB⟩ := hv
    rw [Finset.erase_insert hqX] at hvt hvB
    have hq : q 0 ≤ xR X := by
      obtain ⟨w, hw⟩ : (top X).Nonempty := Finset.card_pos.mp (by have := hvB.1; omega)
      obtain ⟨hw0, hwm⟩ := hvB.2 w hw
      have hwX := (Finset.mem_filter.mp hw).1
      have g1 := theta_le hwX hw0
      have g2 : w 0 ≤ xR X := le_hi hwX 0
      have g3 : mir (ax (insert q X)) w 0 ≤ xR X := le_hi hwm 0
      rw [ps_mir0] at g3
      rw [abs_of_pos (by linarith)] at hvt
      rcases abs_cases (w 0 - ax (insert q X)) with ⟨g, g'⟩ | ⟨g, g'⟩ <;> rw [g] at g1 <;> linarith
    obtain ⟨hlt, a1, a2⟩ := hqR hq
    by_cases hu0 : u 0 = ax (insert u X)
    · exact L.onAxis hu0 (by rw [a2, ← a1]; exact hvB)
    · refine L.notQ ⟨Finset.mem_insert_self _ _, hu0, ?_, ?_⟩
      · rw [Finset.erase_insert L.notMem, a2, ← a1]
        rw [a2, ← a1] at hside
        rw [abs_of_pos (by linarith)] at hvt
        rw [abs_of_nonneg (by linarith)]
        linarith
      · rw [Finset.erase_insert L.notMem, a2, ← a1]; exact hvB

/-- Only the start of a leg can be at the height of a robot of `X`. -/
private theorem up_notMem {G : Multiset P} {X : Finset P} {u : P} {σ : ℝ} (L : UpLeg G X u σ) {q : P}
    (hq : q ∈ segment ℝ u (upPt G X σ)) (hqu : q ≠ u) : q ∉ X := by
  intro hX
  have hle : q 1 ≤ yT X := le_hi hX 1
  have hhD := (up_height L.two L.rpos L.rlt).1
  have e1 : upPt G X σ 1 = yUp G X := by unfold upPt; rw [up_pt1]
  have htop := L.top
  by_cases hqQ : q = upPt G X σ
  · rw [hqQ, e1] at hle; linarith
  · obtain ⟨t, t0, t1, -, h1⟩ := ps_seg hq hqu hqQ
    rw [e1] at h1
    nlinarith [mul_pos t0 (show 0 < yUp G X - yT X by linarith),
      mul_nonneg (show 0 ≤ 1 - t by linarith) (show 0 ≤ u 1 - yT X by linarith)]

/-- **Inner points of a leg to `upPt`**: the configuration is in class 3 with the same mover on the
same side.  In particular the leg never enters the classes 0, 1 and 2. -/
theorem upLeg_mid {G : Multiset P} {X : Finset P} {u : P} {σ : ℝ} (L : UpLeg G X u σ) {q : P}
    (hq : q ∈ segment ℝ u (upPt G X σ)) (hqu : q ≠ u) (hqQ : q ≠ upPt G X σ) :
    q ∉ X ∧ UpClass G (insert q X) q σ := by
  refine ⟨up_notMem L hq hqu, ?_⟩
  obtain ⟨t, t0, t1, e0, e1⟩ := ps_seg hq hqu hqQ
  rcases L.sgn with h | h
  · rw [h] at L e0 e1 ⊢
    exact up_east L t0 t1 e0 e1
  · rw [h] at L e0 e1 ⊢
    have L' := L.flip
    rw [neg_neg] at L'
    have hU : upPt G (X.image flipEast) 1 = flipEast (upPt G X (-1)) := by
      have := up_upPt_fl G X (σ := -1) (Or.inr rfl)
      rwa [neg_neg] at this
    have C := (up_east L' (q := flipEast q) t0 t1
      (by rw [hU, af_fl0, af_fl0, af_fl0, e0]; ring) (by rw [hU, af_fl1, af_fl1, af_fl1, e1])).flip
    rwa [Finset.image_insert, af_invol, flipEast_flipEast] at C

/-! ## The end of a leg -/

private theorem up_kap_ne {a : ℝ} {X : Finset P} (h : ∃ u, IsKap a X u) : kap a X ≠ 0 := by
  unfold kap
  rw [dite_eq_left h]
  split_ifs <;> norm_num

/-- **The end of a leg to `upPt`**: the mover is above all other robots, it is the anchor of class 1,
and the configuration is not mirror-symmetric. -/
theorem upLeg_end {G : Multiset P} {X : Finset P} {u : P} {σ : ℝ} (L : UpLeg G X u σ) :
    (∀ v ∈ X, v 1 < upPt G X σ 1) ∧ IsAnchor G (insert (upPt G X σ) X) (upPt G X σ) ∧
      kap (ax (insert (upPt G X σ) X)) (insert (upPt G X σ) X) ≠ 0 := by
  have hX : X.Nonempty := Finset.card_pos.mp (by have := L.two; omega)
  have hBT := up_BT hX
  have hLR := up_LR hX
  obtain ⟨hhD, hcap, -⟩ := up_height L.two L.rpos L.rlt
  have e1 : upPt G X σ 1 = yUp G X := by unfold upPt; rw [up_pt1]
  have e0 : (upPt G X σ 0 = xR X + (yUp G X - yB X)) ∨ (upPt G X σ 0 = xL X - (yUp G X - yB X)) := by
    unfold upPt; rw [up_pt0]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  generalize upPt G X σ = Q at e0 e1 ⊢
  have hab : ∀ v ∈ X, v 1 < Q 1 := fun v hv => by
    have : v 1 ≤ yT X := le_hi hv 1
    linarith
  have hQX : Q ∉ X := fun g => lt_irrefl _ (hab Q g)
  have hne : Q 0 ≠ ax (insert Q X) := by
    rw [up_ax_ins hX]
    rcases e0 with e | e
    · rw [min_eq_right (by linarith), max_eq_left (by linarith)]; intro g; linarith
    · rw [min_eq_left (by linarith), max_eq_right (by linarith)]; intro g; linarith
  refine ⟨hab, ⟨⟨Finset.mem_insert_self _ _, fun v hv hn => ?_⟩, ?_, ?_⟩, up_kap_ne ⟨Q,
    Finset.mem_insert_self _ _, ps_mir_notin hne hab, fun v hv _ => ?_⟩⟩
  · exact hab v ((Finset.mem_insert.mp hv).resolve_left hn)
  · rw [Finset.erase_insert hQX, e1]; exact hcap
  · rw [Finset.erase_insert hQX, e1]
    rcases e0 with e | e
    · exact Or.inl e.ge
    · exact Or.inr e.le
  · rcases Finset.mem_insert.mp hv with g | g
    · exact Or.inr ⟨by rw [g], by rw [g]⟩
    · exact Or.inl (hab v g)

/-! ## The batch of one robot -/

private theorem up_image {n : ℕ} {c c' : Fin n → P} (hc : Function.Injective c) (i : Fin n)
    (h : ∀ j, j ≠ i → c' j = c j) :
    Finset.univ.image c' = insert (c' i) ((Finset.univ.image c).erase (c i)) := by
  ext v
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase]
  constructor
  · rintro ⟨j, rfl⟩
    by_cases e : j = i
    · left; rw [e]
    · right; exact ⟨fun g => e (hc ((h j e).symm.trans g)), j, (h j e).symm⟩
  · rintro (rfl | ⟨hne, j, rfl⟩)
    · exact ⟨i, rfl⟩
    · exact ⟨j, h j (fun e => hne (by rw [e]))⟩

private theorem up_inj {n : ℕ} {c c' : Fin n → P} (hc : Function.Injective c) (i : Fin n)
    (h : ∀ j, j ≠ i → c' j = c j) (hn : c' i ∉ (Finset.univ.image c).erase (c i)) :
    Function.Injective c' := by
  have key : ∀ j, j ≠ i → c' j ≠ c' i := fun j hj e => hn (by
    rw [← e, h j hj]
    exact Finset.mem_erase.mpr ⟨fun g => hj (hc g), Finset.mem_image_of_mem c (Finset.mem_univ j)⟩)
  intro j k e
  by_cases hj : j = i <;> by_cases hk : k = i
  · rw [hj, hk]
  · rw [hj] at e; exact absurd e.symm (key k hk)
  · rw [hk] at e; exact absurd e (key j hj)
  · rw [h j hj, h k hk] at e; exact hc e

/-- **The batch of one robot going to `upPt`.**  If `UpLeg` holds at the start and the targets of
the batch are the leg of robot `i` to `upPt` for both East bits, then every unfinished intermediate
configuration keeps the targets, and the end is good, with measure less than `n + 4`. -/
theorem upLeg_batch {F : Multiset P} {n : ℕ} {c : Fin n → P} (hc : Function.Injective c) {i : Fin n}
    {σ : ℝ} (L : UpLeg (nf F) ((Finset.univ.image c).erase (c i)) (c i) σ)
    (ht : ∀ j b, ptgt F c j b =
      if j = i then upPt (nf F) ((Finset.univ.image c).erase (c i)) σ else c j) :
    (∀ c', PInter F c c' → ∀ j b, ptgt F c' j b = ptgt F c j true) ∧
      pondGood (fun j => ptgt F c j true) ∧
      pondMeasure F (fun j => ptgt F c j true) < n + 4 := by
  obtain ⟨hab, hA, hk⟩ := upLeg_end L
  constructor
  · rintro c' ⟨hs, k, hk⟩ j b
    have hoff : ∀ j, j ≠ i → c' j = c j := fun j hj => by
      have := hs j
      rw [ht, ite_eq_right hj, segment_same] at this
      exact this
    have hiQ : c' i ≠ upPt (nf F) ((Finset.univ.image c).erase (c i)) σ := by
      intro e
      apply hk
      rw [ht]
      by_cases g : k = i
      · rw [ite_eq_left g, g, e]
      · rw [ite_eq_right g, hoff k g]
    by_cases hi : c' i = c i
    · have : c' = c := funext fun j => by
        by_cases g : j = i
        · rw [g, hi]
        · exact hoff j g
      rw [this, ht, ht]
    · have hsi := hs i
      rw [ht, ite_eq_left rfl] at hsi
      obtain ⟨hni, C⟩ := upLeg_mid L hsi hi hiQ
      have hc' := up_inj hc i hoff hni
      rw [← up_image hc i hoff] at C
      rw [C.ptgt_eq hc' j b, ht, up_image hc i hoff, Finset.erase_insert hni]
      by_cases g : j = i
      · rw [ite_eq_left g, ite_eq_left g]
      · rw [ite_eq_right g, ite_eq_right g, hoff j g]
  · have hoff : ∀ j, j ≠ i → ptgt F c j true = c j := fun j hj => by rw [ht, ite_eq_right hj]
    have hi : ptgt F c i true = upPt (nf F) ((Finset.univ.image c).erase (c i)) σ := by
      rw [ht, ite_eq_left rfl]
    have him := up_image (c' := fun j => ptgt F c j true) hc i hoff
    have hinj := up_inj (c' := fun j => ptgt F c j true) hc i hoff (by
      show ptgt F c i true ∉ _
      rw [hi]; exact fun g => lt_irrefl _ (hab _ g))
    simp only [hi] at him
    refine ⟨⟨hinj, by rw [him]; exact hk⟩, ?_⟩
    have hcard : (Finset.univ.image fun j => ptgt F c j true).card = n := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
    have hkind : pondKind (nf F) (Finset.univ.image fun j => ptgt F c j true) ≤ 1 := by
      have : ∃ T, IsAnchor (nf F) (Finset.univ.image fun j => ptgt F c j true) T :=
        ⟨_, by rw [him]; exact hA⟩
      unfold pondKind
      split_ifs <;> omega
    have hoffH : offHeight (nf F) (Finset.univ.image fun j => ptgt F c j true) ≤ n := by
      unfold offHeight
      split_ifs
      · exact (Finset.card_filter_le _ _).trans hcard.le
      · omega
    unfold pondMeasure
    split_ifs <;> omega

/-! ## Starts of a leg -/

/-- On a horizontal configuration the mirror images of the end robots are robots. -/
private theorem up_flat_mir {S : Finset P} {u : P} (hu : u ∈ S) (hf : ∀ v ∈ S, v 1 = u 1)
    (h : u 0 = xR S ∨ u 0 = xL S) : mir (ax S) u ∈ S := by
  rcases h with h | h
  · obtain ⟨l, hl, e⟩ := exists_lo ⟨u, hu⟩ 0
    have e : l 0 = xL S := e
    have : mir (ax S) u = l :=
      P_ext (by rw [ps_mir0, h, e]; unfold ax; ring) (by rw [ps_mir1, hf l hl])
    rw [this]; exact hl
  · obtain ⟨l, hl, e⟩ := exists_hi ⟨u, hu⟩ 0
    have e : l 0 = xR S := e
    have : mir (ax S) u = l :=
      P_ext (by rw [ps_mir0, h, e]; unfold ax; ring) (by rw [ps_mir1, hf l hl])
    rw [this]; exact hl

/-- **A top robot starts a leg to `upPt`** on its side of the middle axis (either side if it is on the
axis), if the configuration is not in the classes 0, 1, 2, if the other robots have no symmetric top
row in case it is on the axis, and if it is not at an end of a horizontal configuration. -/
theorem UpLeg.of_top {G : Multiset P} {S : Finset P} {u : P} {σ : ℝ} (h3 : 3 ≤ S.card)
    (hG : G.card = S.card) (r0 : 0 < ratY G (G.card - 2)) (r1 : ratY G (G.card - 2) < 1)
    (hu : u ∈ Pod.top S) (hσ : σ = 1 ∨ σ = -1) (hside : 0 ≤ σ * (u 0 - ax S)) (hm : ¬ Matched G S)
    (ha : ¬ ∃ T, IsAnchor G S T) (hq : ¬ ∃ v, IsQ S v)
    (hb : u 0 = ax S → ¬ Bsym (ax S) (S.erase u))
    (hf : (∀ v ∈ S, v 1 = u 1) → u 0 ≠ xR S ∧ u 0 ≠ xL S) : UpLeg G (S.erase u) u σ := by
  obtain ⟨huS, hut⟩ := Finset.mem_filter.mp hu
  have e := Finset.insert_erase huS
  have hc := Finset.card_erase_of_mem huS
  have hX : (S.erase u).Nonempty := Finset.card_pos.mp (by omega)
  have hle : yT (S.erase u) ≤ u 1 := by
    obtain ⟨p, hp, hpe⟩ := exists_hi hX 1
    have h1 : p 1 = yT (S.erase u) := hpe
    have h2 : p 1 ≤ yT S := le_hi (Finset.mem_of_mem_erase hp) 1
    rw [← h1, hut]; exact h2
  refine ⟨by omega, by omega, r0, r1, hσ, Finset.notMem_erase u S, hle, by rw [e]; exact hside,
    by rw [e]; exact hm, fun hcap => ?_, by rw [e]; exact fun h => hq ⟨u, h⟩, by rw [e]; exact hb⟩
  by_contra hn
  have hn := not_lt.mp hn
  have hBT := up_BT hX
  rcases hle.lt_or_eq with hlt | heq
  · refine ha ⟨u, ⟨huS, fun v hv hne => ?_⟩, hcap, ?_⟩
    · have : v 1 ≤ yT (S.erase u) := le_hi (Finset.mem_erase.mpr ⟨hne, hv⟩) 1
      linarith
    · rcases hσ with h | h <;> rw [h] at hn
      · rw [ite_eq_left one_pos] at hn; left; linarith
      · rw [ite_eq_right (by norm_num)] at hn; right; linarith
  · have hE : yB (S.erase u) = yT (S.erase u) := by
      rw [← heq] at hcap
      refine le_antisymm hBT ?_
      by_contra hn'
      nlinarith [mul_pos (sub_pos.mpr r1) (sub_pos.mpr (not_le.mp hn'))]
    obtain ⟨a, b⟩ := hf (fun v hv => by
      by_cases g : v = u
      · rw [g]
      · rw [up_flat hE (Finset.mem_erase.mpr ⟨g, hv⟩), heq])
    rcases hσ with h | h <;> rw [h] at hn
    · rw [ite_eq_left one_pos] at hn
      refine a (Eq.symm (ps_hi_eq (i := 0) ⟨u, huS, rfl⟩ fun p hp => ?_))
      by_cases g : p = u
      · rw [g]
      · have : p 0 ≤ xR (S.erase u) := le_hi (Finset.mem_erase.mpr ⟨g, hp⟩) 0
        linarith
    · rw [ite_eq_right (by norm_num)] at hn
      refine b (Eq.symm (ps_lo_eq (i := 0) ⟨u, huS, rfl⟩ fun p hp => ?_))
      by_cases g : p = u
      · rw [g]
      · have : xL (S.erase u) ≤ p 0 := lo_le (Finset.mem_erase.mpr ⟨g, hp⟩) 0
        linarith

/-- **A top robot on the middle axis starts a leg to `upPt`** on either side, if the configuration is
not in the classes 0, 1, 2 and the other robots have no symmetric top row (used in class 4). -/
theorem UpLeg.of_axis {G : Multiset P} {S : Finset P} {u : P} {σ : ℝ} (h3 : 3 ≤ S.card)
    (hG : G.card = S.card) (r0 : 0 < ratY G (G.card - 2)) (r1 : ratY G (G.card - 2) < 1)
    (hu : u ∈ Pod.top S) (hσ : σ = 1 ∨ σ = -1) (hax : u 0 = ax S) (hm : ¬ Matched G S)
    (ha : ¬ ∃ T, IsAnchor G S T) (hq : ¬ ∃ v, IsQ S v) (hb : ¬ Bsym (ax S) (S.erase u)) :
    UpLeg G (S.erase u) u σ := by
  refine .of_top h3 hG r0 r1 hu hσ (by rw [hax, sub_self, mul_zero]) hm ha hq (fun _ => hb)
    fun hf => ?_
  have key : xL S ≠ xR S := by
    intro e
    obtain ⟨p, hp, q, hq, hne⟩ := Finset.one_lt_card.mp (show 1 < S.card by omega)
    have a1 : xL S ≤ p 0 := lo_le hp 0
    have a2 : p 0 ≤ xR S := le_hi hp 0
    have a3 : xL S ≤ q 0 := lo_le hq 0
    have a4 : q 0 ≤ xR S := le_hi hq 0
    exact hne (P_ext (by linarith) (by rw [hf p hp, hf q hq]))
  rw [hax]
  unfold ax
  exact ⟨fun h => key (by linarith), fun h => key (by linarith)⟩

/-! ## The normal form -/

/-- The relative height of the second highest point of the normal form is strictly between `0` and
`1`. -/
theorem ratY_second {F : Multiset P} (hnd : F.Nodup) (hF : IsNF F (nf F)) (h3 : 3 ≤ F.card) :
    0 < ratY (nf F) ((nf F).card - 2) ∧ ratY (nf F) ((nf F).card - 2) < 1 := by
  obtain ⟨⟨ρ, ⟨r, hr, hρ⟩, hG⟩, hd, -⟩ := hF
  have hinj : Function.Injective ρ := by
    intro x y e
    have h1 := hρ x y
    rw [e, dist_self] at h1
    exact dist_eq_zero.mp ((mul_eq_zero.mp h1.symm).resolve_left hr.ne')
  have hndG : (nf F).Nodup := by rw [hG]; exact hnd.map hinj
  have hcard : (nf F).card = F.card := by rw [hG]; exact Multiset.card_map _ _
  have hv : VerticalPattern ((nf F).map (fun p => Pod.pt 0 (p 1))) := by
    intro x hx y hy
    obtain ⟨p, -, rfl⟩ := Multiset.mem_map.mp hx
    obtain ⟨q, -, rfl⟩ := Multiset.mem_map.mp hy
    rw [pt_apply0, pt_apply0]
  have hnd' : ((nf F).map (fun p => Pod.pt 0 (p 1))).Nodup := by
    refine hndG.map_on fun p hp q hq e => hd p hp q hq ?_
    have e1 := congrArg (fun x : P => x 1) e
    simpa only [pt_apply1] using e1
  have hf : ∀ k, fy ((nf F).map (fun p => Pod.pt 0 (p 1))) k = fy (nf F) k := by
    intro k
    unfold fy
    rw [Multiset.map_map]
    simp only [Function.comp_def, pt_apply1]
  have a1 := fy_strict hnd' hv (i := 0) (j := (nf F).card - 2) (by omega)
    (by rw [Multiset.card_map]; omega)
  have a2 := fy_strict hnd' hv (i := (nf F).card - 2) (j := (nf F).card - 1) (by omega)
    (by rw [Multiset.card_map]; omega)
  rw [hf, hf] at a1 a2
  unfold ratY
  exact ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

/-! ## Class 3 -/

private theorem up_kind3 {G : Multiset P} {S : Finset P} (hk : pondKind G S = 3) :
    ¬ Matched G S ∧ (¬ ∃ T, IsAnchor G S T) ∧ (¬ ∃ u, IsQ S u) ∧ ∃ u, IsUp S u := by
  unfold pondKind at hk
  split_ifs at hk with h1 h2 h3 h4 h5 <;> first | exact ⟨h1, h2, h3, h4⟩ | omega

private theorem up_card {n : ℕ} {c : Fin n → P} (hc : Function.Injective c) :
    (Finset.univ.image c).card = n := by
  rw [Finset.card_image_of_injective _ hc, Finset.card_fin]

/-- **Obligation `PhaseObl 3`**: the batch of class 3 keeps its targets for both East bits and ends
in a good configuration of smaller measure. -/
theorem phaseObl_three : PhaseObl 3 := by
  intro F n hnd hF h3 _ hn c hG hk
  have hcard := up_card hG.1
  have hGc : (nf F).card = F.card := by
    obtain ⟨⟨ρ, -, e⟩, -⟩ := hF
    rw [e]; exact Multiset.card_map _ _
  obtain ⟨r0, r1⟩ := ratY_second hnd hF (by omega)
  obtain ⟨hm, ha, hq, u, hu⟩ := up_kind3 hk
  have huS := (Finset.mem_filter.mp hu.1).1
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp huS
  have hne : c i 0 ≠ ax (Finset.univ.image c) := fun e => hu.2.1 (by rw [up_mir_axis e]; exact huS)
  obtain ⟨σ, hσ, hs⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 < σ * (c i 0 - ax (Finset.univ.image c)) := by
    rcases lt_or_gt_of_ne hne with g | g
    · exact ⟨-1, Or.inr rfl, by linarith⟩
    · exact ⟨1, Or.inl rfl, by linarith⟩
  have C : UpClass (nf F) (Finset.univ.image c) (c i) σ := ⟨hm, ha, hq, hu, hσ, hs⟩
  have L : UpLeg (nf F) ((Finset.univ.image c).erase (c i)) (c i) σ :=
    .of_top (by omega) (by omega) r0 r1 hu.1 hσ hs.le hm ha hq (fun e => absurd e hne)
      fun hf => ⟨fun e => hu.2.1 (up_flat_mir huS hf (Or.inl e)),
        fun e => hu.2.1 (up_flat_mir huS hf (Or.inr e))⟩
  obtain ⟨a, b, d⟩ := upLeg_batch hG.1 L (C.ptgt_eq hG.1)
  exact ⟨a, fun _ => ⟨b, lt_of_lt_of_eq d (by simp [pondMeasure, hk])⟩⟩

/-! ## Class 5 -/

private theorem up_kind5 {G : Multiset P} {S : Finset P} (hk : pondKind G S = 5) :
    ¬ Matched G S ∧ (¬ ∃ T, IsAnchor G S T) ∧ (¬ ∃ u, IsQ S u) ∧ (¬ ∃ u, IsUp S u) ∧
      ¬ ∃ m, IsBrk S m := by
  unfold pondKind at hk
  split_ifs at hk with h1 h2 h3 h4 h5 <;> first | exact ⟨h1, h2, h3, h4, h5⟩ | omega

private theorem up_IsBrk_fl (S : Finset P) (u : P) :
    IsBrk (S.image flipEast) (flipEast u) ↔ IsBrk S u := by
  unfold IsBrk
  simp only [af_mem, forall_img, af_ax, af_fl0, af_fl1, neg_inj]

/-- Without a robot of class 4 no robot is on the middle axis. -/
private theorem up_noAxis {S : Finset P} (h : ¬ ∃ m, IsBrk S m) : ∀ v ∈ S, v 0 ≠ ax S :=
  pondDesign_noAxis h

/-- Without a robot of class 3 the top row is paired. -/
private theorem up_paired {S : Finset P} (h : ¬ ∃ u, IsUp S u) : ∀ v ∈ top S, mir (ax S) v ∈ S := by
  intro v hv
  by_contra hn
  obtain ⟨m, hm, hmax⟩ := ((top S).filter (fun v => mir (ax S) v ∉ S)).exists_max_image
    (fun v => |v 0 - ax S|) ⟨v, Finset.mem_filter.mpr ⟨hv, hn⟩⟩
  obtain ⟨hmS, hm0⟩ := Finset.mem_filter.mp hm
  exact h ⟨m, hmS, hm0, fun w hw hw0 => hmax w (Finset.mem_filter.mpr ⟨hw, hw0⟩)⟩

private theorem up_IsKap_fl (a : ℝ) (X : Finset P) (u : P) :
    IsKap (-a) (X.image flipEast) (flipEast u) ↔ IsKap a X u := by
  unfold IsKap
  simp only [af_mem, forall_img, af_mir, af_fl0, af_fl1, af_nsub]

private theorem up_IsKap_unique {a : ℝ} {X : Finset P} {u v : P} (h1 : IsKap a X u)
    (h2 : IsKap a X v) : u = v := pondDesign_IsKap_unique h1 h2

private theorem up_kap_fl (a : ℝ) (X : Finset P) : kap (-a) (X.image flipEast) = -kap a X := by
  unfold kap
  by_cases h : ∃ u, IsKap a X u
  · have h' := (af_exists _ _ (up_IsKap_fl a X)).mpr h
    have e : choose h' = flipEast (choose h) :=
      up_IsKap_unique (choose_spec h') ((up_IsKap_fl a X _).mpr (choose_spec h))
    have hne : choose h 0 ≠ a := fun g =>
      (choose_spec h).2.1 (by rw [up_mir_axis g]; exact (choose_spec h).1)
    rw [dite_eq_left h', dite_eq_left h, e, af_fl0]
    rcases lt_or_gt_of_ne hne with g | g
    · rw [ite_eq_left (by linarith), ite_eq_right (by linarith), neg_neg]
    · rw [ite_eq_right (by linarith), ite_eq_left g]
  · rw [dite_eq_right (fun hh => h ((af_exists _ _ (up_IsKap_fl a X)).mp hh)), dite_eq_right h,
      neg_zero]

/-- `S` is in class 5 with the mover `u`, on the canonical side `σ`. -/
structure SideClass (G : Multiset P) (S : Finset P) (u : P) (σ : ℝ) : Prop where
  unmatched : ¬ Matched G S
  noAnchor : ¬ ∃ T, IsAnchor G S T
  noQ : ¬ ∃ v, IsQ S v
  noUp : ¬ ∃ v, IsUp S v
  noBrk : ¬ ∃ v, IsBrk S v
  sgn : σ = 1 ∨ σ = -1
  kapEq : kap (ax S) S = σ
  mem : u ∈ Pod.top S
  side : 0 < σ * (u 0 - ax S)
  far : ∀ v ∈ Pod.top S, 0 < σ * (v 0 - ax S) → |v 0 - ax S| ≤ |u 0 - ax S|

private theorem SideClass.flip {G : Multiset P} {S : Finset P} {u : P} {σ : ℝ}
    (C : SideClass G S u σ) : SideClass G (S.image flipEast) (flipEast u) (-σ) where
  unmatched := fun h => C.unmatched ((up_Matched_fl G S).mp h)
  noAnchor := fun h => C.noAnchor ((af_exists _ _ (up_IsAnchor_fl G S)).mp h)
  noQ := fun h => C.noQ ((af_exists _ _ (af_IsQ S)).mp h)
  noUp := fun h => C.noUp ((af_exists _ _ (up_IsUp_fl S)).mp h)
  noBrk := fun h => C.noBrk ((af_exists _ _ (up_IsBrk_fl S)).mp h)
  sgn := by rcases C.sgn with h | h <;> rw [h] <;> norm_num
  kapEq := by rw [af_ax, up_kap_fl, C.kapEq]
  mem := by rw [af_top, af_mem]; exact C.mem
  side := by have := C.side; rw [af_fl0, af_ax]; linarith
  far := by
    rw [af_top, forall_img, af_ax]
    intro v hv h
    rw [af_fl0] at h
    rw [af_fl0, af_fl0, af_nsub, af_nsub]
    exact C.far v hv (by linarith)

/-- In class 5 the robots on the canonical side, read with `σ`. -/
private theorem up_side_iff {x a σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hx : x ≠ a) :
    (a < x ↔ 0 < σ) ↔ 0 < σ * (x - a) := by
  rcases hσ with h | h <;> rw [h]
  · constructor
    · intro g; have := g.mpr one_pos; linarith
    · intro g; exact ⟨fun _ => one_pos, fun _ => by linarith⟩
  · constructor
    · intro g
      have : ¬ a < x := fun k => absurd (g.mp k) (by norm_num)
      have := lt_of_le_of_ne (not_lt.mp this) hx
      linarith
    · intro g; exact ⟨fun k => by linarith, fun k => absurd k (by norm_num)⟩

private theorem SideClass.dest {G : Multiset P} {S : Finset P} {u : P} {σ : ℝ}
    (C : SideClass G S u σ) (p : P) :
    destNF G S p = if p = u then upPt G (S.erase u) σ else p := by
  have hno := up_noAxis C.noBrk
  have hmem : ∀ {v}, v ∈ Pod.top S → v ∈ S := fun h => (Finset.mem_filter.mp h).1
  have hσ0 : σ ≠ 0 := by rcases C.sgn with h | h <;> rw [h] <;> norm_num
  have h : ∃ u, IsSide S u := by
    refine ⟨u, by rw [C.kapEq]; exact hσ0, C.mem, ?_, fun v hv hs => ?_⟩
    · rw [C.kapEq]; exact (up_side_iff C.sgn (hno u (hmem C.mem))).mpr C.side
    · rw [C.kapEq] at hs
      exact C.far v hv ((up_side_iff C.sgn (hno v (hmem hv))).mp hs)
  have e : choose h = u := by
    obtain ⟨-, hv, hvs, hvb⟩ := choose_spec h
    rw [C.kapEq] at hvs hvb
    have hvs' := (up_side_iff C.sgn (hno _ (hmem hv))).mp hvs
    have hy := (Finset.mem_filter.mp hv).2.trans (Finset.mem_filter.mp C.mem).2.symm
    have hab := le_antisymm (C.far _ hv hvs')
      (hvb u C.mem ((up_side_iff C.sgn (hno u (hmem C.mem))).mpr C.side))
    have hs := C.side
    refine P_ext ?_ hy
    rcases abs_eq_abs.mp hab with g | g
    · linarith
    · exfalso
      rw [g] at hvs'
      linarith
  have hm : pondMove G S = some (u, upPt G (S.erase u) σ) := by
    unfold pondMove
    rw [dite_eq_right C.noAnchor, dite_eq_right C.noQ, dite_eq_right C.noUp, dite_eq_right C.noBrk,
      dite_eq_left h, e, C.kapEq]
  unfold destNF
  rw [ite_eq_right C.unmatched, hm]

/-- **Obligation `PhaseObl 5`**: the batch of class 5 keeps its targets for both East bits and ends
in a good configuration of smaller measure. -/
theorem phaseObl_five : PhaseObl 5 := by
  intro F n hnd hF h3 _ hn c hG hk
  have hcard := up_card hG.1
  have hGc : (nf F).card = F.card := by
    obtain ⟨⟨ρ, -, e⟩, -⟩ := hF
    rw [e]; exact Multiset.card_map _ _
  obtain ⟨r0, r1⟩ := ratY_second hnd hF (by omega)
  obtain ⟨hm, ha, hq, hup, hbr⟩ := up_kind5 hk
  have hno := up_noAxis hbr
  have hpair := up_paired hup
  have hS : (Finset.univ.image c).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨w, hw⟩ : ∃ w, IsKap (ax (Finset.univ.image c)) (Finset.univ.image c) w := by
    by_contra h
    apply hG.2
    unfold kap
    rw [dite_eq_right h]
  have hσ : kap (ax (Finset.univ.image c)) (Finset.univ.image c) = 1 ∨
      kap (ax (Finset.univ.image c)) (Finset.univ.image c) = -1 := by
    unfold kap
    rw [dite_eq_left ⟨w, hw⟩]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  obtain ⟨σ, hσe⟩ : ∃ σ, kap (ax (Finset.univ.image c)) (Finset.univ.image c) = σ := ⟨_, rfl⟩
  rw [hσe] at hσ
  -- a top robot on the canonical side
  obtain ⟨v, hv, hvs⟩ : ∃ v ∈ top (Finset.univ.image c),
      0 < σ * (v 0 - ax (Finset.univ.image c)) := by
    obtain ⟨p, hp, hpe⟩ := exists_hi hS 1
    have hpt : p ∈ top (Finset.univ.image c) := Finset.mem_filter.mpr ⟨hp, hpe⟩
    have hmt : mir (ax (Finset.univ.image c)) p ∈ top (Finset.univ.image c) :=
      Finset.mem_filter.mpr ⟨hpair p hpt, by rw [ps_mir1]; exact hpe⟩
    have hp0 := hno p hp
    rcases lt_or_gt_of_ne hp0 with g | g <;> rcases hσ with h | h
    · exact ⟨_, hmt, by rw [h, ps_mir0]; linarith⟩
    · exact ⟨p, hpt, by rw [h]; linarith⟩
    · exact ⟨p, hpt, by rw [h]; linarith⟩
    · exact ⟨_, hmt, by rw [h, ps_mir0]; linarith⟩
  obtain ⟨u, hu, hmax⟩ := ((top (Finset.univ.image c)).filter
    (fun v => 0 < σ * (v 0 - ax (Finset.univ.image c)))).exists_max_image
    (fun v => |v 0 - ax (Finset.univ.image c)|) ⟨v, Finset.mem_filter.mpr ⟨hv, hvs⟩⟩
  obtain ⟨hut, hus⟩ := Finset.mem_filter.mp hu
  have huS := (Finset.mem_filter.mp hut).1
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp huS
  have C : SideClass (nf F) (Finset.univ.image c) (c i) σ :=
    ⟨hm, ha, hq, hup, hbr, hσ, hσe, hut, hus,
      fun v hv h => hmax v (Finset.mem_filter.mpr ⟨hv, h⟩)⟩
  have L : UpLeg (nf F) ((Finset.univ.image c).erase (c i)) (c i) σ := by
    refine .of_top (by omega) (by omega) r0 r1 hut hσ hus.le hm ha hq
      (fun e => absurd e (hno _ huS)) fun hf => absurd (hpair w ?_) hw.2.1
    exact Finset.mem_filter.mpr ⟨hw.1, (hf w hw.1).trans (Finset.mem_filter.mp hut).2⟩
  have ht := up_ptgt hG.1 C.dest (fun p => by
    rw [C.flip.dest, ← Finset.image_erase af_fl_inj, up_upPt_fl _ _ C.sgn])
  obtain ⟨a, b, d⟩ := upLeg_batch hG.1 L ht
  exact ⟨a, fun _ => ⟨b, lt_of_lt_of_eq d (by simp [pondMeasure, hk])⟩⟩

end PondDesign

end MobilityMatters.Survey.PatternFormation.OneAxisAPF
