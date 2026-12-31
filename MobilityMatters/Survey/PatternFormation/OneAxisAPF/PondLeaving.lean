module

public import MobilityMatters.Survey.PatternFormation.OneAxisAPF.PondDesign
public import MobilityMatters.Survey.PatternFormation.OneAxisAPF.PodLift
public import MobilityMatters.Survey.PatternFormation.OneAxisAPF.PodAgreeFinal

@[expose] public section

/-!
# The serialised one-axis rule, class 2: a robot leaves the middle axis (`PhaseObl 2`)

Hub task 6949, obligation 7 of the design in `PondDesign.lean` (hub task 6924).  The rule is **our own
(repaired) program in the spirit of Algorithm Pond** ([Flocchini2008Arbitrary] §5.2, pp. 425-434),
*not* the printed one.  No survey row is booked here.

**Argument.**  In class 2 a robot `u` satisfies `Pod.IsQ S u`: it is off the middle axis, closer to it
than half the distance of every other robot off the axis, and the top row of the other robots `X` is
mirror-symmetric, off the axis, with at least two robots.  At most one robot satisfies this
(`Pod.IsQ_unique`, already in `PodRule.lean`).  Two robots of `X` share the top height of `X`, so the
heights are never matched, and only `u` could be the anchor; but `u` stands strictly between two
robots of `X`, so there is no anchor (`leave_not_matched`, `leave_no_anchor`).  Hence class 2 is
decided by `IsQ` alone, and the leg is the one of Algorithm Pod, for which `Pod.liftQPath` shows that
the mover stays the `IsQ` robot with the same target until it arrives.  At the end no robot is `IsQ`,
and the arrived robot is a top robot without mirror image: class 3, a good configuration, and the
measure falls from `n + 5` to `n + 4`.  For the East bit `false` the same description is applied to
the flipped set.

| Source | Lean name | Status |
| --- | --- | --- |
| own program: at most one robot is leaving the axis | `Pod.IsQ_unique` (`PodRule.lean`) | PROVED there, used here |
| own program: a leaving robot excludes the classes 0 and 1 | `leave_not_matched`, `leave_no_anchor` | PROVED (helpers) |
| own program: mover and target in class 2 | `leave_pondMove`, `leave_ptgt` (both East bits) | PROVED (helpers) |
| own program: a robot without mirror image gives a canonical side | `leave_kap_ne_zero` | PROVED (helper) |
| own program, in the spirit of [Flocchini2008Arbitrary] §5.2, pp. 425-434: `Cert.keep` and `Cert.next` in class 2 | `phaseObl_two : PhaseObl 2` | PROVED (own rule, not the printed algorithm) |

**Hypotheses.**  Those inside `PhaseObl 2`: `F.Nodup`, `IsNF F (nf F)`, `3 ≤ n`, `Odd n`, `F.card = n`,
`pondGood c` and `pondKind (nf F) (image of c) = 2`.  The proof uses only the injectivity of `c` (from
`pondGood`) and the class.  There is no other hypothesis.

**Import closure**: over the general budget of 60, because `PondDesign.lean` alone counts 62; the brief of
task 6949 allows up to 66.
-/

namespace MobilityMatters.Survey.PatternFormation.OneAxisAPF

open Classical MobilityMatters.Plane

namespace PondDesign

open Pod

/-- Two different robots of the top row of the others share their height, so the heights of `S` are
not matched. -/
theorem leave_not_matched (G : Multiset P) {S : Finset P} {u : P} {a : ℝ}
    (hB : Bsym a (S.erase u)) : ¬ Matched G S := by
  intro hM
  obtain ⟨v, hv, w, hw, hne⟩ := Finset.one_lt_card.mp (Nat.lt_of_succ_le hB.1)
  obtain ⟨hvX, hvy⟩ := liftTopMem.mp hv
  obtain ⟨hwX, hwy⟩ := liftTopMem.mp hw
  exact hne (hM.1 v (Finset.mem_of_mem_erase hvX) w (Finset.mem_of_mem_erase hwX)
    (hvy.trans hwy.symm))

/-- If the top row of the other robots is mirror-symmetric off the axis `x = a` and `u` is within
`theta` of this axis, then no robot is an anchor: another robot is not the only top robot, and `u`
stands strictly between two others. -/
theorem leave_no_anchor (G : Multiset P) {S : Finset P} {u : P} {a : ℝ}
    (hB : Bsym a (S.erase u)) (hu : |u 0 - a| ≤ theta a (S.erase u)) :
    ¬ ∃ T, IsAnchor G S T := by
  rintro ⟨T, ⟨hT, hTop⟩, -, hout⟩
  obtain ⟨v, hv, w, hw, hne⟩ := Finset.one_lt_card.mp (Nat.lt_of_succ_le hB.1)
  obtain ⟨hvX, hvy⟩ := liftTopMem.mp hv
  obtain ⟨hwX, hwy⟩ := liftTopMem.mp hw
  have hvS := Finset.mem_of_mem_erase hvX
  have hwS := Finset.mem_of_mem_erase hwX
  by_cases hTu : T = u
  · subst hTu
    obtain ⟨hv0, hmv⟩ := hB.2 v hv
    have hθ := theta_le hvX hv0
    have hpos : 0 < |v 0 - a| := abs_pos.mpr (sub_ne_zero.mpr hv0)
    have hlt : |T 0 - a| < |v 0 - a| := by linarith
    have h1 : v 1 < T 1 := hTop v hvS (Finset.ne_of_mem_erase hvX)
    have h2 : yB (S.erase T) ≤ v 1 := lo_le hvX 1
    have hvL : xL (S.erase T) ≤ v 0 := lo_le hvX 0
    have hvR : v 0 ≤ xR (S.erase T) := le_hi hvX 0
    have hmL : xL (S.erase T) ≤ mir a v 0 := lo_le hmv 0
    have hmR : mir a v 0 ≤ xR (S.erase T) := le_hi hmv 0
    simp only [mir, pt_apply0] at hmL hmR
    obtain ⟨hl, hr⟩ := abs_lt.mp hlt
    rcases abs_cases (v 0 - a) with ⟨he, -⟩ | ⟨he, -⟩ <;> rw [he] at hl hr <;>
      rcases hout with h | h <;> linarith
  · have hTX : T ∈ S.erase u := Finset.mem_erase.mpr ⟨hTu, hT⟩
    have hle : T 1 ≤ yT (S.erase u) := le_hi hTX 1
    by_cases hvT : v = T
    · have := hTop w hwS (fun h => hne (hvT.trans h.symm))
      linarith
    · have := hTop v hvS hvT
      linarith

/-- A leaving robot excludes the classes 0 and 1. -/
theorem leave_classes (G : Multiset P) {S : Finset P} {u : P} (hu : IsQ S u) :
    ¬ Matched G S ∧ ¬ ∃ T, IsAnchor G S T :=
  ⟨leave_not_matched G hu.2.2.2, leave_no_anchor G hu.2.2.2 hu.2.2.1.le⟩

/-- A configuration with a leaving robot has positive width. -/
theorem leave_width {S : Finset P} {u : P} (hu : IsQ S u) : wd S ≠ 0 := by
  intro hw
  have hl : xL S ≤ u 0 := lo_le hu.1 0
  have hr : u 0 ≤ xR S := le_hi hu.1 0
  have hw' : xR S - xL S = 0 := hw
  apply hu.2.1
  change u 0 = (xL S + xR S) / 2
  linarith

/-- The point `(x, y)` of `Goal.lean` (used by the targets of `PondDesign.lean`) is the one of
`PodRule.lean`. -/
theorem leave_goal_pt_eq (x y : ℝ) : PatternFormation.pt x y = Pod.pt x y :=
  P_ext (by simp [PatternFormation.pt, Pod.pt]) (by simp [PatternFormation.pt, Pod.pt])

/-- The target of a leaving robot is the one of Algorithm Pod. -/
theorem leave_qPt_eq {S : Finset P} {u : P} (h0 : u 0 ≠ ax S) :
    qPt S u (axSide S (u 0)) = liftQTarget S u := by
  unfold qPt axSide side liftQTarget
  rcases lt_or_gt_of_ne h0 with h | h
  · rw [ite_eq_right (not_lt_of_gt h), ite_eq_left h, ite_eq_left h,
      show ax S + -1 * theta (ax S) (S.erase u) = ax S - theta (ax S) (S.erase u) by ring, leave_goal_pt_eq]
  · rw [ite_eq_left h, ite_eq_right (not_lt_of_gt h), one_mul, leave_goal_pt_eq]

/-- The mover and the target in class 2. -/
theorem leave_pondMove (G : Multiset P) {S : Finset P} {u : P} (hu : IsQ S u) :
    pondMove G S = some (u, liftQTarget S u) := by
  have hQ : ∃ v, IsQ S v := ⟨u, hu⟩
  have he : choose hQ = u := IsQ_unique (Classical.choose_spec hQ) hu
  unfold pondMove
  rw [dite_eq_right (leave_classes G hu).2, dite_eq_left hQ, he, leave_qPt_eq hu.2.1]

/-- The rule in class 2: the leaving robot goes to its target, everybody else stays. -/
theorem leave_pondDest (F : Multiset P) {S : Finset P} {u : P} (hu : IsQ S u) (p : P) :
    pondDest F S p = if p = u then liftQTarget S u else p := by
  unfold pondDest destNF
  rw [ite_eq_right (leave_classes (nf F) hu).1, leave_pondMove (nf F) hu]

/-- The target of a leaving robot commutes with the East flip. -/
theorem leave_target_flip {S : Finset P} {u : P} (h0 : u 0 ≠ ax S) :
    liftQTarget (S.image flipEast) (flipEast u) = flipEast (liftQTarget S u) := by
  unfold liftQTarget
  rw [af_fl_pt, af_ystar, af_ax, af_fl0, ← Finset.image_erase af_fl_inj, af_theta]
  rcases lt_or_gt_of_ne h0 with h | h
  · rw [ite_eq_right (by linarith), ite_eq_left h]
    congr 1; ring
  · rw [ite_eq_left (by linarith), ite_eq_right (not_lt_of_gt h)]
    congr 1; ring

/-- The targets of all robots in class 2, for both East bits. -/
theorem leave_ptgt (F : Multiset P) {n : ℕ} {c : Fin n → P} {m : Fin n}
    (hc : Function.Injective c) (hu : IsQ (Finset.univ.image c) (c m)) (i : Fin n) (b : Bool) :
    ptgt F c i b = if i = m then liftQTarget (Finset.univ.image c) (c m) else c i := by
  cases b
  · change flipEast (pondDest F ((Finset.univ.image c).image flipEast) (flipEast (c i))) = _
    rw [leave_pondDest F ((af_IsQ _ _).mpr hu), leave_target_flip hu.2.1]
    by_cases hi : i = m
    · rw [ite_eq_left (by rw [hi]), ite_eq_left hi, flipEast_flipEast]
    · rw [ite_eq_right (fun h => hi (hc (af_fl_inj h))), ite_eq_right hi, flipEast_flipEast]
  · change pondDest F (Finset.univ.image c) (c i) = _
    rw [leave_pondDest F hu]
    by_cases hi : i = m
    · rw [ite_eq_left (by rw [hi]), ite_eq_left hi]
    · rw [ite_eq_right (fun h => hi (hc h)), ite_eq_right hi]

/-- A robot without mirror image gives a canonical side. -/
theorem leave_kap_ne_zero {a : ℝ} {X : Finset P} (h : ∃ v ∈ X, mir a v ∉ X) : kap a X ≠ 0 := by
  obtain ⟨v, hv, hm⟩ := h
  obtain ⟨w, hw, hwmax⟩ := (X.filter (fun p => mir a p ∉ X)).exists_max_image (fun p => p 1)
    ⟨v, Finset.mem_filter.mpr ⟨hv, hm⟩⟩
  obtain ⟨u, hu, humax⟩ := ((X.filter (fun p => mir a p ∉ X)).filter
    (fun p => p 1 = w 1)).exists_max_image (fun p => |p 0 - a|)
    ⟨w, Finset.mem_filter.mpr ⟨hw, rfl⟩⟩
  obtain ⟨huF, huy⟩ := Finset.mem_filter.mp hu
  obtain ⟨huX, hum⟩ := Finset.mem_filter.mp huF
  have hK : ∃ u, IsKap a X u := by
    refine ⟨u, huX, hum, fun p hp hpm => ?_⟩
    have hpF : p ∈ X.filter (fun p => mir a p ∉ X) := Finset.mem_filter.mpr ⟨hp, hpm⟩
    rcases lt_or_eq_of_le (hwmax p hpF) with hlt | heq
    · exact Or.inl (hlt.trans_eq huy.symm)
    · exact Or.inr ⟨heq.trans huy.symm, humax p (Finset.mem_filter.mpr ⟨hpF, heq⟩)⟩
  unfold kap
  rw [dite_eq_left hK]
  split_ifs <;> norm_num

/-- A top robot without mirror image puts the configuration in class 3, if no smaller class
applies. -/
theorem leave_exists_isUp {S : Finset P} {v : P} (hv : v ∈ top S) (hm : mir (ax S) v ∉ S) :
    ∃ u, IsUp S u := by
  obtain ⟨u, hu, hmax⟩ := ((top S).filter (fun p => mir (ax S) p ∉ S)).exists_max_image
    (fun p => |p 0 - ax S|) ⟨v, Finset.mem_filter.mpr ⟨hv, hm⟩⟩
  obtain ⟨hut, hum⟩ := Finset.mem_filter.mp hu
  exact ⟨u, hut, hum, fun p hp hpm => hmax p (Finset.mem_filter.mpr ⟨hp, hpm⟩)⟩

/-- An unfinished point of the leg: the mover is still the leaving robot, with the same target. -/
theorem leave_path {S : Finset P} {u q : P} (hu : IsQ S u)
    (hq : q ∈ segment ℝ u (liftQTarget S u)) (hn : q ≠ liftQTarget S u) :
    IsQ (insert q (S.erase u)) q ∧
      liftQTarget (insert q (S.erase u)) q = liftQTarget S u := by
  obtain ⟨hk, hmove⟩ := (liftQPath 0 (leave_width hu) hu hq).2.1 hn
  obtain ⟨hw, hm, v, hv⟩ := liftKindTwo hk
  rw [liftMoveQ 0 hw hm hv] at hmove
  obtain ⟨hvq, ht⟩ := Prod.mk.inj (Option.some.inj hmove)
  subst hvq
  exact ⟨hv, ht⟩

/-- The end of the leg: class 3, not mirror-symmetric. -/
theorem leave_end (G : Multiset P) {S : Finset P} {u : P} (hu : IsQ S u) :
    pondKind G (insert (liftQTarget S u) (S.erase u)) = 3 ∧
      kap (ax (insert (liftQTarget S u) (S.erase u)))
        (insert (liftQTarget S u) (S.erase u)) ≠ 0 := by
  have hw := leave_width hu
  obtain ⟨hfree, -, hend⟩ := liftQPath 0 hw hu (liftRightEndpoint u (liftQTarget S u))
  obtain ⟨-, -, hnQ, v, hv⟩ := liftKindThree (hend rfl)
  have hE : (insert (liftQTarget S u) (S.erase u)).erase (liftQTarget S u) = S.erase u :=
    Finset.erase_insert hfree
  have hd : |liftQTarget S u 0 - ax S| ≤ theta (ax S) (S.erase u) := by
    have hθ : 0 ≤ theta (ax S) (S.erase u) := (abs_nonneg _).trans hu.2.2.1.le
    unfold liftQTarget
    rw [pt_apply0]
    split_ifs
    · rw [show ax S - theta (ax S) (S.erase u) - ax S = -theta (ax S) (S.erase u) by ring,
        abs_neg, abs_of_nonneg hθ]
    · rw [add_sub_cancel_left, abs_of_nonneg hθ]
  have hM : ¬ Matched G (insert (liftQTarget S u) (S.erase u)) :=
    leave_not_matched (u := liftQTarget S u) (a := ax S) G (by rw [hE]; exact hu.2.2.2)
  have hA : ¬ ∃ T, IsAnchor G (insert (liftQTarget S u) (S.erase u)) T :=
    leave_no_anchor (u := liftQTarget S u) (a := ax S) G (by rw [hE]; exact hu.2.2.2)
      (by rw [hE]; exact hd)
  refine ⟨?_, leave_kap_ne_zero ⟨v, (liftTopMem.mp hv.1).1, hv.2.2.2.1⟩⟩
  unfold pondKind
  rw [ite_eq_right hM, ite_eq_right hA, ite_eq_right hnQ,
    ite_eq_left (leave_exists_isUp hv.1 hv.2.2.2.1)]

/-- **Obligation 7 of the design**: `Cert.keep` and `Cert.next` in class 2, a robot leaves the middle
axis. -/
theorem phaseObl_two : PhaseObl 2 := by
  intro F n _ _ _ _ _ c hG hk
  have hc := hG.1
  have hQ : ∃ u, IsQ (Finset.univ.image c) u := by
    by_contra h
    unfold pondKind at hk
    rw [ite_eq_right h] at hk
    split_ifs at hk <;> omega
  obtain ⟨u, hu⟩ := hQ
  obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp hu.1
  have ht := leave_ptgt F hc hu
  constructor
  · intro c' hI
    have hf : ∀ i, i ≠ m → c' i = c i := by
      intro i hi
      have hs := hI.1 i
      rw [ht i true, ite_eq_right hi, segment_same] at hs
      exact Set.mem_singleton_iff.mp hs
    have hseg : c' m ∈ segment ℝ (c m) (liftQTarget (Finset.univ.image c) (c m)) := by
      have hs := hI.1 m
      rwa [ht m true, ite_eq_left rfl] at hs
    have hnd : c' m ≠ liftQTarget (Finset.univ.image c) (c m) := by
      obtain ⟨i, hi⟩ := hI.2
      rw [ht i true] at hi
      by_cases he : i = m
      · rwa [ite_eq_left he, he] at hi
      · rw [ite_eq_right he] at hi
        exact (hi (hf i he)).elim
    obtain ⟨hQ', hT'⟩ := leave_path hu hseg hnd
    obtain ⟨hc', hS⟩ := liftReplaceConfig hc hf (liftQPath 0 (leave_width hu) hu hseg).1
    rw [← hS] at hQ' hT'
    intro i b
    rw [leave_ptgt F hc' hQ' i b, ht i true, hT']
    by_cases hi : i = m
    · rw [ite_eq_left hi, ite_eq_left hi]
    · rw [ite_eq_right hi, ite_eq_right hi, hf i hi]
  · intro _
    have hm : ptgt F c m true = liftQTarget (Finset.univ.image c) (c m) := by
      rw [ht m true, ite_eq_left rfl]
    obtain ⟨hc', hS⟩ := liftReplaceConfig (c' := fun i => ptgt F c i true) (m := m) hc
      (fun i hi => by rw [ht i true, ite_eq_right hi])
      (by
        rw [hm]
        exact (liftQPath 0 (leave_width hu) hu (liftRightEndpoint _ _)).1)
    rw [hm] at hS
    obtain ⟨hk', hkap⟩ := leave_end (nf F) hu
    rw [← hS] at hk' hkap
    refine ⟨⟨hc', hkap⟩, ?_⟩
    unfold pondMeasure
    rw [hk', hk]
    simp

end PondDesign

end MobilityMatters.Survey.PatternFormation.OneAxisAPF
