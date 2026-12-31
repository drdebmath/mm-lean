module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFrameGeom
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers03
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FcInj
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FcThetaInj
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FcSeqMem
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FcNextSpec
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FcNextMem
public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupFcNextAbove

@[expose] public section

/-!
# Uniform circle formation in ASYNC: angle sequences, analogy classes and Valid sets in every
similarity frame

Source: [Flocchini2017Uniform] (arXiv version), §4.1 pp. 21-25 and Remark 4.1.13 p. 26.
Subtask of #748 (part A of #732).

On a set with no co-radial points (so the clockwise successor `cwNext` is unique and the centre
is not a robot, unless the set is a single point) a rotation keeps the clockwise angle sequence
`α^(x)` and a reflection turns it into `β^(x)` (its reverse). Hence `μ`, the period, the analogy
and strong analogy classes, `pickClass` and `selectC` commute with frames, and so do relocations,
well-occupied, Ready, Waiting and Valid sets. Points of `SEC(S)` (positive radius) are never
co-radial with respect to their own smallest enclosing disk (`not_isCoRadial_of_onSEC`), which
the analogy classes of `E(S) ∪ R` in `WellOccupied` need.

Every statement below is proved here; the proofs use the frame and SED lemmas of part A1
(`AsyncCircleFrameGeom`, task #759: `frame_cw`, `frame_injective`, `center_frame`, `theta_frame`,
`isSED_center`, `radius_pos`, `onSEC_frame`, `extPts_frame`, `intPts_frame`, …), now proved, and
the axiom audit is clean (propext, Classical.choice, Quot.sound). The key fact: on a non-co-radial set the clockwise angles from `x`
are distinct, `cwSeq S x i` is the point with exactly `i` points before it, `cwSeq S x |S| = x`
(`fc_seq_rank`, `fc_seq_card`), a rotation commutes with `cwNext` (`fc_next_rot`) and a
reflection maps it to the counterclockwise predecessor (`fc_next_refl`).

| Source | Lean name | Status |
| --- | --- | --- |
| §4.1 angle sequences under similarities | `alphaSeq_frame`, `betaSeq_frame`, `mu_frame` | PROVED |
| §4.1 classes, periods | `analogyClass_frame`, `strongClass_frame`, `numClasses_frame`, `period_frame`, `isBiangular_frame`, `isDoubleBiangular_frame`, `pickClass_frame`, `selectC_frame` | PROVED |
| §4.1 sectors, relocations, Valid | `sameSector_frame`, `not_isCoRadial_of_onSEC`, `wellOccupied_frame`, `isReady_frame`, `isWaiting_frame`, `isValid_frame` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane

/-! ## Helpers: clockwise angles modulo `2π`

The `fc_*` aliases below are the old names of the `ucf_*` lemmas of `Shared/Helpers03`. They are kept
only for the files outside this one that still use them; new code should use the `ucf_*` names. -/

alias fc_tm_nonneg := ucf_tm_nonneg

alias fc_tm_neg := ucf_tm_neg

alias fc_tm_zero := ucf_tm_zero

alias fc_tm_sub := ucf_tm_sub

alias fc_cw_mem := ucf_cw_mem

alias fc_cw_trans := ucf_cw_trans

/-- The clockwise angle from a point to itself around any centre `c` is `0` (the reduced argument difference `argAt c a - argAt c a`). -/
theorem fc_cw_self (c a : P) : cw c a a = 0 := by
  unfold cw; rw [sub_self]; exact ucf_tm_zero

alias fc_cw_eq_zero := ucf_cw_eq_zero

alias fc_sameRay_of_arg := ucf_sameRay_of_arg

/-- Thin application of `ucf_eq_of_cw_eq_zero` (`Shared/FcInj`). -/
theorem fc_inj {S : Finset P} (hC : ¬ IsCoRadial S) {a b : P} (ha : a ∈ S) (hb : b ∈ S)
    (h : cw (center S) a b = 0) : a = b :=
  ucf_eq_of_cw_eq_zero hC ha hb h

/-- A member of a non-co-radial set `S` that is distinct from another member `b` cannot be the centre `center S`: if `a = center S`, then `a` and `b` would be distinct points on the same ray from the centre, witnessing `IsCoRadial S`. -/
theorem fc_ne_center {S : Finset P} (hC : ¬ IsCoRadial S) {a b : P} (ha : a ∈ S) (hb : b ∈ S)
    (hab : a ≠ b) : a ≠ center S := by
  intro h
  exact hC ⟨a, ha, b, hb, hab, by rw [h, sub_self]; exact SameRay.zero_left _⟩

/-- Clockwise angles from a fixed point separate the points of a non-co-radial set. -/
theorem fc_theta_inj {S : Finset P} (hC : ¬ IsCoRadial S) {x a b : P} (ha : a ∈ S) (hb : b ∈ S)
    (h : cw (center S) x a = cw (center S) x b) : a = b := by
  exact ucf_theta_inj hC ha hb h

/-! ## The clockwise successor -/

/-- When `S.erase y` is nonempty, `cwNext S y` lies in `S.erase y` and its clockwise angle from `y` around `center S` is least among all points of `S.erase y`: it is the next point clockwise after `y`. -/
theorem fc_next_spec {S : Finset P} {y : P} (h : (S.erase y).Nonempty) :
    cwNext S y ∈ S.erase y ∧ ∀ z ∈ S.erase y, cw (center S) y (cwNext S y) ≤ cw (center S) y z :=
  ucf_next_spec h

/-- If `S.erase y` is empty (so `y` is the only possible point of `S`, or `y ∉ S`), the clockwise successor `cwNext S y` defaults to `y` itself. -/
theorem fc_next_self {S : Finset P} {y : P} (h : ¬ (S.erase y).Nonempty) : cwNext S y = y := by
  unfold cwNext; rw [dite_eq_right h]

/-- Thin application of `ucf_next_mem` (`Shared/FcNextMem`). -/
theorem fc_next_mem {S : Finset P} {y : P} (hy : y ∈ S) : cwNext S y ∈ S :=
  ucf_next_mem hy

/-- The `(i + 1)`-st point in the clockwise sequence `cwSeq S x` is the clockwise successor of the `i`-th point, by definition of `cwSeq` as iteration of `cwNext S`. -/
theorem fc_seq_succ (S : Finset P) (x : P) (i : ℕ) :
    cwSeq S x (i + 1) = cwNext S (cwSeq S x i) :=
  Function.iterate_succ_apply' _ _ _

/-- Every term of the clockwise sequence `cwSeq S x` stays in `S`, provided the starting point `x` is in `S` (no non-co-radiality hypothesis is needed for membership). -/
theorem fc_seq_mem {S : Finset P} {x : P} (hx : x ∈ S) (i : ℕ) : cwSeq S x i ∈ S :=
  ucf_seq_mem hx i

/-- Uniqueness of the clockwise successor on a non-co-radial set: if `m ∈ S.erase y` attains the least clockwise angle from `y` around `center S` among points of `S.erase y`, then `m = cwNext S y`. The hypothesis `hC` is used to identify two points with equal clockwise angles. -/
theorem fc_next_eq {S : Finset P} (hC : ¬ IsCoRadial S) {y m : P} (hm : m ∈ S.erase y)
    (hmin : ∀ z ∈ S.erase y, cw (center S) y m ≤ cw (center S) y z) : cwNext S y = m := by
  obtain ⟨h1, h2⟩ := fc_next_spec ⟨m, hm⟩
  have e : cw (center S) y (cwNext S y) = cw (center S) y m := le_antisymm (h2 m hm) (hmin _ h1)
  exact fc_theta_inj hC (Finset.mem_of_mem_erase h1) (Finset.mem_of_mem_erase hm) e

/-- The clockwise predecessor: `y` is the point whose clockwise angle to `cwNext S y` is least. -/
theorem fc_pred {S : Finset P} (hC : ¬ IsCoRadial S) {y z : P} (hz : z ∈ S)
    (he : (S.erase y).Nonempty) (hzm : z ≠ cwNext S y) :
    cw (center S) y (cwNext S y) ≤ cw (center S) z (cwNext S y) := by
  obtain ⟨hm, hmin⟩ := fc_next_spec he
  by_cases hzy : z = y
  · rw [hzy]
  · have h1 := hmin z (Finset.mem_erase.2 ⟨hzy, hz⟩)
    have hne : cw (center S) y z ≠ cw (center S) y (cwNext S y) := fun h =>
      hzm (fc_theta_inj hC hz (Finset.mem_of_mem_erase hm) h)
    have hlt := lt_of_le_of_ne h1 (Ne.symm hne)
    obtain ⟨a1, a2⟩ := ucf_cw_mem (center S) y (cwNext S y)
    obtain ⟨b1, b2⟩ := ucf_cw_mem (center S) y z
    rw [ucf_cw_trans (center S) y z (cwNext S y), ucf_tm_neg (by linarith) (by linarith)]
    linarith

/-- Above `y` in the clockwise order from `x`, the successor of `y` comes first. -/
theorem fc_next_above {S : Finset P} (hC : ¬ IsCoRadial S) {x y z : P} (hy : y ∈ S)
    (hz : z ∈ S) (hyz : cw (center S) x y < cw (center S) x z) :
    cw (center S) x y < cw (center S) x (cwNext S y) ∧
      cw (center S) x (cwNext S y) ≤ cw (center S) x z :=
  ucf_next_above hC hy hz hyz

/-- At the top of the clockwise order from `x`, the successor is `x`. -/
theorem fc_next_top {S : Finset P} (hC : ¬ IsCoRadial S) {x y : P} (hx : x ∈ S) (hy : y ∈ S)
    (htop : ∀ z ∈ S, cw (center S) x z ≤ cw (center S) x y) : cwNext S y = x := by
  by_cases hyx : y = x
  · subst hyx
    apply fc_next_self
    rintro ⟨z, hz⟩
    have hzS := Finset.mem_of_mem_erase hz
    have h1 := htop z hzS
    rw [fc_cw_self] at h1
    have h2 := (ucf_cw_mem (center S) y z).1
    exact Finset.ne_of_mem_erase hz (fc_inj hC hy hzS (by linarith)).symm
  · have he : (S.erase y).Nonempty := ⟨x, Finset.mem_erase.2 ⟨Ne.symm hyx, hx⟩⟩
    obtain ⟨hm, hmin⟩ := fc_next_spec he
    have hmS := Finset.mem_of_mem_erase hm
    have hmy := Finset.ne_of_mem_erase hm
    have h1 := hmin x (Finset.mem_erase.2 ⟨Ne.symm hyx, hx⟩)
    rw [ucf_cw_trans (center S) x y (cwNext S y), ucf_cw_trans (center S) x y x, fc_cw_self] at h1
    obtain ⟨a1, a2⟩ := ucf_cw_mem (center S) x y
    obtain ⟨c1, c2⟩ := ucf_cw_mem (center S) x (cwNext S y)
    have hy0 : cw (center S) x y ≠ 0 := fun h => hyx (fc_inj hC hx hy h).symm
    have hne : cw (center S) x (cwNext S y) ≠ cw (center S) x y := fun h =>
      hmy (fc_theta_inj hC hmS hy h)
    have hlt := lt_of_le_of_ne (htop _ hmS) hne
    have hpos := lt_of_le_of_ne a1 (Ne.symm hy0)
    rw [ucf_tm_neg (by linarith) (by linarith), ucf_tm_neg (by linarith) (by linarith)] at h1
    exact (fc_inj hC hx hmS (by linarith)).symm

/-- The `i`-th clockwise point from `x` has exactly `i` points before it. -/
theorem fc_seq_rank {S : Finset P} (hC : ¬ IsCoRadial S) {x : P} (hx : x ∈ S) :
    ∀ i, i < S.card →
      (S.filter fun z => cw (center S) x z < cw (center S) x (cwSeq S x i)).card = i :=
  ucf_seq_rank hC hx

/-- The clockwise sequence closes up after `|S|` steps. -/
theorem fc_seq_card {S : Finset P} (hC : ¬ IsCoRadial S) {x : P} (hx : x ∈ S) :
    cwSeq S x S.card = x := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.2 ⟨x, hx⟩).ne'
  rw [hk, fc_seq_succ]
  have hr := fc_seq_rank hC hx k (by omega)
  have hy : cwSeq S x k ∈ S := fc_seq_mem hx k
  apply fc_next_top hC hx hy
  intro z hz
  by_contra hlt
  push Not at hlt
  have hzy : z ≠ cwSeq S x k := by rintro rfl; exact lt_irrefl _ hlt
  have hsub : (S.filter fun w => cw (center S) x w < cw (center S) x (cwSeq S x k)) ⊆
      (S.erase (cwSeq S x k)).erase z := by
    intro w hw
    rw [Finset.mem_filter] at hw
    refine Finset.mem_erase.2 ⟨?_, Finset.mem_erase.2 ⟨?_, hw.1⟩⟩
    · rintro rfl; linarith [hw.2]
    · rintro rfl; exact lt_irrefl _ hw.2
  have := Finset.card_le_card hsub
  have h2 := Finset.card_pos.2 ⟨z, Finset.mem_erase.2 ⟨hzy, hz⟩⟩
  rw [Finset.card_erase_of_mem hy, hk] at h2
  rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hzy, hz⟩), Finset.card_erase_of_mem hy,
    hr, hk] at this
  omega

/-! ## Frames and the clockwise successor -/

/-- The self-case of `cwNext` is preserved under a frame: if `S.erase y` is empty, then so is `(S.image F.toLocal).erase (F.toLocal y)`, and the successor of `F.toLocal y` in the image set is `F.toLocal y` itself. -/
theorem fc_next_self_image (F : Frame) {S : Finset P} {y : P} (he : ¬ (S.erase y).Nonempty) :
    cwNext (S.image F.toLocal) (F.toLocal y) = F.toLocal y := by
  apply fc_next_self
  rintro ⟨z', hz'⟩
  obtain ⟨hne, hT⟩ := Finset.mem_erase.1 hz'
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hT
  exact he ⟨z, Finset.mem_erase.2 ⟨fun h => hne (by rw [h]), hz⟩⟩

/-- An orientation-preserving frame (`0 < F.R.det`) commutes with the clockwise successor: the successor of `F.toLocal y` in `S.image F.toLocal` is the image of the successor of `y` in `S`. The hypotheses `hS` and `hC` give non-co-radiality of the image set, and `hy : y ∈ S` locates the starting point. -/
theorem fc_next_rot (F : Frame) {S : Finset P} (hS : S.Nonempty) (hC : ¬ IsCoRadial S)
    (hd : 0 < F.R.det) {y : P} (hy : y ∈ S) :
    cwNext (S.image F.toLocal) (F.toLocal y) = F.toLocal (cwNext S y) := by
  have hCT : ¬ IsCoRadial (S.image F.toLocal) := by rwa [isCoRadial_frame F hS]
  by_cases he : (S.erase y).Nonempty
  · obtain ⟨hm, hmin⟩ := fc_next_spec he
    have hmS := Finset.mem_of_mem_erase hm
    have hmy := Finset.ne_of_mem_erase hm
    apply fc_next_eq hCT
    · exact Finset.mem_erase.2 ⟨fun h => hmy (frame_injective F h),
        Finset.mem_image_of_mem _ hmS⟩
    · intro z' hz'
      obtain ⟨hz'ne, hz'T⟩ := Finset.mem_erase.1 hz'
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hz'T
      have hzy : z ≠ y := fun h => hz'ne (by rw [h])
      rw [center_frame F hS, frame_cw F _ _ _ (fc_ne_center hC hy hmS (Ne.symm hmy))
          (fc_ne_center hC hmS hy hmy),
        frame_cw F _ _ _ (fc_ne_center hC hy hmS (Ne.symm hmy)) (fc_ne_center hC hz hy hzy),
        ite_eq_left hd, ite_eq_left hd]
      exact hmin z (Finset.mem_erase.2 ⟨hzy, hz⟩)
  · rw [fc_next_self he]; exact fc_next_self_image F he

/-- An orientation-reversing frame (`¬ 0 < F.R.det`) reverses the clockwise order: the clockwise successor of `F.toLocal (cwNext S y)` in `S.image F.toLocal` is `F.toLocal y`, i.e. reflection turns the successor into the predecessor. The hypotheses `hS` and `hC` give non-co-radiality of the image set, and `hy : y ∈ S` locates the starting point. -/
theorem fc_next_refl (F : Frame) {S : Finset P} (hS : S.Nonempty) (hC : ¬ IsCoRadial S)
    (hd : ¬ 0 < F.R.det) {y : P} (hy : y ∈ S) :
    cwNext (S.image F.toLocal) (F.toLocal (cwNext S y)) = F.toLocal y := by
  have hCT : ¬ IsCoRadial (S.image F.toLocal) := by rwa [isCoRadial_frame F hS]
  by_cases he : (S.erase y).Nonempty
  · obtain ⟨hm, _⟩ := fc_next_spec he
    have hmS := Finset.mem_of_mem_erase hm
    have hmy := Finset.ne_of_mem_erase hm
    apply fc_next_eq hCT
    · exact Finset.mem_erase.2 ⟨fun h => hmy (frame_injective F h).symm,
        Finset.mem_image_of_mem _ hy⟩
    · intro z' hz'
      obtain ⟨hz'ne, hz'T⟩ := Finset.mem_erase.1 hz'
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hz'T
      have hzm : z ≠ cwNext S y := fun h => hz'ne (by rw [h])
      rw [center_frame F hS, frame_cw F _ _ _ (fc_ne_center hC hmS hy hmy)
          (fc_ne_center hC hy hmS (Ne.symm hmy)),
        frame_cw F _ _ _ (fc_ne_center hC hmS hy hmy) (fc_ne_center hC hz hmS hzm),
        ite_eq_right hd, ite_eq_right hd]
      exact fc_pred hC hz he hzm
  · rw [fc_next_self he]; exact fc_next_self_image F he

/-- An orientation-preserving frame (`0 < F.R.det`) commutes with the whole clockwise sequence: the `i`-th point from `F.toLocal x` in `S.image F.toLocal` is `F.toLocal` of the `i`-th point from `x` in `S`. Uses `hS`, `hC`, and `hx : x ∈ S`. -/
theorem fc_seq_rot (F : Frame) {S : Finset P} (hS : S.Nonempty) (hC : ¬ IsCoRadial S)
    (hd : 0 < F.R.det) {x : P} (hx : x ∈ S) (i : ℕ) :
    cwSeq (S.image F.toLocal) (F.toLocal x) i = F.toLocal (cwSeq S x i) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [fc_seq_succ, fc_seq_succ, ih, fc_next_rot F hS hC hd (fc_seq_mem hx i)]

/-- An orientation-reversing frame (`¬ 0 < F.R.det`) reverses the clockwise sequence: for `i ≤ S.card`, the `i`-th point from `F.toLocal x` in `S.image F.toLocal` is `F.toLocal` of the `S.card - i`-th point from `x` in `S`. Uses `hS`, `hC`, and `hx : x ∈ S`. -/
theorem fc_seq_refl (F : Frame) {S : Finset P} (hS : S.Nonempty) (hC : ¬ IsCoRadial S)
    (hd : ¬ 0 < F.R.det) {x : P} (hx : x ∈ S) (i : ℕ) (hi : i ≤ S.card) :
    cwSeq (S.image F.toLocal) (F.toLocal x) i = F.toLocal (cwSeq S x (S.card - i)) := by
  induction i with
  | zero => rw [Nat.sub_zero, fc_seq_card hC hx]; rfl
  | succ i ih =>
    have e : S.card - i = (S.card - (i + 1)) + 1 := by omega
    rw [fc_seq_succ, ih (by omega), e, fc_seq_succ, fc_next_refl F hS hC hd (fc_seq_mem hx _)]

/-- If two finsets of lists are equal, their `minmin` depends only on the finset, and proofs are irrelevant. No non-co-radiality or frame hypothesis is involved. -/
theorem fc_min'_congr {s t : Finset (List ℝ)} (h : s = t) (hs : s.Nonempty) (ht : t.Nonempty) :
    s.min' hs = t.min' ht := by
  subst h; rfl

/-- Under a frame `F`, the clockwise angle sequence `alphaSeq` of `F.toLocal x` in the image set `S.image F.toLocal` is `alphaSeq S x` when the frame is orientation-preserving (`0 < F.R.det`) and `betaSeq S x` (its reverse) when it is orientation-reversing. The hypotheses `hS : S.Nonempty`, `hC : ¬ IsCoRadial S` and `hx : x ∈ S` locate the starting point and give the non-co-radiality needed for the clockwise successor to commute with the frame. -/
theorem alphaSeq_frame (F : Frame) {S : Finset P} (hS : S.Nonempty) (hC : ¬ IsCoRadial S)
    {x : P} (hx : x ∈ S) :
    alphaSeq (S.image F.toLocal) (F.toLocal x) =
      if 0 < F.R.det then alphaSeq S x else betaSeq S x := by
  have hcard : (S.image F.toLocal).card = S.card :=
    Finset.card_image_of_injective _ (frame_injective F)
  by_cases hd : 0 < F.R.det
  · rw [ite_eq_left hd]
    apply List.ext_getElem
    · simp [alphaSeq, hcard]
    · intro i h1 h2
      simp only [alphaSeq, List.getElem_ofFn]
      rw [fc_seq_rot F hS hC hd hx, fc_seq_rot F hS hC hd hx, theta_frame F hS]
  · rw [ite_eq_right hd]
    apply List.ext_getElem
    · simp [alphaSeq, betaSeq, hcard]
    · intro i h1 h2
      have hi : i < S.card := by simpa [alphaSeq, hcard] using h1
      simp only [betaSeq, alphaSeq, List.getElem_reverse, List.getElem_ofFn, List.length_ofFn]
      rw [fc_seq_refl F hS hC hd hx i (by omega), fc_seq_refl F hS hC hd hx (i + 1) (by omega),
        theta_frame F hS]
      have e1 : S.card - (i + 1) = S.card - 1 - i := by omega
      have e2 : S.card - 1 - i + 1 = S.card - i := by omega
      rw [e1, e2]
      unfold theta
      exact EuclideanGeometry.angle_comm _ _ _

/-- Under a frame `F`, the counterclockwise angle sequence `betaSeq` of `F.toLocal x` in `S.image F.toLocal` is `betaSeq S x` when the frame is orientation-preserving (`0 < F.R.det`) and `alphaSeq S x` when it is orientation-reversing: `betaSeq` is the reverse of `alphaSeq`, so the two sequences are interchanged exactly when orientation is reversed. The hypotheses `hS`, `hC` and `hx` are as in `alphaSeq_frame`. -/
theorem betaSeq_frame (F : Frame) {S : Finset P} (hS : S.Nonempty) (hC : ¬ IsCoRadial S)
    {x : P} (hx : x ∈ S) :
    betaSeq (S.image F.toLocal) (F.toLocal x) =
      if 0 < F.R.det then betaSeq S x else alphaSeq S x := by
  rw [betaSeq, alphaSeq_frame F hS hC hx]
  split_ifs
  · rfl
  · simp [betaSeq]

/-- `mu S x` is the lexicographically smaller of `alphaSeq S x` and `betaSeq S x`. A frame only interchanges those two sequences (`alphaSeq_frame`, `betaSeq_frame`), so their minimum is unchanged: `mu` of `F.toLocal x` in `S.image F.toLocal` equals `mu S x`. The hypotheses `hS`, `hC` and `hx` are as in `alphaSeq_frame`. -/
theorem mu_frame (F : Frame) {S : Finset P} (hS : S.Nonempty) (hC : ¬ IsCoRadial S)
    {x : P} (hx : x ∈ S) :
    mu (S.image F.toLocal) (F.toLocal x) = mu S x := by
  rw [mu, mu, alphaSeq_frame F hS hC hx, betaSeq_frame F hS hC hx]
  split_ifs
  · rfl
  · exact min_comm _ _

/-- The analogy class of `F.toLocal x` in `S.image F.toLocal` is the image under `F.toLocal` of the analogy class of `x` in `S`: `analogyClass` filters `S` by equality of `mu`, and `mu` is frame-invariant (`mu_frame`), so membership is preserved. The hypotheses `hS`, `hC` and `hx` are as in `alphaSeq_frame`. -/
theorem analogyClass_frame (F : Frame) {S : Finset P} (hS : S.Nonempty) (hC : ¬ IsCoRadial S)
    {x : P} (hx : x ∈ S) :
    analogyClass (S.image F.toLocal) (F.toLocal x) = (analogyClass S x).image F.toLocal := by
  ext z'
  simp only [analogyClass, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, h⟩
    refine ⟨z, ⟨hz, ?_⟩, rfl⟩
    rwa [mu_frame F hS hC hz, mu_frame F hS hC hx] at h
  · rintro ⟨z, ⟨hz, h⟩, rfl⟩
    exact ⟨⟨z, hz, rfl⟩, by rw [mu_frame F hS hC hz, mu_frame F hS hC hx]; exact h⟩

/-- For `x, z ∈ S`, equality of the clockwise angle sequences in the image set, `alphaSeq (S.image F.toLocal) (F.toLocal z) = alphaSeq (S.image F.toLocal) (F.toLocal x)`, holds iff the corresponding angle sequences in `S` are equal. In the orientation-preserving case both sides are unchanged; in the orientation-reversing case both become `betaSeq`s, and equality of the reverses is equivalent to equality of the original sequences. The hypotheses `hS` and `hC` are as in `alphaSeq_frame`. -/
theorem fc_alpha_eq_iff (F : Frame) {S : Finset P} (hS : S.Nonempty) (hC : ¬ IsCoRadial S)
    {x z : P} (hx : x ∈ S) (hz : z ∈ S) :
    alphaSeq (S.image F.toLocal) (F.toLocal z) = alphaSeq (S.image F.toLocal) (F.toLocal x) ↔
      alphaSeq S z = alphaSeq S x := by
  rw [alphaSeq_frame F hS hC hx, alphaSeq_frame F hS hC hz]
  split_ifs
  · rfl
  · simp [betaSeq]

/-- The strong analogy class of `F.toLocal x` in `S.image F.toLocal` is the image under `F.toLocal` of the strong analogy class of `x` in `S`: `strongClass` filters `S` by equality of `alphaSeq`, and equality of `alphaSeq` is preserved by a frame (`fc_alpha_eq_iff`). The hypotheses `hS`, `hC` and `hx` are as in `alphaSeq_frame`. -/
theorem strongClass_frame (F : Frame) {S : Finset P} (hS : S.Nonempty) (hC : ¬ IsCoRadial S)
    {x : P} (hx : x ∈ S) :
    strongClass (S.image F.toLocal) (F.toLocal x) = (strongClass S x).image F.toLocal := by
  ext z'
  simp only [strongClass, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, h⟩
    exact ⟨z, ⟨hz, (fc_alpha_eq_iff F hS hC hx hz).1 h⟩, rfl⟩
  · rintro ⟨z, ⟨hz, h⟩, rfl⟩
    exact ⟨⟨z, hz, rfl⟩, (fc_alpha_eq_iff F hS hC hx hz).2 h⟩

/-- `numClasses` counts the distinct values of `mu` over `S`. Since `mu` is frame-invariant (`mu_frame`) at every point of `S`, the image set of `mu` over `S.image F.toLocal` is the image of the corresponding set over `S`, and the count is unchanged. The hypotheses `hS` and `hC` give the non-co-radiality needed for `mu_frame`. -/
theorem numClasses_frame (F : Frame) {S : Finset P} (hS : S.Nonempty) (hC : ¬ IsCoRadial S) :
    numClasses (S.image F.toLocal) = numClasses S := by
  unfold numClasses
  rw [Finset.image_image]
  congr 1
  apply Finset.image_congr
  intro z hz
  exact mu_frame F hS hC (Finset.mem_coe.1 hz)

/-- `period` counts the distinct clockwise angle sequences `alphaSeq` over `S`. An orientation-preserving frame leaves each sequence unchanged; an orientation-reversing frame replaces each by its reverse, and reversal is injective, so the number of distinct sequences is unchanged. The hypotheses `hS` and `hC` give the non-co-radiality needed for `alphaSeq_frame`. -/
theorem period_frame (F : Frame) {S : Finset P} (hS : S.Nonempty) (hC : ¬ IsCoRadial S) :
    period (S.image F.toLocal) = period S := by
  unfold period
  rw [Finset.image_image]
  by_cases hd : 0 < F.R.det
  · congr 1
    apply Finset.image_congr
    intro z hz
    simp only [Function.comp, alphaSeq_frame F hS hC (Finset.mem_coe.1 hz), ite_eq_left hd]
  · have : S.image (alphaSeq (S.image F.toLocal) ∘ F.toLocal) =
        (S.image (alphaSeq S)).image List.reverse := by
      rw [Finset.image_image]
      apply Finset.image_congr
      intro z hz
      simp only [Function.comp, alphaSeq_frame F hS hC (Finset.mem_coe.1 hz), ite_eq_right hd, betaSeq]
    rw [this, Finset.card_image_of_injective _ List.reverse_injective]

/-- `IsBiangular S` means `period S = 2`. Since `period` is frame-invariant (`period_frame`), `S.image F.toLocal` is biangular iff `S` is. The hypotheses `hS` and `hC` are those needed for `period_frame`. -/
theorem isBiangular_frame (F : Frame) {S : Finset P} (hS : S.Nonempty) (hC : ¬ IsCoRadial S) :
    IsBiangular (S.image F.toLocal) ↔ IsBiangular S := by
  unfold IsBiangular; rw [period_frame F hS hC]

/-- The smallest clockwise angle sequence `alphaMin` of `S.image F.toLocal` is `alphaMin S` when the frame is orientation-preserving (`0 < F.R.det`) and `betaMin S` when it is orientation-reversing: each `alphaSeq` in the image set is an `alphaSeq` of `S` in the first case and a `betaSeq` of `S` in the second, and `fc_min'_congr` identifies the minima. The hypothesis `hS` ensures both sets are nonempty, so neither `alphaMin` nor `betaMin` falls back to the empty list. -/
theorem fc_alphaMin (F : Frame) {S : Finset P} (hS : S.Nonempty) (hC : ¬ IsCoRadial S) :
    alphaMin (S.image F.toLocal) = if 0 < F.R.det then alphaMin S else betaMin S := by
  have hT : (S.image F.toLocal).Nonempty := hS.image _
  unfold alphaMin betaMin
  simp only [dite_eq_left hT, dite_eq_left hS]
  split_ifs with hd
  · apply fc_min'_congr
    rw [Finset.image_image]
    apply Finset.image_congr
    intro z hz
    simp only [Function.comp, alphaSeq_frame F hS hC (Finset.mem_coe.1 hz), ite_eq_left hd]
  · apply fc_min'_congr
    rw [Finset.image_image]
    apply Finset.image_congr
    intro z hz
    simp only [Function.comp, alphaSeq_frame F hS hC (Finset.mem_coe.1 hz), ite_eq_right hd]

/-- The smallest counterclockwise angle sequence `betaMin` of `S.image F.toLocal` is `betaMin S` when the frame is orientation-preserving (`0 < F.R.det`) and `alphaMin S` when it is orientation-reversing, by the symmetric argument to `fc_alphaMin` using `betaSeq_frame`. The hypothesis `hS` ensures both sets are nonempty, so neither `alphaMin` nor `betaMin` falls back to the empty list. -/
theorem fc_betaMin (F : Frame) {S : Finset P} (hS : S.Nonempty) (hC : ¬ IsCoRadial S) :
    betaMin (S.image F.toLocal) = if 0 < F.R.det then betaMin S else alphaMin S := by
  have hT : (S.image F.toLocal).Nonempty := hS.image _
  unfold alphaMin betaMin
  simp only [dite_eq_left hT, dite_eq_left hS]
  split_ifs with hd
  · apply fc_min'_congr
    rw [Finset.image_image]
    apply Finset.image_congr
    intro z hz
    simp only [Function.comp, betaSeq_frame F hS hC (Finset.mem_coe.1 hz), ite_eq_left hd]
  · apply fc_min'_congr
    rw [Finset.image_image]
    apply Finset.image_congr
    intro z hz
    simp only [Function.comp, betaSeq_frame F hS hC (Finset.mem_coe.1 hz), ite_eq_right hd]

/-- `IsDoubleBiangular` is preserved under the frame `F`: the image `S.image F.toLocal` is double-biangular (bi-periodic with `period = 4` and `numClasses = 2`) if and only if `S` is. The hypotheses `hS : S.Nonempty` and `hC : ¬ IsCoRadial S` are the ones needed for the frame commutation of the period, the number of analogy classes, and the minimum angle sequences. -/
theorem isDoubleBiangular_frame (F : Frame) {S : Finset P} (hS : S.Nonempty)
    (hC : ¬ IsCoRadial S) :
    IsDoubleBiangular (S.image F.toLocal) ↔ IsDoubleBiangular S := by
  unfold IsDoubleBiangular IsBiPeriodic IsPeriodic
  rw [period_frame F hS hC, numClasses_frame F hS hC,
    Finset.card_image_of_injective _ (frame_injective F), fc_alphaMin F hS hC, fc_betaMin F hS hC]
  by_cases hd : 0 < F.R.det
  · rw [ite_eq_left hd, ite_eq_left hd]
  · rw [ite_eq_right hd, ite_eq_right hd]
    constructor <;> rintro ⟨⟨h1, h2⟩, h3, h4⟩ <;> exact ⟨⟨h1, h2.symm⟩, h3, h4⟩

/-- `pickClass` commutes with the frame `F`: picking the analogy class of `S` with the least `mu` among those satisfying `Q` (`∅` if there is none) and then applying `F.toLocal` gives the same result as picking, in `S.image F.toLocal`, the class satisfying the corresponding predicate `Q'`. The hypothesis `hQ` says exactly that correspondence for every `x ∈ S`: `Q' ((analogyClass S x).image F.toLocal)` holds iff `Q (analogyClass S x)` holds. The hypotheses `hS` and `hC` are used for the frame commutation of analogy classes and of `mu`. -/
theorem pickClass_frame (F : Frame) {S : Finset P} (hS : S.Nonempty) (hC : ¬ IsCoRadial S)
    (Q Q' : Finset P → Prop)
    (hQ : ∀ x ∈ S, Q' ((analogyClass S x).image F.toLocal) ↔ Q (analogyClass S x)) :
    pickClass (S.image F.toLocal) Q' = (pickClass S Q).image F.toLocal := by
  classical
  have hA : ((S.image F.toLocal).filter fun x => Q' (analogyClass (S.image F.toLocal) x)) =
      (S.filter fun x => Q (analogyClass S x)).image F.toLocal := by
    ext z'
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, h⟩
      rw [analogyClass_frame F hS hC hz] at h
      exact ⟨z, ⟨hz, (hQ z hz).1 h⟩, rfl⟩
    · rintro ⟨z, ⟨hz, h⟩, rfl⟩
      exact ⟨⟨z, hz, rfl⟩, by rw [analogyClass_frame F hS hC hz]; exact (hQ z hz).2 h⟩
  unfold pickClass
  by_cases h : (S.filter fun x => Q (analogyClass S x)).Nonempty
  · have h' : ((S.image F.toLocal).filter fun x =>
        Q' (analogyClass (S.image F.toLocal) x)).Nonempty := by
      rw [hA]; exact h.image _
    rw [dite_eq_left h', dite_eq_left h]
    have hm : (((S.image F.toLocal).filter fun x =>
        Q' (analogyClass (S.image F.toLocal) x)).image (mu (S.image F.toLocal))).min'
          (h'.image _) =
        ((S.filter fun x => Q (analogyClass S x)).image (mu S)).min' (h.image _) := by
      apply fc_min'_congr
      rw [hA, Finset.image_image]
      apply Finset.image_congr
      intro z hz
      exact mu_frame F hS hC (Finset.mem_filter.1 (Finset.mem_coe.1 hz)).1
    rw [hm]
    ext z'
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, e⟩
      exact ⟨z, ⟨hz, by rwa [mu_frame F hS hC hz] at e⟩, rfl⟩
    · rintro ⟨z, ⟨hz, e⟩, rfl⟩
      exact ⟨⟨z, hz, rfl⟩, by rw [mu_frame F hS hC hz]; exact e⟩
  · have h' : ¬ ((S.image F.toLocal).filter fun x =>
        Q' (analogyClass (S.image F.toLocal) x)).Nonempty := by
      rw [hA, Finset.image_nonempty]; exact h
    rw [dite_eq_right h', dite_eq_right h, Finset.image_empty]

/-- Analogy classes are determined by any of their members: if `e' ∈ analogyClass S e`, then `analogyClass S e' = analogyClass S e`. Membership means `mu S e' = mu S e`, so the two filters defining the classes have the same defining condition. -/
theorem fc_analogy_uniq (S : Finset P) (e e' : P) (h : e' ∈ analogyClass S e) :
    analogyClass S e' = analogyClass S e := by
  have h' := (Finset.mem_filter.1 h).2
  ext z; simp only [analogyClass, Finset.mem_filter, h']

/-- Strong analogy classes are determined by any of their members: if `e' ∈ strongClass S e`, then `strongClass S e' = strongClass S e`. Membership means `alphaSeq S e' = alphaSeq S e`, so the two filters defining the classes have the same defining condition. -/
theorem fc_strong_uniq (S : Finset P) (e e' : P) (h : e' ∈ strongClass S e) :
    strongClass S e' = strongClass S e := by
  have h' := (Finset.mem_filter.1 h).2
  ext z; simp only [strongClass, Finset.mem_filter, h']

open Classical in
/-- Membership in `extPts S` unfolds to its definition as a filter of `S` by `OnSEC S`: an external point `e` lies in `S` and lies on `SEC S`. -/
theorem fc_ext_mem {S : Finset P} {e : P} (h : e ∈ extPts S) : e ∈ S ∧ OnSEC S e :=
  Finset.mem_filter.1 h

open Classical in
/-- Membership in `intPts S` unfolds to its definition as a filter of `S` by `¬ OnSEC S`: an internal point `z` lies in `S` and does not lie on `SEC S`. -/
theorem fc_int_mem {S : Finset P} {z : P} (h : z ∈ intPts S) : z ∈ S ∧ ¬ OnSEC S z :=
  Finset.mem_filter.1 h

/-- When `C` witnesses the defining existential for `extClass cls S` — namely, `C = cls e` for some `e ∈ extPts S`, `extPts S ⊆ C`, and some `y ∈ C` with `¬ OnSEC S y` — then `extClass cls S = some C`. The hypothesis `hu` (classes are determined by any of their members) makes the chosen witness equal to this `C`. -/
theorem fc_extClass_some {cls : P → Finset P} {S C : Finset P}
    (hu : ∀ e e', e' ∈ cls e → cls e' = cls e)
    (hC : (∃ e ∈ extPts S, C = cls e) ∧ extPts S ⊆ C ∧ ∃ y ∈ C, ¬ OnSEC S y) :
    extClass cls S = some C := by
  have h : ∃ C, (∃ e ∈ extPts S, C = cls e) ∧ extPts S ⊆ C ∧ ∃ y ∈ C, ¬ OnSEC S y := ⟨C, hC⟩
  unfold extClass
  rw [dite_eq_left h]
  congr 1
  obtain ⟨⟨e, _, he1⟩, hsub, _⟩ := Classical.choose_spec h
  obtain ⟨⟨e', he', rfl⟩, _, _⟩ := hC
  rw [he1] at hsub ⊢
  exact (hu e e' (hsub he')).symm

/-- If no finset `C` witnesses the defining existential for `extClass cls S` (a `cls`-class of an external point containing all of `extPts S` and some point off `SEC S`), then `extClass cls S = none`. -/
theorem fc_extClass_none {cls : P → Finset P} {S : Finset P}
    (h : ¬ ∃ C, (∃ e ∈ extPts S, C = cls e) ∧ extPts S ⊆ C ∧ ∃ y ∈ C, ¬ OnSEC S y) :
    extClass cls S = none := by
  unfold extClass; rw [dite_eq_right h]

/-- `extClass` commutes with the frame `F`: applying `F.toLocal` pointwise to the result of `extClass cls S` gives `extClass cls' (S.image F.toLocal)`, where `cls'` is the transported class family. The hypotheses `hu` and `hu'` say each family is determined by any of its members, and `hcls` says `cls' (F.toLocal e) = (cls e).image F.toLocal` for every `e ∈ S`. The hypothesis `hS` supports the frame commutation of `extPts` and `OnSEC`. -/
theorem fc_extClass_frame (F : Frame) {S : Finset P} (hS : S.Nonempty) {cls cls' : P → Finset P}
    (hu : ∀ e e', e' ∈ cls e → cls e' = cls e) (hu' : ∀ e e', e' ∈ cls' e → cls' e' = cls' e)
    (hcls : ∀ e ∈ S, cls' (F.toLocal e) = (cls e).image F.toLocal) :
    extClass cls' (S.image F.toLocal) = (extClass cls S).map (fun C => C.image F.toLocal) := by
  by_cases h : ∃ C, (∃ e ∈ extPts S, C = cls e) ∧ extPts S ⊆ C ∧ ∃ y ∈ C, ¬ OnSEC S y
  · obtain ⟨C, hC⟩ := h
    rw [fc_extClass_some hu hC]
    obtain ⟨⟨e, he, rfl⟩, hsub, y, hy, hny⟩ := hC
    have heS : e ∈ S := (fc_ext_mem he).1
    apply fc_extClass_some hu'
    refine ⟨⟨F.toLocal e, ?_, (hcls e heS).symm⟩, ?_, F.toLocal y, Finset.mem_image_of_mem _ hy, ?_⟩
    · rw [extPts_frame F hS]; exact Finset.mem_image_of_mem _ he
    · rw [extPts_frame F hS]; exact Finset.image_subset_image hsub
    · rwa [onSEC_frame F hS]
  · rw [fc_extClass_none h]
    apply fc_extClass_none
    rintro ⟨C', ⟨e', he', rfl⟩, hsub, y', hy', hny⟩
    rw [extPts_frame F hS] at he' hsub
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 he'
    have heS : e ∈ S := (fc_ext_mem he).1
    rw [hcls e heS] at hsub hy'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hy'
    exact h ⟨cls e, ⟨e, he, rfl⟩, (Finset.image_subset_image_iff (frame_injective F)).1 hsub,
      y, hy, by rwa [onSEC_frame F hS] at hny⟩

/-- Existence of a point of `C` off the smallest enclosing circle is preserved under the frame `F`: the image `C.image F.toLocal` contains a point off `SEC (S.image F.toLocal)` if and only if `C` contains a point off `SEC S`. The hypothesis `hS : S.Nonempty` supports `onSEC_frame`. -/
theorem fc_exists_notOnSEC (F : Frame) {S : Finset P} (hS : S.Nonempty) (C : Finset P) :
    (∃ y ∈ C.image F.toLocal, ¬ OnSEC (S.image F.toLocal) y) ↔ ∃ y ∈ C, ¬ OnSEC S y := by
  constructor
  · rintro ⟨y', hy', h⟩
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hy'
    exact ⟨y, hy, by rwa [onSEC_frame F hS] at h⟩
  · rintro ⟨y, hy, h⟩
    exact ⟨F.toLocal y, Finset.mem_image_of_mem _ hy, by rwa [onSEC_frame F hS]⟩

/-- The selected class `selectC` commutes with the frame `F`: `selectC (S.image F.toLocal) = (selectC S).image F.toLocal`. The hypotheses `hS : S.Nonempty` and `hC : ¬ IsCoRadial S` are used for the frame commutation of `IsBiangular`, `IsDoubleBiangular`, the strong and analogy classes, and `pickClass`. -/
theorem selectC_frame (F : Frame) {S : Finset P} (hS : S.Nonempty) (hC : ¬ IsCoRadial S) :
    selectC (S.image F.toLocal) = (selectC S).image F.toLocal := by
  classical
  have hb : (if IsBiangular (S.image F.toLocal) then
      extClass (strongClass (S.image F.toLocal)) (S.image F.toLocal) else none) =
      (if IsBiangular S then extClass (strongClass S) S else none).map
        (fun C => C.image F.toLocal) := by
    by_cases h : IsBiangular S
    · rw [ite_eq_left ((isBiangular_frame F hS hC).2 h), ite_eq_left h]
      exact fc_extClass_frame F hS (fc_strong_uniq S) (fc_strong_uniq _)
        (fun e he => strongClass_frame F hS hC he)
    · rw [ite_eq_right (fun h' => h ((isBiangular_frame F hS hC).1 h')), ite_eq_right h]; rfl
  have hdb : (if IsDoubleBiangular (S.image F.toLocal) then
      extClass (analogyClass (S.image F.toLocal)) (S.image F.toLocal) else none) =
      (if IsDoubleBiangular S then extClass (analogyClass S) S else none).map
        (fun C => C.image F.toLocal) := by
    by_cases h : IsDoubleBiangular S
    · rw [ite_eq_left ((isDoubleBiangular_frame F hS hC).2 h), ite_eq_left h]
      exact fc_extClass_frame F hS (fc_analogy_uniq S) (fc_analogy_uniq _)
        (fun e he => analogyClass_frame F hS hC he)
    · rw [ite_eq_right (fun h' => h ((isDoubleBiangular_frame F hS hC).1 h')), ite_eq_right h]; rfl
  have hinj := frame_injective F
  have hQ : ∀ x ∈ S,
      ((∃ y ∈ (analogyClass S x).image F.toLocal, ¬ OnSEC (S.image F.toLocal) y) ∧
        ∀ z ∈ S.image F.toLocal, (∃ y ∈ analogyClass (S.image F.toLocal) z,
          ¬ OnSEC (S.image F.toLocal) y) →
          ((analogyClass S x).image F.toLocal).card ≤
            (analogyClass (S.image F.toLocal) z).card) ↔
      ((∃ y ∈ analogyClass S x, ¬ OnSEC S y) ∧
        ∀ z ∈ S, (∃ y ∈ analogyClass S z, ¬ OnSEC S y) →
          (analogyClass S x).card ≤ (analogyClass S z).card) := by
    intro x _
    rw [fc_exists_notOnSEC F hS, Finset.card_image_of_injective _ hinj]
    apply and_congr Iff.rfl
    constructor
    · intro h z hz hex
      have := h (F.toLocal z) (Finset.mem_image_of_mem _ hz)
        (by rw [analogyClass_frame F hS hC hz, fc_exists_notOnSEC F hS]; exact hex)
      rwa [analogyClass_frame F hS hC hz, Finset.card_image_of_injective _ hinj] at this
    · intro h z' hz' hex
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hz'
      rw [analogyClass_frame F hS hC hz, fc_exists_notOnSEC F hS] at hex
      rw [analogyClass_frame F hS hC hz, Finset.card_image_of_injective _ hinj]
      exact h z hz hex
  unfold selectC
  rw [hb, hdb]
  generalize (if IsBiangular S then extClass (strongClass S) S else none) = o1
  generalize (if IsDoubleBiangular S then extClass (analogyClass S) S else none) = o2
  rcases o1 with _ | C1 <;> rcases o2 with _ | C2
  · exact pickClass_frame F hS hC _ _ hQ
  · rfl
  · rfl
  · rfl

/-- Per point `e`: the clockwise angle from `x` to `y` is below that to `e` iff it is below the
clockwise angle from `e` to `y`. -/
theorem fc_lt_iff (c x y e : P) : cw c x y < cw c x e ↔ cw c x y < cw c e y := by
  rw [ucf_cw_trans c x e y]
  obtain ⟨h1, h2⟩ := ucf_cw_mem c x y
  obtain ⟨h3, h4⟩ := ucf_cw_mem c x e
  by_cases h : cw c x y < cw c x e
  · rw [ucf_tm_neg (by linarith) (by linarith)]; constructor <;> intro _ <;> linarith
  · push Not at h
    rw [ucf_tm_nonneg (by linarith) (by linarith)]; constructor <;> intro hh <;> linarith

/-- `SameSector` is preserved under the frame `F`: `x` and `y` lie in the same main sector of `E` around `c` if and only if `F.toLocal x` and `F.toLocal y` lie in the same main sector of `E.image F.toLocal` around `F.toLocal c`. The hypotheses `hx`, `hy` and `hE` say that `x`, `y` and every point of `E` differ from `c`, as required by `frame_cw`. -/
theorem sameSector_frame (F : Frame) (c : P) (E : Finset P) (x y : P) (hx : x ≠ c)
    (hy : y ≠ c) (hE : ∀ e ∈ E, e ≠ c) :
    SameSector (F.toLocal c) (E.image F.toLocal) (F.toLocal x) (F.toLocal y) ↔
      SameSector c E x y := by
  unfold SameSector
  rw [frame_cw F c x y hx hy, frame_cw F c y x hy hx]
  have A : ∀ (K : ℝ) (a : P), a ≠ c →
      ((∀ e' ∈ E.image F.toLocal, K < cw (F.toLocal c) (F.toLocal a) e') ↔
        ∀ e ∈ E, K < if 0 < F.R.det then cw c a e else cw c e a) := by
    intro K a ha
    constructor
    · intro h e he
      have := h (F.toLocal e) (Finset.mem_image_of_mem _ he)
      rwa [frame_cw F c a e ha (hE e he)] at this
    · intro h e' he'
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 he'
      rw [frame_cw F c a e ha (hE e he)]; exact h e he
  rw [A _ x hx, A _ y hy]
  by_cases hd : 0 < F.R.det
  · simp only [ite_eq_left hd]
  · simp only [ite_eq_right hd]
    constructor
    · rintro (h | h)
      · exact Or.inr fun e he => (fc_lt_iff c y x e).2 (h e he)
      · exact Or.inl fun e he => (fc_lt_iff c x y e).2 (h e he)
    · rintro (h | h)
      · exact Or.inr fun e he => (fc_lt_iff c x y e).1 (h e he)
      · exact Or.inl fun e he => (fc_lt_iff c y x e).1 (h e he)

/-- The SED centre of at least two points on a circle lies strictly inside that circle. -/
theorem fc_center_inside {T : Finset P} {c : P} {ρ : ℝ} {x y : P} (hx : x ∈ T)
    (hy : y ∈ T) (hxy : x ≠ y) (hT : ∀ t ∈ T, dist t c = ρ) : dist (center T) c < ρ := by
  have hTn : T.Nonempty := ⟨x, hx⟩
  obtain ⟨hcov, hmin⟩ := isSED_center hTn
  have hr' : 0 < radius T := radius_pos hx hy hxy
  have hle : radius T ≤ ρ := hmin c ρ (fun t ht => (hT t ht).le)
  by_contra hcon
  push Not at hcon
  set c' := center T with hc'
  set ρ' := radius T with hρ'
  set d := dist c' c with hddef
  have hd : 0 < d := by linarith
  have hdd : ρ ^ 2 ≤ d ^ 2 := by nlinarith
  have hρρ : ρ' ^ 2 ≤ ρ ^ 2 := by nlinarith
  set t := ρ' ^ 2 / (2 * d ^ 2) with htdef
  have ht0 : 0 < t := by positivity
  have htd : t * d ^ 2 = ρ' ^ 2 / 2 := by rw [htdef]; field_simp
  have ht1 : t ≤ 1 := by nlinarith
  set m := c' - t • (c' - c) with hm
  have key : ∀ z ∈ T, dist z m ^ 2 ≤ (1 - t) * ρ' ^ 2 + t ^ 2 * d ^ 2 := by
    intro z hz
    have hz1 : dist z c = ρ := hT z hz
    have hz2 : dist z c' ≤ ρ' := hcov z hz
    rw [dist_eq_norm] at hz1 hz2 ⊢
    have e1 : z - m = (z - c') + t • (c' - c) := by rw [hm]; abel
    have e2 : z - c = (z - c') + (c' - c) := by abel
    have hdn : ‖c' - c‖ = d := (dist_eq_norm c' c).symm
    have h3 := norm_add_sq_real (z - c') (c' - c)
    rw [← e2, hz1, hdn] at h3
    rw [e1, norm_add_sq_real, norm_smul, real_inner_smul_right, Real.norm_eq_abs, abs_of_pos ht0,
      hdn]
    have hzn : 0 ≤ ‖z - c'‖ := norm_nonneg _
    have hA : ‖z - c'‖ ^ 2 ≤ ρ' ^ 2 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.2 ht1) (sub_nonneg.2 hA), mul_nonneg ht0.le (sub_nonneg.2 hdd)]
  have htd2 : t ^ 2 * d ^ 2 = t * (ρ' ^ 2 / 2) := by rw [← htd]; ring
  have hlt : (1 - t) * ρ' ^ 2 + t ^ 2 * d ^ 2 < ρ' ^ 2 := by
    rw [htd2]; nlinarith [mul_pos ht0 (pow_pos hr' 2)]
  have hsq := hmin m (√((1 - t) * ρ' ^ 2 + t ^ 2 * d ^ 2))
    (fun z hz => le_trans (le_abs_self _) (Real.abs_le_sqrt (key z hz)))
  have := (Real.sqrt_lt' hr').2 hlt
  linarith

theorem not_isCoRadial_of_onSEC {S T : Finset P} (hr : 0 < radius S)
    (hT : ∀ t ∈ T, OnSEC S t) : ¬ IsCoRadial T := by
  have _hr := hr
  rintro ⟨x, hx, y, hy, hxy, hray⟩
  have hin := fc_center_inside hx hy hxy (fun t ht => hT t ht)
  have hxc : dist x (center S) = radius S := hT x hx
  have hyc : dist y (center S) = radius S := hT y hy
  have hxc' : x - center T ≠ 0 := by
    intro h; rw [sub_eq_zero] at h; rw [h] at hxc; linarith
  have hyc' : y - center T ≠ 0 := by
    intro h; rw [sub_eq_zero] at h; rw [h] at hyc; linarith
  obtain ⟨r1, r2, hr1, hr2, hrr⟩ := hray.exists_pos hxc' hyc'
  have E1 : ‖x - center T‖ ^ 2 + 2 * inner ℝ (x - center T) (center T - center S) +
      ‖center T - center S‖ ^ 2 = radius S ^ 2 := by
    rw [← norm_add_sq_real, ← hxc, dist_eq_norm]; congr 2; abel
  have E2 : ‖y - center T‖ ^ 2 + 2 * inner ℝ (y - center T) (center T - center S) +
      ‖center T - center S‖ ^ 2 = radius S ^ 2 := by
    rw [← norm_add_sq_real, ← hyc, dist_eq_norm]; congr 2; abel
  have E3 : r1 ^ 2 * ‖x - center T‖ ^ 2 = r2 ^ 2 * ‖y - center T‖ ^ 2 := by
    have := congrArg (fun v => ‖v‖ ^ 2) hrr
    simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hr1, abs_of_pos hr2, mul_pow] at this
    exact this
  have E4 : r1 * inner ℝ (x - center T) (center T - center S) =
      r2 * inner ℝ (y - center T) (center T - center S) := by
    have := congrArg (fun v => inner ℝ v (center T - center S)) hrr
    simp only [real_inner_smul_left] at this
    exact this
  have hD : ‖center T - center S‖ ^ 2 < radius S ^ 2 := by
    rw [← dist_eq_norm]
    exact pow_lt_pow_left₀ hin dist_nonneg two_ne_zero
  have key : (r1 - r2) * (r1 * (radius S ^ 2 - ‖center T - center S‖ ^ 2) +
      r2 * ‖y - center T‖ ^ 2) = 0 := by
    linear_combination (-r1 ^ 2) * E1 + r1 * r2 * E2 + E3 + 2 * r1 * E4
  have hpos : 0 < r1 * (radius S ^ 2 - ‖center T - center S‖ ^ 2) + r2 * ‖y - center T‖ ^ 2 := by
    have := mul_pos hr1 (sub_pos.2 hD)
    positivity
  have hr12 : r1 = r2 := by
    rcases mul_eq_zero.1 key with h | h
    · linarith
    · linarith
  rw [← hr12] at hrr
  have hab : x - center T = y - center T := smul_right_injective P hr1.ne' hrr
  exact hxy (sub_left_inj.1 hab)

theorem fc_noCoRad_onSEC {S T : Finset P} (hT : ∀ t ∈ T, OnSEC S t) : ¬ IsCoRadial T := by
  by_cases hr : 0 < radius S
  · exact not_isCoRadial_of_onSEC hr hT
  · rintro ⟨x, hx, y, hy, hxy, _⟩
    have h1 : dist x (center S) = radius S := hT x hx
    have h2 : dist y (center S) = radius S := hT y hy
    have h3 := dist_nonneg (x := x) (y := center S)
    have h4 : dist x (center S) = 0 := by linarith
    have h5 : dist y (center S) = 0 := by linarith
    rw [dist_eq_zero] at h4 h5
    exact hxy (h4.trans h5.symm)

theorem fc_int_pos {S : Finset P} (hS : S.Nonempty) {z : P} (hz : z ∈ intPts S) :
    0 < radius S := by
  obtain ⟨hzS, hz'⟩ := fc_int_mem hz
  have h1 := (isSED_center hS).1 z hzS
  have h2 : dist z (center S) ≠ radius S := hz'
  have h3 := dist_nonneg (x := z) (y := center S)
  exact lt_of_le_of_lt h3 (lt_of_le_of_ne h1 h2)

theorem fc_int_ne {S : Finset P} (hS : S.Nonempty) (hC : ¬ IsCoRadial S) {z : P}
    (hz : z ∈ intPts S) : z ≠ center S := by
  have hzS := (fc_int_mem hz).1
  have hr := fc_int_pos hS hz
  have : ∃ y ∈ S, y ≠ z := by
    by_contra hno
    push Not at hno
    have := (isSED_center hS).2 z 0 (fun y hy => by rw [hno y hy, dist_self])
    linarith
  obtain ⟨y, hy, hyz⟩ := this
  exact fc_ne_center hC hzS hy (Ne.symm hyz)

theorem fc_sec_ne {S : Finset P} (hr : 0 < radius S) {p : P} (hp : OnSEC S p) :
    p ≠ center S := by
  intro h
  have : dist p (center S) = radius S := hp
  rw [h, dist_self] at this
  linarith

theorem fc_reloc_iff (F : Frame) {S : Finset P} (hS : S.Nonempty) (hC : ¬ IsCoRadial S)
    (f : P → P) :
    IsRelocationMap (S.image F.toLocal) (fun z => F.toLocal (f (F.toGlobal z))) ↔
      IsRelocationMap S f := by
  unfold IsRelocationMap
  rw [intPts_frame F hS, center_frame F hS, extPts_frame F hS]
  have hfg : ∀ z, F.toLocal (f (F.toGlobal (F.toLocal z))) = F.toLocal (f z) := fun z => by
    rw [Frame.toGlobal_toLocal]
  have hpt : ∀ z ∈ intPts S,
      (OnSEC (S.image F.toLocal) (F.toLocal (f z)) ∧
        SameSector (F.toLocal (center S)) ((extPts S).image F.toLocal) (F.toLocal z)
          (F.toLocal (f z))) ↔
      (OnSEC S (f z) ∧ SameSector (center S) (extPts S) z (f z)) := by
    intro z hz
    rw [onSEC_frame F hS]
    have hr := fc_int_pos hS hz
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, (sameSector_frame F _ _ _ _ (fc_int_ne hS hC hz) (fc_sec_ne hr h1)
        (fun e he => fc_sec_ne hr (fc_ext_mem he).2)).1 h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, (sameSector_frame F _ _ _ _ (fc_int_ne hS hC hz) (fc_sec_ne hr h1)
        (fun e he => fc_sec_ne hr (fc_ext_mem he).2)).2 h2⟩
  constructor
  · rintro ⟨hinj, hmap⟩
    refine ⟨?_, ?_⟩
    · intro a ha b hb hab
      have := hinj (Finset.mem_image_of_mem F.toLocal (Finset.mem_coe.1 ha))
        (Finset.mem_image_of_mem F.toLocal (Finset.mem_coe.1 hb)) (by simp only [hfg, hab])
      exact frame_injective F this
    · intro z hz
      have := hmap (F.toLocal z) (Finset.mem_image_of_mem _ hz)
      simp only [hfg] at this
      exact (hpt z hz).1 this
  · rintro ⟨hinj, hmap⟩
    refine ⟨?_, ?_⟩
    · intro a' ha' b' hb' hab
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 ha')
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hb')
      simp only [hfg] at hab
      rw [hinj ha hb (frame_injective F hab)]
    · intro z' hz'
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hz'
      simp only [hfg]
      exact (hpt z hz).2 (hmap z hz)

theorem fc_isAnalogyClass_frame (F : Frame) {U C : Finset P} (hC : ¬ IsCoRadial U) :
    IsAnalogyClass (U.image F.toLocal) (C.image F.toLocal) ↔ IsAnalogyClass U C := by
  rcases U.eq_empty_or_nonempty with rfl | hU
  · simp [IsAnalogyClass]
  constructor
  · rintro ⟨x', hx', h⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hx'
    rw [analogyClass_frame F hU hC hx] at h
    exact ⟨x, hx, Finset.image_injective (frame_injective F) h⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨F.toLocal x, Finset.mem_image_of_mem _ hx, (analogyClass_frame F hU hC hx).symm⟩

theorem fc_union_onSEC {S : Finset P} {f : P → P} (hf : IsRelocationMap S f) :
    ∀ t ∈ extPts S ∪ (intPts S).image f, OnSEC S t := by
  intro t ht
  rcases Finset.mem_union.1 ht with h | h
  · exact (fc_ext_mem h).2
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 h
    exact (hf.2 z hz).1

theorem wellOccupied_frame (F : Frame) {S : Finset P} (hS : S.Nonempty) (hC : ¬ IsCoRadial S) :
    WellOccupied (S.image F.toLocal) ↔ WellOccupied S := by
  unfold WellOccupied IsRelocation
  constructor
  · rintro ⟨R', ⟨f', hf', rfl⟩, hcls⟩
    have hff : (fun z => F.toLocal ((fun w => F.toGlobal (f' (F.toLocal w))) (F.toGlobal z))) =
        f' := by
      funext z; simp only [Frame.toLocal_toGlobal]
    have hf : IsRelocationMap S (fun w => F.toGlobal (f' (F.toLocal w))) := by
      rw [← fc_reloc_iff F hS hC, hff]; exact hf'
    refine ⟨(intPts S).image (fun w => F.toGlobal (f' (F.toLocal w))), ⟨_, hf, rfl⟩, ?_⟩
    have hR : (intPts (S.image F.toLocal)).image f' =
        ((intPts S).image (fun w => F.toGlobal (f' (F.toLocal w)))).image F.toLocal := by
      rw [intPts_frame F hS, Finset.image_image, Finset.image_image]
      congr 1; funext z; simp only [Function.comp, Frame.toLocal_toGlobal]
    rw [hR, extPts_frame F hS, ← Finset.image_union] at hcls
    exact (fc_isAnalogyClass_frame F (fc_noCoRad_onSEC (fc_union_onSEC hf))).1 hcls
  · rintro ⟨R, ⟨f, hf, rfl⟩, hcls⟩
    refine ⟨((intPts S).image f).image F.toLocal,
      ⟨fun z => F.toLocal (f (F.toGlobal z)), (fc_reloc_iff F hS hC f).2 hf, ?_⟩, ?_⟩
    · rw [intPts_frame F hS, Finset.image_image, Finset.image_image]
      congr 1; funext z; simp only [Function.comp, Frame.toGlobal_toLocal]
    · rw [extPts_frame F hS, ← Finset.image_union]
      exact (fc_isAnalogyClass_frame F (fc_noCoRad_onSEC (fc_union_onSEC hf))).2 hcls

theorem isReady_frame (F : Frame) {S : Finset P} (hS : S.Nonempty) (hC : ¬ IsCoRadial S) :
    IsReady (S.image F.toLocal) ↔ IsReady S := by
  unfold IsReady
  rw [wellOccupied_frame F hS hC]
  apply and_congr _ Iff.rfl
  constructor
  · intro h x hx
    have := h _ (Finset.mem_image_of_mem F.toLocal hx)
    rwa [onSEC_frame F hS, inSED3_frame F hS] at this
  · intro h x' hx'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hx'
    rw [onSEC_frame F hS, inSED3_frame F hS]; exact h x hx

theorem isWaiting_frame (F : Frame) {S : Finset P} (hS : S.Nonempty) (hC : ¬ IsCoRadial S) :
    IsWaiting (S.image F.toLocal) ↔ IsWaiting S := by
  unfold IsWaiting
  rw [intPts_frame F hS]
  apply and_congr
  · constructor
    · intro h x hx
      have := h _ (Finset.mem_image_of_mem F.toLocal hx)
      rwa [inInt3_frame F hS] at this
    · intro h x' hx'
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hx'
      rw [inInt3_frame F hS]; exact h x hx
  · constructor
    · intro h x hx y hy
      have := h _ (Finset.mem_image_of_mem F.toLocal hx) _ (Finset.mem_image_of_mem F.toLocal hy)
      rwa [mu_frame F hS hC (fc_int_mem hx).1,
        mu_frame F hS hC (fc_int_mem hy).1] at this
    · intro h x' hx' y' hy'
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hx'
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hy'
      rw [mu_frame F hS hC (fc_int_mem hx).1, mu_frame F hS hC (fc_int_mem hy).1]
      exact h x hx y hy

theorem isValid_frame (F : Frame) {S : Finset P} (hS : S.Nonempty) :
    IsValid (S.image F.toLocal) ↔ IsValid S := by
  unfold IsValid
  rw [Finset.card_image_of_injective _ (frame_injective F), isCoRadial_frame F hS,
    isHalfDisk_frame F hS]
  by_cases hC : IsCoRadial S
  · simp [hC]
  · rw [isReady_frame F hS hC, isWaiting_frame F hS hC]

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
