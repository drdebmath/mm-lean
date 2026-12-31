module

public import MobilityMatters.Survey.Gathering.BhagatCrashOneAxisProgram

@[expose] public section

/-!
# Opacity does not change the destination of `GatheringObstructed`

Hub task #1169 (part of #1164, #772), subtask: the sight lemma ([Bhagat2016Faulttolerant] §4.2-4.3).
With opaque points, a robot at `p` sees every robot of the lowest occupied line strictly above `p`
(the open segments lie strictly between two consecutive occupied heights), its nearest neighbours
on its own line on each side, and a highest robot strictly below it.  So the destination
`bdestB b p S` computed from any set `S` of seen points that contains the positions of the robots
in sight and is contained in the positions of all robots equals the destination computed from all
the positions.

| Source | Lean | Status |
|---|---|---|
| [Bhagat2016Faulttolerant] §4.2-4.3, Algorithm GatheringObstructed (what a robot sees suffices) | `bdestB_sight` | PROVED |
| (helper) a point of an open segment, in coordinates | `bs_seg_coord` | PROVED |
| (helper) toward every other robot position the observer sees a robot on the half-open segment | `bs_sight_point` | PROVED |

Hub task #1193.
-/

namespace MobilityMatters.Survey.Gathering.BhagatCrashOneAxisSight

open MobilityMatters MobilityMatters.Plane
open MobilityMatters.Survey.Gathering.BhagatCrashOneAxisProgram

/-- A point of the open segment `(p, q)` in coordinates. -/
theorem bs_seg_coord {p q z : P} (h : z ∈ openSegment ℝ p q) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ ∀ m : Fin 2, z m = p m + s * (q m - p m) := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := h
  refine ⟨b, hb, by linarith, fun m => ?_⟩
  have : a = 1 - b := by linarith
  subst this
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

open Classical in
/-- Toward any other occupied point `q`, the robot `i` sees a robot on the half-open segment
`(c i, q]` (the one nearest to `c i`). -/
theorem bs_sight_point {k : ℕ} (c : Config k) (i : Fin k) (q : P)
    (hq : q ∈ Finset.univ.image c) (hne : q ≠ c i) :
    ∃ l, SeesOpaque c i l ∧ ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
      ∀ m : Fin 2, c l m = c i m + t * (q m - c i m) := by
  set p := c i with hp
  obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hq
  let T := Finset.univ.filter (fun l => ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
    ∀ m : Fin 2, c l m = p m + t * (q m - p m))
  have hjT : j ∈ T := Finset.mem_filter.2
    ⟨Finset.mem_univ _, 1, one_pos, le_rfl, fun m => by rw [hj]; ring⟩
  obtain ⟨l, hlT, hmin⟩ := Finset.exists_min_image T
    (fun l => (c l 0 - p 0) * (q 0 - p 0) + (c l 1 - p 1) * (q 1 - p 1)) ⟨j, hjT⟩
  obtain ⟨t, ht0, ht1, hlt⟩ := (Finset.mem_filter.1 hlT).2
  refine ⟨l, ?_, t, ht0, ht1, hlt⟩
  intro m _ _ hm
  obtain ⟨s, hs0, hs1, hms⟩ := bs_seg_coord hm
  have hmT : m ∈ T := Finset.mem_filter.2 ⟨Finset.mem_univ _, s * t, mul_pos hs0 ht0,
    by nlinarith, fun k => by rw [hms k, hlt k]; ring⟩
  have hD : 0 < (q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 := by
    by_contra hcon
    apply hne
    have h0 : (q 0 - p 0) ^ 2 = 0 := by
      nlinarith [sq_nonneg (q 0 - p 0), sq_nonneg (q 1 - p 1)]
    have h1 : (q 1 - p 1) ^ 2 = 0 := by
      nlinarith [sq_nonneg (q 0 - p 0), sq_nonneg (q 1 - p 1)]
    exact bc_ext (sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h0))
      (sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h1))
  have hle := hmin m hmT
  simp only at hle
  rw [hms 0, hms 1, hlt 0, hlt 1] at hle
  nlinarith [mul_pos (mul_pos ht0 hD) (sub_pos.2 hs1)]

theorem bdestB_sight {k : ℕ} (c : Config k) (i : Fin k) (S : Finset P) (b : Bool)
    (hsub : S ⊆ Finset.univ.image c)
    (hvis : ∀ j, SeesOpaque c i j → c j ∈ S) :
    bdestB b (c i) S = bdestB b (c i) (Finset.univ.image c) := by
  classical
  have hsee : ∀ x ∈ Finset.univ.image c, x ≠ c i → ∃ y ∈ S, ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
      ∀ m : Fin 2, y m = c i m + t * (x m - c i m) := by
    intro x hx hne
    obtain ⟨l, hl, t, ht0, ht1, hlt⟩ := bs_sight_point c i x hx hne
    exact ⟨c l, hvis l hl, t, ht0, ht1, hlt⟩
  set p := c i with hp
  set A := Finset.univ.image c with hA_def
  have hupsub : upPts p S ⊆ upPts p A := fun x hx => by
    simp only [upPts, Finset.mem_filter] at hx ⊢
    exact ⟨hsub hx.1, hx.2⟩
  have hlinsub : linePts p S ⊆ linePts p A := fun x hx => by
    simp only [linePts, Finset.mem_filter] at hx ⊢
    exact ⟨hsub hx.1, hx.2⟩
  have hdownsub : downPts p S ⊆ downPts p A := fun x hx => by
    simp only [downPts, Finset.mem_filter] at hx ⊢
    exact ⟨hsub hx.1, hx.2⟩
  by_cases hA : (upPts p A).Nonempty
  · -- the lowest occupied line above `p` is seen entirely
    have hS : (upPts p S).Nonempty := by
      obtain ⟨x, hx⟩ := hA
      simp only [upPts, Finset.mem_filter] at hx
      have hne : x ≠ p := by rintro rfl; exact lt_irrefl _ hx.2
      obtain ⟨y, hy, t, ht0, ht1, hyt⟩ := hsee x hx.1 hne
      refine ⟨y, Finset.mem_filter.2 ⟨hy, ?_⟩⟩
      rw [hyt 1]
      nlinarith [mul_pos ht0 (sub_pos.2 hx.2)]
    have eqh : (upPts p S).inf' hS (fun x => x 1) = (upPts p A).inf' hA (fun x => x 1) := by
      apply le_antisymm
      · obtain ⟨x, hx, hxe⟩ := Finset.exists_mem_eq_inf' hA (fun x : P => x 1)
        rw [hxe]
        have hx' := hx
        simp only [upPts, Finset.mem_filter] at hx'
        have hne : x ≠ p := by rintro rfl; exact lt_irrefl _ hx'.2
        obtain ⟨y, hy, t, ht0, ht1, hyt⟩ := hsee x hx'.1 hne
        have hyU : y ∈ upPts p S := by
          simp only [upPts, Finset.mem_filter]
          refine ⟨hy, ?_⟩
          rw [hyt 1]
          nlinarith [mul_pos ht0 (sub_pos.2 hx'.2)]
        calc (upPts p S).inf' hS (fun x => x 1) ≤ y 1 := Finset.inf'_le (fun x : P => x 1) hyU
          _ ≤ x 1 := by
            rw [hyt 1]
            nlinarith [mul_nonneg (sub_nonneg.2 ht1) (sub_pos.2 hx'.2).le]
      · exact Finset.le_inf' _ _ fun y hy => Finset.inf'_le (fun x : P => x 1) (hupsub hy)
    have eqL : (upPts p S).filter (fun x => x 1 = (upPts p A).inf' hA (fun x => x 1)) =
        (upPts p A).filter (fun x => x 1 = (upPts p A).inf' hA (fun x => x 1)) := by
      ext x
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨hupsub h1, h2⟩
      · rintro ⟨h1, h2⟩
        refine ⟨?_, h2⟩
        have hx' := h1
        simp only [upPts, Finset.mem_filter] at hx'
        have hne : x ≠ p := by rintro rfl; exact lt_irrefl _ hx'.2
        obtain ⟨y, hy, t, ht0, ht1, hyt⟩ := hsee x hx'.1 hne
        rcases lt_or_eq_of_le ht1 with ht | ht
        · exfalso
          have hyA : y ∈ upPts p A := by
            simp only [upPts, Finset.mem_filter]
            refine ⟨hsub hy, ?_⟩
            rw [hyt 1]
            nlinarith [mul_pos ht0 (sub_pos.2 hx'.2)]
          have h3 := Finset.inf'_le (fun x : P => x 1) hyA
          have h4 : y 1 < x 1 := by
            rw [hyt 1]
            nlinarith [mul_pos (sub_pos.2 ht) (sub_pos.2 hx'.2)]
          simp only at h3
          linarith
        · have hyx : y = x := bc_ext (by rw [hyt 0, ht]; ring) (by rw [hyt 1, ht]; ring)
          rw [← hyx] at hx' ⊢
          simp only [upPts, Finset.mem_filter]
          exact ⟨hy, hx'.2⟩
    unfold bdestB
    rw [dite_eq_left hS, dite_eq_left hA]
    simp only [eqh, eqL]
  · have hS : ¬ (upPts p S).Nonempty := fun h => hA (h.mono hupsub)
    unfold bdestB
    rw [dite_eq_right hS, dite_eq_right hA]
    have hlin : ∀ x ∈ linePts p A, ∃ y ∈ linePts p S, ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
        y 0 = p 0 + t * (x 0 - p 0) := by
      intro x hx
      simp only [linePts, Finset.mem_filter] at hx
      obtain ⟨hxA, hx1, hxp⟩ := hx
      obtain ⟨y, hy, t, ht0, ht1, hyt⟩ := hsee x hxA hxp
      have hx0 : x 0 ≠ p 0 := fun h => hxp (bc_ext h hx1)
      refine ⟨y, ?_, t, ht0, ht1, hyt 0⟩
      simp only [linePts, Finset.mem_filter]
      have hy1 : y 1 = p 1 := by rw [hyt 1, hx1]; ring
      refine ⟨hy, hy1, fun h => ?_⟩
      have h0 : y 0 = p 0 := by rw [h]
      rw [hyt 0] at h0
      have h5 : t * (x 0 - p 0) = 0 := by linarith
      rcases mul_eq_zero.1 h5 with h' | h'
      · linarith
      · exact hx0 (by linarith)
    by_cases hl : (linePts p A).Nonempty
    · have hlS : (linePts p S).Nonempty := by
        obtain ⟨x, hx⟩ := hl
        obtain ⟨y, hy, -⟩ := hlin x hx
        exact ⟨y, hy⟩
      have hleft : ((linePts p S).filter (fun x => x 0 < p 0)).Nonempty ↔
          ((linePts p A).filter (fun x => x 0 < p 0)).Nonempty := by
        constructor
        · intro h
          exact h.mono (Finset.filter_subset_filter _ hlinsub)
        · rintro ⟨x, hx⟩
          rw [Finset.mem_filter] at hx
          obtain ⟨y, hy, t, ht0, ht1, hy0⟩ := hlin x hx.1
          refine ⟨y, Finset.mem_filter.2 ⟨hy, ?_⟩⟩
          rw [hy0]
          nlinarith [mul_pos ht0 (sub_pos.2 hx.2)]
      have hright : ((linePts p S).filter (fun x => p 0 < x 0)).Nonempty ↔
          ((linePts p A).filter (fun x => p 0 < x 0)).Nonempty := by
        constructor
        · intro h
          exact h.mono (Finset.filter_subset_filter _ hlinsub)
        · rintro ⟨x, hx⟩
          rw [Finset.mem_filter] at hx
          obtain ⟨y, hy, t, ht0, ht1, hy0⟩ := hlin x hx.1
          refine ⟨y, Finset.mem_filter.2 ⟨hy, ?_⟩⟩
          rw [hy0]
          nlinarith [mul_pos ht0 (sub_pos.2 hx.2)]
      have hdmin : (linePts p S).inf' hlS (fun x => |x 0 - p 0|) =
          (linePts p A).inf' hl (fun x => |x 0 - p 0|) := by
        apply le_antisymm
        · obtain ⟨x, hx, hxe⟩ := Finset.exists_mem_eq_inf' hl (fun x : P => |x 0 - p 0|)
          rw [hxe]
          obtain ⟨y, hy, t, ht0, ht1, hy0⟩ := hlin x hx
          calc (linePts p S).inf' hlS (fun x => |x 0 - p 0|) ≤ |y 0 - p 0| :=
                Finset.inf'_le (fun x : P => |x 0 - p 0|) hy
            _ ≤ |x 0 - p 0| := by
              rw [hy0, show p 0 + t * (x 0 - p 0) - p 0 = t * (x 0 - p 0) by ring, abs_mul,
                abs_of_pos ht0]
              nlinarith [abs_nonneg (x 0 - p 0)]
        · exact Finset.le_inf' _ _ fun y hy =>
            Finset.inf'_le (fun x : P => |x 0 - p 0|) (hlinsub hy)
      rw [dite_eq_left hlS, dite_eq_left hl]
      dsimp only
      by_cases hd : (downPts p A).Nonempty
      · have hdS : (downPts p S).Nonempty := by
          obtain ⟨x, hx⟩ := hd
          simp only [downPts, Finset.mem_filter] at hx
          have hne : x ≠ p := by rintro rfl; exact lt_irrefl _ hx.2
          obtain ⟨y, hy, t, ht0, ht1, hyt⟩ := hsee x hx.1 hne
          refine ⟨y, Finset.mem_filter.2 ⟨hy, ?_⟩⟩
          rw [hyt 1]
          nlinarith [mul_pos ht0 (sub_pos.2 hx.2)]
        have hsup : (downPts p S).sup' hdS (fun x => x 1) =
            (downPts p A).sup' hd (fun x => x 1) := by
          apply le_antisymm
          · exact Finset.sup'_le _ _ fun y hy => Finset.le_sup' (fun x : P => x 1) (hdownsub hy)
          · obtain ⟨x, hx, hxe⟩ := Finset.exists_mem_eq_sup' hd (fun x : P => x 1)
            rw [hxe]
            have hx' := hx
            simp only [downPts, Finset.mem_filter] at hx'
            have hne : x ≠ p := by rintro rfl; exact lt_irrefl _ hx'.2
            obtain ⟨y, hy, t, ht0, ht1, hyt⟩ := hsee x hx'.1 hne
            have hyD : y ∈ downPts p S := by
              simp only [downPts, Finset.mem_filter]
              refine ⟨hy, ?_⟩
              rw [hyt 1]
              nlinarith [mul_pos ht0 (sub_pos.2 hx'.2)]
            calc x 1 ≤ y 1 := by
                  rw [hyt 1]
                  nlinarith [mul_nonneg (sub_nonneg.2 ht1) (sub_pos.2 hx'.2).le]
              _ ≤ (downPts p S).sup' hdS (fun x => x 1) :=
                  Finset.le_sup' (fun x : P => x 1) hyD
        rw [dite_eq_left hdS, dite_eq_left hd, hsup]
        simp only [hdmin, hleft, hright]
      · have hdS : ¬ (downPts p S).Nonempty := fun h => hd (h.mono hdownsub)
        rw [dite_eq_right hdS, dite_eq_right hd]
        simp only [hdmin, hleft, hright]
    · have hlS : ¬ (linePts p S).Nonempty := fun h => hl (h.mono hlinsub)
      rw [dite_eq_right hlS, dite_eq_right hl]

end MobilityMatters.Survey.Gathering.BhagatCrashOneAxisSight
