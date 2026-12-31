module

public import MobilityMatters.Techniques.CompleteVisibility.Phase0

@[expose] public section

/-!
# Phase 0 of the FSYNC complete-visibility program is correct

Stub of hub task #1741 (split).  Status: PROVED (hub task #4000).

`ph0Algo` (one colour, one round; [Sharma2016Complete] §3.1 p. 334) takes every injective start of at least three robots
to a non-collinear injective configuration, whatever the frames.  The proof of `phase0_exists` (hub task #1886) after
`refine ⟨ph0Algo, ?_⟩` is this statement.

| Source | Lean | Status |
|---|---|---|
| [Sharma2016Complete] §3.1 p. 334, Phase 0: a collinear start becomes non-collinear in one round | `ph0Algo_correct` | PROVED |

Proof: the proof of `phase0_exists` after `refine ⟨ph0Algo, ?_⟩`, transcribed as the helper `ph0Algo_correct_aux`.
-/

namespace MobilityMatters.Survey.MutualVisibility.LightsFsyncChirality.Vaidyanathan2015Log.Phase0Correct

open MobilityMatters.Plane
open MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV

open MobilityMatters.Assemble.Plane in
/-- The proof of `phase0_exists` (hub task #1943) after `refine ⟨ph0Algo, ?_⟩`. -/
theorem ph0Algo_correct_aux : ph0Algo.Correct StartOk Spread := by
  intro k r _ hstart
  obtain ⟨hinj, hk⟩ := hstart
  set pos : Fin k → P := fun i => (r.conf 0 i).1 with hpos
  have hq : ∀ i, (r.conf 1 i).1 =
      (r.frames 0 i).toGlobal (ph0Rule (viewOf (r.frames 0 i) (r.conf 0) i)) :=
    fun i => congrArg Prod.fst (r.follows 0 (show 0 < ph0Algo.T from Nat.one_pos) i)
  show Spread k fun i => (r.conf 1 i).1
  by_cases hc : Collinear ℝ (Set.range pos)
  swap
  · -- nobody moves
    have hstay : (fun i => (r.conf 1 i).1) = pos := by
      funext i
      rw [hq i]
      apply ph0_stay
      intro hcond
      apply hc
      have h1 : Collinear ℝ (((viewOf (r.frames 0 i) (r.conf 0) i).seen : Set P)) := hcond.1
      rw [ph0_seen_coe, ph0_collinear_toLocal_iff] at h1
      exact (collinear_iff_sight pos hinj i).2 h1
    rw [hstay]
    exact ⟨⟨hinj, hk⟩, hc⟩
  -- the collinear start
  have i0 : Fin k := ⟨0, by omega⟩
  have i1 : Fin k := ⟨1, by omega⟩
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (Set.mem_range_self i0)).1 hc
  choose t ht using fun j => hv (pos j) (Set.mem_range_self j)
  simp only [vadd_eq_add] at ht
  have hv0 : v ≠ 0 := by
    rintro rfl
    have e0 : (⟨0, by omega⟩ : Fin k) = ⟨1, by omega⟩ :=
      hinj (by rw [ht ⟨0, by omega⟩, ht ⟨1, by omega⟩]; simp)
    exact absurd (congrArg Fin.val e0) (by simp)
  have tinj : Function.Injective t := fun a b e => hinj (by rw [ht a, ht b, e])
  have hsub : ∀ a b, pos b - pos a = (t b - t a) • v := fun a b => by
    rw [ht a, ht b]; module
  have hnv : 0 < inner ℝ v v := real_inner_self_pos.2 hv0
  -- parameters of a robot strictly inside a segment of two robots
  have hopen : ∀ a b c, pos a ≠ pos b → pos c ∈ openSegment ℝ (pos a) (pos b) →
      ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ α + β = 1 ∧ t c = α * t a + β * t b ∧ t a ≠ t b := by
    intro a b c hab ⟨α, β, hα, hβ, hαβ, hcomb⟩
    rw [ht a, ht b, ht c] at hcomb
    exact ⟨α, β, hα, hβ, hαβ, ph0_param_comb hv0 hαβ hcomb,
      fun e => hab (by rw [ht a, ht b, e])⟩
  -- every displacement is perpendicular to the line
  have hperp : ∀ i, inner ℝ ((r.conf 1 i).1 - pos i) v = 0 := by
    intro i
    by_cases hcond : ph0Cond (viewOf (r.frames 0 i) (r.conf 0) i)
    · obtain ⟨ja, jb, hab, -, -, hin⟩ := ph0_move (r.frames 0 i) (r.conf 0) i hcond
      rw [← hq i] at hin
      change inner ℝ ((r.conf 1 i).1 - pos i) (pos jb - pos ja) = 0 at hin
      rw [hsub, inner_smul_right] at hin
      have htne : t jb - t ja ≠ 0 :=
        sub_ne_zero.2 (fun e => hab (by rw [show (r.conf 0 ja).1 = pos ja from rfl,
          show (r.conf 0 jb).1 = pos jb from rfl, ht ja, ht jb, e]))
      exact (mul_eq_zero.1 hin).resolve_left htne
    · rw [hq i, ph0_stay _ _ _ hcond, sub_self, inner_zero_left]
  -- the two ends
  obtain ⟨imin, -, hmin⟩ := Finset.univ.exists_min_image t ⟨i0, Finset.mem_univ _⟩
  obtain ⟨imax, -, hmax⟩ := Finset.univ.exists_max_image t ⟨i0, Finset.mem_univ _⟩
  have hend : ∀ i, (∀ j, t i ≤ t j) ∨ (∀ j, t j ≤ t i) → (r.conf 1 i).1 = pos i := by
    intro i hi
    rw [hq i]
    apply ph0_stay
    intro hcond
    obtain ⟨ja, jb, hab, hseg, -, -⟩ := ph0_move (r.frames 0 i) (r.conf 0) i hcond
    obtain ⟨α, β, hα, hβ, hαβ, hti, hne⟩ := hopen ja jb i hab hseg
    rcases hi with hi | hi
    · exact lt_irrefl _ (ph0_strict hα hβ hαβ hti hne (hi ja) (hi jb))
    · exact lt_irrefl _ (ph0_strict hα hβ hαβ (show -t i = α * -t ja + β * -t jb by
        rw [hti]; ring) (fun e => hne (neg_inj.1 e)) (neg_le_neg (hi ja)) (neg_le_neg (hi jb)))
  have hqmin : (r.conf 1 imin).1 = pos imin :=
    hend imin (Or.inl fun j => hmin j (Finset.mem_univ j))
  have hqmax : (r.conf 1 imax).1 = pos imax :=
    hend imax (Or.inr fun j => hmax j (Finset.mem_univ j))
  -- a third robot
  obtain ⟨m, hm1, hm2⟩ : ∃ m, m ≠ imin ∧ m ≠ imax := by
    by_contra hcon
    push Not at hcon
    have hsub2 : (Finset.univ : Finset (Fin k)) ⊆ {imin, imax} := by
      intro j _
      by_cases hj : j = imin
      · simp [hj]
      · simp [hcon j hj]
    have := (Finset.card_le_card hsub2).trans Finset.card_le_two
    simp at this
    omega
  have htm1 : t imin < t m :=
    lt_of_le_of_ne (hmin m (Finset.mem_univ m)) (fun e => hm1 (tinj e).symm)
  have htm2 : t m < t imax :=
    lt_of_le_of_ne (hmax m (Finset.mem_univ m)) (fun e => hm2 (tinj e))
  -- the third robot moves
  have hcondm : ph0Cond (viewOf (r.frames 0 m) (r.conf 0) m) := by
    refine ⟨?_, ?_⟩
    · show Collinear ℝ (((viewOf (r.frames 0 m) (r.conf 0) m).seen : Set P))
      rw [ph0_seen_coe, ph0_collinear_toLocal_iff]
      exact hc.subset (Set.image_subset_range _ _)
    obtain ⟨j, hjm, hjs, hjseg⟩ := exists_sees_on_segment pos hinj m imin hm1
    obtain ⟨l, hlm, hls, hlseg⟩ := exists_sees_on_segment pos hinj m imax hm2
    have htj : t j < t m := by
      obtain ⟨α, β, hα, hβ, hαβ, hcomb⟩ := hjseg
      rw [ht m, ht imin, ht j] at hcomb
      have e := ph0_param_comb hv0 hαβ hcomb
      have e3 : α * t m + β * t m = t m := by rw [← add_mul, hαβ, one_mul]
      have e4 := mul_nonneg hβ (sub_nonneg.2 htm1.le)
      exact lt_of_le_of_ne (by linarith) (fun e' => hjm (tinj e'))
    have htl : t m < t l := by
      obtain ⟨α, β, hα, hβ, hαβ, hcomb⟩ := hlseg
      rw [ht m, ht imax, ht l] at hcomb
      have e := ph0_param_comb hv0 hαβ hcomb
      have e3 : α * t m + β * t m = t m := by rw [← add_mul, hαβ, one_mul]
      have e4 := mul_nonneg hβ (sub_nonneg.2 htm2.le)
      exact lt_of_le_of_ne (by linarith) (fun e' => hlm (tinj e'.symm))
    have hseg : pos m ∈ openSegment ℝ (pos j) (pos l) := by
      rw [ht m, ht j, ht l]; exact ph0_openSegment_of_lt htj htl
    have hjl : pos j ≠ pos l := fun e => by
      have := tinj (show t j = t l by
        have h2 := hsub l j; rw [e, sub_self] at h2
        exact (sub_eq_zero.1 ((smul_eq_zero.1 h2.symm).resolve_right hv0)))
      rw [this] at htj; linarith
    refine ⟨(r.frames 0 m).toLocal (pos j), (ph0_mem_seen _ _ m _).2 ⟨j, Or.inr hjs, rfl⟩,
      (r.frames 0 m).toLocal (pos l), (ph0_mem_seen _ _ m _).2 ⟨l, Or.inr hls, rfl⟩,
      fun e => hjl (by
        have := congrArg (r.frames 0 m).toGlobal e
        rwa [Frame.toGlobal_toLocal, Frame.toGlobal_toLocal] at this), ?_⟩
    have hm := Set.mem_image_of_mem (ph0LocAff (r.frames 0 m)) hseg
    rw [image_openSegment] at hm
    show (r.frames 0 m).toLocal (pos m) ∈ _
    simpa only [ph0LocAff_apply] using hm
  obtain ⟨-, -, -, -, hmne, -⟩ := ph0_move (r.frames 0 m) (r.conf 0) m hcondm
  rw [← hq m] at hmne
  change (r.conf 1 m).1 - pos m ≠ 0 at hmne
  -- conclusion
  have hpar : ∀ i, inner ℝ ((r.conf 1 i).1 - pos i0) v = t i * inner ℝ v v := by
    intro i
    have e : (r.conf 1 i).1 - pos i0 = ((r.conf 1 i).1 - pos i) + (pos i - pos i0) := by abel
    rw [e, inner_add_left, hperp i, hsub, inner_smul_left]
    simp [show t i0 = 0 from by
      have := hsub i0 i0
      rw [sub_self] at this
      have h0 := ht i0
      have : t i0 • v = 0 := by
        have h' : pos i0 = t i0 • v + pos i0 := h0
        exact (add_eq_right.1 h'.symm)
      exact (smul_eq_zero.1 this).resolve_right hv0]
  refine ⟨⟨fun a b e => tinj ?_, hk⟩, ?_⟩
  · have e1 := hpar a
    have e2 := hpar b
    simp only at e
    rw [e] at e1
    rw [e1] at e2
    exact mul_right_cancel₀ hnv.ne' e2
  · intro hcol
    obtain ⟨u, hu⟩ := (collinear_iff_of_mem (Set.mem_range_self (f := fun i => (r.conf 1 i).1) imin)).1 hcol
    obtain ⟨r1, hr1⟩ := hu _ (Set.mem_range_self imax)
    obtain ⟨r2, hr2⟩ := hu _ (Set.mem_range_self m)
    simp only [vadd_eq_add] at hr1 hr2
    set w := (r.conf 1 m).1 - pos m with hw
    have hwv : inner ℝ v w = 0 := by rw [real_inner_comm]; exact hperp m
    have hr1ne : r1 ≠ 0 := by
      rintro rfl
      rw [zero_smul, zero_add, hqmin, hqmax] at hr1
      have := tinj (congrArg t (hinj hr1))
      have := hinj hr1
      rw [this] at htm2; linarith
    have hu0 : inner ℝ u w = 0 := by
      have e : inner ℝ (pos imax - pos imin) w = 0 := by
        rw [hsub, inner_smul_left, hwv]; simp
      rw [← hqmax, hr1, hqmin, add_sub_cancel_right, inner_smul_left] at e
      simpa [hr1ne] using e
    have e : inner ℝ ((r.conf 1 m).1 - pos imin) w = inner ℝ w w := by
      have e' : (r.conf 1 m).1 - pos imin = w + (pos m - pos imin) := by rw [hw]; abel
      rw [e', inner_add_left, hsub, inner_smul_left, hwv]; simp
    rw [hr2, ← hqmin, add_sub_cancel_right, inner_smul_left, hu0] at e
    have e' : inner ℝ w w = 0 := by rw [← e]; ring
    exact hmne (inner_self_eq_zero.1 e')

/-- **Phase 0 is correct** ([Sharma2016Complete] §3.1 p. 334, hub task #1886). -/
theorem ph0Algo_correct : ph0Algo.Correct StartOk Spread := by
  exact ph0Algo_correct_aux

end MobilityMatters.Survey.MutualVisibility.LightsFsyncChirality.Vaidyanathan2015Log.Phase0Correct
