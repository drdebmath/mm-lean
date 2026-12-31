module

public import MobilityMatters.Survey.Gathering.LimitedCompassEvents

@[expose] public section

/-!
# Vertical progress and gathering once the axes are fixed

| Source | Lean declarations | Status |
| --- | --- | --- |
| Flocchini et al. (2005), Lemma 4.13 and Theorem 4.2, pp. 164–166 | vertical_stabilizes, stationary_connected_gathers | PROVED (native event run, `δ = V = 1`, rigid in effect) |

Proof outline.  `flDest` never raises the `y` coordinate, so the planned point of every robot is
never above it and positions only descend (`vc_planned_le`, `vc_pos_succ_le`).  Once the axes are
fixed (`T`), every planned point stays on its robot's axis (`planned_reached`), so a new target
from a Look is either the robot's own point or the position of a robot seen below on its axis
(`vc_flDest_vertical`).  Hence the positions and targets stay above their minimum at `T`, each
`y` coordinate converges to its infimum, and if some robot never reached its infimum `L`, a cut
just above `L` that no other robot ever enters (finitely many robots, Lemma 4.13) keeps the
robots approaching `L` above the cut forever, a contradiction.  For a stationary suffix every
robot is a fixed point of `flDest` (fresh Looks by `looks_cofinal`, `planned_reached`); the
topmost point on the leftmost axis has no robot on its left or above, so it sees no robot at all
(Theorem 4.2), and connectivity puts every robot on it.
-/

namespace MobilityMatters.Survey.Gathering.LimitedCompassRun

open Classical MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Plane MobilityMatters.Survey.Gathering.Models
open MobilityMatters.Survey.Gathering.LimitedCompassProgram

/-- Two points with equal coordinates are equal. -/
theorem vc_point_eq {p q : P} (hx : p 0 = q 0) (hy : p 1 = q 1) : p = q := by
  apply PiLp.ext
  intro i
  fin_cases i
  · exact hx
  · exact hy

/-- A coordinate of a point of a segment is a convex combination of the endpoints'. -/
theorem vc_segment_coord {a b x : P} (hx : x ∈ segment ℝ a b) (c : Fin 2) :
    ∃ s u : ℝ, 0 ≤ s ∧ 0 ≤ u ∧ s + u = 1 ∧ x c = s * a c + u * b c := by
  obtain ⟨s, u, hs, hu, hsu, rfl⟩ := hx
  exact ⟨s, u, hs, hu, hsu, by simp⟩

theorem vc_segment_ge {a b x : P} (hx : x ∈ segment ℝ a b) (c : Fin 2) {m : ℝ}
    (ha : m ≤ a c) (hb : m ≤ b c) : m ≤ x c := by
  obtain ⟨s, u, hs, hu, hsu, he⟩ := vc_segment_coord hx c
  rw [he]
  have h1 := mul_le_mul_of_nonneg_left ha hs
  have h2 := mul_le_mul_of_nonneg_left hb hu
  have h3 : m = s * m + u * m := by rw [← add_mul, hsu, one_mul]
  linarith

theorem vc_segment_le {a b x : P} (hx : x ∈ segment ℝ a b) (c : Fin 2) (hb : b c ≤ a c) :
    x c ≤ a c := by
  obtain ⟨s, u, hs, hu, hsu, he⟩ := vc_segment_coord hx c
  rw [he]
  have h2 := mul_le_mul_of_nonneg_left hb hu
  have h3 : a c = s * a c + u * a c := by rw [← add_mul, hsu, one_mul]
  linarith

theorem vc_right_gt (p : P) (S : Finset P) (hR : (rightPts p S).Nonempty) :
    p 0 < (rightPts p S).inf' hR (fun x => x 0) :=
  (Finset.lt_inf'_iff hR).mpr fun x hx => (Finset.mem_filter.mp hx).2

/-- `flDest` never raises the robot. -/
theorem vc_flDest_y_le (p : P) (S : Finset P) : flDest p S 1 ≤ p 1 := by
  by_cases he : (leftPts p S).Nonempty ∨ (abovePts p S).Nonempty
  · rw [flDest, if_pos he]
  by_cases hR : (rightPts p S).Nonempty
  · by_cases hb : (belowPts p S).Nonempty
    · rw [flDest, if_neg he, dif_pos hR, if_pos hb]
      change p 1 + Real.sqrt (1 - (min ((rightPts p S).inf' hR (fun x => x 0) - p 0)
          (Real.sqrt 3 / 2)) ^ 2) - 1 ≤ p 1
      have h1 : Real.sqrt (1 - (min ((rightPts p S).inf' hR (fun x => x 0) - p 0)
          (Real.sqrt 3 / 2)) ^ 2) ≤ 1 := by
        rw [Real.sqrt_le_one]
        nlinarith [sq_nonneg (min ((rightPts p S).inf' hR (fun x => x 0) - p 0)
          (Real.sqrt 3 / 2))]
      linarith
    · rw [flDest, if_neg he, dif_pos hR, if_neg hb]
      exact le_rfl
  · by_cases hb : (belowPts p S).Nonempty
    · rw [flDest, if_neg he, dif_neg hR, dif_pos hb]
      change (belowPts p S).sup' hb (fun x => x 1) ≤ p 1
      exact Finset.sup'_le hb _ fun x hx => (Finset.mem_filter.mp hx).2.2.le
    · rw [flDest, if_neg he, dif_neg hR, dif_neg hb]

/-- A destination on the robot's own axis is the robot's point or a seen point below it. -/
theorem vc_flDest_vertical (p : P) (S : Finset P) (h : flDest p S 0 = p 0) :
    flDest p S = p ∨ ∃ x ∈ S, flDest p S = x := by
  by_cases he : (leftPts p S).Nonempty ∨ (abovePts p S).Nonempty
  · left
    rw [flDest, if_pos he]
  by_cases hR : (rightPts p S).Nonempty
  · exfalso
    have hgt := vc_right_gt p S hR
    by_cases hb : (belowPts p S).Nonempty
    · rw [flDest, if_neg he, dif_pos hR, if_pos hb] at h
      change p 0 + min ((rightPts p S).inf' hR (fun x => x 0) - p 0) (Real.sqrt 3 / 2) = p 0
        at h
      have hpos : 0 < min ((rightPts p S).inf' hR (fun x => x 0) - p 0) (Real.sqrt 3 / 2) :=
        lt_min (by linarith) (by positivity)
      linarith
    · rw [flDest, if_neg he, dif_pos hR, if_neg hb] at h
      change (rightPts p S).inf' hR (fun x => x 0) = p 0 at h
      linarith
  · by_cases hb : (belowPts p S).Nonempty
    · right
      obtain ⟨x, hx, hxe⟩ := Finset.exists_mem_eq_sup' hb (fun x : P => x 1)
      have hxm := Finset.mem_filter.mp hx
      refine ⟨x, (Finset.mem_filter.mp hxm.1).1, ?_⟩
      rw [flDest, if_neg he, dif_neg hR, dif_pos hb]
      exact vc_point_eq hxm.2.1.symm hxe
    · left
      rw [flDest, if_neg he, dif_neg hR, dif_neg hb]

/-- A robot with nobody on its left or above that sees a robot on its right or below moves. -/
theorem vc_flDest_moves (p : P) (S : Finset P)
    (he : ¬ ((leftPts p S).Nonempty ∨ (abovePts p S).Nonempty))
    (hm : (rightPts p S).Nonempty ∨ (belowPts p S).Nonempty) : flDest p S ≠ p := by
  intro h
  by_cases hR : (rightPts p S).Nonempty
  · have hgt := vc_right_gt p S hR
    have h0 := congrArg (fun q : P => q 0) h
    by_cases hb : (belowPts p S).Nonempty
    · simp only at h0
      rw [flDest, if_neg he, dif_pos hR, if_pos hb] at h0
      change p 0 + min ((rightPts p S).inf' hR (fun x => x 0) - p 0) (Real.sqrt 3 / 2) = p 0
        at h0
      have hpos : 0 < min ((rightPts p S).inf' hR (fun x => x 0) - p 0) (Real.sqrt 3 / 2) :=
        lt_min (by linarith) (by positivity)
      linarith
    · simp only at h0
      rw [flDest, if_neg he, dif_pos hR, if_neg hb] at h0
      change (rightPts p S).inf' hR (fun x => x 0) = p 0 at h0
      linarith
  · have hb := hm.resolve_left hR
    have h1 := congrArg (fun q : P => q 1) h
    simp only at h1
    rw [flDest, if_neg he, dif_neg hR, dif_pos hb] at h1
    change (belowPts p S).sup' hb (fun x => x 1) = p 1 at h1
    have hlt : (belowPts p S).sup' hb (fun x => x 1) < p 1 :=
      (Finset.sup'_lt_iff hb).mpr fun x hx => (Finset.mem_filter.mp hx).2.2
    linarith

/-- Planned points are never above their robots. -/
theorem vc_planned_le {k : ℕ} {F : Multiset P} (r : Run k F) (hfr : FramesOK r) :
    ∀ t i, planned r t i 1 ≤ r.posAt t i 1 := by
  intro t
  induction t with
  | zero =>
    intro i
    have h0 : (r.state 0).phase i = .idle := rfl
    rw [planned, h0]
  | succ t ih =>
    intro i
    have hseg := pos_succ_segment r t i
    rw [planned_succ r hfr]
    by_cases hl : r.Looks t i
    · rw [if_pos hl]
      have hp : planned r t i = r.posAt t i := by rw [planned, hl.2]
      rw [hp, segment_same, Set.mem_singleton_iff] at hseg
      rw [hseg]
      exact vc_flDest_y_le _ _
    · rw [if_neg hl]
      exact vc_segment_ge hseg 1 (ih i) le_rfl

theorem vc_pos_succ_le {k : ℕ} {F : Multiset P} (r : Run k F) (hfr : FramesOK r) (t : ℕ)
    (i : Fin k) : r.posAt (t + 1) i 1 ≤ r.posAt t i 1 :=
  vc_segment_le (pos_succ_segment r t i) 1 (vc_planned_le r hfr t i)

theorem vc_pos_antitone {k : ℕ} {F : Multiset P} (r : Run k F) (hfr : FramesOK r)
    (i : Fin k) {s t : ℕ} (h : s ≤ t) : r.posAt t i 1 ≤ r.posAt s i 1 :=
  antitone_nat_of_succ_le (f := fun t => r.posAt t i 1) (fun t => vc_pos_succ_le r hfr t i) h

/-- After the axes are fixed, a planned point either persists or copies a robot's position. -/
theorem vc_plan_step {k : ℕ} {F : Multiset P} (r : Run k F) (hfr : FramesOK r) (hf : r.Fair)
    {T : ℕ} (haxes : ∀ t ≥ T, ∀ i, r.posAt t i 0 = r.posAt T i 0) {t : ℕ} (ht : T ≤ t)
    (i : Fin k) : planned r (t + 1) i = planned r t i ∨ ∃ l, planned r (t + 1) i = r.posAt t l := by
  have hps := planned_succ r hfr t i
  by_cases hl : r.Looks t i
  · right
    rw [if_pos hl] at hps
    obtain ⟨u, hu, hpu⟩ := planned_reached r hfr hf (t + 1) i
    have hx : flDest (r.posAt t i) (Finset.univ.image (r.posAt t)) 0 = r.posAt t i 0 := by
      rw [← hps, ← hpu, haxes u (by omega), haxes t ht]
    rcases vc_flDest_vertical _ _ hx with h | ⟨x, hx, h⟩
    · exact ⟨i, hps.trans h⟩
    · obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨l, hps.trans h⟩
  · left
    rw [if_neg hl] at hps
    exact hps

/-- Once all axes are fixed, every robot reaches a final position in finitely many events. -/
theorem vertical_stabilizes {k : ℕ} {F : Multiset P} (r : Run k F) (hfr : FramesOK r)
    (hf : r.Fair) {T : ℕ} (haxes : ∀ t ≥ T, ∀ i, r.posAt t i 0 = r.posAt T i 0) :
    ∃ U ≥ T, ∀ t ≥ U, ∀ i, r.posAt t i = r.posAt U i := by
  have hZY := vc_planned_le r hfr
  have hanti := vc_pos_antitone r hfr
  -- a lower bound for all positions and planned points after `T`
  set m : ℝ := -∑ j, |planned r T j 1| with hm
  have hlow : ∀ t ≥ T, ∀ j, m ≤ planned r t j 1 := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      intro j
      have h1 : |planned r T j 1| ≤ ∑ j, |planned r T j 1| :=
        Finset.single_le_sum (f := fun j => |planned r T j 1|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ j)
      have h2 := neg_abs_le (planned r T j 1)
      linarith
    | succ t ht ih =>
      intro j
      rcases vc_plan_step r hfr hf haxes ht j with h | ⟨l, h⟩
      · rw [h]; exact ih j
      · rw [h]; exact (ih l).trans (hZY t l)
  have hbdd : ∀ j, BddBelow (Set.range fun s => r.posAt (T + s) j 1) := by
    intro j
    refine ⟨m, ?_⟩
    rintro _ ⟨s, rfl⟩
    exact (hlow (T + s) (by omega) j).trans (hZY _ j)
  let L : Fin k → ℝ := fun j => ⨅ s, r.posAt (T + s) j 1
  have hLle : ∀ t ≥ T, ∀ j, L j ≤ r.posAt t j 1 := by
    intro t ht j
    have h := ciInf_le (hbdd j) (t - T)
    rwa [show T + (t - T) = t by omega] at h
  have hLlt : ∀ j a, L j < a → ∃ t ≥ T, r.posAt t j 1 < a := by
    intro j a h
    obtain ⟨s, hs⟩ := exists_lt_of_ciInf_lt h
    exact ⟨T + s, by omega, hs⟩
  let Stab : Fin k → Prop := fun j => ∃ s ≥ T, r.posAt s j 1 = L j
  by_cases hall : ∀ j, Stab j
  · choose s hsT hs using hall
    refine ⟨max T (Finset.univ.sup s), le_max_left _ _, ?_⟩
    have hfin : ∀ t ≥ max T (Finset.univ.sup s), ∀ j, r.posAt t j 1 = L j := by
      intro t ht j
      have hsj : s j ≤ t :=
        (Finset.le_sup (f := s) (Finset.mem_univ j)).trans ((le_max_right _ _).trans ht)
      exact le_antisymm ((hanti j hsj).trans (hs j).le)
        (hLle t ((le_max_left _ _).trans ht) j)
    intro t ht j
    apply vc_point_eq
    · rw [haxes t ((le_max_left _ _).trans ht), haxes _ (le_max_left _ _)]
    · rw [hfin t ht j, hfin _ le_rfl j]
  · exfalso
    obtain ⟨i, hi⟩ := not_forall.mp hall
    set L0 := L i with hL0
    let B : Fin k → Prop := fun j => ¬ Stab j ∧ L j = L0
    have hBi : B i := ⟨hi, rfl⟩
    have hBpos : ∀ j, B j → ∀ t ≥ T, L0 < r.posAt t j 1 := by
      intro j hj t ht
      rw [← hj.2]
      exact lt_of_le_of_ne (hLle t ht j) (fun he => hj.1 ⟨t, ht, he.symm⟩)
    have hBplan : ∀ j, B j → ∀ t ≥ T, L0 < planned r t j 1 := by
      intro j hj t ht
      obtain ⟨u, hu, hpu⟩ := planned_reached r hfr hf t j
      rw [← hpu]
      exact hBpos j hj u (by omega)
    have hclass : ∀ j, ∃ s ≥ T, ∀ t ≥ s, r.posAt t j 1 ≤ L0 ∨ L0 < L j ∨ B j := by
      intro j
      by_cases h1 : L0 < L j
      · exact ⟨T, le_rfl, fun _ _ => Or.inr (Or.inl h1)⟩
      by_cases h2 : B j
      · exact ⟨T, le_rfl, fun _ _ => Or.inr (Or.inr h2)⟩
      replace h1 := not_lt.mp h1
      by_cases h3 : Stab j
      · obtain ⟨s, hs, he⟩ := h3
        exact ⟨s, hs, fun t ht => Or.inl ((hanti j ht).trans (he.trans_le h1))⟩
      · have h4 : L j < L0 := lt_of_le_of_ne h1 (fun he => h2 ⟨h3, he⟩)
        obtain ⟨s, hs, hlt⟩ := hLlt j L0 h4
        exact ⟨s, hs, fun t ht => Or.inl ((hanti j ht).trans hlt.le)⟩
    choose s hsT hs using hclass
    set t0 := max T (Finset.univ.sup s) with ht0
    have hTt0 : T ≤ t0 := le_max_left _ _
    have hst0 : ∀ j, s j ≤ t0 := fun j =>
      (Finset.le_sup (f := s) (Finset.mem_univ j)).trans (le_max_right _ _)
    let V : Finset ℝ := (Finset.univ.image L ∪ Finset.univ.image (fun j => r.posAt t0 j 1) ∪
      Finset.univ.image (fun j => planned r t0 j 1)).filter (fun v => L0 < v)
    have hmemV : ∀ v, L0 < v → (v ∈ Finset.univ.image L ∨
        v ∈ Finset.univ.image (fun j => r.posAt t0 j 1) ∨
        v ∈ Finset.univ.image (fun j => planned r t0 j 1)) → v ∈ V := by
      intro v hv hmem
      refine Finset.mem_filter.mpr ⟨?_, hv⟩
      rcases hmem with h | h | h
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
      · exact Finset.mem_union_right _ h
    have hVne : V.Nonempty := ⟨_, hmemV _ (hBpos i hBi t0 hTt0)
      (Or.inr (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ i))))⟩
    set γ := V.min' hVne with hγ
    have hγgt : L0 < γ := (Finset.mem_filter.mp (V.min'_mem hVne)).2
    have hγle : ∀ v ∈ V, γ ≤ v := fun v hv => V.min'_le v hv
    have hinv : ∀ t ≥ t0, ∀ j, B j → γ ≤ r.posAt t j 1 ∧ γ ≤ planned r t j 1 := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base =>
        intro j hj
        exact ⟨hγle _ (hmemV _ (hBpos j hj t0 hTt0)
            (Or.inr (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ j))))),
          hγle _ (hmemV _ (hBplan j hj t0 hTt0)
            (Or.inr (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ j)))))⟩
      | succ t ht ih =>
        intro j hj
        have hTt : T ≤ t := hTt0.trans ht
        refine ⟨vc_segment_ge (pos_succ_segment r t j) 1 (ih j hj).1 (ih j hj).2, ?_⟩
        rcases vc_plan_step r hfr hf haxes hTt j with h | ⟨l, h⟩
        · rw [h]; exact (ih j hj).2
        · have hBp := hBplan j hj (t + 1) (by omega)
          rw [h] at hBp ⊢
          rcases hs l t ((hst0 l).trans ht) with h' | h' | h'
          · exact absurd h' (not_le.mpr hBp)
          · exact (hγle _ (hmemV _ h'
              (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ l))))).trans (hLle t hTt l)
          · exact (ih l h').1
    obtain ⟨t1, ht1, hlt⟩ := hLlt i γ hγgt
    have h1 := (hinv (max t1 t0) (le_max_right _ _) i hBi).1
    have h2 := hanti i (le_max_left t1 t0)
    linarith

/-- A stationary connected suffix is gathered. -/
theorem stationary_connected_gathers {k : ℕ} {F : Multiset P} (r : Run k F) (hfr : FramesOK r)
    (hf : r.Fair) {T : ℕ} (hstill : ∀ t ≥ T, ∀ i, r.posAt t i = r.posAt T i)
    (hconn : (Survey.Scattering.visibilityGraph 1 (r.posAt T)).Connected) :
    ∃ p, ∀ t ≥ T, ∀ i, r.posAt t i = p := by
  set S := Finset.univ.image (r.posAt T) with hS
  -- every robot is a fixed point of the destination
  have hfix : ∀ i, flDest (r.posAt T i) S = r.posAt T i := by
    intro i
    obtain ⟨u, hu, hl⟩ := looks_cofinal r hf T i
    have h1 := planned_succ r hfr u i
    rw [if_pos hl] at h1
    have hposu : r.posAt u = r.posAt T := funext (hstill u hu)
    rw [hposu] at h1
    obtain ⟨v, hv, hpv⟩ := planned_reached r hfr hf (u + 1) i
    rw [h1, hstill v (by omega)] at hpv
    exact hpv.symm
  obtain ⟨i0⟩ := hconn.nonempty
  have hSne : S.Nonempty := ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ i0)⟩
  obtain ⟨a, haS, hamin⟩ := S.exists_min_image (fun x : P => x 0) hSne
  obtain ⟨p, hpS', hpmax⟩ := (S.filter fun x : P => x 0 = a 0).exists_max_image
    (fun x : P => x 1) ⟨a, Finset.mem_filter.mpr ⟨haS, rfl⟩⟩
  obtain ⟨hpS, hpa⟩ := Finset.mem_filter.mp hpS'
  obtain ⟨i1, _, hi1⟩ := Finset.mem_image.mp hpS
  have hp_fix : flDest p S = p := hi1 ▸ hfix i1
  have hnear : ∀ x ∈ S, dist x p ≤ 1 → x = p := by
    intro x hx hd
    by_contra hne
    have he : ¬ ((leftPts p S).Nonempty ∨ (abovePts p S).Nonempty) := by
      rintro (⟨y, hy⟩ | ⟨y, hy⟩)
      · have hy' := Finset.mem_filter.mp hy
        have := hamin y (Finset.mem_filter.mp hy'.1).1
        linarith [hy'.2]
      · have hy' := Finset.mem_filter.mp hy
        have hyS := (Finset.mem_filter.mp hy'.1).1
        have := hpmax y (Finset.mem_filter.mpr ⟨hyS, hy'.2.1.trans hpa⟩)
        linarith [hy'.2.2]
    have hxn : x ∈ nearPts p S := Finset.mem_filter.mpr ⟨hx, hd⟩
    have hm : (rightPts p S).Nonempty ∨ (belowPts p S).Nonempty := by
      have hax := hamin x hx
      rcases lt_or_eq_of_le (show p 0 ≤ x 0 by linarith) with h | h
      · exact Or.inl ⟨x, Finset.mem_filter.mpr ⟨hxn, h⟩⟩
      · have hy := hpmax x (Finset.mem_filter.mpr ⟨hx, h.symm.trans hpa⟩)
        rcases lt_or_eq_of_le hy with hy | hy
        · exact Or.inr ⟨x, Finset.mem_filter.mpr ⟨hxn, h.symm, hy⟩⟩
        · exact absurd (vc_point_eq h.symm hy) hne
    exact vc_flDest_moves p S he hm hp_fix
  have hwalk : ∀ (u v : Fin k) (w : (Survey.Scattering.visibilityGraph 1 (r.posAt T)).Walk u v),
      r.posAt T u = p → r.posAt T v = p := by
    intro u v w
    induction w with
    | nil => exact id
    | @cons u v l hadj w ih =>
      intro hu
      apply ih
      rw [Survey.Scattering.visibilityGraph, SimpleGraph.fromRel_adj] at hadj
      have hd : dist (r.posAt T v) p ≤ 1 := by
        rcases hadj.2 with h | h
        · simpa only [SeesLimited, hu, dist_comm] using h
        · simpa only [SeesLimited, hu] using h
      exact hnear _ (Finset.mem_image_of_mem _ (Finset.mem_univ v)) hd
  refine ⟨p, fun t ht i => ?_⟩
  rw [hstill t ht i]
  obtain ⟨w⟩ := hconn.preconnected i1 i
  exact hwalk i1 i w hi1
end MobilityMatters.Survey.Gathering.LimitedCompassRun
