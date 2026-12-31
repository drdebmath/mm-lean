module

public import MobilityMatters.Survey.Gathering.BhagatCrashOneAxisProgram
public import MobilityMatters.Survey.Gathering.BhagatCrashOneAxisCapture
public import MobilityMatters.Survey.Gathering.BhagatCrashOneAxisTopHold
public import MobilityMatters.Survey.Gathering.BhagatCrashOneAxisTopEntry
public import MobilityMatters.Survey.Gathering.BhagatCrashOneAxisTopLook

@[expose] public section

/-!
# `GatheringObstructed`: below an all-crashed top line, one strip of the climb is emptied

Hub task #1237 piece ([Bhagat2016Faulttolerant] §4.3, Lemma 6 / Theorem 3, p.60-61).

| Source | Lean name | Status |
|---|---|---|
| [Bhagat2016Faulttolerant] §4.3, one strip of the climb is emptied | `reach_strip` | PROVED |

The segment facts are shared: `BhagatCrashOneAxisTopEntry.entry_seg_coord` gives the coordinates of
a point of a segment and `entry_seg_top` the upper end of a rising segment; `reachStrip_heightGain`
uses the first, and no theorem of this file states either of them any more (hub #1647).  The three
helpers kept here have no counterpart the closure allows: `reachStrip_segmentLe` is
`BhagatCrashOneAxisStripLow.sl_seg_le` (importing `StripLow` adds `ClimbMono` and `TopFlush` to the
closure), `reachStrip_normLe` is `BhagatCrashOneAxisStripHigh.sh_dist_le` with the unit norms
evaluated (a downstream strip file), and `reachStrip_heightGain` (minimum height gain per unit step)
appears nowhere else.
-/

namespace MobilityMatters.Survey.Gathering.BhagatCrashOneAxisReachStrip

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Plane
open MobilityMatters.Survey.Gathering.BhagatCrashOneAxisProgram

theorem reachStrip_destination (b : Bool) (p : P) (S : Finset P)
    (hU : (upPts p S).Nonempty) :
    bdestB b p S ∈ upPts p S ∧
      (∀ x ∈ upPts p S, bdestB b p S 1 ≤ x 1) ∧
      ∀ (Q : Finset P) (hQ : Q.Nonempty),
        Q = S.filter (fun x => x 1 = bdestB b p S 1) →
        (bdestB b p S 0 = Q.inf' hQ (fun x => x 0) ∨
          bdestB b p S 0 = Q.sup' hQ (fun x => x 0)) ∧
        |bdestB b p S 0 - p 0| =
          min |Q.inf' hQ (fun x => x 0) - p 0| |Q.sup' hQ (fun x => x 0) - p 0| := by
  let v := (upPts p S).inf' hU (fun x => x 1)
  let W := (upPts p S).filter (fun x => x 1 = v)
  have hW : W.Nonempty := by
    obtain ⟨x, hx, he⟩ := Finset.exists_mem_eq_inf' hU (fun x => x 1)
    exact ⟨x, Finset.mem_filter.2 ⟨hx, he.symm⟩⟩
  let a := W.inf' hW (fun x => x 0)
  let c := W.sup' hW (fun x => x 0)
  let w := if |a - p 0| < |c - p 0| ∨ (|a - p 0| = |c - p 0| ∧ b = true)
    then a else c
  have hD : bdestB b p S = !₂[w, v] := by
    unfold bdestB
    rw [dite_eq_left hU]
    dsimp only
    rw [dite_eq_left (show ((upPts p S).filter (fun x => x 1 = v)).Nonempty from hW)]
  have hD0 : bdestB b p S 0 = w := by rw [hD, bc_vec0]
  have hD1 : bdestB b p S 1 = v := by rw [hD, bc_vec1]
  have hw : (w = a ∨ w = c) ∧ |w - p 0| = min |a - p 0| |c - p 0| := by
    unfold w
    by_cases h : |a - p 0| < |c - p 0| ∨ (|a - p 0| = |c - p 0| ∧ b = true)
    · have he : |a - p 0| ≤ |c - p 0| := by
        rcases h with h | ⟨h, _⟩
        · exact h.le
        · exact h.le
      rw [ite_eq_left h, min_eq_left he]
      exact ⟨Or.inl rfl, rfl⟩
    · have he : |c - p 0| ≤ |a - p 0| := le_of_not_gt (fun h' => h (Or.inl h'))
      rw [ite_eq_right h, min_eq_right he]
      exact ⟨Or.inr rfl, rfl⟩
  have hDW : bdestB b p S ∈ W := by
    rcases hw.1 with ha | hc
    · obtain ⟨x, hx, he⟩ := Finset.exists_mem_eq_inf' hW (fun x => x 0)
      have hxe : x 1 = v := (Finset.mem_filter.1 hx).2
      have hDx := bc_ext (hD0.trans (ha.trans he)) (hD1.trans hxe.symm)
      rwa [hDx]
    · obtain ⟨x, hx, he⟩ := Finset.exists_mem_eq_sup' hW (fun x => x 0)
      have hxe : x 1 = v := (Finset.mem_filter.1 hx).2
      have hDx := bc_ext (hD0.trans (hc.trans he)) (hD1.trans hxe.symm)
      rwa [hDx]
  have hDU : bdestB b p S ∈ upPts p S := (Finset.mem_filter.1 hDW).1
  have hpv : p 1 < v := hD1 ▸ (Finset.mem_filter.1 hDU).2
  refine ⟨hDU, ?_, ?_⟩
  · intro x hx
    rw [hD1]
    exact Finset.inf'_le (fun x => x 1) hx
  · intro Q hQ hQeq
    have he : W = Q := by
      rw [hQeq, hD1]
      ext x
      simp only [W, upPts, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hx, _⟩, hv⟩
        exact ⟨hx, hv⟩
      · rintro ⟨hx, hv⟩
        exact ⟨⟨hx, by rw [hv]; exact hpv⟩, hv⟩
    clear hQeq
    subst Q
    rw [hD0]
    exact hw

/-- A point of a segment joining two points of height `≤ H` has height `≤ H`.  (The same
statement is `BhagatCrashOneAxisStripLow.sl_seg_le`; importing `StripLow` here would add
`ClimbMono` and `TopFlush` to the closure, so the proof stays.) -/
theorem reachStrip_segmentLe {p D z : P} {H : ℝ} (hz : z ∈ segment ℝ p D)
    (hp : p 1 ≤ H) (hD : D 1 ≤ H) : z 1 ≤ H := by
  obtain ⟨β, hb, hb', he⟩ := BhagatCrashOneAxisTopEntry.entry_seg_coord hz
  nlinarith only [he 1, mul_nonneg (sub_nonneg.2 hb') (sub_nonneg.2 hp),
    mul_nonneg hb (sub_nonneg.2 hD)]

theorem reachStrip_normLe (p D : P) :
    ‖D - p‖ ≤ |D 0 - p 0| * ‖(!₂[1, 0] : P)‖ +
      |D 1 - p 1| * ‖(!₂[0, 1] : P)‖ := by
  have he : D - p = (D 0 - p 0) • (!₂[1, 0] : P) +
      (D 1 - p 1) • (!₂[0, 1] : P) := by
    apply bc_ext <;> simp [bc_vec0, bc_vec1]
  calc
    ‖D - p‖ ≤ ‖(D 0 - p 0) • (!₂[1, 0] : P)‖ +
        ‖(D 1 - p 1) • (!₂[0, 1] : P)‖ := by
      rw [he]
      exact norm_add_le _ _
    _ = _ := by simp [norm_smul, Real.norm_eq_abs]

theorem reachStrip_heightGain {p D z : P} {K : ℝ} (hK : 0 < K)
    (hz : z ∈ segment ℝ p D) (hfar : 1 ≤ dist p z)
    (hbound : ‖D - p‖ ≤ K * (D 1 - p 1)) :
    1 / K ≤ z 1 - p 1 := by
  obtain ⟨β, hb, _, he⟩ := BhagatCrashOneAxisTopEntry.entry_seg_coord hz
  have hvec : z - p = β • (D - p) := by
    apply bc_ext <;> simp [he] <;> ring
  have hdist : dist p z = β * ‖D - p‖ := by
    rw [dist_comm p z, dist_eq_norm, hvec, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb]
  apply (div_le_iff₀ hK).2
  calc
    1 ≤ dist p z := hfar
    _ = β * ‖D - p‖ := hdist
    _ ≤ β * (K * (D 1 - p 1)) := mul_le_mul_of_nonneg_left hbound hb
    _ = (z 1 - p 1) * K := by rw [he 1]; ring

open MobilityMatters.Assemble.PlaneEvents in
theorem reachStrip_step {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg) (t : ℕ) (i : Fin k) :
    r.posAt (t + 1) i = r.posAt t i ∨
      ∃ y : P, (r.state t).phase i = .moving y ∧
        r.posAt (t + 1) i ∈ segment ℝ (r.posAt t i) y := by
  rcases EState.pos_run (alg := PlaneAlgo.algorithm axes alg) (paths := planePaths axes alg)
      (r.state t) (r.adv t) (r.ev t) i with hp | ⟨y, hy, hs | hp⟩
  · exact Or.inl hp
  · exact Or.inr ⟨y, hy, hs⟩
  · have hp' : r.posAt (t + 1) i = y := hp
    exact Or.inr ⟨y, hy, by rw [hp']; exact right_mem_segment ℝ _ _⟩

open MobilityMatters.Assemble.PlaneEvents in
theorem reachStrip_arrive {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg) (t : ℕ) (i : Fin k) (y : P)
    (he : r.ev t = .arrive i) (hy : (r.state t).phase i = .moving y) :
    r.posAt (t + 1) i = y := by
  have h := EState.pos_arrive (alg := PlaneAlgo.algorithm axes alg)
    (paths := planePaths axes alg) (r.state t) (r.adv t) i hy
  rw [← he] at h
  exact h

theorem reachStrip_arrival {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg) (i : Fin k) (hf : ∀ T, ∃ t ≥ T, r.Completes t i)
    (t : ℕ) (y : P) (hy : (r.state t).phase i = .moving y) :
    ∃ u ≥ t, r.posAt u i = y := by
  have hkeep : ∀ u ≥ t, (r.state u).phase i = .moving y ∨
      ∃ s, t ≤ s ∧ s < u ∧ r.posAt (s + 1) i = y := by
    intro u hu
    induction u, hu using Nat.le_induction with
    | base => exact Or.inl hy
    | succ u hu ih =>
      rcases ih with hm | ⟨s, hs, hsu, he⟩
      · by_cases ha : r.ev u = .arrive i
        · exact Or.inr ⟨u, hu, by omega, reachStrip_arrive r u i y ha hm⟩
        · exact Or.inl (BhagatCrashOneAxisTopHold.hold_moving_keep r u i y hm ha)
      · exact Or.inr ⟨s, hs, by omega, he⟩
  obtain ⟨u, hu, ha, z, hz⟩ := hf t
  rcases hkeep u hu with hm | ⟨s, hs, _, he⟩
  · exact ⟨u + 1, by omega, reachStrip_arrive r u i y ha hm⟩
  · exact ⟨s + 1, by omega, he⟩

open MobilityMatters.Assemble.PlaneEvents in
theorem reachStrip_snapshot {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg) (i : Fin k) (N : ℕ)
    (hidle : (r.state N).phase i = .idle) :
    ∀ t ≥ N, ∀ a cf, (r.state t).phase i = .looked a cf →
      ∃ u, N ≤ u ∧ u ≤ t ∧ cf = (r.state u).seen ∧ r.posAt u i = r.posAt t i := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
    intro a cf h
    rw [hidle] at h
    cases h
  | succ t ht ih =>
    intro a cf h
    have hp := BhagatCrashOneAxisTopHold.hold_still r t i
      (BhagatCrashOneAxisTopHold.hold_looked_prev r t i h)
    have h' : ((r.state t).run (PlaneAlgo.algorithm axes alg) (planePaths axes alg)
        (r.adv t) (r.ev t)).phase i = .looked a cf := h
    rcases EState.phase_run (alg := PlaneAlgo.algorithm axes alg) (paths := planePaths axes alg)
        (r.state t) (r.adv t) (r.ev t) i with hph | hph | hph | ⟨a₀, cf₀, _, hph⟩
    · rw [hph] at h'
      obtain ⟨u, hu, hut, hcf, hpos⟩ := ih a cf h'
      exact ⟨u, hu, by omega, hcf, hpos.trans hp.symm⟩
    · rw [hph] at h'
      cases h'
    · rw [hph] at h'
      cases h'
      exact ⟨t, ht, by omega, rfl, hp.symm⟩
    · rw [hph] at h'
      cases h'

open MobilityMatters.Assemble.PlaneEvents in
theorem reachStrip_origin {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg)
    (hrule : ∀ t i a cf, r.ev t = .compute i → (r.state t).phase i = .looked a cf →
      ∃ (b : Bool) (τ : ℝ), (r.state (t + 1)).phase i =
        .moving (stopPoint (r.posAt t i)
          (bdestB b (r.posAt t i) (Finset.univ.image fun j => ((cf j).1 : P))) τ 1))
    (i : Fin k) (N : ℕ) (hidle : (r.state N).phase i = .idle) :
    ∀ t ≥ N, ∀ y : P, (r.state t).phase i = .moving y →
      ∃ u, N ≤ u ∧ u ≤ t ∧ ∃ (b : Bool) (τ : ℝ),
        y = stopPoint (r.posAt u i)
          (bdestB b (r.posAt u i) (Finset.univ.image (r.posAt u))) τ 1 ∧
        r.posAt t i ∈ segment ℝ (r.posAt u i) y := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
    intro y hy
    rw [hidle] at hy
    cases hy
  | succ t ht ih =>
    intro y hy
    rcases BhagatCrashOneAxisCapture.phase_moving_step r t i y hy with hm | ⟨he, a, cf, hl⟩
    · obtain ⟨u, hu, hut, b, τ, hey, hs⟩ := ih y hm
      refine ⟨u, hu, by omega, b, τ, hey, ?_⟩
      rcases reachStrip_step r t i with hp | ⟨z, hz, hseg⟩
      · rw [hp]
        exact hs
      · rw [hm] at hz
        have hyz := Phase.moving.inj hz
        subst z
        exact (convex_segment (r.posAt u i) y).segment_subset hs
          (right_mem_segment ℝ _ _) hseg
    · obtain ⟨u, hu, hut, hcf, hp⟩ := reachStrip_snapshot r i N hidle t ht a cf hl
      obtain ⟨b, τ, hmove⟩ := hrule t i a cf he hl
      have hstay := BhagatCrashOneAxisTopHold.hold_still r t i (fun z hz => by
        rw [hl] at hz
        cases hz)
      subst cf
      rw [← hp] at hmove
      have hey := Phase.moving.inj (hy.symm.trans hmove)
      refine ⟨u, hu, by omega, b, τ, hey, ?_⟩
      rw [hstay, ← hp]
      exact left_mem_segment ℝ _ _

theorem reach_strip {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg) (d : PlaneEventCrash r)
    (hrule : ∀ t i a cf, r.ev t = .compute i → (r.state t).phase i = .looked a cf →
      ∃ (b : Bool) (τ : ℝ), (r.state (t + 1)).phase i =
        .moving (stopPoint (r.posAt t i)
          (bdestB b (r.posAt t i) (Finset.univ.image fun j => ((cf j).1 : P))) τ 1))
    (hfair : ∀ i, i ∉ d.crashed → ∀ T, ∃ t ≥ T, r.Completes t i)
    (T₀ : ℕ) (h : ℝ)
    (hh : ∀ t ≥ T₀, (∃ j, r.posAt t j 1 = h) ∧ ∀ j, r.posAt t j 1 ≤ h)
    (T : ℕ) (hT : T₀ ≤ T)
    (hlow : ∀ t ≥ T, ∀ c, c ∉ d.crashed → r.posAt t c 1 < h)
    (T₁ : ℕ) (hT₁ : T ≤ T₁)
    (hmono : ∀ t ≥ T₁, ∀ i, i ∉ d.crashed →
      r.posAt t i 1 ≤ r.posAt (t + 1) i 1 ∧
      ∀ y : P, (r.state t).phase i = .moving y → r.posAt t i 1 ≤ y 1)
    (T₂ : ℕ) (hT₂ : T₁ ≤ T₂) (hcr : ∀ j ∈ d.crashed, d.crashAt j ≤ T₂)
    (lo ℓ : ℝ) (hℓ : ℓ = h ∨ ∃ j ∈ d.crashed, r.posAt T₂ j 1 = ℓ)
    (hgap : ∀ j ∈ d.crashed, ¬ (lo < r.posAt T₂ j 1 ∧ r.posAt T₂ j 1 < ℓ))
    (hlo : ∃ T₄ : ℕ, ∀ t ≥ T₄, ∀ i, i ∉ d.crashed → lo ≤ r.posAt t i 1) :
    ∃ T₃ : ℕ, ∀ t ≥ T₃, ∀ i, i ∉ d.crashed → ℓ ≤ r.posAt t i 1 := by
  classical
  have hmon : ∀ i ∉ d.crashed, ∀ t ≥ T₁, ∀ u ≥ t,
      r.posAt t i 1 ≤ r.posAt u i 1 := by
    intro i hi t ht u hu
    induction u, hu using Nat.le_induction with
    | base => exact le_rfl
    | succ u hu ih => exact ih.trans (hmono u (ht.trans hu) i hi).1
  have hrise : ∀ i ∉ d.crashed, ∀ t ≥ T₁, ∃ v ≥ t,
      r.posAt t i 1 < r.posAt v i 1 := by
    intro i hi t ht
    obtain ⟨s, hs, hc⟩ := hfair i hi t
    have hidle := BhagatCrashOneAxisCapture.idle_after_complete r s i hc
    obtain ⟨w, hw, he, y, hy⟩ := hfair i hi (s + 1)
    obtain ⟨u, hu, _, b, τ, hey, _⟩ :=
      reachStrip_origin r hrule i (s + 1) hidle w hw y hy
    obtain ⟨j, hj⟩ := (hh u (by omega)).1
    have hU : (upPts (r.posAt u i) (Finset.univ.image (r.posAt u))).Nonempty :=
      ⟨r.posAt u j, Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ j),
        hj.symm ▸ hlow u (by omega) i hi⟩⟩
    have hD := (reachStrip_destination b _ _ hU).1
    have hpD1 : (r.posAt u i) 1 <
        (bdestB b (r.posAt u i) (Finset.univ.image (r.posAt u))) 1 :=
      (Finset.mem_filter.1 hD).2
    have h := BhagatCrashOneAxisTopLook.tl_seg_gt
      (stopPoint_mem_segment (r.posAt u i)
        (bdestB b (r.posAt u i) (Finset.univ.image (r.posAt u))) τ 1)
      (BhagatCrashOneAxisTopLook.tl_stop_ne (r.posAt u i)
        (bdestB b (r.posAt u i) (Finset.univ.image (r.posAt u))) τ (ne_of_gt hpD1))
      hpD1
    rw [← hey] at h
    refine ⟨w + 1, by omega, ?_⟩
    rw [reachStrip_arrive r w i y he hy]
    exact (hmon i hi t ht u (by omega)).trans_lt h
  let B := Finset.univ.filter (fun i : Fin k =>
    i ∉ d.crashed ∧ ∀ t ≥ T₁, r.posAt t i 1 < ℓ)
  have hBmem : ∀ i ∈ B, i ∉ d.crashed ∧ ∀ t ≥ T₁, r.posAt t i 1 < ℓ := by
    intro i hi
    exact (Finset.mem_filter.1 hi).2
  obtain ⟨T₄, hT₄⟩ := hlo
  have hsettle : ∀ i, ∃ n ≥ T₂, i ∉ d.crashed →
      lo < r.posAt n i 1 ∧ (i ∉ B → ℓ < r.posAt n i 1) := by
    intro i
    by_cases hi : i ∈ d.crashed
    · exact ⟨T₂, le_rfl, fun hn => (hn hi).elim⟩
    obtain ⟨s, hs, hs'⟩ := hrise i hi (max T₂ T₄) (by omega)
    have hlo' : lo < r.posAt s i 1 := (hT₄ _ (le_max_right _ _) i hi).trans_lt hs'
    by_cases hb : i ∈ B
    · exact ⟨s, by omega, fun _ => ⟨hlo', fun hn => (hn hb).elim⟩⟩
    have hex : ∃ u ≥ T₁, ℓ ≤ r.posAt u i 1 := by
      by_contra hn
      push_neg at hn
      exact hb (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi, hn⟩)
    obtain ⟨u, hu, hu'⟩ := hex
    obtain ⟨v, hv, hv'⟩ := hrise i hi (max s u) (by omega)
    exact ⟨v, by omega, fun _ => ⟨
      hlo'.trans_le (hmon i hi s (by omega) v (by omega)),
      fun _ => (hu'.trans (hmon i hi u hu (max s u) (le_max_right _ _))).trans_lt hv'⟩⟩
  choose n hn hns using hsettle
  let A := T₂ + Finset.univ.sup n
  have hA : T₂ ≤ A := by dsimp [A]; omega
  have htail : ∀ t ≥ A, ∀ i ∉ d.crashed,
      lo < r.posAt t i 1 ∧ (i ∉ B → ℓ < r.posAt t i 1) := by
    intro t ht i hi
    have hni : n i ≤ Finset.univ.sup n := Finset.le_sup (Finset.mem_univ i)
    have hnt : n i ≤ t := by dsimp [A] at ht; omega
    have hm := hmon i hi (n i) (hT₂.trans (hn i)) t hnt
    exact ⟨(hns i hi).1.trans_le hm, fun hb => ((hns i hi).2 hb).trans_le hm⟩
  by_cases hempty : ¬ B.Nonempty
  · exact ⟨A, fun t ht i hi =>
      ((htail t ht i hi).2 (fun hb => hempty ⟨i, hb⟩)).le⟩
  have hB : B.Nonempty := not_not.mp hempty
  have hfrozen : ∀ t ≥ T₂, ∀ j ∈ d.crashed, r.posAt t j = r.posAt T₂ j := by
    intro t ht j hj
    induction t, ht using Nat.le_induction with
    | base => rfl
    | succ t ht ih =>
      exact (BhagatCrashOneAxisTopHold.hold_frozen r t j
        (d.frozen j hj t ((hcr j hj).trans ht))).trans ih
  have hlineCrash : ∀ t ≥ A, ∀ j, r.posAt t j 1 = ℓ → j ∈ d.crashed := by
    intro t ht j hj
    by_contra hc
    by_cases hb : j ∈ B
    · exact ((hBmem j hb).2 t (by omega)).ne hj
    · exact ((htail t ht j hc).2 hb).ne hj.symm
  have hlineExists : ∀ t ≥ A, ∃ j, r.posAt t j 1 = ℓ := by
    intro t ht
    rcases hℓ with he | ⟨j, hj, he⟩
    · rw [he]
      exact (hh t (by omega)).1
    · exact ⟨j, by rw [hfrozen t (hA.trans ht) j hj]; exact he⟩
  let Q := (Finset.univ.image (r.posAt A)).filter (fun p => p 1 = ℓ)
  have hQ : Q.Nonempty := by
    obtain ⟨j, hj⟩ := hlineExists A le_rfl
    exact ⟨r.posAt A j, Finset.mem_filter.2
      ⟨Finset.mem_image_of_mem _ (Finset.mem_univ j), hj⟩⟩
  have hQeq : ∀ t ≥ A, Q = (Finset.univ.image (r.posAt t)).filter (fun p => p 1 = ℓ) := by
    intro t ht
    ext p
    simp only [Q, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨j, rfl⟩, hj⟩
      have hc := hlineCrash A le_rfl j hj
      exact ⟨⟨j, (hfrozen t (hA.trans ht) j hc).trans (hfrozen A hA j hc).symm⟩, hj⟩
    · rintro ⟨⟨j, rfl⟩, hj⟩
      have hc := hlineCrash t ht j hj
      exact ⟨⟨j, (hfrozen A hA j hc).trans (hfrozen t (hA.trans ht) j hc).symm⟩, hj⟩
  let a := Q.inf' hQ (fun p => p 0)
  let c := Q.sup' hQ (fun p => p 0)
  let M (t : ℕ) := B.sup' hB (fun i => r.posAt t i 1)
  have hM : ∀ t, ∀ i ∈ B, r.posAt t i 1 ≤ M t :=
    fun t i hi => Finset.le_sup' (fun j => r.posAt t j 1) hi
  have hMax : ∀ t, ∃ i ∈ B, r.posAt t i 1 = M t := by
    intro t
    obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup' hB (fun i => r.posAt t i 1)
    exact ⟨i, hi, he.symm⟩
  have hMmon : ∀ t ≥ T₁, ∀ u ≥ t, M t ≤ M u := by
    intro t ht u hu
    obtain ⟨i, hi, he⟩ := hMax t
    rw [← he]
    exact (hmon i (hBmem i hi).1 t ht u hu).trans (hM u i hi)
  have hdest : ∀ t ≥ A, ∀ i ∈ B, ∀ b : Bool,
      let p := r.posAt t i
      let D := bdestB b p (Finset.univ.image (r.posAt t))
      p 1 < D 1 ∧ ((D 1 < ℓ ∧ ∃ j ∈ B, D = r.posAt t j) ∨
        (D 1 = ℓ ∧ p 1 = M t ∧ (D 0 = a ∨ D 0 = c) ∧
          |D 0 - p 0| = min |a - p 0| |c - p 0|)) := by
    intro t ht i hi b
    dsimp only
    let p := r.posAt t i
    let S := Finset.univ.image (r.posAt t)
    let D := bdestB b p S
    have hp : p 1 < ℓ := (hBmem i hi).2 t (by omega)
    obtain ⟨j, hj⟩ := hlineExists t ht
    have hjU : r.posAt t j ∈ upPts p S := Finset.mem_filter.2
      ⟨Finset.mem_image_of_mem _ (Finset.mem_univ j), by rw [hj]; exact hp⟩
    obtain ⟨hDU, hmin, hcorner⟩ := reachStrip_destination b p S ⟨_, hjU⟩
    have hpD : p 1 < D 1 := (Finset.mem_filter.1 hDU).2
    have hDle : D 1 ≤ ℓ := hj ▸ hmin _ hjU
    refine ⟨hpD, ?_⟩
    rcases lt_or_eq_of_le hDle with hlt | he
    · left
      obtain ⟨j', _, hj'⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hDU).1
      have hjc : j' ∉ d.crashed := by
        intro hc
        apply hgap j' hc
        rw [← hfrozen t (hA.trans ht) j' hc, hj']
        exact ⟨((htail t ht i (hBmem i hi).1).1).trans hpD, hlt⟩
      have hjB : j' ∈ B := by
        by_contra hn
        have hh' := (htail t ht j' hjc).2 hn
        rw [hj'] at hh'
        exact hlt.not_gt hh'
      exact ⟨hlt, j', hjB, hj'.symm⟩
    · right
      have hpM : p 1 = M t := by
        refine le_antisymm (hM t i hi) ?_
        obtain ⟨j', hj', hj'M⟩ := hMax t
        rw [← hj'M]
        by_contra! hlt
        have hjU' : r.posAt t j' ∈ upPts p S := Finset.mem_filter.2
          ⟨Finset.mem_image_of_mem _ (Finset.mem_univ j'), hlt⟩
        have hle := hmin _ hjU'
        rw [he] at hle
        exact ((hBmem j' hj').2 t (by omega)).not_ge hle
      have hQ' : Q = S.filter (fun x => x 1 = D 1) := by rw [he]; exact hQeq t ht
      exact ⟨he, hpM, hcorner Q hQ hQ'⟩
  have hidles : ∀ F : ℕ, ∃ U ≥ F, ∀ i ∉ d.crashed, ∃ s, F ≤ s ∧ s ≤ U ∧
      (r.state s).phase i = .idle := by
    intro F
    have hex : ∀ i : Fin k, ∃ s ≥ F, i ∉ d.crashed → (r.state s).phase i = .idle := by
      intro i
      by_cases hi : i ∈ d.crashed
      · exact ⟨F, le_rfl, fun hn => (hn hi).elim⟩
      · obtain ⟨s, hs, hc⟩ := hfair i hi F
        exact ⟨s + 1, by omega, fun _ => BhagatCrashOneAxisCapture.idle_after_complete r s i hc⟩
    choose s hs hsi using hex
    refine ⟨F + Finset.univ.sup s, by omega, fun i hi => ⟨s i, hs i, ?_, hsi i hi⟩⟩
    have hle : s i ≤ Finset.univ.sup s := Finset.le_sup (Finset.mem_univ i)
    omega
  obtain ⟨U, hU, hUi⟩ := hidles A
  let J := (Finset.range (U + 1)).product B
  have hJ : J.Nonempty := by
    obtain ⟨i, hi⟩ := hB
    exact ⟨(0, i), Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), hi⟩⟩
  let f (v : ℕ × Fin k) : ℝ :=
    min |a - r.posAt v.1 v.2 0| |c - r.posAt v.1 v.2 0| / (ℓ - r.posAt v.1 v.2 1)
  let C := max 0 (J.sup' hJ f)
  have hC : 0 ≤ C := le_max_left _ _
  let good (p : P) : Prop := min |a - p 0| |c - p 0| ≤ C * (ℓ - p 1)
  have hseed : ∀ t ≥ A, t ≤ U → ∀ i ∈ B, good (r.posAt t i) := by
    intro t ht htu i hi
    have hm : (t, i) ∈ J := Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), hi⟩
    have hf : f (t, i) ≤ C := (Finset.le_sup' f hm).trans (le_max_right _ _)
    exact (div_le_iff₀ (sub_pos.2 ((hBmem i hi).2 t (by omega)))).1 hf
  -- A move toward a corner scales its horizontal distance and vertical gap together.
  have halong : ∀ {p D z : P}, good p → D 1 = ℓ → (D 0 = a ∨ D 0 = c) →
      |D 0 - p 0| = min |a - p 0| |c - p 0| → z ∈ segment ℝ p D → good z := by
    intro p D z hg hd hc hnear hz
    obtain ⟨β, _, hb, he⟩ := BhagatCrashOneAxisTopEntry.entry_seg_coord hz
    have hx : D 0 - z 0 = (1 - β) * (D 0 - p 0) := by rw [he 0]; ring
    have hy : ℓ - z 1 = (1 - β) * (ℓ - p 1) := by rw [he 1, hd]; ring
    have hn : 0 ≤ 1 - β := sub_nonneg.2 hb
    change min |a - z 0| |c - z 0| ≤ C * (ℓ - z 1)
    calc
      min |a - z 0| |c - z 0| ≤ |D 0 - z 0| := by
        rcases hc with h | h
        · rw [h]; exact min_le_left _ _
        · rw [h]; exact min_le_right _ _
      _ = (1 - β) * |D 0 - p 0| := by rw [hx, abs_mul, abs_of_nonneg hn]
      _ ≤ (1 - β) * (C * (ℓ - p 1)) := mul_le_mul_of_nonneg_left (hnear.le.trans hg) hn
      _ = C * (ℓ - z 1) := by rw [hy]; ring
  -- An internal move attaining the maximum inherits the bound from its destination.
  have hgood : ∀ t ≥ A, ∀ i ∈ B, r.posAt t i 1 = M t → good (r.posAt t i) := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro ht i hi htop
      by_cases htU : t ≤ U
      · exact hseed t ht htU i hi
      obtain ⟨s, rfl⟩ : ∃ s : ℕ, t = s + 1 := ⟨t - 1, by omega⟩
      have hsU : U ≤ s := by omega
      have hsA : A ≤ s := hU.trans hsU
      have hMs := hMmon s (by omega) (s + 1) (by omega)
      rcases reachStrip_step r s i with hpos | ⟨y, hy, hseg⟩
      · rw [hpos] at htop ⊢
        exact ih s (by omega) hsA i hi (le_antisymm (hM s i hi) (hMs.trans htop.symm.le))
      · obtain ⟨n', hn', hn'U, hidle⟩ := hUi i (hBmem i hi).1
        obtain ⟨u, hu, hus, b, τ, hstop, hseg₀⟩ :=
          reachStrip_origin r hrule i n' hidle s (hn'U.trans hsU) y hy
        let p := r.posAt u i
        let D := bdestB b p (Finset.univ.image (r.posAt u))
        change y = stopPoint p D τ 1 at hstop
        have hyD : y ∈ segment ℝ p D := by
          rw [hstop]
          exact stopPoint_mem_segment _ _ _ _
        have hconv : Convex ℝ (segment ℝ p D) := convex_segment p D
        have hzD : r.posAt (s + 1) i ∈ segment ℝ p D := hconv.segment_subset
          (hconv.segment_subset (left_mem_segment ℝ p D) hyD hseg₀) hyD hseg
        obtain ⟨hpD, hint | hext⟩ := hdest u (hn'.trans hu) i hi b
        · obtain ⟨_, j, hj, hDj⟩ := hint
          change D = r.posAt u j at hDj
          have hDu : D 1 ≤ M u :=
            (congrArg (fun x : P => x 1) hDj).le.trans (hM u j hj)
          have hMu := hMmon u (by omega) (s + 1) (by omega)
          have he := BhagatCrashOneAxisTopEntry.entry_seg_top hzD hpD
            (hDu.trans (hMu.trans htop.symm.le))
          have hpos := he.trans hDj
          have hjtop : r.posAt u j 1 = M u := by
            refine le_antisymm (hM u j hj) ?_
            calc
              M u ≤ M (s + 1) := hMu
              _ = r.posAt (s + 1) i 1 := htop.symm
              _ = r.posAt u j 1 := congrArg (fun x : P => x 1) hpos
          rw [hpos]
          exact ih u (by omega) (hn'.trans hu) j hj hjtop
        · obtain ⟨hd, hpM, hc, hnear⟩ := hext
          exact halong (ih u (by omega) (hn'.trans hu) i hi hpM) hd hc hnear hzD
  let K : ℝ := C * ‖(!₂[1, 0] : P)‖ + ‖(!₂[0, 1] : P)‖ + 1
  have hK : 0 < K := by
    dsimp only [K]
    linarith [mul_nonneg hC (norm_nonneg (!₂[1, 0] : P)), norm_nonneg (!₂[0, 1] : P)]
  have hnorm : ∀ {p D : P}, p 1 < D 1 → D 1 = ℓ →
      |D 0 - p 0| ≤ C * (ℓ - p 1) → ‖D - p‖ ≤ K * (D 1 - p 1) := by
    intro p D hp hd hnear
    have hgap' : 0 ≤ D 1 - p 1 := sub_nonneg.2 hp.le
    have hnear' : |D 0 - p 0| ≤ C * (D 1 - p 1) := by rw [hd]; exact hnear
    calc
      ‖D - p‖ ≤ |D 0 - p 0| * ‖(!₂[1, 0] : P)‖ +
          |D 1 - p 1| * ‖(!₂[0, 1] : P)‖ := reachStrip_normLe p D
      _ ≤ C * (D 1 - p 1) * ‖(!₂[1, 0] : P)‖ +
          (D 1 - p 1) * ‖(!₂[0, 1] : P)‖ := by
        rw [abs_of_nonneg hgap']
        gcongr
      _ ≤ K * (D 1 - p 1) := by
        dsimp only [K]
        nlinarith only [hgap']
  let R : Set ℝ := Set.range (fun n : ℕ => M (A + n))
  let L := sSup R
  have hR : R.Nonempty := ⟨M (A + 0), ⟨0, rfl⟩⟩
  have hRb : BddAbove R := by
    refine ⟨ℓ, ?_⟩
    rintro _ ⟨v, rfl⟩
    change M (A + v) ≤ ℓ
    obtain ⟨i, hi, he⟩ := hMax (A + v)
    exact he.symm.le.trans ((hBmem i hi).2 (A + v) (by omega)).le
  have hML : ∀ t ≥ A, M t ≤ L := by
    intro t ht
    apply le_csSup hRb
    refine ⟨t - A, ?_⟩
    change M (A + (t - A)) = M t
    exact congrArg M (show A + (t - A) = t by omega)
  obtain ⟨F, hF, hMF⟩ : ∃ F ≥ A, L - 1 / K < M F := by
    by_contra hn
    push_neg at hn
    have hle : L ≤ L - 1 / K := csSup_le hR (by
      rintro _ ⟨v, rfl⟩
      exact hn (A + v) (by omega))
    linarith [div_pos (show (0 : ℝ) < 1 by norm_num) hK]
  have hinternal : ∀ (i : Fin k), i ∈ B → ∀ n' ≥ F, (r.state n').phase i = .idle →
      ∀ t ≥ n', ∀ y : P, (r.state t).phase i = .moving y →
        ∃ u, n' ≤ u ∧ u ≤ t ∧ r.posAt u i 1 < M u ∧ y 1 ≤ M u := by
    intro i hi n' hn' hidle t ht y hy
    obtain ⟨u, hu, hut, b, τ, hstop, _⟩ :=
      reachStrip_origin r hrule i n' hidle t ht y hy
    have huA : A ≤ u := by omega
    let p := r.posAt u i
    let D := bdestB b p (Finset.univ.image (r.posAt u))
    change y = stopPoint p D τ 1 at hstop
    have hyD : y ∈ segment ℝ p D := by rw [hstop]; exact stopPoint_mem_segment _ _ _ _
    obtain ⟨hpD, hint | hext⟩ := hdest u huA i hi b
    · obtain ⟨_, j, hj, hDj⟩ := hint
      change D = r.posAt u j at hDj
      have hDu : D 1 ≤ M u :=
        (congrArg (fun x : P => x 1) hDj).le.trans (hM u j hj)
      have hpM := hpD.trans_le hDu
      exact ⟨u, hu, hut, hpM, reachStrip_segmentLe hyD hpM.le hDu⟩
    · obtain ⟨hd, hpM, _, hnear⟩ := hext
      change D 1 = ℓ at hd
      obtain ⟨v, hv, hyv⟩ := reachStrip_arrival r i (hfair i (hBmem i hi).1) t y hy
      exfalso
      rcases stopPoint_reaches_or_far p D τ 1 with he | hfar
      · have hyl : y 1 = ℓ :=
          (congrArg (fun x : P => x 1) (hstop.trans he)).trans hd
        exact ((hBmem i hi).2 v (by omega)).ne
          ((congrArg (fun x : P => x 1) hyv).trans hyl)
      · have hfar' : 1 ≤ dist p y := by rw [hstop]; exact hfar
        have hb := hnorm hpD hd (hnear.le.trans (hgood u huA i hi hpM))
        have hinc := reachStrip_heightGain hK hyD hfar' hb
        change 1 / K ≤ y 1 - r.posAt u i 1 at hinc
        rw [hpM] at hinc
        have hyL : y 1 ≤ L := by rw [← hyv]; exact (hM v i hi).trans (hML v (by omega))
        have hFu := hMmon F (by omega) u (by omega)
        linarith
  obtain ⟨V, hV, hVi⟩ := hidles F
  have hconstant : ∀ t ≥ V, M t ≤ M V := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact le_rfl
    | succ t ht ih =>
      obtain ⟨i, hi, he⟩ := hMax (t + 1)
      rw [← he]
      rcases reachStrip_step r t i with hp | ⟨y, hy, hs⟩
      · rw [hp]
        exact (hM t i hi).trans ih
      · obtain ⟨n', hn', hn'V, hidle⟩ := hVi i (hBmem i hi).1
        obtain ⟨u, hu, hut, _, hyM⟩ :=
          hinternal i hi n' hn' hidle t (hn'V.trans ht) y hy
        exact reachStrip_segmentLe hs ((hM t i hi).trans ih)
          (hyM.trans ((hMmon u (by omega) t hut).trans ih))
  obtain ⟨i, hi, htop⟩ := hMax V
  have hic := (hBmem i hi).1
  obtain ⟨s, hs, hc⟩ := hfair i hic V
  have hidle := BhagatCrashOneAxisCapture.idle_after_complete r s i hc
  obtain ⟨t, ht, _, y, hy⟩ := hfair i hic (s + 1)
  obtain ⟨u, hu, _, hup, _⟩ := hinternal i hi (s + 1) (by omega) hidle t ht y hy
  have hstay := hmon i hic V (by omega) u (by omega)
  rw [htop] at hstay
  exact False.elim (hup.not_ge ((hconstant u (by omega)).trans hstay))

end MobilityMatters.Survey.Gathering.BhagatCrashOneAxisReachStrip
