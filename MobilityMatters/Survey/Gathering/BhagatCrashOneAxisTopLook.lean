module

public import MobilityMatters.Survey.Gathering.BhagatCrashOneAxisProgram
public import MobilityMatters.Survey.Gathering.BhagatCrashOneAxisTopHold

@[expose] public section

/-!
# `GatheringObstructed`: a correct robot looking on a top line of two or more points is interior and then descends

Hub task #1222 piece ([Bhagat2016Faulttolerant] §4.3, Lemma 6 and Theorem 3): a correct robot that looks at height `h` (at a time `≥ T₀`) while another point at height `h` is occupied sees top points on both sides, and is later strictly below `h`.

| Source | Lean name | Status |
|---|---|---|
| [Bhagat2016Faulttolerant] §4.3, step of Lemma 6 / Theorem 3 | `top_look` | PROVED (over the abstract plane event runs whose *Compute* follows `bdestB`) |
| the destination with nothing North and a line point: straight South with line points on both sides, else up (peak) | `tl_dest` | PROVED |

Proof: after its *Look* at `s` the robot holds the positions at `s` until its first *Compute*
`t₁` (`tl_looked_keep`), without moving (`hold_still`).  Nothing is seen North and some line point
is seen, so `bdestB` is straight South (line points on both sides) or a peak above `h`
(`tl_dest`); the non-rigid stop differs from the robot's point (`tl_stop_ne`), so the target is
strictly below or strictly above `h` (`tl_seg_lt`, `tl_seg_gt`).  Above `h` contradicts
`hold_target_le`; below `h`, the robot keeps the target until its next *arrive* and stands there.
Imports: `TopHold` (already in the closure of the only importer `TopSingle`).
-/

namespace MobilityMatters.Survey.Gathering.BhagatCrashOneAxisTopLook

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Plane
open MobilityMatters.Survey.Gathering.BhagatCrashOneAxisProgram

/-- A held snapshot is kept until the robot's *Compute*. -/
theorem tl_looked_keep {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg) (t : ℕ) (j : Fin k) {a : (PlaneAlgo.system axes alg).Adv}
    {cf : Fin k → (PlaneAlgo.system axes alg).Pos × (PlaneAlgo.system axes alg).Light}
    (h : (r.state t).phase j = .looked a cf) (hne : r.ev t ≠ .compute j) :
    (r.state (t + 1)).phase j = .looked a cf := by
  show ((r.state t).run (PlaneAlgo.algorithm axes alg)
      (MobilityMatters.Assemble.PlaneEvents.planePaths axes alg) (r.adv t) (r.ev t)).phase j
    = .looked a cf
  generalize r.state t = s at h ⊢
  generalize r.ev t = e at hne ⊢
  generalize r.adv t = adv
  rcases e with _ | i | i | ⟨i, q⟩ | i
  · exact h
  · simp only [MobilityMatters.Assemble.PlaneEvents.EState.run]
    split
    · next hph =>
      dsimp only
      by_cases hji : j = i
      · subst hji
        rw [h] at hph
        cases hph
      · rw [Function.update_of_ne hji]
        exact h
    · exact h
  · simp only [MobilityMatters.Assemble.PlaneEvents.EState.run]
    split
    · dsimp only
      by_cases hji : j = i
      · subst hji
        exact absurd rfl hne
      · rw [Function.update_of_ne hji]
        exact h
    · exact h
  · simp only [MobilityMatters.Assemble.PlaneEvents.EState.run]
    split
    · split <;> exact h
    · exact h
  · simp only [MobilityMatters.Assemble.PlaneEvents.EState.run]
    split
    · next y hph =>
      dsimp only
      by_cases hji : j = i
      · subst hji
        rw [h] at hph
        cases hph
      · rw [Function.update_of_ne hji]
        exact h
    · exact h

/-- **The destination with nothing North and a line point**: straight South when line points
lie on both sides (both are then seen), and strictly up otherwise. -/
theorem tl_dest (b : Bool) (p : P) (S : Finset P) (hU : ∀ x ∈ S, x 1 ≤ p 1)
    (hL : ∃ x ∈ S, x 1 = p 1 ∧ x ≠ p) :
    ((∃ x ∈ S, x 1 = p 1 ∧ x 0 < p 0) ∧ (∃ x ∈ S, x 1 = p 1 ∧ p 0 < x 0) ∧
      (bdestB b p S) 1 < p 1) ∨ p 1 < (bdestB b p S) 1 := by
  have hUe : ¬ (upPts p S).Nonempty := by
    rintro ⟨x, hx⟩
    rw [upPts, Finset.mem_filter] at hx
    linarith [hU x hx.1, hx.2]
  have hLn : (linePts p S).Nonempty := by
    obtain ⟨x, hxS, hx1, hxp⟩ := hL
    exact ⟨x, Finset.mem_filter.2 ⟨hxS, hx1, hxp⟩⟩
  have hx0 : ∀ x ∈ linePts p S, x 0 ≠ p 0 := by
    intro x hx he
    rw [linePts, Finset.mem_filter] at hx
    exact hx.2.2 (bc_ext he hx.2.1)
  have hdpos : 0 < (linePts p S).inf' hLn (fun x => |x 0 - p 0|) :=
    (Finset.lt_inf'_iff hLn).2 (fun x hx => abs_pos.2 (sub_ne_zero.2 (hx0 x hx)))
  generalize hq : bdestB b p S = q
  rw [bdestB, dite_eq_right hUe, dite_eq_left hLn] at hq
  try dsimp only at hq
  split at hq
  · next hLR =>
    left
    obtain ⟨⟨x, hx⟩, ⟨x', hx'⟩⟩ := hLR
    rw [Finset.mem_filter, linePts, Finset.mem_filter] at hx hx'
    refine ⟨⟨x, hx.1.1, hx.1.2.1, hx.2⟩, ⟨x', hx'.1.1, hx'.1.2.1, hx'.2⟩, ?_⟩
    split at hq
    · next hd =>
      have hs : (downPts p S).sup' hd (fun x => x 1) < p 1 :=
        (Finset.sup'_lt_iff hd).2 (fun x hx => (Finset.mem_filter.1 hx).2)
      subst hq
      rw [bc_vec1]
      linarith
    · subst hq
      rw [bc_vec1]
      linarith
  · right
    split at hq <;> (subst hq; rw [bc_vec1]; linarith)

/-- The non-rigid stop (minimum step `1`) towards a point of another height is not the start. -/
theorem tl_stop_ne (p D : P) (τ : ℝ) (hD : D 1 ≠ p 1) : stopPoint p D τ 1 ≠ p := by
  intro he
  rcases stopPoint_reaches_or_far p D τ 1 with h | h
  · rw [he] at h
    exact hD (by rw [h])
  · rw [he, dist_self] at h
    linarith

/-- A point of a segment towards a lower end, other than the start, is lower than the start. -/
theorem tl_seg_lt {p D y : P} (hy : y ∈ segment ℝ p D) (hne : y ≠ p) (hD : D 1 < p 1) :
    y 1 < p 1 := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hy
  rcases hb.lt_or_eq with hb' | hb'
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have : a = 1 - b := by linarith
    subst this
    nlinarith [mul_pos hb' (sub_pos.2 hD)]
  · exfalso
    apply hne
    rw [← hb']
    have : a = 1 := by linarith
    rw [this, zero_smul, one_smul, add_zero]

/-- A point of a segment towards a higher end, other than the start, is higher than the start. -/
theorem tl_seg_gt {p D y : P} (hy : y ∈ segment ℝ p D) (hne : y ≠ p) (hD : p 1 < D 1) :
    p 1 < y 1 := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hy
  rcases hb.lt_or_eq with hb' | hb'
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have : a = 1 - b := by linarith
    subst this
    nlinarith [mul_pos hb' (sub_pos.2 hD)]
  · exfalso
    apply hne
    rw [← hb']
    have : a = 1 := by linarith
    rw [this, zero_smul, one_smul, add_zero]

theorem top_look {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg) (d : PlaneEventCrash r)
    (hrule : ∀ t i a cf, r.ev t = .compute i → (r.state t).phase i = .looked a cf →
      ∃ (b : Bool) (τ : ℝ), (r.state (t + 1)).phase i =
        .moving (stopPoint (r.posAt t i)
          (bdestB b (r.posAt t i) (Finset.univ.image fun j => ((cf j).1 : P))) τ 1))
    (hfair : ∀ i, i ∉ d.crashed → ∀ T, ∃ t ≥ T, r.Completes t i)
    (T₀ : ℕ) (h : ℝ)
    (hh : ∀ t ≥ T₀, (∃ j, r.posAt t j 1 = h) ∧ ∀ j, r.posAt t j 1 ≤ h)
    (s : ℕ) (c : Fin k) (hs : T₀ ≤ s) (hc : c ∉ d.crashed) (hl : r.Looks s c)
    (hch : r.posAt s c 1 = h)
    (hother : ∃ j, r.posAt s j 1 = h ∧ r.posAt s j ≠ r.posAt s c) :
    (∃ j, r.posAt s j 1 = h ∧ r.posAt s j 0 < r.posAt s c 0) ∧
      (∃ j, r.posAt s j 1 = h ∧ r.posAt s c 0 < r.posAt s j 0) ∧
      ∃ t > s, r.posAt t c 1 < h := by
  classical
  -- the snapshot taken at `s`
  have hph1 : (r.state (s + 1)).phase c = .looked (r.adv s) (r.state s).seen := by
    show ((r.state s).run (PlaneAlgo.algorithm axes alg)
        (MobilityMatters.Assemble.PlaneEvents.planePaths axes alg) (r.adv s) (r.ev s)).phase c = _
    rw [hl.1]
    simp only [MobilityMatters.Assemble.PlaneEvents.EState.run, hl.2, Function.update_self]
  have hkeep : ∀ t ≥ s + 1, (∀ u, s + 1 ≤ u → u < t → r.ev u ≠ .compute c) →
      (r.state t).phase c = .looked (r.adv s) (r.state s).seen := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => intro _; exact hph1
    | succ t ht ih =>
      intro H
      exact tl_looked_keep r t c (ih (fun u hu hut => H u hu (by omega))) (H t ht (by omega))
  -- the first *Compute* after `s`
  have hex : ∃ u, s + 1 ≤ u ∧ r.ev u = .compute c := by
    by_contra hno
    simp only [not_exists, not_and] at hno
    obtain ⟨t2, ht2, -, y, hy⟩ := hfair c hc (s + 1)
    rw [hkeep t2 ht2 (fun u hu _ => hno u hu)] at hy
    cases hy
  obtain ⟨t1, ⟨ht1s, hev1⟩, hmin⟩ : ∃ t1, (s + 1 ≤ t1 ∧ r.ev t1 = .compute c) ∧
      ∀ u, s + 1 ≤ u → u < t1 → r.ev u ≠ .compute c :=
    ⟨Nat.find hex, Nat.find_spec hex, fun u hu hut hev => by
      have := Nat.find_min' hex ⟨hu, hev⟩
      omega⟩
  have hph : ∀ t, s + 1 ≤ t → t ≤ t1 →
      (r.state t).phase c = .looked (r.adv s) (r.state s).seen :=
    fun t h1 h2 => hkeep t h1 (fun u hu hut => hmin u hu (by omega))
  have hposeq : ∀ t, s ≤ t → t ≤ t1 → r.posAt t c = r.posAt s c := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => intro _; rfl
    | succ t ht ih =>
      intro h2
      have hnm : ∀ y : P, (r.state t).phase c ≠ .moving y := by
        intro y hy
        rcases Nat.eq_or_lt_of_le ht with he | hlt
        · rw [← he, hl.2] at hy
          cases hy
        · rw [hph t (by omega) (by omega)] at hy
          cases hy
      rw [BhagatCrashOneAxisTopHold.hold_still r t c hnm]
      exact ih (by omega)
  -- the *Compute*
  obtain ⟨bb, τ, hτ⟩ := hrule t1 c _ _ hev1 (hph t1 ht1s le_rfl)
  rw [hposeq t1 (by omega) le_rfl] at hτ
  obtain ⟨y, hτ', hyeq⟩ : ∃ y : P, (r.state (t1 + 1)).phase c = .moving y ∧
      y = stopPoint (r.posAt s c)
        (bdestB bb (r.posAt s c) (Finset.univ.image fun j => r.posAt s j)) τ 1 :=
    ⟨_, hτ, rfl⟩
  have hdest := tl_dest bb (r.posAt s c) (Finset.univ.image fun j => r.posAt s j)
    (by
      intro x hx
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
      rw [hch]
      exact (hh s hs).2 j)
    (by
      obtain ⟨j, hj1, hj2⟩ := hother
      exact ⟨_, Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩, hj1.trans hch.symm, hj2⟩)
  have hseg : y ∈ segment ℝ (r.posAt s c)
      (bdestB bb (r.posAt s c) (Finset.univ.image fun j => r.posAt s j)) := by
    rw [hyeq]
    exact stopPoint_mem_segment _ _ _ _
  rcases hdest with ⟨⟨x, hxS, hx1, hx0⟩, ⟨x', hxS', hx1', hx0'⟩, hlow⟩ | hhigh
  · have hylt : y 1 < h := by
      rw [← hch]
      exact tl_seg_lt hseg (by rw [hyeq]; exact tl_stop_ne _ _ τ (ne_of_lt hlow)) hlow
    -- the next *arrive* puts the robot at `y`
    have hex2 : ∃ u, t1 + 1 ≤ u ∧ r.ev u = .arrive c := by
      obtain ⟨t2, ht2, hev2, -⟩ := hfair c hc (t1 + 1)
      exact ⟨t2, ht2, hev2⟩
    obtain ⟨t2, ⟨ht2, hev2⟩, hmin2⟩ : ∃ t2, (t1 + 1 ≤ t2 ∧ r.ev t2 = .arrive c) ∧
        ∀ u, t1 + 1 ≤ u → u < t2 → r.ev u ≠ .arrive c :=
      ⟨Nat.find hex2, Nat.find_spec hex2, fun u hu hut hev => by
        have := Nat.find_min' hex2 ⟨hu, hev⟩
        omega⟩
    have hmv : ∀ t, t1 + 1 ≤ t → t ≤ t2 → (r.state t).phase c = .moving y := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => intro _; exact hτ'
      | succ t ht ih =>
        intro h2
        exact BhagatCrashOneAxisTopHold.hold_moving_keep r t c y (ih (by omega))
          (hmin2 t ht (by omega))
    have harr : r.posAt (t2 + 1) c = y := by
      show (((r.state t2).run (PlaneAlgo.algorithm axes alg)
          (MobilityMatters.Assemble.PlaneEvents.planePaths axes alg) (r.adv t2) (r.ev t2)).conf
            c).1.1 = y
      rw [hev2]
      exact MobilityMatters.Assemble.PlaneEvents.EState.pos_arrive _ _ _ (hmv t2 ht2 le_rfl)
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hxS
    obtain ⟨j', -, rfl⟩ := Finset.mem_image.1 hxS'
    exact ⟨⟨j, hx1.trans hch, hx0⟩, ⟨j', hx1'.trans hch, hx0'⟩,
      t2 + 1, by omega, by rw [harr]; exact hylt⟩
  · exfalso
    have hygt : h < y 1 := by
      rw [← hch]
      exact tl_seg_gt hseg (by rw [hyeq]; exact tl_stop_ne _ _ τ (ne_of_gt hhigh)) hhigh
    have := BhagatCrashOneAxisTopHold.hold_target_le r c (hfair c hc) T₀ h hh (t1 + 1)
      (by omega) y hτ'
    linarith

end MobilityMatters.Survey.Gathering.BhagatCrashOneAxisTopLook
