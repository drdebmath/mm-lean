module

public import MobilityMatters.Survey.Gathering.LimitedCompassEvents
public import MobilityMatters.Survey.Gathering.Shared.DupHzCases

@[expose] public section

/-!
# Horizontal progress of the limited-compass gathering program

| Source | Lean declarations | Status |
| --- | --- | --- |
| Flocchini et al. (2005), Lemmas 4.5 and 4.14, pp. 158 and 165–166 | right_axis_preserved, horizontal_stabilizes | PROVED (native event run, rigid in effect: `δ = V = 1`) |

The horizontal coordinate of `flDest p S` is `p 0`, the coordinate of a seen point, or
`p 0 + √3/2` below the coordinate of a seen point (`hz_cases`).  Positions move along the segment
towards the planned point, so horizontal coordinates never decrease and stay below the initial
maximum.  For stabilization (Lemma 4.14), a robot that never attains the supremum `L` of its
trajectory is trapped below a cut `c < L`: a new target in `(c, L)` would copy a coordinate of a
robot already at or beyond `L`, or exceed `L` by the fixed step, and planned targets are reached
(`planned_reached`), hence stay below `L`.
-/

namespace MobilityMatters.Survey.Gathering.LimitedCompassRun

open Classical MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Plane MobilityMatters.Survey.Gathering.Models
open MobilityMatters.Survey.Gathering.LimitedCompassProgram

/-- The horizontal coordinate of the destination: stay, copy a seen coordinate, or the fixed
diagonal step strictly below a seen coordinate. -/
private theorem hz_cases (p : P) (S : Finset P) :
    flDest p S 0 = p 0 ∨ (∃ y ∈ S, flDest p S 0 = y 0) ∨
      (flDest p S 0 = p 0 + Real.sqrt 3 / 2 ∧ ∃ y ∈ S, flDest p S 0 < y 0) := MobilityMatters.Survey.Gathering.Shared.DupHzCases.hz_cases p S

private theorem hz_dest_le (p : P) (S : Finset P) {X : ℝ} (hp : p 0 ≤ X)
    (hS : ∀ y ∈ S, y 0 ≤ X) : flDest p S 0 ≤ X := MobilityMatters.Survey.Gathering.Shared.DupHzCases.hz_dest_le p S hp hS

private theorem hz_seg_x {a b z : P} (h : z ∈ segment ℝ a b) (hab : a 0 ≤ b 0) :
    a 0 ≤ z 0 ∧ z 0 ≤ b 0 := MobilityMatters.Survey.Gathering.Shared.DupHzCases.hz_seg_x h hab

private theorem hz_look_pos {k : ℕ} {F : Multiset P} (r : Run k F) {t : ℕ} {i : Fin k}
    (hl : r.Looks t i) : r.posAt (t + 1) i = r.posAt t i := by
  have h := pos_succ_segment r t i
  have hp : planned r t i = r.posAt t i := by rw [planned, hl.2]
  rw [hp, segment_same] at h
  exact Set.mem_singleton_iff.mp h

private theorem hz_planned_zero {k : ℕ} {F : Multiset P} (r : Run k F) (i : Fin k) :
    planned r 0 i = r.posAt 0 i := by
  have h : (r.state 0).phase i = .idle := rfl
  rw [planned, h]

private theorem hz_planned_ge {k : ℕ} {F : Multiset P} (r : Run k F) (hfr : FramesOK r) :
    ∀ t i, r.posAt t i 0 ≤ planned r t i 0 := by
  intro t
  induction t with
  | zero => intro i; exact le_of_eq (by rw [hz_planned_zero])
  | succ t ih =>
    intro i
    rw [planned_succ r hfr]
    split_ifs with hl
    · rw [hz_look_pos r hl]; exact LimitedCompassGeom.flDest_x_ge _ _
    · exact (hz_seg_x (pos_succ_segment r t i) (ih i)).2

private theorem hz_mono {k : ℕ} {F : Multiset P} (r : Run k F) (hfr : FramesOK r) (i : Fin k)
    {a b : ℕ} (h : a ≤ b) : r.posAt a i 0 ≤ r.posAt b i 0 :=
  (monotone_nat_of_le_succ (f := fun t => r.posAt t i 0) fun t =>
    (hz_seg_x (pos_succ_segment r t i) (hz_planned_ge r hfr t i)).1) h

/-- A robot on the initial rightmost axis keeps that coordinate, which bounds all robots. -/
theorem right_axis_preserved {k : ℕ} {F : Multiset P} (r : Run k F) (hfr : FramesOK r)
    {x : ℝ} (hbound : ∀ i, r.posAt 0 i 0 ≤ x) :
    ∀ t, (∀ i, r.posAt t i 0 ≤ x) ∧
      (∀ i, r.posAt 0 i 0 = x → r.posAt t i 0 = x) := by
  have key : ∀ t, ∀ i, r.posAt t i 0 ≤ x ∧ planned r t i 0 ≤ x := by
    intro t
    induction t with
    | zero => intro i; rw [hz_planned_zero]; exact ⟨hbound i, hbound i⟩
    | succ t ih =>
      intro i
      have hpl : planned r (t + 1) i 0 ≤ x := by
        rw [planned_succ r hfr]
        split_ifs with hl
        · apply hz_dest_le _ _ (ih i).1
          intro y hy
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
          exact (ih j).1
        · exact (ih i).2
      exact ⟨((hz_seg_x (pos_succ_segment r t i) (hz_planned_ge r hfr t i)).2).trans (ih i).2,
        hpl⟩
  intro t
  refine ⟨fun i => (key t i).1, fun i hi => le_antisymm (key t i).1 ?_⟩
  rw [← hi]
  exact hz_mono r hfr i (Nat.zero_le t)

/-- Every robot reaches its final horizontal coordinate in finitely many events. -/
theorem horizontal_stabilizes {k : ℕ} {F : Multiset P} (r : Run k F) (hfr : FramesOK r)
    (hf : r.Fair) :
    ∃ T, ∀ t ≥ T, ∀ i, r.posAt t i 0 = r.posAt T i 0 := by
  have hB0 : ∀ i, r.posAt 0 i 0 ≤ ∑ j, |r.posAt 0 j 0| := fun i =>
    (le_abs_self _).trans (Finset.single_le_sum (f := fun j => |r.posAt 0 j 0|)
      (fun j _ => abs_nonneg _) (Finset.mem_univ i))
  have hle : ∀ t i, r.posAt t i 0 ≤ ∑ j, |r.posAt 0 j 0| :=
    fun t i => (right_axis_preserved r hfr hB0 t).1 i
  have hbdd : ∀ i, BddAbove (Set.range fun t => r.posAt t i 0) :=
    fun i => ⟨_, by rintro _ ⟨t, rfl⟩; exact hle t i⟩
  obtain ⟨L, hxL, hLle, hLlt⟩ : ∃ L : Fin k → ℝ, (∀ t i, r.posAt t i 0 ≤ L i) ∧
      (∀ i c, (∀ t, r.posAt t i 0 ≤ c) → L i ≤ c) ∧
      (∀ i c, c < L i → ∃ t, c < r.posAt t i 0) :=
    ⟨fun i => ⨆ t, r.posAt t i 0, fun t i => le_ciSup (hbdd i) t,
      fun _ _ h => ciSup_le h, fun _ _ h => exists_lt_of_lt_ciSup h⟩
  have hsq : (0 : ℝ) < Real.sqrt 3 / 2 := by positivity
  have attain : ∀ i, ∃ t, r.posAt t i 0 = L i := by
    by_contra hcon
    push Not at hcon
    obtain ⟨i0, hi0⟩ := hcon
    obtain ⟨L0, hL0⟩ : ∃ L0, L i0 = L0 := ⟨_, rfl⟩
    have hchoice : ∀ j, ∃ s, L0 ≤ r.posAt s j 0 ∨
        ((∀ t, r.posAt t j 0 < L0) ∧ L j = L0 ∧ L0 - Real.sqrt 3 / 2 < r.posAt s j 0) ∨
        ((∀ t, r.posAt t j 0 < L0) ∧ L j < L0) := by
      intro j
      by_cases h1 : ∃ s, L0 ≤ r.posAt s j 0
      · obtain ⟨s, hs⟩ := h1
        exact ⟨s, Or.inl hs⟩
      push Not at h1
      have hLj : L j ≤ L0 := hLle j L0 fun t => (h1 t).le
      rcases hLj.lt_or_eq with hlt | heq
      · exact ⟨0, Or.inr (Or.inr ⟨h1, hlt⟩)⟩
      · have hlt : L0 - Real.sqrt 3 / 2 < L j := by rw [heq]; linarith
        obtain ⟨s, hs⟩ := hLlt j _ hlt
        exact ⟨s, Or.inr (Or.inl ⟨h1, heq, hs⟩)⟩
    choose s hs using hchoice
    have hsT : ∀ j, s j ≤ Finset.univ.sup s := fun j => Finset.le_sup (Finset.mem_univ j)
    have hpl_low : ∀ j, (∀ t, r.posAt t j 0 < L0) → ∀ t, planned r t j 0 < L0 := by
      intro j hlow t
      obtain ⟨u, _, hu⟩ := planned_reached r hfr hf t j
      rw [← hu]
      exact hlow u
    let T0 := Finset.univ.sup s
    let w : Fin k → ℝ := fun j => if L j < L0 then L j
      else if (∀ t, r.posAt t j 0 < L0) then planned r T0 j 0 else L0 - 1
    have hw_lt : ∀ j, w j < L0 := by
      intro j
      show (if L j < L0 then L j
        else if (∀ t, r.posAt t j 0 < L0) then planned r T0 j 0 else L0 - 1) < L0
      split_ifs with h1 h2
      · exact h1
      · exact hpl_low j h2 T0
      · linarith
    have hw_A : ∀ j, L j = L0 → (∀ t, r.posAt t j 0 < L0) → w j = planned r T0 j 0 := by
      intro j hLj hlow
      show (if L j < L0 then L j
        else if (∀ t, r.posAt t j 0 < L0) then planned r T0 j 0 else L0 - 1) = _
      rw [ite_eq_right (by rw [hLj]; exact lt_irrefl _), ite_eq_left hlow]
    have hw_B : ∀ j, L j < L0 → w j = L j := by
      intro j hLj
      show (if L j < L0 then L j
        else if (∀ t, r.posAt t j 0 < L0) then planned r T0 j 0 else L0 - 1) = _
      rw [ite_eq_left hLj]
    let c := Finset.univ.sup' ⟨i0, Finset.mem_univ _⟩ w
    have hc : c < L0 := (Finset.sup'_lt_iff _).mpr fun j _ => hw_lt j
    have hwc : ∀ j, w j ≤ c := fun j => Finset.le_sup' w (Finset.mem_univ j)
    have inv : ∀ d, ∀ j, (∀ t, r.posAt t j 0 < L0) → L j = L0 →
        planned r (T0 + d) j 0 ≤ c := by
      intro d
      induction d with
      | zero =>
        intro j hlow hLj
        rw [Nat.add_zero, ← hw_A j hLj hlow]
        exact hwc j
      | succ d ih =>
        intro j hlow hLj
        have hT : ∀ m, s m ≤ T0 + d := fun m => (hsT m).trans (Nat.le_add_right _ _)
        rw [← add_assoc, planned_succ r hfr]
        split_ifs with hl
        · have hplt := hpl_low j hlow (T0 + d + 1)
          rw [planned_succ r hfr, ite_eq_left hl] at hplt
          have hp0 : r.posAt (T0 + d) j 0 ≤ c :=
            (hz_planned_ge r hfr (T0 + d) j).trans (ih j hlow hLj)
          rcases hz_cases (r.posAt (T0 + d) j) (Finset.univ.image (r.posAt (T0 + d))) with
            h | ⟨y, hy, h⟩ | ⟨h, -⟩
          · rw [h]; exact hp0
          · obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp hy
            rw [h]
            rcases hs m with h1 | ⟨hlowm, hLm, -⟩ | ⟨-, hLm⟩
            · exfalso
              have := hz_mono r hfr m (hT m)
              rw [h] at hplt
              linarith
            · exact (hz_planned_ge r hfr (T0 + d) m).trans (ih m hlowm hLm)
            · calc r.posAt (T0 + d) m 0 ≤ L m := hxL _ m
                _ = w m := (hw_B m hLm).symm
                _ ≤ c := hwc m
          · exfalso
            rcases hs j with h1 | ⟨-, -, h2⟩ | ⟨-, h3⟩
            · exact absurd h1 (not_le.mpr (hlow (s j)))
            · have := hz_mono r hfr j (hT j)
              rw [h] at hplt
              linarith
            · rw [hLj] at h3
              exact lt_irrefl _ h3
        · exact ih j hlow hLj
    have hlow0 : ∀ t, r.posAt t i0 0 < L0 := fun t =>
      hL0 ▸ lt_of_le_of_ne (hxL t i0) (hi0 t)
    have hbound : ∀ t, r.posAt t i0 0 ≤ c := by
      intro t
      rcases le_total t T0 with h | h
      · have h0 := inv 0 i0 hlow0 hL0
        rw [Nat.add_zero] at h0
        exact (hz_mono r hfr i0 h).trans ((hz_planned_ge r hfr T0 i0).trans h0)
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
        exact (hz_planned_ge r hfr _ i0).trans (inv d i0 hlow0 hL0)
    have := hLle i0 c hbound
    linarith
  choose ti hti using attain
  refine ⟨Finset.univ.sup ti, fun t ht i => ?_⟩
  have h1 : ti i ≤ Finset.univ.sup ti := Finset.le_sup (Finset.mem_univ i)
  have ha : ∀ u, ti i ≤ u → r.posAt u i 0 = L i := fun u hu =>
    le_antisymm (hxL u i) ((hti i).symm.le.trans (hz_mono r hfr i hu))
  rw [ha t (h1.trans ht), ha _ h1]

end MobilityMatters.Survey.Gathering.LimitedCompassRun

