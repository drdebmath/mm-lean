module

public import MobilityMatters.Survey.PatternFormation.BoseFat.TwoPhaseTwoRule
public import MobilityMatters.Survey.PatternFormation.Shared.DupEyelMemleft

@[expose] public section

/-!
# [Bose2020Fat] Phase 2 for the repaired program: the *Looks* while the two ends walk

Hub task (piece of 6931).  The rule `phaseTwoRule` is our own (`BoseFat/TwoPhaseTwoRule`), not the printed Algorithm 3; no
survey row is booked here.

*Proof.*  In a state of `WalkInv` the colours are `move` (the robots of `D`), `ready` (the two ends)
and `off` (everybody else); nobody is `failed`, `symmetry`, `switchOff` or `interior`.  The mirror
pairs of the start are at height distance `≥ 1` from the axis (`walkL_heights`, from
`Geo.fatStart`).  A walking end sees the eye on its own side of the axis (`walkL_seesEye`): the
segment from the leftmost point of the end to the rightmost point of the eye meets no third disc,
since the robots of `D` are not right of the eyes, the other end is on the other side of the axis,
and all others are not left of the end (`walkL_facing`).  So the largest `move` column in sight is
`X`, and `readyRule` aims at `X + pairGap`; at that column the own column in sight is empty
(`WalkInv.far`), so no `EyeMate` exists and the end stays `ready`.  An `off` robot has no `failed`
or `symmetry` robot in its left column, or sees no Phase 2 colour (`look_quiet`).

| Source | Lean declarations | Status |
| --- | --- | --- |
| obligation 2 of `TwoPhaseTwoRule` (ours; cf. Bose2020Fat Thm 6 pp.14-15) | `walkLook` | PROVED (for our own rule; the hypotheses are those of `WalkLook`: `F.card = n`, `3 ≤ n`, a unit frame, `WalkInv`) |
-/

namespace MobilityMatters.Survey.PatternFormation.BoseFat.Two

open MobilityMatters.Common MobilityMatters.Plane
open MobilityMatters.Assemble.Plane MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Assemble.Plane.OpaqueEventAbs MobilityMatters.Assemble.Plane.FatEventAbs
open Classical

noncomputable section

/-! ### Sight across a segment between two columns -/

/-- **Facing robots see each other** when every third robot is not right of `i`, not left of `j`,
or more than `1` above (below) both of them. -/
private theorem walkL_facing {n : ℕ} {c : Config n} (hc : FatConfig c) {i j : Fin n}
    (hij : c i 1 + 2 < c j 1)
    (h : ∀ l, l ≠ i → l ≠ j → c l 1 ≤ c i 1 ∨ c j 1 ≤ c l 1 ∨
      (c i 0 + 1 < c l 0 ∧ c j 0 + 1 < c l 0) ∨ (c l 0 + 1 < c i 0 ∧ c l 0 + 1 < c j 0)) :
    SeesFatBoundary c i j := by
  have hsph : ∀ (z : P) (s : ℝ), s ^ 2 = 1 → z + pt2 0 s ∈ Metric.sphere z 1 := fun z s hs => by
    rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left]; exact norm_pt2 (by linarith)
  have hn : ∀ (x y : P), dist x y ≤ 1 → (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 ≤ 1 := fun x y hxy => by
    have := EuclideanSpace.dist_sq_eq x y
    rw [Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs] at this
    nlinarith [dist_nonneg (x := x) (y := y)]
  have hne : ∀ a b, a ≠ b → c a ≠ c b := fun a b hab he => by
    have := hc a b hab; rw [he, dist_self] at this; norm_num at this
  refine ⟨_, hsph (c i) 1 (by norm_num), _, hsph (c j) (-1) (by norm_num), fun l hi hj =>
    Set.eq_empty_iff_forall_notMem.mpr ?_⟩
  rintro x ⟨hs, hx⟩
  obtain ⟨s, h0, h1, e⟩ := mem_segment_coord hs
  have b := hn _ _ (Metric.mem_closedBall.1 hx)
  have e0 := e 0; have e1 := e 1
  simp only [pt2, PiLp.add_apply] at e0 e1
  simp at e0 e1
  have hb1 : (x 1 - c l 1) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (x 0 - c l 0)]
  have hab := abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (by nlinarith) : |x 1 - c l 1| ≤ 1)
  have hb0 : (x 0 - c l 0) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (x 1 - c l 1)]
  have hab0 := abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (by nlinarith) : |x 0 - c l 0| ≤ 1)
  rcases h l hi hj with hl | hl | ⟨k1, k2⟩ | ⟨k1, k2⟩
  · have hs0 : s = 0 := by nlinarith
    subst hs0
    refine hne l i hi (ext2 ?_ (by linarith))
    have : (x 0 - c l 0) ^ 2 ≤ 0 := by nlinarith
    nlinarith [pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm this (sq_nonneg _))]
  · have hs0 : s = 1 := by nlinarith
    subst hs0
    refine hne l j hj (ext2 ?_ (by linarith))
    have : (x 0 - c l 0) ^ 2 ≤ 0 := by nlinarith
    nlinarith [pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm this (sq_nonneg _))]
  · have hx0 : c l 0 - 1 ≤ x 0 := by linarith [hab0.1]
    rcases le_or_gt s (1 / 2) with hs | hs
    · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 / 2 - s)
        (by linarith : (0 : ℝ) ≤ c l 0 - 1 - c i 0),
        mul_nonneg h0 (by linarith : (0 : ℝ) ≤ c l 0 - 1 - c j 0)]
    · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - s)
        (by linarith : (0 : ℝ) ≤ c l 0 - 1 - c i 0),
        mul_nonneg (by linarith : (0 : ℝ) ≤ s - 1 / 2)
        (by linarith : (0 : ℝ) ≤ c l 0 - 1 - c j 0)]
  · have hx0 : x 0 ≤ c l 0 + 1 := by linarith [hab0.2]
    rcases le_or_gt s (1 / 2) with hs | hs
    · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 / 2 - s)
        (by linarith : (0 : ℝ) ≤ c i 0 - c l 0 - 1),
        mul_nonneg h0 (by linarith : (0 : ℝ) ≤ c j 0 - c l 0 - 1)]
    · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - s)
        (by linarith : (0 : ℝ) ≤ c i 0 - c l 0 - 1),
        mul_nonneg (by linarith : (0 : ℝ) ≤ s - 1 / 2)
        (by linarith : (0 : ℝ) ≤ c j 0 - c l 0 - 1)]

/-! ### Geometry and lights of a state of `Walk` -/

private theorem walkL_gap {n : ℕ} {F : Multiset P}
    (hn : F.card = n) (h3 : 3 ≤ n) : 2 < pairGap F :=
  two_lt_pairGap (by omega)

/-- Every robot that is not paired off started more than `pairGap + 3` to the right of the eyes. -/
private theorem walkL_far {n : ℕ} {R : Round n} {F : Multiset P} {rule : Rule n}
    {g : GS n (Fin 10)} (hn : F.card = n) (h3 : 3 ≤ n) (G : R.Geo F rule g) {i : Fin n}
    (hi : i ∉ R.D) : R.X + pairGap F + 3 < R.p i 1 := by
  have h1 := G.room i hi
  have hc : R.D.card + 1 ≤ n := by
    have := Finset.card_lt_univ_of_notMem hi
    rw [Fintype.card_fin] at this; omega
  have hc' : (R.D.card : ℝ) + 1 ≤ n := by exact_mod_cast hc
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  unfold gapD at h1
  rw [hn] at h1
  have e : (1 + 1 / (n : ℝ)) * R.D.card ≤ (1 + 1 / (n : ℝ)) * (n - 1) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have e2 : (1 + 1 / (n : ℝ)) * (n - 1) = n - 1 / n := by field_simp; ring
  have : 0 < 1 / (n : ℝ) := by positivity
  linarith

private theorem walkL_leD {n : ℕ} {R : Round n} {F : Multiset P} {rule : Rule n} {r s : Fin n}
    {g : GS n (Fin 10)} (hC : 2 < pairGap F) (W : R.Walk F rule r s g) {j : Fin n}
    (hj : j ∈ R.D) : g.pos j 1 ≤ R.X := by
  by_cases ha : j = R.a
  · rw [ha]; exact W.geo.eyeA.le
  by_cases hb : j = R.b
  · rw [hb]; exact W.geo.eyeB.le
  linarith [(W.geo.old j hj ha hb).1]

/-- The lights of a state of `Walk`. -/
private theorem walkL_lt {n : ℕ} {R : Round n} {F : Multiset P} {rule : Rule n} {r s : Fin n}
    {g : GS n (Fin 10)} (W : R.Walk F rule r s g) (j : Fin n) :
    (j ∈ R.D ∧ g.lt j = move) ∨ ((j = r ∨ j = s) ∧ g.lt j = ready) ∨
      (j ∉ R.D ∧ j ≠ r ∧ j ≠ s ∧ g.lt j = off) := by
  by_cases hj : j ∈ R.D
  · left
    refine ⟨hj, ?_⟩
    by_cases ha : j = R.a
    · exact (W.eye j (Or.inl ha)).1
    by_cases hb : j = R.b
    · exact (W.eye j (Or.inr hb)).1
    exact (W.geo.old j hj ha hb).2.1
  · right
    by_cases hq : j = r ∨ j = s
    · left; exact ⟨hq, (W.walk j hq).1⟩
    · right
      obtain ⟨hr, hs⟩ := not_or.1 hq
      exact ⟨hj, hr, hs, (W.rest j hj hr hs).2.2.1⟩

private theorem walkL_colours {n : ℕ} {R : Round n} {F : Multiset P} {rule : Rule n} {r s : Fin n}
    {g : GS n (Fin 10)} (W : R.Walk F rule r s g) (j : Fin n) :
    g.lt j ≠ leader ∧ g.lt j ≠ done ∧ g.lt j ≠ switchOff ∧ g.lt j ≠ failed ∧
      g.lt j ≠ symmetry ∧ g.lt j ≠ interior := by
  rcases walkL_lt W j with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, -, -, e⟩ <;> rw [e] <;> decide

private theorem walkL_moveD {n : ℕ} {R : Round n} {F : Multiset P} {rule : Rule n} {r s : Fin n}
    {g : GS n (Fin 10)} (W : R.Walk F rule r s g) {j : Fin n} (hj : g.lt j = move) : j ∈ R.D := by
  rcases walkL_lt W j with ⟨h1, -⟩ | ⟨-, e⟩ | ⟨-, -, -, e⟩
  · exact h1
  · rw [e] at hj; exact absurd hj (by decide)
  · rw [e] at hj; exact absurd hj (by decide)

/-- The pairs of the start are at height distance at least `1` from the axis. -/
private theorem walkL_heights {n : ℕ} {R : Round n} {F : Multiset P} {rule : Rule n} {r s : Fin n}
    {g : GS n (Fin 10)} (W : R.Walk F rule r s g) :
    R.p R.a 0 + 1 ≤ R.L ∧ R.L + 1 ≤ R.p R.b 0 ∧ R.p r 0 + 1 ≤ R.L ∧ R.L + 1 ≤ R.p s 0 := by
  have G := W.geo
  obtain ⟨hne, j, -, hj1, hj0⟩ := G.paired R.a G.memA
  have hja : j ≠ R.a := fun e => hne (by rw [e] at hj0; linarith)
  have d1 := two_le_dist_iff.1 (G.fatStart j R.a hja)
  have e1 : R.p j 0 - R.p R.a 0 = 2 * (R.L - R.p R.a 0) := by linarith
  rw [e1, hj1, sub_self] at d1
  have hb := G.below
  have hm := G.mirror
  have hbr := W.belowR
  have hrs' := W.mirrorRS
  have hrs : r ≠ s := fun e => by rw [← e] at hrs'; linarith
  have hcol : R.p r 1 = R.p s 1 :=
    le_antisymm (W.endR.1.2 s W.endS.1.1) (W.endS.1.2 r W.endR.1.1)
  have d2 := two_le_dist_iff.1 (G.fatStart s r hrs.symm)
  have e2 : R.p s 0 - R.p r 0 = 2 * (R.L - R.p r 0) := by linarith
  rw [e2, hcol, sub_self] at d2
  have k1 : R.p R.a 0 + 1 ≤ R.L := by nlinarith
  have k2 : R.p r 0 + 1 ≤ R.L := by nlinarith
  exact ⟨k1, by linarith, k2, by linarith⟩

/-- **Each walking end sees the eye on its own side of the axis.** -/
private theorem walkL_seesEye {n : ℕ} {R : Round n} {F : Multiset P} {rule : Rule n} {r s : Fin n}
    {g : GS n (Fin 10)} (hn : F.card = n) (h3 : 3 ≤ n) (W : R.Walk F rule r s g) :
    SeesFatBoundary g.pos r R.a ∧ SeesFatBoundary g.pos s R.b := by
  have G := W.geo
  have hC := walkL_gap hn h3
  obtain ⟨k1, k2, k3, k4⟩ := walkL_heights W
  have hwr := W.walk r (Or.inl rfl)
  have hws := W.walk s (Or.inr rfl)
  have kr : SeesFatBoundary g.pos R.a r := by
    refine walkL_facing G.fat ?_ fun l hla hlr => ?_
    · rw [G.eyeA]; linarith [hwr.2.2.2.1, hwr.2.2.2.2.1]
    · by_cases hl : l ∈ R.D
      · left; rw [G.eyeA]; exact walkL_leD hC W hl
      by_cases hls : l = s
      · right; right; left
        rw [hls]; simp only [G.height]
        constructor <;> linarith
      · right; left
        rw [(W.rest l hl hlr hls).1]
        linarith [hwr.2.2.2.2.2, W.endR.1.2 l hl]
  have ks : SeesFatBoundary g.pos R.b s := by
    refine walkL_facing G.fat ?_ fun l hlb hls => ?_
    · rw [G.eyeB]; linarith [hws.2.2.2.1, hws.2.2.2.2.1]
    · by_cases hl : l ∈ R.D
      · left; rw [G.eyeB]; exact walkL_leD hC W hl
      by_cases hlr : l = r
      · right; right; right
        rw [hlr]; simp only [G.height]
        constructor <;> linarith
      · right; left
        rw [(W.rest l hl hlr hls).1]
        linarith [hws.2.2.2.2.2, W.endS.1.2 l hl]
  exact ⟨sees_comm.1 kr, sees_comm.1 ks⟩

/-! ### The columns in the view -/

private theorem walkL_memLeft {n : ℕ} {g : GS n (Fin 10)} {Fr : Frame} {i : Fin n}
    (hU : UnitFrame Fr) (hg : FatConfig g.pos) {q : P × Fin 10} :
    q ∈ leftOf (viewTwo Fr g i) ↔ ∃ j, j ≠ i ∧ SeesFatBoundary g.pos i j ∧
      g.pos j 1 < g.pos i 1 ∧ q = (Fr.toLocal (g.pos j), g.lt j) := MobilityMatters.Survey.PatternFormation.Shared.DupEyelMemleft.memLeft hU hg

private theorem walkL_memOwn {n : ℕ} {g : GS n (Fin 10)} {Fr : Frame} {i : Fin n}
    (hU : UnitFrame Fr) (hg : FatConfig g.pos) {q : P × Fin 10} :
    q ∈ ownCol (viewTwo Fr g i) ↔ ∃ j, j ≠ i ∧ SeesFatBoundary g.pos i j ∧
      g.pos j 1 = g.pos i 1 ∧ q = (Fr.toLocal (g.pos j), g.lt j) := MobilityMatters.Survey.PatternFormation.Shared.DupEyelMemleft.memOwn hU hg
private theorem walkL_noCol {n : ℕ} {g : GS n (Fin 10)} {Fr : Frame} {i : Fin n}
    (hg : FatConfig g.pos) {c : Fin 10} (hcol : ∀ j, g.lt j ≠ c)
    (hcard : (leftCol (viewTwo Fr g i)).card = 2)
    (hall : ∀ y ∈ leftCol (viewTwo Fr g i), y.2 = c) : False := by
  obtain ⟨y, hy⟩ : (leftCol (viewTwo Fr g i)).Nonempty :=
    Finset.card_pos.1 (by rw [hcard]; norm_num)
  have hy1 : y ∈ lights (viewTwo Fr g i) := (Finset.mem_filter.1 (Finset.mem_filter.1 hy).1).1
  obtain ⟨j, -, -, rfl⟩ := (mem_viewTwo hg).1 hy1
  exact hcol j (hall _ hy)

/-! ### The branches of `phaseTwoRule` -/

private theorem walkL_bMove {F : Multiset P} {v : FView 0}
    (hs : ¬ sees v switchOff) (h : light v = move) :
    phaseTwoRule F v = showing v move := by
  unfold phaseTwoRule
  rw [h, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_left rfl, ite_eq_right fun ⟨q, hq, h1, _⟩ => hs ⟨q, hq, h1⟩]

private theorem walkL_bOff {F : Multiset P} {v : FView 0}
    (hs : ¬ sees v switchOff) (h : light v = off) :
    phaseTwoRule F v = offRule v := by
  unfold phaseTwoRule
  rw [h, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide), ite_eq_right hs, ite_eq_left rfl]

private theorem walkL_bReady {F : Multiset P} {v : FView 0}
    (hs : ¬ sees v switchOff) (h : light v = ready) :
    phaseTwoRule F v = readyRule F v := MobilityMatters.Survey.PatternFormation.Shared.DupEyelMemleft.bReady hs h

private theorem walkL_p2 {c : Fin 10}
    (h : c = ready ∨ c = symmetry ∨ c = failed ∨ c = move) : phaseTwoColour c := by
  unfold phaseTwoColour; tauto

private theorem walkL_notSwitch {n : ℕ} {R : Round n} {F : Multiset P} {rule : Rule n}
    {r s : Fin n} {g : GS n (Fin 10)} {Fr : Frame} {i : Fin n}
    (W : R.Walk F rule r s g) : ¬ sees (viewTwo Fr g i) switchOff := by
  rintro ⟨q, hq, h'⟩
  obtain ⟨j, -, -, rfl⟩ := (mem_viewTwo W.geo.fat).1 hq
  exact (walkL_colours W j).2.2.1 h'

/-! ### The *Looks* -/

/-- The *Look* of a robot of `D`: it stays `move`. -/
private theorem walkL_lookD {n : ℕ} {R : Round n} {F : Multiset P} {r s : Fin n}
    {g : GS n (Fin 10)} {Fr : Frame} {s2 : PatternRule} {i : Fin n}
    (W : R.Walk F (ruleTwo s2 F n) r s g) (hiD : i ∈ R.D) :
    lookLight (ruleTwo s2 F n) Fr g i = g.lt i ∧ lookDest (ruleTwo s2 F n) Fr g i = g.pos i := by
  have hm : g.lt i = move := by
    rcases walkL_lt W i with ⟨-, e⟩ | ⟨e1 | e1, -⟩ | ⟨h1, -⟩
    · exact e
    · exact absurd (e1 ▸ hiD) W.endR.1.1
    · exact absurd (e1 ▸ hiD) W.endS.1.1
    · exact absurd hiD h1
  have hc := walkL_colours W
  unfold lookLight lookDest
  rw [look_phaseTwo W.geo.fat s2 F (fun j => ⟨(hc j).1, (hc j).2.1⟩)
    (Or.inl (walkL_p2 (Or.inr (Or.inr (Or.inr hm))))), walkL_bMove (walkL_notSwitch W) hm]
  exact ⟨hm.symm, toGlobal_own⟩

/-- The *Look* of an `off` robot: it stays `off`. -/
private theorem walkL_lookOff {n : ℕ} {R : Round n} {F : Multiset P} {r s : Fin n}
    {g : GS n (Fin 10)} {Fr : Frame} {s2 : PatternRule} {i : Fin n}
    (hU : UnitFrame Fr) (hn : F.card = n) (h3 : 3 ≤ n)
    (W : R.Walk F (ruleTwo s2 F n) r s g) (hiD : i ∉ R.D) (hr : i ≠ r) (hs : i ≠ s) :
    lookLight (ruleTwo s2 F n) Fr g i = g.lt i ∧ lookDest (ruleTwo s2 F n) Fr g i = g.pos i := by
  have G := W.geo
  have hg := G.fat
  have hc := walkL_colours W
  have hc2 : ∀ j, g.lt j ≠ leader ∧ g.lt j ≠ done := fun j => ⟨(hc j).1, (hc j).2.1⟩
  have hoff : g.lt i = off := (W.rest i hiD hr hs).2.2.1
  have hpos : g.pos i = R.p i := (W.rest i hiD hr hs).1
  have hC := walkL_gap hn h3
  have hleft : ∃ j, g.pos j 1 < g.pos i 1 :=
    ⟨R.a, by rw [G.eyeA, hpos]; linarith [walkL_far hn h3 G hiD]⟩
  unfold lookLight lookDest
  by_cases hP : ∃ j, j ≠ i ∧ SeesFatBoundary g.pos i j ∧ phaseTwoColour (g.lt j)
  · rw [look_phaseTwo hg s2 F hc2 (Or.inr hP), walkL_bOff (walkL_notSwitch W) hoff]
    unfold offRule
    rw [ite_eq_right (fun H => walkL_noCol hg (fun j => (hc j).2.2.2.1) H.1 H.2.1),
      ite_eq_right (fun H => walkL_noCol hg (fun j => (hc j).2.2.2.2.1) H.1 H.2.1)]
    exact ⟨hoff.symm, toGlobal_own (g := g) (Fr := Fr) (i := i)⟩
  · rw [look_quiet hU hg s2 F hc2 hoff (fun j h1 h4 h5 => hP ⟨j, h1, h4, h5⟩) hleft
      (fun j _ => (hc j).2.2.2.2.2)]
    exact ⟨hoff.symm, toGlobal_own (g := g) (Fr := Fr) (i := i)⟩

/-- The *Look* of a walking end `q` that sees the eye `e` on its side: it goes to `X + pairGap`,
or stays `ready` there. -/
private theorem walkL_lookEnd {n : ℕ} {R : Round n} {F : Multiset P} {r s : Fin n}
    {g : GS n (Fin 10)} {Fr : Frame} {s2 : PatternRule} {q : Fin n}
    (hU : UnitFrame Fr) (hn : F.card = n) (h3 : 3 ≤ n)
    (h : R.WalkInv F (ruleTwo s2 F n) r s g) {e : Fin n} (he : e = R.a ∨ e = R.b)
    (hq : q = r ∨ q = s) (hsee : SeesFatBoundary g.pos q e) :
    lookLight (ruleTwo s2 F n) Fr g q = g.lt q ∧
      lookDest (ruleTwo s2 F n) Fr g q = pt2 (R.p q 0) (R.X + pairGap F) := by
  have W := h.base
  have G := W.geo
  have hg := G.fat
  have ax := toLocal_axis hU.1 hU.2.1 hU.2.2
  have hC := walkL_gap hn h3
  have hc := walkL_colours W
  have hs : ¬ sees (viewTwo Fr g q) switchOff := walkL_notSwitch W
  have hw := W.walk q hq
  have hqlt : g.lt q = ready := hw.1
  have hqD : q ∉ R.D := by
    rcases hq with e1 | e1
    · rw [e1]; exact W.endR.1.1
    · rw [e1]; exact W.endS.1.1
  have heD : e ∈ R.D := by
    rcases he with e1 | e1
    · rw [e1]; exact G.memA
    · rw [e1]; exact G.memB
  have heX : g.pos e 1 = R.X := by
    rcases he with e1 | e1
    · rw [e1]; exact G.eyeA
    · rw [e1]; exact G.eyeB
  have helt : g.lt e = move := (W.eye e he).1
  have hqX : R.X + pairGap F ≤ g.pos q 1 := le_trans hw.2.2.2.1 hw.2.2.2.2.1
  have heq : e ≠ q := fun h' => hqD (h' ▸ heD)
  have hlv : light (viewTwo Fr g q) = g.lt q := rfl
  have hown1 : (viewTwo Fr g q).own 1 = g.pos q 1 - Fr.origin 1 := ax _
  have hmemL : (Fr.toLocal (g.pos e), g.lt e) ∈ leftOf (viewTwo Fr g q) :=
    (walkL_memLeft hU hg).2 ⟨e, heq, sees_comm.1 (sees_comm.2 hsee), by linarith, rfl⟩
  have hmemM : (Fr.toLocal (g.pos e), g.lt e) ∈
      (leftOf (viewTwo Fr g q)).filter fun y => y.2 = move :=
    Finset.mem_filter.2 ⟨hmemL, helt⟩
  have hL : (leftOf (viewTwo Fr g q)).Nonempty := ⟨_, hmemL⟩
  have hM : ((leftOf (viewTwo Fr g q)).filter fun y => y.2 = move).Nonempty := ⟨_, hmemM⟩
  have hF : ¬ ∃ y ∈ leftOf (viewTwo Fr g q), y.2 = failed := by
    rintro ⟨y, hy, hy'⟩
    obtain ⟨j, -, -, -, rfl⟩ := (walkL_memLeft hU hg).1 hy
    exact (hc j).2.2.2.1 hy'
  have hsup : ((leftOf (viewTwo Fr g q)).filter fun y => y.2 = move).sup' hM (fun y => y.1 1) =
      R.X - Fr.origin 1 := by
    refine le_antisymm (Finset.sup'_le _ _ fun y hy => ?_) ?_
    · obtain ⟨hy1, hy2⟩ := Finset.mem_filter.1 hy
      obtain ⟨j, -, -, -, rfl⟩ := (walkL_memLeft hU hg).1 hy1
      have hjD : j ∈ R.D := walkL_moveD W hy2
      show Fr.toLocal (g.pos j) 1 ≤ _
      rw [ax]; linarith [walkL_leD hC W hjD]
    · calc R.X - Fr.origin 1 = Fr.toLocal (g.pos e) 1 := by rw [ax, heX]
        _ ≤ _ := Finset.le_sup' (fun y : P × Fin 10 => y.1 1) hmemM
  have hRule : readyRule F (viewTwo Fr g q) =
      if R.X - Fr.origin 1 + pairGap F < (viewTwo Fr g q).own 1 then
        (ready, pt2 ((viewTwo Fr g q).own 0) (R.X - Fr.origin 1 + pairGap F))
      else eyeRule (viewTwo Fr g q) := by
    unfold readyRule
    simp only [ite_eq_left hL, ite_eq_right hF, dite_eq_left hM, hsup]
  unfold lookLight lookDest
  rw [look_phaseTwo hg s2 F (fun j => ⟨(hc j).1, (hc j).2.1⟩)
    (Or.inl (walkL_p2 (Or.inl hqlt))), walkL_bReady hs (hlv.trans hqlt), hRule]
  by_cases hlt : R.X + pairGap F < g.pos q 1
  · rw [ite_eq_left (show R.X - Fr.origin 1 + pairGap F < (viewTwo Fr g q).own 1 by
      rw [hown1]; linarith)]
    obtain ⟨σ, hσ, hloc, hglob⟩ := hU.coord
    refine ⟨hqlt.symm, ext2 ?_ ?_⟩
    · show Fr.toGlobal (pt2 ((viewTwo Fr g q).own 0) (R.X - Fr.origin 1 + pairGap F)) 0 = R.p q 0
      rw [(hglob _ _).1]
      show Fr.origin 0 + σ * Fr.toLocal (g.pos q) 0 = R.p q 0
      rw [(hloc _).1, G.height]
      rcases hσ with rfl | rfl <;> ring
    · show Fr.toGlobal (pt2 ((viewTwo Fr g q).own 0) (R.X - Fr.origin 1 + pairGap F)) 1 =
        R.X + pairGap F
      rw [(hglob _ _).2]
      ring
  · have hx : g.pos q 1 = R.X + pairGap F := le_antisymm (not_lt.1 hlt) hqX
    rw [ite_eq_right (show ¬ R.X - Fr.origin 1 + pairGap F < (viewTwo Fr g q).own 1 by
      rw [hown1]; linarith)]
    have hnm : ¬ ∃ b, EyeMate (viewTwo Fr g q) b := by
      rintro ⟨b, hb, -⟩
      have hbm : b ∈ ownCol (viewTwo Fr g q) := by rw [hb]; exact Finset.mem_singleton_self _
      obtain ⟨j, hjq, -, hj1, -⟩ := (walkL_memOwn hU hg).1 hbm
      rcases walkL_lt W j with ⟨hjD, -⟩ | ⟨hj, -⟩ | ⟨hjD, hjr, hjs, -⟩
      · linarith [walkL_leD hC W hjD]
      · rcases hq with e1 | e1 <;> rcases hj with e2 | e2
        · exact absurd (e2.trans e1.symm) hjq
        · exact h.far ⟨by rw [← e1]; exact hx, by rw [← e2]; exact hj1.trans hx⟩
        · exact h.far ⟨by rw [← e2]; exact hj1.trans hx, by rw [← e1]; exact hx⟩
        · exact absurd (e2.trans e1.symm) hjq
      · rw [(W.rest j hjD hjr hjs).1] at hj1
        linarith [walkL_far hn h3 G hjD]
    unfold eyeRule
    rw [dite_eq_right hnm]
    exact ⟨hqlt.symm, (toGlobal_own (g := g) (Fr := Fr) (i := q)).trans (ext2 (G.height q) hx)⟩

/-- **Obligation 2** of `TwoPhaseTwoRule`: in a state of `WalkInv` a *Look* keeps the light, sends the
two walking ends to their place, and moves nobody else. -/
theorem walkLook : WalkLook := by
  intro s2 F n hn h3 R r s g Fr i hU h
  have W := h.base
  by_cases hq : i = r ∨ i = s
  · rw [ite_eq_left hq]
    have hse := walkL_seesEye hn h3 W
    have hE : ∃ e, (e = R.a ∨ e = R.b) ∧ SeesFatBoundary g.pos i e := by
      rcases hq with e1 | e1
      · exact ⟨R.a, Or.inl rfl, by rw [e1]; exact hse.1⟩
      · exact ⟨R.b, Or.inr rfl, by rw [e1]; exact hse.2⟩
    obtain ⟨e, he, hsee⟩ := hE
    exact walkL_lookEnd hU hn h3 h he hq hsee
  · rw [ite_eq_right hq]
    obtain ⟨hr, hs⟩ := not_or.1 hq
    by_cases hiD : i ∈ R.D
    · exact walkL_lookD W hiD
    · exact walkL_lookOff hU hn h3 W hiD hr hs

end

end MobilityMatters.Survey.PatternFormation.BoseFat.Two
