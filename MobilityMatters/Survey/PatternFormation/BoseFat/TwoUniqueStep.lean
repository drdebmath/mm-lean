module

public import MobilityMatters.Survey.PatternFormation.BoseFat.ProtocolTwo
public import MobilityMatters.Survey.PatternFormation.Shared.DistSqCoordinates

@[expose] public section

/-!
# [Bose2020Fat] Phase 1 repaired: one event with a unique leftmost robot

Hub task 6927 (obligation 3 of the design 6920).  **This is a fact about our own repaired program
`BoseFat/ProtocolTwo` and our own invariant `UniqueInv`, not a printed statement of the paper**; no
survey row is booked here.  The paper's counterpart is the proof of Thm 3 (App. A.1, p. 11,
`BecomeLeader`).

*Argument.*  Across one event a robot either takes a *Look*, or keeps its held light and stays on
the way to its held destination (`held_step`; this needs `Fresh`).  A *Look* of a robot other than
the leftmost robot `a` sees a robot to its left (`SeesSomeLeft`), so it stays (`other_look`).  A
*Look* of `a` runs `becomeLeaderTwo`, whose tests are exact although robots may be hidden
(`leftmost_look`, `ready_exact`).  The discs stay apart: `a` moves left on its horizontal line,
away from robots to its right, or vertically in a column at horizontal distance `2` from them.

| Source | Lean declarations | Status |
| --- | --- | --- |
| one event for one robot (ours) | `held_step` | PROVED (hypothesis: `Fresh`) |
| the test `leaderReady` is exact (ours; cf. Bose2020Fat Thm 3 proof, p. 11) | `ready_exact` | PROVED (hypotheses: distinct positions, `a` strictly leftmost, another robot exists) |
| a robot that is not leftmost stays (repaired Algorithms 1, 2, pp. 4-5) | `other_look` | PROVED (hypotheses: `SeesSomeLeft`, one-axis unit frame, `FatConfig`, all lights `off`, some robot strictly to its left) |
| what the leftmost robot computes (repaired `BecomeLeader`, p. 11) | `leftmost_look` | PROVED (hypotheses: one-axis unit frame, distinct positions, all lights `off`, `a` strictly leftmost, another robot exists) |
| obligation 3 of design 6920 (ours; for Bose2020Fat Thm 3 proof, p. 11) | `uniqueStep : SeesSomeLeft → UniqueStep` | PROVED (hypothesis: `SeesSomeLeft`) |

`SeesSomeLeft` is proved in `BoseFat/TwoSight` (hub task 6926), which is not imported here.
`UniqueStep` is the statement corrected on 24 Dec 2026 (`UniqueInv` has the fields `fat` and
`fresh`); the first version was false.
-/

namespace MobilityMatters.Survey.PatternFormation.BoseFat.Two

open MobilityMatters.Common MobilityMatters.Plane
open MobilityMatters.Assemble.Plane MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Assemble.Plane.OpaqueEventAbs MobilityMatters.Assemble.Plane.FatEventAbs
open Classical

noncomputable section

/-! ## One robot across one event -/

section Event

variable {n : ℕ} {rule : Rule n} {g : GS n (Fin 10)}

/-- The robot keeps its held light, and stays on the way to its held destination. -/
def OnWay (rule : Rule n) (g g' : GS n (Fin 10)) (j : Fin n) : Prop :=
  heldLight rule g' j = heldLight rule g j ∧ (g'.lt j = g.lt j ∨ g'.lt j = heldLight rule g j) ∧
    g'.pos j ∈ segment ℝ (g.pos j) (heldDest rule g j) ∧
    heldDest rule g' j ∈ segment ℝ (g'.pos j) (heldDest rule g j)

private theorem onWay_same {g' : GS n (Fin 10)} {j : Fin n} (h1 : g'.pos j = g.pos j)
    (h2 : g'.lt j = g.lt j) (h3 : g'.ph j = g.ph j) : OnWay rule g g' j := by
  have e1 : heldLight rule g' j = heldLight rule g j := by unfold heldLight; rw [h3, h2]
  have e2 : heldDest rule g' j = heldDest rule g j := by unfold heldDest; rw [h3, h1]
  exact ⟨e1, Or.inl h2, by rw [h1]; exact left_mem_segment ℝ _ _,
    by rw [e2]; exact right_mem_segment ℝ _ _⟩

/-- **One event, one robot**: an idle robot takes a *Look*, or the robot is `OnWay`. -/
theorem held_step (hf : Fresh g) (fr : Fin n → Frame) (tr : Fin n → ℝ) (e : Ev n P) (j : Fin n) :
    let g' := gstep .unlimited (fatSight n) (.nonRigid 1) rule g fr tr e
    (g'.pos j = g.pos j ∧ g'.lt j = g.lt j ∧
      heldLight rule g' j = (rule (oview .unlimited (fatSight n) (fr j) (cur g) j)).1 ∧
      heldDest rule g' j =
        (fr j).toGlobal (rule (oview .unlimited (fatSight n) (fr j) (cur g) j)).2) ∨
    OnWay rule g g' j := by
  intro g'
  rcases e with _ | i | i | ⟨i, q⟩ | i
  · exact Or.inr (onWay_same rfl rfl rfl)
  · by_cases hij : j = i
    · subst hij
      cases hp : g.ph j with
      | idle => left; simp [g', gstep, hp, heldLight, heldDest]
      | _ => right; apply onWay_same <;> simp [g', gstep, hp]
    · right
      cases hp : g.ph i <;> apply onWay_same <;> simp [g', gstep, hp, Function.update_of_ne hij]
  · right
    by_cases hij : j = i
    · subst hij
      cases hp : g.ph j with
      | looked Fr τ cf =>
        have hc := hf j Fr τ cf hp
        have e1 : g'.ph j = .moving (stopPoint (cf j).1
            (Fr.toGlobal (rule (oview .unlimited (fatSight n) Fr cf j)).2) τ 1) := by
          simp [g', gstep, hp, moveTo]
        have e2 : g'.lt j = (rule (oview .unlimited (fatSight n) Fr cf j)).1 := by
          simp [g', gstep, hp]
        have e3 : g'.pos j = g.pos j := by simp [g', gstep, hp]
        refine ⟨by simp only [heldLight, e1, hp, e2], Or.inr (by simp only [heldLight, hp, e2]),
          by rw [e3]; exact left_mem_segment ℝ _ _, ?_⟩
        simp only [heldDest, e1, hp, e3, ← hc]
        exact stopPoint_mem_segment _ _ _ _
      | _ => apply onWay_same <;> simp [g', gstep, hp]
    · cases hp : g.ph i <;> apply onWay_same <;> simp [g', gstep, hp, Function.update_of_ne hij]
  · right
    cases hp : g.ph i with
    | moving y =>
      by_cases hq : q ∈ segment ℝ (g.pos i) y
      · by_cases hij : j = i
        · subst hij
          have e1 : g'.ph j = .moving y := by simp [g', gstep, hp, hq]
          have e2 : g'.lt j = g.lt j := by simp [g', gstep, hp, hq]
          have e3 : g'.pos j = q := by simp [g', gstep, hp, hq]
          refine ⟨by simp only [heldLight, e1, hp, e2], Or.inl e2, ?_, ?_⟩
          · simp only [heldDest, hp, e3]; exact hq
          · simp only [heldDest, hp, e1, e3]; exact right_mem_segment ℝ _ _
        · apply onWay_same <;> simp [g', gstep, hp, hq, Function.update_of_ne hij]
      · apply onWay_same <;> simp [g', gstep, hp, hq]
    | _ => apply onWay_same <;> simp [g', gstep, hp]
  · right
    cases hp : g.ph i with
    | moving y =>
      by_cases hij : j = i
      · subst hij
        have e1 : g'.ph j = .idle := by simp [g', gstep, hp]
        have e2 : g'.lt j = g.lt j := by simp [g', gstep, hp]
        have e3 : g'.pos j = y := by simp [g', gstep, hp]
        refine ⟨by simp only [heldLight, e1, hp, e2], Or.inl e2, ?_, ?_⟩
        · simp only [heldDest, hp, e3]; exact right_mem_segment ℝ _ _
        · simp only [heldDest, hp, e1, e3]; exact right_mem_segment ℝ _ _
      · apply onWay_same <;> simp [g', gstep, hp, Function.update_of_ne hij]
    | _ => apply onWay_same <;> simp [g', gstep, hp]

end Event

/-! ## What a *Look* computes while all lights are `off` -/

/-- **`leaderReady` is exact**: when `a` is strictly leftmost and every robot in sight is at
vertical distance at least `4` on the side `-d`, so is every robot. -/
theorem ready_exact {n : ℕ} {c : Config n} (hc : Function.Injective c) {a : Fin n}
    (hl : ∀ l, l ≠ a → c a 1 < c l 1) (hn : ∃ l, l ≠ a) {d : ℝ} (hd : d = 1 ∨ d = -1)
    (h : ∀ j, j ≠ a → SeesFatBoundary c a j → d * c j 0 + 4 ≤ d * c a 0) :
    ∀ i, i ≠ a → d * c i 0 + 4 ≤ d * c a 0 := by
  obtain ⟨j, hj, hsee, hmax⟩ := sees_extreme_slope hc hd hl hn
  have hneg : d * (c j 0 - c a 0) / (c j 1 - c a 1) < 0 :=
    div_neg_of_neg_of_pos (by linarith [h j hj hsee]) (sub_pos.2 (hl j hj))
  have hside : ∀ l, l ≠ a → d * c l 0 < d * c a 0 := fun l hla => by
    by_contra hcon
    have : 0 ≤ d * (c l 0 - c a 0) / (c l 1 - c a 1) :=
      div_nonneg (by linarith) (sub_pos.2 (hl l hla)).le
    linarith [hmax l hla]
  obtain ⟨k, hk, hkm⟩ := (Finset.univ.filter fun l => l ≠ a).exists_max_image
    (fun l => d * c l 0) ⟨j, by simp [hj]⟩
  have hka : k ≠ a := (Finset.mem_filter.1 hk).2
  have hkmax : ∀ l, l ≠ a → d * c l 0 ≤ d * c k 0 := fun l hla => hkm l (by simp [hla])
  have h4 := h k hka (sees_extreme_height hc hd (hside k hka) hkmax)
  intro i hi
  linarith [hkmax i hi]

section Look

variable {n : ℕ} {g : GS n (Fin 10)} {Fr : Frame}

/-- The view that the program reads when robot `i` looks at `g` in the frame `Fr`. -/
abbrev stepView (Fr : Frame) (g : GS n (Fin 10)) (i : Fin n) : FView 0 :=
  reindexPlaneView (a := .both) (j := 0) (oview .unlimited (fatSight n) Fr (cur g) i)

/-- While all lights are `off` the dispatcher runs Phase 1. -/
private theorem run_phaseOne (ho : ∀ i, g.lt i = off) (p2 s2 : PatternRule) (F : Multiset P)
    (i : Fin n) : runRuleTwo p2 s2 F (oview .unlimited (fatSight n) Fr (cur g) i) =
      phaseOneTwo F (stepView Fr g i) := by
  show dispatchTwo p2 s2 F (stepView Fr g i) = _
  have hlv : light (stepView Fr g i) = off := ho i
  have hoff : ∀ q ∈ lights (stepView Fr g i), q.2 = off := fun q hq => by
    obtain ⟨⟨j, -, -, rfl⟩, -⟩ := mem_lights.1 hq
    exact ho j
  have hst : ¬ stageTwoRoute (stepView Fr g i) := by
    rintro (h | h | ⟨q, hq, h⟩ | ⟨q, hq, h⟩)
    · rw [hlv] at h; exact absurd h (by decide)
    · rw [hlv] at h; exact absurd h (by decide)
    · rw [hoff q hq] at h; exact absurd h (by decide)
    · rw [hoff q hq] at h; exact absurd h (by decide)
  have hcol : ¬ phaseTwoColour off := by unfold phaseTwoColour; decide
  have h2 : ¬ phaseTwoRouteTwo F (stepView Fr g i) := by
    rintro (⟨h, -⟩ | h | ⟨q, hq, h⟩)
    · rw [hlv] at h; exact absurd h (by decide)
    · rw [hlv] at h; exact hcol h
    · rw [hoff q hq] at h; exact hcol h
  unfold dispatchTwo
  rw [ite_eq_right hst, ite_eq_right h2]

/-- **A robot with some robot strictly to its left stays**, while all lights are `off`. -/
theorem other_look (hG : SeesSomeLeft) (h0 : Fr.R 0 1 = 0) (h1 : Fr.R 1 1 = 1)
    (hs : Fr.scale = 1) (hfat : FatConfig g.pos) (ho : ∀ i, g.lt i = off) {i : Fin n}
    (hleft : ∃ j, g.pos j 1 < g.pos i 1) (p2 s2 : PatternRule) (F : Multiset P) :
    (runRuleTwo p2 s2 F (oview .unlimited (fatSight n) Fr (cur g) i)).1 = off ∧
      Fr.toGlobal (runRuleTwo p2 s2 F (oview .unlimited (fatSight n) Fr (cur g) i)).2 =
        g.pos i := by
  have hlv : light (stepView Fr g i) = off := ho i
  obtain ⟨j, hj, hsee⟩ := hG n _ i hfat hleft
  have hfb : ¬ firstBatch (stepView Fr g i) := fun hf => by
    have hlt : Fr.toLocal (g.pos j) 1 < Fr.toLocal (g.pos i) 1 := by
      rw [toLocal_axis h0 h1 hs, toLocal_axis h0 h1 hs]; linarith
    have hmem : (Fr.toLocal (g.pos j), g.lt j) ∈ lights (stepView Fr g i) :=
      mem_lights.2 ⟨⟨j, fun e => by rw [e] at hj; exact lt_irrefl _ hj, hsee, rfl⟩,
        fun e => by
          have e' : Fr.toLocal (g.pos j) = Fr.toLocal (g.pos i) := e
          rw [e'] at hlt; exact lt_irrefl _ hlt⟩
    exact absurd (hf _ hmem) (not_le.2 hlt)
  have hint : ¬ onLineWith (stepView Fr g i) interior := by
    rintro ⟨q, hq, -, h⟩
    obtain ⟨⟨l, -, -, rfl⟩, -⟩ := mem_lights.1 hq
    exact absurd ((ho l).symm.trans h) (by decide)
  have hter : ¬ (off : Fin 10) = terminal := by decide
  have e : phaseOneTwo F (stepView Fr g i) = stay (stepView Fr g i) := by
    unfold phaseOneTwo phaseOne
    simp only [hlv, hfb, hint, hter, false_and, and_false, ite_false, ite_true]
  rw [run_phaseOne ho, e]
  exact ⟨hlv, Frame.toGlobal_toLocal _ _⟩

/-- **What the unique leftmost robot computes** while all lights are `off`: a move to the left on
its line, a vertical move in a free column, or the light `leader` past all robots. -/
theorem leftmost_look (h0 : Fr.R 0 1 = 0) (h1 : Fr.R 1 1 = 1) (hs : Fr.scale = 1)
    (hinj : Function.Injective g.pos) (ho : ∀ i, g.lt i = off) {a : Fin n}
    (hl : ∀ l, l ≠ a → g.pos a 1 < g.pos l 1) (hn : ∃ l, l ≠ a)
    (p2 s2 : PatternRule) (F : Multiset P) :
    let out := runRuleTwo p2 s2 F (oview .unlimited (fatSight n) Fr (cur g) a)
    (out.1 = off ∧
      ((Fr.toGlobal out.2 0 = g.pos a 0 ∧ Fr.toGlobal out.2 1 ≤ g.pos a 1) ∨
        (Fr.toGlobal out.2 1 = g.pos a 1 ∧ ∀ i, i ≠ a → g.pos a 1 + 2 ≤ g.pos i 1))) ∨
    (out.1 = leader ∧ Fr.toGlobal out.2 = g.pos a ∧
      ((∀ i, i ≠ a → g.pos a 0 + 4 ≤ g.pos i 0) ∨ ∀ i, i ≠ a → g.pos i 0 + 4 ≤ g.pos a 0)) := by
  intro out
  have hax := toLocal_axis h0 h1 hs
  -- the frame is a translation up to the sign `e` of the vertical axis
  obtain ⟨e, he, hloc, hglob⟩ : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧
      (∀ x : P, Fr.toLocal x 0 = e * (x 0 - Fr.origin 0)) ∧
      ∀ y x : ℝ, Fr.toGlobal (pt2 y x) 0 = Fr.origin 0 + e * y ∧
        Fr.toGlobal (pt2 y x) 1 = Fr.origin 1 + x := by
    have h := congrFun (congrFun Fr.orthogonal 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two, h0, h1] at h
    have h' := congrFun (congrFun Fr.orthogonal 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, h] at h'
    refine ⟨Fr.R 0 0, mul_self_eq_one_iff.1 h', fun x => ?_, fun y x => ⟨?_, ?_⟩⟩
    · simp [Frame.toLocal, h0, hs]
    · simp [Frame.toGlobal, pt2, h, hs]
    · simp [Frame.toGlobal, pt2, h0, h1, hs]
  have hee : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
  set v := stepView Fr g a with hv
  have ho0 : v.own 0 = e * (g.pos a 0 - Fr.origin 0) := hloc _
  have ho1 : v.own 1 = g.pos a 1 - Fr.origin 1 := hax _
  have hin : ∀ j, j ≠ a → SeesFatBoundary g.pos a j →
      (Fr.toLocal (g.pos j), g.lt j) ∈ lights v := fun j hj hsee =>
    mem_lights.2 ⟨⟨j, hj, hsee, rfl⟩, fun e' => by
      have e1 : Fr.toLocal (g.pos j) = Fr.toLocal (g.pos a) := e'
      have e2 := congrArg (fun x : P => x 1) e1
      simp only [hax] at e2
      linarith [hl j hj]⟩
  have hx : ∀ q ∈ lights v, v.own 1 < q.1 1 := fun q hq => by
    obtain ⟨⟨j, hj, -, rfl⟩, -⟩ := mem_lights.1 hq
    show _ < Fr.toLocal (g.pos j) 1
    rw [ho1, hax]; linarith [hl j hj]
  have hout : out = becomeLeaderTwo v := by
    show runRuleTwo p2 s2 F _ = _
    rw [run_phaseOne ho]
    unfold phaseOneTwo
    exact ite_eq_left ⟨ho a, fun q hq => (hx q hq).le, fun q hq => (hx q hq).ne'⟩
  rw [hout]
  unfold becomeLeaderTwo
  split_ifs with hm hr
  · refine Or.inl ⟨rfl, Or.inl ⟨?_, ?_⟩⟩
    · show Fr.toGlobal (pt2 _ _) 0 = _
      rw [(hglob _ _).1, ho0, ← mul_assoc, hee]; ring
    · show Fr.toGlobal (pt2 _ _) 1 ≤ _
      rw [(hglob _ _).2]; linarith
  · refine Or.inr ⟨rfl, Frame.toGlobal_toLocal _ _, ?_⟩
    have hq0 : ∀ j, Fr.toLocal (g.pos j) 0 = e * (g.pos j 0 - Fr.origin 0) := fun j => hloc _
    -- the side on which all robots in sight lie, in the global frame
    obtain ⟨d, hd, hall⟩ : ∃ d : ℝ, (d = 1 ∨ d = -1) ∧
        ∀ j, j ≠ a → SeesFatBoundary g.pos a j → d * g.pos j 0 + 4 ≤ d * g.pos a 0 := by
      rcases hr with hr | hr
      · refine ⟨-e, by rcases he with rfl | rfl <;> norm_num, fun j hj hsee => ?_⟩
        have h4 : v.own 0 + 4 ≤ Fr.toLocal (g.pos j) 0 := hr _ (hin j hj hsee)
        rw [ho0, hq0] at h4; linarith
      · refine ⟨e, he, fun j hj hsee => ?_⟩
        have h4 : Fr.toLocal (g.pos j) 0 + 4 ≤ v.own 0 := hr _ (hin j hj hsee)
        rw [ho0, hq0] at h4; linarith
    have hfin := ready_exact hinj hl hn hd hall
    rcases hd with rfl | rfl
    · exact Or.inr fun i hi => by linarith [hfin i hi]
    · exact Or.inl fun i hi => by linarith [hfin i hi]
  · -- the leftmost other robot is in sight, so the column is free
    obtain ⟨b, hb⟩ := hn
    obtain ⟨k, hk, hkm⟩ := (Finset.univ.filter fun l => l ≠ a).exists_min_image
      (fun l => g.pos l 1) ⟨b, by simp [hb]⟩
    have hka : k ≠ a := (Finset.mem_filter.1 hk).2
    have hkmin : ∀ l, l ≠ a → g.pos k 1 ≤ g.pos l 1 := fun l hla => hkm l (by simp [hla])
    have hmem := hin k hka (sees_min_right hinj (hl k hka) hkmin)
    have hle : minX v ≤ g.pos k 1 - Fr.origin 1 := by
      rw [← hax]
      unfold minX
      rw [dite_eq_left ⟨_, hmem⟩]
      exact Finset.inf'_le (fun q : P × Fin 10 => q.1 1) hmem
    have hfree : ∀ i, i ≠ a → g.pos a 1 + 2 ≤ g.pos i 1 := fun i hi => by
      linarith [hkmin i hi, not_lt.1 hm]
    unfold climb
    split_ifs
    all_goals
      refine Or.inl ⟨rfl, Or.inr ⟨?_, hfree⟩⟩
      show Fr.toGlobal (pt2 _ _) 1 = _
      rw [(hglob _ _).2, ho1]; ring

end Look

/-! ## The step -/

private theorem two_le_dist {x y : P} (h : 4 ≤ (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) :
    2 ≤ dist x y := by
  rw [← Shared.dist_sq_coordinates] at h
  nlinarith [dist_nonneg (x := x) (y := y)]

/-- On the whole way to its held destination the leftmost robot is apart from the others. -/
private theorem UniqueInv.way_apart {n : ℕ} {rule : Rule n} {p : Config n} {a : Fin n}
    {g : GS n (Fin 10)} (I : UniqueInv rule p a g) {z : P}
    (hz : z ∈ segment ℝ (g.pos a) (heldDest rule g a)) {i : Fin n} (hi : i ≠ a) :
    2 ≤ dist z (p i) := by
  have hd := I.fat a i hi.symm
  rw [(I.others i hi).1] at hd
  have hx : g.pos a 1 < p i 1 := I.side.trans_lt (I.left i hi)
  obtain ⟨s, hs0, -, hc⟩ := mem_segment_coord hz
  have c0 := hc 0
  have c1 := hc 1
  rcases I.held with ⟨-, ⟨e0, e1⟩ | ⟨e1, hf⟩⟩ | ⟨-, e, -⟩
  · rw [e0, sub_self, mul_zero, add_zero] at c0
    have hz1 : z 1 ≤ g.pos a 1 := by
      have := mul_nonneg hs0 (sub_nonneg.2 e1); linarith
    have h4 := Shared.dist_sq_coordinates (g.pos a) (p i)
    refine two_le_dist ?_
    rw [c0]
    nlinarith
  · rw [e1, sub_self, mul_zero, add_zero] at c1
    refine two_le_dist ?_
    rw [c1]
    nlinarith [hf i hi, sq_nonneg (z 0 - p i 0)]
  · rw [e, segment_same, Set.mem_singleton_iff] at hz
    rw [hz]; exact hd

/-- **Obligation 3 of design 6920** (our repaired program): one event keeps `UniqueInv` or reaches
the leader boundary, and is swept collision free. -/
theorem uniqueStep : SeesSomeLeft → UniqueStep := by
  intro hG n p2 s2 F p g fr tr ev S a t I
  set rule := runRuleTwo (n := n) p2 s2 F with hrule
  have hstep := S.run.step t
  have key := held_step (rule := rule) I.fresh (fr t) (tr t) (ev t)
  have hfresh : Fresh (g (t + 1)) := by
    rw [hstep]; exact fresh_gstep I.fresh _ _ _
  simp only [← hrule] at hstep
  simp only [← hstep] at key
  generalize g (t + 1) = g' at key hfresh ⊢
  clear hstep
  have hpos : ∀ i, i ≠ a → (g t).pos i = p i := fun i hi => (I.others i hi).1
  have ho : ∀ i, (g t).lt i = off := fun i => by
    by_cases hi : i = a
    · rw [hi]; exact I.light
    · exact (I.others i hi).2.1
  have hl : ∀ l, l ≠ a → (g t).pos a 1 < (g t).pos l 1 := fun l hla => by
    rw [hpos l hla]; exact I.side.trans_lt (I.left l hla)
  have hinj : Function.Injective (g t).pos := fun i j hij => by
    by_contra hne
    have := I.fat i j hne
    rw [hij, dist_self] at this; norm_num at this
  have hn : ∃ l, l ≠ a := by
    have h3 := S.three
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 (by omega)
    exact exists_ne a
  -- the other robots stay at rest
  have hothers : ∀ i, i ≠ a → AtRest rule p g' i off := by
    intro i hi
    obtain ⟨r1, r2, r3, r4⟩ := I.others i hi
    obtain ⟨f0, f1, fs⟩ := S.axis t i
    rcases key i with ⟨k1, k2, k3, k4⟩ | ⟨k1, k2, k3, k4⟩
    · obtain ⟨q1, q2⟩ := other_look hG f0 f1 fs I.fat ho ⟨a, hl i hi⟩ p2 s2 F
      exact ⟨k1.trans r1, k2.trans r2, k3.trans q1, k4.trans (q2.trans r1)⟩
    · rw [r1, r4, segment_same, Set.mem_singleton_iff] at k3
      rw [k3, r4, segment_same, Set.mem_singleton_iff] at k4
      exact ⟨k3, k2.elim (fun h => h.trans r2) fun h => h.trans r3, k1.trans r3, k4⟩
  -- the leftmost robot moves on its way
  have hway : g'.pos a ∈ segment ℝ ((g t).pos a) (heldDest rule (g t) a) := by
    rcases key a with ⟨k1, -⟩ | ⟨-, -, k3, -⟩
    · rw [k1]; exact left_mem_segment ℝ _ _
    · exact k3
  have hsub : segment ℝ ((g t).pos a) (g'.pos a) ⊆
      segment ℝ ((g t).pos a) (heldDest rule (g t) a) :=
    (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) hway
  have hsw : SweptFree .touchAllowed (g t).pos g'.pos := by
    have hstill : ∀ i, i ≠ a → ∀ x ∈ segment ℝ ((g t).pos i) (g'.pos i), x = p i :=
      fun i hi x hx => by
        rw [hpos i hi, (hothers i hi).1, segment_same, Set.mem_singleton_iff] at hx
        exact hx
    intro i j hij x hx y hy
    show 2 ≤ dist x y
    by_cases hi : i = a
    · subst hi
      rw [hstill j hij.symm y hy]
      exact I.way_apart (hsub hx) hij.symm
    · rw [hstill i hi x hx]
      by_cases hj : j = a
      · subst hj
        rw [dist_comm]
        exact I.way_apart (hsub hy) hi
      · rw [hstill j hj y hy]
        have := I.fat i j hij
        rwa [hpos i hi, hpos j hj] at this
  refine ⟨hsw, ?_⟩
  have hfat := hsw.fatConfig_endpoints.2
  rcases key a with ⟨k1, k2, k3, k4⟩ | ⟨k1, k2, k3, k4⟩
  · -- a *Look* of the leftmost robot
    obtain ⟨f0, f1, fs⟩ := S.axis t a
    have hlook := leftmost_look f0 f1 fs hinj ho hl hn p2 s2 F
    simp only [← hrule, ← k3, ← k4, ← k1] at hlook
    refine Or.inl ⟨hfat, hfresh, I.left, hothers, k2.trans I.light, k1 ▸ I.side, ?_⟩
    rcases hlook with ⟨q1, q2 | ⟨q2, q3⟩⟩ | ⟨q1, q2, q3⟩
    · exact Or.inl ⟨q1, Or.inl q2⟩
    · exact Or.inl ⟨q1, Or.inr ⟨q2, fun i hi => hpos i hi ▸ q3 i hi⟩⟩
    · exact Or.inr ⟨q1, q2, q3.imp (fun h i hi => hpos i hi ▸ h i hi)
        fun h i hi => hpos i hi ▸ h i hi⟩
  · obtain ⟨s, hs0, hs1, c⟩ := mem_segment_coord k3
    obtain ⟨r, hr0, hr1, c'⟩ := mem_segment_coord k4
    rcases I.held with ⟨q1, q2⟩ | ⟨q1, q2, q3⟩
    · have hlt : g'.lt a = off := k2.elim (fun h => h.trans I.light) fun h => h.trans q1
      rcases q2 with ⟨e0, e1⟩ | ⟨e1, hf⟩
      · have m0 : g'.pos a 0 = (g t).pos a 0 := by rw [c 0, e0]; ring
        have m1 : g'.pos a 1 ≤ (g t).pos a 1 := by
          rw [c 1]; nlinarith
        have m2 : heldDest rule (g t) a 1 ≤ g'.pos a 1 := by
          rw [c 1]; nlinarith
        refine Or.inl ⟨hfat, hfresh, I.left, hothers, hlt, m1.trans I.side,
          Or.inl ⟨k1.trans q1, Or.inl ⟨?_, ?_⟩⟩⟩
        · rw [c' 0, e0, m0]; ring
        · rw [c' 1]; nlinarith
      · have m1 : g'.pos a 1 = (g t).pos a 1 := by rw [c 1, e1]; ring
        refine Or.inl ⟨hfat, hfresh, I.left, hothers, hlt, m1.le.trans I.side,
          Or.inl ⟨k1.trans q1, Or.inr ⟨?_, fun i hi => by rw [m1]; exact hf i hi⟩⟩⟩
        rw [c' 1, e1, m1]; ring
    · rw [q2, segment_same, Set.mem_singleton_iff] at k3
      rw [q2, k3, segment_same, Set.mem_singleton_iff] at k4
      have hd : heldDest rule g' a = g'.pos a := k4.trans k3.symm
      rcases k2 with h | h
      · exact Or.inl ⟨hfat, hfresh, I.left, hothers, h.trans I.light, by rw [k3]; exact I.side,
          Or.inr ⟨k1.trans q1, hd, by rw [k3]; exact q3⟩⟩
      · refine Or.inr ⟨⟨a, h.trans q1, fun i hi => ⟨(hothers i hi).2.1, ?_⟩, ?_⟩, hfat,
          pendingNoops_iff.2 fun i => ?_⟩
        · rw [k3, (hothers i hi).1]; exact I.side.trans_lt (I.left i hi)
        · rw [k3]
          exact q3.imp (fun h i hi => by rw [(hothers i hi).1]; exact h i hi)
            fun h i hi => by rw [(hothers i hi).1]; exact h i hi
        · by_cases hi : i = a
          · subst hi; exact ⟨k1.trans h.symm, hd⟩
          · obtain ⟨r1, r2, r3, r4⟩ := hothers i hi
            exact ⟨r3.trans r2.symm, r4.trans r1.symm⟩

end

end MobilityMatters.Survey.PatternFormation.BoseFat.Two
