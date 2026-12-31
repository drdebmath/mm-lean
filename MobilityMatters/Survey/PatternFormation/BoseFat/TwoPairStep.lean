module

public import MobilityMatters.Survey.PatternFormation.BoseFat.TwoPairProgress

@[expose] public section

/-!
# [Bose2020Fat] Phase 1 repaired, two or more leftmost robots: one event keeps the invariant

Hub task 6929 (obligation 8 of the design 6920).  **This is a fact about our own repaired program
`BoseFat/ProtocolTwo` and our own invariant `PairInv`, not a printed statement of the paper**; no
survey row is booked here.  The first version of `PairStep` was refuted in this task (a robot at
rest could hold a *Look* taken elsewhere); the statement proved here is over the `PairInv` corrected
on 24 Dec 2026 (field `fresh`).

All *Looks* are taken in one-axis frames of scale `1` (`Setting.axis`).  Imports
`BoseFat/TwoPairProgress` (hub task 6930) for `Stand`, `endNeighbour`, `mateNeighbour` and
`PairLit.boundary`; none of the results used from there assumes `PairStep`.

*Argument.*  `event_robot`: an event either lets a robot take a fresh *Look*, or moves it along the
segment to its held destination and never adds a new light or destination.  In the second case each
clause of `PairInv` carries over.  In the first case the snapshot is the current state.  Then
`lineFiveTwo` fails, because otherwise the first batch is the two level ends, `SeesNearRight` puts
every other robot at distance `gapD F` or more, `sees_facing` shows the whole second batch, and
Phase 1 would be over (`not_lineFiveTwo`).  So the robot runs `phaseOneTwo`, and nobody runs `p2`.
A robot to the right stays (`SeesSomeLeft`), a robot between the ends turns `interior` or stays, and
an end moves only when `Released`: a robot between two others of one column hides them from each
other (`hidden_in_column`), so an `interior` robot that an end sees in the column is its neighbour.

| Source | Lean declarations | Status |
| --- | --- | --- |
| three discs of one column: the outer two do not see each other (ours) | `hidden_in_column` | PROVED |
| one robot across one event (ours) | `event_robot` | PROVED (hypothesis: `Fresh`) |
| repaired Algorithm 1 line 5 (p. 4) is false before the end of Phase 1 | `not_lineFiveTwo` | PROVED (hypotheses: `SeesNearRight`, `PairInv`, not `TwoBoundary`, start `FatConfig` and not `MirrorPaired`) |
| a robot right of the first batch stays (repaired Algorithm 2, p. 5) | `outside_look` | PROVED (hypotheses: `SeesSomeLeft`, `Stand`, state `FatConfig`, line 5 false) |
| a robot between the ends turns `interior` or stays (repaired Algorithm 2, p. 5) | `mate_look_keeps` | PROVED (hypotheses: `Stand` from both ends, line 5 false) |
| an end stays, or turns `terminal`, or moves left once `Released` (repaired Algorithm 2, p. 5) | `end_look_keeps` | PROVED (hypotheses: `PairInv`, `FatConfig` of start and state, line 5 false) |
| obligation 8 of design 6920 (ours; for Thms 4, 5, pp. 11-13) | `pairStep` | PROVED (hypotheses: `SeesSomeLeft`, `SeesNearRight`, as the task fixes; both are proved in `BoseFat/TwoSight`, hub task 6926, not imported here) |
-/

namespace MobilityMatters.Survey.PatternFormation.BoseFat.Two

open MobilityMatters.Common MobilityMatters.Plane
open MobilityMatters.Assemble.Plane MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Assemble.Plane.OpaqueEventAbs MobilityMatters.Assemble.Plane.FatEventAbs
open Classical

noncomputable section

/-! ## Geometry -/

private theorem distSq (x y : P) : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  have e := EuclideanSpace.dist_sq_eq x y
  rwa [Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs] at e

/-- **A robot between two robots of one column hides them from each other.** -/
theorem hidden_in_column {n : ℕ} {c : Config n} {i j l : Fin n} {d : ℝ} (hd : d = 1 ∨ d = -1)
    (hij : c i 1 = c j 1) (hil : c i 1 = c l 1) (h1 : d * c i 0 + 2 ≤ d * c l 0)
    (h2 : d * c l 0 + 2 ≤ d * c j 0) : ¬ SeesFatBoundary c i j := by
  rintro ⟨x, hx, y, hy, h⟩
  have li : l ≠ i := fun e => by rw [e] at h1; linarith
  have lj : l ≠ j := fun e => by rw [e] at h2; linarith
  have hd2 : d ^ 2 = 1 := by rcases hd with rfl | rfl <;> norm_num
  have hx2 := distSq x (c i)
  have hy2 := distSq y (c j)
  rw [Metric.mem_sphere.1 hx] at hx2
  rw [Metric.mem_sphere.1 hy] at hy2
  have ex : (d * x 0 - d * c i 0) ^ 2 = (x 0 - c i 0) ^ 2 := by
    have : (d * x 0 - d * c i 0) ^ 2 = d ^ 2 * (x 0 - c i 0) ^ 2 := by ring
    rw [this, hd2, one_mul]
  have ey : (d * y 0 - d * c j 0) ^ 2 = (y 0 - c j 0) ^ 2 := by
    have : (d * y 0 - d * c j 0) ^ 2 = d ^ 2 * (y 0 - c j 0) ^ 2 := by ring
    rw [this, hd2, one_mul]
  have x0 := abs_le.1 (abs_le_of_sq_le_sq (a := d * x 0 - d * c i 0) (b := 1)
    (by nlinarith [sq_nonneg (x 1 - c i 1)]) (by norm_num))
  have x1 := abs_le.1 (abs_le_of_sq_le_sq (a := x 1 - c i 1) (b := 1)
    (by nlinarith [sq_nonneg (x 0 - c i 0)]) (by norm_num))
  have y0 := abs_le.1 (abs_le_of_sq_le_sq (a := d * y 0 - d * c j 0) (b := 1)
    (by nlinarith [sq_nonneg (y 1 - c j 1)]) (by norm_num))
  have y1 := abs_le.1 (abs_le_of_sq_le_sq (a := y 1 - c j 1) (b := 1)
    (by nlinarith [sq_nonneg (y 0 - c j 0)]) (by norm_num))
  have hpos : 0 < d * y 0 - d * x 0 := by linarith
  set s := (d * c l 0 - d * x 0) / (d * y 0 - d * x 0) with hs
  have s0 : 0 ≤ s := div_nonneg (by linarith) hpos.le
  have s1 : s ≤ 1 := (div_le_one hpos).2 (by linarith)
  have hsm : s * (d * y 0 - d * x 0) = d * c l 0 - d * x 0 := div_mul_cancel₀ _ hpos.ne'
  have hz : (1 - s) • x + s • y ∈ segment ℝ x y := ⟨1 - s, s, by linarith, s0, by ring, rfl⟩
  have z0 : ((1 - s) • x + s • y : P) 0 = c l 0 := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rcases hd with rfl | rfl <;> linarith
  have z1 : ((1 - s) • x + s • y : P) 1 - c l 1 = (1 - s) * (x 1 - c l 1) + s * (y 1 - c l 1) := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  refine Set.eq_empty_iff_forall_notMem.1 (h l li lj) _ ⟨hz, Metric.mem_closedBall.2 ?_⟩
  have hq := distSq ((1 - s) • x + s • y) (c l)
  rw [z0, z1, sub_self] at hq
  rw [← hil] at hq
  rw [← hij] at y1
  have t0 : 0 ≤ 1 - s := by linarith
  have b1 : (1 - s) * (x 1 - c i 1) + s * (y 1 - c i 1) ≤ 1 := by
    linarith [mul_le_mul_of_nonneg_left x1.2 t0, mul_le_mul_of_nonneg_left y1.2 s0]
  have b2 : -1 ≤ (1 - s) * (x 1 - c i 1) + s * (y 1 - c i 1) := by
    linarith [mul_le_mul_of_nonneg_left x1.1 t0, mul_le_mul_of_nonneg_left y1.1 s0]
  have b3 := (sq_le_one_iff_abs_le_one _).2 (abs_le.2 ⟨b2, b1⟩)
  refine (sq_le_one_iff₀ dist_nonneg).1 ?_
  rw [hq]; linarith

/-- `x` is a place that robot `i` may take: an end is on its horizontal line, not to the right of
its start; every other robot is at its start. -/
def OnTrack {n : ℕ} (p : Config n) (a b i : Fin n) (x : P) : Prop :=
  x 0 = p i 0 ∧ x 1 ≤ p i 1 ∧ (i ≠ a → i ≠ b → x = p i)

/-- Two robots on their tracks have disjoint open discs. -/
theorem OnTrack.apart {n : ℕ} {p : Config n} (hp : FatConfig p) {a b : Fin n}
    (hc : p a 1 = p b 1) (hf : ∀ i, p a 1 ≤ p i 1) {i j : Fin n} (hij : i ≠ j) {x y : P}
    (hx : OnTrack p a b i x) (hy : OnTrack p a b j y) : 2 ≤ dist x y := by
  have h0 := hp i j hij
  have e0 := distSq (p i) (p j)
  have e := distSq x y
  obtain ⟨x0, x1, x2⟩ := hx
  obtain ⟨y0, y1, y2⟩ := hy
  have h4 : 4 ≤ (p i 0 - p j 0) ^ 2 + (p i 1 - p j 1) ^ 2 := by nlinarith
  have hcol : ∀ k, (k = a ∨ k = b) → p k 1 = p a 1 := by
    rintro k (rfl | rfl); exacts [rfl, hc.symm]
  have key : 4 ≤ (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
    rw [x0, y0]
    by_cases hi : i = a ∨ i = b <;> by_cases hj : j = a ∨ j = b
    · rw [hcol i hi, hcol j hj] at h4
      nlinarith [sq_nonneg (x 1 - y 1)]
    · push Not at hj
      rw [y2 hj.1 hj.2]
      have := hf j
      rw [hcol i hi] at h4 x1
      nlinarith
    · push Not at hi
      rw [x2 hi.1 hi.2]
      have := hf i
      rw [hcol j hj] at h4 y1
      nlinarith
    · push Not at hi hj
      rw [x2 hi.1 hi.2, y2 hj.1 hj.2]; exact h4
  by_contra hlt
  nlinarith [dist_nonneg (x := x) (y := y)]

/-- A point of a horizontal segment that leads to the left. -/
private theorem seg_left {u v x : P} (h : x ∈ segment ℝ u v) (h0 : v 0 = u 0) (h1 : v 1 ≤ u 1) :
    x 0 = u 0 ∧ v 1 ≤ x 1 ∧ x 1 ≤ u 1 := by
  obtain ⟨s, s0, s1, hs⟩ := mem_segment_coord h
  have e0 := hs 0
  have e1 := hs 1
  refine ⟨by rw [e0, h0]; ring, ?_, ?_⟩ <;> nlinarith

/-- The track of a robot is convex. -/
theorem OnTrack.segment {n : ℕ} {p : Config n} {a b i : Fin n} {x y z : P}
    (hx : OnTrack p a b i x) (hy : OnTrack p a b i y) (h : z ∈ segment ℝ x y) :
    OnTrack p a b i z := by
  obtain ⟨s, s0, s1, hs⟩ := mem_segment_coord h
  have e0 := hs 0
  have e1 := hs 1
  refine ⟨by rw [e0, hx.1, hy.1]; ring, by nlinarith [hx.2.1, hy.2.1], fun h1 h2 => ?_⟩
  rw [hx.2.2 h1 h2, hy.2.2 h1 h2, segment_same] at h
  exact h

/-! ## One robot across one event -/

/-- Robot `j` takes no *Look*: it moves along the segment to its held destination, which can only
come nearer (a move may be stopped early), and its light can only become the held one. -/
structure Carries {n : ℕ} (rule : Rule n) (g g' : GS n (Fin 10)) (j : Fin n) : Prop where
  pos : g'.pos j ∈ segment ℝ (g.pos j) (heldDest rule g j)
  dest : heldDest rule g' j ∈ segment ℝ (g'.pos j) (heldDest rule g j)
  held : heldLight rule g' j = heldLight rule g j
  light : g'.lt j = g.lt j ∨ g'.lt j = heldLight rule g j
  still : g'.pos j = g.pos j ∨ g.lt j = heldLight rule g j

/-- Robot `j` takes a *Look* at the state `g` in the frame `Fr`. -/
structure Looks {n : ℕ} (rule : Rule n) (g g' : GS n (Fin 10)) (j : Fin n) (Fr : Frame) :
    Prop where
  pos : g'.pos j = g.pos j
  light : g'.lt j = g.lt j
  held : heldLight rule g' j = (rule (oview .unlimited (fatSight n) Fr (cur g) j)).1
  dest : heldDest rule g' j =
    Fr.toGlobal (rule (oview .unlimited (fatSight n) Fr (cur g) j)).2

private theorem carries_same {n : ℕ} {rule : Rule n} {g g' : GS n (Fin 10)} {j : Fin n}
    (h1 : g'.pos j = g.pos j) (h2 : g'.lt j = g.lt j) (h3 : g'.ph j = g.ph j) :
    Carries rule g g' j := by
  have e1 : heldDest rule g' j = heldDest rule g j := by simp only [heldDest, h1, h3]
  have e2 : heldLight rule g' j = heldLight rule g j := by simp only [heldLight, h2, h3]
  exact ⟨h1 ▸ left_mem_segment ℝ _ _, e1 ▸ right_mem_segment ℝ _ _, e2, Or.inl h2, Or.inl h1⟩

/-- **One event, one robot**: it carries on, or takes a *Look*. -/
theorem event_robot {n : ℕ} {rule : Rule n} {g : GS n (Fin 10)} (hf : Fresh g)
    (fr : Fin n → Frame) (tr : Fin n → ℝ) (e : Ev n P) (j : Fin n) :
    Carries rule g (fatStep rule g fr tr e) j ∨ Looks rule g (fatStep rule g fr tr e) j (fr j) := by
  rcases e with _ | i | i | ⟨i, q⟩ | i
  · exact Or.inl (carries_same rfl rfl rfl)
  · by_cases hij : i = j
    · subst hij
      cases hp : g.ph i with
      | idle => right; constructor <;> simp [fatStep, gstep, hp, heldLight, heldDest]
      | looked _ _ _ => left; apply carries_same <;> simp [fatStep, gstep, hp]
      | moving _ => left; apply carries_same <;> simp [fatStep, gstep, hp]
    · left
      apply carries_same <;> cases hp : g.ph i <;>
        simp [fatStep, gstep, hp, Function.update_of_ne (Ne.symm hij)]
  · left
    by_cases hij : i = j
    · subst hij
      cases hp : g.ph i with
      | idle => apply carries_same <;> simp [fatStep, gstep, hp]
      | moving _ => apply carries_same <;> simp [fatStep, gstep, hp]
      | looked Fr τ cf =>
        have h := hf i Fr τ cf hp
        constructor
        · simpa [fatStep, gstep, hp] using left_mem_segment ℝ (g.pos i) _
        · simpa [fatStep, gstep, hp, heldDest, moveTo, h] using stopPoint_mem_segment (g.pos i)
            (Fr.toGlobal (rule (oview .unlimited (fatSight n) Fr cf i)).2) τ 1
        · simp [fatStep, gstep, hp, heldLight]
        · right; simp [fatStep, gstep, hp, heldLight]
        · left; simp [fatStep, gstep, hp]
    · apply carries_same <;> cases hp : g.ph i <;>
        simp [fatStep, gstep, hp, Function.update_of_ne (Ne.symm hij)]
  · left
    by_cases hij : i = j
    · subst hij
      cases hp : g.ph i with
      | idle => apply carries_same <;> simp [fatStep, gstep, hp]
      | looked _ _ _ => apply carries_same <;> simp [fatStep, gstep, hp]
      | moving y =>
        by_cases hq : q ∈ segment ℝ (g.pos i) y
        · constructor
          · simp [fatStep, gstep, hp, hq, heldDest]
          · simp [fatStep, gstep, hp, hq, heldDest, right_mem_segment]
          · simp [fatStep, gstep, hp, hq, heldLight]
          · left; simp [fatStep, gstep, hp, hq]
          · right; simp [hp, heldLight]
        · apply carries_same <;> simp [fatStep, gstep, hp, hq]
    · apply carries_same <;> cases hp : g.ph i <;> simp [fatStep, gstep, hp] <;>
        split_ifs <;> simp [Function.update_of_ne (Ne.symm hij)]
  · left
    by_cases hij : i = j
    · subst hij
      cases hp : g.ph i with
      | idle => apply carries_same <;> simp [fatStep, gstep, hp]
      | looked _ _ _ => apply carries_same <;> simp [fatStep, gstep, hp]
      | moving y =>
        constructor
        · simpa [fatStep, gstep, hp, heldDest] using right_mem_segment ℝ (g.pos i) y
        · simp [fatStep, gstep, hp, heldDest]
        · simp [fatStep, gstep, hp, heldLight]
        · left; simp [fatStep, gstep, hp]
        · right; simp [hp, heldLight]
    · apply carries_same <;> cases hp : g.ph i <;>
        simp [fatStep, gstep, hp, Function.update_of_ne (Ne.symm hij)]

/-! ## The branches of the repaired Phase 1 rule -/

section Branches

variable {F : Multiset P} {v : FView 0}

private theorem branch_right (h0 : light v = off) (h1 : ¬ firstBatch v)
    (h2 : ¬ onLineWith v interior) : phaseOneTwo F v = stay v := by
  have k : ¬ (off : Fin 10) = terminal := by decide
  simp [phaseOneTwo, phaseOne, h0, h1, h2, k]

private theorem branch_interior (h0 : light v = interior) : phaseOneTwo F v = stay v := by
  have k : ¬ (interior : Fin 10) = terminal := by decide
  have k' : ¬ (interior : Fin 10) = off := by decide
  simp [phaseOneTwo, phaseOne, h0, k, k']

private theorem branch_mate (h0 : light v = off) (h1 : ¬ aloneInBatch v) (h2 : ¬ isTerminal v) :
    phaseOneTwo F v = (interior, v.own) ∨ phaseOneTwo F v = stay v := by
  have k : ¬ (off : Fin 10) = terminal := by decide
  by_cases h3 : firstBatch v
  · left; simp [phaseOneTwo, phaseOne, h0, h1, h2, h3, k]
  by_cases h4 : onLineWith v interior
  · left; simp [phaseOneTwo, phaseOne, h0, h2, h3, h4, k]
  · exact Or.inr (branch_right h0 h3 h4)

private theorem branch_end_off (h0 : light v = off) (h1 : ¬ aloneInBatch v) (h2 : isTerminal v) :
    phaseOneTwo F v = (terminal, v.own) ∨ phaseOneTwo F v = stay v ∨
      (onLineWith v interior ∧ phaseOneTwo F v = (terminal, leftBy v (gapD F))) := by
  have k : ¬ (off : Fin 10) = terminal := by decide
  by_cases h3 : firstBatch v
  · left; simp [phaseOneTwo, phaseOne, h0, h1, h2, h3, k]
  by_cases h4 : onLineWith v interior
  · right
    by_cases h5 : (leftOf v).card = 1 ∧ ∀ q ∈ leftOf v, q.2 = terminal
    · refine Or.inr ⟨h4, ?_⟩
      unfold phaseOneTwo
      rw [ite_eq_right (fun h => h1 h.2.2), ite_eq_right (fun h => k (h0.symm.trans h.1))]
      unfold phaseOne
      dsimp only
      rw [ite_eq_left h0, ite_eq_right (fun h => h1 h.2), ite_eq_right h3, ite_eq_left h4,
        ite_eq_right (not_not.2 h2), ite_eq_left h5]
    · left
      unfold phaseOneTwo
      rw [ite_eq_right (fun h => h1 h.2.2), ite_eq_right (fun h => k (h0.symm.trans h.1))]
      unfold phaseOne
      dsimp only
      rw [ite_eq_left h0, ite_eq_right (fun h => h1 h.2), ite_eq_right h3, ite_eq_left h4,
        ite_eq_right (not_not.2 h2), ite_eq_right h5]
  · exact Or.inr (Or.inl (branch_right h0 h3 h4))

private theorem branch_end_terminal (h0 : light v = terminal) :
    phaseOneTwo F v = stay v ∨
      (onLineWith v interior ∧ phaseOneTwo F v = (terminal, leftBy v (gapD F))) ∨
      (onLineWith v terminal ∧ gapRight v (gapD F) < gapD F ∧
        phaseOneTwo F v = (terminal, leftBy v (gapD F - gapRight v (gapD F)))) ∨
      (aloneInBatch v ∧ (∃ q ∈ leftOf v, q.2 = terminal) ∧
        phaseOneTwo F v = (terminal, leftBy v (gapLeftTerminal v))) := by
  have k : ¬ (terminal : Fin 10) = off := by decide
  unfold phaseOneTwo
  rw [ite_eq_right (fun h => k (h0.symm.trans h.1))]
  by_cases h1 : light v = terminal ∧ ¬ aloneInBatch v ∧ ¬ onLineWith v interior ∧
      ¬ onLineWith v terminal
  · left; rw [ite_eq_left h1]
  rw [ite_eq_right h1]
  unfold phaseOne
  dsimp only
  rw [ite_eq_right (fun h => k (h0.symm.trans h)), ite_eq_left h0]
  by_cases h2 : onLineWith v interior
  · right; left; rw [ite_eq_left h2]; exact ⟨h2, rfl⟩
  rw [ite_eq_right h2]
  by_cases h3 : onLineWith v terminal
  · rw [ite_eq_left h3]
    by_cases h4 : gapRight v (gapD F) < gapD F
    · right; right; left; rw [ite_eq_left h4]; exact ⟨h3, h4, rfl⟩
    · left; rw [ite_eq_right h4]
  rw [ite_eq_right h3]
  by_cases h4 : ∃ q ∈ leftOf v, q.2 = terminal
  · right; right; right
    rw [ite_eq_left h4]
    exact ⟨by_contra fun h => h1 ⟨h0, h, h2, h3⟩, h4, rfl⟩
  · left; rw [ite_eq_right h4]

end Branches

/-! ## What a robot computes on a fresh *Look* -/

section Looking

variable {n : ℕ} {F : Multiset P} {p : Config n} {a b e f : Fin n} {d : ℝ} {g : GS n (Fin 10)}
  {Fr : Frame} {rule : Rule n}

private theorem gap_gt (F : Multiset P) : 2 < gapD F := by
  have : (0 : ℝ) ≤ F.card := Nat.cast_nonneg _
  unfold gapD; linarith

/-- The height in a one-axis frame of scale `1`, up to the sign. -/
private theorem toLocal_height (h : Fr.R 0 1 = 0 ∧ Fr.R 1 1 = 1 ∧ Fr.scale = 1) :
    ∃ o0 s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ x, Fr.toLocal x 0 = s * (x 0 - o0) := by
  obtain ⟨h0, h1, hs⟩ := h
  have k := congrFun (congrFun Fr.orthogonal 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two, h0, h1] at k
  have k0 := congrFun (congrFun Fr.orthogonal 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two, k] at k0
  exact ⟨Fr.origin 0, Fr.R 0 0, mul_self_eq_one_iff.1 k0, fun x => by
    simp [Frame.toLocal, k, h0, hs]⟩

/-- The destination `r` to the left, read globally. -/
private theorem toGlobal_leftBy (h : Fr.R 0 1 = 0 ∧ Fr.R 1 1 = 1 ∧ Fr.scale = 1) (i : Fin n)
    (r : ℝ) : Fr.toGlobal (leftBy (eyeView Fr g i) r) 0 = g.pos i 0 ∧
      Fr.toGlobal (leftBy (eyeView Fr g i) r) 1 = g.pos i 1 - r := by
  obtain ⟨o0, s, hs, ht⟩ := toLocal_height h
  have e0 := ht (Fr.toGlobal (leftBy (eyeView Fr g i) r))
  have e1 := toLocal_axis h.1 h.2.1 h.2.2 (Fr.toGlobal (leftBy (eyeView Fr g i) r))
  rw [Frame.toLocal_toGlobal] at e0 e1
  have o0' : leftBy (eyeView Fr g i) r 0 = s * (g.pos i 0 - o0) := ht _
  have o1' : leftBy (eyeView Fr g i) r 1 = g.pos i 1 - Fr.origin 1 - r := by
    show Fr.toLocal (g.pos i) 1 - r = _
    rw [toLocal_axis h.1 h.2.1 h.2.2]
  rw [o0'] at e0
  rw [o1'] at e1
  constructor
  · rcases hs with rfl | rfl <;> linarith
  · linarith

private theorem toLocal_inj {x y : P} (h : Fr.toLocal x = Fr.toLocal y) : x = y := by
  have := congrArg Fr.toGlobal h
  rwa [Frame.toGlobal_toLocal, Frame.toGlobal_toLocal] at this

private theorem toGlobal_own (i : Fin n) : Fr.toGlobal (eyeView Fr g i).own = g.pos i :=
  Fr.toGlobal_toLocal _

private theorem in_view (hinj : Function.Injective g.pos) {i : Fin n} {q : P × Fin 10} :
    q ∈ lights (eyeView Fr g i) ↔
      ∃ j, j ≠ i ∧ SeesFatBoundary g.pos i j ∧ q = (Fr.toLocal (g.pos j), g.lt j) := by
  refine mem_lights.trans ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  obtain ⟨j, hj, -, rfl⟩ := h
  exact fun he => hj (hinj (toLocal_inj he))

/-- Before the end of Phase 1 a robot whose line 5 is false runs the Phase 1 rule. -/
private theorem runs_phaseOne (p2 s2 : PatternRule) (T : Stand F p a b e f d g) (i : Fin n)
    (h5 : ¬ lineFiveTwo F (eyeView Fr g i)) :
    runRuleTwo p2 s2 F (oview .unlimited (fatSight n) Fr (cur g) i) =
      phaseOneTwo F (eyeView Fr g i) := by
  have k : ∀ j, g.lt j ≠ leader ∧ g.lt j ≠ done ∧ ¬ phaseTwoColour (g.lt j) := fun j => by
    have : ∀ c : Fin 10, (c = off ∨ c = terminal ∨ c = interior) → c ≠ leader ∧ c ≠ done ∧
      ¬ phaseTwoColour c := by unfold phaseTwoColour; decide
    exact this _ (T.lights3 j)
  have kq : ∀ q ∈ lights (eyeView Fr g i), ∃ j, q.2 = g.lt j := fun q hq => by
    obtain ⟨j, -, -, rfl⟩ := (in_view T.inj).1 hq; exact ⟨j, rfl⟩
  have h2 : ¬ stageTwoRoute (eyeView Fr g i) := by
    rintro (h | h | ⟨q, hq, h⟩ | ⟨q, hq, h⟩)
    · exact (k i).1 h
    · exact (k i).2.1 h
    · obtain ⟨j, hj⟩ := kq q hq; exact (k j).1 (hj.symm.trans h)
    · obtain ⟨j, hj⟩ := kq q hq; exact (k j).2.1 (hj.symm.trans h)
  have h3 : ¬ phaseTwoRouteTwo F (eyeView Fr g i) := by
    rintro (h | h | ⟨q, hq, h⟩)
    · exact h5 h
    · exact (k i).2.2 h
    · obtain ⟨j, hj⟩ := kq q hq; rw [hj] at h; exact (k j).2.2 h
  show dispatchTwo p2 s2 F (eyeView Fr g i) = _
  unfold dispatchTwo
  rw [ite_eq_right h2, ite_eq_right h3]

/-- Every robot is an end, between the ends, or to the right of the first batch. -/
theorem PairInv.kinds (h : PairInv F rule p a b g) (i : Fin n) :
    (∃ f d, EndSide p a b i f d) ∨ PairMate p a b i ∨ p a 1 < p i 1 := by
  by_cases h1 : i = a
  · exact Or.inl ⟨b, 1, h1 ▸ h.sideA⟩
  by_cases h2 : i = b
  · exact Or.inl ⟨a, -1, h2 ▸ h.sideB⟩
  rcases (h.first i).lt_or_eq with h3 | h3
  · exact Or.inr (Or.inr h3)
  · exact Or.inr (Or.inl ⟨h1, h2, h3.symm⟩)

/-- **The repaired line 5 is exact**: it is false for every robot until Phase 1 is over. -/
theorem not_lineFiveTwo (hN : SeesNearRight)
    (hF : Fr.R 0 1 = 0 ∧ Fr.R 1 1 = 1 ∧ Fr.scale = 1) (hI : PairInv F rule p a b g)
    (hB : ¬ TwoBoundary F rule g) (hp : FatConfig p) (hg : FatConfig g.pos)
    (hmir : ¬ MirrorPaired p) (e : Fin n) : ¬ lineFiveTwo F (eyeView Fr g e) := by
  rintro ⟨hl, q, hq, hq1, hq2, h3, h4⟩
  have hD := gap_gt F
  have hle : g.lt e = terminal := hl
  have ax := toLocal_axis hF.1 hF.2.1 hF.2.2
  have own1 : (eyeView Fr g e).own 1 = g.pos e 1 - Fr.origin 1 := ax _
  have kit : ¬ (interior : Fin 10) = terminal := by decide
  have kot : ¬ (off : Fin 10) = terminal := by decide
  obtain ⟨f, d, S⟩ : ∃ f d, EndSide p a b e f d := by
    have T := hI.stand hp hg hI.sideA
    rcases hI.kinds e with h | h | h
    · exact h
    · rcases (T.mate e h).2.2.2.2.1 with h' | h' <;> rw [h'] at hle
      exacts [absurd hle kot, absurd hle kit]
    · rw [(T.out e h).2.2.2] at hle; exact absurd hle kot
  have T := hI.stand hp hg S
  obtain ⟨l, l1, l2, rfl⟩ := (in_view T.inj).1 hq
  simp only [ax, own1] at hq1 hq2 h3
  have hlf : l = f := by
    rcases T.cls l with h | h | h | h
    · exact absurd h l1
    · exact h
    · rcases (T.mate l h).2.2.2.2.1 with h' | h' <;> rw [h'] at hq2
      exacts [absurd hq2 kot, absurd hq2 kit]
    · rw [(T.out l h).2.2.2] at hq2; exact absurd hq2 kot
  subst hlf
  have hne : ∀ j, j ≠ l → (Fr.toLocal (g.pos j), g.lt j) ≠ (Fr.toLocal (g.pos l), g.lt l) :=
    fun j hj he => hj (T.inj (toLocal_inj (Prod.ext_iff.1 he).1))
  have far : ∀ j, j ≠ e → j ≠ l → SeesFatBoundary g.pos e j →
      g.pos e 1 + gapD F ≤ g.pos j 1 := fun j j1 j2 j3 => by
    have := h3 _ ((in_view T.inj).2 ⟨j, j1, j3, rfl⟩) (hne j j2)
    simp only [ax] at this
    linarith
  have hc : ¬ (g.pos e 1 = p a 1 ∧ ∃ m, PairMate p a b m) := by
    rintro ⟨hx, hm⟩
    obtain ⟨j, j1, j2, j3, j4⟩ := T.endNeighbour hx (Or.inl hm)
    have hjm : PairMate p a b j := j4.elim id fun h => absurd hm h.2
    have := far j j1 (T.mate j hjm).2.1 j3
    linarith
  have hcol : ∀ j, j ≠ e → j ≠ l → p a 1 ≤ g.pos j 1 := fun j j1 j2 => by
    rcases T.cls j with h | h | h | h
    · exact absurd h j1
    · exact absurd h j2
    · obtain ⟨-, -, q, q1, -⟩ := T.mate j h; rw [q, q1]
    · rw [(T.out j h).2.2.1]; exact h.le
  have hright : ∀ j, j ≠ e → j ≠ l → g.pos e 1 < g.pos j 1 := fun j j1 j2 => by
    rcases T.cls j with h | h | h | h
    · exact absurd h j1
    · exact absurd h j2
    · exact lt_of_lt_of_le (lt_of_le_of_ne T.e1 fun h' => hc ⟨h', j, h⟩) (hcol j j1 j2)
    · rw [(T.out j h).2.2.1]; exact lt_of_le_of_lt T.e1 h
  have hlev : g.pos e 1 = g.pos l 1 := by linarith
  have hall : ∀ j, j ≠ e → j ≠ l → g.pos e 1 + gapD F ≤ g.pos j 1 := by
    intro j j1 j2
    by_contra hlt
    push Not at hlt
    obtain ⟨k, k1, k2, k3⟩ := hN n g.pos e l (gapD F) hg hD l1.symm hlev
      (fun i => by
        by_cases i1 : i = e
        · rw [i1]
        by_cases i2 : i = l
        · rw [i2, hlev]
        exact (hright i i1 i2).le)
      (fun i hi => by
        by_contra hc'
        push Not at hc'
        linarith [hright i hc'.1 hc'.2]) ⟨j, hright j j1 j2, hlt⟩
    have := far k (fun h => by rw [h] at k1; exact lt_irrefl _ k1)
      (fun h => by rw [h, hlev] at k1; exact lt_irrefl _ k1) k3
    linarith
  have hlit : ∀ m, PairMate p a b m → g.lt m = interior := by
    intro m hm
    have hlt : g.pos e 1 < p a 1 := lt_of_le_of_ne T.e1 fun h => hc ⟨h, m, hm⟩
    obtain ⟨m0, hm0, hi, -⟩ := T.near hlt ⟨m, hm⟩
    have look : ∀ k, PairMate p a b k → (Fr.toLocal (g.pos k), g.lt k) ∈ lights (eyeView Fr g e) ∧
        (Fr.toLocal (g.pos k), g.lt k) ≠ (Fr.toLocal (g.pos l), g.lt l) ∧
        ∀ r ∈ lights (eyeView Fr g e), r ≠ (Fr.toLocal (g.pos l), g.lt l) →
          (Fr.toLocal (g.pos k), g.lt k).1 1 ≤ r.1 1 := by
      intro k hk
      obtain ⟨k1, k2, k3, k4, -⟩ := T.mate k hk
      have hs : SeesFatBoundary g.pos e k := by
        refine sees_facing hg (by linarith [hall k k1 k2]) fun j => ?_
        by_cases j1 : j = e
        · left; rw [j1]
        by_cases j2 : j = l
        · left; rw [j2, hlev]
        · right; rw [k3, k4]; exact hcol j j1 j2
      refine ⟨(in_view T.inj).2 ⟨k, k1, hs, rfl⟩, hne k k2, fun r hr hr' => ?_⟩
      obtain ⟨j, j1, -, rfl⟩ := (in_view T.inj).1 hr
      have j2 : j ≠ l := fun h => hr' (by rw [h])
      simp only [ax]
      have := hcol j j1 j2
      rw [k3, k4]; linarith
    obtain ⟨u1, u2, u3⟩ := look m hm
    obtain ⟨w1, w2, w3⟩ := look m0 hm0
    exact (h4 _ u1 _ w1 u2 w2 u3 w3).trans hi
  have hab : g.lt a = terminal ∧ g.lt b = terminal := by
    rcases S.ends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨hle, hq2⟩, ⟨hq2, hle⟩]
  exact hB (PairLit.boundary ⟨hI, hab.1, hab.2, hlit⟩ hp hg hmir S hlev hall)

/-- **A robot to the right of the first batch stays.** -/
theorem outside_look (hG : SeesSomeLeft) (p2 s2 : PatternRule)
    (hF : Fr.R 0 1 = 0 ∧ Fr.R 1 1 = 1 ∧ Fr.scale = 1) (T : Stand F p a b e f d g)
    (hg : FatConfig g.pos) {i : Fin n} (hi : p a 1 < p i 1)
    (h5 : ¬ lineFiveTwo F (eyeView Fr g i)) :
    (runRuleTwo p2 s2 F (oview .unlimited (fatSight n) Fr (cur g) i)).1 = off ∧
      Fr.toGlobal (runRuleTwo p2 s2 F (oview .unlimited (fatSight n) Fr (cur g) i)).2 = g.pos i := by
  have ax := toLocal_axis hF.1 hF.2.1 hF.2.2
  have own1 : (eyeView Fr g i).own 1 = g.pos i 1 - Fr.origin 1 := ax _
  obtain ⟨-, -, q, ql⟩ := T.out i hi
  have hl : light (eyeView Fr g i) = off := ql
  obtain ⟨j, j1, j2⟩ := hG n g.pos i hg ⟨e, by rw [q]; exact lt_of_le_of_lt T.e1 hi⟩
  rw [runs_phaseOne p2 s2 T i h5, branch_right hl]
  · exact ⟨hl, toGlobal_own i⟩
  · intro hfb
    have := hfb _ ((in_view T.inj).2 ⟨j, fun h => by rw [h] at j1; exact lt_irrefl _ j1, j2, rfl⟩)
    simp only [ax, own1] at this
    linarith
  · rintro ⟨r, hr, hr1, hr2⟩
    obtain ⟨l, -, -, rfl⟩ := (in_view T.inj).1 hr
    simp only [ax, own1] at hr1 hr2
    rcases T.cls l with rfl | rfl | h | h
    · rcases T.le with h' | h' <;> rw [h'] at hr2 <;> exact absurd hr2 (by decide)
    · rcases T.lf with h' | h' <;> rw [h'] at hr2 <;> exact absurd hr2 (by decide)
    · obtain ⟨-, -, m, m1, -⟩ := T.mate l h
      rw [m, m1, q] at hr1; linarith
    · rw [(T.out l h).2.2.2] at hr2; exact absurd hr2 (by decide)

/-- An `off` robot between the ends always sees a neighbour in the column towards the end `e`. -/
private theorem Stand.offNeighbour (T : Stand F p a b e f d g) {m : Fin n}
    (hm : PairMate p a b m) (h0 : g.lt m = off) :
    ∃ j, j ≠ m ∧ g.pos j 1 = p a 1 ∧ d * g.pos j 0 < d * g.pos m 0 ∧
      SeesFatBoundary g.pos m j := by
  obtain ⟨j, j1, j2, j3, j4, -⟩ := T.mateNeighbour hm (by
    by_cases he : g.pos e 1 = p a 1
    · exact Or.inl he
    right
    obtain ⟨m0, h1, h2, h3⟩ := T.near (lt_of_le_of_ne T.e1 he) ⟨m, hm⟩
    refine ⟨m0, h1, lt_of_le_of_ne (h3 m hm) fun h => ?_⟩
    obtain ⟨-, -, q, q1, -⟩ := T.mate m hm
    obtain ⟨-, -, r, r1, -⟩ := T.mate m0 h1
    have : m0 = m := T.inj (ext2 (by
      rw [q, r]; rcases T.sign with hd | hd <;> rw [hd] at h <;> linarith) (by rw [q, r, q1, r1]))
    rw [this, h0] at h2
    exact absurd h2 (by decide))
  exact ⟨j, j1, j2, j3, j4⟩

/-- **A robot between the ends turns `interior` or keeps its light, and stays where it is.** -/
theorem mate_look_keeps (p2 s2 : PatternRule)
    (hF : Fr.R 0 1 = 0 ∧ Fr.R 1 1 = 1 ∧ Fr.scale = 1) (TA : Stand F p a b a b 1 g)
    (TB : Stand F p a b b a (-1) g) {m : Fin n} (hm : PairMate p a b m)
    (h5 : ¬ lineFiveTwo F (eyeView Fr g m)) :
    ((runRuleTwo p2 s2 F (oview .unlimited (fatSight n) Fr (cur g) m)).1 = g.lt m ∨
        (runRuleTwo p2 s2 F (oview .unlimited (fatSight n) Fr (cur g) m)).1 = interior) ∧
      Fr.toGlobal (runRuleTwo p2 s2 F (oview .unlimited (fatSight n) Fr (cur g) m)).2 =
        g.pos m := by
  have ax := toLocal_axis hF.1 hF.2.1 hF.2.2
  obtain ⟨-, -, q, q1, hlt, -⟩ := TA.mate m hm
  have own1 : (eyeView Fr g m).own 1 = p a 1 - Fr.origin 1 := by rw [← q1, ← q]; exact ax _
  rw [runs_phaseOne p2 s2 TA m h5]
  rcases hlt with h0 | h0
  · obtain ⟨o0, s, hs, ht⟩ := toLocal_height hF
    have own0 : (eyeView Fr g m).own 0 = s * (g.pos m 0 - o0) := ht _
    obtain ⟨j, j1, j2, j3, j4⟩ := TA.offNeighbour hm h0
    obtain ⟨k, k1, k2, k3, k4⟩ := TB.offNeighbour hm h0
    have vj := (in_view (Fr := Fr) TA.inj).2 ⟨j, j1, j4, rfl⟩
    have vk := (in_view (Fr := Fr) TA.inj).2 ⟨k, k1, k4, rfl⟩
    have lj : Fr.toLocal (g.pos j) 1 = (eyeView Fr g m).own 1 := by rw [own1, ax, j2]
    have lk : Fr.toLocal (g.pos k) 1 = (eyeView Fr g m).own 1 := by rw [own1, ax, k2]
    have hnt : ¬ isTerminal (eyeView Fr g m) := by
      rintro (h | h)
      all_goals
        have h1 := h _ vj lj
        have h2 := h _ vk lk
        simp only [ht, own0] at h1 h2
        rcases hs with rfl | rfl <;> linarith
    rcases branch_mate (F := F) (v := eyeView Fr g m) h0 (fun h => h _ vj lj) hnt with h | h <;> rw [h]
    · exact ⟨Or.inr rfl, toGlobal_own m⟩
    · exact ⟨Or.inl rfl, toGlobal_own m⟩
  · rw [branch_interior (v := eyeView Fr g m) h0]
    exact ⟨Or.inl rfl, toGlobal_own m⟩

/-- What `PairEnd` asks of the light `c` and the destination `y` that an end computes. -/
structure EndOut (F : Multiset P) (p : Config n) (a b e : Fin n) (g : GS n (Fin 10))
    (c : Fin 10) (y : P) : Prop where
  light : c = g.lt e ∨ c = terminal
  height : y 0 = g.pos e 0
  low : goalX F p a b ≤ y 1
  high : y 1 ≤ g.pos e 1
  off : c = off → y 1 = g.pos e 1
  released : y 1 < p a 1 → Released p a b e g

/-- An `interior` robot that an end sees in the column is its neighbour, so the end is
`Released`. -/
private theorem released_of_sees (T : Stand F p a b e f d g) (hp : FatConfig p)
    (hx : g.pos e 1 = p a 1) {m : Fin n} (hm : PairMate p a b m) (hi : g.lt m = interior)
    (hs : SeesFatBoundary g.pos e m) : Released p a b e g := by
  refine ⟨fun k hk hmin => ?_, fun h => absurd ⟨m, hm⟩ h⟩
  obtain ⟨-, -, q, q1, -, q2, -⟩ := T.mate m hm
  obtain ⟨-, -, r, r1, -, r2, -⟩ := T.mate k hk
  have h1 := hmin m hm
  have hle : d * p k 0 ≤ d * p m 0 := by
    rcases T.sign with hd | hd <;> rw [hd] at q2 r2 ⊢
    · rw [abs_of_pos (by linarith), abs_of_pos (by linarith)] at h1; linarith
    · rw [abs_of_neg (by linarith), abs_of_neg (by linarith)] at h1; linarith
  by_cases hkm : k = m
  · rw [hkm]; exact hi
  exfalso
  have h4 := distSq (p k) (p m)
  have h5 := hp k m hkm
  rw [r1, q1] at h4
  have h6 : d * p k 0 + 2 ≤ d * p m 0 := by
    by_contra hlt
    rcases T.sign with hd | hd <;> rw [hd] at hle hlt <;> nlinarith
  exact hidden_in_column T.sign (l := k) (by rw [hx, q, q1]) (by rw [hx, r, r1])
    (by rw [T.e0, r]; exact r2) (by rw [q, r]; exact h6) hs

/-- **An end stays, turns `terminal`, or moves left**, never past `goalX` and only once
`Released`. -/
theorem end_look_keeps (p2 s2 : PatternRule)
    (hF : Fr.R 0 1 = 0 ∧ Fr.R 1 1 = 1 ∧ Fr.scale = 1) (hI : PairInv F rule p a b g)
    (hp : FatConfig p) (hg : FatConfig g.pos) (S : EndSide p a b e f d)
    (h5 : ¬ lineFiveTwo F (eyeView Fr g e)) :
    EndOut F p a b e g (runRuleTwo p2 s2 F (oview .unlimited (fatSight n) Fr (cur g) e)).1
      (Fr.toGlobal (runRuleTwo p2 s2 F (oview .unlimited (fatSight n) Fr (cur g) e)).2) := by
  have T := hI.stand hp hg S
  obtain ⟨Ie, If⟩ := S.endInv hI
  have hD := gap_gt F
  have ax := toLocal_axis hF.1 hF.2.1 hF.2.2
  have own1 : (eyeView Fr g e).own 1 = g.pos e 1 - Fr.origin 1 := ax _
  have kto : ¬ (terminal : Fin 10) = off := by decide
  have kti : ¬ (terminal : Fin 10) = interior := by decide
  have koi : ¬ (off : Fin 10) = interior := by decide
  have hrel : g.pos e 1 < p a 1 → Released p a b e g := fun h =>
    Ie.released (lt_of_le_of_lt Ie.destHigh h)
  -- staying, with the old light or as `terminal`
  have keep : ∀ c, (c = g.lt e ∨ c = terminal) →
      EndOut F p a b e g c (Fr.toGlobal (eyeView Fr g e).own) := fun c hc => by
    rw [toGlobal_own]
    exact ⟨hc, rfl, Ie.low, le_rfl, fun _ => rfl, hrel⟩
  -- moving `r` to the left
  have go : ∀ r, 0 ≤ r → goalX F p a b ≤ g.pos e 1 - r →
      (g.pos e 1 = p a 1 → Released p a b e g) →
      EndOut F p a b e g terminal (Fr.toGlobal (leftBy (eyeView Fr g e) r)) := fun r r0 r1 r2 => by
    obtain ⟨e0, e1⟩ := toGlobal_leftBy (g := g) hF e r
    exact ⟨Or.inr rfl, e0, by rw [e1]; exact r1, by rw [e1]; linarith, fun h => absurd h kto,
      fun _ => T.e1.lt_or_eq.elim hrel r2⟩
  -- an `interior` robot in sight on the own line
  have line : onLineWith (eyeView Fr g e) interior →
      EndOut F p a b e g terminal (Fr.toGlobal (leftBy (eyeView Fr g e) (gapD F))) := by
    rintro ⟨q, hq, hq1, hq2⟩
    obtain ⟨m, m1, m2, rfl⟩ := (in_view T.inj).1 hq
    simp only [ax, own1] at hq1 hq2
    have hm : PairMate p a b m := by
      rcases T.cls m with h | h | h | h
      · exact absurd h m1
      · rw [h] at hq2
        rcases T.lf with h' | h' <;> rw [h'] at hq2
        exacts [absurd hq2 koi, absurd hq2 kti]
      · exact h
      · rw [(T.out m h).2.2.2] at hq2; exact absurd hq2 koi
    obtain ⟨-, -, q, q1, -⟩ := T.mate m hm
    have hx : g.pos e 1 = p a 1 := by rw [q, q1] at hq1; linarith
    refine go _ (by linarith) ?_ fun _ => released_of_sees T hp hx hm hq2 m2
    unfold goalX
    rw [ite_eq_left ⟨m, hm⟩, hx]
  rw [runs_phaseOne p2 s2 T e h5]
  rcases T.le with h0 | h0
  · -- light `off`: still in the column
    have hx := T.offe h0
    have hcase : (∃ m, PairMate p a b m) ∨ g.pos f 1 = p a 1 := by
      by_contra hc
      push Not at hc
      have := (T.both (Or.inr (lt_of_le_of_ne T.f1 hc.2)) (by push Not; exact hc.1)).1
      exact kto (this.symm.trans h0)
    obtain ⟨j, j1, j2, j3, -⟩ := T.endNeighbour hx hcase
    have hna : ¬ aloneInBatch (eyeView Fr g e) := fun h =>
      h _ ((in_view T.inj).2 ⟨j, j1, j3, rfl⟩) (by simp only [ax, own1]; rw [j2, hx])
    obtain ⟨o0, s, hs, ht⟩ := toLocal_height hF
    have own0 : (eyeView Fr g e).own 0 = s * (p e 0 - o0) := by rw [← T.e0]; exact ht _
    have hside : ∀ q ∈ lights (eyeView Fr g e), q.1 1 = (eyeView Fr g e).own 1 →
        ∃ l, q.1 0 = s * (g.pos l 0 - o0) ∧ d * p e 0 < d * g.pos l 0 := by
      intro q hq hq1
      obtain ⟨l, l1, -, rfl⟩ := (in_view T.inj).1 hq
      refine ⟨l, ht _, ?_⟩
      simp only [ax, own1] at hq1
      rcases T.cls l with h | h | h | h
      · exact absurd h l1
      · rw [h, T.f0]; linarith [T.ef]
      · obtain ⟨-, -, q, -, -, q2, -⟩ := T.mate l h; rw [q]; linarith
      · rw [(T.out l h).2.2.1] at hq1; linarith
    have hter : isTerminal (eyeView Fr g e) := by
      by_cases hsd : s = d
      · right
        intro q hq hq1
        obtain ⟨l, h1, h2⟩ := hside q hq hq1
        rw [h1, own0, hsd]; linarith
      · left
        have : s = -d := by rcases hs with h | h <;> rcases T.sign with h' | h' <;> simp_all
        intro q hq hq1
        obtain ⟨l, h1, h2⟩ := hside q hq hq1
        rw [h1, own0, this]; linarith
    rcases branch_end_off (F := F) (v := eyeView Fr g e) h0 hna hter with h | h | ⟨h, h'⟩
    · rw [h]; exact keep _ (Or.inr rfl)
    · rw [h]; exact keep _ (Or.inl rfl)
    · rw [h']; exact line h
  · rcases branch_end_terminal (F := F) (v := eyeView Fr g e) h0 with
      h | ⟨h, h'⟩ | ⟨h, hgap, h'⟩ | ⟨hal, hL, h'⟩
    · rw [h]; exact keep _ (Or.inl rfl)
    · rw [h']; exact line h
    · -- level with the other end, which is in sight: open the gap to the next robot
      rw [h']
      obtain ⟨q, hq, hq1, hq2⟩ := h
      obtain ⟨l, l1, l2, rfl⟩ := (in_view T.inj).1 hq
      simp only [ax, own1] at hq1 hq2
      have hlf : l = f := by
        rcases T.cls l with h | h | h | h
        · exact absurd h l1
        · exact h
        · rcases (T.mate l h).2.2.2.2.1 with h' | h' <;> rw [h'] at hq2
          exacts [absurd hq2.symm kto, absurd hq2.symm kti]
        · rw [(T.out l h).2.2.2] at hq2; exact absurd hq2.symm kto
      subst hlf
      have hlev : g.pos l 1 = g.pos e 1 := by linarith
      by_cases hne : (rightOf (eyeView Fr g e)).Nonempty
      swap
      · exact absurd hgap (by unfold gapRight; rw [dite_eq_right hne]; exact lt_irrefl _)
      obtain ⟨r, hr, hre⟩ := Finset.exists_mem_eq_inf' hne (fun q : P × Fin 10 => q.1 1)
      have hgr : gapRight (eyeView Fr g e) (gapD F) = r.1 1 - (eyeView Fr g e).own 1 := by
        unfold gapRight; rw [dite_eq_left hne, hre]
      obtain ⟨hr', hr1⟩ := Finset.mem_filter.1 hr
      obtain ⟨k, k1, -, rfl⟩ := (in_view T.inj).1 hr'
      simp only [ax, own1] at hr1 hgr
      have k2 : k ≠ l := fun h => by rw [h] at hr1; linarith
      refine go _ (by linarith) ?_ fun hx => ?_
      · have : g.pos e 1 - (gapD F - gapRight (eyeView Fr g e) (gapD F)) =
            g.pos k 1 - gapD F := by rw [hgr]; ring
        rw [this]
        unfold goalX
        split_ifs with c1 c2
        · have : p a 1 ≤ g.pos k 1 := by
            rcases T.cls k with h | h | h | h
            · exact absurd h k1
            · exact absurd h k2
            · obtain ⟨-, -, q, q1, -⟩ := T.mate k h; rw [q, q1]
            · rw [(T.out k h).2.2.1]; exact h.le
          linarith
        all_goals
          have hk : p a 1 < p k 1 := by
            rcases T.cls k with h | h | h | h
            · exact absurd h k1
            · exact absurd h k2
            · exact absurd ⟨k, h⟩ c1
            · exact h
          have hk' : k ∈ rightRobots p a := Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩
        · refine (min_le_right _ _).trans ?_
          have := Finset.inf'_le (fun i => p i 1) hk'
          rw [(T.out k hk).2.2.1]; linarith
        · exact absurd ⟨k, hk'⟩ c2
      · -- in the column: nobody is between the ends, since they see each other
        have hno : ¬ ∃ m, PairMate p a b m := by
          rintro ⟨m, hm⟩
          obtain ⟨-, -, q, q1, -, q2, q3⟩ := T.mate m hm
          exact hidden_in_column T.sign (l := m) hlev.symm (by rw [hx, q, q1])
            (by rw [T.e0, q]; exact q2) (by rw [T.f0, q]; exact q3) l2
        refine ⟨fun m hm => absurd ⟨m, hm⟩ hno, fun _ => ?_⟩
        rcases S.ends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [⟨h0, hq2⟩, ⟨hq2, h0⟩]
    · -- alone on its line: align with the other end
      rw [h']
      obtain ⟨q, hq, hq2⟩ := hL
      have hne : ((leftOf (eyeView Fr g e)).filter fun q => q.2 = terminal).Nonempty :=
        ⟨q, Finset.mem_filter.2 ⟨hq, hq2⟩⟩
      obtain ⟨r, hr, hre⟩ := Finset.exists_mem_eq_sup' hne (fun q : P × Fin 10 => q.1 1)
      have hgl : gapLeftTerminal (eyeView Fr g e) = (eyeView Fr g e).own 1 - r.1 1 := by
        unfold gapLeftTerminal; dsimp only; rw [dite_eq_left hne, hre]
      obtain ⟨hr1, hr2⟩ := Finset.mem_filter.1 hr
      obtain ⟨hr1, hr3⟩ := Finset.mem_filter.1 hr1
      obtain ⟨l, l1, -, rfl⟩ := (in_view T.inj).1 hr1
      simp only [ax, own1] at hr2 hr3 hgl
      have hlf : l = f := by
        rcases T.cls l with h | h | h | h
        · exact absurd h l1
        · exact h
        · rcases (T.mate l h).2.2.2.2.1 with h' | h' <;> rw [h'] at hr2
          exacts [absurd hr2.symm kto, absurd hr2.symm kti]
        · rw [(T.out l h).2.2.2] at hr2; exact absurd hr2.symm kto
      subst hlf
      refine go _ (by linarith) (by rw [hgl]; linarith [If.low]) fun hx => ?_
      have hno : ¬ ∃ m, PairMate p a b m := fun hm => by
        obtain ⟨j, j1, j2, j3, -⟩ := T.endNeighbour hx (Or.inl hm)
        exact hal _ ((in_view T.inj).2 ⟨j, j1, j3, rfl⟩) (by simp only [ax, own1]; rw [j2, hx])
      refine ⟨fun m hm => absurd ⟨m, hm⟩ hno, fun _ => ?_⟩
      rcases S.ends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [⟨h0, hr2⟩, ⟨hr2, h0⟩]

end Looking

/-! ## The step -/

section Step

variable {n : ℕ} {F : Multiset P} {p : Config n} {a b e f : Fin n} {d : ℝ} {g g' : GS n (Fin 10)}
  {rule : Rule n}

/-- Under `PairInv` every robot is on its track, and so is its held destination. -/
theorem PairInv.onTrack (h : PairInv F rule p a b g) (i : Fin n) :
    OnTrack p a b i (g.pos i) ∧ OnTrack p a b i (heldDest rule g i) := by
  rcases h.kinds i with ⟨f, d, S⟩ | hm | ho
  · obtain ⟨I, -⟩ := S.endInv h
    have hx : p i 1 = p a 1 := by
      rcases S.ends with ⟨rfl, -⟩ | ⟨rfl, -⟩; exacts [rfl, h.column.symm]
    have no : ∀ x : P, i ≠ a → i ≠ b → x = p i := fun x h1 h2 => by
      rcases S.ends with ⟨h', -⟩ | ⟨h', -⟩; exacts [absurd h' h1, absurd h' h2]
    exact ⟨⟨I.height, by rw [hx]; exact I.high, no _⟩,
      ⟨I.destHeight, by rw [hx]; exact I.destHigh.trans I.high, no _⟩⟩
  · obtain ⟨m1, -, -, m2⟩ := h.mates i hm
    rw [m1, m2]; exact ⟨⟨rfl, le_rfl, fun _ _ => rfl⟩, ⟨rfl, le_rfl, fun _ _ => rfl⟩⟩
  · obtain ⟨m1, -, -, m2⟩ := h.outside i ho
    rw [m1, m2]; exact ⟨⟨rfl, le_rfl, fun _ _ => rfl⟩, ⟨rfl, le_rfl, fun _ _ => rfl⟩⟩

/-- `PairInv` keeps the discs apart. -/
theorem PairInv.fat (h : PairInv F rule p a b g) (hp : FatConfig p) : FatConfig g.pos :=
  fun i j hij => OnTrack.apart hp h.column h.first hij (h.onTrack i).1 (h.onTrack j).1

/-- `Released` is kept when `interior` and `terminal` lights of the first batch are kept. -/
private theorem released_mono (hm : ∀ m, PairMate p a b m → g.lt m = interior → g'.lt m = interior)
    (ha : g.lt a = terminal → g'.lt a = terminal) (hb : g.lt b = terminal → g'.lt b = terminal)
    (h : Released p a b e g) : Released p a b e g' :=
  ⟨fun m h1 h2 => hm m h1 (h.1 m h1 h2), fun h1 => ⟨ha (h.2 h1).1, hb (h.2 h1).2⟩⟩

/-- An end that carries on keeps `PairEnd`. -/
private theorem PairEnd.carry (I : PairEnd F rule p a b e g) (C : Carries rule g g' e)
    (hr : Released p a b e g → Released p a b e g') : PairEnd F rule p a b e g' := by
  obtain ⟨x0, x1, x2⟩ := seg_left C.pos (I.destHeight.trans I.height.symm) I.destHigh
  obtain ⟨y0, y1, y2⟩ := seg_left C.dest (I.destHeight.trans (x0.trans I.height).symm) x1
  have kto : ¬ (terminal : Fin 10) = off := by decide
  have hoff : heldLight rule g e = off → g'.pos e 1 = g.pos e 1 ∧ g.lt e = off := fun h => by
    have := I.offStays h
    refine ⟨by linarith, ?_⟩
    rcases I.held with h' | h'
    · exact h'.symm.trans h
    · exact absurd (h'.symm.trans h) kto
  exact
    { height := x0.trans I.height
      low := I.destLow.trans x1
      high := x2.trans I.high
      light := by
        rcases C.light with h | h
        · rw [h]; exact I.light
        · rw [h]
          rcases I.held with h' | h'
          · rw [h']; exact I.light
          · exact Or.inr h'
      held := by
        rw [C.held]
        rcases C.light with h | h
        · rw [h]; exact I.held
        · exact Or.inl h.symm
      destHeight := y0.trans (x0.trans I.height)
      destLow := I.destLow.trans y1
      destHigh := y2
      offStays := fun h => by
        rw [C.held] at h
        have := I.offStays h
        linarith
      offStart := fun h => by
        rcases C.light with h' | h'
        · have h0 : g.lt e = off := h'.symm.trans h
          rcases C.still with h1 | h1
          · rw [h1]; exact I.offStart h0
          · rw [(hoff (h1.symm.trans h0)).1]; exact I.offStart h0
        · obtain ⟨h1, h2⟩ := hoff (h'.symm.trans h)
          rw [h1]; exact I.offStart h2
      released := fun h => hr (I.released (lt_of_le_of_lt y1 h)) }

/-- An end that takes a *Look* keeps `PairEnd`. -/
private theorem PairEnd.look (I : PairEnd F rule p a b e g) {Fr : Frame}
    (L : Looks rule g g' e Fr)
    (O : EndOut F p a b e g (rule (oview .unlimited (fatSight n) Fr (cur g) e)).1
      (Fr.toGlobal (rule (oview .unlimited (fatSight n) Fr (cur g) e)).2))
    (hr : Released p a b e g → Released p a b e g') : PairEnd F rule p a b e g' := by
  rw [← L.held, ← L.dest] at O
  exact
    { height := by rw [L.pos]; exact I.height
      low := by rw [L.pos]; exact I.low
      high := by rw [L.pos]; exact I.high
      light := by rw [L.light]; exact I.light
      held := by rw [L.light]; exact O.light
      destHeight := O.height.trans I.height
      destLow := O.low
      destHigh := by rw [L.pos]; exact O.high
      offStays := fun h => by rw [L.pos]; exact O.off h
      offStart := fun h => by rw [L.pos]; rw [L.light] at h; exact I.offStart h
      released := fun h => hr (O.released h) }

/-- A light that only becomes `c` or stays, once `c`, is `c` for ever. -/
private theorem light_kept {Fr : Frame} {j : Fin n} {c : Fin 10}
    (h : Carries rule g g' j ∨ Looks rule g g' j Fr)
    (hh : heldLight rule g j = g.lt j ∨ heldLight rule g j = c) (h0 : g.lt j = c) :
    g'.lt j = c := by
  rcases h with C | L
  · rcases C.light with h | h
    · exact h.trans h0
    · exact h.trans (hh.elim (fun h' => h'.trans h0) id)
  · exact L.light.trans h0

/-- **Obligation 8 of the design 6920**: before the end of Phase 1 one event keeps `PairInv` and is
swept collision free; in particular nobody runs `p2` before (`not_lineFiveTwo`). -/
theorem pairStep : SeesSomeLeft → SeesNearRight → PairStep := by
  intro hG hN n p2 s2 F p g fr tr ev S hmir a b t hI hB
  have hg := hI.fat S.fat
  have TA := hI.stand S.fat hg hI.sideA
  have TB := hI.stand S.fat hg hI.sideB
  have hstep : g (t + 1) = fatStep (runRuleTwo p2 s2 F) (g t) (fr t) (tr t) (ev t) := S.run.step t
  have hfresh : Fresh (g (t + 1)) := by rw [hstep]; exact fresh_gstep hI.fresh _ _ _
  have E : ∀ j, Carries (runRuleTwo p2 s2 F) (g t) (g (t + 1)) j ∨
      Looks (runRuleTwo p2 s2 F) (g t) (g (t + 1)) j (fr t j) := fun j => by
    rw [hstep]; exact event_robot hI.fresh _ _ _ j
  have h5 : ∀ j, ¬ lineFiveTwo F (eyeView (fr t j) (g t) j) := fun j =>
    not_lineFiveTwo hN (S.axis t j) hI hB S.fat hg hmir j
  have hr : ∀ e, Released p a b e (g t) → Released p a b e (g (t + 1)) := fun e =>
    released_mono (fun m hm h => light_kept (E m) (hI.mates m hm).2.2.1 h)
      (light_kept (E a) hI.endA.held) (light_kept (E b) hI.endB.held)
  have hend : ∀ {e f d}, EndSide p a b e f d →
      PairEnd F (runRuleTwo p2 s2 F) p a b e (g (t + 1)) := fun {e f d} Se => by
    obtain ⟨I, -⟩ := Se.endInv hI
    rcases E e with C | L
    · exact I.carry C (hr e)
    · exact I.look L (end_look_keeps p2 s2 (S.axis t e) hI S.fat hg Se (h5 e)) (hr e)
  have hI' : PairInv F (runRuleTwo p2 s2 F) p a b (g (t + 1)) :=
    { fresh := hfresh
      column := hI.column
      first := hI.first
      order := hI.order
      between := hI.between
      outside := fun i hi => by
        obtain ⟨o1, o2, o3, o4⟩ := hI.outside i hi
        rcases E i with C | L
        · have e1 := C.pos
          rw [o1, o4, segment_same] at e1
          have e1 : (g (t + 1)).pos i = p i := e1
          have e2 := C.dest
          rw [e1, o4, segment_same] at e2
          exact ⟨e1, C.light.elim (·.trans o2) (·.trans o3), C.held.trans o3, e2⟩
        · obtain ⟨u1, u2⟩ := outside_look hG p2 s2 (S.axis t i) TA hg hi (h5 i)
          exact ⟨L.pos.trans o1, L.light.trans o2, L.held.trans u1, L.dest.trans (u2.trans o1)⟩
      mates := fun m hm => by
        obtain ⟨o1, o2, o3, o4⟩ := hI.mates m hm
        rcases E m with C | L
        · have e1 := C.pos
          rw [o1, o4, segment_same] at e1
          have e1 : (g (t + 1)).pos m = p m := e1
          have e2 := C.dest
          rw [e1, o4, segment_same] at e2
          refine ⟨e1, ?_, ?_, e2⟩
          · rcases C.light with h | h
            · rw [h]; exact o2
            · rw [h]
              rcases o3 with h' | h'
              · rw [h']; exact o2
              · exact Or.inr h'
          · rw [C.held]
            rcases C.light with h | h
            · rw [h]; exact o3
            · exact Or.inl h.symm
        · obtain ⟨u1, u2⟩ := mate_look_keeps p2 s2 (S.axis t m) TA TB hm (h5 m)
          refine ⟨L.pos.trans o1, by rw [L.light]; exact o2, ?_, L.dest.trans (u2.trans o1)⟩
          rw [L.held, L.light]; exact u1
      endA := hend hI.sideA
      endB := hend hI.sideB }
  refine ⟨fun i j hij x hx y hy => ?_, hI'⟩
  exact OnTrack.apart S.fat hI.column hI.first hij
    ((hI.onTrack i).1.segment (hI'.onTrack i).1 hx) ((hI.onTrack j).1.segment (hI'.onTrack j).1 hy)

end Step

end

end MobilityMatters.Survey.PatternFormation.BoseFat.Two
