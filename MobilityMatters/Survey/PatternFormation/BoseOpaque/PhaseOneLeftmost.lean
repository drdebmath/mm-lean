module

public import MobilityMatters.Survey.PatternFormation.BoseOpaque.Protocol

@[expose] public section

/-!
Phase 1 when one robot is strictly leftmost along the axis: it runs becomeLeader ([Bose2021Opaque] §5.1 Alg 2, Thm 3 case of a unique leftmost robot, Lemma 1 p.17).

Subtask of hub task 932 ([Bose2021Opaque] Thm 7, sufficiency).  Status: PROVED
(`phaseOne_uniqueLeftmost`; axioms propext, Classical.choice, Quot.sound).

Proof outline.  While no robot shows the leader colour, the invariant `LeftmostPhase.Good` holds:
the other robots stay where they started with their lights off, because each of them sees a robot
to its left (the nearest robot on the segment towards the leftmost robot `a`) and no candidate
(`view_j`).  Robot `a` keeps its axis coordinate, and every held snapshot has this form.  At a
*Compute*, `a` either lights the leader colour without moving, and is then a strict extreme across
the axis among all robots, not only the ones it sees (`ray`), or it moves away from the mean of the
nearest column by the gap to that column (`view_a`, `arith`).  So the measure `Phi` (the distance
across the axis to that mean) never decreases, and it grows by the gap at every *Compute* of `a`.
Fairness (`activity`) makes it unbounded, and once it exceeds every other robot's distance from
the mean, `a` is a strict extreme and lights the leader colour (`extreme_of_far`).  At that event
the state is `Leader`, and every held *Look* or *Move* is a no-op (`step_leader`).
-/

namespace MobilityMatters.Survey.PatternFormation.BoseOpaque

open MobilityMatters.Common MobilityMatters.Plane
open MobilityMatters.Assemble.Plane MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Assemble.Plane.OpaqueEventAbs




/-! ### Frames that keep the agreed axis -/

/-- A frame whose local axis 1 is the global axis 1. -/
noncomputable def LeftmostPhase.AxF (Fr : Frame) : Prop := Fr.R 0 1 = 0 ∧ Fr.R 1 1 = 1

theorem LeftmostPhase.axF_R10 {Fr : Frame} (h : AxF Fr) : Fr.R 1 0 = 0 := by
  have := congrFun (congrFun Fr.orthogonal 0) 1
  simpa [Matrix.mul_apply, Fin.sum_univ_two, h.1, h.2] using this

theorem LeftmostPhase.axF_sign {Fr : Frame} (h : AxF Fr) : Fr.R 0 0 = 1 ∨ Fr.R 0 0 = -1 := by
  have := congrFun (congrFun Fr.orthogonal 0) 0
  have h2 : Fr.R 0 0 * Fr.R 0 0 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, axF_R10 h] using this
  exact mul_self_eq_one_iff.1 h2

theorem LeftmostPhase.loc0 {Fr : Frame} (h : AxF Fr) (x : P) :
    (Fr.toLocal x) 0 = Fr.scale * (Fr.R 0 0 * (x 0 - Fr.origin 0)) := by
  simp [Frame.toLocal, h.1]

theorem LeftmostPhase.loc1 {Fr : Frame} (h : AxF Fr) (x : P) :
    (Fr.toLocal x) 1 = Fr.scale * (x 1 - Fr.origin 1) := by
  simp [Frame.toLocal, h.2, axF_R10 h]

theorem LeftmostPhase.glob0 {Fr : Frame} (h : AxF Fr) (u : P) :
    (Fr.toGlobal u) 0 = Fr.origin 0 + Fr.scale⁻¹ * (Fr.R 0 0 * u 0) := by
  simp [Frame.toGlobal, axF_R10 h]

theorem LeftmostPhase.glob1 {Fr : Frame} (h : AxF Fr) (u : P) :
    (Fr.toGlobal u) 1 = Fr.origin 1 + Fr.scale⁻¹ * u 1 := by
  simp [Frame.toGlobal, h.1, h.2]

theorem LeftmostPhase.toLocal_inj (Fr : Frame) {x y : P} (h : Fr.toLocal x = Fr.toLocal y) : x = y := by
  rw [← Fr.toGlobal_toLocal x, h, Fr.toGlobal_toLocal]

/-! ### Segments and opaque sight -/

theorem LeftmostPhase.dist_lt_of_openSegment {x y z : P} (hxy : x ≠ y) (hz : z ∈ openSegment ℝ x y) :
    dist x z < dist x y := by
  obtain ⟨α, β, hα, hβ, hab, rfl⟩ := hz
  have hα' : α = 1 - β := by linarith
  subst hα'
  have e : x - ((1 - β) • x + β • y) = β • (x - y) := by module
  rw [dist_eq_norm, dist_eq_norm, e, norm_smul, Real.norm_of_nonneg hβ.le]
  have : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  nlinarith

theorem LeftmostPhase.seg_coord {x y z : P} (hz : z ∈ segment ℝ x y) (hzx : z ≠ x) :
    ∃ β : ℝ, 0 < β ∧ ∀ i : Fin 2, z i = x i + β * (y i - x i) := by
  obtain ⟨α, β, hα, hβ, hab, rfl⟩ := hz
  have hα' : α = 1 - β := by linarith
  subst hα'
  refine ⟨β, lt_of_le_of_ne hβ ?_, fun i => ?_⟩
  · rintro rfl
    apply hzx
    simp
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring

open Classical in
/-- From robot `j`, the robot nearest to `j` on the segment towards `k` is in sight. -/
theorem LeftmostPhase.near_visible {n : ℕ} (c : Config n) (hc : Function.Injective c) (j k : Fin n)
    (hkj : k ≠ j) : ∃ l, l ≠ j ∧ SeesOpaque c j l ∧ c l ∈ segment ℝ (c j) (c k) := by
  set S := Finset.univ.filter (fun l => l ≠ j ∧ c l ∈ segment ℝ (c j) (c k)) with hS
  have hne : S.Nonempty := ⟨k, by simp [S, hkj, right_mem_segment]⟩
  obtain ⟨l, hl, hmin⟩ := S.exists_min_image (fun l => dist (c j) (c l)) hne
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hl
  refine ⟨l, hl.1, ?_, hl.2⟩
  intro l' hl'j hl'l hmem
  have hseg : c l' ∈ segment ℝ (c j) (c k) :=
    (convex_segment _ _).segment_subset (left_mem_segment _ _ _) hl.2
      (openSegment_subset_segment _ _ _ hmem)
  have h1 := hmin l' (by simp [S, hl'j, hseg])
  have h2 := dist_lt_of_openSegment (fun h => hl.1 (hc h).symm) hmem
  linarith

/-- The arithmetic of one BecomeLeader step, read back in global coordinates. -/
theorem LeftmostPhase.arith (σ s G X M O : ℝ) (hσ : σ = 1 ∨ σ = -1) (hs : 0 < s) (hG : 0 < G) :
    |O + s⁻¹ * (σ * (if s * (σ * (X - O)) ≤ s * (σ * (M - O)) then s * (σ * (X - O)) - s * G
      else s * (σ * (X - O)) + s * G)) - M| = |X - M| + G := by
  have hs' : s ≠ 0 := hs.ne'
  rcases hσ with rfl | rfl
  · split_ifs with h
    · have h1 : X ≤ M := by nlinarith
      have e : O + s⁻¹ * (1 * (s * (1 * (X - O)) - s * G)) - M = X - G - M := by
        rw [show (1:ℝ) * (s * (1 * (X - O)) - s * G) = s * (X - O - G) by ring,
          inv_mul_cancel_left₀ hs']
        ring
      rw [e, abs_of_nonpos (show X - G - M ≤ 0 by linarith),
        abs_of_nonpos (show X - M ≤ 0 by linarith)]
      ring
    · have h1 : M < X := by nlinarith
      have e : O + s⁻¹ * (1 * (s * (1 * (X - O)) + s * G)) - M = X + G - M := by
        rw [show (1:ℝ) * (s * (1 * (X - O)) + s * G) = s * (X - O + G) by ring,
          inv_mul_cancel_left₀ hs']
        ring
      rw [e, abs_of_pos (show 0 < X + G - M by linarith),
        abs_of_pos (show 0 < X - M by linarith)]
      ring
  · split_ifs with h
    · have h1 : M ≤ X := by nlinarith
      have e : O + s⁻¹ * (-1 * (s * (-1 * (X - O)) - s * G)) - M = X + G - M := by
        rw [show (-1:ℝ) * (s * (-1 * (X - O)) - s * G) = s * (X - O + G) by ring,
          inv_mul_cancel_left₀ hs']
        ring
      rw [e, abs_of_nonneg (show 0 ≤ X + G - M by linarith),
        abs_of_nonneg (show 0 ≤ X - M by linarith)]
      ring
    · have h1 : X < M := by nlinarith
      have e : O + s⁻¹ * (-1 * (s * (-1 * (X - O)) + s * G)) - M = X - G - M := by
        rw [show (-1:ℝ) * (s * (-1 * (X - O)) + s * G) = s * (X - O - G) by ring,
          inv_mul_cancel_left₀ hs']
        ring
      rw [e, abs_of_neg (show X - G - M < 0 by linarith),
        abs_of_neg (show X - M < 0 by linarith)]
      ring

/-! ### The rule on generic views -/

/-- The view handed to the dispatcher. -/
noncomputable def LeftmostPhase.r0 {m : ℕ} (v : OView m) : OView 0 := ⟨v.own, v.seen, v.ownLight, v.othersLights⟩

theorem LeftmostPhase.runRule_r0 {n : ℕ} (phaseTwo form : PatternRule) (F : Multiset P) (v : OView n) :
    runRule phaseTwo form F v = dispatch phaseTwo form F (r0 v) := rfl

theorem LeftmostPhase.dispatch_eq (phaseTwo form : PatternRule) (F : Multiset P) (hF : 2 < F.card)
    (w : OView 0) (hown : w.ownLight = some off)
    (hoff : ∀ q ∈ (show Finset (P × Fin 6) from w.othersLights), q.2 = off) :
    dispatch phaseTwo form F w = phaseOne w := by
  have hc : ∀ c : Fin 6, c ≠ off → ¬ hasColour w c := by
    rintro c hc ⟨q, hq, hqc⟩
    exact hc (by rw [← hqc]; exact hoff q hq)
  have h1 : ¬ (F.card ≤ 2 ∨ w.ownLight = some done) := by
    rintro (h | h)
    · omega
    · rw [hown] at h
      exact absurd (Option.some_injective _ h) (by decide)
  have h3 : ¬ usePhaseTwo w := by
    rintro (hs | ⟨q, hq, _, _, hq2, _⟩)
    · exact hc symmetry (by decide) hs
    · have := (hoff q hq).symm.trans hq2
      exact absurd this (by decide)
  unfold dispatch
  rw [if_neg h1, if_neg (hc leader (by decide)), if_neg h3]

theorem LeftmostPhase.phaseOne_stay {m : ℕ} (w : OView m) (hown : w.ownLight = some off)
    (hoff : ∀ q ∈ (show Finset (P × Fin 6) from w.othersLights), q.2 = off)
    (q : P × Fin 6) (hq : q ∈ (show Finset (P × Fin 6) from w.othersLights))
    (hqo : q.1 ∈ otherPositions w) (hlt : q.1 1 < w.own 1) :
    phaseOne w = (off, w.own) := by
  have h1 : ¬ ((∀ p ∈ otherPositions w, w.own 1 < p 1) ∧
      ∀ q ∈ (show Finset (P × Fin 6) from w.othersLights), q.2 = off) :=
    fun h => absurd (h.1 q.1 hqo) (not_lt.2 hlt.le)
  have h2 : ¬ leftmostTerminal w := by
    unfold leftmostTerminal
    rintro (⟨hl, -⟩ | ⟨q', hq', -, hc, -⟩)
    · exact Finset.filter_eq_empty_iff.1 hl hq hlt
    · have := hoff q' (Finset.mem_filter.1 hq').1
      rw [this] at hc
      exact absurd hc (by decide)
  unfold phaseOne
  simp only [hown, Option.getD_some, ↓reduceIte]
  rw [if_neg h1, if_neg h2]
  simp [stay, hown]

theorem LeftmostPhase.phaseOne_lead {m : ℕ} (w : OView m) (hown : w.ownLight = some off)
    (hoff : ∀ q ∈ (show Finset (P × Fin 6) from w.othersLights), q.2 = off)
    (hright : ∀ q ∈ otherPositions w, w.own 1 < q 1) :
    phaseOne w = becomeLeader w := by
  unfold phaseOne
  simp only [hown, Option.getD_some, ↓reduceIte]
  rw [if_pos ⟨hright, hoff⟩]

theorem LeftmostPhase.becomeLeader_lead {m : ℕ} (w : OView m)
    (hT : (∀ q ∈ otherPositions w, w.own 0 < q 0) ∨ (∀ q ∈ otherPositions w, q 0 < w.own 0)) :
    becomeLeader w = (leader, w.own) := by
  unfold becomeLeader
  rw [if_pos hT]

theorem LeftmostPhase.becomeLeader_move {m : ℕ} (w : OView m) (S σ X O M G : ℝ)
    (hT : ¬ ((∀ q ∈ otherPositions w, w.own 0 < q 0) ∨ (∀ q ∈ otherPositions w, q 0 < w.own 0)))
    (h0 : w.own 0 = S * (σ * (X - O)))
    (hc : (∑ q ∈ nearestRight w, q 0) / ((nearestRight w).card : ℝ) = S * (σ * (M - O)))
    (hg : rightGap w = S * G) :
    becomeLeader w = (off, !₂[if S * (σ * (X - O)) ≤ S * (σ * (M - O)) then
      S * (σ * (X - O)) - S * G else S * (σ * (X - O)) + S * G, w.own 1]) := by
  unfold becomeLeader
  rw [if_neg hT]
  simp only [h0, hc, hg]

/-! ### The configuration of the leftmost robot -/



/-- The configuration with the leftmost robot `a` moved to `x`. -/
noncomputable def LeftmostPhase.pa {n : ℕ} (p : Config n) (a : Fin n) (x : P) : Config n := Function.update p a x

/-- The snapshot with `a` at `x` and every light off. -/
noncomputable def LeftmostPhase.snap {n : ℕ} (p : Config n) (a : Fin n) (x : P) : OSnap n (Fin 6) := fun j => (pa p a x j, off)

/-- The nearest column to the right of `a` (that of robot `b`). -/
noncomputable def LeftmostPhase.col {n : ℕ} (p : Config n) (a b : Fin n) : Finset (Fin n) := Finset.univ.filter fun j => j ≠ a ∧ p j 1 = p b 1

/-- The gap from `a` to that column. -/
noncomputable def LeftmostPhase.gap {n : ℕ} (p : Config n) (a b : Fin n) : ℝ := p b 1 - p a 1

/-- The mean of the column along coordinate 0. -/
noncomputable def LeftmostPhase.mid {n : ℕ} (p : Config n) (a b : Fin n) : ℝ := (∑ j ∈ col p a b, p j 0) / ((col p a b).card : ℝ)

/-- The distance of `a` from the mean of the column, across the axis. -/
noncomputable def LeftmostPhase.D {n : ℕ} (p : Config n) (a b : Fin n) (x : P) : ℝ := |x 0 - mid p a b|

/-- `a` at `x` is a strict extreme along coordinate 0. -/
noncomputable def LeftmostPhase.Extreme {n : ℕ} (p : Config n) (a : Fin n) (x : P) : Prop := (∀ j, j ≠ a → x 0 < p j 0) ∨ (∀ j, j ≠ a → p j 0 < x 0)

/-- The view of robot `j` in the snapshot `snap x`. -/
noncomputable def LeftmostPhase.V {n : ℕ} (p : Config n) (a : Fin n) (Fr : Frame) (x : P) (j : Fin n) : OView n := oview .unlimited (opaqueSight n) Fr (snap p a x) j

theorem LeftmostPhase.pa_self {n : ℕ} (p : Config n) (a : Fin n) (x : P) : pa p a x a = x := Function.update_self _ _ _

theorem LeftmostPhase.pa_ne {n : ℕ} (p : Config n) (a : Fin n) (x : P) {j : Fin n} (h : j ≠ a) : pa p a x j = p j := Function.update_of_ne h _ _

theorem LeftmostPhase.pa_inj {n : ℕ} (p : Config n) (a : Fin n) (hp : Function.Injective p) (ha : ∀ j, j ≠ a → p a 1 < p j 1) {x : P}
    (hx : x 1 = p a 1) : Function.Injective (pa p a x) := by
  intro j k hjk
  by_contra hne
  by_cases hj : j = a
  · have hk : k ≠ a := fun h => hne (hj.trans h.symm)
    rw [hj, pa_self, pa_ne p a x hk] at hjk
    have := ha k hk
    rw [← hjk] at this
    linarith
  · by_cases hk : k = a
    · rw [hk, pa_self, pa_ne p a x hj] at hjk
      have := ha j hj
      rw [hjk] at this
      linarith
    · rw [pa_ne p a x hj, pa_ne p a x hk] at hjk
      exact hne (hp hjk)

theorem LeftmostPhase.mem_inSight' {n : ℕ} (p : Config n) (a : Fin n) {x : P} {j k : Fin n}
    (hk : k ∈ inSight .unlimited (opaqueSight n) (snap p a x) j) :
    k ≠ j ∧ SeesOpaque (pa p a x) j k := (mem_inSight_unlimited _ j k).1 hk

theorem LeftmostPhase.inSight_of {n : ℕ} (p : Config n) (a : Fin n) {x : P} {j k : Fin n} (hkj : k ≠ j) (hs : SeesOpaque (pa p a x) j k) :
    k ∈ inSight .unlimited (opaqueSight n) (snap p a x) j :=
  (mem_inSight_unlimited _ j k).2 ⟨hkj, hs⟩

theorem LeftmostPhase.oL_off {n : ℕ} (p : Config n) (a : Fin n) (Fr : Frame) (x : P) (j : Fin n) (q : P × Fin 6)
    (hq : q ∈ (V p a Fr x j).othersLights) : q.2 = off := by
  rcases (mem_othersLights _ _ _ _ _ _).1 hq with h | ⟨k, -, h⟩ <;> rw [h] <;> rfl

theorem LeftmostPhase.oL_mem {n : ℕ} (p : Config n) (a : Fin n) (Fr : Frame) (x : P) (j k : Fin n)
    (hk : k ∈ inSight .unlimited (opaqueSight n) (snap p a x) j) :
    (Fr.toLocal (pa p a x k), off) ∈ (V p a Fr x j).othersLights :=
  (mem_othersLights _ _ _ _ _ _).2 (Or.inr ⟨k, hk, rfl⟩)

theorem LeftmostPhase.oP_mem {n : ℕ} (p : Config n) (a : Fin n) (hp : Function.Injective p) (ha : ∀ j, j ≠ a → p a 1 < p j 1) {x : P}
    (hx : x 1 = p a 1) (Fr : Frame) (j k : Fin n)
    (hk : k ∈ inSight .unlimited (opaqueSight n) (snap p a x) j) :
    Fr.toLocal (pa p a x k) ∈ otherPositions (V p a Fr x j) := by
  unfold otherPositions
  rw [Finset.mem_erase]
  refine ⟨fun h => ?_, (mem_seen _ _ _ _ _ _).2 (Or.inr ⟨k, hk, rfl⟩)⟩
  exact (mem_inSight' p a hk).1 (pa_inj p a hp ha hx (toLocal_inj Fr h))

theorem LeftmostPhase.oP_cases {n : ℕ} (p : Config n) (a : Fin n) {x : P} {Fr : Frame} {j : Fin n} {q : P}
    (hq : q ∈ otherPositions (V p a Fr x j)) :
    ∃ k ∈ inSight .unlimited (opaqueSight n) (snap p a x) j, q = Fr.toLocal (pa p a x k) := by
  unfold otherPositions at hq
  rw [Finset.mem_erase] at hq
  rcases (mem_seen _ _ _ _ _ _).1 hq.2 with h | h
  · exact absurd h hq.1
  · exact h

theorem LeftmostPhase.own_V {n : ℕ} (p : Config n) (a : Fin n) (Fr : Frame) (x : P) (j : Fin n) : (V p a Fr x j).own = Fr.toLocal (pa p a x j) :=
  rfl

/-! ### The other robots stay -/

theorem LeftmostPhase.view_j {n : ℕ} (p : Config n) (a : Fin n) (phaseTwo form : PatternRule) (F : Multiset P) (hF : 2 < F.card)
    (hp : Function.Injective p) (ha : ∀ j, j ≠ a → p a 1 < p j 1) {x : P}
    (hx : x 1 = p a 1) {Fr : Frame} (hFr : AxF Fr) {j : Fin n} (hj : j ≠ a) :
    runRule phaseTwo form F (oview .unlimited (opaqueSight n) Fr (snap p a x) j) =
      (off, Fr.toLocal (p j)) := by
  change runRule phaseTwo form F (V p a Fr x j) = _
  have hinj := pa_inj p a hp ha hx
  obtain ⟨l, hlj, hsee, hseg⟩ := near_visible (pa p a x) hinj j a (Ne.symm hj)
  rw [pa_self, pa_ne p a x hj] at hseg
  obtain ⟨β, hβ, hco⟩ := seg_coord hseg
    (fun h => hlj (hinj (h.trans (pa_ne p a x hj).symm)))
  have hlt : pa p a x l 1 < p j 1 := by
    have := mul_neg_of_pos_of_neg hβ (show x 1 - p j 1 < 0 by linarith [ha j hj])
    linarith [hco 1]
  have hk := inSight_of p a hlj hsee
  have hoff : ∀ q ∈ (show Finset (P × Fin 6) from (V p a Fr x j).othersLights), q.2 = off :=
    fun q hq => oL_off p a Fr x j q hq
  have hlt' : (Fr.toLocal (pa p a x l), off).1 1 < (V p a Fr x j).own 1 := by
    rw [own_V, loc1 hFr, loc1 hFr, pa_ne p a x hj]
    exact mul_lt_mul_of_pos_left (by linarith) Fr.scale_pos
  rw [runRule_r0, dispatch_eq phaseTwo form F hF _ rfl hoff,
    phaseOne_stay (r0 (V p a Fr x j)) rfl hoff _ (oL_mem p a Fr x j l hk)
      (oP_mem p a hp ha hx Fr j l hk) hlt']
  show (off, Fr.toLocal (pa p a x j)) = _
  rw [pa_ne p a x hj]

/-! ### The leftmost robot -/

theorem LeftmostPhase.oP_a {n : ℕ} (p : Config n) (a : Fin n) {x : P} {Fr : Frame} {q : P} (hq : q ∈ otherPositions (V p a Fr x a)) :
    ∃ k, k ≠ a ∧ k ∈ inSight .unlimited (opaqueSight n) (snap p a x) a ∧
      q = Fr.toLocal (p k) := by
  obtain ⟨k, hk, rfl⟩ := oP_cases p a hq
  have hka := (mem_inSight' p a hk).1
  exact ⟨k, hka, hk, by rw [pa_ne p a x hka]⟩

theorem LeftmostPhase.oP_a' {n : ℕ} (p : Config n) (a : Fin n) (hp : Function.Injective p) (ha : ∀ j, j ≠ a → p a 1 < p j 1) {x : P}
    (hx : x 1 = p a 1) (Fr : Frame) {k : Fin n}
    (hk : k ∈ inSight .unlimited (opaqueSight n) (snap p a x) a) :
    Fr.toLocal (p k) ∈ otherPositions (V p a Fr x a) := by
  have := oP_mem p a hp ha hx Fr a k hk
  rwa [pa_ne p a x (mem_inSight' p a hk).1] at this

theorem LeftmostPhase.mem_col {n : ℕ} (p : Config n) (a b : Fin n) {k : Fin n} : k ∈ col p a b ↔ k ≠ a ∧ p k 1 = p b 1 := by
  simp [col]

theorem LeftmostPhase.col_vis {n : ℕ} (p : Config n) (a b : Fin n) (ha : ∀ j, j ≠ a → p a 1 < p j 1) (hb : b ≠ a)
    (hbm : ∀ k, k ≠ a → p b 1 ≤ p k 1) {x : P} (hx : x 1 = p a 1) {k : Fin n}
    (hk : k ∈ col p a b) : k ∈ inSight .unlimited (opaqueSight n) (snap p a x) a := by
  rw [mem_col] at hk
  refine inSight_of p a hk.1 ?_
  intro l hla hlk hmem
  rw [pa_self, pa_ne p a x hk.1, pa_ne p a x hla] at hmem
  obtain ⟨α, β, hα, hβ, hab, h⟩ := hmem
  have h1 := congrArg (fun z : P => z 1) h
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1
  have hβ' : β = 1 - α := by linarith
  rw [hβ', hx, hk.2] at h1
  have := mul_pos hα (sub_pos.2 (ha b hb))
  have := hbm l hla
  linarith

theorem LeftmostPhase.ray {n : ℕ} (p : Config n) (a : Fin n) (hp : Function.Injective p) (ha : ∀ j, j ≠ a → p a 1 < p j 1) {x : P}
    (hx : x 1 = p a 1) (τ : ℝ)
    (h : ∀ k ∈ inSight .unlimited (opaqueSight n) (snap p a x) a, 0 < τ * (p k 0 - x 0)) :
    ∀ j, j ≠ a → 0 < τ * (p j 0 - x 0) := by
  intro j hj
  have hinj := pa_inj p a hp ha hx
  obtain ⟨l, hla, hsee, hseg⟩ := near_visible (pa p a x) hinj a j hj
  rw [pa_self, pa_ne p a x hj] at hseg
  have hne : pa p a x l ≠ x := fun e => hla (hinj (e.trans (pa_self p a x).symm))
  obtain ⟨β, hβ, hco⟩ := seg_coord hseg hne
  have hk := h l (inSight_of p a hla hsee)
  have e0 := hco 0
  rw [pa_ne p a x hla] at e0
  have : τ * (p l 0 - x 0) = β * (τ * (p j 0 - x 0)) := by rw [e0]; ring
  by_contra hle
  rw [not_lt] at hle
  nlinarith

theorem LeftmostPhase.extreme_of_signed {n : ℕ} (p : Config n) (a : Fin n) {x : P} (τ : ℝ) (hτ : τ = 1 ∨ τ = -1)
    (h : ∀ j, j ≠ a → 0 < τ * (p j 0 - x 0)) : Extreme p a x := by
  rcases hτ with rfl | rfl
  · exact Or.inl fun j hj => by have := h j hj; linarith
  · exact Or.inr fun j hj => by have := h j hj; linarith

theorem LeftmostPhase.nr_a {n : ℕ} (p : Config n) (a b : Fin n) (hp : Function.Injective p) (ha : ∀ j, j ≠ a → p a 1 < p j 1) (hb : b ≠ a)
    (hbm : ∀ k, k ≠ a → p b 1 ≤ p k 1) {x : P} (hx : x 1 = p a 1) {Fr : Frame}
    (hFr : AxF Fr) :
    nearestRight (V p a Fr x a) = (col p a b).image (fun k => Fr.toLocal (p k)) := by
  have hown : (V p a Fr x a).own = Fr.toLocal x := by rw [own_V, pa_self]
  have hs := Fr.scale_pos
  have hbcol : b ∈ col p a b := (mem_col p a b).2 ⟨hb, rfl⟩
  have hright : ∀ k, k ≠ a → (V p a Fr x a).own 1 < (Fr.toLocal (p k)) 1 := by
    intro k hk
    rw [hown, loc1 hFr, loc1 hFr, hx]
    exact mul_lt_mul_of_pos_left (by linarith [ha k hk]) hs
  ext q
  simp only [nearestRight, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨hq, -⟩, hmin⟩
    obtain ⟨k, hka, hk, rfl⟩ := oP_a p a hq
    have hbv := col_vis p a b ha hb hbm hx hbcol
    have := hmin (Fr.toLocal (p b)) ⟨oP_a' p a hp ha hx Fr hbv, hright b hb⟩
    rw [loc1 hFr, loc1 hFr] at this
    have h1 : p k 1 ≤ p b 1 := by
      have := le_of_mul_le_mul_left this hs
      linarith
    exact ⟨k, (mem_col p a b).2 ⟨hka, le_antisymm h1 (hbm k hka)⟩, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    have hk' := (mem_col p a b).1 hk
    refine ⟨⟨oP_a' p a hp ha hx Fr (col_vis p a b ha hb hbm hx hk), hright k hk'.1⟩, ?_⟩
    rintro q' ⟨hq', -⟩
    obtain ⟨k', hka', -, rfl⟩ := oP_a p a hq'
    rw [loc1 hFr, loc1 hFr, hk'.2]
    exact mul_le_mul_of_nonneg_left (by linarith [hbm k' hka']) hs.le

theorem LeftmostPhase.view_a {n : ℕ} (p : Config n) (a b : Fin n) (phaseTwo form : PatternRule) (F : Multiset P) (hF : 2 < F.card)
    (hp : Function.Injective p) (ha : ∀ j, j ≠ a → p a 1 < p j 1) (hb : b ≠ a)
    (hbm : ∀ k, k ≠ a → p b 1 ≤ p k 1) {x : P} (hx : x 1 = p a 1) {Fr : Frame}
    (hFr : AxF Fr) :
    ((runRule phaseTwo form F (oview .unlimited (opaqueSight n) Fr (snap p a x) a) =
        (leader, Fr.toLocal x) ∧ Extreme p a x) ∨
      ((runRule phaseTwo form F (oview .unlimited (opaqueSight n) Fr (snap p a x) a)).1 = off ∧
        (Fr.toGlobal (runRule phaseTwo form F
          (oview .unlimited (opaqueSight n) Fr (snap p a x) a)).2) 1 = p a 1 ∧
        D p a b (Fr.toGlobal (runRule phaseTwo form F
          (oview .unlimited (opaqueSight n) Fr (snap p a x) a)).2) = D p a b x + gap p a b)) ∧
      (Extreme p a x →
        (runRule phaseTwo form F (oview .unlimited (opaqueSight n) Fr (snap p a x) a)).1 =
          leader) := by
  change ((runRule phaseTwo form F (V p a Fr x a) = (leader, Fr.toLocal x) ∧ Extreme p a x) ∨
    ((runRule phaseTwo form F (V p a Fr x a)).1 = off ∧
      (Fr.toGlobal (runRule phaseTwo form F (V p a Fr x a)).2) 1 = p a 1 ∧
      D p a b (Fr.toGlobal (runRule phaseTwo form F (V p a Fr x a)).2) = D p a b x + gap p a b)) ∧
    (Extreme p a x → (runRule phaseTwo form F (V p a Fr x a)).1 = leader)
  have hs := Fr.scale_pos
  have hσ := axF_sign hFr
  have hgap : 0 < gap p a b := sub_pos.2 (ha b hb)
  have hown : (V p a Fr x a).own = Fr.toLocal x := by rw [own_V, pa_self]
  have hbcol : b ∈ col p a b := (mem_col p a b).2 ⟨hb, rfl⟩
  have hoff : ∀ q ∈ (show Finset (P × Fin 6) from (V p a Fr x a).othersLights), q.2 = off :=
    fun q hq => oL_off p a Fr x a q hq
  have hright : ∀ q ∈ otherPositions (V p a Fr x a), (V p a Fr x a).own 1 < q 1 := by
    intro q hq
    obtain ⟨k, hk, -, rfl⟩ := oP_a p a hq
    rw [hown, loc1 hFr, loc1 hFr, hx]
    exact mul_lt_mul_of_pos_left (by linarith [ha k hk]) hs
  have hrr : runRule phaseTwo form F (V p a Fr x a) = becomeLeader (r0 (V p a Fr x a)) := by
    rw [runRule_r0, dispatch_eq phaseTwo form F hF _ rfl hoff]
    exact phaseOne_lead _ rfl hoff hright
  have hcmp : ∀ k, (Fr.toLocal (p k)) 0 - (V p a Fr x a).own 0 =
      Fr.scale * (Fr.R 0 0 * (p k 0 - x 0)) := by
    intro k; rw [hown, loc0 hFr, loc0 hFr]; ring
  rw [hrr]
  by_cases hT : (∀ q ∈ otherPositions (V p a Fr x a), (V p a Fr x a).own 0 < q 0) ∨
      (∀ q ∈ otherPositions (V p a Fr x a), q 0 < (V p a Fr x a).own 0)
  · rw [becomeLeader_lead (r0 (V p a Fr x a)) hT]
    refine ⟨Or.inl ⟨by rw [← hown]; rfl, ?_⟩, fun _ => rfl⟩
    rcases hT with h | h
    · refine extreme_of_signed p a (Fr.R 0 0) hσ (ray p a hp ha hx _ fun k hk => ?_)
      have h1 := hcmp k
      have h2 := h _ (oP_a' p a hp ha hx Fr hk)
      by_contra hle
      rw [not_lt] at hle
      nlinarith
    · refine extreme_of_signed p a (-Fr.R 0 0) (by rcases hσ with h | h <;> rw [h] <;> norm_num)
        (ray p a hp ha hx _ fun k hk => ?_)
      have h1 := hcmp k
      have h2 := h _ (oP_a' p a hp ha hx Fr hk)
      by_contra hle
      rw [not_lt] at hle
      nlinarith
  · have hNR := nr_a p a b hp ha hb hbm hx hFr
    have hinjL : Function.Injective (fun k => Fr.toLocal (p k)) :=
      fun k₁ k₂ h => hp (toLocal_inj Fr h)
    have hne : (nearestRight (V p a Fr x a)).Nonempty := by
      rw [hNR]; exact ⟨_, Finset.mem_image_of_mem _ hbcol⟩
    have hstep : rightGap (r0 (V p a Fr x a)) = Fr.scale * gap p a b := by
      show rightGap (V p a Fr x a) = _
      unfold rightGap
      simp only []
      rw [dif_pos hne]
      have hinf : (nearestRight (V p a Fr x a)).inf' hne (fun q => q 1) =
          Fr.scale * (p b 1 - Fr.origin 1) := by
        apply le_antisymm
        · have := Finset.inf'_le (fun q : P => q 1)
            (show Fr.toLocal (p b) ∈ nearestRight (V p a Fr x a) by
              rw [hNR]; exact Finset.mem_image_of_mem _ hbcol)
          rwa [loc1 hFr] at this
        · apply Finset.le_inf'
          intro q hq
          rw [hNR] at hq
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hq
          rw [loc1 hFr, ((mem_col p a b).1 hk).2]
      rw [hinf, hown, loc1 hFr, hx, gap]
      ring
    have hNcard : ((col p a b).card : ℝ) ≠ 0 := by
      have := Finset.card_pos.2 ⟨b, hbcol⟩
      positivity
    have hcentre : (∑ q ∈ nearestRight (r0 (V p a Fr x a)), q 0) /
        ((nearestRight (r0 (V p a Fr x a))).card : ℝ) =
        Fr.scale * (Fr.R 0 0 * (mid p a b - Fr.origin 0)) := by
      show (∑ q ∈ nearestRight (V p a Fr x a), q 0) /
        ((nearestRight (V p a Fr x a)).card : ℝ) = _
      rw [hNR, Finset.sum_image (fun k₁ _ k₂ _ h => hinjL h), Finset.card_image_of_injective _ hinjL]
      simp only [loc0 hFr]
      rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul, mid]
      field_simp
    have h0 : (r0 (V p a Fr x a)).own 0 = Fr.scale * (Fr.R 0 0 * (x 0 - Fr.origin 0)) := by
      show (V p a Fr x a).own 0 = _
      rw [hown, loc0 hFr]
    have hT' : ¬ ((∀ q ∈ otherPositions (r0 (V p a Fr x a)), (r0 (V p a Fr x a)).own 0 < q 0) ∨
        (∀ q ∈ otherPositions (r0 (V p a Fr x a)), q 0 < (r0 (V p a Fr x a)).own 0)) := hT
    rw [becomeLeader_move (r0 (V p a Fr x a)) Fr.scale (Fr.R 0 0) (x 0) (Fr.origin 0) (mid p a b)
      (gap p a b) hT' h0 hcentre hstep]
    refine ⟨Or.inr ⟨rfl, ?_, ?_⟩, fun hext => absurd ?_ hT⟩
    · rw [glob1 hFr]
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      show Fr.origin 1 + Fr.scale⁻¹ * (V p a Fr x a).own 1 = _
      rw [hown, loc1 hFr, inv_mul_cancel_left₀ hs.ne', hx]
      ring
    · unfold D
      rw [glob0 hFr]
      simp only [Matrix.cons_val_zero]
      exact arith _ _ _ _ _ _ hσ hs hgap
    · rcases hext with h | h <;> rcases hσ with h1 | h1
      · refine Or.inl fun q hq => ?_
        obtain ⟨k, hk, -, rfl⟩ := oP_a p a hq
        have := hcmp k; rw [h1] at this; have := h k hk; nlinarith
      · refine Or.inr fun q hq => ?_
        obtain ⟨k, hk, -, rfl⟩ := oP_a p a hq
        have := hcmp k; rw [h1] at this; have := h k hk; nlinarith
      · refine Or.inr fun q hq => ?_
        obtain ⟨k, hk, -, rfl⟩ := oP_a p a hq
        have := hcmp k; rw [h1] at this; have := h k hk; nlinarith
      · refine Or.inl fun q hq => ?_
        obtain ⟨k, hk, -, rfl⟩ := oP_a p a hq
        have := hcmp k; rw [h1] at this; have := h k hk; nlinarith

/-! ### The run invariant -/

/-- Before the leader colour appears: the others are fixed and off, `a` stays on its line,
and every held snapshot is of this form. -/
noncomputable def LeftmostPhase.Good {n : ℕ} (p : Config n) (a : Fin n) (g : GS n (Fin 6)) : Prop :=
  (∀ j, j ≠ a → g.pos j = p j) ∧ g.pos a 1 = p a 1 ∧ (∀ j, g.lt j = off) ∧
  (∀ j, j ≠ a → g.ph j = .idle ∨ g.ph j = .moving (p j) ∨
      ∃ Fr τ x, AxF Fr ∧ x 1 = p a 1 ∧ g.ph j = .looked Fr τ (snap p a x)) ∧
  (g.ph a = .idle ∨ (∃ Fr τ, AxF Fr ∧ g.ph a = .looked Fr τ (snap p a (g.pos a))) ∨
      ∃ y, y 1 = p a 1 ∧ g.ph a = .moving y)

/-- The progress measure: the distance of `a` (or of its target) from the column's mean. -/
noncomputable def LeftmostPhase.Phi {n : ℕ} (p : Config n) (a b : Fin n) (g : GS n (Fin 6)) : ℝ :=
  match g.ph a with
  | .moving y => D p a b y
  | _ => D p a b (g.pos a)

theorem LeftmostPhase.Phi_of_moving {n : ℕ} (p : Config n) (a b : Fin n) {g : GS n (Fin 6)} {y : P} (h : g.ph a = .moving y) :
    Phi p a b g = D p a b y := by
  unfold Phi; rw [h]

theorem LeftmostPhase.Phi_of_idle {n : ℕ} (p : Config n) (a b : Fin n) {g : GS n (Fin 6)} (h : g.ph a = .idle) :
    Phi p a b g = D p a b (g.pos a) := by
  unfold Phi; rw [h]

theorem LeftmostPhase.Phi_of_looked {n : ℕ} (p : Config n) (a b : Fin n) {g : GS n (Fin 6)} {Fr : Frame} {τ : ℝ} {cf : OSnap n (Fin 6)}
    (h : g.ph a = .looked Fr τ cf) : Phi p a b g = D p a b (g.pos a) := by
  unfold Phi; rw [h]

theorem LeftmostPhase.Phi_congr {n : ℕ} (p : Config n) (a b : Fin n) {g g' : GS n (Fin 6)} (h1 : g'.ph a = g.ph a) (h2 : g'.pos a = g.pos a) :
    Phi p a b g' = Phi p a b g := by
  unfold Phi; rw [h1, h2]

theorem LeftmostPhase.Phi_nonneg {n : ℕ} (p : Config n) (a b : Fin n) (g : GS n (Fin 6)) : 0 ≤ Phi p a b g := by
  unfold Phi; split <;> exact abs_nonneg _

theorem LeftmostPhase.pos_eq {n : ℕ} (p : Config n) (a : Fin n) {g : GS n (Fin 6)} (hg : Good p a g) : g.pos = pa p a (g.pos a) := by
  funext j
  by_cases hj : j = a
  · rw [hj, pa_self]
  · rw [pa_ne p a _ hj, hg.1 j hj]

theorem LeftmostPhase.cur_eq {n : ℕ} (p : Config n) (a : Fin n) {g : GS n (Fin 6)} (hg : Good p a g) : cur g = snap p a (g.pos a) := by
  funext j
  show (g.pos j, g.lt j) = (pa p a (g.pos a) j, off)
  rw [hg.2.2.1 j, ← pos_eq p a hg]

theorem LeftmostPhase.good_initial {n : ℕ} (p : Config n) (a : Fin n) : Good p a (initial p) :=
  ⟨fun _ _ => rfl, rfl, fun _ => rfl, fun _ _ => Or.inl rfl, Or.inl rfl⟩


theorem LeftmostPhase.step_good {n : ℕ} (p : Config n) (a b : Fin n) (phaseTwo form : PatternRule) (F : Multiset P) (hF : 2 < F.card) (hp : Function.Injective p)
    (ha : ∀ j, j ≠ a → p a 1 < p j 1) (hb : b ≠ a) (hbm : ∀ k, k ≠ a → p b 1 ≤ p k 1)
    {g : GS n (Fin 6)} (hg : Good p a g) {fr : Fin n → Frame} (tr : Fin n → ℝ)
    (hfr : ∀ j, AxF (fr j)) (e : Ev n P)
    (hnl : (gstep .unlimited (opaqueSight n) .rigid (runRule phaseTwo form F) g fr tr e).lt a ≠
      leader) :
    Good p a (gstep .unlimited (opaqueSight n) .rigid (runRule phaseTwo form F) g fr tr e) ∧
      Phi p a b g ≤
        Phi p a b (gstep .unlimited (opaqueSight n) .rigid (runRule phaseTwo form F) g fr tr e) ∧
      ∀ Fr τ cf, e = .compute a → g.ph a = .looked Fr τ cf →
        Phi p a b (gstep .unlimited (opaqueSight n) .rigid (runRule phaseTwo form F) g fr tr e) =
          Phi p a b g + gap p a b := by
  have hG := hg
  obtain ⟨h1, h2, h3, h4, h5⟩ := hg
  have hgap : 0 < gap p a b := sub_pos.2 (ha b hb)
  cases e with
  | idle => exact ⟨hG, le_rfl, fun _ _ _ h => by cases h⟩
  | look i =>
    rcases hph : g.ph i with _ | ⟨Fr, τ, cf⟩ | y
    · have e : gstep .unlimited (opaqueSight n) .rigid (runRule phaseTwo form F) g fr tr (.look i) =
          ⟨g.pos, g.lt, Function.update g.ph i (.looked (fr i) (tr i) (cur g))⟩ := by
        simp only [gstep, hph]
      rw [e]
      have hc := cur_eq p a hG
      refine ⟨⟨h1, h2, h3, fun j hj => ?_, ?_⟩, ?_, fun _ _ _ h => by cases h⟩
      · by_cases hji : j = i
        · rw [hji]; dsimp only; rw [Function.update_self]
          exact Or.inr (Or.inr ⟨fr i, tr i, g.pos a, hfr i, h2, by rw [hc]⟩)
        · show Function.update g.ph i _ j = _ ∨ Function.update g.ph i _ j = _ ∨ _
          simp only [Function.update_of_ne hji]
          exact h4 j hj
      · by_cases hai : a = i
        · show Function.update g.ph i _ a = _ ∨ (∃ Fr τ, _ ∧ Function.update g.ph i _ a = _) ∨ _
          rw [← hai, Function.update_self]
          exact Or.inr (Or.inl ⟨fr a, tr a, hfr a, by rw [hc]⟩)
        · show Function.update g.ph i _ a = _ ∨ (∃ Fr τ, _ ∧ Function.update g.ph i _ a = _) ∨ _
          simp only [Function.update_of_ne hai]
          exact h5
      · by_cases hai : a = i
        · rw [Phi_of_idle p a b (hai ▸ hph : g.ph a = .idle),
            Phi_of_looked p a b (g := ⟨g.pos, g.lt, Function.update g.ph i _⟩)
              (show Function.update g.ph i _ a = _ by rw [← hai, Function.update_self])]
        · exact (Phi_congr p a b (g := g)
            (g' := ⟨g.pos, g.lt, Function.update g.ph i (.looked (fr i) (tr i) (cur g))⟩)
            (Function.update_of_ne hai _ _) rfl).ge
    · have e : gstep .unlimited (opaqueSight n) .rigid (runRule phaseTwo form F) g fr tr (.look i) =
          g := by simp only [gstep, hph]
      rw [e]; exact ⟨hG, le_rfl, fun _ _ _ h => by cases h⟩
    · have e : gstep .unlimited (opaqueSight n) .rigid (runRule phaseTwo form F) g fr tr (.look i) =
          g := by simp only [gstep, hph]
      rw [e]; exact ⟨hG, le_rfl, fun _ _ _ h => by cases h⟩
  | compute i =>
    rcases hph : g.ph i with _ | ⟨Fr, τ, cf⟩ | y
    · have e : gstep .unlimited (opaqueSight n) .rigid (runRule phaseTwo form F) g fr tr
          (.compute i) = g := by simp only [gstep, hph]
      rw [e]
      refine ⟨hG, le_rfl, fun Fr' τ' cf' he hl => ?_⟩
      cases he; rw [hph] at hl; cases hl
    · have e : gstep .unlimited (opaqueSight n) .rigid (runRule phaseTwo form F) g fr tr
          (.compute i) = ⟨g.pos,
            Function.update g.lt i
              (runRule phaseTwo form F (oview .unlimited (opaqueSight n) Fr cf i)).1,
            Function.update g.ph i (.moving (Fr.toGlobal
              (runRule phaseTwo form F (oview .unlimited (opaqueSight n) Fr cf i)).2))⟩ := by
        simp only [gstep, hph]; rfl
      rw [e] at hnl ⊢
      by_cases hia : i = a
      · rw [hia] at hph hnl ⊢
        rcases h5 with h | ⟨Fr', τ', hFr, h⟩ | ⟨y, -, h⟩
        · rw [hph] at h; cases h
        · rw [hph] at h
          obtain ⟨rfl, rfl, rfl⟩ := GPh.looked.inj h
          rcases (view_a p a b phaseTwo form F hF hp ha hb hbm h2 hFr).1 with
            ⟨hl, -⟩ | ⟨hl, hy1, hyD⟩
          · exfalso; apply hnl; show Function.update g.lt a _ a = _
            rw [Function.update_self, hl]
          · refine ⟨⟨h1, h2, fun j => ?_, fun j hj => ?_, ?_⟩, ?_, fun _ _ _ _ _ => ?_⟩
            · show Function.update g.lt a _ j = _
              by_cases hja : j = a
              · rw [hja, Function.update_self, hl]
              · rw [Function.update_of_ne hja]; exact h3 j
            · show Function.update g.ph a _ j = _ ∨ Function.update g.ph a _ j = _ ∨ _
              simp only [Function.update_of_ne hj]
              exact h4 j hj
            · refine Or.inr (Or.inr ⟨_, hy1, ?_⟩)
              show Function.update g.ph a _ a = _
              rw [Function.update_self]
            · rw [Phi_of_looked p a b hph, Phi_of_moving p a b
                (g := ⟨g.pos, _, Function.update g.ph a _⟩)
                (show Function.update g.ph a _ a = _ by rw [Function.update_self]), hyD]
              linarith
            · rw [Phi_of_looked p a b hph, Phi_of_moving p a b
                (g := ⟨g.pos, _, Function.update g.ph a _⟩)
                (show Function.update g.ph a _ a = _ by rw [Function.update_self]), hyD]
        · rw [hph] at h; cases h
      · rcases h4 i hia with h | h | ⟨Fr', τ', x', hFr, hx', h⟩
        · rw [hph] at h; cases h
        · rw [hph] at h; cases h
        · rw [hph] at h
          obtain ⟨rfl, rfl, rfl⟩ := GPh.looked.inj h
          have hv := view_j p a phaseTwo form F hF hp ha hx' hFr hia
          rw [hv]
          have hai : a ≠ i := Ne.symm hia
          refine ⟨⟨h1, h2, fun j => ?_, fun j hj => ?_, ?_⟩, ?_, fun _ _ _ he _ => ?_⟩
          · show Function.update g.lt i _ j = _
            by_cases hji : j = i
            · rw [hji, Function.update_self]
            · rw [Function.update_of_ne hji]; exact h3 j
          · show Function.update g.ph i _ j = _ ∨ Function.update g.ph i _ j = _ ∨ _
            by_cases hji : j = i
            · rw [hji, Function.update_self, Fr.toGlobal_toLocal]
              exact Or.inr (Or.inl rfl)
            · simp only [Function.update_of_ne hji]
              exact h4 j hj
          · show Function.update g.ph i _ a = _ ∨ (∃ Fr τ, _ ∧ Function.update g.ph i _ a = _) ∨ _
            simp only [Function.update_of_ne hai]
            exact h5
          · exact (Phi_congr p a b (g := g)
              (g' := ⟨g.pos, Function.update g.lt i off,
                Function.update g.ph i (.moving (Fr.toGlobal (Fr.toLocal (p i))))⟩)
              (Function.update_of_ne hai _ _) rfl).ge
          · cases he; exact absurd rfl hia
    · have e : gstep .unlimited (opaqueSight n) .rigid (runRule phaseTwo form F) g fr tr
          (.compute i) = g := by simp only [gstep, hph]
      rw [e]
      refine ⟨hG, le_rfl, fun Fr' τ' cf' he hl => ?_⟩
      cases he; rw [hph] at hl; cases hl
  | progress i q =>
    rcases hph : g.ph i with _ | ⟨Fr, τ, cf⟩ | y
    · have e : gstep .unlimited (opaqueSight n) .rigid (runRule phaseTwo form F) g fr tr
          (.progress i q) = g := by simp only [gstep, hph]
      rw [e]; exact ⟨hG, le_rfl, fun _ _ _ h => by cases h⟩
    · have e : gstep .unlimited (opaqueSight n) .rigid (runRule phaseTwo form F) g fr tr
          (.progress i q) = g := by simp only [gstep, hph]
      rw [e]; exact ⟨hG, le_rfl, fun _ _ _ h => by cases h⟩
    · by_cases hq : q ∈ segment ℝ (g.pos i) y
      · have e : gstep .unlimited (opaqueSight n) .rigid (runRule phaseTwo form F) g fr tr
            (.progress i q) = ⟨Function.update g.pos i q, g.lt, g.ph⟩ := by
          simp only [gstep, hph, if_pos hq]
        rw [e]
        by_cases hia : i = a
        · rw [hia] at hph hq ⊢
          have hy1 : y 1 = p a 1 := by
            rcases h5 with h | ⟨_, _, _, h⟩ | ⟨y', hy', h⟩
            · rw [hph] at h; cases h
            · rw [hph] at h; cases h
            · rw [hph] at h; cases h; exact hy'
          have hq1 : q 1 = p a 1 := by
            obtain ⟨α, β, hα, hβ, hab, rfl⟩ := hq
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            rw [h2, hy1]
            linear_combination (p a 1) * hab
          refine ⟨⟨fun j hj => ?_, ?_, h3, h4, Or.inr (Or.inr ⟨y, hy1, hph⟩)⟩, ?_,
            fun _ _ _ h => by cases h⟩
          · show Function.update g.pos a q j = _
            rw [Function.update_of_ne hj]; exact h1 j hj
          · show Function.update g.pos a q a 1 = _
            rw [Function.update_self]; exact hq1
          · rw [Phi_of_moving p a b hph, Phi_of_moving p a b
              (g := ⟨Function.update g.pos a q, g.lt, g.ph⟩) hph]
        · have hy : y = p i := by
            rcases h4 i hia with h | h | ⟨_, _, _, _, _, h⟩
            · rw [hph] at h; cases h
            · rw [hph] at h; cases h; rfl
            · rw [hph] at h; cases h
          rw [hy, h1 i hia, segment_same, Set.mem_singleton_iff] at hq
          have : (⟨Function.update g.pos i q, g.lt, g.ph⟩ : GS n (Fin 6)) = g := by
            rw [hq, ← h1 i hia, Function.update_eq_self]
          rw [this]; exact ⟨hG, le_rfl, fun _ _ _ h => by cases h⟩
      · have e : gstep .unlimited (opaqueSight n) .rigid (runRule phaseTwo form F) g fr tr
            (.progress i q) = g := by simp only [gstep, hph, if_neg hq]
        rw [e]; exact ⟨hG, le_rfl, fun _ _ _ h => by cases h⟩
  | arrive i =>
    rcases hph : g.ph i with _ | ⟨Fr, τ, cf⟩ | y
    · have e : gstep .unlimited (opaqueSight n) .rigid (runRule phaseTwo form F) g fr tr
          (.arrive i) = g := by simp only [gstep, hph]
      rw [e]; exact ⟨hG, le_rfl, fun _ _ _ h => by cases h⟩
    · have e : gstep .unlimited (opaqueSight n) .rigid (runRule phaseTwo form F) g fr tr
          (.arrive i) = g := by simp only [gstep, hph]
      rw [e]; exact ⟨hG, le_rfl, fun _ _ _ h => by cases h⟩
    · have e : gstep .unlimited (opaqueSight n) .rigid (runRule phaseTwo form F) g fr tr
          (.arrive i) = ⟨Function.update g.pos i y, g.lt, Function.update g.ph i .idle⟩ := by
        simp only [gstep, hph]
      rw [e]
      by_cases hia : i = a
      · rw [hia] at hph ⊢
        have hy1 : y 1 = p a 1 := by
          rcases h5 with h | ⟨_, _, _, h⟩ | ⟨y', hy', h⟩
          · rw [hph] at h; cases h
          · rw [hph] at h; cases h
          · rw [hph] at h; cases h; exact hy'
        refine ⟨⟨fun j hj => ?_, ?_, h3, fun j hj => ?_, Or.inl ?_⟩, ?_, fun _ _ _ h => by cases h⟩
        · show Function.update g.pos a y j = _
          rw [Function.update_of_ne hj]; exact h1 j hj
        · show Function.update g.pos a y a 1 = _
          rw [Function.update_self]; exact hy1
        · show Function.update g.ph a _ j = _ ∨ Function.update g.ph a _ j = _ ∨ _
          simp only [Function.update_of_ne hj]
          exact h4 j hj
        · show Function.update g.ph a _ a = _
          rw [Function.update_self]
        · rw [Phi_of_moving p a b hph, Phi_of_idle p a b
            (g := ⟨Function.update g.pos a y, g.lt, Function.update g.ph a .idle⟩)
            (show Function.update g.ph a _ a = _ by rw [Function.update_self])]
          show _ ≤ D p a b (Function.update g.pos a y a)
          rw [Function.update_self]
      · have hy : y = p i := by
          rcases h4 i hia with h | h | ⟨_, _, _, _, _, h⟩
          · rw [hph] at h; cases h
          · rw [hph] at h; cases h; rfl
          · rw [hph] at h; cases h
        have hai : a ≠ i := Ne.symm hia
        refine ⟨⟨fun j hj => ?_, ?_, h3, fun j hj => ?_, ?_⟩, ?_, fun _ _ _ h => by cases h⟩
        · show Function.update g.pos i y j = _
          by_cases hji : j = i
          · rw [hji, Function.update_self, hy]
          · rw [Function.update_of_ne hji]; exact h1 j hj
        · show Function.update g.pos i y a 1 = _
          rw [Function.update_of_ne hai]; exact h2
        · show Function.update g.ph i _ j = _ ∨ Function.update g.ph i _ j = _ ∨ _
          by_cases hji : j = i
          · rw [hji, Function.update_self]; exact Or.inl rfl
          · simp only [Function.update_of_ne hji]
            exact h4 j hj
        · show Function.update g.ph i _ a = _ ∨
            (∃ Fr τ, _ ∧ Function.update g.ph i _ a = .looked Fr τ (snap p a (Function.update g.pos i y a))) ∨ _
          simp only [Function.update_of_ne hai]
          exact h5
        · exact (Phi_congr p a b (g := g)
            (g' := ⟨Function.update g.pos i y, g.lt, Function.update g.ph i .idle⟩)
            (Function.update_of_ne hai _ _) (Function.update_of_ne hai _ _)).ge

theorem LeftmostPhase.step_leader {n : ℕ} (p : Config n) (a b : Fin n) (phaseTwo form : PatternRule) (F : Multiset P) (hF : 2 < F.card) (hp : Function.Injective p)
    (ha : ∀ j, j ≠ a → p a 1 < p j 1) (hb : b ≠ a) (hbm : ∀ k, k ≠ a → p b 1 ≤ p k 1)
    {g : GS n (Fin 6)} (hg : Good p a g) {fr : Fin n → Frame} (tr : Fin n → ℝ) (e : Ev n P)
    (hl : (gstep .unlimited (opaqueSight n) .rigid (runRule phaseTwo form F) g fr tr e).lt a =
      leader) :
    Boundary (runRule phaseTwo form F)
      (gstep .unlimited (opaqueSight n) .rigid (runRule phaseTwo form F) g fr tr e) := by
  have hG := hg
  obtain ⟨h1, h2, h3, h4, h5⟩ := hg
  have hoffa : g.lt a ≠ leader := by rw [h3 a]; decide
  cases e with
  | idle => exact absurd hl hoffa
  | look i =>
    exfalso; apply hoffa
    rw [← hl]; simp only [gstep]; split <;> rfl
  | progress i q =>
    exfalso; apply hoffa
    rw [← hl]; simp only [gstep]; split
    · split_ifs <;> rfl
    · rfl
  | arrive i =>
    exfalso; apply hoffa
    rw [← hl]; simp only [gstep]; split <;> rfl
  | compute i =>
    rcases hph : g.ph i with _ | ⟨Fr, τ, cf⟩ | y
    · exfalso; apply hoffa; rw [← hl]; simp only [gstep, hph]
    · have e : gstep .unlimited (opaqueSight n) .rigid (runRule phaseTwo form F) g fr tr
          (.compute i) = ⟨g.pos,
            Function.update g.lt i
              (runRule phaseTwo form F (oview .unlimited (opaqueSight n) Fr cf i)).1,
            Function.update g.ph i (.moving (Fr.toGlobal
              (runRule phaseTwo form F (oview .unlimited (opaqueSight n) Fr cf i)).2))⟩ := by
        simp only [gstep, hph]; rfl
      rw [e] at hl ⊢
      by_cases hia : i = a
      · rw [hia] at hph hl ⊢
        rcases h5 with h | ⟨Fr', τ', hFr, h⟩ | ⟨y, -, h⟩
        · rw [hph] at h; cases h
        · rw [hph] at h
          obtain ⟨rfl, rfl, rfl⟩ := GPh.looked.inj h
          rcases (view_a p a b phaseTwo form F hF hp ha hb hbm h2 hFr).1 with
            ⟨hout, hext⟩ | ⟨hout, -, -⟩
          · rw [hout, Fr.toGlobal_toLocal]
            have hinj := pa_inj p a hp ha h2
            refine ⟨Or.inl ⟨?_, a, ?_, fun j hj => ⟨?_, ?_⟩, ?_⟩, fun j => ?_⟩
            · show Function.Injective g.pos
              rw [pos_eq p a hG]; exact hinj
            · show Function.update g.lt a _ a = _
              rw [Function.update_self]
            · show g.pos a 1 < g.pos j 1
              rw [h1 j hj, h2]; exact ha j hj
            · show Function.update g.lt a _ j = _
              rw [Function.update_of_ne hj]; exact h3 j
            · show (∀ j, j ≠ a → g.pos a 0 < g.pos j 0) ∨ (∀ j, j ≠ a → g.pos j 0 < g.pos a 0)
              rcases hext with h | h
              · exact Or.inl fun j hj => by rw [h1 j hj]; exact h j hj
              · exact Or.inr fun j hj => by rw [h1 j hj]; exact h j hj
            · by_cases hja : j = a
              · rw [hja]
                show match Function.update g.ph a (GPh.moving (g.pos a)) a with
                  | .idle => True
                  | .moving target => target = g.pos a
                  | .looked fr _ cf =>
                    (runRule phaseTwo form F (oview .unlimited (opaqueSight n) fr cf a)).1 =
                        Function.update g.lt a leader a ∧
                      fr.toGlobal (runRule phaseTwo form F
                        (oview .unlimited (opaqueSight n) fr cf a)).2 = g.pos a
                rw [Function.update_self]
              · show match Function.update g.ph a (GPh.moving (g.pos a)) j with
                  | .idle => True
                  | .moving target => target = g.pos j
                  | .looked fr _ cf =>
                    (runRule phaseTwo form F (oview .unlimited (opaqueSight n) fr cf j)).1 =
                        Function.update g.lt a leader j ∧
                      fr.toGlobal (runRule phaseTwo form F
                        (oview .unlimited (opaqueSight n) fr cf j)).2 = g.pos j
                rw [Function.update_of_ne hja]
                rcases h4 j hja with h | h | ⟨Fr', τ', x', hFr', hx', h⟩
                · rw [h]; trivial
                · rw [h]; exact (h1 j hja).symm
                · rw [h]
                  simp only []
                  rw [view_j p a phaseTwo form F hF hp ha hx' hFr' hja,
                    Function.update_of_ne hja, h3 j, Fr'.toGlobal_toLocal, h1 j hja]
                  exact ⟨rfl, rfl⟩
          · exfalso; dsimp only at hl; rw [Function.update_self, hout] at hl
            exact absurd hl (by decide)
        · rw [hph] at h; cases h
      · exfalso; apply hoffa; rw [← hl]; exact (Function.update_of_ne (Ne.symm hia) _ _).symm
    · exfalso; apply hoffa; rw [← hl]; simp only [gstep, hph]

theorem LeftmostPhase.extreme_of_far {n : ℕ} (p : Config n) (a b : Fin n) {x : P} (h : ∑ j, |p j 0 - mid p a b| < D p a b x) : Extreme p a x := by
  have hj : ∀ j, |p j 0 - mid p a b| ≤ ∑ j, |p j 0 - mid p a b| := fun j =>
    Finset.single_le_sum (f := fun j => |p j 0 - mid p a b|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ j)
  unfold D at h
  by_cases hx : mid p a b ≤ x 0
  · rw [abs_of_nonneg (by linarith)] at h
    exact Or.inr fun j _ => by
      have := hj j; have := le_abs_self (p j 0 - mid p a b); linarith
  · rw [abs_of_neg (by linarith)] at h
    exact Or.inl fun j _ => by
      have := hj j; have := neg_abs_le (p j 0 - mid p a b); linarith




theorem phaseOne_uniqueLeftmost {n : ℕ} (phaseTwo form : PatternRule) (F : Multiset P)
    (hF : 2 < F.card) (hn : F.card = n) (p : Config n) (hp : Function.Injective p)
    (hmir : ¬ MirrorPaired p) (hcase : UniqueLeftmost p)
    (g : ℕ → GS n (Fin 6)) (fr : ℕ → Fin n → Frame) (tr : ℕ → Fin n → ℝ) (ev : ℕ → Ev n P)
    (hrun : OpaqueRun (runRule phaseTwo form F) g fr tr ev) (hax : OneAxis fr)
    (h0 : g 0 = initial p) :
    ∃ t, Boundary (runRule phaseTwo form F) (g t) := by
  open LeftmostPhase in (
    obtain ⟨a, ha⟩ := hcase
    have hne : (Finset.univ.erase a).Nonempty := by
      apply Finset.card_pos.1
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨b, hbmem, hbmin⟩ := (Finset.univ.erase a).exists_min_image (fun k => p k 1) hne
    have hb : b ≠ a := Finset.ne_of_mem_erase hbmem
    have hbm : ∀ k, k ≠ a → p b 1 ≤ p k 1 := fun k hk =>
      hbmin k (Finset.mem_erase.2 ⟨hk, Finset.mem_univ _⟩)
    have hax' : ∀ t j, AxF (fr t j) := fun t j => hax t j
    have hgap : 0 < gap p a b := sub_pos.2 (ha b hb)
    by_contra hB'
    have hB : ∀ t, ¬ Boundary (runRule phaseTwo form F) (g t) := fun t ht => hB' ⟨t, ht⟩
    have hnl : ∀ t, Good p a (g t) → (g (t + 1)).lt a ≠ leader := by
      intro t ht hl
      apply hB (t + 1)
      rw [hrun.step t] at hl ⊢
      exact step_leader p a b phaseTwo form F hF hp ha hb hbm ht (tr t) (ev t) hl
    have hG : ∀ t, Good p a (g t) := by
      intro t
      induction t with
      | zero => rw [h0]; exact good_initial p a
      | succ t ih =>
        have := hnl t ih
        rw [hrun.step t] at this ⊢
        exact (step_good p a b phaseTwo form F hF hp ha hb hbm ih (tr t) (hax' t) (ev t) this).1
    have hS : ∀ t, Phi p a b (g t) ≤ Phi p a b (g (t + 1)) ∧
        ∀ Fr τ cf, ev t = .compute a → (g t).ph a = .looked Fr τ cf →
          Phi p a b (g (t + 1)) = Phi p a b (g t) + gap p a b := by
      intro t
      have := hnl t (hG t)
      rw [hrun.step t] at this ⊢
      exact (step_good p a b phaseTwo form F hF hp ha hb hbm (hG t) (tr t) (hax' t) (ev t) this).2
    have hmono : ∀ t s, Phi p a b (g t) ≤ Phi p a b (g (t + s)) := by
      intro t s
      induction s with
      | zero => exact le_rfl
      | succ s ih => exact le_trans ih (hS (t + s)).1
    have hmono' : ∀ t t', t ≤ t' → Phi p a b (g t) ≤ Phi p a b (g t') := by
      intro t t' h
      obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le h
      exact hmono t s
    have hjump : ∀ T, ∃ t, Phi p a b (g T) + gap p a b ≤ Phi p a b (g t) := by
      intro T
      obtain ⟨l, c, hTl, hlc, hph, hev⟩ := activity hrun a T
      refine ⟨c + 1, ?_⟩
      rw [(hS c).2 _ _ _ hev hph]
      linarith [hmono' T c (by omega)]
    have hunb : ∀ K : ℕ, ∃ t, Phi p a b (g 0) + K * gap p a b ≤ Phi p a b (g t) := by
      intro K
      induction K with
      | zero => exact ⟨0, by simp⟩
      | succ K ih =>
        obtain ⟨t, ht⟩ := ih
        obtain ⟨t', ht'⟩ := hjump t
        exact ⟨t', by push_cast; linarith⟩
    obtain ⟨K, hK⟩ := exists_nat_gt ((∑ j, |p j 0 - mid p a b|) / gap p a b)
    have hKg : (∑ j, |p j 0 - mid p a b|) < K * gap p a b := by
      rwa [div_lt_iff₀ hgap] at hK
    obtain ⟨t, ht⟩ := hunb K
    have h00 := Phi_nonneg p a b (g 0)
    obtain ⟨l, c, htl, hlc, hph, hev⟩ := activity hrun a t
    have hfar : (∑ j, |p j 0 - mid p a b|) < D p a b ((g c).pos a) := by
      rw [← Phi_of_looked p a b hph]
      linarith [hmono' t c (by omega)]
    have hext := extreme_of_far p a b hfar
    have hlead : (g (c + 1)).lt a = leader := by
      rw [light_after hrun hph hev]
      obtain ⟨-, -, -, -, h5⟩ := hG c
      rcases h5 with h | ⟨Fr', τ', hFr, h⟩ | ⟨y, -, h⟩
      · rw [hph] at h; cases h
      · rw [hph] at h
        obtain ⟨h1, -, h3⟩ := GPh.looked.inj h
        rw [h1, h3]
        exact (view_a p a b phaseTwo form F hF hp ha hb hbm (hG c).2.1 hFr).2 hext
      · rw [hph] at h; cases h
    exact hnl c (hG c) hlead)

end MobilityMatters.Survey.PatternFormation.BoseOpaque
