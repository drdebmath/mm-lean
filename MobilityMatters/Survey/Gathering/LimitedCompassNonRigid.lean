module

public import MobilityMatters.Survey.Gathering.LimitedCompassConnectivity
public import MobilityMatters.Survey.Gathering.Shared.DupHzCases
public import MobilityMatters.Survey.Gathering.LimitedCompassRule
public import MobilityMatters.Survey.Gathering.LimitedCompassVertical
public import MobilityMatters.Survey.Gathering.Models.Assumptions.LimitedCompass

@[expose] public section

/-!
# Gathering, variant `limited_compass`, with non-rigid moves of any minimum distance `δ > 0`

Hub task #7303.  Source: P. Flocchini, G. Prencipe, N. Santoro, P. Widmayer, *Gathering of
asynchronous robots with limited visibility*, TCS 337 (2005) 147–168 ([Flocchini2005Limited]).
The rows proved in `Rows/LimitedCompassRemaining.lean` (#914) are over `.nonRigid 1`, i.e. `δ = V`:
every move of the algorithm has length at most `V`, so no move is ever stopped.  The paper allows
any `δ > 0`.

**The model** `model_limited_compass_nonrigid`.  An instance is a pair `(δ, w)`: a minimum distance
`δ > 0` and an instance `w` of the variant.  Its runs are the event runs of the accepted plane engine
for `axes_nonrigid δ`, which is `axes_limited_compass` with only the movement changed, to
`.nonRigid δ`.  An algorithm is **one** program, and its view does not contain `δ`.  So a claim
reads: *there is a program such that for every `δ > 0`, every team and every connected start, …*.

| Assumption | Source | Lean |
| --- | --- | --- |
| a move ends at the destination if it is closer than `δ`, and otherwise after at least `δ` | Assumption A1 p. 152 (`δ = min_r δ_r`); §2.2 p. 151 | `axes_nonrigid`, `MinMove`, `stopPoint_nonRigid` |
| ASYNC, stale snapshots, robots seen while moving, every cycle ends | §2.1 p. 150, Assumption A2 p. 152 | event runs, as in `axes_limited_compass` |
| oblivious, anonymous, no multiplicity detection | §2.1 p. 150, Look p. 151 | as in `axes_limited_compass` |
| visibility radius `V` (here `V = 1`), directions of both axes common | §2.1 p. 150 | as in `axes_limited_compass` |
| the distance graph of the start is connected | Theorem 4.2 p. 166, Lemma 4.7 | as in `axes_limited_compass` |

**The program** is the paper's (§3 pp. 154–156), unchanged: `LimitedCompassProgram.flDest`.

**The proof** is the paper's, on a run read as positions and planned end points (`Trace`).
* `protected_stop`: a move stopped short keeps the pair invariant `CompassProtected` of #914
  (convexity of the disk, and the shape of a diagonal move), hence `visibility_connected`.
* `stop_x_cases`: a move stopped short has length at least `δ`; as a diagonal move falls by at most
  its horizontal gain, it is vertical or gains at least `δ / 2` to the right.  So the abscissae
  become constant (`horizontal_stabilizes`).
* `plan_step`: then a move stopped short falls by at least `δ`, and the ordinates become constant
  (`vertical_stabilizes`).  A stationary connected configuration is one point.

| Source | Lean declaration | Status |
| --- | --- | --- |
| [Flocchini2005Limited] model §2 pp. 150–152 | `model_limited_compass_nonrigid`, `model_limited_compass_nonrigid_assumptions` | DEFINED, PROVED |
| [Flocchini2005Limited] Theorem 4.1 pp. 159–164 | `visibility_connected` | PROVED (every `δ > 0`) |
| [Flocchini2005Limited] Lemma 4.14 pp. 165–166 | `horizontal_stabilizes` | PROVED (every `δ > 0`) |
| [Flocchini2005Limited] Theorem 4.2 p. 166 | `fl_solves` | PROVED (every `δ > 0`) |
| row `obligation_Flocchini2005Limited_limited_compass_0`, over this model | `obligation_Flocchini2005Limited_limited_compass_0_nonrigid` | PROVED |
| row `obligation_optimal_colours_limited_compass`, over this model | `obligation_optimal_colours_limited_compass_nonrigid` | PROVED (the lower half `0 ≤ colours` is trivial) |
| sanity: some program fails, for every `δ` | `stay_fails` | PROVED |
| sanity: a move longer than `δ` can be stopped at distance `δ` | `move_can_stop_short` | PROVED |

**Limits.**  `V` is the common unit of the frames, as in `axes_limited_compass` (the program reads
`V`, p. 156).  The time is finite; the paper gives no bound.  The rows as generated are stated for
`model_limited_compass`; this file proves the same row statements at `model_limited_compass_nonrigid`.
-/

namespace MobilityMatters.Survey.Gathering.LimitedCompassNonRigid

open Classical MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Formalization
open MobilityMatters.Plane MobilityMatters.Survey.Gathering.Models
open MobilityMatters.Survey.Gathering.LimitedCompassProgram
open MobilityMatters.Survey.Gathering.LimitedCompassRun (CompassMotion CompassProtected
  CompassRetainsOrder compass_segment_dist_le compass_motion_dest compass_pair_order_look
  compass_dest_east_order compass_dest_south_order compass_dest_blocked compass_dest_dist_below
  compass_dest_dist_coincident compass_dest_dist_right compass_pending_diagonal_at_coincidence
  compass_protected_look compass_protected_symm compass_protected_progress compass_motion_segment
  compass_pair_order_progress compass_protected_paths_step lcc_dist_sq lcc_le_of_coord
  vc_point_eq vc_segment_ge vc_segment_le vc_flDest_y_le vc_flDest_vertical vc_flDest_moves)

/-! ## The model -/

/-- A minimum distance of a move: any positive real. -/
abbrev MinMove := { δ : ℝ // 0 < δ }

/-- The axes of the variant `limited_compass` with minimum distance `δ`; every other axis is the one
of `axes_limited_compass`. -/
def axes_nonrigid (δ : ℝ) : PlaneAxes :=
  { axes_limited_compass with movement := .nonRigid δ }

/-- The meanings of the assumptions, with minimum distance `δ`. -/
noncomputable def parts_nonrigid (δ : ℝ) : Compose.Parts :=
  { parts_limited_compass with
    movement := Assemble.Plane.Assumptions.Model.Movement.NonRigid.meaning δ }

/-- The readings with minimum distance `δ`. -/
noncomputable def readingsAt (δ : ℝ) : Compose.Readings (axes_nonrigid δ) :=
  (parts_nonrigid δ).readings (axes_nonrigid δ) goal_limited_compass

/-- The model with one fixed minimum distance `δ`, program per team. -/
noncomputable def modelAt (δ : ℝ) : Model :=
  Compose.modelOf (axes_nonrigid δ) goal_limited_compass (readingsAt δ)

/-- The same program run with minimum distance `δ`.  All fields are copied: the program is not told
`δ`. -/
def progAt (u : PlaneUniformProgram axes_limited_compass) (δ : ℝ) :
    PlaneUniformProgram (axes_nonrigid δ) where
  c := u.c
  init := u.init
  initLight := u.initLight
  compute := u.compute
  keep := u.keep
  halt := u.halt

/-- One program, admitted for every minimum distance. -/
abbrev Programs :=
  { u : PlaneUniformProgram axes_limited_compass //
    ∀ δ : MinMove, ∀ k, TeamOk goal_limited_compass.team k →
      (readingsAt δ.1).admissible k (PlaneUniformProgram.run (progAt u δ.1) k) }

/-- An instance: a minimum distance and an instance of the variant. -/
abbrev Worlds := Σ δ : MinMove, (modelAt δ.1).World

/-- The program run by the team of the instance. -/
noncomputable def runAt (p : Programs) (w : Worlds) : (modelAt w.1.1).Algo :=
  ⟨w.2.1.1, PlaneUniformProgram.run (progAt p.1 w.1.1) w.2.1.1, p.2 w.1 w.2.1.1 w.2.2.1⟩

/-- **The model of [Flocchini2005Limited] §2**: `limited_compass` with any minimum distance `δ > 0`,
fixed for the run and unknown to the robots. -/
noncomputable def model_limited_compass_nonrigid : Model where
  assumptions := model_limited_compass.assumptions
  World := Worlds
  Algo := Programs
  goal p w := (modelAt w.1.1).goal (runAt p w) w.2
  Solves p w := (modelAt w.1.1).Solves (runAt p w) w.2
  team w := (modelAt w.1.1).team w.2
  size w := (modelAt w.1.1).size w.2
  edges w := (modelAt w.1.1).edges w.2
  degree w := (modelAt w.1.1).degree w.2
  -- the program has no team of its own; the team of a run is `teamAt`
  agents _ := 0
  colours p := parts_limited_compass.memory.colours p.1.c
  bits p w := (modelAt w.1.1).bits (runAt p w) w.2
  time p w := (modelAt w.1.1).time (runAt p w) w.2
  admits p w := (modelAt w.1.1).admits (runAt p w) w.2
  timeBounded p w := (modelAt w.1.1).timeBounded (runAt p w) w.2
  teamAt p w := (modelAt w.1.1).agents (runAt p w)
  coloursAt p w := (modelAt w.1.1).colours (runAt p w)

/-- The assumptions of the model are the ones the survey records for the variant. -/
theorem model_limited_compass_nonrigid_assumptions :
    model_limited_compass_nonrigid.assumptions = Claims.gathering.assumptions_limited_compass :=
  model_limited_compass_assumptions

/-- Every program is admitted for every minimum distance. -/
noncomputable def ofProgram (u : PlaneUniformProgram axes_limited_compass) :
    model_limited_compass_nonrigid.Algo :=
  ⟨u, fun δ => Compose.Parts.uniform_admissible (parts_nonrigid δ.1) (axes_nonrigid δ.1)
    goal_limited_compass rfl (progAt u δ.1)⟩

/-- **The algorithm of [Flocchini2005Limited]** §3 as an algorithm of the model. -/
noncomputable def flNonRigid : model_limited_compass_nonrigid.Algo := ofProgram flProg

/-! ## Moves stopped short -/

/-- A move longer than `δ` can be stopped at distance `δ` from its start. -/
theorem move_can_stop_short {p D : P} {δ : ℝ} (hδ : 0 < δ) (h : δ < dist p D) :
    dist p (stopPoint p D 0 δ) = δ ∧ stopPoint p D 0 δ ≠ D := by
  have hd : dist p (stopPoint p D 0 δ) = δ := by
    have hpos : 0 < dist p D := hδ.trans h
    have h2 : ¬ ((0 : ℝ) ≤ 0 ∧ δ ≤ 0 * dist p D) := by
      rw [zero_mul]; exact fun h' => absurd h'.2 (not_le.mpr hδ)
    have hs : stopPoint p D 0 δ = p + (δ / dist p D) • (D - p) := by
      unfold stopPoint
      rw [dite_eq_right (by norm_num), dite_eq_right h2, dite_eq_left ⟨hδ, h.le⟩]
    rw [hs, dist_eq_norm, show p - (p + (δ / dist p D) • (D - p)) = -((δ / dist p D) • (D - p)) by
      abel, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hδ hpos),
      ← dist_eq_norm, dist_comm D p]
    exact div_mul_cancel₀ _ hpos.ne'
  exact ⟨hd, fun he => absurd (he ▸ hd) h.ne'⟩

/-- A move to the own position stays there. -/
theorem stop_self (p : P) (τ δ : ℝ) : stopPoint p p τ δ = p := by
  have h := stopPoint_mem_segment p p τ δ
  rw [segment_same] at h
  exact Set.mem_singleton_iff.mp h

/-- A nonzero move, stopped or not, covers a positive fraction of its segment. -/
theorem stop_param {δ : ℝ} (hδ : 0 < δ) {p D x : P} (h : NonRigidMove δ p D x) (hD : D ≠ p) :
    ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ ∀ c : Fin 2, x c - p c = s * (D c - p c) := by
  obtain ⟨hseg, hfar⟩ := h
  have hne : x ≠ p := by
    rcases hfar with h | hfar
    · rw [h]; exact hD
    · intro h
      rw [h, dist_self] at hfar
      linarith
  obtain ⟨u, s, hu, hs, hus, hx⟩ := hseg
  have hc (c : Fin 2) : x c - p c = s * (D c - p c) := by
    have h1 : (u • p + s • D) c = u * p c + s * D c := by simp
    rw [← hx, h1, show u = 1 - s by linarith]; ring
  refine ⟨s, lt_of_le_of_ne hs ?_, by linarith, hc⟩
  intro h0
  have h0' := hc 0
  have h1' := hc 1
  rw [← h0, zero_mul] at h0' h1'
  exact hne (vc_point_eq (by linarith) (by linarith))

/-- The coordinates of a stopped move against those of its destination. -/
private theorem stop_signs {δ : ℝ} (hδ : 0 < δ) {p d x : P} (hm0 : p 0 ≤ d 0) (hm1 : d 1 ≤ p 1)
    (hx : NonRigidMove δ p d x) (hd : d ≠ p) :
    ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ x 0 - p 0 = s * (d 0 - p 0) ∧ p 1 - x 1 = s * (p 1 - d 1) ∧
      p 0 ≤ x 0 ∧ x 0 ≤ d 0 ∧ x 1 ≤ p 1 ∧ d 1 ≤ x 1 ∧
      (p 0 < x 0 ↔ p 0 < d 0) ∧ (x 1 < p 1 ↔ d 1 < p 1) := by
  obtain ⟨s, hs0, hs1, hc⟩ := stop_param hδ hx hd
  have e0 := hc 0
  have e1 : p 1 - x 1 = s * (p 1 - d 1) := by linear_combination -(hc 1)
  have hu : 0 ≤ d 0 - p 0 := sub_nonneg.mpr hm0
  have hv : 0 ≤ p 1 - d 1 := sub_nonneg.mpr hm1
  have k0 : 0 ≤ s * (d 0 - p 0) := mul_nonneg hs0.le hu
  have k1 : 0 ≤ s * (p 1 - d 1) := mul_nonneg hs0.le hv
  have l0 : s * (d 0 - p 0) ≤ d 0 - p 0 := mul_le_of_le_one_left hu hs1
  have l1 : s * (p 1 - d 1) ≤ p 1 - d 1 := mul_le_of_le_one_left hv hs1
  refine ⟨s, hs0, hs1, e0, e1, by linarith, by linarith, by linarith, by linarith,
    ⟨fun h => by linarith, fun h => ?_⟩, ⟨fun h => by linarith, fun h => ?_⟩⟩
  · have := mul_pos hs0 (sub_pos.mpr h)
    linarith
  · have := mul_pos hs0 (sub_pos.mpr h)
    linarith

/-- A stopped move has the shape of a move of the algorithm. -/
theorem motion_stop {δ : ℝ} (hδ : 0 < δ) {p d x : P} (hm : CompassMotion p d)
    (hx : NonRigidMove δ p d x) : CompassMotion p x := by
  by_cases hd : d = p
  · have h := hx.1
    rw [hd, segment_same] at h
    rw [Set.mem_singleton_iff.mp h]
    rwa [hd] at hm
  obtain ⟨hm0, hm1, hmd, hdiag⟩ := hm
  obtain ⟨s, hs0, hs1, e0, e1, a0, b0, a1, b1, g0, g1⟩ := stop_signs hδ hm0 hm1 hx hd
  refine ⟨a0, a1, ?_, ?_⟩
  · rw [dist_comm]
    exact compass_segment_dist_le hx.1 (by simp) (by rw [dist_comm]; exact hmd)
  · intro h0 h1
    obtain ⟨q1, q2⟩ := hdiag (g0.mp h0) (g1.mp h1)
    have hv : 0 ≤ p 1 - d 1 := sub_nonneg.mpr hm1
    rw [e0, e1]
    refine ⟨?_, mul_le_mul_of_nonneg_left q2 hs0.le⟩
    have k1 := mul_le_mul_of_nonneg_left q1 (sq_nonneg s)
    have k2 : s ^ 2 * (2 * (p 1 - d 1)) ≤ s * (2 * (p 1 - d 1)) :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
    nlinarith

/-- **A move stopped short keeps the pair invariant** (Lemmas 4.8–4.12, for every `δ > 0`). -/
theorem protected_stop {δ : ℝ} (hδ : 0 < δ) {p d q b x : P} (h : CompassProtected p d q b)
    (hx : NonRigidMove δ p d x) : CompassProtected p x q b := by
  by_cases hd : d = p
  · have h' := hx.1
    rw [hd, segment_same] at h'
    rw [Set.mem_singleton_iff.mp h']
    rwa [hd] at h
  obtain ⟨hm, hq, ⟨hoE, hoS⟩, ⟨hoE', hoS'⟩, dpq, dpb, ddq, ddb⟩ := h
  have hmx := motion_stop hδ hm hx
  obtain ⟨hm0, hm1, -, -⟩ := hm
  obtain ⟨s, hs0, hs1, e0, e1, a0, b0, a1, b1, g0, g1⟩ := stop_signs hδ hm0 hm1 hx hd
  have eq0 : p 0 = x 0 → p 0 = d 0 := fun h => by
    have h' : s * (d 0 - p 0) = 0 := by linarith
    rcases mul_eq_zero.mp h' with h' | h' <;> linarith
  have eq1 : p 1 = x 1 → p 1 = d 1 := fun h => by
    have h' : s * (p 1 - d 1) = 0 := by linarith
    rcases mul_eq_zero.mp h' with h' | h' <;> linarith
  refine ⟨hmx, hq, ⟨?_, ?_⟩, ⟨?_, ?_⟩, dpq, dpb, compass_segment_dist_le hx.1 dpq ddq,
    compass_segment_dist_le hx.1 dpb ddb⟩
  · intro h0 h1
    rcases hoE (g0.mp h0) (eq1 h1) with h | h | h
    · exact Or.inl (b0.trans h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · intro h1 h0
    rcases hoS (g1.mp h1) (eq0 h0) with h | h | h
    · exact Or.inl (h.trans b1)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · intro h0 h1
    rcases hoE' h0 h1 with h | h | ⟨h, h', h''⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨h, g0.mpr h', g1.mpr h''⟩)
  · intro h1 h0
    rcases hoS' h1 h0 with h | h | ⟨h, h', h''⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨h, g0.mpr h', g1.mpr h''⟩)

/-! ## Traces -/

/-- **A trace**: the positions of the robots and the points where their current moves end, over the
events of a fair ASYNC run of the algorithm with minimum distance `δ`. -/
structure Trace (k : ℕ) (δ : ℝ) where
  /-- the positions -/
  pos : ℕ → Fin k → P
  /-- the point where the current move ends (the own position when no move is pending) -/
  aim : ℕ → Fin k → P
  /-- the robot takes a snapshot at this time -/
  looks : ℕ → Fin k → Prop
  δ_pos : 0 < δ
  start : ∀ i, aim 0 i = pos 0 i
  look_unique : ∀ {t i j}, looks t i → looks t j → i = j
  look_ready : ∀ {t i}, looks t i → aim t i = pos t i
  look_still : ∀ {t i}, looks t i → pos (t + 1) = pos t
  look_aim : ∀ {t i}, looks t i → NonRigidMove δ (pos t i)
    (flDest (pos t i) (Finset.univ.image (pos t))) (aim (t + 1) i)
  keep : ∀ {t i}, ¬ looks t i → aim (t + 1) i = aim t i
  seg : ∀ t i, pos (t + 1) i ∈ segment ℝ (pos t i) (aim t i)
  reached : ∀ t i, ∃ u ≥ t, pos u i = aim t i
  again : ∀ t i, ∃ u ≥ t, looks u i

/-- The robot has no outstanding nonzero move. -/
def Trace.Ready {k : ℕ} {δ : ℝ} (r : Trace k δ) (t : ℕ) (i : Fin k) : Prop :=
  r.aim t i = r.pos t i

/-! ## Connectivity (Theorem 4.1) -/

private theorem motion_refl (p : P) : CompassMotion p p := by
  simp [CompassMotion]

private theorem protected_of_ready {p q : P} (h : dist p q ≤ 1) :
    CompassProtected p p q q := by
  exact ⟨motion_refl p, motion_refl q,
    by simp [CompassRetainsOrder], by simp [CompassRetainsOrder], h, h, h, h⟩

/-- A fresh Look preserves the distances to both endpoints of a protected partner's segment.
At coincidence, the order conditions imply that any outstanding partner move is diagonal. -/
private theorem compass_pair_look {p q b : P} {S : Finset P}
    (hp : CompassProtected p p q b) (hq : q ∈ S) (hn : ¬ (p = q ∧ b = q)) :
    CompassProtected p (flDest p S) q b := by
  obtain ⟨_, hbm, _, horder, hv, hb, _, _⟩ := hp
  have hm := compass_motion_dest p S
  have ho := compass_pair_order_look hbm hn horder
    (compass_dest_east_order hq hv) (compass_dest_south_order hq hv)
  have he (w : P) (hw : CompassMotion q w) (hd : dist p w ≤ 1)
      (hdiag : p = q → w ≠ q → q 0 < w 0 ∧ w 1 < q 1) :
      dist (flDest p S) w ≤ 1 := by
    rcases lt_trichotomy (q 0) (p 0) with hx | hx | hx
    · rw [compass_dest_blocked hq hv (Or.inl hx)]
      exact hd
    · rcases lt_trichotomy (q 1) (p 1) with hy | hy | hy
      · exact compass_dest_dist_below hq hv hx hy (hx ▸ hw.1) hw.2.1 hd
      · have hpq := vc_point_eq hx.symm hy.symm
        by_cases hwq : w = q
        · rw [hwq, ← hpq, dist_comm]
          exact hm.2.2.1
        · obtain ⟨h₀, h₁⟩ := hdiag hpq hwq
          exact compass_dest_dist_coincident S (hpq.symm ▸ hw)
            (hpq.symm ▸ h₀) (hpq.symm ▸ h₁)
      · rw [compass_dest_blocked hq hv (Or.inr ⟨hx, hy⟩)]
        exact hd
    · exact compass_dest_dist_right hq hv hx hw.1 hd
  have hcur := he q (motion_refl q) hv (fun _ h => (h rfl).elim)
  have hplan := he b hbm hb (fun hpq hne => by
    subst q
    exact compass_pending_diagonal_at_coincidence hbm horder hne)
  exact compass_protected_look ⟨motion_refl p, hbm, by simp [CompassRetainsOrder],
    horder, hv, hb, hv, hb⟩ hm ho hcur hplan
private theorem pair_next_look {k : ℕ} {δ : ℝ} (r : Trace k δ) {t : ℕ} {i j : Fin k}
    (hl : r.looks t i) (hij : i ≠ j)
    (hp : CompassProtected (r.pos t i) (r.aim t i) (r.pos t j) (r.aim t j))
    (hn : ¬ (r.pos t i = r.pos t j ∧ r.Ready t i ∧ r.Ready t j)) :
    CompassProtected (r.pos (t + 1) i) (r.aim (t + 1) i)
      (r.pos (t + 1) j) (r.aim (t + 1) j) := by
  have hr := r.look_ready hl
  rw [r.look_still hl, r.keep (fun h => hij (r.look_unique hl h))]
  rw [hr] at hp
  exact protected_stop r.δ_pos
    (compass_pair_look hp (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
      (fun ⟨he, hj⟩ => hn ⟨he, hr, hj⟩)) (r.look_aim hl)

/-- A pair remains protected across an event unless both robots already share a point
with no pending nonzero move. -/
private theorem pair_next {k : ℕ} {δ : ℝ} (r : Trace k δ) (t : ℕ) {i j : Fin k} (hij : i ≠ j)
    (hp : CompassProtected (r.pos t i) (r.aim t i) (r.pos t j) (r.aim t j))
    (hn : ¬ (r.pos t i = r.pos t j ∧ r.Ready t i ∧ r.Ready t j)) :
    CompassProtected (r.pos (t + 1) i) (r.aim (t + 1) i)
      (r.pos (t + 1) j) (r.aim (t + 1) j) := by
  by_cases hi : r.looks t i
  · exact pair_next_look r hi hij hp hn
  by_cases hj : r.looks t j
  · exact compass_protected_symm (pair_next_look r hj hij.symm (compass_protected_symm hp)
      (fun ⟨h, h1, h2⟩ => hn ⟨h.symm, h2, h1⟩))
  rw [r.keep hi, r.keep hj]
  obtain ⟨hmi, hmj, hoi, hoj, hcur, hplanj, hplani, hplans⟩ := hp
  have hsi := r.seg t i
  have hsj := r.seg t j
  exact compass_protected_progress ⟨hmi, hmj, hoi, hoj, hcur, hplanj, hplani, hplans⟩ hsi hsj
    (compass_motion_segment hmi hsi).2.2 (compass_motion_segment hmj hsj).2.2
    ⟨compass_pair_order_progress hmi hmj hsi hsj hoi,
      compass_pair_order_progress hmj hmi hsj hsi hoj⟩

/-- Identity and ready co-location give the classes through which protected edges can transfer. -/
def meeting {k : ℕ} {δ : ℝ} (r : Trace k δ) (t : ℕ) (i j : Fin k) : Prop :=
  i = j ∨ (r.pos t i = r.pos t j ∧ r.Ready t i ∧ r.Ready t j)

private theorem ct_meeting_equiv {k : ℕ} {δ : ℝ} (r : Trace k δ) (t : ℕ) :
    Equivalence (meeting r t) := by
  constructor
  · exact fun _ => Or.inl rfl
  · rintro i j (rfl | ⟨h, hi, hj⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨h.symm, hj, hi⟩
  · rintro i j l (rfl | ⟨h, hi, hj⟩) h'
    · exact h'
    · rcases h' with rfl | ⟨h', _, hl⟩
      · exact Or.inr ⟨h, hi, hj⟩
      · exact Or.inr ⟨h.trans h', hi, hl⟩

private theorem ct_uniform_ready {k : ℕ} {δ : ℝ} (r : Trace k δ) (t : ℕ) (p : P)
    (hpos : ∀ i, r.pos t i = p) (hr : ∀ i, r.Ready t i) :
    ∀ j, r.pos (t + 1) j = p ∧ r.aim (t + 1) j = p := by
  intro j
  have hplan : r.aim t j = p := (hr j).trans (hpos j)
  have hseg := r.seg t j
  rw [hpos j, hplan] at hseg
  have hnext : r.pos (t + 1) j = p := by simpa using hseg
  refine ⟨hnext, ?_⟩
  by_cases hl : r.looks t j
  · have hdest : flDest (r.pos t j) (Finset.univ.image (r.pos t)) = p := by
      rw [hpos j]
      apply LimitedCompassGeom.flDest_alone
      intro x hx _
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact hpos i
    have hm := (r.look_aim hl).1
    rw [hdest, hpos j, segment_same] at hm
    exact Set.mem_singleton_iff.mp hm
  · rw [r.keep hl, hplan]

private theorem ct_paths {k : ℕ} {δ : ℝ} (r : Trace k δ)
    (hstart : (Survey.Scattering.visibilityGraph 1 (r.pos 0)).Connected) :
    ∀ t i j, Relation.ReflTransGen
      (fun i j => CompassProtected (r.pos t i) (r.aim t i) (r.pos t j) (r.aim t j))
      i j := by
  intro t
  induction t with
  | zero =>
    intro i j
    obtain ⟨w⟩ := hstart.preconnected i j
    induction w with
    | nil => exact .refl
    | @cons i j l hadj w ih =>
      have hadj' := hadj
      rw [Survey.Scattering.visibilityGraph, SimpleGraph.fromRel_adj] at hadj'
      have hv : dist (r.pos 0 i) (r.pos 0 j) ≤ 1 := by
        rcases hadj'.2 with h | h
        · exact h
        · simpa only [SeesLimited, dist_comm] using h
      have hEdge : CompassProtected (r.pos 0 i) (r.aim 0 i)
          (r.pos 0 j) (r.aim 0 j) := by
        rw [r.start i, r.start j]
        exact protected_of_ready hv
      exact Relation.ReflTransGen.head (r := fun u v =>
        CompassProtected (r.pos 0 u) (r.aim 0 u) (r.pos 0 v) (r.aim 0 v)) hEdge ih
  | succ t ih =>
    apply compass_protected_paths_step (ct_meeting_equiv r t)
      (fun _ _ h => compass_protected_symm h) ih
    · rintro i i' j (rfl | ⟨h, hi, hi'⟩) hp
      · exact hp
      · have hplan : r.aim t i' = r.aim t i := hi'.trans (h.symm.trans hi.symm)
        rwa [h.symm, hplan]
    · intro i j hp he
      exact pair_next r t (fun h => he (Or.inl h)) hp
        (fun h => he (Or.inr h))
    · intro hall i j
      by_cases hij : i = j
      · subst j
        exact .refl
      · have hc : r.pos t i = r.pos t j ∧ r.Ready t i ∧ r.Ready t j :=
          (hall i j).resolve_left hij
        have hup := ct_uniform_ready r t (r.pos t i)
          (fun l => by
            rcases hall l i with rfl | ⟨h, _, _⟩
            · rfl
            · exact h)
          (fun l => by
            rcases hall l i with rfl | ⟨_, h, _⟩
            · exact hc.2.1
            · exact h)
        apply Relation.ReflTransGen.single
        rw [(hup i).1, (hup i).2, (hup j).1, (hup j).2]
        exact protected_of_ready (by simp)

/-- A connected-start trace has a connected radius-one visibility graph at every time. -/
theorem visibility_connected {k : ℕ} {δ : ℝ} (r : Trace k δ)
    (hstart : (Survey.Scattering.visibilityGraph 1 (r.pos 0)).Connected) :
    ∀ t, (Survey.Scattering.visibilityGraph 1 (r.pos t)).Connected := by
  intro t
  refine { nonempty := hstart.nonempty, preconnected := ?_ }
  intro i j
  have h := ct_paths r hstart t i j
  induction h with
  | refl => exact SimpleGraph.Reachable.refl _
  | @tail a b _ hab ih =>
    have hv := hab.2.2.2.2.1
    apply ih.trans
    by_cases he : a = b
    · subst b
      exact SimpleGraph.Reachable.refl _
    · apply SimpleGraph.Adj.reachable
      rw [Survey.Scattering.visibilityGraph, SimpleGraph.fromRel_adj]
      exact ⟨he, Or.inl hv⟩

/-! ## Horizontal progress (Lemma 4.14) -/

/-- The horizontal coordinate of the destination: stay, copy a seen coordinate, or the fixed
diagonal step strictly below a seen coordinate. -/
private theorem hz_cases (p : P) (S : Finset P) :
    flDest p S 0 = p 0 ∨ (∃ y ∈ S, flDest p S 0 = y 0) ∨
      (flDest p S 0 = p 0 + Real.sqrt 3 / 2 ∧ ∃ y ∈ S, flDest p S 0 < y 0) := MobilityMatters.Survey.Gathering.Shared.DupHzCases.hz_cases p S

private theorem hz_dest_le (p : P) (S : Finset P) {X : ℝ} (hp : p 0 ≤ X)
    (hS : ∀ y ∈ S, y 0 ≤ X) : flDest p S 0 ≤ X := MobilityMatters.Survey.Gathering.Shared.DupHzCases.hz_dest_le p S hp hS

private theorem hz_seg_x {a b z : P} (h : z ∈ segment ℝ a b) (hab : a 0 ≤ b 0) :
    a 0 ≤ z 0 ∧ z 0 ≤ b 0 := MobilityMatters.Survey.Gathering.Shared.DupHzCases.hz_seg_x h hab

noncomputable def gain (δ : ℝ) : ℝ := min (Real.sqrt 3 / 2) (δ / 2)

theorem gain_pos {δ : ℝ} (hδ : 0 < δ) : 0 < gain δ :=
  lt_min (by positivity) (by linarith)

theorem gain_le_sqrt (δ : ℝ) : gain δ ≤ Real.sqrt 3 / 2 := min_le_left _ _

theorem gain_le_half (δ : ℝ) : gain δ ≤ δ / 2 := min_le_right _ _

/-- The abscissa where a move ends: the own one, the one of a seen robot, or a fixed gain. -/
theorem stop_x_cases {δ : ℝ} (hδ : 0 < δ) {p x : P} {S : Finset P}
    (h : NonRigidMove δ p (flDest p S) x) :
    x 0 = p 0 ∨ (∃ y ∈ S, x 0 = y 0) ∨ p 0 + gain δ ≤ x 0 := by
  have hm := motion_stop hδ (compass_motion_dest p S) h
  rcases h.2 with he | hfar
  · rw [he]
    rcases hz_cases p S with h | h | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · right; right
      rw [h]
      linarith [gain_le_sqrt δ]
  · obtain ⟨m0, m1, -, md⟩ := hm
    rcases m0.lt_or_eq with hlt | heq
    · right; right
      have hy : p 1 - x 1 ≤ x 0 - p 0 := by
        rcases m1.lt_or_eq with h1 | h1
        · exact (md hlt h1).2
        · rw [h1]; linarith
      have hsq := lcc_dist_sq p x
      have hd := pow_le_pow_left₀ hδ.le hfar 2
      have hb := pow_le_pow_left₀ (sub_nonneg.mpr m1) hy 2
      have hhalf : δ / 2 ≤ x 0 - p 0 := by
        by_contra hc
        have ha := pow_le_pow_left₀ (sub_nonneg.mpr m0) (le_of_not_ge hc) 2
        nlinarith [mul_pos hδ hδ]
      linarith [gain_le_half δ]
    · exact Or.inl heq.symm

private theorem aim_x_ge {k : ℕ} {δ : ℝ} (r : Trace k δ) :
    ∀ t i, r.pos t i 0 ≤ r.aim t i 0 := by
  intro t
  induction t with
  | zero => intro i; rw [r.start]
  | succ t ih =>
    intro i
    by_cases hl : r.looks t i
    · rw [r.look_still hl]
      exact (motion_stop r.δ_pos (compass_motion_dest _ _) (r.look_aim hl)).1
    · rw [r.keep hl]
      exact (hz_seg_x (r.seg t i) (ih i)).2

private theorem hz_mono {k : ℕ} {δ : ℝ} (r : Trace k δ) (i : Fin k)
    {a b : ℕ} (h : a ≤ b) : r.pos a i 0 ≤ r.pos b i 0 :=
  (monotone_nat_of_le_succ (f := fun t => r.pos t i 0) fun t =>
    (hz_seg_x (r.seg t i) (aim_x_ge r t i)).1) h

/-- No robot ever passes the rightmost initial abscissa. -/
private theorem right_bound {k : ℕ} {δ : ℝ} (r : Trace k δ) {x : ℝ}
    (hbound : ∀ i, r.pos 0 i 0 ≤ x) : ∀ t i, r.pos t i 0 ≤ x ∧ r.aim t i 0 ≤ x := by
  intro t
  induction t with
  | zero => intro i; rw [r.start]; exact ⟨hbound i, hbound i⟩
  | succ t ih =>
    intro i
    refine ⟨((hz_seg_x (r.seg t i) (aim_x_ge r t i)).2).trans (ih i).2, ?_⟩
    by_cases hl : r.looks t i
    · refine ((hz_seg_x (r.look_aim hl).1 (LimitedCompassGeom.flDest_x_ge _ _)).2).trans
        (hz_dest_le _ _ (ih i).1 ?_)
      intro y hy
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
      exact (ih j).1
    · rw [r.keep hl]; exact (ih i).2

/-- Every robot reaches its final horizontal coordinate in finitely many events. -/
theorem horizontal_stabilizes {k : ℕ} {δ : ℝ} (r : Trace k δ) :
    ∃ T, ∀ t ≥ T, ∀ i, r.pos t i 0 = r.pos T i 0 := by
  have hB0 : ∀ i, r.pos 0 i 0 ≤ ∑ j, |r.pos 0 j 0| := fun i =>
    (le_abs_self _).trans (Finset.single_le_sum (f := fun j => |r.pos 0 j 0|)
      (fun j _ => abs_nonneg _) (Finset.mem_univ i))
  have hle : ∀ t i, r.pos t i 0 ≤ ∑ j, |r.pos 0 j 0| :=
    fun t i => (right_bound r hB0 t i).1
  have hbdd : ∀ i, BddAbove (Set.range fun t => r.pos t i 0) :=
    fun i => ⟨_, by rintro _ ⟨t, rfl⟩; exact hle t i⟩
  obtain ⟨L, hxL, hLle, hLlt⟩ : ∃ L : Fin k → ℝ, (∀ t i, r.pos t i 0 ≤ L i) ∧
      (∀ i c, (∀ t, r.pos t i 0 ≤ c) → L i ≤ c) ∧
      (∀ i c, c < L i → ∃ t, c < r.pos t i 0) :=
    ⟨fun i => ⨆ t, r.pos t i 0, fun t i => le_ciSup (hbdd i) t,
      fun _ _ h => ciSup_le h, fun _ _ h => exists_lt_of_lt_ciSup h⟩
  have hsq : 0 < gain δ := gain_pos r.δ_pos
  have attain : ∀ i, ∃ t, r.pos t i 0 = L i := by
    by_contra hcon
    push Not at hcon
    obtain ⟨i0, hi0⟩ := hcon
    obtain ⟨L0, hL0⟩ : ∃ L0, L i0 = L0 := ⟨_, rfl⟩
    have hchoice : ∀ j, ∃ s, L0 ≤ r.pos s j 0 ∨
        ((∀ t, r.pos t j 0 < L0) ∧ L j = L0 ∧ L0 - gain δ < r.pos s j 0) ∨
        ((∀ t, r.pos t j 0 < L0) ∧ L j < L0) := by
      intro j
      by_cases h1 : ∃ s, L0 ≤ r.pos s j 0
      · obtain ⟨s, hs⟩ := h1
        exact ⟨s, Or.inl hs⟩
      push Not at h1
      have hLj : L j ≤ L0 := hLle j L0 fun t => (h1 t).le
      rcases hLj.lt_or_eq with hlt | heq
      · exact ⟨0, Or.inr (Or.inr ⟨h1, hlt⟩)⟩
      · have hlt : L0 - gain δ < L j := by rw [heq]; linarith
        obtain ⟨s, hs⟩ := hLlt j _ hlt
        exact ⟨s, Or.inr (Or.inl ⟨h1, heq, hs⟩)⟩
    choose s hs using hchoice
    have hsT : ∀ j, s j ≤ Finset.univ.sup s := fun j => Finset.le_sup (Finset.mem_univ j)
    have hpl_low : ∀ j, (∀ t, r.pos t j 0 < L0) → ∀ t, r.aim t j 0 < L0 := by
      intro j hlow t
      obtain ⟨u, _, hu⟩ := r.reached t j
      rw [← hu]
      exact hlow u
    let T0 := Finset.univ.sup s
    let w : Fin k → ℝ := fun j => if L j < L0 then L j
      else if (∀ t, r.pos t j 0 < L0) then r.aim T0 j 0 else L0 - 1
    have hw_lt : ∀ j, w j < L0 := by
      intro j
      show (if L j < L0 then L j
        else if (∀ t, r.pos t j 0 < L0) then r.aim T0 j 0 else L0 - 1) < L0
      split_ifs with h1 h2
      · exact h1
      · exact hpl_low j h2 T0
      · linarith
    have hw_A : ∀ j, L j = L0 → (∀ t, r.pos t j 0 < L0) → w j = r.aim T0 j 0 := by
      intro j hLj hlow
      show (if L j < L0 then L j
        else if (∀ t, r.pos t j 0 < L0) then r.aim T0 j 0 else L0 - 1) = _
      rw [ite_eq_right (by rw [hLj]; exact lt_irrefl _), ite_eq_left hlow]
    have hw_B : ∀ j, L j < L0 → w j = L j := by
      intro j hLj
      show (if L j < L0 then L j
        else if (∀ t, r.pos t j 0 < L0) then r.aim T0 j 0 else L0 - 1) = _
      rw [ite_eq_left hLj]
    let c := Finset.univ.sup' ⟨i0, Finset.mem_univ _⟩ w
    have hc : c < L0 := (Finset.sup'_lt_iff _).mpr fun j _ => hw_lt j
    have hwc : ∀ j, w j ≤ c := fun j => Finset.le_sup' w (Finset.mem_univ j)
    have inv : ∀ d, ∀ j, (∀ t, r.pos t j 0 < L0) → L j = L0 →
        r.aim (T0 + d) j 0 ≤ c := by
      intro d
      induction d with
      | zero =>
        intro j hlow hLj
        rw [Nat.add_zero, ← hw_A j hLj hlow]
        exact hwc j
      | succ d ih =>
        intro j hlow hLj
        have hT : ∀ m, s m ≤ T0 + d := fun m => (hsT m).trans (Nat.le_add_right _ _)
        rw [← add_assoc]
        by_cases hl : r.looks (T0 + d) j
        · have hplt := hpl_low j hlow (T0 + d + 1)
          have hp0 : r.pos (T0 + d) j 0 ≤ c :=
            (aim_x_ge r (T0 + d) j).trans (ih j hlow hLj)
          rcases stop_x_cases r.δ_pos (r.look_aim hl) with h | ⟨y, hy, h⟩ | h
          · rw [h]; exact hp0
          · obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp hy
            rw [h]
            rcases hs m with h1 | ⟨hlowm, hLm, -⟩ | ⟨-, hLm⟩
            · exfalso
              have := hz_mono r m (hT m)
              rw [h] at hplt
              linarith
            · exact (aim_x_ge r (T0 + d) m).trans (ih m hlowm hLm)
            · calc r.pos (T0 + d) m 0 ≤ L m := hxL _ m
                _ = w m := (hw_B m hLm).symm
                _ ≤ c := hwc m
          · exfalso
            rcases hs j with h1 | ⟨-, -, h2⟩ | ⟨-, h3⟩
            · exact absurd h1 (not_le.mpr (hlow (s j)))
            · have := hz_mono r j (hT j)
              linarith
            · rw [hLj] at h3
              exact lt_irrefl _ h3
        · rw [r.keep hl]; exact ih j hlow hLj
    have hlow0 : ∀ t, r.pos t i0 0 < L0 := fun t =>
      hL0 ▸ lt_of_le_of_ne (hxL t i0) (hi0 t)
    have hbound : ∀ t, r.pos t i0 0 ≤ c := by
      intro t
      rcases le_total t T0 with h | h
      · have h0 := inv 0 i0 hlow0 hL0
        rw [Nat.add_zero] at h0
        exact (hz_mono r i0 h).trans ((aim_x_ge r T0 i0).trans h0)
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
        exact (aim_x_ge r _ i0).trans (inv d i0 hlow0 hL0)
    have := hLle i0 c hbound
    linarith
  choose ti hti using attain
  refine ⟨Finset.univ.sup ti, fun t ht i => ?_⟩
  have h1 : ti i ≤ Finset.univ.sup ti := Finset.le_sup (Finset.mem_univ i)
  have ha : ∀ u, ti i ≤ u → r.pos u i 0 = L i := fun u hu =>
    le_antisymm (hxL u i) ((hti i).symm.le.trans (hz_mono r i hu))
  rw [ha t (h1.trans ht), ha _ h1]

/-! ## Vertical progress and gathering (Lemma 4.13, Theorem 4.2) -/

/-- Planned points are never above their robots. -/
theorem aim_y_le {k : ℕ} {δ : ℝ} (r : Trace k δ) :
    ∀ t i, r.aim t i 1 ≤ r.pos t i 1 := by
  intro t
  induction t with
  | zero => intro i; rw [r.start]
  | succ t ih =>
    intro i
    by_cases hl : r.looks t i
    · rw [r.look_still hl]
      exact (motion_stop r.δ_pos (compass_motion_dest _ _) (r.look_aim hl)).2.1
    · rw [r.keep hl]
      exact vc_segment_ge (r.seg t i) 1 (ih i) le_rfl

theorem y_succ_le {k : ℕ} {δ : ℝ} (r : Trace k δ) (t : ℕ)
    (i : Fin k) : r.pos (t + 1) i 1 ≤ r.pos t i 1 :=
  vc_segment_le (r.seg t i) 1 (aim_y_le r t i)

theorem y_antitone {k : ℕ} {δ : ℝ} (r : Trace k δ)
    (i : Fin k) {s t : ℕ} (h : s ≤ t) : r.pos t i 1 ≤ r.pos s i 1 :=
  antitone_nat_of_succ_le (f := fun t => r.pos t i 1) (fun t => y_succ_le r t i) h

/-- After the axes are fixed, a planned point persists, copies the position of a robot, or falls by
at least `δ` and stays above some robot. -/
theorem plan_step {k : ℕ} {δ : ℝ} (r : Trace k δ) {T : ℕ}
    (haxes : ∀ t ≥ T, ∀ i, r.pos t i 0 = r.pos T i 0) {t : ℕ} (ht : T ≤ t) (i : Fin k) :
    r.aim (t + 1) i = r.aim t i ∨ (∃ l, r.aim (t + 1) i = r.pos t l) ∨
      (r.aim (t + 1) i 1 ≤ r.pos t i 1 - δ ∧ ∃ l, r.pos t l 1 ≤ r.aim (t + 1) i 1) := by
  by_cases hl : r.looks t i
  swap
  · exact Or.inl (r.keep hl)
  right
  have hm := r.look_aim hl
  obtain ⟨u, hu, hpu⟩ := r.reached (t + 1) i
  have hx : r.aim (t + 1) i 0 = r.pos t i 0 := by
    rw [← hpu, haxes u (by omega), haxes t ht]
  by_cases hD : flDest (r.pos t i) (Finset.univ.image (r.pos t)) = r.pos t i
  · left
    have h := hm.1
    rw [hD, segment_same] at h
    exact ⟨i, Set.mem_singleton_iff.mp h⟩
  obtain ⟨s, hs0, hs1, hc⟩ := stop_param r.δ_pos hm hD
  have hD0 : flDest (r.pos t i) (Finset.univ.image (r.pos t)) 0 = r.pos t i 0 := by
    have h0 := hc 0
    rw [hx, sub_self] at h0
    rcases mul_eq_zero.mp h0.symm with h | h <;> linarith
  rcases vc_flDest_vertical _ _ hD0 with h | ⟨y, hy, h⟩
  · exact absurd h hD
  obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hy
  rcases hm.2 with h' | hfar
  · exact Or.inl ⟨l, h'.trans h⟩
  right
  have hy1 := (motion_stop r.δ_pos (compass_motion_dest _ _) hm).2.1
  have hd1 := vc_flDest_y_le (r.pos t i) (Finset.univ.image (r.pos t))
  constructor
  · have hsq := lcc_dist_sq (r.pos t i) (r.aim (t + 1) i)
    rw [hx, sub_self] at hsq
    have hd := pow_le_pow_left₀ r.δ_pos.le hfar 2
    by_contra hcon
    have hlt : r.pos t i 1 - r.aim (t + 1) i 1 < δ := by linarith
    nlinarith [mul_pos (sub_pos.mpr hlt)
      (show 0 < δ + (r.pos t i 1 - r.aim (t + 1) i 1) by linarith [r.δ_pos])]
  · refine ⟨l, ?_⟩
    have h1 := hc 1
    rw [h] at h1 hd1
    nlinarith [mul_nonneg (sub_nonneg.mpr hs1) (sub_nonneg.mpr hd1)]

/-- Once all axes are fixed, every robot reaches a final position in finitely many events. -/
theorem vertical_stabilizes {k : ℕ} {δ : ℝ} (r : Trace k δ) {T : ℕ} (haxes : ∀ t ≥ T, ∀ i, r.pos t i 0 = r.pos T i 0) :
    ∃ U ≥ T, ∀ t ≥ U, ∀ i, r.pos t i = r.pos U i := by
  have hZY := aim_y_le r
  have hanti := y_antitone r
  -- a lower bound for all positions and planned points after `T`
  set m : ℝ := -∑ j, |r.aim T j 1| with hm
  have hlow : ∀ t ≥ T, ∀ j, m ≤ r.aim t j 1 := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      intro j
      have h1 : |r.aim T j 1| ≤ ∑ j, |r.aim T j 1| :=
        Finset.single_le_sum (f := fun j => |r.aim T j 1|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ j)
      have h2 := neg_abs_le (r.aim T j 1)
      linarith
    | succ t ht ih =>
      intro j
      rcases plan_step r haxes ht j with h | ⟨l, h⟩ | ⟨-, l, h⟩
      · rw [h]; exact ih j
      · rw [h]; exact (ih l).trans (hZY t l)
      · exact ((ih l).trans (hZY t l)).trans h
  have hbdd : ∀ j, BddBelow (Set.range fun s => r.pos (T + s) j 1) := by
    intro j
    refine ⟨m, ?_⟩
    rintro _ ⟨s, rfl⟩
    exact (hlow (T + s) (by omega) j).trans (hZY _ j)
  let L : Fin k → ℝ := fun j => ⨅ s, r.pos (T + s) j 1
  have hLle : ∀ t ≥ T, ∀ j, L j ≤ r.pos t j 1 := by
    intro t ht j
    have h := ciInf_le (hbdd j) (t - T)
    rwa [show T + (t - T) = t by omega] at h
  have hLlt : ∀ j a, L j < a → ∃ t ≥ T, r.pos t j 1 < a := by
    intro j a h
    obtain ⟨s, hs⟩ := exists_lt_of_ciInf_lt h
    exact ⟨T + s, by omega, hs⟩
  let Stab : Fin k → Prop := fun j => ∃ s ≥ T, r.pos s j 1 = L j
  by_cases hall : ∀ j, Stab j
  · choose s hsT hs using hall
    refine ⟨max T (Finset.univ.sup s), le_max_left _ _, ?_⟩
    have hfin : ∀ t ≥ max T (Finset.univ.sup s), ∀ j, r.pos t j 1 = L j := by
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
    have hBpos : ∀ j, B j → ∀ t ≥ T, L0 < r.pos t j 1 := by
      intro j hj t ht
      rw [← hj.2]
      exact lt_of_le_of_ne (hLle t ht j) (fun he => hj.1 ⟨t, ht, he.symm⟩)
    have hBplan : ∀ j, B j → ∀ t ≥ T, L0 < r.aim t j 1 := by
      intro j hj t ht
      obtain ⟨u, hu, hpu⟩ := r.reached t j
      rw [← hpu]
      exact hBpos j hj u (by omega)
    have hclass : ∀ j, ∃ s ≥ T, ∀ t ≥ s, r.pos t j 1 ≤ L0 ∨ L0 < L j ∨
        (B j ∧ r.pos t j 1 < L0 + δ) := by
      intro j
      by_cases h1 : L0 < L j
      · exact ⟨T, le_rfl, fun _ _ => Or.inr (Or.inl h1)⟩
      by_cases h2 : B j
      · obtain ⟨s, hs, hlt⟩ := hLlt j (L0 + δ) (by rw [h2.2]; linarith [r.δ_pos])
        exact ⟨s, hs, fun t ht => Or.inr (Or.inr ⟨h2, (hanti j ht).trans_lt hlt⟩)⟩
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
    let V : Finset ℝ := (Finset.univ.image L ∪ Finset.univ.image (fun j => r.pos t0 j 1) ∪
      Finset.univ.image (fun j => r.aim t0 j 1)).filter (fun v => L0 < v)
    have hmemV : ∀ v, L0 < v → (v ∈ Finset.univ.image L ∨
        v ∈ Finset.univ.image (fun j => r.pos t0 j 1) ∨
        v ∈ Finset.univ.image (fun j => r.aim t0 j 1)) → v ∈ V := by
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
    have hinv : ∀ t ≥ t0, ∀ j, B j → γ ≤ r.pos t j 1 ∧ γ ≤ r.aim t j 1 := by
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
        refine ⟨vc_segment_ge (r.seg t j) 1 (ih j hj).1 (ih j hj).2, ?_⟩
        rcases plan_step r haxes hTt j with h | ⟨l, h⟩ | ⟨hdrop, -⟩
        · rw [h]; exact (ih j hj).2
        · have hBp := hBplan j hj (t + 1) (by omega)
          rw [h] at hBp ⊢
          rcases hs l t ((hst0 l).trans ht) with h' | h' | h'
          · exact absurd h' (not_le.mpr hBp)
          · exact (hγle _ (hmemV _ h'
              (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ l))))).trans (hLle t hTt l)
          · exact (ih l h'.1).1
        · exfalso
          have hBp := hBplan j hj (t + 1) (by omega)
          rcases hs j t ((hst0 j).trans ht) with h' | h' | h'
          · exact absurd h' (not_le.mpr (hBpos j hj t hTt))
          · exact absurd hj.2 (ne_of_gt h')
          · linarith [h'.2]
    obtain ⟨t1, ht1, hlt⟩ := hLlt i γ hγgt
    have h1 := (hinv (max t1 t0) (le_max_right _ _) i hBi).1
    have h2 := hanti i (le_max_left t1 t0)
    linarith

/-- A stationary connected suffix is gathered. -/
theorem stationary_connected_gathers {k : ℕ} {δ : ℝ} (r : Trace k δ) {T : ℕ} (hstill : ∀ t ≥ T, ∀ i, r.pos t i = r.pos T i)
    (hconn : (Survey.Scattering.visibilityGraph 1 (r.pos T)).Connected) :
    ∃ p, ∀ t ≥ T, ∀ i, r.pos t i = p := by
  set S := Finset.univ.image (r.pos T) with hS
  -- every robot is a fixed point of the destination
  have hfix : ∀ i, flDest (r.pos T i) S = r.pos T i := by
    intro i
    obtain ⟨u, hu, hl⟩ := r.again T i
    have hposu : r.pos u = r.pos T := funext (hstill u hu)
    have hm := r.look_aim hl
    rw [hposu] at hm
    obtain ⟨v, hv, hpv⟩ := r.reached (u + 1) i
    rw [hstill v (by omega)] at hpv
    rw [← hpv] at hm
    rcases hm.2 with h | h
    · exact h.symm
    · rw [dist_self] at h
      exact absurd h (not_le.mpr r.δ_pos)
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
  have hwalk : ∀ (u v : Fin k) (w : (Survey.Scattering.visibilityGraph 1 (r.pos T)).Walk u v),
      r.pos T u = p → r.pos T v = p := by
    intro u v w
    induction w with
    | nil => exact id
    | @cons u v l hadj w ih =>
      intro hu
      apply ih
      rw [Survey.Scattering.visibilityGraph, SimpleGraph.fromRel_adj] at hadj
      have hd : dist (r.pos T v) p ≤ 1 := by
        rcases hadj.2 with h | h
        · simpa only [SeesLimited, hu, dist_comm] using h
        · simpa only [SeesLimited, hu] using h
      exact hnear _ (Finset.mem_image_of_mem _ (Finset.mem_univ v)) hd
  refine ⟨p, fun t ht i => ?_⟩
  rw [hstill t ht i]
  obtain ⟨w⟩ := hconn.preconnected i1 i
  exact hwalk i1 i w hi1
/-- **[Flocchini2005Limited] Theorem 4.2 on traces**, for every `δ > 0`. -/
theorem Trace.gathers {k : ℕ} {δ : ℝ} (r : Trace k δ)
    (hstart : (Survey.Scattering.visibilityGraph 1 (r.pos 0)).Connected) :
    ∃ T p, ∀ t ≥ T, ∀ i, r.pos t i = p := by
  obtain ⟨T, hx⟩ := horizontal_stabilizes r
  obtain ⟨U, _, hu⟩ := vertical_stabilizes r hx
  obtain ⟨p, hp⟩ := stationary_connected_gathers r hu (visibility_connected r hstart U)
  exact ⟨U, p, hp⟩

/-! ## Event runs of the program with minimum distance `δ` -/

/-- A native event run of the program with minimum distance `δ`. -/
abbrev Run (δ : ℝ) (k : ℕ) (F : Multiset P) :=
  PlaneEventRun (axes_nonrigid δ) ((PlaneUniformProgram.run (progAt flProg δ) k).at F)

/-- The compass and common-unit requirements on the run's Looks. -/
abbrev FramesOK {δ : ℝ} {k : ℕ} {F : Multiset P} (r : Run δ k F) : Prop :=
  (parts_nonrigid δ).framesOkRun (axes_nonrigid δ)
    ((PlaneUniformProgram.run (progAt flProg δ) k).at F) r.adv

/-- **The Compute of the program**: the robot moves to the point of the segment towards `flDest`
at which the adversary stops it (`stopPoint`, at least `δ` away or the destination). -/
theorem compute_rule {k : ℕ} {F : Multiset P} {δ : ℝ} (r : Run δ k F) (hfr : FramesOK r) :
    ∀ t i a cf, r.ev t = .compute i → (r.state t).phase i = .looked a cf →
      (r.state (t + 1)).phase i =
        .moving (stopPoint (r.posAt t i)
          (flDest (r.posAt t i) (Finset.univ.image fun j => ((cf j).1 : P)))
          (PlaneAdv.travel (n := k) a i) δ) := by
  intro t i a cf hev hph
  obtain ⟨⟨m, hm⟩, hpos⟩ := MobilityMatters.Survey.Gathering.LimitedCompassRule.snapshot_invariant r t i a cf hph
  let adv : PlaneAdv k := a
  have hframe : (adv.frames i).similarity ∈ Common.Plane.compassFrames := by
    have h := (PlaneUnit.withUnit.left hfr) m i
    rw [← hm] at h
    exact h
  have hscale : (adv.frames i).scale = 1 := by
    have hall : ∀ t j, ((show PlaneAdv k from r.adv t).frames j).scale = 1 :=
      PlaneUnit.withUnit.holds hfr
    simpa only [adv, hm] using hall m i
  have hdest := MobilityMatters.Survey.Gathering.LimitedCompassRule.global_destination (adv.frames i) (fun j => ((cf j).1 : P)) i
    (mem_compassFrames_similarity.mp hframe) hscale
  have hp : r.posAt t i = (cf i).1 := hpos.symm
  rw [hp]
  show ((r.state t).run _ _ (r.adv t) (r.ev t)).phase i = _
  rw [hev]
  simp only [Assemble.PlaneEvents.EState.run, hph, Function.update_self]
  exact congrArg (fun D : P => Assemble.PlaneEvents.Phase.moving
    (sys := PlaneAlgo.system (axes_nonrigid δ)
      ((PlaneUniformProgram.run (progAt flProg δ) k).at F))
    (stopPoint (cf i).1 D (adv.travel i) δ)) hdest
/-- The point at which the current cycle ends. For a waiting robot this is its position. -/
noncomputable def target {k : ℕ} {F : Multiset P} {δ : ℝ} (r : Run δ k F) (t : ℕ) (i : Fin k) :
    P :=
  match (r.state t).phase i with
  | .idle => r.posAt t i
  | .looked a cf => stopPoint (r.posAt t i)
      (flDest (r.posAt t i) (Finset.univ.image fun j => ((cf j).1 : P)))
      (PlaneAdv.travel (n := k) a i) δ
  | .moving q => q

/-- The only events that change the phase of this robot are its successful cycle events. -/
private theorem phase_succ_cases {k : ℕ} {F : Multiset P} {δ : ℝ} (r : Run δ k F) (t : ℕ) (i : Fin k) :
    r.Looks t i ∨
      (∃ a cf, r.ev t = .compute i ∧ (r.state t).phase i = .looked a cf) ∨
      r.Completes t i ∨ (r.state (t + 1)).phase i = (r.state t).phase i := by
  rcases he : r.ev t with _ | j | j | ⟨j, q⟩ | j
  · right; right; right
    simp only [ERun.state, he, EState.run]
  · by_cases hij : i = j
    · subst j
      rcases hp : (r.state t).phase i with _ | ⟨a, cf⟩ | y
      · exact Or.inl ⟨he, hp⟩
      · right; right; right
        simp only [ERun.state, he, EState.run, hp]
      · right; right; right
        simp only [ERun.state, he, EState.run, hp]
    · right; right; right
      cases hp : (r.state t).phase j <;>
        simp only [ERun.state, he, EState.run, hp, Function.update_of_ne hij]
  · by_cases hij : i = j
    · subst j
      rcases hp : (r.state t).phase i with _ | ⟨a, cf⟩ | y
      · right; right; right
        simp only [ERun.state, he, EState.run, hp]
      · exact Or.inr (Or.inl ⟨a, cf, rfl, rfl⟩)
      · right; right; right
        simp only [ERun.state, he, EState.run, hp]
    · right; right; right
      cases hp : (r.state t).phase j <;>
        simp only [ERun.state, he, EState.run, hp, Function.update_of_ne hij]
  · right; right; right
    cases hp : (r.state t).phase j <;> simp only [ERun.state, he, EState.run, hp]
    split <;> rfl
  · by_cases hij : i = j
    · subst j
      rcases hp : (r.state t).phase i with _ | ⟨a, cf⟩ | y
      · right; right; right
        simp only [ERun.state, he, EState.run, hp]
      · right; right; right
        simp only [ERun.state, he, EState.run, hp]
      · exact Or.inr (Or.inr (Or.inl ⟨he, y, hp⟩))
    · right; right; right
      cases hp : (r.state t).phase j <;>
        simp only [ERun.state, he, EState.run, hp, Function.update_of_ne hij]

private theorem look_phase_succ {k : ℕ} {F : Multiset P} {δ : ℝ} (r : Run δ k F) {t : ℕ} {i : Fin k}
    (hl : r.Looks t i) : (r.state (t + 1)).phase i = .looked (r.adv t) (r.state t).seen := by
  simp only [ERun.state, hl.1, EState.run, hl.2, Function.update_self]

private theorem arrive_succ {k : ℕ} {F : Multiset P} {δ : ℝ} (r : Run δ k F) {t : ℕ} {i : Fin k} {y : P}
    (he : r.ev t = .arrive i) (hp : (r.state t).phase i = .moving y) :
    (r.state (t + 1)).phase i = .idle ∧ r.posAt (t + 1) i = y := by
  constructor
  · simp only [ERun.state, he, EState.run, hp, Function.update_self]
  · change (((r.state t).run _ _ (r.adv t) (r.ev t)).conf i).1.1 = y
    rw [he]
    exact EState.pos_arrive _ _ _ hp

/-- Idleness persists until a Look and begins again at a completion. -/
private theorem phase_idle_succ {k : ℕ} {F : Multiset P} {δ : ℝ} (r : Run δ k F) (t : ℕ) (i : Fin k) :
    (r.state (t + 1)).phase i = .idle ↔
      ((r.state t).phase i = .idle ∧ ¬ r.Looks t i) ∨ r.Completes t i := by
  rcases phase_succ_cases r t i with hl | ⟨a, cf, he, hp⟩ | hc | hs
  · have hn : ¬ r.Completes t i := by simp [ERun.Completes, hl.1]
    simp [look_phase_succ r hl, hl, hn]
  · have hn : ¬ r.Completes t i := by simp [ERun.Completes, he]
    simp [ERun.state, he, EState.run, hp, hn]
  · obtain ⟨he, y, hp⟩ := hc
    exact iff_of_true (arrive_succ r he hp).1 (Or.inr ⟨he, y, hp⟩)
  · have hl : ¬ r.Looks t i := by
      intro h
      rw [look_phase_succ r h, h.2] at hs
      cases hs
    have hc : ¬ r.Completes t i := by
      rintro ⟨he, y, hp⟩
      rw [(arrive_succ r he hp).1, hp] at hs
      cases hs
    simp [hs, hl, hc]

private theorem pos_succ_cases {k : ℕ} {F : Multiset P} {δ : ℝ} (r : Run δ k F) (t : ℕ) (i : Fin k) :
    r.posAt (t + 1) i = r.posAt t i ∨
      ∃ y : P, (r.state t).phase i = .moving y ∧
        (r.posAt (t + 1) i ∈ segment ℝ (r.posAt t i) y ∨ r.posAt (t + 1) i = y) :=
  EState.pos_run (r.state t) (r.adv t) (r.ev t) i

private theorem pos_succ_of_not_moving {k : ℕ} {F : Multiset P} {δ : ℝ} (r : Run δ k F) (t : ℕ)
    (i : Fin k) (hn : ∀ y : P, (r.state t).phase i ≠ .moving y) :
    r.posAt (t + 1) i = r.posAt t i := by
  rcases pos_succ_cases r t i with h | ⟨y, hp, _⟩
  · exact h
  · exact (hn y hp).elim

/-- The target point changes only at a successful Look, which uses the current configuration. -/
theorem target_succ {k : ℕ} {F : Multiset P} {δ : ℝ} (r : Run δ k F) (hfr : FramesOK r)
    (t : ℕ) (i : Fin k) :
    target r (t + 1) i =
      if r.Looks t i then
        stopPoint (r.posAt t i) (flDest (r.posAt t i) (Finset.univ.image (r.posAt t)))
          (PlaneAdv.travel (n := k) (r.adv t) i) δ
      else target r t i := by
  rcases phase_succ_cases r t i with hl | ⟨a, cf, he, hp⟩ | ⟨he, y, hp⟩ | hs
  · have hpos := pos_succ_of_not_moving r t i (by simp [hl.2])
    rw [ite_eq_left hl, target, look_phase_succ r hl, hpos]
    rfl
  · have hn : ¬ r.Looks t i := by simp [ERun.Looks, he]
    have hnew := compute_rule r hfr t i a cf he hp
    simp only [ite_eq_right hn, target, hnew, hp]
  · have hn : ¬ r.Looks t i := by simp [ERun.Looks, he]
    obtain ⟨hnew, hpos⟩ := arrive_succ r he hp
    rw [ite_eq_right hn]
    simp only [target, hnew, hp, hpos]
    rfl
  · have hn : ¬ r.Looks t i := by
      intro hl
      rw [look_phase_succ r hl, hl.2] at hs
      cases hs
    rw [ite_eq_right hn]
    rcases hp : (r.state t).phase i with _ | ⟨a, cf⟩ | y
    · have hpos := pos_succ_of_not_moving r t i (by simp [hp])
      simp only [target, hs, hp, hpos]
    · have hpos := pos_succ_of_not_moving r t i (by simp [hp])
      simp only [target, hs, hp, hpos]
    · simp only [target, hs, hp]
      rfl

/-- Every positional step lies on the segment from the current position to the target point. -/
theorem pos_succ_segment {k : ℕ} {F : Multiset P} {δ : ℝ} (r : Run δ k F) (t : ℕ) (i : Fin k) :
    r.posAt (t + 1) i ∈ segment ℝ (r.posAt t i) (target r t i) := by
  rcases pos_succ_cases r t i with hpos | ⟨y, hp, hseg | hpos⟩
  · rw [hpos]
    exact left_mem_segment ℝ _ _
  · simpa only [target, hp] using hseg
  · rw [target, hp, hpos]
    exact right_mem_segment ℝ _ _

/-- The current target point is attained during a fair run. -/
theorem target_reached {k : ℕ} {F : Multiset P} {δ : ℝ} (r : Run δ k F) (hfr : FramesOK r)
    (hf : r.Fair) (t : ℕ) (i : Fin k) :
    ∃ u ≥ t, r.posAt u i = target r t i := by
  by_cases hi : (r.state t).phase i = .idle
  · exact ⟨t, le_rfl, by rw [target, hi]⟩
  let c := Nat.find (hf i t)
  have hc : t ≤ c ∧ r.Completes c i := Nat.find_spec (hf i t)
  have hbefore (v : ℕ) (hv : t ≤ v) (hvc : v < c) : ¬ r.Completes v i := by
    intro hcomp
    exact (Nat.not_le_of_lt hvc) (Nat.find_min' (hf i t) ⟨hv, hcomp⟩)
  have hstable (d : ℕ) : t + d ≤ c →
      (r.state (t + d)).phase i ≠ .idle ∧ target r (t + d) i = target r t i := by
    induction d with
    | zero =>
      intro _
      exact ⟨hi, rfl⟩
    | succ d ih =>
      intro hd
      have hlt : t + d < c := by omega
      obtain ⟨hnidle, hplan⟩ := ih (Nat.le_of_lt hlt)
      have hncomp := hbefore (t + d) (by omega) hlt
      have hnlook : ¬ r.Looks (t + d) i := fun hl => hnidle hl.2
      rw [Nat.add_succ]
      refine ⟨?_, ?_⟩
      · intro h
        rcases (phase_idle_succ r (t + d) i).mp h with ⟨h', _⟩ | h'
        · exact hnidle h'
        · exact hncomp h'
      · rw [target_succ r hfr, ite_eq_right hnlook, hplan]
  have hplan : target r c i = target r t i := by
    have hs : t + (c - t) = c := by omega
    have h := (hstable (c - t) (by rw [hs])).2
    rwa [hs] at h
  obtain ⟨he, y, hp⟩ := hc.2
  refine ⟨c + 1, by omega, ?_⟩
  rw [← hplan, target, hp]
  exact (arrive_succ r he hp).2

/-- Fairness supplies a fresh Look for each robot after every time. -/
theorem looks_cofinal {k : ℕ} {F : Multiset P} {δ : ℝ} (r : Run δ k F) (hf : r.Fair)
    (t : ℕ) (i : Fin k) :
    ∃ u ≥ t, r.Looks u i := by
  obtain ⟨a, hta, hca⟩ := hf i t
  obtain ⟨b, hab, hcb⟩ := hf i (a + 1)
  by_contra h
  have hn (v : ℕ) (hv : t ≤ v) : ¬ r.Looks v i := fun hl => h ⟨v, hv, hl⟩
  have hi (d : ℕ) : (r.state (a + 1 + d)).phase i = .idle := by
    induction d with
    | zero => exact (phase_idle_succ r a i).mpr (Or.inr hca)
    | succ d ih =>
      rw [Nat.add_succ]
      exact (phase_idle_succ r (a + 1 + d) i).mpr
        (Or.inl ⟨ih, hn (a + 1 + d) (by omega)⟩)
  obtain ⟨_, y, hp⟩ := hcb
  have heq : a + 1 + (b - (a + 1)) = b := by omega
  have hb := hi (b - (a + 1))
  rw [heq, hp] at hb
  cases hb

/-- **A fair event run is a trace.** -/
noncomputable def traceOf {k : ℕ} {F : Multiset P} {δ : ℝ} (hδ : 0 < δ) (r : Run δ k F)
    (hfr : FramesOK r) (hf : r.Fair) : Trace k δ where
  pos := r.posAt
  aim := target r
  looks := r.Looks
  δ_pos := hδ
  start := fun i => by
    have h : (r.state 0).phase i = .idle := rfl
    rw [target, h]
  look_unique := fun hi hj => Ev.look.inj (hi.1.symm.trans hj.1)
  look_ready := fun hl => by rw [target, hl.2]
  look_still := fun {t i} hl => by
    funext j
    change (((r.state t).run _ _ (r.adv t) (r.ev t)).conf j).1.1 = ((r.state t).conf j).1.1
    rw [hl.1]
    simp only [EState.run, hl.2]
  look_aim := fun {t i} hl => by
    rw [target_succ r hfr, ite_eq_left hl]
    exact stopPoint_nonRigid _ _ _ _
  keep := fun {t i} hl => by rw [target_succ r hfr, ite_eq_right hl]
  seg := pos_succ_segment r
  reached := target_reached r hfr hf
  again := looks_cofinal r hf

/-! ## The program solves every instance -/

/-- **[Flocchini2005Limited] Theorem 4.2 (p. 166)**: the algorithm of §3 gathers every team from
every start whose distance graph is connected, for every minimum distance `δ > 0`. -/
theorem fl_solves (w : model_limited_compass_nonrigid.World) :
    model_limited_compass_nonrigid.Solves flNonRigid w := by
  obtain ⟨⟨δ, hδ⟩, w⟩ := w
  change _ ∧ (if (readingsAt δ).events then
    (readingsAt δ).ev.solves w.1.1 (PlaneUniformProgram.run (progAt flProg δ) w.1.1) w.1 else _)
  refine ⟨rfl, ?_⟩
  rw [ite_eq_left (show (readingsAt δ).events from ⟨rfl, rfl⟩)]
  intro h r d hadm
  obtain ⟨hinit, hfr, hfault, hfair, -⟩ := Compose.Parts.eventAdmitted.core hadm
  have hz : d.crashed.ncard ≤ 0 := hfault.2
  have hno : d.crashed = ∅ := (Set.ncard_eq_zero hfault.1).mp (Nat.le_zero.mp hz)
  have hfair' : r.Fair := fun i T =>
    hfair i (by simp [hno]) (PlaneEventRun.not_halts (PlaneAlgo.noHalt_of_axes _ rfl) r i) T
  have hw := (Compose.Parts.wellFormed_iff (parts_nonrigid δ) (axes_nonrigid δ)
    goal_limited_compass w.1).mp w.2
  have hstart : (Survey.Scattering.visibilityGraph 1 w.1.2.start).Connected := hw.2.2.2
  have hr0 : r.posAt 0 = w.1.2.start := by
    cases h
    funext i
    change ((r.c₀ i).1.1 : P) = _
    rw [hinit]
    rfl
  have hc : (Survey.Scattering.visibilityGraph 1 (r.posAt 0)).Connected := hr0 ▸ hstart
  obtain ⟨T, p, hp⟩ := (traceOf hδ r hfr hfair').gathers hc
  exact ⟨T, p, hp⟩

/-! ## A start of two robots, and a program that fails -/

/-- Two robots at distance `1 = V`. -/
noncomputable def pairStart (i : Fin 2) : P := !₂[(i.val : ℝ), 0]

theorem pairStart_connected :
    (Survey.Scattering.visibilityGraph 1 pairStart).Connected := by
  have hd : ∀ i j, dist (pairStart i) (pairStart j) ≤ 1 := by
    intro i j
    apply lcc_le_of_coord
    fin_cases i <;> fin_cases j <;> simp [pairStart]
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨0, fun j => ?_⟩
  by_cases h : (0 : Fin 2) = j
  · rw [← h]
  · apply SimpleGraph.Adj.reachable
    rw [Survey.Scattering.visibilityGraph, SimpleGraph.fromRel_adj]
    exact ⟨h, Or.inl (hd 0 j)⟩

/-- The instance of two robots at distance `1` with minimum distance `δ`. -/
noncomputable def pairWorld (δ : MinMove) : model_limited_compass_nonrigid.World :=
  ⟨δ, ⟨⟨2, ⟨pairStart, 0⟩⟩, by change 2 ≤ 2; omega, trivial, pairStart_connected⟩⟩

/-- The program that never moves. -/
def stayProg : PlaneUniformProgram axes_limited_compass where
  c := 1
  init := ()
  initLight := ()
  compute := fun _ v => ((), (), v.own)

/-- The frame with the global coordinates. -/
noncomputable def idFrame : Frame where
  origin := 0
  scale := 1
  scale_pos := one_pos
  R := 1
  orthogonal := by simp

/-- **The model is not trivial**: for every minimum distance, the program that never moves is
admitted on two robots at distance `1` and does not gather them. -/
theorem stay_fails (δ : MinMove) :
    model_limited_compass_nonrigid.admits (ofProgram stayProg) (pairWorld δ) ∧
      ¬ model_limited_compass_nonrigid.Solves (ofProgram stayProg) (pairWorld δ) := by
  refine ⟨rfl, ?_⟩
  obtain ⟨δ, hδ⟩ := δ
  intro hsol
  change _ ∧ (if (readingsAt δ).events then
    (readingsAt δ).ev.solves 2 (PlaneUniformProgram.run (progAt stayProg δ) 2)
      ⟨2, ⟨pairStart, 0⟩⟩ else _) at hsol
  have hs := hsol.2
  rw [ite_eq_left (show (readingsAt δ).events from ⟨rfl, rfl⟩)] at hs
  let alg : PlaneAlgo (axes_nonrigid δ) 2 :=
    (PlaneUniformProgram.run (progAt stayProg δ) 2).at 0
  let c0 := PlaneInstance.initialConf (axes_nonrigid δ) alg (rfl : 2 = 2) ⟨pairStart, 0⟩
  let adv : PlaneAdv 2 := ⟨fun _ => idFrame, fun _ => 1⟩
  let ex : Common.Execution (PlaneAlgo.system (axes_nonrigid δ) alg)
      (PlaneAlgo.algorithm (axes_nonrigid δ) alg) :=
    { conf := fun t => Nat.rec c0 (fun _ c => Common.step (PlaneAlgo.system (axes_nonrigid δ) alg)
        (PlaneAlgo.algorithm (axes_nonrigid δ) alg) Set.univ adv c) t
      sched := fun _ => Set.univ
      adv := fun _ => adv
      step_eq := fun _ => rfl }
  let r : PlaneEventRun (axes_nonrigid δ) alg := roundRun ex (planePaths (axes_nonrigid δ) alg)
  have hfair : r.Fair := roundRun_fair ex
    (planePaths_plain (PlaneAlgo.noKeep_of_axes _ rfl)) (by norm_num)
    (fun a t => ⟨t, le_rfl, trivial⟩)
  have hpos : ∀ t i, r.posAt t i = pairStart i := by
    intro t i
    refine ((ERun.pos_const r ?_ ?_ t) i).1.trans rfl
    · intro a cf i st
      refine (congrArg (fun D : P => stopPoint (cf i).1 D (PlaneAdv.travel (n := 2) a i) δ)
        (Frame.toGlobal_toLocal (PlaneAdv.frames (n := 2) a i) (cf i).1)).trans ?_
      exact stop_self _ _ _
    · intro x z h
      have h' : (show P from z) ∈ segment ℝ (show P from x) (show P from x) := h
      rw [segment_same] at h'
      exact h'
  have hadm : (parts_nonrigid δ).eventAdmitted (axes_nonrigid δ) c0 r
      ⟨∅, fun _ => 0, fun i hi => absurd hi (Set.notMem_empty i)⟩ := by
    refine (Compose.Parts.eventAdmitted_of_none _ rfl _ _ _ _).mpr ⟨rfl, ?_, ?_, ?_, ?_⟩
    · exact PlaneUnit.withUnit_intro (fun _ _ => mem_compassFrames_similarity.mpr rfl)
        (fun _ _ => rfl)
    · exact Common.AtMostFaulty.empty _
    · exact fun i _ _ T => hfair i T
    · exact fun i t ht =>
        absurd ⟨t, ht⟩ (PlaneEventRun.not_halts (PlaneAlgo.noHalt_of_axes _ rfl) r i)
  obtain ⟨T, p, hp⟩ : ∃ T p, ∀ t ≥ T, ∀ i, r.posAt t i = p := hs rfl r _ hadm
  have h01 : pairStart 0 = pairStart 1 :=
    ((hpos T 0).symm.trans (hp T le_rfl 0)).trans ((hp T le_rfl 1).symm.trans (hpos T 1))
  have h := congrArg (fun q : P => q 0) h01
  simp [pairStart] at h

/-! ## The rows -/

/-- One program without colours gathers every team, for every `δ > 0`. -/
theorem claim :
    ClaimT model_limited_compass_nonrigid Bound.finite (Bound.atMost (fun _ => 0)) Bound.finite
      Bound.finite :=
  ⟨flNonRigid, 0, ⟨pairWorld ⟨1, one_pos⟩, rfl, trivial⟩, fun _ _ => le_of_eq rfl, trivial,
    trivial, fun w _ => fl_solves w⟩

/-- **Row `obligation_Flocchini2005Limited_limited_compass_0`** over the model with any minimum
distance `δ > 0`. -/
theorem obligation_Flocchini2005Limited_limited_compass_0_nonrigid :
    Claims.gathering.obligation_Flocchini2005Limited_limited_compass_0
      (M := model_limited_compass_nonrigid)
      (hassumptions := model_limited_compass_nonrigid_assumptions) := claim

/-- **Row `obligation_optimal_colours_limited_compass`** over the model with any minimum distance
`δ > 0`. -/
theorem obligation_optimal_colours_limited_compass_nonrigid :
    Claims.gathering.obligation_optimal_colours_limited_compass
      (M := model_limited_compass_nonrigid)
      (hassumptions := model_limited_compass_nonrigid_assumptions) :=
  ⟨claim, fun _ _ ⟨w, hw⟩ _ => ⟨w, hw, Nat.zero_le _⟩⟩

end MobilityMatters.Survey.Gathering.LimitedCompassNonRigid
