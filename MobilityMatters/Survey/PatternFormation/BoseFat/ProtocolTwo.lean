module

public import MobilityMatters.Survey.PatternFormation.BoseFat.Protocol

@[expose] public section

/-!
# [Bose2020Fat] Phase 1 repaired: leader choice and end of the phase that hidden robots cannot fake

Hub task 6920 (design).  **This is our own repaired program, not the printed one**; no survey row
is booked here.  It revises the Phase 1 rule and the dispatcher of `BoseFat/Protocol` (which stays
as it is), for which `phaseOne_unique`, `phaseOne_two`, `phaseOne_many` (hub tasks 3011-3013) are
false.  The model is not changed: frames are still re-chosen at every *Look*.

* **(A) Direction of the unique leftmost robot** (`becomeLeaderTwo`).  The paper moves "'down'
  according to its local coordinate system" (App. A.1, proof of Thm 3, Case 1, p. 11), which needs
  a vertical orientation that persists between *Looks*.  Here the robot first makes a free column of
  width `2`, then moves to the side whose largest slope is smaller.  A robot of extreme slope is
  always in sight (`sees_extreme_slope`), so hidden robots do not change the choice, and moving up
  lowers every slope, so the choice does not change back.
* **(B) End of Phase 1** (`lineFiveTwo`).  Line 5 of Algorithm 1 (p. 4) is read only by a robot
  that itself has light `terminal` and sees its partner on its own line.
* **(C) Alignment** (`phaseOneTwo`).  Lines 24-26 of Algorithm 2 (p. 5) let a `terminal` robot
  leave the column while its neighbour there is still `off`; that neighbour then stays `off` for
  ever (five robots in one column).  Here a robot aligns to the left only when it is alone on its
  line.

| Source | Lean declarations | Status |
| --- | --- | --- |
| Bose2020Fat App. A.1 Thm 3 proof p.11, `BecomeLeader` | `slopeAt`, `steepUp`, `steepDown`, `leaderReady`, `climb`, `becomeLeaderTwo` | DEFINED (our repair (A)) |
| Bose2020Fat Algorithm 2 p.5 | `phaseOneTwo` | DEFINED (our repairs (A), (C)) |
| Bose2020Fat Algorithm 1 p.4 | `lineFiveTwo`, `phaseTwoRouteTwo`, `dispatchTwo`, `runRuleTwo`, `programTwo` | DEFINED (our repair (B)) |
| the new line 5 implies the old one | `lineFive_of_lineFiveTwo` | PROVED |
| exactness of (A) | `sees_min_right`, `sees_extreme_height`, `sees_extreme_slope` | PROVED |
| sight inside and between batches (§3.3.1 p.6) | `sees_mate`, `sees_facing` | PROVED |
| Bose2020Fat Thm 3 p.11 | `PhaseOneUniqueTwo` | STATED ONLY; `phaseOneUnique_of`, `Obligations.unique` PROVED (CONDITIONAL: obligations 1, 3-7) |
| Bose2020Fat Thm 4 p.11 | `PhaseOneTwoTwo` | STATED ONLY; `phaseOneTwo_of` PROVED (CONDITIONAL: obligations 1, 2, 8-10) |
| Bose2020Fat Thm 5 p.13 | `PhaseOneManyTwo` | STATED ONLY; `phaseOneMany_of` PROVED (CONDITIONAL: obligations 1, 2, 8-10) |
| Bose2020Fat Thm 6 p.14 | `PhaseTwoTwo` | STATED ONLY |
| Bose2020Fat Thm 7 p.18 | `StageTwoTwo` | STATED ONLY |
| every state of a run from a start has only fresh *Looks* | `Fresh`, `fresh_run` | PROVED |
| Bose2020Fat Thm 1 p.4, sufficiency | `exists_fat_programTwo_of` | PROVED (CONDITIONAL: the ten obligations, `PhaseTwoTwo`, `StageTwoTwo`) |
| what Stage 2 may read | `stageTwo_quiet` | PROVED (CONDITIONAL: `SeesSomeLeft`) |

**Correction of 24 Dec 2026** (coordinator, after hub tasks 6927, 6929, 6931): the first version of
`UniqueStep`, `PairStep`, `PhaseTwoTwo` and `StageTwoTwo` was refuted in Lean, because a held *Look*
taken at another position was allowed.  `UniqueInv` now has the fields `fat` and `fresh`, `PairInv` has
`fresh`, and the last two statements have the premise `Fresh (g 0)`.  The program is unchanged.

**Proof tasks (flat; none depends on another).**
1. `SeesSomeLeft`; 2. `SeesNearRight` (geometry: first blocker along a segment that starts at the
extreme point of the observer; tangent discs are avoided by moving the aim slightly).
3. `UniqueStep`; 4. `UniqueClears`; 5. `UniqueTurns`; 6. `UniqueClimbs`; 7. `UniqueStops`
(one leftmost robot).  8. `PairStep`; 9. `PairLights`; 10. `PairAdvances` (two or more).
The run obligations take the geometric facts as hypotheses.

**What Phase 2 (hub task 3014) may read.**  The first robots that run `p2` are the two terminal
robots, both of which know the axis `L` and see the whole second batch (`sees_facing`).  Any other
robot runs `p2` only when it has or sees a Phase 2 colour.  When the robot with light `switchOff` is
level with the first batch, one of the two robots there does not see it (paper, p. 15, `r₁¹`);
if that robot is already `off` it runs Phase 1 again.  So `p2` must let the first batch keep its
Phase 2 light until it sees the `switchOff` robot level with it or to its left.

**What Stage 2 (hub task 3015) may read.**  As in `Protocol`: an `off` robot that sees neither
`leader` nor `done` stays as long as some robot is strictly to its left (`stageTwo_quiet`), so `s2`
must keep the leader strictly leftmost while an `off` robot exists.

**Tests** (evidence, not proof; notes of hub task 6920): the three refuting runs, exhaustive ASYNC
runs of Phase 1 for 3 to 6 robots and a column of 7, Phase 1 with a concrete Phase 2 for 3 to 5 robots, and the
inductiveness of `UniqueInv` and `PairInv` from random states.  Stage 2 was not run as a program.
-/

namespace MobilityMatters.Survey.PatternFormation.BoseFat.Two

open MobilityMatters.Common MobilityMatters.Plane
open MobilityMatters.Assemble.Plane MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Assemble.Plane.OpaqueEventAbs MobilityMatters.Assemble.Plane.FatEventAbs
open Classical

noncomputable section

/-! ## The repaired rules -/

/-- The slope at which the robot sees `q`: height difference over horizontal distance. -/
def slopeAt {n : ℕ} (v : FView n) (q : P × Fin 10) : ℝ := (q.1 0 - v.own 0) / |q.1 1 - v.own 1|

/-- The largest slope upwards over the robots in sight. -/
def steepUp {n : ℕ} (v : FView n) : ℝ :=
  if h : (lights v).Nonempty then (lights v).sup' h (slopeAt v) else 0

/-- The largest slope downwards over the robots in sight. -/
def steepDown {n : ℕ} (v : FView n) : ℝ :=
  if h : (lights v).Nonempty then (lights v).sup' h (fun q => -slopeAt v q) else 0

/-- Every robot in sight is at vertical distance at least `4` (two paper units) on one side. -/
def leaderReady {n : ℕ} (v : FView n) : Prop :=
  (∀ q ∈ lights v, v.own 0 + 4 ≤ q.1 0) ∨ ∀ q ∈ lights v, q.1 0 + 4 ≤ v.own 0

/-- One vertical move of length at least `1` with light `c`, to the side whose largest slope is
smaller (local *down* on a tie), past all robots in sight. -/
def climb {n : ℕ} (v : FView n) (c : Fin 10) : Fin 10 × P :=
  if steepUp v < steepDown v then (c, pt2 (max (topY v + 4) (v.own 0 + 1)) (v.own 1))
  else (c, pt2 (min (bottomY v - 4) (v.own 0 - 1)) (v.own 1))

/-- **BecomeLeader of a unique leftmost robot, repaired**: make a free column of width `2`, turn
`leader` when `leaderReady`, otherwise `climb`. -/
def becomeLeaderTwo {n : ℕ} (v : FView n) : Fin 10 × P :=
  if minX v < v.own 1 + 2 then (off, pt2 (v.own 0) (minX v - 2))
  else if leaderReady v then (leader, v.own)
  else climb v off

/-- **Phase 1, repaired**: `phaseOne` of `Protocol` except for the unique leftmost robot (A) and for
a `terminal` robot that is not alone on its line and sees neither `interior` nor `terminal` there,
which stays (C). -/
def phaseOneTwo (F : Multiset P) {n : ℕ} (v : FView n) : Fin 10 × P :=
  if light v = off ∧ firstBatch v ∧ aloneInBatch v then becomeLeaderTwo v
  else if light v = terminal ∧ ¬ aloneInBatch v ∧ ¬ onLineWith v interior ∧
      ¬ onLineWith v terminal then stay v
  else phaseOne F v

/-- **Line 5 of Algorithm 1, repaired** (B): the robot itself is one of the two `terminal` robots of
the first batch in sight. -/
def lineFiveTwo (F : Multiset P) {n : ℕ} (v : FView n) : Prop :=
  light v = terminal ∧ ∃ b ∈ lights v, b.1 1 = v.own 1 ∧ b.2 = terminal ∧
    (∀ q ∈ lights v, q ≠ b → v.own 1 + gapD F ≤ q.1 1) ∧
    ∀ q ∈ lights v, ∀ q' ∈ lights v, q ≠ b → q' ≠ b →
      (∀ r ∈ lights v, r ≠ b → q.1 1 ≤ r.1 1) → (∀ r ∈ lights v, r ≠ b → q'.1 1 ≤ r.1 1) →
      q.2 = q'.2

/-- Lines 5 and 7 of Algorithm 1 with the repaired line 5. -/
def phaseTwoRouteTwo (F : Multiset P) {n : ℕ} (v : FView n) : Prop :=
  lineFiveTwo F v ∨ phaseTwoColour (light v) ∨ ∃ q ∈ lights v, phaseTwoColour q.2

/-- **The repaired dispatcher**, with Phase 2 `p2` and Stage 2 `s2` as parameters. -/
def dispatchTwo (p2 s2 : PatternRule) (F : Multiset P) : Rule 0 := fun v =>
  if stageTwoRoute v then s2 F v
  else if phaseTwoRouteTwo F v then p2 F v
  else phaseOneTwo F v

/-- The rule that `n` robots run. -/
def runRuleTwo {n : ℕ} (p2 s2 : PatternRule) (F : Multiset P) : Rule n :=
  fun v => dispatchTwo p2 s2 F (reindexPlaneView (a := .both) (j := 0) v)

/-- The repaired uniform ten-colour program. -/
def programTwo (p2 s2 : PatternRule) : PlaneUniformProgram Models.axes_fat_lights where
  c := 10
  init := idleState Models.axes_fat_lights.memory
  initLight := off
  compute := fun F v => (idleState Models.axes_fat_lights.memory,
    (dispatchTwo p2 s2 F v).1, (dispatchTwo p2 s2 F v).2)

/-- The abstract rule of `programTwo` is `runRuleTwo`. -/
theorem ruleOf_programTwo (p2 s2 : PatternRule) (n : ℕ) (F : Multiset P) :
    ruleOfF (((programTwo p2 s2).run n).at F) = runRuleTwo p2 s2 F := rfl

/-- The repaired line 5 is a special case of the printed one. -/
theorem lineFive_of_lineFiveTwo {F : Multiset P} {n : ℕ} {v : FView n} (h : lineFiveTwo F v) :
    lineFive F v := by
  obtain ⟨hl, b, hb, hbx, hbt, hgap, hcol⟩ := h
  have hne : b.1 ≠ v.own := by
    have := hb; simp only [lights, Finset.mem_filter] at this; exact this.2
  have hin : ∀ q ∈ allLights v, q ≠ (v.own, light v) → q ∈ lights v := fun q hq hqa =>
    (Finset.mem_insert.1 hq).resolve_left hqa
  have hout : ∀ q ∈ lights v, q ≠ (v.own, light v) := fun q hq he => by
    simp only [lights, Finset.mem_filter] at hq; exact hq.2 (by rw [he])
  refine ⟨(v.own, light v), Finset.mem_insert_self _ _, b, Finset.mem_insert_of_mem hb,
    fun he => hne (by rw [← he]), hbx.symm, hl, hbt, fun q hq h1 h2 => hgap q (hin q hq h1) h2,
    fun q hq q' hq' h1 h2 h1' h2' hm hm' => hcol q (hin q hq h1) q' (hin q' hq' h1') h2 h2'
      (fun r hr hrb => hm r (Finset.mem_insert_of_mem hr) (hout r hr) hrb)
      (fun r hr hrb => hm' r (Finset.mem_insert_of_mem hr) (hout r hr) hrb)⟩

/-! ## Sight: what hidden robots cannot fake -/

/-- **The outer tangent is free.**  If a unit direction `u` supports both `i` and `j` against every
third robot and no third centre lies between them, the segment displaced by `u` shows `j` to `i`. -/
theorem sees_of_support {n : ℕ} {c : Config n} {i j : Fin n} (u : P) (hu : ‖u‖ = 1)
    (h : ∀ l, l ≠ i → l ≠ j → inner ℝ u (c l) ≤ inner ℝ u (c i) ∧
      inner ℝ u (c l) ≤ inner ℝ u (c j) ∧ c l ∉ segment ℝ (c i) (c j)) :
    SeesFatBoundary c i j := by
  refine ⟨c i + u, by simp [hu], c j + u, by simp [hu], fun l hi hj =>
    Set.eq_empty_iff_forall_notMem.mpr ?_⟩
  rintro x ⟨⟨a, b, ha, hb, hab, rfl⟩, hx⟩
  obtain ⟨h1, h2, h3⟩ := h l hi hj
  set w : P := a • c i + b • c j - c l with hw
  have e : a • (c i + u) + b • (c j + u) - c l = u + w := by
    have : a • u + b • u = u := by rw [← add_smul, hab, one_smul]
    rw [hw, smul_add, smul_add]
    calc _ = (a • u + b • u) + (a • c i + b • c j - c l) := by abel
      _ = _ := by rw [this]
  rw [Metric.mem_closedBall, dist_eq_norm, e] at hx
  have hin : 0 ≤ inner ℝ u w := by
    rw [hw, inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right]
    have e1 : inner ℝ u (c l) = a * inner ℝ u (c l) + b * inner ℝ u (c l) := by
      rw [← add_mul, hab, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]
  have hsq := norm_add_sq_real u w
  have hle : ‖u + w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (u + w)]
  rw [hu] at hsq
  have hw0 : ‖w‖ = 0 := by nlinarith [norm_nonneg w, sq_nonneg ‖w‖]
  have : c l = a • c i + b • c j := (sub_eq_zero.1 (norm_eq_zero.1 hw0)).symm
  exact h3 ⟨a, b, ha, hb, hab, this.symm⟩

/-- The inner product of the plane in coordinates. -/
theorem inner_eq (u x : P) : inner ℝ u x = u 0 * x 0 + u 1 * x 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

/-- A point `pt2 y x` with `y ^ 2 + x ^ 2 = 1` has norm `1`. -/
theorem norm_pt2 {y x : ℝ} (h : y ^ 2 + x ^ 2 = 1) : ‖pt2 y x‖ = 1 := by
  have : ‖pt2 y x‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simpa [pt2] using h
  nlinarith [norm_nonneg (pt2 y x)]

/-- A point of a segment in coordinates, with one parameter for both. -/
theorem mem_segment_coord {p q x : P} (h : x ∈ segment ℝ p q) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ (∀ k, x k = p k + s * (q k - p k)) := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := h
  refine ⟨b, hb, by linarith, fun k => ?_⟩
  have : a = 1 - b := by linarith
  subst this
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- Points of the plane with equal coordinates are equal. -/
theorem ext2 {p q : P} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext k; fin_cases k <;> assumption

/-- The leftmost other robot is in sight of a robot strictly to the left of it. -/
theorem sees_min_right {n : ℕ} {c : Config n} (hc : Function.Injective c) {i j : Fin n}
    (hij : c i 1 < c j 1) (h : ∀ l, l ≠ i → c j 1 ≤ c l 1) : SeesFatBoundary c i j := by
  refine sees_of_support (pt2 0 (-1)) (norm_pt2 (by norm_num)) fun l hi hj => ?_
  have hl := h l hi
  refine ⟨?_, ?_, fun hs => ?_⟩
  · simp only [inner_eq, pt2]; norm_num; linarith
  · simp only [inner_eq, pt2]; norm_num; linarith
  · obtain ⟨s, h0, h1, hx⟩ := mem_segment_coord hs
    have e := hx 1
    have : s = 1 := by nlinarith
    subst this
    exact hj (hc (ext2 (by linarith [hx 0]) (by linarith)))

/-- When every other robot is on the side `-d` of the horizontal line of `i`, the nearest height is
in sight (`d = 1`: all below, the topmost; `d = -1`: all above, the lowest). -/
theorem sees_extreme_height {n : ℕ} {c : Config n} (hc : Function.Injective c) {i j : Fin n}
    {d : ℝ} (hd : d = 1 ∨ d = -1) (hij : d * c j 0 < d * c i 0)
    (h : ∀ l, l ≠ i → d * c l 0 ≤ d * c j 0) : SeesFatBoundary c i j := by
  refine sees_of_support (pt2 d 0) (norm_pt2 (by rcases hd with rfl | rfl <;> norm_num))
    fun l hi hj => ?_
  have hl := h l hi
  refine ⟨?_, ?_, fun hs => ?_⟩
  · simp only [inner_eq, pt2]; simp; linarith
  · simp only [inner_eq, pt2]; simp; linarith
  · obtain ⟨s, h0, h1, hx⟩ := mem_segment_coord hs
    have e : d * c l 0 = d * c i 0 + s * (d * c j 0 - d * c i 0) := by rw [hx 0]; ring
    have : s = 1 := by nlinarith
    subst this
    exact hj (hc (ext2 (by linarith [hx 0]) (by linarith [hx 1])))

/-- Two robots of the first batch with nobody between them see each other. -/
theorem sees_mate {n : ℕ} {c : Config n} {i j : Fin n} (hij : c j 1 = c i 1)
    (h : ∀ l, c i 1 ≤ c l 1) (hb : ∀ l, l ≠ i → l ≠ j → c l ∉ segment ℝ (c i) (c j)) :
    SeesFatBoundary c i j := by
  refine sees_of_support (pt2 0 (-1)) (norm_pt2 (by norm_num)) fun l hi hj => ⟨?_, ?_, hb l hi hj⟩
  · simp only [inner_eq, pt2]; norm_num; exact h l
  · simp only [inner_eq, pt2]; norm_num; rw [hij]; exact h l

/-- **A robot of extreme slope is in sight.**  When every other robot is strictly to the right of
`i`, some robot in sight of `i` has the largest slope over *all* robots (`d = 1`: upwards;
`d = -1`: downwards). -/
theorem sees_extreme_slope {n : ℕ} {c : Config n} (hc : Function.Injective c)
    {i : Fin n} {d : ℝ} (hd : d = 1 ∨ d = -1)
    (hr : ∀ l, l ≠ i → c i 1 < c l 1) (hn : ∃ l, l ≠ i) :
    ∃ j, j ≠ i ∧ SeesFatBoundary c i j ∧ ∀ l, l ≠ i →
      d * (c l 0 - c i 0) / (c l 1 - c i 1) ≤ d * (c j 0 - c i 0) / (c j 1 - c i 1) := by
  let σ : Fin n → ℝ := fun l => d * (c l 0 - c i 0) / (c l 1 - c i 1)
  let S := Finset.univ.filter fun l => l ≠ i
  have hS : S.Nonempty := by obtain ⟨l, hl⟩ := hn; exact ⟨l, by simp [S, hl]⟩
  obtain ⟨m, hm, hmax⟩ := S.exists_max_image σ hS
  let T := S.filter fun l => σ l = σ m
  obtain ⟨j, hj, hmin⟩ := T.exists_min_image (fun l => c l 1) ⟨m, by simp [T, hm]⟩
  have hjS : j ≠ i := by simp only [T, S, Finset.mem_filter] at hj; exact hj.1.2
  have hjm : σ j = σ m := by simp only [T, Finset.mem_filter] at hj; exact hj.2
  have hle : ∀ l, l ≠ i → σ l ≤ σ j := fun l hl => hjm ▸ hmax l (by simp [S, hl])
  have hxj : 0 < c j 1 - c i 1 := sub_pos.2 (hr j hjS)
  -- the unit normal of the direction to `j`, on the outer side
  set A := c j 1 - c i 1 with hA
  set B := c j 0 - c i 0 with hB
  set r := Real.sqrt (A ^ 2 + B ^ 2) with hrdef
  have hpos : 0 < A ^ 2 + B ^ 2 := by positivity
  have hr0 : 0 < r := Real.sqrt_pos.2 hpos
  have hr2 : r ^ 2 = A ^ 2 + B ^ 2 := Real.sq_sqrt hpos.le
  have hd2 : d ^ 2 = 1 := by rcases hd with rfl | rfl <;> norm_num
  have hu : ‖pt2 (d * A / r) (-(d * B) / r)‖ = 1 := by
    refine norm_pt2 ?_
    have : (d * A / r) ^ 2 + (-(d * B) / r) ^ 2 = d ^ 2 * (A ^ 2 + B ^ 2) / r ^ 2 := by
      field_simp
    rw [this, hd2, hr2, one_mul, div_self hpos.ne']
  refine ⟨j, hjS, sees_of_support _ hu fun l hli hlj => ?_, hle⟩
  have hxl : 0 < c l 1 - c i 1 := sub_pos.2 (hr l hli)
  have hs : d * (c l 0 - c i 0) * A ≤ d * B * (c l 1 - c i 1) := by
    have := hle l hli
    simp only [σ] at this
    rwa [div_le_div_iff₀ hxl hxj] at this
  have key : d * A / r * c l 0 + -(d * B) / r * c l 1 ≤
      d * A / r * c i 0 + -(d * B) / r * c i 1 := by
    have e : d * A / r * c i 0 + -(d * B) / r * c i 1 -
        (d * A / r * c l 0 + -(d * B) / r * c l 1) =
        (d * B * (c l 1 - c i 1) - d * (c l 0 - c i 0) * A) / r := by field_simp; ring
    have : 0 ≤ (d * B * (c l 1 - c i 1) - d * (c l 0 - c i 0) * A) / r :=
      div_nonneg (by linarith) hr0.le
    linarith
  have key2 : d * A / r * c j 0 + -(d * B) / r * c j 1 =
      d * A / r * c i 0 + -(d * B) / r * c i 1 := by
    have e1 : c j 0 = c i 0 + B := by rw [hB]; ring
    have e2 : c j 1 = c i 1 + A := by rw [hA]; ring
    rw [e1, e2]; field_simp; ring
  refine ⟨by simpa [inner_eq, pt2] using key, by
    simpa [inner_eq, pt2] using key.trans key2.ge, fun hseg => ?_⟩
  obtain ⟨s, h0, h1, hx⟩ := mem_segment_coord hseg
  have hs0 : 0 < s := by
    rcases h0.lt_or_eq with h | h
    · exact h
    · exfalso; rw [← h] at hx; linarith [hx 1]
  have hσ : σ l = σ j := by
    simp only [σ]
    have e0 : c l 0 - c i 0 = s * B := by rw [hx 0]; ring
    have e1 : c l 1 - c i 1 = s * A := by rw [hx 1]; ring
    rw [e0, e1, ← hB, ← hA]; field_simp
  have := hmin l (by simp [T, S, hli, hσ, hjm])
  have e1 : c l 1 = c i 1 + s * A := by rw [hx 1]
  have hs1 : s = 1 := by nlinarith
  subst hs1
  exact hlj (hc (ext2 (by rw [hx 0]; ring) (by rw [hx 1]; ring)))

/-- **Facing batches see each other**: nobody between their columns, more than `2` apart. -/
theorem sees_facing {n : ℕ} {c : Config n} (hc : FatConfig c) {i j : Fin n}
    (hij : c i 1 + 2 < c j 1) (h : ∀ l, c l 1 ≤ c i 1 ∨ c j 1 ≤ c l 1) :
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
  rcases h l with hl | hl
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

/-- **Obligation 1.**  A robot with some robot strictly to its left sees one.  (First blocker along a
segment from the leftmost point of the observer into the open half-plane to its left, which only
discs of robots strictly to the left meet.) -/
def SeesSomeLeft : Prop := ∀ (n : ℕ) (c : Config n) (i : Fin n), FatConfig c →
  (∃ j, c j 1 < c i 1) → ∃ j, c j 1 < c i 1 ∧ SeesFatBoundary c i j

/-- **Obligation 2.**  When the first batch is `{a, b}` and some robot is at horizontal distance
less than `G` to the right of it, `a` sees such a robot (`G > 2`).  So the test of `lineFiveTwo` is
exact.  (First blocker inside the open strip between the two columns.) -/
def SeesNearRight : Prop := ∀ (n : ℕ) (c : Config n) (a b : Fin n) (G : ℝ), FatConfig c → 2 < G →
  a ≠ b → c a 1 = c b 1 → (∀ i, c a 1 ≤ c i 1) → (∀ i, c i 1 = c a 1 → i = a ∨ i = b) →
  (∃ j, c a 1 < c j 1 ∧ c j 1 < c a 1 + G) →
  ∃ j, c a 1 < c j 1 ∧ c j 1 < c a 1 + G ∧ SeesFatBoundary c a j

/-! ## What an `off` robot does when it does not see the leader -/

/-- The agreed coordinate in a one-axis frame of scale `1` is a translate of the global one. -/
theorem toLocal_axis {Fr : Frame} (h0 : Fr.R 0 1 = 0) (h1 : Fr.R 1 1 = 1) (hs : Fr.scale = 1)
    (x : P) : Fr.toLocal x 1 = x 1 - Fr.origin 1 := by
  have h := congrFun (congrFun Fr.orthogonal 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two, h0, h1] at h
  simp [Frame.toLocal, h, h1, hs]

/-- The lights in the view that the program reads. -/
theorem mem_lights {n : ℕ} {Fr : Frame} {cf : OSnap n (Fin 10)} {i : Fin n} {q : P × Fin 10} :
    q ∈ lights (reindexPlaneView (a := .both) (j := 0) (oview .unlimited (fatSight n) Fr cf i)) ↔
      (∃ j, j ≠ i ∧ SeesFatBoundary (fun l => (cf l).1) i j ∧
        q = (Fr.toLocal (cf j).1, (cf j).2)) ∧ q.1 ≠ Fr.toLocal (cf i).1 := by
  have hs : ∀ j, j ∈ inSight .unlimited (fatSight n) cf i ↔
      j ≠ i ∧ SeesFatBoundary (fun l => (cf l).1) i j := fun j => by
    simp only [inSight, sightRobots, visibleRobots, MobilityMatters.Plane.Visibility.Sees,
      SeesUnlimited, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
    exact Iff.rfl
  have hm := mem_othersLights .unlimited (fatSight n) Fr cf i q
  have e : q ∈ lights (reindexPlaneView (a := .both) (j := 0)
      (oview .unlimited (fatSight n) Fr cf i)) ↔
      q ∈ (oview .unlimited (fatSight n) Fr cf i).othersLights ∧ q.1 ≠ Fr.toLocal (cf i).1 :=
    Finset.mem_filter
  rw [e, hm]
  constructor
  · rintro ⟨h | ⟨j, hj, h⟩, hne⟩
    · exact absurd (by rw [h]) hne
    · exact ⟨⟨j, ((hs j).1 hj).1, ((hs j).1 hj).2, h⟩, hne⟩
  · rintro ⟨⟨j, h1, h2, h⟩, hne⟩
    exact ⟨Or.inr ⟨j, (hs j).2 ⟨h1, h2⟩, h⟩, hne⟩

/-- **What Stage 2 may rely on**: an `off` robot with some robot strictly to its left, in a
configuration whose lights are all `off`, `leader` or `done`, runs `s2` or stays. -/
theorem stageTwo_quiet (hG : SeesSomeLeft) (p2 s2 : PatternRule) (F : Multiset P) {n : ℕ}
    {Fr : Frame} (h0 : Fr.R 0 1 = 0) (h1 : Fr.R 1 1 = 1) (hs : Fr.scale = 1)
    {cf : OSnap n (Fin 10)} {i : Fin n} (hfat : FatConfig fun l => (cf l).1)
    (hleft : ∃ j, (cf j).1 1 < (cf i).1 1) (hi : (cf i).2 = off)
    (hl : ∀ j, (cf j).2 = off ∨ (cf j).2 = leader ∨ (cf j).2 = done) :
    let v := reindexPlaneView (a := .both) (j := 0) (oview .unlimited (fatSight n) Fr cf i)
    runRuleTwo p2 s2 F (oview .unlimited (fatSight n) Fr cf i) = s2 F v ∨
      runRuleTwo p2 s2 F (oview .unlimited (fatSight n) Fr cf i) = stay v := by
  intro v
  show dispatchTwo p2 s2 F v = _ ∨ dispatchTwo p2 s2 F v = _
  have hlv : light v = off := hi
  by_cases hst : stageTwoRoute v
  · left; simp only [dispatchTwo, ite_eq_left hst]
  right
  have hoff : ∀ q ∈ lights v, q.2 = off := fun q hq => by
    obtain ⟨⟨j, -, -, rfl⟩, -⟩ := mem_lights.1 hq
    rcases hl j with h | h | h
    · exact h
    · exact absurd (Or.inr (Or.inr (Or.inl ⟨_, hq, h⟩))) hst
    · exact absurd (Or.inr (Or.inr (Or.inr ⟨_, hq, h⟩))) hst
  have hcol : ¬ phaseTwoColour off := by unfold phaseTwoColour; decide
  have h2 : ¬ phaseTwoRouteTwo F v := by
    rintro (⟨h, -⟩ | h | ⟨q, hq, h⟩)
    · rw [hlv] at h; exact absurd h (by decide)
    · rw [hlv] at h; exact hcol h
    · rw [hoff q hq] at h; exact hcol h
  obtain ⟨j, hj, hsee⟩ := hG n _ i hfat hleft
  have hfb : ¬ firstBatch v := fun hf => by
    have hlt : Fr.toLocal (cf j).1 1 < Fr.toLocal (cf i).1 1 := by
      rw [toLocal_axis h0 h1 hs, toLocal_axis h0 h1 hs]; linarith
    have hmem : (Fr.toLocal (cf j).1, (cf j).2) ∈ lights v :=
      mem_lights.2 ⟨⟨j, fun e => by rw [e] at hj; exact lt_irrefl _ hj, hsee, rfl⟩,
        fun e => by simp only at e; rw [e] at hlt; exact lt_irrefl _ hlt⟩
    exact absurd (hf _ hmem) (not_le.2 hlt)
  have hint : ¬ onLineWith v interior := by
    rintro ⟨q, hq, -, h⟩
    rw [hoff q hq] at h; exact absurd h (by decide)
  have hter : ¬ (off : Fin 10) = terminal := by decide
  simp only [dispatchTwo, ite_eq_right hst, ite_eq_right h2, phaseOneTwo, phaseOne, hlv, hfb, hint, hter,
    false_and, and_false, ite_false, ite_true]

/-! ## Held actions and the invariants -/

/-- The light a robot has once its pending *Compute*, if any, is done. -/
def heldLight {n : ℕ} (rule : Rule n) (g : GS n (Fin 10)) (i : Fin n) : Fin 10 :=
  match g.ph i with
  | .looked fr _ cf => (rule (oview .unlimited (fatSight n) fr cf i)).1
  | _ => g.lt i

/-- The point a robot is heading for: its destination after a *Look*, its stopping point during a
*Move*, its position when idle. -/
def heldDest {n : ℕ} (rule : Rule n) (g : GS n (Fin 10)) (i : Fin n) : P :=
  match g.ph i with
  | .idle => g.pos i
  | .moving y => y
  | .looked fr _ cf => fr.toGlobal (rule (oview .unlimited (fatSight n) fr cf i)).2

/-- `PendingNoops` in terms of the held light and destination. -/
theorem pendingNoops_iff {n : ℕ} {rule : Rule n} {g : GS n (Fin 10)} :
    PendingNoops rule g ↔ ∀ i, heldLight rule g i = g.lt i ∧ heldDest rule g i = g.pos i := by
  refine forall_congr' fun i => ?_
  unfold heldLight heldDest
  cases g.ph i <;> simp

/-- Every held *Look* was taken at the current position of its robot.  `PendingNoops`, `AtRest` and
`heldDest` do not say this: they compare the destination with `g.pos`, but a *Compute* starts its
move from the position in the snapshot (counterexamples of hub tasks 6927, 6929, 6931).  Every state
of a run from a start configuration has it (`fresh_run`). -/
def Fresh {n : ℕ} (g : GS n (Fin 10)) : Prop :=
  ∀ i Fr τ cf, g.ph i = .looked Fr τ cf → (cf i).1 = g.pos i

theorem fresh_initial {n : ℕ} (c : Config n) : Fresh (initial c) := fun _ _ _ _ h => by
  simp [initial] at h

/-- One event keeps `Fresh`. -/
theorem fresh_gstep {n : ℕ} {rule : Rule n} {g : GS n (Fin 10)} (h : Fresh g)
    (fr : Fin n → Frame) (tr : Fin n → ℝ) (e : Ev n P) :
    Fresh (gstep .unlimited (fatSight n) (.nonRigid 1) rule g fr tr e) := by
  intro j Fr τ cf hj
  rcases e with _ | i | i | ⟨i, x⟩ | i
  · exact h j Fr τ cf hj
  all_goals
    cases hp : g.ph i <;> simp only [gstep, hp] at hj ⊢
    all_goals try split_ifs at hj ⊢
    all_goals
      by_cases hij : j = i
      · subst hij
        first
          | exact h _ _ _ _ hj
          | (simp only [Function.update_self] at hj; cases hj; try rfl)
          | (rw [hp] at hj; cases hj)
      · first
          | exact h _ _ _ _ hj
          | (simp only [Function.update_of_ne hij] at hj ⊢; exact h _ _ _ _ hj)

/-- Every state of a run from a start configuration is `Fresh`. -/
theorem fresh_run {n : ℕ} {rule : Rule n} {g : ℕ → GS n (Fin 10)} {fr : ℕ → Fin n → Frame}
    {tr : ℕ → Fin n → ℝ} {ev : ℕ → Ev n P} (hr : FatRun rule g fr tr ev) {c : Config n}
    (h0 : g 0 = initial c) : ∀ t, Fresh (g t)
  | 0 => h0 ▸ fresh_initial c
  | t + 1 => by rw [hr.step t]; exact fresh_gstep (fresh_run hr h0 t) _ _ _

/-- The robot is at its start with light `c` and nothing pending. -/
def AtRest {n : ℕ} (rule : Rule n) (p : Config n) (g : GS n (Fin 10)) (i : Fin n) (c : Fin 10) :
    Prop :=
  g.pos i = p i ∧ g.lt i = c ∧ heldLight rule g i = c ∧ heldDest rule g i = p i

/-- **Invariant with a unique leftmost robot `a`**, until the leader configuration: the others are
at rest; `a` moves left, or vertically in a free column, or is about to turn `leader`. -/
structure UniqueInv {n : ℕ} (rule : Rule n) (p : Config n) (a : Fin n) (g : GS n (Fin 10)) :
    Prop where
  fat : FatConfig g.pos
  fresh : Fresh g
  left : ∀ i, i ≠ a → p a 1 < p i 1
  others : ∀ i, i ≠ a → AtRest rule p g i off
  light : g.lt a = off
  side : g.pos a 1 ≤ p a 1
  held : (heldLight rule g a = off ∧
      ((heldDest rule g a 0 = g.pos a 0 ∧ heldDest rule g a 1 ≤ g.pos a 1) ∨
        (heldDest rule g a 1 = g.pos a 1 ∧ ∀ i, i ≠ a → g.pos a 1 + 2 ≤ p i 1))) ∨
    (heldLight rule g a = leader ∧ heldDest rule g a = g.pos a ∧
      ((∀ i, i ≠ a → g.pos a 0 + 4 ≤ p i 0) ∨ ∀ i, i ≠ a → p i 0 + 4 ≤ g.pos a 0))

/-- The leftmost robot is idle in a free column. -/
def UniqueCleared {n : ℕ} (rule : Rule n) (p : Config n) (a : Fin n) (g : GS n (Fin 10)) : Prop :=
  UniqueInv rule p a g ∧ g.ph a = .idle ∧ ∀ i, i ≠ a → g.pos a 1 + 2 ≤ p i 1

/-- At `x` the side `d` (`1` up, `-1` down) has the smaller largest slope, over **all** robots. -/
def Prefers {n : ℕ} (d : ℝ) (p : Config n) (a : Fin n) (x : P) : Prop :=
  ∃ m, m ≠ a ∧ ∀ l, l ≠ a →
    d * (p l 0 - x 0) / (p l 1 - x 1) < -(d * (p m 0 - x 0) / (p m 1 - x 1))

/-- The leftmost robot is idle in a free column and will move to the side `d`. -/
def UniqueClimbing {n : ℕ} (rule : Rule n) (p : Config n) (a : Fin n) (d : ℝ)
    (g : GS n (Fin 10)) : Prop :=
  UniqueCleared rule p a g ∧ Prefers d p a (g.pos a)

/-- `m` is a robot of the first batch other than its two ends `a`, `b`. -/
def PairMate {n : ℕ} (p : Config n) (a b m : Fin n) : Prop := m ≠ a ∧ m ≠ b ∧ p m 1 = p a 1

/-- The robots strictly to the right of the first batch. -/
def rightRobots {n : ℕ} (p : Config n) (a : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun i => p a 1 < p i 1

/-- The column where the two terminal robots stop: `(n+3)/2` paper units to the left of the second
batch of the configuration to be reached (never to the right of the start). -/
def goalX {n : ℕ} (F : Multiset P) (p : Config n) (a b : Fin n) : ℝ :=
  if ∃ m, PairMate p a b m then p a 1 - gapD F
  else if h : (rightRobots p a).Nonempty then
    min (p a 1) ((rightRobots p a).inf' h (fun i => p i 1) - gapD F)
  else p a 1

/-- What must hold before the end `e` of the first batch moves: its neighbour in the column is
`interior`; if the batch is only `{a, b}`, both are `terminal`. -/
def Released {n : ℕ} (p : Config n) (a b e : Fin n) (g : GS n (Fin 10)) : Prop :=
  (∀ m, PairMate p a b m →
      (∀ m', PairMate p a b m' → |p m 0 - p e 0| ≤ |p m' 0 - p e 0|) → g.lt m = interior) ∧
    ((¬ ∃ m, PairMate p a b m) → g.lt a = terminal ∧ g.lt b = terminal)

/-- State of an end `e` of the first batch: it moves left on its horizontal line, never past
`goalX`, only once `Released`, and with light `terminal`. -/
structure PairEnd {n : ℕ} (F : Multiset P) (rule : Rule n) (p : Config n) (a b e : Fin n)
    (g : GS n (Fin 10)) : Prop where
  height : g.pos e 0 = p e 0
  low : goalX F p a b ≤ g.pos e 1
  high : g.pos e 1 ≤ p a 1
  light : g.lt e = off ∨ g.lt e = terminal
  held : heldLight rule g e = g.lt e ∨ heldLight rule g e = terminal
  destHeight : heldDest rule g e 0 = p e 0
  destLow : goalX F p a b ≤ heldDest rule g e 1
  destHigh : heldDest rule g e 1 ≤ g.pos e 1
  offStays : heldLight rule g e = off → heldDest rule g e 1 = g.pos e 1
  offStart : g.lt e = off → g.pos e 1 = p a 1
  released : heldDest rule g e 1 < p a 1 → Released p a b e g

/-- **Invariant with two or more leftmost robots**, whose ends are `a` (lowest) and `b` (highest),
until the end of Phase 1. -/
structure PairInv {n : ℕ} (F : Multiset P) (rule : Rule n) (p : Config n) (a b : Fin n)
    (g : GS n (Fin 10)) : Prop where
  fresh : Fresh g
  column : p a 1 = p b 1
  first : ∀ i, p a 1 ≤ p i 1
  order : p a 0 < p b 0
  between : ∀ m, PairMate p a b m → p a 0 < p m 0 ∧ p m 0 < p b 0
  outside : ∀ i, p a 1 < p i 1 → AtRest rule p g i off
  mates : ∀ m, PairMate p a b m → g.pos m = p m ∧ (g.lt m = off ∨ g.lt m = interior) ∧
    (heldLight rule g m = g.lt m ∨ heldLight rule g m = interior) ∧ heldDest rule g m = p m
  endA : PairEnd F rule p a b a g
  endB : PairEnd F rule p a b b g

/-- The lights of the first batch are set. -/
def PairLit {n : ℕ} (F : Multiset P) (rule : Rule n) (p : Config n) (a b : Fin n)
    (g : GS n (Fin 10)) : Prop :=
  PairInv F rule p a b g ∧ g.lt a = terminal ∧ g.lt b = terminal ∧
    ∀ m, PairMate p a b m → g.lt m = interior

/-- Distance to `goalX` in units, plus the number of columns `p j 1 - (n+3)` still to the left: a
move of an aligned end is at least `1` or ends in such a column. -/
def endRank {n : ℕ} (F : Multiset P) (p : Config n) (a b : Fin n) (x : ℝ) : ℕ :=
  ⌈x - goalX F p a b⌉₊ + (Finset.univ.filter fun j => p j 1 - gapD F < x).card

/-- The progress measure of the two ends; an alignment gains `1`, a gap move at least `2`. -/
def pairRank {n : ℕ} (F : Multiset P) (p : Config n) (a b : Fin n) (g : GS n (Fin 10)) : ℕ :=
  2 * (endRank F p a b (g.pos a 1) + endRank F p a b (g.pos b 1)) +
    if g.pos a 1 = g.pos b 1 then 0 else 1

/-! ## The obligations about runs -/

/-- A run of the repaired program with a start configuration `p` of the class of the row. -/
structure Setting {n : ℕ} (p2 s2 : PatternRule) (F : Multiset P) (p : Config n)
    (g : ℕ → GS n (Fin 10)) (fr : ℕ → Fin n → Frame) (tr : ℕ → Fin n → ℝ) (ev : ℕ → Ev n P) :
    Prop where
  card : F.card = n
  three : 3 ≤ n
  inj : Function.Injective p
  fat : FatConfig p
  run : FatRun (runRuleTwo p2 s2 F) g fr tr ev
  axis : OneAxisUnit fr

/-- **Obligation 3.**  One event keeps `UniqueInv` or reaches the leader boundary, and is swept
collision free. -/
def UniqueStep : Prop := ∀ {n : ℕ} (p2 s2 : PatternRule) (F : Multiset P) (p : Config n)
    g fr tr ev,
  Setting p2 s2 F p g fr tr ev → ∀ a t, UniqueInv (runRuleTwo p2 s2 F) p a (g t) →
    SweptFree .touchAllowed (g t).pos (g (t + 1)).pos ∧
      (UniqueInv (runRuleTwo p2 s2 F) p a (g (t + 1)) ∨
        LeaderBoundary (runRuleTwo p2 s2 F) (g (t + 1)))

/-- **Obligation 4.**  The leftmost robot makes a free column (`sees_min_right`). -/
def UniqueClears : Prop := ∀ {n : ℕ} (p2 s2 : PatternRule) (F : Multiset P) (p : Config n)
    g fr tr ev, Setting p2 s2 F p g fr tr ev →
  ∀ a t, UniqueInv (runRuleTwo p2 s2 F) p a (g t) → ∃ t' ≥ t,
    LeaderBoundary (runRuleTwo p2 s2 F) (g t') ∨ UniqueCleared (runRuleTwo p2 s2 F) p a (g t')

/-- **Obligation 5.**  In a free column one side is preferred strictly after at most one move. -/
def UniqueTurns : Prop := ∀ {n : ℕ} (p2 s2 : PatternRule) (F : Multiset P) (p : Config n)
    g fr tr ev, Setting p2 s2 F p g fr tr ev →
  ∀ a t, UniqueCleared (runRuleTwo p2 s2 F) p a (g t) → ∃ t' ≥ t,
    LeaderBoundary (runRuleTwo p2 s2 F) (g t') ∨
      ∃ d : ℝ, (d = 1 ∨ d = -1) ∧ UniqueClimbing (runRuleTwo p2 s2 F) p a d (g t')

/-- **Obligation 6.**  A climbing robot keeps its side and climbs by at least `1`
(`sees_extreme_slope`). -/
def UniqueClimbs : Prop := ∀ {n : ℕ} (p2 s2 : PatternRule) (F : Multiset P) (p : Config n)
    g fr tr ev, Setting p2 s2 F p g fr tr ev →
  ∀ (a : Fin n) (t : ℕ) (d : ℝ), (d = 1 ∨ d = -1) →
    UniqueClimbing (runRuleTwo p2 s2 F) p a d (g t) → ∃ t' ≥ t,
      LeaderBoundary (runRuleTwo p2 s2 F) (g t') ∨
        (UniqueClimbing (runRuleTwo p2 s2 F) p a d (g t') ∧
          d * (g t).pos a 0 + 1 ≤ d * (g t').pos a 0)

/-- **Obligation 7.**  Once it has passed all robots by `4` it becomes leader. -/
def UniqueStops : Prop := ∀ {n : ℕ} (p2 s2 : PatternRule) (F : Multiset P) (p : Config n)
    g fr tr ev, Setting p2 s2 F p g fr tr ev →
  ∀ (a : Fin n) (t : ℕ) (d : ℝ), (d = 1 ∨ d = -1) →
    UniqueClimbing (runRuleTwo p2 s2 F) p a d (g t) →
    (∀ i, i ≠ a → d * p i 0 + 4 ≤ d * (g t).pos a 0) →
      ∃ t' ≥ t, LeaderBoundary (runRuleTwo p2 s2 F) (g t')

/-- **Obligation 8.**  Before the end of Phase 1 one event keeps `PairInv` and is swept collision
free.  In particular nobody runs `p2` before (`lineFiveTwo` is exact). -/
def PairStep : Prop := ∀ {n : ℕ} (p2 s2 : PatternRule) (F : Multiset P) (p : Config n) g fr tr ev,
  Setting p2 s2 F p g fr tr ev → ¬ MirrorPaired p →
  ∀ a b t, PairInv F (runRuleTwo p2 s2 F) p a b (g t) →
    ¬ TwoBoundary F (runRuleTwo p2 s2 F) (g t) →
    SweptFree .touchAllowed (g t).pos (g (t + 1)).pos ∧
      PairInv F (runRuleTwo p2 s2 F) p a b (g (t + 1))

/-- **Obligation 9.**  The lights of the first batch get set (repair (C)). -/
def PairLights : Prop := ∀ {n : ℕ} (p2 s2 : PatternRule) (F : Multiset P) (p : Config n)
    g fr tr ev, Setting p2 s2 F p g fr tr ev → ¬ MirrorPaired p →
  ∀ a b t, PairInv F (runRuleTwo p2 s2 F) p a b (g t) → ∃ t' ≥ t,
    TwoBoundary F (runRuleTwo p2 s2 F) (g t') ∨ PairLit F (runRuleTwo p2 s2 F) p a b (g t')

/-- **Obligation 10.**  With the lights set, the rank decreases until Phase 1 ends. -/
def PairAdvances : Prop := ∀ {n : ℕ} (p2 s2 : PatternRule) (F : Multiset P) (p : Config n)
    g fr tr ev, Setting p2 s2 F p g fr tr ev → ¬ MirrorPaired p →
  ∀ a b t, PairLit F (runRuleTwo p2 s2 F) p a b (g t) → ∃ t' ≥ t,
    TwoBoundary F (runRuleTwo p2 s2 F) (g t') ∨
      (PairLit F (runRuleTwo p2 s2 F) p a b (g t') ∧
        pairRank F p a b (g t') < pairRank F p a b (g t))

/-! ## The repaired phase statements -/

/-- **[Bose2020Fat] Thm 3 for the repaired program**: the statement of `phaseOne_unique`. -/
def PhaseOneUniqueTwo : Prop := ∀ (p2 s2 : PatternRule) (F : Multiset P) {n : ℕ}, F.card = n →
  3 ≤ n → ∀ (p : Config n), Function.Injective p → FatConfig p → leftmostCount p = 1 →
  ∀ (g : ℕ → GS n (Fin 10)) (fr : ℕ → Fin n → Frame) (tr : ℕ → Fin n → ℝ) (ev : ℕ → Ev n P),
    FatRun (runRuleTwo p2 s2 F) g fr tr ev → OneAxisUnit fr → g 0 = initial p →
    ∃ t, LeaderBoundary (runRuleTwo p2 s2 F) (g t) ∧ SafeUpTo g t

/-- The statement of Phase 1 for the start class `C` of the number of leftmost robots. -/
def PhaseOnePair (C : ℕ → Prop) : Prop := ∀ (p2 s2 : PatternRule) (F : Multiset P) {n : ℕ},
  F.card = n → 3 ≤ n → ∀ (p : Config n), Function.Injective p → FatConfig p → ¬ MirrorPaired p →
  C (leftmostCount p) →
  ∀ (g : ℕ → GS n (Fin 10)) (fr : ℕ → Fin n → Frame) (tr : ℕ → Fin n → ℝ) (ev : ℕ → Ev n P),
    FatRun (runRuleTwo p2 s2 F) g fr tr ev → OneAxisUnit fr → g 0 = initial p →
    ∃ t, TwoBoundary F (runRuleTwo p2 s2 F) (g t) ∧ SafeUpTo g t

/-- **[Bose2020Fat] Thm 4 for the repaired program**: the statement of `phaseOne_two`. -/
def PhaseOneTwoTwo : Prop := PhaseOnePair fun k => k = 2

/-- **[Bose2020Fat] Thm 5 for the repaired program**: the statement of `phaseOne_many`. -/
def PhaseOneManyTwo : Prop := PhaseOnePair fun k => 3 ≤ k

/-- **[Bose2020Fat] Thm 6 for the repaired program**: the statement of `phaseTwo_exists`, for a
start whose held *Looks* are `Fresh` (without that premise it is false for every `p2`). -/
def PhaseTwoTwo : Prop := ∃ p2 : PatternRule, ∀ (s2 : PatternRule) (F : Multiset P) (n : ℕ),
  F.card = n → 3 ≤ n →
  ∀ (g : ℕ → GS n (Fin 10)) (fr : ℕ → Fin n → Frame) (tr : ℕ → Fin n → ℝ) (ev : ℕ → Ev n P),
    FatRun (runRuleTwo p2 s2 F) g fr tr ev → OneAxisUnit fr →
    TwoBoundary F (runRuleTwo p2 s2 F) (g 0) → Fresh (g 0) →
    ∃ t, LeaderBoundary (runRuleTwo p2 s2 F) (g t) ∧ SafeUpTo g t

/-- **[Bose2020Fat] Thm 7 for the repaired program**: the statement of `stageTwo_exists`, for a
start whose held *Looks* are `Fresh` (without that premise it is false). -/
def StageTwoTwo : Prop := ∃ s2 : PatternRule, ∀ (p2 : PatternRule) (F : Multiset P) (n : ℕ),
  F.card = n → 3 ≤ n → F.Nodup →
  ∀ (g : ℕ → GS n (Fin 10)) (fr : ℕ → Fin n → Frame) (tr : ℕ → Fin n → ℝ) (ev : ℕ → Ev n P),
    FatRun (runRuleTwo p2 s2 F) g fr tr ev → OneAxisUnit fr →
    LeaderBoundary (runRuleTwo p2 s2 F) (g 0) → Fresh (g 0) →
    Survey.PatternFormation.GoalFat (fun t => (g t).pos) F ∧
      CollisionFreeRun .touchAllowed (fun t => (g t).pos)

/-! ## The assembly -/

/-- An invariant that every event keeps until the boundary `B`, and from which `B` is reached,
gives a first boundary time with a safe prefix. -/
theorem first_boundary {n : ℕ} {g : ℕ → GS n (Fin 10)} {I B : GS n (Fin 10) → Prop}
    (h0 : I (g 0)) (hfat : FatConfig (g 0).pos)
    (step : ∀ t, I (g t) → ¬ B (g t) →
      SweptFree .touchAllowed (g t).pos (g (t + 1)).pos ∧ (I (g (t + 1)) ∨ B (g (t + 1))))
    (hex : ∃ t, B (g t)) : ∃ t, B (g t) ∧ SafeUpTo g t := by
  have hI : ∀ t, t < Nat.find hex → I (g t) := by
    intro t
    induction t with
    | zero => exact fun _ => h0
    | succ t ih =>
      intro ht
      exact ((step t (ih (by omega)) (Nat.find_min hex (by omega))).2).resolve_right
        (Nat.find_min hex ht)
  have hS : ∀ t < Nat.find hex, SweptFree .touchAllowed (g t).pos (g (t + 1)).pos :=
    fun t ht => (step t (hI t ht) (Nat.find_min hex ht)).1
  refine ⟨Nat.find hex, Nat.find_spec hex, fun t ht => ?_, hS⟩
  cases t with
  | zero => exact hfat
  | succ t => exact (hS t (by omega)).fatConfig_endpoints.2

/-- **Phase 1 with a unique leftmost robot, from the obligations.** -/
theorem phaseOneUnique_of (h3 : UniqueStep) (h4 : UniqueClears) (h5 : UniqueTurns)
    (h6 : UniqueClimbs) (h7 : UniqueStops) : PhaseOneUniqueTwo := by
  intro p2 s2 F n hn hn3 p hp hfat hcase g fr tr ev hrun hax h0
  have S : Setting p2 s2 F p g fr tr ev := ⟨hn, hn3, hp, hfat, hrun, hax⟩
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hcase
  have hamem : ∀ j, p a 1 ≤ p j 1 := by
    have : a ∈ Finset.univ.filter fun i => ∀ j, p i 1 ≤ p j 1 := by
      rw [ha]; exact Finset.mem_singleton_self a
    exact (Finset.mem_filter.1 this).2
  have hleft : ∀ i, i ≠ a → p a 1 < p i 1 := fun i hi => by
    refine lt_of_le_of_ne (hamem i) fun e => hi ?_
    have : i ∈ Finset.univ.filter fun i => ∀ j, p i 1 ≤ p j 1 :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, fun j => e ▸ hamem j⟩
    rw [ha] at this; exact Finset.mem_singleton.1 this
  have hI : UniqueInv (runRuleTwo p2 s2 F) p a (g 0) := by
    rw [h0]
    exact ⟨hfat, fresh_initial p, hleft, fun i _ => ⟨rfl, rfl, rfl, rfl⟩, rfl, le_rfl,
      Or.inl ⟨rfl, Or.inl ⟨rfl, le_rfl⟩⟩⟩
  refine first_boundary hI (by rw [h0]; exact hfat)
    (fun t ht _ => h3 p2 s2 F p g fr tr ev S a t ht) ?_
  obtain ⟨t1, -, h | hc⟩ := h4 p2 s2 F p g fr tr ev S a 0 hI
  · exact ⟨t1, h⟩
  obtain ⟨t2, -, h | ⟨d, hd, hcl⟩⟩ := h5 p2 s2 F p g fr tr ev S a t1 hc
  · exact ⟨t2, h⟩
  have climbing : ∀ N : ℕ, ∃ t, LeaderBoundary (runRuleTwo p2 s2 F) (g t) ∨
      (UniqueClimbing (runRuleTwo p2 s2 F) p a d (g t) ∧
        d * (g t2).pos a 0 + N ≤ d * (g t).pos a 0) := by
    intro N
    induction N with
    | zero => exact ⟨t2, Or.inr ⟨hcl, by simp⟩⟩
    | succ N ih =>
      obtain ⟨t, h | ⟨hc', hle⟩⟩ := ih
      · exact ⟨t, Or.inl h⟩
      · obtain ⟨t', -, h | ⟨hc'', hle'⟩⟩ := h6 p2 s2 F p g fr tr ev S a t d hd hc'
        · exact ⟨t', Or.inl h⟩
        · exact ⟨t', Or.inr ⟨hc'', by push_cast; linarith⟩⟩
  obtain ⟨M, hM⟩ := (Set.finite_range fun i => d * p i 0).bddAbove
  obtain ⟨N, hN⟩ := exists_nat_ge (M + 4 - d * (g t2).pos a 0)
  obtain ⟨t, h | ⟨hc', hle⟩⟩ := climbing N
  · exact ⟨t, h⟩
  obtain ⟨t', -, h⟩ := h7 p2 s2 F p g fr tr ev S a t d hd hc' fun i _ => by
    have := hM ⟨i, rfl⟩
    simp only at this
    linarith
  exact ⟨t', h⟩

/-- `goalX` is never to the right of the first batch. -/
theorem goalX_le {n : ℕ} (F : Multiset P) (p : Config n) (a b : Fin n) :
    goalX F p a b ≤ p a 1 := by
  unfold goalX
  split_ifs
  · have : (0 : ℝ) ≤ F.card := Nat.cast_nonneg _
    unfold gapD; linarith
  · exact min_le_left _ _
  · exact le_rfl

/-- **Phase 1 with two or more leftmost robots, from the obligations.** -/
theorem phaseOnePair_of (h8 : PairStep) (h9 : PairLights) (h10 : PairAdvances) {C : ℕ → Prop}
    (hC : ∀ k, C k → 2 ≤ k) : PhaseOnePair C := by
  intro p2 s2 F n hn hn3 p hp hfat hmir hcase g fr tr ev hrun hax h0
  have S : Setting p2 s2 F p g fr tr ev := ⟨hn, hn3, hp, hfat, hrun, hax⟩
  let L := Finset.univ.filter fun i => ∀ j, p i 1 ≤ p j 1
  have hcard : 1 < L.card := hC _ hcase
  have hL : L.Nonempty := Finset.card_pos.1 (by omega)
  have hmem : ∀ i, i ∈ L ↔ ∀ j, p i 1 ≤ p j 1 := fun i => by simp [L]
  obtain ⟨a, haL, ha⟩ := L.exists_min_image (fun i => p i 0) hL
  obtain ⟨b, hbL, hb⟩ := L.exists_max_image (fun i => p i 0) hL
  have hsame : ∀ i ∈ L, p i 1 = p a 1 := fun i hi =>
    le_antisymm ((hmem i).1 hi a) ((hmem a).1 haL i)
  have hstrict : ∀ i ∈ L, ∀ j ∈ L, i ≠ j → p i 0 ≠ p j 0 := fun i hi j hj hij e =>
    hij (hp (ext2 e ((hsame i hi).trans (hsame j hj).symm)))
  have hab : a ≠ b := by
    rintro rfl
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 hcard
    exact hstrict x hx y hy hxy
      (le_antisymm ((hb x hx).trans (ha y hy)) ((hb y hy).trans (ha x hx)))
  have hmate : ∀ m, PairMate p a b m → m ∈ L := fun m hm =>
    (hmem m).2 fun j => hm.2.2 ▸ (hmem a).1 haL j
  have hend : ∀ e, e ∈ L → PairEnd F (runRuleTwo p2 s2 F) p a b e (initial p) := fun e he =>
    { height := rfl
      low := (goalX_le F p a b).trans (hsame e he).ge
      high := (hsame e he).le
      light := Or.inl rfl
      held := Or.inl rfl
      destHeight := rfl
      destLow := (goalX_le F p a b).trans (hsame e he).ge
      destHigh := le_rfl
      offStays := fun _ => rfl
      offStart := fun _ => hsame e he
      released := fun h => absurd (show p e 1 < p a 1 from h) (hsame e he).not_lt }
  have hI : PairInv F (runRuleTwo p2 s2 F) p a b (g 0) := by
    rw [h0]
    exact
      { fresh := fresh_initial p
        column := (hsame b hbL).symm
        first := (hmem a).1 haL
        order := lt_of_le_of_ne (ha b hbL) (hstrict a haL b hbL hab)
        between := fun m hm =>
          ⟨lt_of_le_of_ne (ha m (hmate m hm)) (hstrict a haL m (hmate m hm) (Ne.symm hm.1)),
            lt_of_le_of_ne (hb m (hmate m hm)) (hstrict m (hmate m hm) b hbL hm.2.1)⟩
        outside := fun i _ => ⟨rfl, rfl, rfl, rfl⟩
        mates := fun m _ => ⟨rfl, Or.inl rfl, Or.inl rfl, rfl⟩
        endA := hend a haL
        endB := hend b hbL }
  refine first_boundary hI (by rw [h0]; exact hfat) (fun t ht hB =>
    ⟨(h8 p2 s2 F p g fr tr ev S hmir a b t ht hB).1,
      Or.inl (h8 p2 s2 F p g fr tr ev S hmir a b t ht hB).2⟩) ?_
  have descent : ∀ N t, PairLit F (runRuleTwo p2 s2 F) p a b (g t) → pairRank F p a b (g t) ≤ N →
      ∃ t', TwoBoundary F (runRuleTwo p2 s2 F) (g t') := by
    intro N
    induction N with
    | zero =>
      intro t ht hN
      obtain ⟨t', -, h | ⟨-, h⟩⟩ := h10 p2 s2 F p g fr tr ev S hmir a b t ht
      · exact ⟨t', h⟩
      · omega
    | succ N ih =>
      intro t ht hN
      obtain ⟨t', -, h | ⟨hl, h⟩⟩ := h10 p2 s2 F p g fr tr ev S hmir a b t ht
      · exact ⟨t', h⟩
      · exact ih t' hl (by omega)
  obtain ⟨t, -, h | h⟩ := h9 p2 s2 F p g fr tr ev S hmir a b 0 hI
  · exact ⟨t, h⟩
  · exact descent _ t h le_rfl

/-- **The obligations of Phase 1**: the two geometric facts, and the run facts from them. -/
structure Obligations : Prop where
  someLeft : SeesSomeLeft
  nearRight : SeesNearRight
  uniqueStep : SeesSomeLeft → UniqueStep
  uniqueClears : SeesSomeLeft → UniqueClears
  uniqueTurns : SeesSomeLeft → UniqueTurns
  uniqueClimbs : SeesSomeLeft → UniqueClimbs
  uniqueStops : SeesSomeLeft → UniqueStops
  pairStep : SeesSomeLeft → SeesNearRight → PairStep
  pairLights : SeesSomeLeft → SeesNearRight → PairLights
  pairAdvances : SeesSomeLeft → SeesNearRight → PairAdvances

/-- The repaired statement of hub task 3011 from the obligations. -/
theorem Obligations.unique (h : Obligations) : PhaseOneUniqueTwo :=
  phaseOneUnique_of (h.uniqueStep h.someLeft) (h.uniqueClears h.someLeft)
    (h.uniqueTurns h.someLeft) (h.uniqueClimbs h.someLeft) (h.uniqueStops h.someLeft)

/-- The repaired statement of hub task 3012 from the obligations. -/
theorem phaseOneTwo_of (h : Obligations) : PhaseOneTwoTwo :=
  phaseOnePair_of (h.pairStep h.someLeft h.nearRight) (h.pairLights h.someLeft h.nearRight)
    (h.pairAdvances h.someLeft h.nearRight) fun _ hk => hk.ge

/-- The repaired statement of hub task 3013 from the obligations. -/
theorem phaseOneMany_of (h : Obligations) : PhaseOneManyTwo :=
  phaseOnePair_of (h.pairStep h.someLeft h.nearRight) (h.pairLights h.someLeft h.nearRight)
    (h.pairAdvances h.someLeft h.nearRight) fun _ hk => by omega

/-- The goal of a run from a safe prefix and the goal of its tail (as `goalFat_of_tail` of
`BoseFat/Algorithm`, which cannot be imported: it rests on the refuted statements). -/
private theorem goal_of_tail {n : ℕ} {g : ℕ → GS n (Fin 10)} {F : Multiset P} {k : ℕ}
    (hs : SafeUpTo g k)
    (ht : Survey.PatternFormation.GoalFat (fun t => (g (t + k)).pos) F ∧
      CollisionFreeRun .touchAllowed (fun t => (g (t + k)).pos)) :
    Survey.PatternFormation.GoalFat (fun t => (g t).pos) F ∧
      CollisionFreeRun .touchAllowed (fun t => (g t).pos) := by
  obtain ⟨⟨hfat, T, hstop, hsim⟩, hcf⟩ := ht
  refine ⟨⟨fun t => ?_, T + k, fun i t' ht' => ?_, hsim⟩, fun t => ?_⟩
  · rcases le_total t k with h | h
    · exact hs.1 t h
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
      exact hfat m
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show k ≤ t' by omega)
    exact hstop i m (by omega)
  · rcases lt_or_ge t k with h | h
    · exact hs.2 t h
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
      have := hcf m
      simp only [Nat.add_right_comm m 1 k] at this
      exact this

/-- **[Bose2020Fat] Thm 1, sufficiency, on the abstraction, from the obligations**: the statement
of hub task 2991 (`exists_fat_program`) for the repaired program. -/
theorem exists_fat_programTwo_of (h : Obligations) (hP2 : PhaseTwoTwo) (hS2 : StageTwoTwo) :
    ∃ u : PlaneUniformProgram Models.axes_fat_lights,
      u.c ≤ 10 ∧ FatFormsOn (fun w => ¬ Symmetry.MirrorPairedStart w.2) u := by
  obtain ⟨p2, hp2⟩ := hP2
  obtain ⟨s2, hs2⟩ := hS2
  refine ⟨programTwo p2 s2, le_rfl, ?_⟩
  intro w hP hcard hinj hnd h3 hfat g fr tr ev hrun hfr hg0
  have hrun' : FatRun (runRuleTwo p2 s2 w.2.pattern) g fr tr ev := hrun
  have hax : OneAxisUnit fr := hfr
  have h0 : g 0 = initial w.2.start := hg0
  have hfr0 := fresh_run hrun' h0
  have hmir : ¬ MirrorPaired w.2.start := hP
  have stage : ∀ k, LeaderBoundary (runRuleTwo p2 s2 w.2.pattern) (g k) → SafeUpTo g k →
      Survey.PatternFormation.GoalFat (fun t => (g t).pos) w.2.pattern ∧
        CollisionFreeRun .touchAllowed (fun t => (g t).pos) := fun k hb hs =>
    goal_of_tail hs (hs2 p2 w.2.pattern w.1 hcard h3 hnd _ _ _ _ (isRun_shift hrun' k)
      (oneAxisUnit_shift hax k) (by simp only [Nat.zero_add]; exact hb)
      (by simp only [Nat.zero_add]; exact hfr0 k))
  have two : ∀ k, TwoBoundary w.2.pattern (runRuleTwo p2 s2 w.2.pattern) (g k) → SafeUpTo g k →
      Survey.PatternFormation.GoalFat (fun t => (g t).pos) w.2.pattern ∧
        CollisionFreeRun .touchAllowed (fun t => (g t).pos) := by
    intro k hb hs
    obtain ⟨t, hbt, hst⟩ := hp2 s2 w.2.pattern w.1 hcard h3 _ _ _ _ (isRun_shift hrun' k)
      (oneAxisUnit_shift hax k) (by simp only [Nat.zero_add]; exact hb)
      (by simp only [Nat.zero_add]; exact hfr0 k)
    exact stage (k + t) (by rw [Nat.add_comm]; exact hbt) (safeUpTo_append hs hst)
  have hpos : 0 < leftmostCount w.2.start := by
    obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ (fun i => w.2.start i 1)
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    exact Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _,
      fun j => hi j (Finset.mem_univ _)⟩⟩
  rcases (by omega : leftmostCount w.2.start = 1 ∨ leftmostCount w.2.start = 2 ∨
      3 ≤ leftmostCount w.2.start) with hc | hc | hc
  · obtain ⟨t, hb, hs⟩ := h.unique p2 s2 w.2.pattern hcard h3 w.2.start hinj hfat hc
      g fr tr ev hrun' hax h0
    exact stage t hb hs
  · obtain ⟨t, hb, hs⟩ := phaseOneTwo_of h p2 s2 w.2.pattern hcard h3 w.2.start hinj hfat hmir hc
      g fr tr ev hrun' hax h0
    exact two t hb hs
  · obtain ⟨t, hb, hs⟩ := phaseOneMany_of h p2 s2 w.2.pattern hcard h3 w.2.start hinj hfat hmir hc
      g fr tr ev hrun' hax h0
    exact two t hb hs

end

end MobilityMatters.Survey.PatternFormation.BoseFat.Two
