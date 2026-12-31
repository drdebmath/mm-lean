module

public import MobilityMatters.Assemble.Search.DiskPrograms
public import MobilityMatters.Survey.EvacuationDiskTwoWireless.Bridge
public import MobilityMatters.Survey.Evacuation.Models.DiskWeightedWireless
public import MobilityMatters.Survey.Evacuation.Models.Assumptions.DiskWeightedWireless

@[expose] public section

/-!
# Weighted evacuation of the disk by two wireless robots: the audited rows

Hub task 436 (`evacuation/disk_weighted_wireless`), over the generated model
`Models.model_disk_weighted_wireless` and its audit, hub task 225 (accepted, Lean `41411915`).
Source: [Georgiou2025WeightedDisk] (arXiv 2406.19490), PDF pages.

| Source | Lean name | Status |
|---|---|---|
| [Georgiou2025WeightedDisk] Lemma 6 p.13 (the (π,0)-Detour), per value of `W ≥ 1` | `obligation_Georgiou2025WeightedDisk_disk_weighted_wireless_0` | PROVED |
| [Georgiou2025WeightedDisk] Thm 2 / Lemma 8 p.17, `1 + π/7 + 5 sin(π/7) + W/(W+1)·cos(3π/14)` | `obligation_lb_Georgiou2025WeightedDisk_disk_weighted_wireless_1` | NOT FORMALISED (STATED ONLY) |

**Row 0.** For each weight `W ≥ 1` the strategy is the opposite-boundary search with chord
evacuation (`TwoWireless.path`, Algorithm A2 of [Czyzowicz2014Evacuating], which is the
(π,0)-Detour of [Georgiou2025WeightedDisk]: both robots go to `(1,0)` and search the two
half circles; the finder stays at the exit and the other robot takes the chord), with the
deadline `detourBound W = 1 + d + 2W/(W+1)·sin d`, `d = arccos(-(W+1)/(2W))`.  The finder
arrives at `1 + θ`, the other robot at `1 + θ + 2 sin θ`; the weighted time is at most
`1 + θ + 2W/(W+1)·sin θ` whichever robot finds (`weighted_arrival_le`, using `W ≥ 1` when the
heavy robot finds), and that is at most its value at `d` because sine lies below its tangent
at `d` on `[0, π]` and `cos d · 2W/(W+1) = -1` (`angle_cost_le_detour`).  The bound holds for
every `W ≥ 1`; it is the best known only for `W ≤ 1/w0 ≈ 21.8861` ([Georgiou2025WeightedDisk]
Lemma 5 p.12; beyond, the (α,β)-Detour is better).

Declared deviations of audit #225 that the proof relies on:
* the cost `(p·T0 + T1)/(p+1)` of the source is read with `W = 1/p ≥ 1`, robot `1` heavy,
  `weightedTime W t₁ t₂ = (t₁ + W·t₂)/(1+W)` (the same objective);
* the weight is known to the strategy (EF1; the source's cost function is known, p.4): the
  algorithm of the row is chosen for each `W`;
* SE-per-slice: the row is read one weight at a time, `∀ W, 1 ≤ W → RClaimAt` on the slice
  `realParam .weight = W`, since the measure is the strategy's constant `alg.T`.

**Row lb_1 (NOT FORMALISED).** `RNeedsAt` here ranges over algorithms that solve every weight
with one deadline, so it asks for `alg.T ≥ 1 + π/7 + 5 sin(π/7) + cos(3π/14) ≈ 4.40005` (the
supremum over `W`, approached as `W → ∞`).  Any proof needs the source's computer-assisted
lower bound (LP relaxations over exits at the vertices of a regular 7-gon, Lemma 8, on a grid
of step 0.001 in `w`, the closed form equals the minimum only for `w ≤ 0.8`, p.17), or its
priority limit ([Georgiou2025WeightedDisk] Thm 1, `4.56798`, ruled NOT FORMALISED in hub task
522).  The elementary adversary arguments give only `1 + π` (proved as
`DiskLower.Georgiou2025WeightedDisk_disk_weighted_wireless_lower`); see the notes of hub
task 436 for the three attempts.  Nothing is stated about it here.
-/

namespace MobilityMatters.Survey.Evacuation.RowsDiskWeightedWireless

open MobilityMatters.Search
open MobilityMatters.Assemble.Search
open MobilityMatters.Assemble.Search.Compose
open MobilityMatters.Formalization
open MobilityMatters.Survey.Evacuation
open MobilityMatters.Survey.EvacuationDisk

/-! ## The real analysis of the (π,0)-Detour bound -/

/-- The argument of the arc cosine, `-(W+1)/(2W)`. -/
noncomputable def detourArg (W : ℝ) : ℝ := (-(W + (1 : ℝ))) / ((2 : ℝ) * W)

/-- The worst discovery angle `d = arccos(-(W+1)/(2W))` of [Georgiou2025WeightedDisk] Lemma 6. -/
noncomputable def detourAngle (W : ℝ) : ℝ := Real.arccos (detourArg W)

/-- The coefficient `2W/(W+1)` of the chord in the weighted time. -/
noncomputable def detourCoeff (W : ℝ) : ℝ := ((2 : ℝ) * W) / (W + (1 : ℝ))

/-- The (π,0)-Detour bound `1 + d + 2W/(W+1)·sin d`. -/
noncomputable def detourBound (W : ℝ) : ℝ :=
  1 + detourAngle W + detourCoeff W * Real.sin (detourAngle W)

/-- For `W ≥ 1`, the arc-cosine argument `-(W+1)/(2W)` lies in `[-1, 0]`. -/
theorem detourArg_mem {W : ℝ} (hW : 1 ≤ W) : -1 ≤ detourArg W ∧ detourArg W ≤ 0 := by
  have hW0 : 0 < 2 * W := by linarith
  unfold detourArg
  constructor
  · rw [le_div_iff₀ hW0]; linarith
  · exact div_nonpos_of_nonpos_of_nonneg (by linarith) hW0.le

/-- The detour angle `arccos(...)` lies in `[0, π]`, for every `W`. -/
theorem detourAngle_mem (W : ℝ) : detourAngle W ∈ Set.Icc (0 : ℝ) Real.pi :=
  ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩

/-- For `W ≥ 1`, the cosine of the detour angle is the argument `-(W+1)/(2W)` (`arccos` is inverse to `cos` on `[-1, 1]`). -/
theorem cos_detourAngle {W : ℝ} (hW : 1 ≤ W) : Real.cos (detourAngle W) = detourArg W := by
  obtain ⟨h1, h2⟩ := detourArg_mem hW
  exact Real.cos_arccos h1 (by linarith)

/-- For `W ≥ 1`, `2W/(W+1) · (-(W+1)/(2W)) = -1`, i.e. the chord coefficient times the argument is `-1`. -/
theorem detourCoeff_mul_arg {W : ℝ} (hW : 1 ≤ W) : detourCoeff W * detourArg W = -1 := by
  unfold detourCoeff detourArg
  have h1 : W + 1 ≠ 0 := by linarith
  have h2 : 2 * W ≠ 0 := by linarith
  field_simp

/-- For `W ≥ 1`, the chord coefficient `2W/(W+1)` is nonnegative. -/
theorem detourCoeff_nonneg {W : ℝ} (hW : 1 ≤ W) : 0 ≤ detourCoeff W := by
  unfold detourCoeff; positivity

/-- Sine lies below its tangent at any point `d` of `[0, π]`, throughout `[0, π]`. -/
theorem sin_le_tangent {θ d : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) Real.pi)
    (hd : d ∈ Set.Icc (0 : ℝ) Real.pi) :
    Real.sin θ ≤ Real.sin d + Real.cos d * (θ - d) := by
  have hder : HasDerivAt Real.sin (Real.cos d) d := Real.hasDerivAt_sin d
  rcases lt_trichotomy θ d with hlt | heq | hgt
  · have hs := strictConcaveOn_sin_Icc.concaveOn.le_slope_of_hasDerivAt hθ hd hlt hder
    rw [slope_def_field] at hs
    have hm := (le_div_iff₀ (sub_pos.mpr hlt)).mp hs
    nlinarith
  · subst heq; simp
  · have hs := strictConcaveOn_sin_Icc.concaveOn.slope_le_of_hasDerivAt hd hθ hgt hder
    rw [slope_def_field] at hs
    have hm := (div_le_iff₀ (sub_pos.mpr hgt)).mp hs
    nlinarith

/-- **The (π,0)-Detour cost is maximal at `d`**: for every discovery angle `θ ∈ [0, π]`,
`θ + 2W/(W+1)·sin θ ≤ d + 2W/(W+1)·sin d`. -/
theorem angle_cost_le_detour {W θ : ℝ} (hW : 1 ≤ W) (hθ : θ ∈ Set.Icc (0 : ℝ) Real.pi) :
    θ + detourCoeff W * Real.sin θ ≤
      detourAngle W + detourCoeff W * Real.sin (detourAngle W) := by
  have ht := sin_le_tangent hθ (detourAngle_mem W)
  rw [cos_detourAngle hW] at ht
  have hc := detourCoeff_nonneg hW
  have hm := mul_le_mul_of_nonneg_left ht hc
  have hk := detourCoeff_mul_arg hW
  have : detourCoeff W * (Real.sin (detourAngle W) + detourArg W * (θ - detourAngle W)) =
      detourCoeff W * Real.sin (detourAngle W) - (θ - detourAngle W) := by
    rw [mul_add, ← mul_assoc, hk]; ring
  linarith

/-! ## The strategy: Algorithm A2 with the deadline of the weight -/

/-- The opposite-boundary search with chord evacuation (the (π,0)-Detour of
[Georgiou2025WeightedDisk] Lemma 6; Algorithm A2 of [Czyzowicz2014Evacuating]), with the
deadline `detourBound W` of the known weight `W`. -/
noncomputable def detourStrategy (W : ℝ) : UnitStrategy 2 OneExit OneExit.exits where
  γ := TwoWireless.path
  T := detourBound W
  physical := TwoWireless.path_physical

/-- A weighted instance is an instance of the two-robot wireless disk (dropping the weight
condition). -/
theorem wf_weighted_two {w : SearchInstance}
    (h : WellFormed Models.parts_disk_weighted_wireless w) :
    WellFormed Models.parts_disk_two_wireless w := by
  obtain ⟨a, b, c, d, e, f, g, -⟩ := h
  exact ⟨a, b, c, d, e, f, g, fun h => nomatch h⟩

/-- For every weight `W`, the strategy `SearchStrategy.ofDisk (detourStrategy W)` is admissible in the weighted wireless disk model; this follows from the two-robot wireless disk admissibility, since every weighted well-formed instance is a two-robot instance (`wf_weighted_two`). -/
theorem detour_admissible (W : ℝ) :
    Admissible Models.parts_disk_weighted_wireless (SearchStrategy.ofDisk (detourStrategy W)) := by
  obtain ⟨hk, hstart, hspeed, hdomain, hcomm, hreport, hdet, hnom⟩ :=
    ofDisk_admissible (detourStrategy W)
  exact ⟨hk, fun w hw => hstart w (wf_weighted_two hw), fun w hw => hspeed w (wf_weighted_two hw),
    fun w hw => hdomain w (wf_weighted_two hw),
    fun w w' hw hw' => hcomm w w' (wf_weighted_two hw) (wf_weighted_two hw'),
    fun w hw => hreport w (wf_weighted_two hw), hdet, hnom⟩

/-- The (π,0)-Detour for the weight `W`, as an algorithm of the generated model. -/
noncomputable def detourSolver (W : ℝ) : Models.model_disk_weighted_wireless.Algo :=
  ⟨SearchStrategy.ofDisk (detourStrategy W), detour_admissible W⟩

/-- The arrival time of robot `i`: discovery, then the chord to the exit. -/
noncomputable def arrival (w : OneExit) (i : Fin 2) : ℝ :=
  TwoWireless.discoveryTime w +
    dist (TwoWireless.baseline i (TwoWireless.discoveryTime w)) w.exit.pos

/-- **The weighted time of the two arrivals** is at most `1 + θ + 2W/(W+1)·sin θ`. -/
theorem weighted_arrival_le (w : OneExit) {W : ℝ} (hW : 1 ≤ W) :
    weightedTime W (arrival w 0) (arrival w 1) ≤
      1 + TwoWireless.theta w + detourCoeff W * Real.sin (TwoWireless.theta w) := by
  set D := TwoWireless.discoveryTime w
  set a := dist (TwoWireless.baseline 0 D) w.exit.pos
  set b := dist (TwoWireless.baseline 1 D) w.exit.pos
  have ha := TwoWireless.dist_baseline_discovery_le w 0
  have hb := TwoWireless.dist_baseline_discovery_le w 1
  have ha0 : 0 ≤ a := dist_nonneg
  have hb0 : 0 ≤ b := dist_nonneg
  have hs := TwoWireless.sin_theta_nonneg w
  have hfind : a = 0 ∨ b = 0 := by
    have hf := TwoWireless.baseline_finder_discovery w
    have hfin : TwoWireless.finder w = 0 ∨ TwoWireless.finder w = 1 := by
      unfold TwoWireless.finder; split_ifs <;> simp
    rcases hfin with h | h
    · left; show dist _ _ = 0; rw [← h, hf, dist_self]
    · right; show dist _ _ = 0; rw [← h, hf, dist_self]
  have hsum : a + W * b ≤ W * (2 * Real.sin (TwoWireless.theta w)) := by
    rcases hfind with h | h
    · rw [h, zero_add]; exact mul_le_mul_of_nonneg_left hb (by linarith)
    · rw [h, mul_zero, add_zero]; nlinarith
  have hpos : 0 < 1 + W := by linarith
  have hD : D = 1 + TwoWireless.theta w := rfl
  unfold weightedTime arrival
  rw [div_le_iff₀ hpos]
  unfold detourCoeff
  have hW1 : W + 1 ≠ 0 := by linarith
  have : (1 + TwoWireless.theta w + 2 * W / (W + 1) * Real.sin (TwoWireless.theta w)) * (1 + W)
      = (1 + TwoWireless.theta w) * (1 + W) + W * (2 * Real.sin (TwoWireless.theta w)) := by
    field_simp; ring
  rw [this, ← hD]
  nlinarith

/-- **The (π,0)-Detour solves every weighted instance of weight `W` by `detourBound W`.** -/
theorem detour_solves {W : ℝ} (hW : 1 ≤ W) (w : Models.model_disk_weighted_wireless.World)
    (hwW : w.1.weight = W) :
    Models.model_disk_weighted_wireless.Solves (detourSolver W) w := by
  have hw : WellFormed Models.parts_disk_two_wireless w.1 := wf_weighted_two w.2
  obtain ⟨hex, hstart, -, hofs⟩ := wellFormed_disk_facts hw
  have hS : w.1.hidden ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := hw.2.2.1.1
  set o := OneExit.ofSearch w.1
  have hexit : o.exit.pos = w.1.hidden := by rw [hofs]
  change 1 ≤ w.1.weight → ∃ (a b : Fin 2) (t₁ t₂ : ℝ), a.val = 0 ∧ b.val = 1 ∧
      0 ≤ t₁ ∧ 0 ≤ t₂ ∧
      (∃ e ∈ w.1.exits, ∀ s, t₁ ≤ s → TwoWireless.path o a s = e) ∧
      (∃ e ∈ w.1.exits, ∀ s, t₂ ≤ s → TwoWireless.path o b s = e) ∧
      weightedTime w.1.weight t₁ t₂ ≤ detourBound W * dist w.1.start w.1.hidden
  intro _
  have hmem : w.1.hidden ∈ w.1.exits := by rw [hex]; exact Finset.mem_singleton_self _
  have hD1 := TwoWireless.one_le_discoveryTime o
  refine ⟨0, 1, arrival o 0, arrival o 1, rfl, rfl, ?_, ?_,
    ⟨w.1.hidden, hmem, fun s hs => (TwoWireless.path_permanent_after_arrival o 0 le_rfl s hs).trans hexit⟩,
    ⟨w.1.hidden, hmem, fun s hs => (TwoWireless.path_permanent_after_arrival o 1 le_rfl s hs).trans hexit⟩, ?_⟩
  · unfold arrival; have := dist_nonneg (x := TwoWireless.baseline 0 (TwoWireless.discoveryTime o))
      (y := o.exit.pos); linarith
  · unfold arrival; have := dist_nonneg (x := TwoWireless.baseline 1 (TwoWireless.discoveryTime o))
      (y := o.exit.pos); linarith
  have hd : dist w.1.start w.1.hidden = 1 := by
    rw [hstart, dist_comm]; simpa using hS
  rw [hd, mul_one, hwW]
  have h1 := weighted_arrival_le o hW
  have h2 := angle_cost_le_detour hW (TwoWireless.theta_mem_Icc o)
  unfold detourBound
  linarith

/-- An instance of weight `W`: the exit at `(1, 0)`. -/
noncomputable def weightInstance (W : ℝ) : SearchInstance :=
  { SearchInstance.ofDisk ⟨⟨circlePoint 0, circlePoint_mem_sphere 0⟩⟩ with weight := W }

/-- For `W ≥ 1`, the instance `weightInstance W` (exit at `(1, 0)`, weight `W`) is well-formed in the weighted wireless disk model. -/
theorem weightInstance_wf {W : ℝ} (hW : 1 ≤ W) :
    WellFormed Models.parts_disk_weighted_wireless (weightInstance W) := by
  obtain ⟨a, b, c, d, e, f, g, -⟩ :=
    ofDisk_wellFormed ⟨⟨circlePoint 0, circlePoint_mem_sphere 0⟩⟩
  exact ⟨a, b, c, d, e, f, g, fun _ => hW⟩

/-- **`obligation_Georgiou2025WeightedDisk_disk_weighted_wireless_0`**. -/
theorem obligation_Georgiou2025WeightedDisk_disk_weighted_wireless_0 :
    Claims.evacuation.obligation_Georgiou2025WeightedDisk_disk_weighted_wireless_0
      Models.model_disk_weighted_wireless Models.model_disk_weighted_wireless_assumptions := by
  intro W hW
  refine ⟨detourSolver W, trivial, trivial, trivial, ?_, ?_⟩
  · exact ⟨⟨weightInstance W, weightInstance_wf hW⟩, rfl, rfl⟩
  · intro w hadm hwW
    have hwW' : w.1.weight = W := hwW
    refine ⟨detour_solves hW w hwW', ?_⟩
    change (SearchStrategy.ofDisk (detourStrategy W)).dist.expect
      (fun _ => (SearchStrategy.ofDisk (detourStrategy W)).T) ≤ _
    rw [SearchDistribution.expect_const]
    change detourBound W ≤ _
    beta_reduce
    rw [show Models.model_disk_weighted_wireless.realParam .weight w = W from hwW']
    rfl

end MobilityMatters.Survey.Evacuation.RowsDiskWeightedWireless
