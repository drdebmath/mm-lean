module

public import MobilityMatters.Survey.EvacuationRows.Discovery
public import MobilityMatters.Survey.EvacuationRows.Tour
public import MobilityMatters.Survey.Evacuation.Rows.DiskWirelessLowerAssembled
public import MobilityMatters.Survey.Evacuation.Models.DiskTwoSr
public import MobilityMatters.Survey.Evacuation.Models.DiskWeightedWireless
public import MobilityMatters.Survey.Evacuation.Models.Assumptions.DiskWeightedWireless
public import MobilityMatters.Survey.Evacuation.Models.Assumptions.DiskTwoSr

@[expose] public section

/-!
# Two lower bounds of the disk over the generated models

* **`disk-two-sr`** ([Georgiou2022Asymmetric]): a sender and a receiver need
  `1 + 2π/3 + √3` (non-strict; since hub task 386 the row asks for the strict bound of
  Theorem 12, `RNeeds.strict`, which this transfer does not give: the row is STATED ONLY).  The survey's argument is that sender/receiver communication is at most
  as strong as wireless, so the wireless lower bound of [Czyzowicz2014Evacuating]
  applies.  Over the generated model the transfer is literal: the adversary argument of
  `WirelessLower.lower_bound` uses only the start, the unit speed, the **found** clause of
  the generated causality condition `CommOk` (two runs agree until a robot has reached
  the exit of one of them) and the deadline; none of it reads the learning relation of
  the communication model, so it holds for `CommOk .sr` verbatim (`sr_deadline_ge`).
  Non-vacuity: the tour (`Tour.tour 2`, no sender at all) solves every instance
  (`sr_nonvacuous`), and the idle algorithm, of cost `0`, is admitted
  (`sr_smaller_cost`).

* **`disk-weighted-wireless`** ([Georgiou2025WeightedDisk]): the weighted evacuation
  time is at least `1 + π`.  Whatever the weight, the weighted time is an average of
  the two arrival times, so it is at least the first arrival, which is at least the first
  discovery of the exit; `Discovery.discovery_bound` bounds the first discovery by two
  robots.  Non-vacuity: Algorithm A2 of the two-robot wireless disk
  (`TwoWireless.strategy`) solves every weighted instance, because its robots stay at the
  exit from `1 + 2π/3 + √3` on (`weighted_solver_solves`); this is also the **weakened**
  discharge of the upper-bound row, whose generated measure is unconstrained.
-/

namespace MobilityMatters.Survey.EvacuationRows.DiskLower

open MobilityMatters.Search
open MobilityMatters.Assemble.Search
open MobilityMatters.Assemble.Search.Compose
open MobilityMatters.Assemble.Search.Assumptions
open MobilityMatters.Formalization
open MobilityMatters.Survey.Evacuation
open MobilityMatters.Survey.EvacuationDisk
open MobilityMatters.Survey.EvacuationDisk.WirelessLower
open MobilityMatters.Survey.EvacuationDisk.WirelessLower.Assembled

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "S1" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1

/-! ## A sender and a receiver -/

/-- Every `exitInstance p` with `p` on the unit circle is a well-formed instance of the generated sender/receiver disk model `parts_disk_two_sr`; it is the wireless fact `exitInstance_wf` transferred. -/
theorem exitInstance_wf_sr {p : E} (hp : p ∈ S1) :
    WellFormed Models.parts_disk_two_sr (exitInstance p) :=
  exitInstance_wf hp

/-- Every admissible sender/receiver strategy of the generated model that solves every
admitted instance has deadline at least `1 + 2π/3 + √3`. -/
theorem sr_deadline_ge (A : Models.model_disk_two_sr.Algo)
    (hsol : ∀ w, Models.model_disk_two_sr.admits A w → Models.model_disk_two_sr.Solves A w) :
    1 + 2 * Real.pi / 3 + Real.sqrt 3 ≤ A.val.T := by
  have hadmOld : Admissible Models.parts_disk_two_sr A.val := A.property
  obtain ⟨hk, hstart, hspeed, -, hcomm, -, -, -⟩ := hadmOld
  have hk2 : A.val.k = 2 := hk
  let run : E → Fin A.val.k → ℝ → E := fun p => A.val.γ (exitInstance p) A.val.coins
  refine lower_bound (k := A.val.k) (by omega) (by omega) (run := run) ?_
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp i
    exact hstart _ (exitInstance_wf_sr hp) _ i
  · intro p hp i
    exact hspeed _ (exitInstance_wf_sr hp) i
  · intro p q hp hq s hs0 hnp hnq i
    by_contra hne
    obtain ⟨j, u, hu0, hus, hfound⟩ :=
      CommOk.found_of_none rfl (hcomm _ _ (exitInstance_wf_sr hp) (exitInstance_wf_sr hq)) (exitInstance_sameShape p q)
        A.val.coins i s hne
    rcases hfound with ⟨s', hs'0, hs'u, hs'⟩ | ⟨s', hs'0, hs'u, hs'⟩
    · exact hnp j s' hs'0 (by linarith) hs'
    · exact hnq j s' hs'0 (by linarith) hs'
  · intro p hp i
    have h : ∀ i : Fin A.val.k, i.val ∉ (exitInstance p).faulty →
        ∃ t : ℝ, 0 ≤ t ∧ t ≤ A.val.T ∧
          ∃ e ∈ (exitInstance p).exits, A.val.γ (exitInstance p) A.val.coins i t = e :=
      hsol ⟨exitInstance p, exitInstance_wf_sr hp⟩ (by
        change (exitInstance p).k = A.val.k
        rw [hk2]; rfl)
    obtain ⟨t, ht0, htT, e, he, het⟩ := h i (by simp [exitInstance, SearchInstance.ofDisk])
    have : e = p := by simpa [exitInstance] using he
    refine ⟨t, ht0, htT, ?_⟩
    change A.val.γ (exitInstance p) A.val.coins i t = p
    exact het.trans this

/-- **The transferred wireless bound for a sender and a receiver**: over the generated model
`model_disk_two_sr`, every algorithm that solves the admitted instances needs at least
`1 + 2π/3 + √3` (the non-strict `RNeeds`, the wireless bound of [Czyzowicz2014Evacuating]
transferred).

This is **no longer the row** `obligation_lb_Georgiou2022Asymmetric_disk_two_sr_0`: since hub
task 386 (25 Nov 2026) that row is stated strictly per algorithm (`RNeeds.strict`,
[Georgiou2022Asymmetric] Theorem 12, p. 12: "strictly bigger than 1 + 2π/3 + √3"), which this
non-strict transfer does not give (`RNeeds.not_strict_of_const`).  The theorem stays as a
lemma. -/
theorem Georgiou2022Asymmetric_disk_two_sr_lower :
    RNeeds Models.model_disk_two_sr (1 + 2 * Real.pi / 3 + Real.sqrt 3) := by
  refine RNeeds.of_attained ?_
  intro A hsol
  refine ⟨⟨exitInstance (circlePoint 0), exitInstance_wf_sr (circlePoint_mem_sphere 0)⟩, ?_⟩
  change 1 + 2 * Real.pi / 3 + Real.sqrt 3 ≤ A.val.dist.expect (fun _ => A.val.T)
  rw [SearchDistribution.expect_const]
  exact sr_deadline_ge A hsol

/-- Non-vacuity of the sender/receiver lower bound: the tour, with **no** sender, is an
admissible algorithm of the generated model that solves every admitted instance. -/
theorem sr_nonvacuous :
    ∃ A : Models.model_disk_two_sr.Algo, Models.model_disk_two_sr.agents A = 2 ∧
      ∀ w, Models.model_disk_two_sr.admits A w ∧ Models.model_disk_two_sr.Solves A w :=
  ⟨⟨Tour.tour 2, Tour.tour_admissible (P := Models.parts_disk_two_sr) (k := 2) rfl rfl (show 2 = 2 from rfl) rfl (by first | exact Or.inl rfl | exact Or.inr rfl) (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl))
      (by first | exact Model.Algorithm.Deterministic.admitsCoinFree | exact Model.Algorithm.Randomized.admitsCoinFree)⟩, rfl,
    fun w => ⟨w.2.1, Tour.tour_solves_all (P := Models.parts_disk_two_sr) rfl rfl rfl
      (show 2 = 2 from rfl) rfl rfl (by first | exact Or.inl rfl | exact Or.inr rfl) (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl))
      (by first | exact Model.Algorithm.Deterministic.admitsCoinFree | exact Model.Algorithm.Randomized.admitsCoinFree) w⟩⟩

/-- Smaller values exist: the idle algorithm of two robots has cost `0` and is admitted
on every instance (it does not solve them). -/
theorem sr_smaller_cost :
    ∃ A : Models.model_disk_two_sr.Algo, ∀ w,
      Models.model_disk_two_sr.admits A w ∧ Models.model_disk_two_sr.cost A w = 0 :=
  ⟨⟨idleStrategy 2, idleStrategy_admissible Models.parts_disk_two_sr (show 2 = 2 from rfl) rfl
        (Or.inl rfl) disk_startIn (Or.inl rfl) Model.Algorithm.Deterministic.admitsCoinFree⟩, fun w =>
    ⟨w.2.1, by
      change (idleStrategy 2).dist.expect (fun _ => (idleStrategy 2).T) = 0
      rw [SearchDistribution.expect_const]; rfl⟩⟩

/-! ## Weighted evacuation of the disk -/

/-- A weighted instance is an instance of the ordinary two-robot wireless disk (the weight
condition of the goal `weighted` is dropped, 11 Nov 2026). -/
theorem wf_weighted_two {w : SearchInstance}
    (h : WellFormed Models.parts_disk_weighted_wireless w) : WellFormed Models.parts_disk_two_wireless w := by
  obtain ⟨a, b, c, d, e, f, g, -⟩ := h
  exact ⟨a, b, c, d, e, f, g, fun h => nomatch h⟩

/-- A2 is admissible in the generated weighted model. -/
theorem weighted_admissible :
    Admissible Models.parts_disk_weighted_wireless (SearchStrategy.ofDisk TwoWireless.strategy) := by
  obtain ⟨hk, hstart, hspeed, hdomain, hcomm, hreport, hdet, hnom⟩ :=
    ofDisk_admissible TwoWireless.strategy
  exact ⟨hk, fun w hw => hstart w (wf_weighted_two hw), fun w hw => hspeed w (wf_weighted_two hw),
    fun w hw => hdomain w (wf_weighted_two hw),
    fun w w' hw hw' => hcomm w w' (wf_weighted_two hw) (wf_weighted_two hw'),
    fun w hw => hreport w (wf_weighted_two hw), hdet, hnom⟩

/-- Algorithm A2 of the two-robot wireless disk, as an algorithm of the generated
weighted model. -/
noncomputable def weightedSolver : Models.model_disk_weighted_wireless.Algo :=
  ⟨SearchStrategy.ofDisk TwoWireless.strategy, weighted_admissible⟩

/-- The algorithm `weightedSolver` is admitted on every world of the generated weighted model (admissibility is carried by the world itself). -/
theorem weightedSolver_admits (w : Models.model_disk_weighted_wireless.World) :
    Models.model_disk_weighted_wireless.admits weightedSolver w := w.2.1

/-- A2's robots are at the exit from the deadline `1 + 2π/3 + √3` on. -/
theorem weighted_permanent (w : SearchInstance) (hw : WellFormed Models.parts_disk_two_wireless w)
    (i : Fin 2) {s : ℝ} (hs : TwoWireless.bound ≤ s) :
    (SearchStrategy.ofDisk TwoWireless.strategy).γ w
      (SearchStrategy.ofDisk TwoWireless.strategy).coins i s = w.hidden := by
  change TwoWireless.path (OneExit.ofSearch w) i s = w.hidden
  rw [TwoWireless.path_permanent (OneExit.ofSearch w) i hs, (wellFormed_disk_facts hw).2.2.2]

/-- **A2 solves every instance of weighted evacuation**, whatever the weight: both
robots stay at the exit from `1 + 2π/3 + √3`, so the weighted time is that bound, and
the exit is at distance `1` from the centre. -/
theorem weighted_solver_solves (w : Models.model_disk_weighted_wireless.World) :
    Models.model_disk_weighted_wireless.Solves weightedSolver w := by
  have hw : WellFormed Models.parts_disk_two_wireless w.1 := wf_weighted_two w.2
  obtain ⟨hex, hstart, -, hS⟩ := Tour.disk_facts (P := Models.parts_disk_two_wireless) rfl rfl hw
  change 1 ≤ w.1.weight → ∃ (a b : Fin 2) (t₁ t₂ : ℝ), a.val = 0 ∧ b.val = 1 ∧
      0 ≤ t₁ ∧ 0 ≤ t₂ ∧
      (∃ e ∈ w.1.exits, ∀ s, t₁ ≤ s → (SearchStrategy.ofDisk TwoWireless.strategy).γ w.1
        (SearchStrategy.ofDisk TwoWireless.strategy).coins a s = e) ∧
      (∃ e ∈ w.1.exits, ∀ s, t₂ ≤ s → (SearchStrategy.ofDisk TwoWireless.strategy).γ w.1
        (SearchStrategy.ofDisk TwoWireless.strategy).coins b s = e) ∧
      weightedTime w.1.weight t₁ t₂ ≤
        (SearchStrategy.ofDisk TwoWireless.strategy).T * dist w.1.start w.1.hidden
  intro hW
  have hmem : w.1.hidden ∈ w.1.exits := by rw [hex]; exact Finset.mem_singleton_self _
  have hB := TwoWireless.bound_pos
  refine ⟨0, 1, TwoWireless.bound, TwoWireless.bound, rfl, rfl, hB.le, hB.le,
    ⟨w.1.hidden, hmem, fun s hs => weighted_permanent w.1 hw 0 hs⟩,
    ⟨w.1.hidden, hmem, fun s hs => weighted_permanent w.1 hw 1 hs⟩, ?_⟩
  have hd : dist w.1.start w.1.hidden = 1 := by
    rw [hstart, dist_comm]; exact hS
  have hT : (SearchStrategy.ofDisk TwoWireless.strategy).T = TwoWireless.bound := rfl
  rw [hd, hT, weightedTime]
  have hpos : 0 < 1 + w.1.weight := by linarith
  rw [div_le_iff₀ hpos]
  nlinarith

/-- The former generated statement of `obligation_Georgiou2025WeightedDisk_disk_weighted_wireless_0`
(time unconstrained, `Claim … finite`), kept as a solvability lemma: some admissible algorithm
solves every weighted instance.  Hub task 225 (20 Nov 2026) restated the row one weight at a
time (the (π,0)-Detour bound of [Georgiou2025WeightedDisk] Lemma 6); the restated row is
STATED ONLY. -/
theorem Georgiou2025WeightedDisk_disk_weighted_wireless_weakened :
    Claim Models.model_disk_weighted_wireless Bound.finite Bound.finite Bound.finite Bound.finite :=
  ⟨weightedSolver, trivial, trivial, trivial, trivial,
    admits_instanceOf_one _ _ _ .disk rfl (show 1 ≤ 2 by norm_num) rfl (disk_ok_instanceOf _ _)
      (by first | trivial | exact ⟨fun _ => one_pos, fun _ => rfl⟩ | exact ⟨fun _ => one_pos, rfl, le_rfl, fun _ _ => rfl⟩) (fun _ => le_of_eq rfl),
    fun w _ => weighted_solver_solves w⟩

/-- Every `exitInstance p` with `p` on the unit circle is a well-formed instance of the generated weighted disk model `parts_disk_weighted_wireless`; its weight is `1`, so the weight condition holds. -/
theorem exitInstance_wf_weighted {p : E} (hp : p ∈ S1) :
    WellFormed Models.parts_disk_weighted_wireless (exitInstance p) := by
  obtain ⟨a, b, c, d, e, f, g, -⟩ := exitInstance_wf hp
  exact ⟨a, b, c, d, e, f, g, (fun _ => le_of_eq rfl)⟩

/-- Every admissible strategy of the generated weighted model that solves every admitted
instance has deadline at least `1 + π`. -/
theorem weighted_deadline_ge (A : Models.model_disk_weighted_wireless.Algo)
    (hsol : ∀ w, Models.model_disk_weighted_wireless.admits A w →
      Models.model_disk_weighted_wireless.Solves A w) :
    1 + Real.pi ≤ A.val.T := by
  have hadmOld : Admissible Models.parts_disk_weighted_wireless A.val := A.property
  obtain ⟨hk, hstart, hspeed, -, hcomm, -, -, -⟩ := hadmOld
  have hk2 : A.val.k = 2 := hk
  let run : E → Fin A.val.k → ℝ → E := fun p => A.val.γ (exitInstance p) A.val.coins
  -- what the weighted goal says at the instance `exitInstance p`, whose weight is `1`
  have hgoal : ∀ p ∈ S1, ∃ (a b : Fin A.val.k) (t₁ t₂ : ℝ), a.val = 0 ∧ b.val = 1 ∧
      0 ≤ t₁ ∧ 0 ≤ t₂ ∧ run p a t₁ = p ∧ run p b t₂ = p ∧ (t₁ + t₂) / 2 ≤ A.val.T := by
    intro p hp
    have h : 1 ≤ (exitInstance p).weight → ∃ (a b : Fin A.val.k) (t₁ t₂ : ℝ),
        a.val = 0 ∧ b.val = 1 ∧ 0 ≤ t₁ ∧ 0 ≤ t₂ ∧
        (∃ e ∈ (exitInstance p).exits, ∀ s, t₁ ≤ s →
          A.val.γ (exitInstance p) A.val.coins a s = e) ∧
        (∃ e ∈ (exitInstance p).exits, ∀ s, t₂ ≤ s →
          A.val.γ (exitInstance p) A.val.coins b s = e) ∧
        weightedTime (exitInstance p).weight t₁ t₂ ≤
          A.val.T * dist (exitInstance p).start (exitInstance p).hidden :=
      hsol ⟨exitInstance p, exitInstance_wf_weighted hp⟩ (by
        change (exitInstance p).k = A.val.k
        rw [hk2]; rfl)
    have hW : (exitInstance p).weight = 1 := rfl
    obtain ⟨a, b, t₁, t₂, ha, hb, ht₁, ht₂, ⟨e₁, he₁, hp₁⟩, ⟨e₂, he₂, hp₂⟩, hwt⟩ :=
      h (by rw [hW])
    have he₁' : e₁ = p := by simpa [exitInstance] using he₁
    have he₂' : e₂ = p := by simpa [exitInstance] using he₂
    have hd : dist (exitInstance p).start (exitInstance p).hidden = 1 := by
      change dist (0 : E) p = 1
      rw [dist_comm]; exact hp
    rw [hW, hd, weightedTime, mul_one] at hwt
    refine ⟨a, b, t₁, t₂, ha, hb, ht₁, ht₂, ?_, ?_, ?_⟩
    · exact (hp₁ t₁ le_rfl).trans he₁'
    · exact (hp₂ t₂ le_rfl).trans he₂'
    · have : (t₁ + 1 * t₂) / (1 + 1) = (t₁ + t₂) / 2 := by ring
      rw [this] at hwt; exact hwt
  refine Discovery.discovery_bound (k := A.val.k) (by omega) (by omega) (run := run) ?_
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp i
    exact hstart _ (exitInstance_wf_weighted hp) _ i
  · intro p hp i
    exact hspeed _ (exitInstance_wf_weighted hp) i
  · intro p q hp hq s hs0 hnp hnq i
    by_contra hne
    obtain ⟨j, u, hu0, hus, hfound⟩ :=
      CommOk.found_of_none rfl (hcomm _ _ (exitInstance_wf_weighted hp) (exitInstance_wf_weighted hq))
        (exitInstance_sameShape p q) A.val.coins i s hne
    rcases hfound with ⟨s', hs'0, hs'u, hs'⟩ | ⟨s', hs'0, hs'u, hs'⟩
    · exact hnp j s' hs'0 (by linarith) hs'
    · exact hnq j s' hs'0 (by linarith) hs'
  · intro p hp i
    obtain ⟨a, b, t₁, t₂, ha, hb, ht₁, ht₂, h₁, h₂, -⟩ := hgoal p hp
    have hi : i = a ∨ i = b := by
      have hi2 : i.val < 2 := hk2 ▸ i.isLt
      rcases (by omega : i.val = 0 ∨ i.val = 1) with h0 | h1
      · left; exact Fin.ext (h0.trans ha.symm)
      · right; exact Fin.ext (h1.trans hb.symm)
    rcases hi with rfl | rfl
    · exact ⟨t₁, ht₁, h₁⟩
    · exact ⟨t₂, ht₂, h₂⟩
  · intro p hp
    obtain ⟨a, b, t₁, t₂, -, -, ht₁, ht₂, h₁, h₂, hav⟩ := hgoal p hp
    rcases le_total t₁ t₂ with hle | hle
    · exact ⟨a, t₁, ht₁, by linarith, h₁⟩
    · exact ⟨b, t₂, ht₂, by linarith, h₂⟩

/-- **`obligation_lb_Georgiou2025WeightedDisk_disk_weighted_wireless_0`**: weighted
evacuation of the disk by two wireless robots needs `1 + π`, over the generated model. -/
theorem Georgiou2025WeightedDisk_disk_weighted_wireless_lower :
    Claims.evacuation.obligation_lb_Georgiou2025WeightedDisk_disk_weighted_wireless_0
      Models.model_disk_weighted_wireless Models.model_disk_weighted_wireless_assumptions := by
  change RNeeds Models.model_disk_weighted_wireless (1 + Real.pi)
  refine RNeeds.of_attained ?_
  intro A hsol
  refine ⟨⟨exitInstance (circlePoint 0),
    exitInstance_wf_weighted (circlePoint_mem_sphere 0)⟩, ?_⟩
  change 1 + Real.pi ≤ A.val.dist.expect (fun _ => A.val.T)
  rw [SearchDistribution.expect_const]
  exact weighted_deadline_ge A hsol

/-- Non-vacuity of the weighted lower bound: A2 is admitted on, and solves, every
instance. -/
theorem weighted_nonvacuous :
    ∀ w, Models.model_disk_weighted_wireless.admits weightedSolver w ∧
      Models.model_disk_weighted_wireless.Solves weightedSolver w :=
  fun w => ⟨weightedSolver_admits w, weighted_solver_solves w⟩

/-- Smaller values exist in the weighted model: the idle algorithm of two robots has
cost `0` and is admitted on every instance. -/
theorem weighted_smaller_cost :
    ∃ A : Models.model_disk_weighted_wireless.Algo, ∀ w,
      Models.model_disk_weighted_wireless.admits A w ∧
        Models.model_disk_weighted_wireless.cost A w = 0 :=
  ⟨⟨idleStrategy 2, idleStrategy_admissible Models.parts_disk_weighted_wireless (show 2 = 2 from rfl) rfl
        (Or.inl rfl) disk_startIn (Or.inl rfl) Model.Algorithm.Deterministic.admitsCoinFree⟩, fun w =>
    ⟨w.2.1, by
      change (idleStrategy 2).dist.expect (fun _ => (idleStrategy 2).T) = 0
      rw [SearchDistribution.expect_const]; rfl⟩⟩

end MobilityMatters.Survey.EvacuationRows.DiskLower
