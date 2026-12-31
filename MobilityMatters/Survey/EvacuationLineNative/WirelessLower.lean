module

public import MobilityMatters.Survey.EvacuationTwoRunLower
public import MobilityMatters.Survey.EvacuationLineNative.Wireless
public import MobilityMatters.Survey.EvacuationLineNative.Contract

@[expose] public section

/-!
# Wireless ratio three in the generated native line model

The adversary uses two LEGAL, admitted worlds of the fixed algorithm's team.
Only their hidden point and singleton exit set differ. In particular, radius,
ray, domain, start, faults and every other shape field remain unchanged: no
auxiliary field supplies a sign oracle. The distance is two, strictly beyond
the boundary excluded in the 2021 source. Native communication gives agreement
of these two actual runs before discovery; no extension to a globally causal
exit-indexed program, especially on invalid inputs, is made.

The existing native upper construction supplies exact declared cost three and
nonvacuity. The lower bound concerns the unchanged real cost, not `Nat.ceil`
and not the task-local distance-scaled deadline. These are exports of existing
source obligations, not additional counted results.
-/

namespace MobilityMatters.Survey.EvacuationLine.Native.WirelessLower

/-!
Stated over the parts of the composed engine since task 90 (16 Nov 2026): the statements about
the variant read `Models.parts_line_wireless` in place of `Models.axes_line_wireless`, and
`rawPlus` reads the composed engine's copy of `instanceOf`; each is checked equal to its reference
text by `rfl` in `Assemble/Search/RestateCheckCleanup.lean`.
-/

open Classical
open MobilityMatters.Search
open MobilityMatters.Specs
open MobilityMatters.Assemble.Search
open MobilityMatters.Assemble.Search.Compose
open MobilityMatters.Assemble.Search.Assumptions
open MobilityMatters.Formalization
open MobilityMatters.Survey.Evacuation

/-- The generated native model of the line with wireless communication; all worlds, algorithms, admission, solving and cost below are read in it. -/
noncomputable abbrev nativeModel : Model := Models.model_line_wireless

/-- The Euclidean plane `ℝ²`, in which the line is embedded along the first axis and robot trajectories take values. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The exit at `(2, 0)`, at distance two from the origin start on the positive side of the line. -/
noncomputable def plusExit : Plane := !₂[2, 0]
/-- The exit at `(-2, 0)`, the mirror image of `plusExit`, also at distance two from the start. -/
noncomputable def minusExit : Plane := !₂[-2, 0]

/-- `hiddenOf .line` is `(2,0)`; retain the entire standard instance. -/
noncomputable def rawPlus (k : ℕ) : SearchInstance :=
  instanceOf .line .one k

/-- Change ONLY the hidden point and its singleton exit set. -/
noncomputable def rawMinus (k : ℕ) : SearchInstance :=
  { rawPlus k with hidden := minusExit, exits := {minusExit} }

 theorem rawPlus_wellFormed (k : ℕ) (hk : 0 < k) :
    WellFormed Models.parts_line_wireless (rawPlus k) := by
  have hrobots : RobotsOk Models.parts_line_wireless k := by
    change 1 ≤ k
    omega
  exact wellFormed_instanceOf Models.parts_line_wireless .line .one k hrobots hk
    (exitsOne_ok_instanceOf _ _ _) (line_ok_instanceOf _ _) trivial (fun h => nomatch h)

 theorem rawMinus_wellFormed (k : ℕ) (hk : 0 < k) :
    WellFormed Models.parts_line_wireless (rawMinus k) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial, fun h => nomatch h⟩
  · change 1 ≤ k
    omega
  · change ({minusExit} : Finset Plane).card = 1
    simp
  · change (0 : ℝ) = 0 ∧ LineExit (-2) ∧ lineAxis = lineAxis ∧
      (0 : Plane) = 0 ∧ minusExit ∈ ({minusExit} : Finset Plane)
    exact ⟨rfl, by norm_num [LineExit], rfl, rfl, Finset.mem_singleton_self _⟩
  · change 0 < k
    exact hk
  · change 0 < k
    exact hk
  · change (∅ : Finset ℕ).card ≤ 0
    simp

 theorem raw_sameShape (k : ℕ) : SameShape (rawPlus k) (rawMinus k) := by
  simp [SameShape, rawPlus, rawMinus, instanceOf, exitsOf]

/-- In particular, radius is fixed at ONE, not a signed encoding of distance. -/
 theorem raw_radius_fixed (k : ℕ) :
    (rawPlus k).radius = 1 ∧ (rawMinus k).radius = 1 := ⟨rfl, rfl⟩

 theorem raw_no_faults (k : ℕ) :
    (rawPlus k).faulty = ∅ ∧ (rawMinus k).faulty = ∅ := ⟨rfl, rfl⟩

 theorem raw_singletons (k : ℕ) :
    (rawPlus k).exits = {plusExit} ∧ (rawMinus k).exits = {minusExit} := ⟨rfl, rfl⟩

 theorem distance_plus : dist (0 : Plane) plusExit = 2 := by
  change dist (0 : Plane) (!₂[2, 0] : Plane) = 2
  rw [zero_eq_linePoint, dist_line]
  norm_num

 theorem distance_minus : dist (0 : Plane) minusExit = 2 := by
  change dist (0 : Plane) (!₂[-2, 0] : Plane) = 2
  rw [zero_eq_linePoint, dist_line]
  norm_num

 theorem distance_separation : dist plusExit minusExit = 2 * (2 : ℝ) := by
  change dist (!₂[2, 0] : Plane) (!₂[-2, 0] : Plane) = 2 * (2 : ℝ)
  rw [dist_line]
  norm_num

 theorem source_strict_distance :
    1 < |plusExit 0| ∧ 1 < |minusExit 0| := by
  norm_num [plusExit, minusExit]

/-- The legal native world with hidden point and singleton exit set `plusExit`, for a team of positive size `k` (the hypothesis `0 < k` is needed for well-formedness). -/
noncomputable def plusWorld (k : ℕ) (hk : 0 < k) : nativeModel.World :=
  ⟨rawPlus k, rawPlus_wellFormed k hk⟩

/-- The legal native world that differs from `plusWorld k hk` only in hidden point and exit set, which are `minusExit`. -/
noncomputable def minusWorld (k : ℕ) (hk : 0 < k) : nativeModel.World :=
  ⟨rawMinus k, rawMinus_wellFormed k hk⟩

/-- Positivity comes from the fixed algorithm's admissibility, not its world. -/
 theorem algorithm_team_positive (A : nativeModel.Algo) : 0 < A.val.k := by
  have hadm : Admissible Models.parts_line_wireless A.val := A.property
  have hk : 1 ≤ A.val.k := hadm.1
  omega

 theorem plus_admitted (A : nativeModel.Algo) :
    nativeModel.admits A (plusWorld A.val.k (algorithm_team_positive A)) := rfl

 theorem minus_admitted (A : nativeModel.Algo) :
    nativeModel.admits A (minusWorld A.val.k (algorithm_team_positive A)) := rfl

/-- Use native `CommOk` on legal worlds and the algorithm's actual coins.
Either `Found` branch would contradict the corresponding actual non-discovery.
The `Learns` witness is unnecessary: even its latest possible time is ≤ `t`. -/
 theorem actual_pre_discovery_agreement (A : nativeModel.Algo)
    (w w' : SearchInstance)
    (hw : WellFormed Models.parts_line_wireless w)
    (hw' : WellFormed Models.parts_line_wireless w')
    (hshape : SameShape w w') :
    ∀ t, ¬ Reached (A.val.γ w A.val.coins) w.hidden t →
      ¬ Reached (A.val.γ w' A.val.coins) w'.hidden t →
      ∀ i, A.val.γ w A.val.coins i t = A.val.γ w' A.val.coins i t := by
  intro t hp hm i
  by_contra hne
  have hcomm : CommOk .wireless A.val w w' :=
    A.property.2.2.2.2.1 w w' hw hw'
  obtain ⟨j, u, _, hut, hfound⟩ := CommOk.found hcomm hshape A.val.coins i t hne
  rcases hfound with hf | hf
  · obtain ⟨v, hv0, hvu, hv⟩ := hf
    exact hp ⟨j, v, hv0, hvu.trans hut, hv⟩
  · obtain ⟨v, hv0, hvu, hv⟩ := hf
    exact hm ⟨j, v, hv0, hvu.trans hut, hv⟩

/-- Native success reaches an ACTUAL member of the exit set. Singleton
membership, not merely the hidden point's legality, identifies that arrival. -/
 theorem singleton_arrivals (A : nativeModel.Algo) (w : nativeModel.World)
    (hexits : w.val.exits = {w.val.hidden}) (hfaults : w.val.faulty = ∅)
    (hd : dist w.val.start w.val.hidden = 2)
    (hsol : nativeModel.Solves A w) :
    ∀ i, ∃ t, 0 ≤ t ∧ t ≤ A.val.T * 2 ∧
      A.val.γ w.val A.val.coins i t = w.val.hidden := by
  have hs := (Wireless.native_solves_iff A w).mp hsol
  intro i
  have hcorrect : i.val ∉ w.val.faulty := by rw [hfaults]; simp
  obtain ⟨t, ht0, htT, e, he, hpos⟩ := hs i hcorrect
  rw [hexits] at he
  have heq : e = w.val.hidden := Finset.mem_singleton.mp he
  exact ⟨t, ht0, by simpa only [hd] using htT, hpos.trans heq⟩

/-- The sole lower-bound argument: apply the two-run theorem to legal native
worlds of this fixed algorithm, with endpoints at ±2 and common distance two. -/
 theorem solver_ratio_ge_three (A : nativeModel.Algo)
    (hsol : ∀ w : nativeModel.World, nativeModel.admits A w → nativeModel.Solves A w) :
    3 ≤ A.val.T := by
  have hk : 0 < A.val.k := algorithm_team_positive A
  have hwP := rawPlus_wellFormed A.val.k hk
  have hwM := rawMinus_wellFormed A.val.k hk
  have startP : ∀ i, A.val.γ (rawPlus A.val.k) A.val.coins i 0 = (0 : Plane) :=
    A.property.2.1 (rawPlus A.val.k) hwP A.val.coins
  have startM : ∀ i, A.val.γ (rawMinus A.val.k) A.val.coins i 0 = (0 : Plane) :=
    A.property.2.1 (rawMinus A.val.k) hwM A.val.coins
  have speedP : ∀ i, SpeedBounded 1 (A.val.γ (rawPlus A.val.k) A.val.coins i) :=
    A.property.2.2.1 (rawPlus A.val.k) hwP
  have speedM : ∀ i, SpeedBounded 1 (A.val.γ (rawMinus A.val.k) A.val.coins i) :=
    A.property.2.2.1 (rawMinus A.val.k) hwM
  have agree : ∀ t,
      ¬ Reached (A.val.γ (rawPlus A.val.k) A.val.coins) plusExit t →
      ¬ Reached (A.val.γ (rawMinus A.val.k) A.val.coins) minusExit t →
      ∀ i, A.val.γ (rawPlus A.val.k) A.val.coins i t =
        A.val.γ (rawMinus A.val.k) A.val.coins i t :=
    actual_pre_discovery_agreement A _ _ hwP hwM (raw_sameShape A.val.k)
  have arrivalsP : ∀ i, ∃ t, 0 ≤ t ∧ t ≤ A.val.T * 2 ∧
      A.val.γ (rawPlus A.val.k) A.val.coins i t = plusExit :=
    singleton_arrivals A (plusWorld A.val.k hk) rfl rfl distance_plus
      (hsol (plusWorld A.val.k hk) rfl)
  have arrivalsM : ∀ i, ∃ t, 0 ≤ t ∧ t ≤ A.val.T * 2 ∧
      A.val.γ (rawMinus A.val.k) A.val.coins i t = minusExit :=
    singleton_arrivals A (minusWorld A.val.k hk) rfl rfl distance_minus
      (hsol (minusWorld A.val.k hk) rfl)
  exact MobilityMatters.Survey.EvacuationLine.TwoRunLower.ratio_ge_three
    (o := fun _ => (0 : Plane)) hk (by norm_num : (0 : ℝ) < 2)
    startP startM speedP speedM agree
    (fun _ => distance_plus) (fun _ => distance_minus) distance_separation
    arrivalsP arrivalsM

/-- The assembler measures the original constant ratio, not its task copy. -/
 theorem native_cost (A : nativeModel.Algo) (w : nativeModel.World) :
    nativeModel.cost A w = A.val.T := by
  change A.val.dist.expect (fun _ => A.val.T) = A.val.T
  exact SearchDistribution.expect_const _ _

/-- The attaining witness is additionally admitted, although `RNeeds` itself
only asks for a world. Thus no empty admission or absent smaller cost is used. -/
 theorem native_lower_attained_admitted (A : nativeModel.Algo)
    (hsol : ∀ w : nativeModel.World, nativeModel.admits A w → nativeModel.Solves A w) :
    ∃ w : nativeModel.World, nativeModel.admits A w ∧ 3 ≤ nativeModel.cost A w := by
  refine ⟨plusWorld A.val.k (algorithm_team_positive A), plus_admitted A, ?_⟩
  rw [native_cost]
  exact solver_ratio_ge_three A hsol

 theorem native_real_lower : RNeeds Models.model_line_wireless 3 := by
  apply RNeeds.of_attained
  intro A hsol
  obtain ⟨w, _, hw⟩ := native_lower_attained_admitted A hsol
  exact ⟨w, hw⟩

/-- Literal generated source endpoint, over the full repaired native model. -/
 theorem sourceCzyzowicz2021GroupEvacuation_line_wireless_0 :
    Claims.evacuation.obligation_lb_Czyzowicz2021GroupEvacuation_line_wireless_0
      Models.model_line_wireless Models.model_line_wireless_assumptions :=
  native_real_lower

/-- Same argument exports the generated Bampas endpoint, restricted to its source's two
robots since hub task 227 (`RNeedsAt` on the instances of team `2`): the claimed cost is the
constant `T`, so the attaining world may be the given one. -/
 theorem sourceBampas2019Speeds_line_wireless_1 :
    Claims.evacuation.obligation_lb_Bampas2019Speeds_line_wireless_1
      Models.model_line_wireless Models.model_line_wireless_assumptions := by
  intro A hsol w₀ hw₀ _ ε hε
  refine ⟨w₀, hw₀, rfl, ?_⟩
  have h3 : (3 : ℝ) ≤ nativeModel.cost A w₀ := by
    rw [native_cost]; exact solver_ratio_ge_three A hsol
  show (3 : ℝ) - ε ≤ nativeModel.cost A w₀
  linarith

/-- Native optimality for every fixed source team `k ≥ 2`, reusing the upper. -/
 theorem nativeModelLineWirelessOptimal3 (k : ℕ) (hk : 2 ≤ k) :
    RClaim Models.model_line_wireless (Bound.exact k) Bound.finite Bound.finite
      (RBound.exact 3) ∧ RNeeds Models.model_line_wireless 3 :=
  ⟨Wireless.nativeModelLineWirelessDeclaredCost3 k hk, native_real_lower⟩

/-- Literal generated optimality endpoint; finite teams permit choosing two. -/
 theorem sourceOptimal_time_line_wireless :
    Claims.evacuation.obligation_optimal_time_line_wireless
      Models.model_line_wireless Models.model_line_wireless_assumptions := by
  obtain ⟨A, _, hc, hb, ht, hs⟩ :=
    Wireless.nativeModelLineWirelessDeclaredCost3 2 (by decide)
  exact ⟨⟨A, trivial, hc, hb, ht, hs⟩, native_real_lower⟩

/-- Retain the upper's entire physical program, changing only declared cost.
This is an admissible algorithm, not a claimed cost-two solver. -/
noncomputable def smallerPlan (k : ℕ) : SearchStrategy :=
  { Wireless.clonedPlanStrategy k with T := 2 }

 theorem smaller_admissible (k : ℕ) (hk : 2 ≤ k) :
    Admissible Models.parts_line_wireless (smallerPlan k) := by
  have ha := Wireless.native_admissible k hk
  exact ha

/-- For a team of size `k ≥ 2`, the native algorithm built from `smallerPlan k`: the cost-three solver's physical program with declared cost two. It is admissible by `smaller_admissible`. -/
noncomputable def smallerSolver (k : ℕ) (hk : 2 ≤ k) : nativeModel.Algo :=
  ⟨smallerPlan k, smaller_admissible k hk⟩

 theorem smaller_same_trajectory (k : ℕ) (hk : 2 ≤ k) (w : SearchInstance)
    (r : Fin k → ℝ) (i : Fin k) (t : ℝ) :
    (smallerSolver k hk).val.γ w r i t = (Wireless.solver k hk).val.γ w r i t := rfl

 theorem smaller_cost (k : ℕ) (hk : 2 ≤ k) (w : nativeModel.World) :
    nativeModel.cost (smallerSolver k hk) w = 2 := by
  change (smallerPlan k).dist.expect (fun _ => (2 : ℝ)) = 2
  exact SearchDistribution.expect_const _ 2

 theorem smaller_cost_admitted (k : ℕ) (hk : 2 ≤ k) :
    ∃ A : nativeModel.Algo, ∃ w : nativeModel.World,
      nativeModel.agents A = k ∧ nativeModel.admits A w ∧
      nativeModel.cost A w = 2 ∧ nativeModel.cost A w < 3 := by
  refine ⟨smallerSolver k hk, plusWorld k (by omega), rfl, rfl,
    smaller_cost k hk _, ?_⟩
  rw [smaller_cost]
  norm_num

/-- The smaller cost is rejected behaviorally, not by admission or the
algorithm type. The same physically legal paths cannot meet every deadline. -/
theorem smaller_not_uniformly_solves (k : ℕ) (hk : 2 ≤ k) :
    ¬ ∀ w : nativeModel.World, nativeModel.admits (smallerSolver k hk) w →
      nativeModel.Solves (smallerSolver k hk) w := by
  intro hsol
  have h := solver_ratio_ge_three (smallerSolver k hk) hsol
  change (3 : ℝ) ≤ 2 at h
  norm_num at h

/-- A genuine uniform cost-three solver and an admitted cost-two algorithm
coexist in the SAME native model, for every fixed `k ≥ 2`. -/
 theorem native_nonvacuous (k : ℕ) (hk : 2 ≤ k) :
    (∃ A : nativeModel.Algo, nativeModel.agents A = k ∧
      (∀ w : nativeModel.World, nativeModel.Solves A w) ∧
      (∀ w : nativeModel.World, nativeModel.cost A w = 3) ∧
      ∃ w : nativeModel.World, nativeModel.admits A w) ∧
    (∃ A : nativeModel.Algo, ∃ w : nativeModel.World,
      nativeModel.agents A = k ∧ nativeModel.admits A w ∧
      nativeModel.cost A w = 2 ∧ nativeModel.cost A w < 3) := by
  refine ⟨?_, smaller_cost_admitted k hk⟩
  exact ⟨Wireless.solver k hk, Wireless.solver_agents k hk,
    Wireless.solver_solves k hk, Wireless.solver_cost k hk,
    plusWorld k (by omega), rfl⟩

#print axioms solver_ratio_ge_three
#print axioms actual_pre_discovery_agreement
#print axioms native_real_lower
#print axioms sourceCzyzowicz2021GroupEvacuation_line_wireless_0
#print axioms sourceBampas2019Speeds_line_wireless_1
#print axioms sourceOptimal_time_line_wireless
#print axioms nativeModelLineWirelessOptimal3
#print axioms smaller_admissible
#print axioms smaller_not_uniformly_solves
#print axioms native_nonvacuous

end MobilityMatters.Survey.EvacuationLine.Native.WirelessLower
