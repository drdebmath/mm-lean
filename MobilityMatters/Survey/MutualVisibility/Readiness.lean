module

public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.MutualVisibility.Goal
public import MobilityMatters.Formalization.Claims.MutualVisibility.FatFsync
public import MobilityMatters.Formalization.Claims.MutualVisibility.FstaSsync
public import MobilityMatters.Formalization.Claims.MutualVisibility.Lights
public import MobilityMatters.Formalization.Claims.MutualVisibility.LightsAsyncOneAxis
public import MobilityMatters.Formalization.Claims.MutualVisibility.LightsAsyncTime
public import MobilityMatters.Formalization.Claims.MutualVisibility.LightsSsyncNonrigid

@[expose] public section

/-!
# Mutual visibility: what the obligations reduce to, over **any** model

This file was written when the family `mutual-visibility` had no generated model.  Since
5 Nov 2026 it has one (`Survey/MutualVisibility/Models.lean`: the plane assembler with the
family `PlaneFamily.mutualVisibility`, the opaque *Look* and distinct starts), and the rows
it carries are proved in `Survey/MutualVisibility/Proofs.lean` -- the Byzantine rows from
the core below.  The tracker is `verify/survey/mutual-visibility.md`.

This file proves what can be proved **before** the model exists, over an arbitrary
`Model`, so that the rows follow at once when the model arrives, and so that the defects
of the statements are on record.  Nothing here discharges a row of the tracker: every
theorem is a **reduction** (conditional on hypotheses on the model) or a **diagnosis**.

| obligation(s) | Lean | what it says |
|---|---|---|
| the five `obligation_optimal_colours_*` rows (`lights`, `lights_ssync_nonrigid`, `lights_async_one_axis`, `fat_fsync`, `fsta_ssync`) | `optimal_colours_lights_upper_of` (the upper half only since hub task 292), `optimal_colours_lights_ssync_nonrigid_upper_of` (the upper half only since hub task 294), `optimal_colours_lights_async_one_axis_upper_of` (the upper half only since hub task 292), `optimal_colours_fat_fsync_upper_of`, `optimal_colours_fsta_ssync_upper_of` (the upper halves only since hub task 291) | IDENTITY (since the mutual-visibility 2b of 25 Nov 2026, hub tasks 291-294): each `_upper` row is the 2-colour result row of its variant (`ClaimT`; for `fat_fsync` with its time bound forgotten), and the lower halves are NOT STATED until engine task #1405; before, a REDUCTION through `colourComplexityT_of_claimT_of_questionOnT` gave the full optimality row (`ColourComplexityIsT`) |
| `obligation_optimal_time_lights_async_time` | `optimal_time_lights_async_time_iff` | the row **is** the conjunction of the result row of [Sharma2021Constant] and its constant time row |
| the former generated `Ω(1)` row (`NeedsOmegaTime M (fun _ => 1)`, before 6 Nov 2026) | `needsOmegaTime_one_iff`, `not_needsOmegaTime_one_of_bounded_size` | DIAGNOSIS of the former shape: it said nothing about time.  The row is now generated as "every solver has an admitted instance needing at least one epoch (or unbounded time)" |
| `obligation_lb_Aljohani2018Faults_byzantine_0` and the two `byzantine` optimality rows | `not_goal_of_blocker`, `not_goal_of_midpoint`, `not_goalTerminating_of_midpoint` | CORE: the geometric heart of the impossibility -- a third robot that stays on the open segment between the other two (the midpoint, say) prevents mutual visibility in every round; the bridge to a model (the Byzantine robot can be kept there) needs the model |

The **open questions** of the family are comments in the claims files:
they name no measure the model can state.
-/

namespace MobilityMatters.Survey.MutualVisibility.Readiness

open MobilityMatters.Formalization
open MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility

/-! ## Colour optimality from a result and a lower bound -/

/-- An algorithm that meets a `Claim` with at most `k` colours uses at most `k` colours,
provided it admits an instance (the bound of a claim is read instance by instance). -/
theorem colours_le_of_atMost {M : Model} {alg : M.Algo} {k : ℕ}
    (hinh : ∃ w, M.admits alg w)
    (h : Bound.holds (Bound.atMost (fun _ => k)) (fun _ : M.World => M.colours alg)) :
    M.colours alg ≤ k := by
  obtain ⟨w, -⟩ := hinh
  exact h w

/-- **Colour optimality from an upper and a uniform lower bound.**  If some algorithm with
at most `k + 1` colours meets the goal in every instance it admits, no algorithm with at
most `k` colours that admits an instance does, and every algorithm admits an instance,
then the colour complexity is `k + 1`. -/
theorem colourComplexity_of_claim_of_questionOn {M : Model} (k : ℕ)
    (hinh : ∀ alg : M.Algo, ∃ w, M.admits alg w)
    (hup : Claim M Bound.finite (Bound.atMost (fun _ => k + 1)) Bound.finite Bound.finite)
    (hlb : QuestionOn M (fun _ => True) Bound.finite (Bound.atMost (fun _ => k))
      Bound.finite Bound.finite) :
    ColourComplexityIs M (k + 1) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨alg, -, hc, -, -, hs⟩ := hup
    exact ⟨alg, colours_le_of_atMost (hinh alg) hc, hs⟩
  · intro alg hs
    by_contra hlt
    have hle : M.colours alg ≤ k := by omega
    obtain ⟨w, hw⟩ := hinh alg
    exact hlb ⟨alg, trivial, fun _ => hle, trivial, trivial, ⟨w, hw, trivial⟩,
      fun w hw _ => hs w hw⟩

/-- The same with the **per-instance** lower bound `Needs` of the colours. -/
theorem colourComplexity_of_claim_of_needs {M : Model} (k : ℕ)
    (hinh : ∀ alg : M.Algo, ∃ w, M.admits alg w)
    (hup : Claim M Bound.finite (Bound.atMost (fun _ => k + 1)) Bound.finite Bound.finite)
    (hlb : Needs M (fun alg _ => M.colours alg) (k + 1)) :
    ColourComplexityIs M (k + 1) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨alg, -, hc, -, -, hs⟩ := hup
    exact ⟨alg, colours_le_of_atMost (hinh alg) hc, hs⟩
  · intro alg hs
    by_contra hlt
    obtain ⟨w, hw⟩ := hinh alg
    exact hlb alg w hw (show M.colours alg < k + 1 by omega) (hs w hw)

/-- A claim with a time bound is a claim with a finite time. -/
theorem claim_finite_of_claim {M : Model} {a c b t : Bound M.World} (h : Claim M a c b t) :
    Claim M a c b Bound.finite := by
  obtain ⟨alg, ha, hc, hb, -, hs⟩ := h
  exact ⟨alg, ha, hc, hb, trivial, hs⟩

/-- **Colour optimality from an upper and a uniform lower bound, in the team-from-instance
shapes** (6 Nov 2026).  If one program with at most `k + 1` colours meets the goal on every
admitted instance (every team), and no program with at most `k` colours does, then the colour
complexity on the class of all teams is `k + 1`.  The inhabitation guard is part of `ClaimT`,
so no hypothesis on the model is needed. -/
theorem colourComplexityT_of_claimT_of_questionOnT {M : Model} (k : ℕ) {t : Bound M.World}
    (hup : ClaimT M Bound.finite (Bound.atMost (fun _ => k + 1)) Bound.finite t)
    (hlb : QuestionOnT M (fun _ => True) Bound.finite (Bound.atMost (fun _ => k))
      Bound.finite Bound.finite) :
    ColourComplexityIsT M (k + 1) Bound.finite := by
  refine ⟨?_, ?_⟩
  · obtain ⟨alg, C, hin, hc, hb, -, hs⟩ := hup
    exact ⟨alg, C, hin, hc, hb, trivial, hs⟩
  · intro alg C hin hs
    by_contra hne
    have hlt : ∀ w, Covers M Bound.finite C alg w → M.coloursAt alg w < k + 1 :=
      fun w hw => Nat.lt_of_not_le fun hle => hne ⟨w, hw, hle⟩
    obtain ⟨w₀, hw₀⟩ := hin
    exact hlb ⟨alg, C, ⟨w₀, hw₀, trivial⟩, fun w hw => Nat.lt_succ_iff.mp (hlt w hw.1),
      trivial, trivial, fun w hw => hs w hw.1⟩

open Claims.mutual_visibility

/-- **`lights`** (hub task 292, ruling of 25 Nov 2026): the colour optimality states its upper
half only (`_upper`; the one-colour lower row is NOT STATED until the round-based halt of engine
task #1405), and that half is the 2-colour row of [DiLuna2017Mutual]. -/
theorem optimal_colours_lights_upper_of (M : Model) (h : M.assumptions = assumptions_lights)
    (hup : obligation_DiLuna2017Mutual_lights_0 M h) :
    obligation_optimal_colours_lights_upper M h :=
  hup

/-- **`lights-ssync-nonrigid`** (hub task 294, ruling of 25 Nov 2026): the colour optimality
states its upper half only (`_upper`; the one-colour lower row is NOT STATED until the round-based
halt of engine task #1405), and that half is the 2-colour row of [Sharma2015Optimal]. -/
theorem optimal_colours_lights_ssync_nonrigid_upper_of (M : Model)
    (h : M.assumptions = assumptions_lights_ssync_nonrigid)
    (hup : obligation_Sharma2015Optimal_lights_ssync_nonrigid_1 M h) :
    obligation_optimal_colours_lights_ssync_nonrigid_upper M h :=
  hup

/-- **`lights-async-one-axis`** (hub task 292, ruling of 25 Nov 2026): the colour optimality
states its upper half only (`_upper`; the one-colour lower row is NOT STATED until the halt-aware
goal of engine task #1405), and that half is the 2-colour row of [Sharma2015Optimal]. -/
theorem optimal_colours_lights_async_one_axis_upper_of (M : Model)
    (h : M.assumptions = assumptions_lights_async_one_axis)
    (hup : obligation_Sharma2015Optimal_lights_async_one_axis_1 M h) :
    obligation_optimal_colours_lights_async_one_axis_upper M h :=
  hup

/-- **`fat-fsync`** (hub task 291 C1, ruling of 25 Nov 2026): the colour optimality states its
upper half only (`_upper`; the one-colour lower row is NOT STATED: inherited from point robots,
not reproved for discs, engine tasks #718 and #1405), and that half is the 2-colour row of
[Alsaedi2022Fat] with its time bound forgotten. -/
theorem optimal_colours_fat_fsync_upper_of (M : Model) (h : M.assumptions = assumptions_fat_fsync)
    (hup : obligation_Alsaedi2022Fat_fat_fsync_1 M h) :
    obligation_optimal_colours_fat_fsync_upper M h := by
  obtain ⟨alg, C, hm⟩ := hup
  exact ⟨alg, C, hm.1, hm.2.1, hm.2.2.1, trivial, hm.2.2.2.2⟩

/-- **`fsta-ssync`** (hub task 291 C2, ruling of 25 Nov 2026): the colour optimality states its
upper half only (`_upper`; the one-state lower row is NOT STATED until the round-based halt of
engine task #1405), and that half is the 2-colour row of [Bhagat2019Visibility]. -/
theorem optimal_colours_fsta_ssync_upper_of (M : Model) (h : M.assumptions = assumptions_fsta_ssync)
    (hup : obligation_Bhagat2019Visibility_fsta_ssync_0 M h) :
    obligation_optimal_colours_fsta_ssync_upper M h :=
  hup

/-- **`lights-async-time`**: the time optimality row is, by definition, the conjunction
of the result row of [Sharma2021Constant] and its `Ω(1)` row. -/
theorem optimal_time_lights_async_time_iff (M : Model)
    (h : M.assumptions = assumptions_lights_async_time) :
    obligation_optimal_time_lights_async_time M h ↔
      obligation_Sharma2021Constant_lights_async_time_3 M h ∧
        obligation_lb_Sharma2021Constant_lights_async_time_1 M h :=
  Iff.rfl

/-! ## The `Ω(1)` time row is about the sizes, not about the time -/

/-- **`NeedsOmegaTime M (fun _ => 1)` is a statement about the sizes**: it holds exactly
when every algorithm that meets the goal admits instances of every size.  The time does not
enter: `1 ≤ c * t + c` for every `c > 0`. -/
theorem needsOmegaTime_one_iff (M : Model) :
    NeedsOmegaTime M (fun _ => 1) ↔
      ∀ alg : M.Algo, (∀ w, M.admits alg w → M.Solves alg w) →
        ∀ N : ℕ, ∃ w, M.admits alg w ∧ M.size w ≥ N := by
  constructor
  · intro h alg hs N
    obtain ⟨c, -, hN⟩ := h alg hs
    obtain ⟨w, hw, hsz, -⟩ := hN N
    exact ⟨w, hw, hsz⟩
  · intro h alg hs
    refine ⟨1, Nat.one_pos, fun N => ?_⟩
    obtain ⟨w, hw, hsz⟩ := h alg hs N
    exact ⟨w, hw, hsz, Or.inr (show 1 ≤ 1 * M.time alg w + 1 by omega)⟩

/-- **The `Ω(1)` row is false in a fixed-team model**: if the instances an algorithm admits
have at most as many points as the algorithm has robots, and some algorithm meets the goal,
then `NeedsOmegaTime M (fun _ => 1)` fails.  This is a refutation from the **shape** of
such a model (the size of the instances is bounded by the team), and it is not a result
about mutual visibility: it says that the generated row does not state the survey's
"at least one epoch" in a model whose algorithms carry their team. -/
theorem not_needsOmegaTime_one_of_bounded_size (M : Model)
    (hbound : ∀ alg w, M.admits alg w → M.size w ≤ M.agents alg)
    (hsolver : ∃ alg : M.Algo, ∀ w, M.admits alg w → M.Solves alg w) :
    ¬ NeedsOmegaTime M (fun _ => 1) := by
  intro h
  obtain ⟨alg, hs⟩ := hsolver
  obtain ⟨w, hw, hsz⟩ := (needsOmegaTime_one_iff M).1 h alg hs (M.agents alg + 1)
  have := hbound alg w hw
  omega

/-! ## The core of the Byzantine impossibility ([Aljohani2018Faults], `n = 3`) -/

/-- **A blocker prevents mutual visibility**: if, in every round in which the robots `0`
and `1` stand at distinct points, the robot `2` stands on the open segment between them,
then the run never reaches mutual visibility. -/
theorem not_goal_of_blocker (c : Run 3)
    (hblock : ∀ t, c t 0 ≠ c t 1 → c t 2 ∈ openSegment ℝ (c t 0) (c t 1)) :
    ¬ Goal c := by
  rintro ⟨hinj, T, hT⟩
  have h01 : c T 0 ≠ c T 1 := fun e => absurd (hinj T e) (by decide)
  exact hT 0 1 (by decide) 2 (by decide) (by decide) (hblock T h01)

/-- **The midpoint blocks**: a third robot that stands, in every round, at the midpoint of
the other two -- the strategy of the Byzantine robot of [Aljohani2018Faults] -- prevents
mutual visibility. -/
theorem not_goal_of_midpoint (c : Run 3) (hmid : ∀ t, c t 2 = midpoint ℝ (c t 0) (c t 1)) :
    ¬ Goal c :=
  not_goal_of_blocker c fun t _ => by
    rw [hmid t]
    exact midpoint_mem_openSegment _ _

/-- The same for the reading with termination. -/
theorem not_goalTerminating_of_midpoint (c : Run 3)
    (hmid : ∀ t, c t 2 = midpoint ℝ (c t 0) (c t 1)) : ¬ GoalTerminating c :=
  fun h => not_goal_of_midpoint c hmid (goalTerminating_imp_goal h)

/-- The same for the permanent reading. -/
theorem not_goalPermanent_of_midpoint (c : Run 3)
    (hmid : ∀ t, c t 2 = midpoint ℝ (c t 0) (c t 1)) : ¬ GoalPermanent c :=
  fun h => not_goal_of_midpoint c hmid (goalPermanent_imp_goal h)

/-- **The two correct robots never see each other** while the third stands at their
midpoint: the reading of the goal "the correct robots see each other" fails as well. -/
theorem pair_never_sees_of_midpoint (c : Run 3)
    (hmid : ∀ t, c t 2 = midpoint ℝ (c t 0) (c t 1)) (t : ℕ) :
    ¬ SeesOpaque (c t) 0 1 := by
  intro h
  exact h 2 (by decide) (by decide) (by rw [hmid t]; exact midpoint_mem_openSegment _ _)

end MobilityMatters.Survey.MutualVisibility.Readiness
