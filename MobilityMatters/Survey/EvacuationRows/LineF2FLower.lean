module

public import MobilityMatters.Techniques.LineSearch.FaceToFace
public import MobilityMatters.Survey.EvacuationRows.Cone
public import MobilityMatters.Survey.EvacuationLineNative.F2F

@[expose] public section

/-!
# Face-to-face evacuation on the line: the lower bound `9`, for every team

[Bampas2019Speeds] §3.2, Lemma 3.3 and Corollary 3.4: any number of unit-speed robots that
communicate by meeting need the competitive ratio `9` to evacuate from an unknown exit on the
line (also [Chrobak2015GroupSearch] Theorem 3 and Corollary 1, whose proof leaves out the case
`tan α = 1/3`).  The rows `obligation_lb_Bampas2019Speeds_line_f2f_0`,
`obligation_lb_Chrobak2015GroupSearch_line_f2f_1` (`RNeeds 9`) and
`obligation_optimal_time_line_f2f` over the generated `model_line_f2f`.

**The argument** (a finite form of Lemma 3.3, no `lim sup`).  Suppose every exit `x`, `|x| ≥ 1`,
is evacuated by `T·|x|` with `T < c < 9`.  Fix a reference run with its exit very far.  If a
robot is at distance `d` at time `s` there, put the exit `q` on the other side at distance
`m = (s+d)/(c−1)`: its deadline is `< c·m = s + d + m`, so the robot cannot reach `q` in time
from where it is at `s`; by the face-to-face cone lemma (`Cone.agree_or_cone`), `q` was found
by the time `s − d − m`, and its finder was at `q` then in the reference run as well
(`step`).  The ratio distance/time of that finder is at least `(1+θ)/(c−2−cθ) ≥ θ + δ`
(`θ = d/s`, `δ = (9−c)/36`, `key_ineq`); after `N > 1/δ` steps a robot would be farther than
its time allows (`iterate_false`).
-/

namespace MobilityMatters.Survey.EvacuationRows.LineF2FLower

open MobilityMatters.Search
open MobilityMatters.Assemble.Search
open MobilityMatters.Assemble.Search.Compose
open MobilityMatters.Assemble.Search.Assumptions
open MobilityMatters.Formalization
open MobilityMatters.Survey.Evacuation
open MobilityMatters.Survey.EvacuationRows.Cone

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-! ## 4. The generated model -/

/-- The line instance of `k` robots with the exit at `(x, 0)`: the standard instance of the
line with only the hidden point and its singleton exit set changed. -/
noncomputable def lineInst (k : ℕ) (x : ℝ) : SearchInstance :=
  { instanceOf .line .one k with hidden := !₂[x, 0], exits := {!₂[x, 0]} }

/-- Stated over the parts of the composed engine since task 90 (16 Nov 2026); the reference text,
over `Models.axes_line_f2f`, is checked equal by `rfl` in `Assemble/Search/RestateCheckCleanup.lean`
(and `lineInst`, now read from the composed engine's copy of `instanceOf`, likewise). -/
theorem lineInst_wf (k : ℕ) (hk : 0 < k) (x : ℝ) (hx : 1 ≤ |x|) :
    WellFormed Models.parts_line_f2f (lineInst k x) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial, fun h => nomatch h⟩
  · change 1 ≤ k
    omega
  · change ({!₂[x, 0]} : Finset E).card = 1
    simp
  · change (!₂[x, 0] : E) 1 = 0 ∧ LineExit ((!₂[x, 0] : E) 0) ∧ lineAxis = lineAxis ∧
      (0 : E) = 0 ∧ (!₂[x, 0] : E) ∈ ({!₂[x, 0]} : Finset E)
    exact ⟨by simp, by simpa [LineExit] using hx, rfl, rfl, Finset.mem_singleton_self _⟩
  · change 0 < k
    exact hk
  · change 0 < k
    exact hk
  · change (∅ : Finset ℕ).card ≤ 0
    simp

/-- Any two line instances `lineInst k x` and `lineInst k y` with the same team size `k` have the same shape (same robots, start and exit-set size); only the hidden exit differs. This lets the face-to-face causality of the model compare the runs for the exits `x` and `y`. -/
theorem lineInst_shape (k : ℕ) (x y : ℝ) : SameShape (lineInst k x) (lineInst k y) := by
  simp [SameShape, lineInst, instanceOf, exitsOf]

/-- The runs of an algorithm of `model_line_f2f` that solves every instance it admits. -/
noncomputable def runsOf (A : Models.model_line_f2f.Algo)
    (hsol : ∀ w : Models.model_line_f2f.World, Models.model_line_f2f.admits A w →
      Models.model_line_f2f.Solves A w) : LineRuns A.val.k where
  γ x := A.val.γ (lineInst A.val.k x) A.val.coins
  T := A.val.T
  start x hx i :=
    A.property.2.1 _ (lineInst_wf _ (by have : 1 ≤ A.val.k := A.property.1; omega) x hx)
      A.val.coins i
  speed x hx :=
    A.property.2.2.1 _ (lineInst_wf _ (by have : 1 ≤ A.val.k := A.property.1; omega) x hx)
  line x hx i t ht :=
    A.property.2.2.2.1 _ (lineInst_wf _ (by have : 1 ≤ A.val.k := A.property.1; omega) x hx)
      A.val.coins i t ht
  causal x y hx hy := F2FCausal.of_sameRun fun i s hne =>
    A.property.2.2.2.2.1 _ _
      (lineInst_wf _ (by have : 1 ≤ A.val.k := A.property.1; omega) x hx)
      (lineInst_wf _ (by have : 1 ≤ A.val.k := A.property.1; omega) y hy)
      (lineInst_shape _ x y) A.val.coins i s hne
  solve x hx i := by
    have hk : 0 < A.val.k := by have : 1 ≤ A.val.k := A.property.1; omega
    have h := (MobilityMatters.Survey.EvacuationLine.Native.F2F.native_solves_iff A ⟨lineInst A.val.k x, lineInst_wf _ hk x hx⟩).mp
      (hsol _ rfl) i (by simp [lineInst, instanceOf])
    obtain ⟨t, ht0, htT, e, he, het⟩ := h
    have he' : e = !₂[x, 0] := Finset.mem_singleton.mp he
    have hdist : dist (lineInst A.val.k x).start (lineInst A.val.k x).hidden = |x| := by
      change dist (0 : E) (!₂[x, 0] : E) = |x|
      rw [dist_on_line (by simp) (by simp)]
      simp
    rw [hdist] at htT
    exact ⟨t, ht0, htT, het.trans he'⟩

/-- **Every solver of `model_line_f2f` claims a ratio of at least `9`.** -/
theorem nine_le_T (A : Models.model_line_f2f.Algo)
    (hsol : ∀ w : Models.model_line_f2f.World, Models.model_line_f2f.admits A w →
      Models.model_line_f2f.Solves A w) : 9 ≤ A.val.T :=
  (runsOf A hsol).nine_le (by have : 1 ≤ A.val.k := A.property.1; omega)

/-- In `model_line_f2f` the cost of an algorithm `A` on any world is its declared ratio `A.val.T`: the cost is the expectation of the constant `T` over the algorithm's distribution. -/
theorem cost_eq (A : Models.model_line_f2f.Algo) (w : Models.model_line_f2f.World) :
    Models.model_line_f2f.cost A w = A.val.T := by
  change A.val.dist.expect (fun _ => A.val.T) = A.val.T
  exact SearchDistribution.expect_const _ _

/-- **`RNeeds 9`, attained**: every solver has cost at least `9` on an admitted instance. -/
theorem lower_nine : RNeeds Models.model_line_f2f 9 := by
  apply RNeeds.of_attained
  intro A hsol
  have hk : 0 < A.val.k := by have : 1 ≤ A.val.k := A.property.1; omega
  refine ⟨⟨lineInst A.val.k 2, lineInst_wf _ hk 2 (by norm_num)⟩, ?_⟩
  exact le_of_le_of_eq (nine_le_T A hsol) (cost_eq A _).symm

/-- **[Bampas2019Speeds] §3.2 (Corollary 3.4), the generated row** — PROVED: every team of
face-to-face robots needs the ratio `9`.  Non-vacuity: `MobilityMatters.Survey.EvacuationLine.Native.F2F.nativeModelLineF2Fupper9`
(the synchronized doubling of every team `k ≥ 2`, cost `9`) in the same model. -/
theorem lb_Bampas2019Speeds_line_f2f_0 :
    Claims.evacuation.obligation_lb_Bampas2019Speeds_line_f2f_0
      Models.model_line_f2f Models.model_line_f2f_assumptions :=
  lower_nine

/-- **[Chrobak2015GroupSearch] Corollary 1, the generated row** — PROVED (the same
proposition as the row above). -/
theorem lb_Chrobak2015GroupSearch_line_f2f_1 :
    Claims.evacuation.obligation_lb_Chrobak2015GroupSearch_line_f2f_1
      Models.model_line_f2f Models.model_line_f2f_assumptions :=
  lower_nine

/-- **Optimality of `9`** — PROVED: the doubling solver of two robots declares exactly `9`
(`MobilityMatters.Survey.EvacuationLine.Native.F2F.solver_cost`), and no solver declares less. -/
theorem optimal_time_line_f2f :
    Claims.evacuation.obligation_optimal_time_line_f2f
      Models.model_line_f2f Models.model_line_f2f_assumptions := by
  refine ⟨⟨MobilityMatters.Survey.EvacuationLine.Native.F2F.solver 2 (by decide), trivial, trivial, trivial, ?_, ?_, ?_⟩, lower_nine⟩
  · intro w
    exact MobilityMatters.Survey.EvacuationLine.Native.F2F.solver_cost 2 (by decide) w
  · obtain ⟨w, -, ha, -⟩ := MobilityMatters.Survey.EvacuationLine.Native.F2F.nonvacuous 2 (by decide)
    exact ⟨w, ha⟩
  · intro w _
    exact MobilityMatters.Survey.EvacuationLine.Native.F2F.solver_solves 2 (by decide) w

end MobilityMatters.Survey.EvacuationRows.LineF2FLower

#print axioms MobilityMatters.Survey.EvacuationRows.LineF2FLower.lb_Bampas2019Speeds_line_f2f_0
#print axioms MobilityMatters.Survey.EvacuationRows.LineF2FLower.lb_Chrobak2015GroupSearch_line_f2f_1
#print axioms MobilityMatters.Survey.EvacuationRows.LineF2FLower.optimal_time_line_f2f
