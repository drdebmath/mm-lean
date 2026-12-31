module

public import MobilityMatters.Techniques.LineSearch.Doubling
public import MobilityMatters.Survey.EvacuationLine

@[expose] public section

/-!
# Synchronized doubling: the line face-to-face upper bound

Source scope checked in `data/problems/search-evacuation/evacuation.json` in the
MobilityMatters survey repository: `line-f2f` records the Chrobak2015GroupSearch
result with time `9` and no explicit team precondition on that result entry.
The associated Chrobak lower-bound entry explicitly says `k ≥ 2`. The
source-facing theorem below conservatively keeps that team scope; the upper-bound
construction also works for every positive team, including one robot.

All robots follow the existing `LinearSearch.doublingPos`, independently of the
exit. Thus no information is needed, and `doubling_reaches` gives a single time
at which the entire team is at every legal exit. No doubling analysis is repeated.

Scope: this proves an upper bound for `model_line_f2f`, whose `GoalAll` asks for
arrival, not permanent stopping. The trajectories continue after arrival. The
exact real `RClaim` states that this strategy declares `T = 9` (the model's cost);
it is not a lower bound or a proof of optimality over all strategies. In
particular, no natural-number ceiling is used to certify the real bound.

This is a source-task adapter for the existing doubling analysis, not a new
search algorithm or a second proof of its competitive estimate. Source and
verification boundaries are recorded in `verify/line-f2f-upper-nine.md`.
-/

namespace MobilityMatters.Survey.EvacuationLine.DoublingAdapter

open MobilityMatters.Search
open MobilityMatters.Specs
open MobilityMatters.Formalization

/-- Every robot follows the same exit-independent doubling trajectory. -/
noncomputable def synchronizedPos (k : ℕ) : ℝ → Fin k → ℝ → ℝ :=
  fun _ _ t => LinearSearch.doublingPos t

/-- Every robot of the synchronized team starts at the origin: for any team size `k`, exit `x` and robot `i`, the trajectory `synchronizedPos k x i` is `0` at time `0`. This is `LinearSearch.doublingPos_zero`. -/
lemma synchronizedPos_origin (k : ℕ) (x : ℝ) (i : Fin k) :
    synchronizedPos k x i 0 = 0 :=
  LinearSearch.doublingPos_zero

/-- Every robot of the synchronized team moves at speed at most `1`: for any team size `k`, exit `x` and robot `i`, `synchronizedPos k x i` is `SpeedBounded 1`. This is `LinearSearch.doublingPos_speed`. -/
lemma synchronizedPos_speed (k : ℕ) (x : ℝ) (i : Fin k) :
    SpeedBounded 1 (synchronizedPos k x i) :=
  LinearSearch.doublingPos_speed

/-- The synchronized trajectories are causal for every team size `k`. Since the position of a robot at time `t` is `LinearSearch.doublingPos t`, whatever the exit or the other robots do, two exits give the same position and the proof is `rfl`. -/
lemma synchronizedPos_causal (k : ℕ) : Causal (synchronizedPos k) := by
  intro e e' t _ _ i s _
  rfl

/-- The synchronized strategy is physical in the equal-speed sense for every team size `k`: `EqualSpeedPhysical (synchronizedPos k) 0` is the conjunction of the three facts proved above, namely the start at the origin (`synchronizedPos_origin`), the speed bound for each exit and robot (`synchronizedPos_speed`), and causality (`synchronizedPos_causal`). -/
lemma synchronizedPos_physical (k : ℕ) :
    EqualSpeedPhysical (synchronizedPos k) 0 := by
  refine ⟨synchronizedPos_origin k, ?_, synchronizedPos_causal k⟩
  intro x i
  exact synchronizedPos_speed k x i

/-- The communication witness ignores both histories and just follows the clock. -/
lemma synchronizedPos_f2f (k : ℕ) : FaceToFaceComm (synchronizedPos k) := by
  intro i
  refine ⟨fun _ _ t => LinearSearch.doublingPos t, ?_⟩
  intro e t
  rfl

/-- One witness time works simultaneously for all robots, not just separately. -/
theorem synchronizedPos_reaches (k : ℕ) (x : ℝ) (hx : LineExit x) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 9 * |x| ∧ ∀ i : Fin k, synchronizedPos k x i t = x := by
  obtain ⟨t, ht0, ht9, htx⟩ := LinearSearch.doubling_reaches x hx
  exact ⟨t, ht0, ht9, fun _ => htx⟩

/-- All robots reach each legal exit within nine times its distance. -/
theorem synchronizedPos_goal (k : ℕ) (x : ℝ) (hx : LineExit x) :
    GoalAll (synchronizedPos k) 9 |x| x := by
  obtain ⟨t, ht0, ht9, ht⟩ := synchronizedPos_reaches k x hx
  intro i
  exact ⟨t, ht0, ht9, ht i⟩

/-- A face-to-face line strategy with declared real competitive ratio nine. -/
noncomputable def doublingF2FStrategy (k : ℕ) : LineF2FStrategy k where
  γ := synchronizedPos k
  T := 9
  physical := synchronizedPos_physical k
  comm := synchronizedPos_f2f k

/-- The model's real cost is exactly nine, without rounding to a natural number. -/
lemma doublingF2FStrategy_cost (k : ℕ) (w : (model_line_f2f k).World) :
    (model_line_f2f k).cost (doublingF2FStrategy k) w = (9 : ℝ) := rfl

/-- A generic positive team has a solving strategy of declared real cost nine.
This is an exact-cost existence statement, not an optimality theorem. -/
theorem line_f2f_exact_nine (k : ℕ) (_hk : 0 < k) :
    RClaim (model_line_f2f k) Bound.finite Bound.finite Bound.finite
      (RBound.exact 9) := by
  refine ⟨doublingF2FStrategy k, trivial, trivial, trivial, ?_, ⟨(⟨1, by simp [LineExit]⟩ : LineInstance), trivial⟩, ?_⟩
  · intro w
    exact doublingF2FStrategy_cost k w
  · intro w _
    exact synchronizedPos_goal k w.val w.property

/-- The exact-cost witness also satisfies the survey's real upper-bound shape. -/
theorem line_f2f_atMost_nine (k : ℕ) (hk : 0 < k) :
    RClaim (model_line_f2f k) Bound.finite Bound.finite Bound.finite
      (RBound.atMost 9) := by
  obtain ⟨A, ha, hc, hb, hcost, hsol⟩ := line_f2f_exact_nine k hk
  exact ⟨A, ha, hc, hb, RBound.exact_atMost hcost, hsol⟩

/-- The Chrobak2015GroupSearch upper-bound obligation, in its source scope
`k ≥ 2`. This does not discharge either lower-bound or optimality obligation. -/
theorem obligation_Chrobak2015GroupSearch_line_f2f_1 (k : ℕ) (hk : 2 ≤ k) :
    Claims.evacuation.obligation_Chrobak2015GroupSearch_line_f2f_1
      (model_line_f2f k) rfl := by
  exact line_f2f_atMost_nine k (by omega)

/-- The numerical existential conclusion of Baeza-Yates--Schott for exactly
two robots. This does not transcribe that paper's slowdown-and-fetch protocol. -/
theorem obligation_BaezaYates1995Parallel_line_f2f_0 :
    Claims.evacuation.obligation_BaezaYates1995Parallel_line_f2f_0
      (model_line_f2f 2) rfl :=
  line_f2f_atMost_nine 2 (by decide)

/-- There is one physical, contact-only witness that solves every admitted exit
for each source team, rather than a separate strategy chosen after seeing it. -/
theorem synchronized_uniform_solver (k : ℕ) (_hk : 2 ≤ k) :
    ∃ A : (model_line_f2f k).Algo, ∀ w : (model_line_f2f k).World,
      (model_line_f2f k).admits A w ∧ (model_line_f2f k).Solves A w := by
  refine ⟨doublingF2FStrategy k, ?_⟩
  intro w
  exact ⟨trivial, synchronizedPos_goal k w.val w.property⟩

#print axioms line_f2f_exact_nine
#print axioms synchronizedPos_reaches
#print axioms obligation_Chrobak2015GroupSearch_line_f2f_1
#print axioms obligation_BaezaYates1995Parallel_line_f2f_0
end MobilityMatters.Survey.EvacuationLine.DoublingAdapter
