module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# Real-valued claims and lower bounds (`RClaim`, `RNeeds`, `RClaimAt`, `RNeedsAt`)

Split from `Formalization/Framework.lean` on 12 Nov 2026 so that a family depends only on the
shapes it uses; `Framework.lean` imports every part.  A new shape goes into a new small file,
never into `Framework/Core.lean`.
-/

namespace MobilityMatters.Formalization

/-- **A claim of the survey on a real measure**: some algorithm meets the recorded bounds
on the number of agents, on the number of colours and on the memory, meets the goal in
every instance, and its **real** measure `cost` satisfies the real bound.

This is the shape of a claim of the survey's *search* families -- `evacuation`,
`linear-search`, `patrolling` and `chauffeuring` -- whose measure is a competitive ratio
or a time that is a real number: the competitive ratio of the robot that searches for the
target, the evacuation time of the disk, the idle time of the fence.  The shape is the
one of `Claim`, with the bound of the time replaced by a bound on the real measure, and
with the same inhabitation guard (`∃ w, M.admits alg w`). -/
def RClaim (M : Model) (a c b : Bound M.World) (t : RBound M.World) : Prop :=
  ∃ alg : M.Algo,
    Bound.holds a (fun _ => M.agents alg) ∧ Bound.holds c (fun _ => M.colours alg) ∧
    Bound.holds b (fun w => M.bits alg w) ∧ RBound.holds t (fun w => M.cost alg w) ∧
    (∃ w : M.World, M.admits alg w) ∧
    ∀ w : M.World, M.admits alg w → M.Solves alg w

/-- **A lower bound of the survey on a real measure**, read as a **supremum**: every
algorithm that meets the goal in *every* instance has a real measure that comes
arbitrarily close to `r` -- for every `ε > 0` there is an instance in which its real
measure is at least `r - ε`.

This is the survey's own reading of a lower bound on the **competitive ratio**: the
**adversary** chooses the instance (the position of the target, the position of the exit),
so the bound says that every strategy that succeeds in every instance has a competitive
ratio of at least `r`.  It is the shape of the Framework's `Needs` for the measures that
depend on the instance, and not the per-instance one: "a strategy that claims less than `r`
fails in *every* instance" is a stronger claim, and not the statement of the papers.

The bound is a **supremum** of the measure over the instances, and not a maximum of it,
because a competitive ratio is very often not attained: the doubling strategy on the line
has competitive ratio `9`, but no target gives exactly the ratio `9` -- the targets just
beyond a turning point give ratios that come arbitrarily close to `9`
(`MobilityMatters.Survey.LinearSearch.doublingRatioAt_tends_to_nine`).  A reading that
asks for an instance whose measure is at least `r` would therefore be *false* for a
lower bound that the survey records as true; the reading here asks only for an instance
whose measure is at least `r - ε`, for every `ε > 0`, which is what "the supremum of the
measure is at least `r`" says. -/
def RNeeds (M : Model) (r : ℝ) : Prop :=
  ∀ alg : M.Algo, (∀ w : M.World, M.admits alg w → M.Solves alg w) →
    ∀ ε > 0, ∃ w : M.World, r - ε ≤ M.cost alg w

/-- **The attained reading of a lower bound of the survey on a real measure**: every
algorithm that meets the goal in *every* instance has a real measure of at least `r` in
*some* instance.

This is the reading that asks the bound to be *reached*, and it is stronger than
`RNeeds`: the supremum of the measure over the instances may be `r` without any instance
reaching it. -/
def RNeeds.attained (M : Model) (r : ℝ) : Prop :=
  ∀ alg : M.Algo, (∀ w : M.World, M.admits alg w → M.Solves alg w) →
    ∃ w : M.World, r ≤ M.cost alg w

/-- **An attained lower bound is a supremum lower bound.**  If some instance of every
algorithm that meets the goal in every instance has a real measure of at least `r`, then
for every `ε > 0` some instance has a real measure of at least `r - ε`. -/
theorem RNeeds.of_attained {M : Model} {r : ℝ} (h : RNeeds.attained M r) : RNeeds M r := by
  intro alg hsol ε hε
  obtain ⟨w, hw⟩ := h alg hsol
  have h1 : r - ε ≤ r := by linarith
  exact ⟨w, h1.trans hw⟩

/-- **A measure that does not depend on the instance: the two readings agree.**  When the
real measure of an algorithm is the same in every instance, the supremum reading of a
lower bound (`RNeeds`) and the attained reading (`RNeeds.attained`) say the same thing:
the measure is at least `r` if and only if it comes arbitrarily close to `r` from below.
(Most of the models of this library have such a measure -- the evacuation time, the
competitive ratio of a fixed strategy -- so the two readings agree there; the models whose
measure depends on the instance -- the `m`-ray model of the linear-search family, the graph
fence of the patrolling family -- are the ones for which the difference shows.) -/
theorem RNeeds.of_const_cost {M : Model} {r : ℝ} (hw : Nonempty M.World)
    (hc : ∀ alg : M.Algo, ∀ w : M.World, M.cost alg w = M.cost alg (Classical.choice hw)) :
    RNeeds M r ↔ RNeeds.attained M r := by
  constructor
  · intro h alg hsol
    have hε : ∀ ε > 0, r - ε ≤ M.cost alg (Classical.choice hw) := by
      intro ε hε
      obtain ⟨w, hw'⟩ := h alg hsol ε hε
      have hc' : M.cost alg w = M.cost alg (Classical.choice hw) := hc alg w
      linarith
    refine ⟨Classical.choice hw, ?_⟩
    by_contra hcon
    have hlt : r > M.cost alg (Classical.choice hw) := lt_of_not_ge hcon
    have hεpos : 0 < (r - M.cost alg (Classical.choice hw)) / 2 := by linarith
    have hbad := hε _ hεpos
    linarith
  · exact RNeeds.of_attained

/-- **An exact real claim is an upper one.** -/
theorem RClaim.exact_atMost {M : Model} {a c b : Bound M.World} {r : ℝ}
    (h : RClaim M a c b (RBound.exact r)) : RClaim M a c b (RBound.atMost r) := by
  obtain ⟨alg, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨alg, h1, h2, h3, RBound.exact_atMost h4, h5, h6⟩

/-- **An exact real claim is a lower one.** -/
theorem RClaim.exact_atLeast {M : Model} {a c b : Bound M.World} {r : ℝ}
    (h : RClaim M a c b (RBound.exact r)) : RClaim M a c b (RBound.atLeast r) := by
  obtain ⟨alg, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨alg, h1, h2, h3, RBound.exact_atLeast h4, h5, h6⟩

/-- **A real bound that depends on the instance** (11 Nov 2026, G7): some algorithm within the
bounds `a`, `c`, `b` admits an instance of the domain `D`, and on every admitted instance `w` of
`D` it meets the goal and its real measure is at most `f w`.

This is the shape of a survey bound written in the **real parameters** of the instance
(`Model.realParam`: the speed `u` of a moving target, its distance `d`), such as the competitive
ratio `(3-u)/(1-u)` of a target moving away at the speed `u`.  The domain `D` is where the
survey's bound is a real number: outside it the bound is `+∞` (`1 + 1/u` at `u = 0`) or the
survey states nothing (`m` even), and nothing is asked there.  With `D` everywhere true and a
constant `f r` it is `RClaim … (RBound.atMost r)` (`RClaimAt.of_rclaim`). -/
def RClaimAt (M : Model) (a c b : Bound M.World) (D : M.World → Prop) (f : M.World → ℝ) :
    Prop :=
  ∃ alg : M.Algo,
    Bound.holds a (fun _ => M.agents alg) ∧ Bound.holds c (fun _ => M.colours alg) ∧
    Bound.holds b (fun w => M.bits alg w) ∧
    (∃ w : M.World, M.admits alg w ∧ D w) ∧
    ∀ w : M.World, M.admits alg w → D w → M.Solves alg w ∧ M.cost alg w ≤ f w

/-- **A real lower bound that depends on the parameters of the instance** (11 Nov 2026, G7),
read as a **supremum for each value of the parameters**: every algorithm that meets the goal
in every admitted instance has, for every admitted instance `w₀` of the domain `D` and every
`ε > 0`, an admitted instance `w` **with the same parameters** (`p w = p w₀`) whose real measure
is at least `f w₀ - ε`.

`p` is the tuple of the parameters the bound is written in (the target's speed `u`, the number
of rays `m`, ...): the bound `f` is a function of them, and the adversary chooses everything
else (the side of the target, its distance when the bound does not mention it).  This is the
reading of `RNeeds` for each value of the parameters; with no parameter it is `RNeeds`. -/
def RNeedsAt {ι : Type} (M : Model) (p : M.World → ι) (D : M.World → Prop)
    (f : M.World → ℝ) : Prop :=
  ∀ alg : M.Algo, (∀ w : M.World, M.admits alg w → M.Solves alg w) →
    ∀ w₀ : M.World, M.admits alg w₀ → D w₀ → ∀ ε > 0,
      ∃ w : M.World, M.admits alg w ∧ p w = p w₀ ∧ f w₀ - ε ≤ M.cost alg w

/-- **A constant real claim is a real claim on every instance.** -/
theorem RClaimAt.of_rclaim {M : Model} {a c b : Bound M.World} {r : ℝ}
    (h : RClaim M a c b (RBound.atMost r)) : RClaimAt M a c b (fun _ => True) (fun _ => r) := by
  obtain ⟨alg, h1, h2, h3, h4, ⟨w, hw⟩, h6⟩ := h
  exact ⟨alg, h1, h2, h3, ⟨w, hw, trivial⟩, fun w hw _ => ⟨h6 w hw, h4 w⟩⟩

/-- **A lower bound attained at an instance with the same parameters** discharges the
supremum reading. -/
theorem RNeedsAt.of_attained {ι : Type} {M : Model} {p : M.World → ι} {D : M.World → Prop}
    {f : M.World → ℝ}
    (h : ∀ alg : M.Algo, (∀ w : M.World, M.admits alg w → M.Solves alg w) →
      ∀ w₀ : M.World, M.admits alg w₀ → D w₀ →
        ∃ w : M.World, M.admits alg w ∧ p w = p w₀ ∧ f w₀ ≤ M.cost alg w) :
    RNeedsAt M p D f := by
  intro alg hsol w₀ hw₀ hD ε hε
  obtain ⟨w, hw, hp, hf⟩ := h alg hsol w₀ hw₀ hD
  exact ⟨w, hw, hp, by linarith⟩

/-- **A lower bound on the real measure follows from a uniform one.**  If every algorithm
that meets the goal in every instance has a real measure of at least `r` in every instance,
and the family has an instance, then no algorithm that meets the goal in every instance has
a real measure below `r`. -/
theorem RNeeds.of_le {M : Model} {r : ℝ} (hw : Nonempty M.World)
    (h : ∀ alg : M.Algo, (∀ w : M.World, M.admits alg w → M.Solves alg w) →
      ∀ w : M.World, r ≤ M.cost alg w) :
    RNeeds M r := by
  intro alg hsol ε hε
  obtain ⟨w⟩ := hw
  have h1 : r - ε ≤ r := by linarith
  exact ⟨w, h1.trans (h alg hsol w)⟩

end MobilityMatters.Formalization
