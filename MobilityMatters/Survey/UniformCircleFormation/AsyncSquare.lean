module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly
public import MobilityMatters.Survey.UniformCircleFormation.AsyncSquareManeuvers
public import MobilityMatters.Survey.UniformCircleFormation.AsyncSquareProgress

@[expose] public section

/-!
# Uniform circle formation in ASYNC: four robots

| Source | Lean statement | Status |
| --- | --- | --- |
| Four robots, Mamino2016Square Theorem 8 | `square_solver` | PROVED (existence of a solver) |
| The cautious moves as printed, Mamino2016Square §4 | none | NOT STATED |

`square_solver` says that some local rule forms a square from every start with four distinct
positions: no event run has a collision, and every fair event run reaches the goal. The model is the
generated one: ASYNC, oblivious, no colours, a similarity frame chosen at each Look, and non-rigid
moves: a robot stops early only after a distance of at least 1. The rule is our own repaired program (`SquarePolicyTwo.twoAct squareVocab`). It
uses the seven classes and the nominal destinations of the paper. The paper leaves the critical
points of the cautious moves open ("leaving out the tricky details", p. 4), so they are ours.

Collision freedom is proved for all seven classes, by induction on the events. A rank that never
increases is constant from some event on, and then the destinations are fixed vertices of a square,
which every robot reaches in finitely many cycles.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncSquare

open MobilityMatters.Plane
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

/-- A nonincreasing sequence of natural numbers is constant from some index. -/
private theorem eventually_constant_rank (f : ℕ → ℕ) (hf : ∀ t, f (t + 1) ≤ f t) :
    ∃ T, ∀ t ≥ T, f t = f T := by
  let reached := fun n => ∃ t, f t = n
  have hex : ∃ n, reached n := ⟨f 0, 0, rfl⟩
  classical
  let minimum := Nat.find hex
  obtain ⟨T, hT⟩ := Nat.find_spec hex
  have hanti : Antitone f := antitone_nat_of_succ_le hf
  refine ⟨T, fun t ht => le_antisymm (hanti ht) ?_⟩
  calc
    f T = minimum := hT
    _ ≤ f t := Nat.find_min' hex ⟨t, rfl⟩

theorem square_solver : ∃ target : View .none → P, SolvesTeam 4 target := by
  obtain ⟨act, _, hstep, hrank, hfixed⟩ := SquareManeuvers.mamino_maneuvers
  refine ⟨SquareMotion.viewTarget act, ?_⟩
  intro r hinit
  obtain ⟨m, hp, hfair⟩ := SquareMotion.motionRun_of_eventRun r
  have hm₀ : Function.Injective (m.pos 0) := by rw [hp]; exact hinit
  have hsafe : ∀ t, Function.Injective (m.pos t) := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      cases t with
      | zero => exact hm₀
      | succ t => exact hstep m t (fun s hs => ih s (by omega))
  constructor
  · simpa only [hp] using hsafe
  · intro hf
    have hmf := hfair hf
    obtain ⟨T, hT⟩ := eventually_constant_rank (SquareManeuvers.maneuverRank m) (hrank m hsafe)
    obtain ⟨U, _, z, hz, hdest⟩ := hfixed m hmf hsafe T hT
    simpa only [hp] using SquareMotion.finishes_of_fixed_targets m hmf U z hz hdest

end MobilityMatters.Survey.UniformCircleFormation.AsyncSquare
