module

public import MobilityMatters.Formalization.TeamFromInstance.Core
public import MobilityMatters.Formalization.TeamFromInstance.Complexity
public import MobilityMatters.Formalization.TeamFromInstance.Omega
public import MobilityMatters.Formalization.TeamFromInstance.Construction
public import MobilityMatters.Formalization.Framework.Omega

@[expose] public section

/-!
# The team from the instance: Examples

Split from `Formalization/TeamFromInstance.lean` on 12 Nov 2026; `TeamFromInstance.lean`
imports every part.  A new shape goes into a new small file, never into the core.
-/

namespace MobilityMatters.Formalization

/-! ## Toy models: the shapes are neither vacuous nor degenerate -/

/-- **An input-team model with one solver for every team**: an instance is a team, one program
meets the goal on every one. -/
def uniformTeamModel : Model where
  assumptions := []
  World := ℕ
  Algo := Unit
  goal _ _ := True
  Solves _ _ := True
  team k := k
  size k := k
  edges _ := 0
  degree _ := 0
  agents _ := 0
  colours _ := 0
  bits _ _ := 0
  time _ _ := 0
  teamAt _ k := k

/-- **`ClaimT` is satisfiable** in an input model, on every team class that has an instance. -/
theorem uniformTeamModel_claimT :
    ClaimT uniformTeamModel .finite .finite .finite .finite ∧
    ClaimT uniformTeamModel (Bound.atLeast (fun _ => 5)) .finite .finite .finite :=
  ⟨⟨(), 0, ⟨(0 : ℕ), trivial, trivial⟩, trivial, trivial, trivial, fun _ _ => trivial⟩,
   ⟨(), 0, ⟨(5 : ℕ), trivial, le_refl 5⟩, trivial, trivial, trivial, fun _ _ => trivial⟩⟩

/-- **`teamModel` with the team from the instance**: one program, run by the team of the
instance.  The team of one meets the goal everywhere, a team of two or more only on the
instances of size `0`. -/
def teamModelT : Model :=
  teamModel.teamFromInstance Unit (Knowledge.nothing _) (fun _ _ k => k)

/-- **The team of one no longer refutes the input-team impossibility**: in the old `teamModel`
the plain question is false (`teamModel_not_question`, the team-of-one program); with the team
from the instance, one program must handle every team, and the plain question holds. -/
theorem teamModelT_questionT : QuestionT teamModelT .finite .finite .finite .finite := by
  refine QuestionT.of_forall fun _ _ _ => ⟨((2, 1) : ℕ × ℕ), ⟨rfl, trivial⟩, ?_⟩
  show ¬ ((2 : ℕ) ≤ 1 ∨ (1 : ℕ) = 0)
  omega

/-- The team class `exact 1` is solvable: a sub-family claim. -/
theorem teamModelT_claimT_one : ClaimT teamModelT (Bound.exact 1) .finite .finite .finite :=
  teamFromInstance_claimT_of_family () 0 (fun k => k) (fun _ => rfl)
    ⟨((1, 0) : ℕ × ℕ), rfl, rfl⟩ (fun _ _ hT => Or.inl (le_of_eq hT))

/-- **The per-team impossibility lifts** through `teamFromInstance_questionOnT_of_fixed`: no
program meets the goal on the team class `exact 2`. -/
theorem teamModelT_questionOnT_two :
    QuestionOnT teamModelT (fun _ => True) (Bound.exact 2) .finite .finite .finite :=
  teamFromInstance_questionOnT_of_fixed (fun _ => ()) (fun _ => rfl)
    (fun _ _ h => h) (fun _ _ _ => rfl) fun (alg : ℕ) hj _ =>
      ⟨((2, 1) : ℕ × ℕ), show (2 : ℕ) = alg from hj.symm, trivial, by
        show ¬ (alg ≤ 1 ∨ (1 : ℕ) = 0)
        have : alg = 2 := hj
        omega⟩

/-- **… and its class is met**: the team of two meets the goal on its instance of size `0`. -/
theorem teamModelT_questionOnT_two_met :
    QuestionOnT.Met teamModelT (fun _ => True) (Bound.exact 2) :=
  ⟨(), 0, ((2, 0) : ℕ × ℕ), ⟨rfl, rfl⟩, trivial, Or.inr rfl⟩

/-- **`degenerateModel` with the team from the instance**: teams of two or more meet the goal
everywhere, smaller teams only on the instances of size `0`. -/
def degenerateModelT : Model :=
  degenerateModel.teamFromInstance Unit (Knowledge.nothing _) (fun _ _ k => k)

/-- **`NeedsAgents` holds**: at least two agents, team by team. -/
theorem degenerateModelT_needsAgents :
    NeedsAgents degenerateModelT 2 .finite .finite .finite := by
  intro j hj
  exact teamFromInstance_questionOnT_of_fixed (fun _ => ()) (fun _ => rfl)
    (fun _ _ h => h) (fun _ _ _ => rfl) fun (alg : ℕ) hjalg _ =>
      ⟨((alg, 1) : ℕ × ℕ), rfl, trivial, by
        show ¬ (2 ≤ alg ∨ (1 : ℕ) = 0)
        have : alg = j := hjalg
        omega⟩

/-- **… and it is met**: the teams `0` and `1` exist, and the team of two meets the goal. -/
theorem degenerateModelT_needsAgents_met :
    NeedsAgents.Met degenerateModelT 2 (fun _ => True) := by
  refine ⟨fun j _ => ⟨(), ((j, 0) : ℕ × ℕ), rfl, rfl, trivial⟩,
    (), ((2, 5) : ℕ × ℕ), rfl, rfl, trivial, Or.inl le_rfl⟩

/-- **A model for the growth clause**: an instance is a team and a size, one program, the time is
`τ` of the team. -/
def teamTimeModel (τ : ℕ → ℕ) : Model where
  assumptions := []
  World := ℕ × ℕ
  Algo := Unit
  goal _ _ := True
  Solves _ _ := True
  team w := w.1
  size w := w.2
  edges _ := 0
  degree _ := 0
  agents _ := 0
  colours _ := 0
  bits _ _ := 0
  time _ w := τ w.1
  teamAt _ w := w.1

/-- **`Ω(k)` time, with the growth clause, holds when the time is the team.** -/
theorem teamTimeModel_needsOmegaT :
    NeedsOmegaT (teamTimeModel id) (fun alg w => (teamTimeModel id).time alg w)
      (fun w => (teamTimeModel id).team w) :=
  fun _ _ => ⟨1, Nat.one_pos, fun N => ⟨((N, 0) : ℕ × ℕ), trivial, trivial, le_rfl, by
    show N ≤ 1 * N + 1
    omega⟩⟩

/-- **Without the growth clause the shape is degenerate**: in the model whose time is `0`, the
old `NeedsOmega` (size-indexed) holds for `f = team`, by the witnesses with a team of one. -/
theorem teamTimeModel_needsOmega_degenerate :
    NeedsOmega (teamTimeModel fun _ => 0) (fun alg w => (teamTimeModel fun _ => 0).time alg w)
      (fun w => (teamTimeModel fun _ => 0).team w) :=
  fun _ _ => ⟨1, Nat.one_pos, fun N => ⟨((1, N) : ℕ × ℕ), trivial, le_refl N, by
    show 1 ≤ 1 * 0 + 1
    omega⟩⟩

/-- **… and the growth clause rejects it**: a time of `0` is not `Ω(k)`. -/
theorem teamTimeModel_not_needsOmegaT :
    ¬ NeedsOmegaT (teamTimeModel fun _ => 0)
      (fun alg w => (teamTimeModel fun _ => 0).time alg w)
      (fun w => (teamTimeModel fun _ => 0).team w) := by
  intro h
  obtain ⟨c, -, hN⟩ := h () (fun _ _ _ => trivial)
  obtain ⟨w, -, -, hgrow, hle⟩ := hN (c + 1)
  have hgrow' : c + 1 ≤ w.1 := hgrow
  have hle' : w.1 ≤ c * 0 + c := hle
  omega

end MobilityMatters.Formalization
