module

public import MobilityMatters.Survey.Dispersion.UniformRotorGlobal

@[expose] public section

/-!
# Shared helpers of `UniformRotorGlobalMacro` and `UniformRotorGlobalPrephase`

One proof of each helper that the two files used to prove separately (hub task 7767,
found at 334e0a4b3). Both files import this module and keep their old public names
(`mac_others_eq` / `others_eq`, `mac_step` / `step'`, `mac_rankOf_lt` / `rankOf_lt`) as
thin applications, statements unchanged. All three proofs use only definitions from
`UniformRotorGlobal` (`gview`, `GMem`, `GRun.rankOf`, `GRun.hstep`, `GReg.dec_enc`),
so they elaborate identically in this module.

| source | Lean name | status |
|---|---|---|
| (helper) the others of the global view are every agent but `i` | `others_eq` | PROVED |
| (helper) one-round unfolding of a global run through `gcore` | `GRun.step'` | PROVED |
| (helper) every rank is below the number of agents | `GRun.rankOf_lt` | PROVED |
-/

namespace MobilityMatters.Survey.Dispersion.Shared

open MobilityMatters.Common
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.UniformRotor
open MobilityMatters.Survey.Dispersion.UniformRotorGlobal

/-- The lights of the others in the global view: every agent but `i`. -/
theorem others_eq {n D k : ℕ} (G : PortGraph (Fin n) D) (pos : Fin k → Fin n)
    (lt : Fin k → GMem D) (i : Fin k) :
    (gview G pos lt i).others = (Finset.univ.filter fun a => a ≠ i).val.map lt := by
  simp only [gview, Finset.filter_val]
  generalize (Finset.univ : Finset (Fin k)).val = s
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    by_cases h : a = i
    · subst h; simp [ih]
    · simp [h, ih]

namespace GRun

variable {n D k : ℕ} (R : GRun n D k)

/-- One-round unfolding of a global run: the next position, memory and rotor register of
agent `i` are given by `moveTo` and the components of `gcore` applied to its global view
at time `t`. -/
theorem step' (t : ℕ) (i : Fin k) :
    R.pos (t + 1) i = moveTo R.G (R.pos t i) (gcore D (gview R.G (R.pos t) (R.lt t) i)).2.2 ∧
    (R.lt (t + 1) i).mem = (gcore D (gview R.G (R.pos t) (R.lt t) i)).1 ∧
    rg (R.lt (t + 1) i) = (gcore D (gview R.G (R.pos t) (R.lt t) i)).2.1 := by
  obtain ⟨h1, h2⟩ := R.hstep t i
  refine ⟨h1, ?_, ?_⟩
  · rw [h2]; rfl
  · rw [h2]; exact GReg.dec_enc _

/-- Every rank is below the number of agents: `R.rankOf a < k`, since the agents with a
smaller label form a proper subset of all agents (it misses `a`). -/
theorem rankOf_lt (a : Fin k) : R.rankOf a < k := by
  unfold MobilityMatters.Survey.Dispersion.UniformRotorGlobal.GRun.rankOf
  have h := Finset.card_lt_card ((Finset.filter_ssubset (s := Finset.univ)
    (p := fun b => R.lab b < R.lab a)).2 ⟨a, Finset.mem_univ _, lt_irrefl _⟩)
  rw [Finset.card_univ, Fintype.card_fin] at h
  exact h

end GRun

end MobilityMatters.Survey.Dispersion.Shared
