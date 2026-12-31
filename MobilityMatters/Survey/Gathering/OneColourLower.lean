module

public import MobilityMatters.Survey.Gathering.OneColourAdversary
public import MobilityMatters.Survey.Gathering.ThreeColourSolves

@[expose] public section

/-!
# One colour does not suffice for full-light SSYNC gathering

The counterexample uses the native fair execution and chirality-preserving
frames.  The accompanying nonvacuity certificate gives a program solving every
admitted start, and a one-colour program admitted on an injective three-robot
start.  The three-colour witness does not establish the two-colour upper bound.
-/

namespace MobilityMatters.Survey.Gathering.OneColourLower

open Classical MobilityMatters MobilityMatters.Common MobilityMatters.Plane
open MobilityMatters.Assemble.Plane MobilityMatters.Formalization
open MobilityMatters.Survey.Gathering.Models
open MobilityMatters.Survey.Gathering.Bridge

/-- The survey's uniform one-colour impossibility, over its actual model. -/
theorem question :
    QuestionOn (Compose.compose axes_lights_ssync goal_lights_ssync parts_lights_ssync) (fun _ =>
        True) Bound.finite (Bound.atMost (fun _ => 1)) Bound.finite Bound.finite := by
  rintro ⟨⟨k, alg, hadm⟩, _, hc, _, _, ⟨w, _, _⟩, hall⟩
  have hcle : alg.c ≤ 1 := hc w
  have hcpos : 0 < alg.c := Nat.zero_lt_of_lt (show Fin alg.c from alg.initLight).isLt
  have hc1 : alg.c = 1 := by omega
  have hk : 3 ≤ k := hadm.2.2
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  let inst : PlaneInstance (m + 2) := ⟨fun i => toP (((i : ℕ) : ℝ), (0 : ℝ)), 0⟩
  have hinj : Function.Injective inst.start := by
    intro i j hij
    have h := congrArg ofP hij
    simp only [inst, ofP_toP] at h
    have h' : ((i : ℕ) : ℝ) = ((j : ℕ) : ℝ) := congrArg Prod.fst h
    exact Fin.ext (by exact_mod_cast h')
  have hw : parts_lights_ssync.WellFormed axes_lights_ssync goal_lights_ssync
      ⟨m + 2, inst⟩ := ⟨hadm.2.2, trivial, trivial⟩
  exact OneColourAdversary.not_solves (alg.at inst.pattern) hc1 (Compose.Parts.algoAdmissible_at _
      hadm _) inst hw hinj
    (hall ⟨⟨m + 2, inst⟩, hw⟩ rfl trivial)

/-- The lower-bound model has a global solver, and smaller-colour programs
are admitted on a start with three distinct occupied points. -/
theorem nonvacuous :
    (∃ alg : (Compose.compose axes_lights_ssync goal_lights_ssync parts_lights_ssync).Algo,
      ∀ w, (Compose.compose axes_lights_ssync goal_lights_ssync parts_lights_ssync).admits alg w →
          (Compose.compose axes_lights_ssync goal_lights_ssync parts_lights_ssync).Solves alg w) ∧
    (∃ (alg : (Compose.compose axes_lights_ssync goal_lights_ssync parts_lights_ssync).Algo) (w :
        (Compose.compose axes_lights_ssync goal_lights_ssync parts_lights_ssync).World),
      (Compose.compose axes_lights_ssync goal_lights_ssync parts_lights_ssync).admits alg w ∧
          (Compose.compose axes_lights_ssync goal_lights_ssync parts_lights_ssync).colours alg = 1 ∧
        Function.Injective w.1.2.start) := by
  refine ⟨⟨Variants.Gathering.ThreeColourWitness.algorithm,
    ThreeColourSolves.algorithm_solves⟩, ?_⟩
  let a := idlePlaneAlgo axes_lights_ssync 3
  have ha : parts_lights_ssync.AlgoAdmissible axes_lights_ssync goal_lights_ssync a :=
    Compose.Parts.idle_algoAdmissible parts_lights_ssync rfl (by change 3 ≤ 3; omega)
  let inst : PlaneInstance 3 := ⟨fun i => toP (((i : ℕ) : ℝ), (0 : ℝ)), 0⟩
  let w : (Compose.compose axes_lights_ssync goal_lights_ssync parts_lights_ssync).World :=
    ⟨⟨3, inst⟩, ⟨by change 3 ≤ 3; omega, trivial, trivial⟩⟩
  refine ⟨⟨3, PlaneProgram.ofAlgo a, (Compose.Parts.admissible_ofAlgo _ _ ha.1 ha.2.1 ha.2.2)⟩,
      w, rfl, rfl, ?_⟩
  intro i j hij
  have h := congrArg ofP hij
  simp only [w, inst, ofP_toP] at h
  have h' : ((i : ℕ) : ℝ) = ((j : ℕ) : ℝ) := congrArg Prod.fst h
  exact Fin.ext (by exact_mod_cast h')

end MobilityMatters.Survey.Gathering.OneColourLower
