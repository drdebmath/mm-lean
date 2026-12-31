module

public import MobilityMatters.Assemble.DecidingAgentsVerify

@[expose] public section

/-!
# The verification model of the variant `verification` of the family `deciding-agents`

ADDITIVE MODULE (task #67, step 2a, 16 Nov 2026); NOT GENERATED. The generated model files of
the family are unchanged; the variant `verification` had no model, because the assembler has no
value `given` of the axis `certificate`. This file gives its axes and ties them to the survey's
assumptions; the semantics of certificates and of the classes `MAV` / `co-MAV`
([Bampas2018Mobile], Definition 5, p.9) are in `Assemble/DecidingAgentsVerify.lean`.

The value `certificate = given` is carried by the use of `MAV` (the certificate is quantified in
it) and by `verifyAssumptions`, not by the field `DecideAxes.certificate`, whose only value is
`none` (the inductive is left unchanged).

Non-vacuity of the statement over these axes: `teamsize` has a well-formed yes-instance and a
well-formed no-instance (a lone agent on the ring `C₃` with input `natBits 1`, resp.
`natBits 2`); and `MAV` is inhabited by a non-trivial problem on both sides (`allempty_MAV`,
`allempty_compl_coMAV`).
-/

namespace MobilityMatters.Survey.DecidingAgents.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.DecidingAgents

/-- The **axes** of the variant "Any number of agents, with certificates" of the family
`deciding-agents`: `communication = local`, `direction = undirected`, `dynamics = static`,
`ids = unique`, `timing = sync`; the agents know nothing (`knowledge = none`) and not their
number (`team = unknown`), as in [Bampas2018Mobile] (pp.7-8). `certificate = given` is the
use of `MAV` (see the module docstring). -/
def axes_verification : DecideAxes where
  certificate := .none
  communication := .local_
  direction := .undirected
  dynamics := .static
  ids := .unique
  knowledge := .none
  nodeMemory := .none
  team := .unknown
  timing := .sync

/-- The verification assumptions of these axes, literally the survey's assumptions of the
variant (the equality with the generated `Claims.deciding_agents.assumptions_verification` is
`Claims.deciding_agents.verifyAssumptions_verification` in the claims file
`Formalization/Claims/DecidingAgents/Verification.lean` (task #193); this file does not import
the claims file, because the claims file imports it). -/
theorem verifyAssumptions_axes_verification :
    verifyAssumptions axes_verification =
      [("certificate", "given"), ("communication", "local"), ("direction", "undirected"),
        ("dynamics", "static"), ("ids", "unique"), ("timing", "sync")] := rfl

/-! ## Non-vacuity: a lone agent on the ring `C₃` -/

/-- The neighbour of `v` through the port `p` on `C₃`: port `0` clockwise, the other port
counter-clockwise. -/
def ring3nbr (v : Fin 3) (p : ℕ) : Fin 3 := if p = 0 then v + 1 else v - 1

/-- The ring `C₃` as a port graph. -/
def ring3 : PGraph where
  n := 3
  deg _ := 2
  nbr := ring3nbr
  back _ p := if p = 0 then 1 else 0

/-- The port graph `ring3` is `Valid`: for each node `v` and port `p < 2`, the back port is below the degree, following `p` and then the back port returns to `v`, and the back port of the back port is `p`. Proved by `interval_cases` on `p` and `decide` over `Fin 3`. Used in this file by `loneOnRing3_wf`. -/
theorem ring3_valid : ring3.Valid := by
  intro v p hp
  change Fin 3 at v
  change p < 2 at hp
  change (if p = 0 then 1 else 0) < 2 ∧ ring3nbr (ring3nbr v p) (if p = 0 then 1 else 0) = v ∧
    (if (if p = 0 then 1 else 0) = 0 then 1 else 0) = p
  revert v
  interval_cases p <;> decide

/-- The port graph `ring3` is `Simple`: no port leads to the node itself, and distinct ports `p, q < 2` of a node lead to distinct neighbours (no multi-edges). Proved by case analysis on `p`, `q` and `decide` over `Fin 3`. Used in this file by `loneOnRing3_wf`. -/
theorem ring3_simple : ring3.Simple := by
  intro v p hp
  change Fin 3 at v
  change p < 2 at hp
  change ring3nbr v p ≠ v ∧ ∀ q, q < 2 → ring3nbr v p = ring3nbr v q → p = q
  refine ⟨by revert v; interval_cases p <;> decide, fun q hq => ?_⟩
  revert v
  interval_cases p <;> interval_cases q <;> decide

/-- The port graph `ring3` is `Connected`: it has a node, and any two nodes are joined by a chain of `ring3.Adj` steps (at most two clockwise steps, via port `0`). Used in this file by `loneOnRing3_wf`; the other declarations named `ring3_connected` in the library (GrayHole, Dispersion) are about different graph types. -/
theorem ring3_connected : ring3.Connected := by
  refine ⟨by decide, fun v w => ?_⟩
  have h1 : ∀ u : Fin 3, Relation.ReflTransGen ring3.Adj u (ring3nbr u 0) :=
    fun u => Relation.ReflTransGen.single ⟨0, show 0 < 2 by decide, rfl⟩
  have h2 : ∀ u : Fin 3, Relation.ReflTransGen ring3.Adj u (ring3nbr (ring3nbr u 0) 0) :=
    fun u => (h1 u).trans (h1 (ring3nbr u 0))
  change Fin 3 at v w
  fin_cases v <;> fin_cases w
  all_goals first
    | exact Relation.ReflTransGen.refl
    | exact h1 _
    | exact h2 _

/-- A lone agent on `C₃` with the input `natBits m`. -/
def loneOnRing3 (m : ℕ) : Config where
  g := ring3
  k := 1
  start _ := (0 : Fin 3)
  inputs _ := natBits m

/-- For every `m`, the configuration `loneOnRing3 m` is well-formed (`VerifyWF`) over `axes_verification`: its graph is valid, simple and connected (`ring3_valid`, `ring3_simple`, `ring3_connected`) and the team size `1` is allowed by the axis `team = unknown` (`le_refl 1`). It makes the yes- and no-instances `teamsize_yes` / `teamsize_no` well-formed instances of the verification problem; those two theorems themselves do not use it. -/
theorem loneOnRing3_wf (m : ℕ) : VerifyWF axes_verification (loneOnRing3 m) :=
  ⟨ring3_valid, ring3_simple, ring3_connected, le_refl 1⟩

/-- **A yes-instance of `teamsize`**: a lone agent with input `1`. -/
theorem teamsize_yes : teamsize.1 (loneOnRing3 1) := fun _ => rfl

/-- **A no-instance of `teamsize`**: a lone agent with input `2`. -/
theorem teamsize_no : ¬ teamsize.1 (loneOnRing3 2) := fun h => by
  have e : natBits 2 = natBits 1 := h ⟨0, Nat.one_pos⟩
  exact absurd (natBits_injective e) (by decide)

/-- `allempty ∈ MAV` over the axes of the variant. -/
theorem verification_allempty_MAV : ∃ prog, MAV axes_verification allempty prog :=
  ⟨emptyCheck, allempty_MAV _⟩

/-- `allempty̅ ∈ co-MAV` over the axes of the variant. -/
theorem verification_allempty_compl_coMAV :
    ∃ prog, MAV axes_verification allempty.compl.compl prog :=
  ⟨emptyCheck, allempty_compl_coMAV _⟩

end MobilityMatters.Survey.DecidingAgents.Models
