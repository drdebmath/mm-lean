module

public import MobilityMatters.Survey.Decontamination.Proofs
public import MobilityMatters.Survey.Decontamination.SearchNumber

@[expose] public section

/-!
# Non-vacuity of the corrected model of `decontamination/unknown-monotone` (hub task 841)

Contract-96 (hub task 96, `lean-hub/builds/coordinator-review/contract-96.md`), condition 4: the
corrected model `model_unknown_monotone` (`Survey/Decontamination/Models/UnknownMonotone.lean`:
distinct identifiers `ids := .unique` with the dense label space `.team`, synchronous rounds
`timing := .sync`, knowledge `.unknown`, so that the goal asks for `Goal ∧ CleanConnected ∧ Monotone`)
is not vacuous: it admits instances, some algorithm meets its goal on an admitted instance, and
not every algorithm does. Source of the model: [Ilcinkas2009Monotonicity] §1.1, p. 2.

The facts of `Survey/Decontamination/Proofs.lean` (`path2Instance_ok`, `idle_solves_path2`,
`idle_does_not_clean_path2`) are stated under `FamilyAxes` (anonymous, asynchronous agents), which
the corrected axes no longer satisfy; they are restated here over `model_unknown_monotone` itself.
The algorithms of the model are index-free programs run by the team of the instance
(`composeU`); the witness program is `idleU` (every agent stays and keeps its light).

The instance `path2InstanceU k` is the two-node path `path2Instance k` of `Proofs.lean` with the
labels `i ↦ i` (pairwise distinct, below the team, as `ids := .unique` and `labelSpace := .team`
ask; for one agent this is the label `0` of `path2Instance`).

Home base. The goal does not read the start, and the axis `initial` of the variant is
`.arbitrary` (the family's default, documented in the model's docstring), so the model admits the
dispersed two-agent start `path2Start2` of item 3; it is not a home-base start
(`path2Start2_not_homeBase`), so item 3 is **not** a witness in the source's home-base setting
(`homeBase_unknown_monotone`). The failing instance of item 4 is a home-base start
(`path2Start1_homeBase`).

| Item (brief of hub task 841) | Lean name | Status |
|---|---|---|
| 1. path2 instance admitted by the corrected axes (`k ∈ {1, 2}`, distinct labels) | `path2InstanceU_ok` | PROVED |
| 2. some algorithm is admitted on a one-agent path2 instance | `model_unknown_monotone_admits_one_agent'` | PROVED |
| 3. the idle team on both nodes of path2 meets the goal (`Goal ∧ CleanConnected ∧ Monotone`) | `idle_solves_path2_unknown_monotone` | PROVED |
| 3'. that start is admitted but is not a home base | `path2Start2_not_homeBase` | PROVED |
| 4. the one-agent idle team (home base) fails the goal on an admitted instance | `idle_one_agent_fails_unknown_monotone`, `path2Start1_homeBase` | PROVED |
| 4'. non-vacuity in one statement | `model_unknown_monotone_nonvacuous` | PROVED |
| 5. (optional) transfer to the sibling of task 56 | — | NOT STATED |
-/

namespace MobilityMatters.Survey.Decontamination.UnknownMonotoneSanity

open MobilityMatters.Common
open MobilityMatters.Graphs
open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.Decontamination
open MobilityMatters.Survey.Decontamination.Models
open MobilityMatters.Survey.Decontamination.Proofs

/-- The **two-node path with distinct labels**: the instance `path2Instance k` of `Proofs.lean`,
the agent `i` labelled `i`. -/
def path2InstanceU (k : ℕ) (hk : 1 ≤ k) (start : Fin k → Fin 2) : GraphAgentInstance :=
  { path2Instance k hk start with labels := fun i => i.val }

/-- **Item 1.** The two-node path with a team of one or two agents (labels `0` and `0, 1`) is an
instance of the corrected model: distinct labels below the team (`ids := .unique`,
`labelSpace := .team`), at most `n` agents, an arbitrary start, a connected undirected graph. -/
theorem path2InstanceU_ok (k : ℕ) (hk : 1 ≤ k) (hk2 : k ≤ 2) (start : Fin k → Fin 2) :
    parts_unknown_monotone.instanceOk axes_unknown_monotone (path2InstanceU k hk start) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, LabelSpaceOk.of_zero _ _ rfl⟩
  · show Graphs.AtMostNodes k 2
    exact ⟨hk, hk2⟩
  · intro a b hab
    exact Fin.ext hab
  · intro i
    exact Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)
  · exact ⟨hk, le_rfl, fun _ => rfl⟩
  · trivial
  · exact path2_connected
  · exact fun _ => path2_connected
  · exact fun _ u v h => h.symm
  · show 1 ≤ k
    exact hk
  · exact ComposeFacts.countable_ok _
  · rfl

/-- The **idle index-free program**: one state, one data value; every agent keeps its light and
stays. -/
noncomputable def idleProg : GraphUniformProgram where
  states := 1
  hstates := le_rfl
  dataStates := 1
  hdata := le_rfl
  init := 0
  initLight := fun _ => ⟨⟨none, 0⟩, none, ()⟩
  compute := fun _ _ v => (0, v.own, .stay)
  output := fun _ => ⟨fun _ _ => ⟨none, none, none, none⟩⟩

/-- The idle program, an algorithm of `model_unknown_monotone` (it is silent). -/
noncomputable def idleU : parts_unknown_monotone.UniformAlgo :=
  ⟨idleProg, fun _ _ _ _ => rfl⟩

/-- **Item 2.** `model_unknown_monotone` admits an algorithm on a one-agent two-node path. -/
theorem model_unknown_monotone_admits_one_agent' :
    ∃ alg : model_unknown_monotone.Algo,
      model_unknown_monotone.admits alg (path2InstanceU 1 le_rfl path2Start1) :=
  ⟨idleU, (composeU_admits _ _ _ _ _ _).2 (path2InstanceU_ok 1 le_rfl (by decide) path2Start1)⟩

/-- The two-agent instance of item 3 is admitted. -/
theorem path2InstanceU_two_admitted :
    model_unknown_monotone.admits idleU (path2InstanceU 2 (by decide) path2Start2) :=
  (composeU_admits _ _ _ _ _ _).2 (path2InstanceU_ok 2 (by decide) le_rfl path2Start2)

/-- **Item 3.** The idle team of two agents, one on each node of the two-node path, meets the goal
of the corrected model in every admitted run: the network is clean from the start, the clean part
is connected, and the strategy is monotone (the guard of the knowledge `unknown`). -/
theorem idle_solves_path2_unknown_monotone :
    model_unknown_monotone.Solves idleU (path2InstanceU 2 (by decide) path2Start2) := by
  refine (composeU_run_transfer _ _ _ idleU _).2.1.2 ?_
  refine ⟨rfl, ⟨runProgram_silent idleU.1 idleU.2 _,
    Parts.regBoundedOn_of_not_usesReg _ _ _ _ rfl⟩, ?_, ?_, ?_⟩
  · intro hf
    exact absurd hf (by decide)
  · intro hf
    exact absurd hf (by decide)
  · intro h e _ he0 _
    have hpos0 : ∀ i, (e.conf 0 i).1.1 = path2Start2 (Fin.cast h i) := by
      intro i
      rw [he0]
      rfl
    have hcover : Set.range (fun i => agentPosition e 0 i) = Set.univ := by
      refine Set.eq_univ_of_forall (fun a => ⟨Fin.cast h.symm a, ?_⟩)
      show (e.conf 0 (Fin.cast h.symm a)).1.1 = a
      rw [hpos0]
      apply Fin.ext
      rfl
    obtain ⟨hgoal, hconn, hmono⟩ :=
      path2Goal_of_cover (fun t i => agentPosition e t i) hcover
    exact ⟨fun _ => (∅ : Set (Fin 2)), hgoal, hconn, fun _ => hmono⟩

/-- The start of item 3 is admitted (`initial := .arbitrary`) but is not a home base. -/
theorem path2Start2_not_homeBase :
    ¬ homeBase_unknown_monotone (path2InstanceU 2 (by decide) path2Start2) := by
  rintro ⟨v, hv⟩
  have h01 := (hv ⟨0, by decide⟩).trans (hv ⟨1, by decide⟩).symm
  exact absurd (congrArg Fin.val h01) (by decide)

/-- The instance of item 4 has a home base: its one agent starts at the node `0`. -/
theorem path2Start1_homeBase :
    homeBase_unknown_monotone (path2InstanceU 1 le_rfl path2Start1) :=
  ⟨(0 : Fin 2), fun _ => rfl⟩

/-- **Item 4.** The idle program does not meet the goal on the admitted one-agent two-node path:
in the synchronous run where every agent acts in every round, the agent never moves, the node `1`
is never visited, and the network is never clean. -/
theorem idle_one_agent_fails_unknown_monotone :
    ¬ model_unknown_monotone.Solves idleU (path2InstanceU 1 le_rfl path2Start1) := by
  intro hsol
  obtain ⟨-, -, -, -, hgoal⟩ := (composeU_run_transfer _ _ _ idleU _).2.1.1 hsol
  have hok : parts_unknown_monotone.execOk axes_unknown_monotone
      (path2InstanceU 1 le_rfl path2Start1) rfl
      (parts_unknown_monotone.idleExecution (path2InstanceU 1 le_rfl path2Start1)).toRelaxed := by
    refine (Parts.execOk_of_glob_false _ axes_unknown_monotone rfl).2 ⟨?_, ?_, ?_, ?_⟩
    · exact Parts.idleExecution_noFaults _ _
    · intro _ t v
      exact Parts.idleExecution_boards parts_unknown_monotone _ t v
    · intro hs
      exact absurd hs (by decide)
    · intro hbh
      exact absurd hbh (by decide)
  obtain ⟨C, hg, -, -⟩ := hgoal rfl
    (parts_unknown_monotone.idleExecution (path2InstanceU 1 le_rfl path2Start1)).toRelaxed
    (Parts.idleExecution_isFSync parts_unknown_monotone _) rfl hok
  refine goal_fails_of_no_cover _ (fun _ => (0 : Fin 2)) (fun _ _ => rfl) ?_ hg
  intro hcov
  have h1 : (1 : Fin 2) ∈ Set.range (fun _ : Fin 1 => (0 : Fin 2)) := hcov ▸ Set.mem_univ _
  obtain ⟨_, hi⟩ := h1
  have h01 : (0 : Fin 2) = 1 := hi
  exact absurd h01 (by decide)

/-- **Non-vacuity of the corrected model** (contract-96, condition 4): an admitted instance on
which some algorithm meets the goal, and an admitted instance on which some algorithm fails it. -/
theorem model_unknown_monotone_nonvacuous :
    (∃ (alg : model_unknown_monotone.Algo) (w : model_unknown_monotone.World),
        model_unknown_monotone.admits alg w ∧ model_unknown_monotone.Solves alg w) ∧
      (∃ (alg : model_unknown_monotone.Algo) (w : model_unknown_monotone.World),
        model_unknown_monotone.admits alg w ∧ ¬ model_unknown_monotone.Solves alg w) :=
  ⟨⟨idleU, path2InstanceU 2 (by decide) path2Start2, path2InstanceU_two_admitted,
      idle_solves_path2_unknown_monotone⟩,
    ⟨idleU, path2InstanceU 1 le_rfl path2Start1,
      (composeU_admits _ _ _ _ _ _).2 (path2InstanceU_ok 1 le_rfl (by decide) path2Start1),
      idle_one_agent_fails_unknown_monotone⟩⟩

end MobilityMatters.Survey.Decontamination.UnknownMonotoneSanity
