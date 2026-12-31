module

public import MobilityMatters.Survey.Exploration.FiniteWordProgram

@[expose] public section

/-!
# A global solvability witness for bounded-knowledge exploration

A finite universal word exists for every finite node/action bound. The program
executes this word and terminates. Padding a connected port graph to that bound
proves coverage from every start. This is an existence witness with unrestricted
finite memory, not Reingold's logarithmic-space construction.
-/

namespace MobilityMatters.Survey.Exploration.KnownGraphWitness

open Classical
open MobilityMatters.Formalization MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Graphs MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Common MobilityMatters.Problems
open MobilityMatters.Survey.Exploration.Models
open MobilityMatters.Survey.Exploration.FiniteWordProgram

/-- Choose the finite covering word by the finite transition-system theorem. -/
noncomputable def coveringWord (N : ℕ) : List (Fin N) :=
  Classical.choose (UniversalCoverWord.exists_universal_word (V := Fin N) (A := Fin N))

theorem coveringWord_spec (N : ℕ) :
    ∀ step : Fin N → Fin N → Fin N, UniversalCoverWord.Reversible step →
      ∀ x y, UniversalCoverWord.Reaches step x y →
        UniversalCoverWord.Visits step (coveringWord N) x y :=
  Classical.choose_spec (UniversalCoverWord.exists_universal_word (V := Fin N) (A := Fin N))

/-- The chosen word covers any connected compatible port graph within the bound. -/
theorem coveringWord_covers (N : ℕ) (w : GraphAgentInstance) (hn : w.n ≤ N)
    (hc : w.H.Connected) (start v : Fin w.n) :
    UniversalCoverWord.Visits (portAction w.G) (coveringWord N) start v := by
  let _ := w.hAdj
  have hv := coveringWord_spec N (next w.G hn) (next_reversible w.G hn)
    (embedNode hn start) (embedNode hn v)
    (reaches_of_connected w.G hn hc w.compat start v)
  obtain ⟨pre, suffix, hw, hp⟩ := hv
  refine ⟨pre, suffix, hw, ?_⟩
  rw [eval_embed] at hp
  exact Fin.castLE_injective hn hp

/-- The finite-word algorithm is packaged for the generated base model. -/
noncomputable def knownAlgorithm (N : ℕ) : (Compose.compose axes_known_n familyGoal true parts_known_n).Algo :=
  ⟨wordAlgorithm (coveringWord N), wordProgram_admissible (coveringWord N)⟩

/-- Programs may depend on the announced bound, and always use one agent. -/
noncomputable def knownFamily : model_known_n.Algo :=
  ⟨knownAlgorithm, fun _ => rfl⟩

/-- Every admitted graph is explored and the agent eventually stops under every
fair admitted execution, including arbitrary inactive rounds. -/
theorem knownFamily_solves :
    ∀ w, model_known_n.admits knownFamily w → model_known_n.Solves knownFamily w := by
  intro ww hadmit
  rcases ww with ⟨w, N⟩
  change w.n ≤ N ∧ w.team = 1 ∧ parts_known_n.instanceOk axes_known_n w at hadmit
  rcases hadmit with ⟨hn, hteam, hok⟩
  have hgoodcount : 1 ≤ w.goodCount := hok.2.2.2.1.1
  have hc : w.H.Connected := hok.2.2.2.2.2.2.1 (by trivial)
  change parts_known_n.graphTask axes_known_n (wordAlgorithm (coveringWord N)) w
    (fun e => parts_known_n.read
      (wordAlgorithm (coveringWord N)) w e)
  refine ⟨hteam.symm, ⟨wordProgram_admissible _, ?_⟩, fun _ => hteam, ?_, ?_⟩
  · exact Compose.Parts.regBoundedOn_of_regBits_zero parts_known_n axes_known_n _ _ (fun _ => rfl)
  · intro h
    exact absurd h (by decide)
  · intro h e htiming h0 hexec
    let i : Fin (wordProgram (coveringWord N)).agents := ⟨0, by simp [wordProgram]⟩
    have hgood : i ∈ goodTeamOf (p := wordProgram (coveringWord N)) (w := w) := by
      change i ∈ Finset.univ.filter (fun j => j.val < w.goodCount)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, by dsimp [i]; omega⟩
    have hf : ∀ t, e.FollowsStep t i :=
      by
        obtain ⟨F, _, hfol, hgoodF, -⟩ := hexec.1
        exact fun t => hfol t i (fun hi => hgoodF i hi hgood)
    have hstop := word_run_explores_stop w (coveringWord N) e h h0 i hf htiming
      (fun v => coveringWord_covers N w hn hc (w.start (Fin.cast h i)) v)
    change ExploreStop (fun t => (e.conf t i).1.1)
    exact hstop

/-- In particular the universal lower-bound premise has an actual inhabitant. -/
theorem exists_solving_family :
    ∃ f : model_known_n.Algo, ∀ w, model_known_n.admits f w → model_known_n.Solves f w :=
  ⟨knownFamily, knownFamily_solves⟩

end MobilityMatters.Survey.Exploration.KnownGraphWitness
