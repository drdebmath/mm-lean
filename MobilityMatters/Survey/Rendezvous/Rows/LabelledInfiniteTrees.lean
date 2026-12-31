module

public import MobilityMatters.Formalization.Bound.Rendezvous.LabelledInfiniteTrees
public import MobilityMatters.Survey.Rendezvous.PathLabelLower
public import MobilityMatters.Assemble.GraphAgents.Idle

@[expose] public section

/-!
# Rendezvous of labelled agents in trees, arbitrary delay: the rows of [Bhagat2024Deterministic]

The rows of the variant `rendezvous/labelled-infinite-trees` at its generated model
`model_labelled_infinite_trees_startBall` (hub task #6106, after the audit #310).  Source:
[Bhagat2024Deterministic] (arXiv, PDF pages).

| source | Lean name | status |
|---|---|---|
| Theorem 2.2, p. 19, and Corollary 2.3, p. 20: `Ω(z(d))`, `Ω(d log L)`, `Ω(log L)` at `d ≤ 1`, the generated row | `obligation_lb_Bhagat2024Deterministic_labelled_infinite_trees_0` | PROVED (finite internally regular trees; the witnesses are paths, internal degree `Δ = 2`) |
| the classes of the two rows have an admitted instance | `obligation_lb_Bhagat2024Deterministic_labelled_infinite_trees_0_at_model_inhabited`, `obligation_Bhagat2024Deterministic_labelled_infinite_trees_0_at_model_inhabited` | PROVED |
| Theorem 2.2 for each degree `Δ ≥ 3`, where `z(d)` is exponential in `d` | `InfiniteTreesDegreeLower.degree_row_delay` (`Rows/InfiniteTreesDegreeLower.lean`) | PROVED there (hub task 7361) |
| Theorem 2.1, p. 18: time `O(z(D) log L)`, the generated row `obligation_Bhagat2024Deterministic_labelled_infinite_trees_0` | `MobilityMatters.Survey.Rendezvous.Rows.LabelledInfiniteTreesUpper.obligation_Bhagat2024Deterministic_labelled_infinite_trees_0` (`Rows/LabelledInfiniteTreesUpper.lean`, hub tasks #6710, #6713, #6714) | PROVED at `model_labelled_infinite_trees_regBall` (finite internally regular trees, one constant for all degrees; not in this file; see below) |
| the same results on infinite trees | none | NOT STATED (the engine has finite graphs only, #310 M4) |

**The lower bound.**  The run with delay `0` is one of the delayed runs, so the time of the model is
at least the time on that run.  `PathLabelLower.hard_instance` gives labels with which the agents
stay apart for `N h` rounds on a long path.  The witnesses have `d = 4 N`, `h = N` for the first two
terms (`d` and `log L` grow together) and `d = h = 1` for the third.

**The upper row reads `z(D)` of the infinite tree** (`regBall`, `RegularBall.lean`; ruling of 22 Dec
2026 on task #6106, bound on 23 Dec 2026).  In Theorem 2.1 `z(D)` is the ball of the
`Δ`-regular infinite tree, a function of `D` and `Δ` only.  The agents compute it from the degree of
their start node and use it as the length of the idle periods (§2, p. 4, `PASS`; §4, p. 26: "all
balls of a given radius have equal size, and thus an agent can compute the periods of its idleness").
The row first read `startBall`, the actual ball in the finite tree, which can be much smaller: for two
leaves of a star with `Δ` leaves `D = 2`, `startBall = Δ + 1` and `z(2) = Δ² + 1`.  With `startBall`
the row asked for a time close to the actual ball in trees whose balls of one radius have different
sizes; for such trees the source says (§4, p. 26) that "designing a rendezvous algorithm with time
close to optimal seems to be a challenging open problem".  The row over `regBall` is not proved in this file but in
`Rows/LabelledInfiniteTreesUpper.lean` (`obligation_Bhagat2024Deterministic_labelled_infinite_trees_0`); the lower row here keeps `startBall`.
-/

namespace MobilityMatters.Survey.Rendezvous.RowsLabelledInfiniteTrees

open MobilityMatters.Formalization MobilityMatters.Assemble MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Schedule
open MobilityMatters.Survey.Rendezvous.Models
open MobilityMatters.Survey.Rendezvous.PathLabelLower

/-- **The hard instance in the model with a delay**: for every two-agent algorithm there is an
admitted path at distance `d`, with `log₂ L = 2N`, on which the time is more than `N h`. -/
theorem hard_delay (A : model_labelled_infinite_trees_startBall.Algo)
    (hA : A.1.program.agents = 2) (N h d : ℕ) (hN : 1 ≤ N) (hh : 0 < h)
    (hd : 3 * h ≤ d ∨ (h = 1 ∧ 1 ≤ d)) :
    ∃ w : GraphAgentInstance, model_labelled_infinite_trees_startBall.admits A w ∧
      InternalRegular w ∧ GraphAgentsArbitraryLabels.startDistance w = d ∧
      d ≤ startBall w ∧ startBall w ≤ 2 * d + 1 ∧
      Nat.log2 (GraphAgentsArbitraryLabels.labelSpace w) = 2 * N ∧
      (¬ model_labelled_infinite_trees_startBall.timeBounded A w ∨
        N * h + 1 ≤ model_labelled_infinite_trees_startBall.time A w) := by
  obtain ⟨w, hok, hreg, hdist, hb1, hb2, hlog, hag, e, hsched, h0, hex, hapart⟩ :=
    hard_instance .delay A.1.program hA N h d hN hh hd
  refine ⟨w, ⟨hag.symm, hok⟩, hreg, hdist, hb1, hb2, hlog, ?_⟩
  by_cases hb : model_labelled_infinite_trees_startBall.timeBounded A w
  · right
    obtain ⟨_, hbd⟩ : ∃ hag : A.1.program.agents = w.team,
        ∃ t, parts_labelled_infinite_trees.TimeBoundD axes_labelled_infinite_trees A.1 w hag t := hb
    show N * h + 1 ≤
      parts_labelled_infinite_trees.instanceTimeD axes_labelled_infinite_trees A.1 w
    have hleast : parts_labelled_infinite_trees.TimeBoundD axes_labelled_infinite_trees A.1 w hag
        (parts_labelled_infinite_trees.instanceTimeD axes_labelled_infinite_trees A.1 w) := by
      classical
      unfold Parts.instanceTimeD
      rw [dite_eq_left hag, dite_eq_left hbd]
      exact Nat.find_spec hbd
    have hdel : GraphAgentsDelay.IsDelayedFSync e.sched :=
      ⟨fun _ => 0, fun t i => by rw [hsched t]; exact iff_of_true (Set.mem_univ _) (Nat.zero_le _)⟩
    obtain ⟨t, ht, i, j, -, -, hij, hpos⟩ := hleast e hdel h0 hex
    rw [execDelay_of_FSync e hsched, zero_add] at ht
    by_contra hlt
    exact hapart t (by omega) i j hij hpos
  · exact Or.inl hb

/-- A path of two nodes with co-located agents, labelled `1, …, k`, is admitted. -/
theorem admits_short (A : model_labelled_infinite_trees_startBall.Algo) :
    model_labelled_infinite_trees_startBall.admits A
      (pathOf 0 A.1.program.agents A.1.program.hagents (fun _ => 0) (fun i => i.val + 1)) :=
  ⟨rfl, pathOf_ok .delay _ _ _ _ _ (fun _ _ h => Fin.ext (Nat.succ_injective h))
    fun _ => Nat.succ_pos _⟩

/-- A solver of a class that contains the short paths has two agents. -/
theorem two_agents (A : model_labelled_infinite_trees_startBall.Algo)
    (P : GraphAgentInstance → Prop)
    (hP : ∀ k hk, P (pathOf 0 k hk (fun _ => 0) (fun i => i.val + 1)))
    (hsol : ∀ w, model_labelled_infinite_trees_startBall.admits A w → P w →
      model_labelled_infinite_trees_startBall.Solves A w) : A.1.program.agents = 2 := by
  have hS := hsol _ (admits_short A) (hP _ _)
  exact hS.1.trans (hS.2.2.2.1 rfl)

/-- **[Bhagat2024Deterministic] Theorem 2.2 and Corollary 2.3, the generated row**: `Ω(z(d))`,
`Ω(d log L)`, and `Ω(log L)` at distance at most one, on internally regular trees. -/
theorem obligation_lb_Bhagat2024Deterministic_labelled_infinite_trees_0 :
    Claims.rendezvous.obligation_lb_Bhagat2024Deterministic_labelled_infinite_trees_0_at_model := by
  refine ⟨?_, ?_, ?_⟩
  · intro A hsol
    have hA := two_agents A InternalRegular (fun _ _ => pathOf_regular _ _ _ _ _) hsol
    refine ⟨9, by norm_num, fun N0 => ?_⟩
    obtain ⟨w, hadm, hreg, -, hb1, hb2, -, ht⟩ :=
      hard_delay A hA (N0 + 1) (N0 + 1) (4 * (N0 + 1)) (by omega) (by omega) (by omega)
    refine ⟨w, hadm, hreg, (show N0 ≤ startBall w by omega), ht.imp id fun ht => ?_⟩
    show startBall w ≤ 9 * model_labelled_infinite_trees_startBall.time A w + 9
    nlinarith
  · intro A hsol
    have hA := two_agents A InternalRegular (fun _ _ => pathOf_regular _ _ _ _ _) hsol
    refine ⟨12, by norm_num, fun N0 => ?_⟩
    obtain ⟨w, hadm, hreg, hdist, -, -, hlog, ht⟩ :=
      hard_delay A hA (N0 + 1) (N0 + 1) (4 * (N0 + 1)) (by omega) (by omega) (by omega)
    have hf : GraphAgentsArbitraryLabels.startDistance w *
        (Nat.log2 (GraphAgentsArbitraryLabels.labelSpace w) + 1) =
        4 * (N0 + 1) * (2 * (N0 + 1) + 1) := by rw [hdist, hlog]
    refine ⟨w, hadm, hreg, ?_, ht.imp id fun ht => ?_⟩
    · show N0 ≤ GraphAgentsArbitraryLabels.startDistance w *
        (Nat.log2 (GraphAgentsArbitraryLabels.labelSpace w) + 1)
      rw [hf]; nlinarith
    · show GraphAgentsArbitraryLabels.startDistance w *
        (Nat.log2 (GraphAgentsArbitraryLabels.labelSpace w) + 1) ≤
          12 * model_labelled_infinite_trees_startBall.time A w + 12
      rw [hf]; nlinarith
  · intro A hsol
    have hA := two_agents A (fun w => InternalRegular w ∧
        GraphAgentsArbitraryLabels.startDistance w ≤ 1)
      (fun k hk => ⟨pathOf_regular _ _ _ _ _, Finset.sup_le fun ij _ => by
        show (SimpleGraph.pathGraph (0 + 2)).dist (0 : Fin (0 + 2)) 0 ≤ 1
        simp⟩) hsol
    refine ⟨2, by norm_num, fun N0 => ?_⟩
    obtain ⟨w, hadm, hreg, hdist, -, -, hlog, ht⟩ :=
      hard_delay A hA (N0 + 1) 1 1 (by omega) (by omega) (Or.inr ⟨rfl, le_rfl⟩)
    refine ⟨w, hadm, ⟨hreg, hdist.le⟩, ?_, ht.imp id fun ht => ?_⟩
    · show N0 ≤ Nat.log2 (GraphAgentsArbitraryLabels.labelSpace w) + 1
      rw [hlog]; omega
    · show Nat.log2 (GraphAgentsArbitraryLabels.labelSpace w) + 1 ≤
        2 * model_labelled_infinite_trees_startBall.time A w + 2
      rw [hlog]; omega

/-- The class of the lower row has an admitted member: the two-node path. -/
theorem obligation_lb_Bhagat2024Deterministic_labelled_infinite_trees_0_at_model_inhabited :
    Claims.rendezvous.obligation_lb_Bhagat2024Deterministic_labelled_infinite_trees_0_at_model_inhabited :=
  ⟨⟨idleAlgorithm 2 (by decide), fun _ => idleProgram_silent _ _⟩, _, admits_short _,
    pathOf_regular _ _ _ _ _⟩

/-- The class of the upper row, the same class, has an admitted member. -/
theorem obligation_Bhagat2024Deterministic_labelled_infinite_trees_0_at_model_inhabited :
    Claims.rendezvous.obligation_Bhagat2024Deterministic_labelled_infinite_trees_0_at_model_inhabited :=
  obligation_lb_Bhagat2024Deterministic_labelled_infinite_trees_0_at_model_inhabited

end MobilityMatters.Survey.Rendezvous.RowsLabelledInfiniteTrees
