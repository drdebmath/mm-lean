module

public import MobilityMatters.Survey.Rendezvous.NodeLabels.Assembly
public import MobilityMatters.Survey.Rendezvous.NodeLabels.MillerLower

@[expose] public section

/-!
# Rendezvous on rings with labelled nodes when the start distance is known (hub task #7003)

[Miller2025Fast] Theorem 4.2, p. 23: "Algorithm `Arv-D` solves rendezvous in `O(D log* ℓ)` rounds on
lines with arbitrary node labelings when two agents start at arbitrary positions at known distance `D`,
and when the delay between the rounds in which they start executing the algorithm is arbitrary."  Here
`D` is `startDistance` (`d` in the survey) and `ℓ`, the larger label of the two start nodes, is
`sigmaMax`.

**The proof uses the algorithm of [Bourreau2026Optimal], not the algorithm `Arv-D` of Theorem 4.2.**
That algorithm does not need `d`, and its bound `O(min(n, d log* σ_min))` (`bourreauUpper_holds`, hub
task #6859) is at most the bound here, since `σ_min ≤ σ_max`.  `Arv-D` and its analysis (Lemma 4.1 and
Claim 2 of the source) are not formalised.

**Rings only.**  Theorem 4.2 is about the infinite line; the ring form `O(min(n, D log* ℓ))` is stated in
section 1.3, p. 5, without a written proof.

## Table (source → Lean name → status)

| source | Lean name | status, hypotheses |
|---|---|---|
| [Miller2025Fast] Theorem 4.2, p. 23, in the ring form of section 1.3, p. 5 | `millerKnownUpper` | DEFINED (the statement) |
| the same | `millerKnownUpper_holds` | PROVED on rings, no hypothesis; by the algorithm of [Bourreau2026Optimal] |
| [Bourreau2026Optimal] Corollary 1.2 implies it | `millerKnownUpper_of_bourreauUpper` | PROVED (the implication); `h`: `bourreauUpper`, proved as `bourreauUpper_holds` |
| Theorem 4.2 without the term `n`, on rings, in the measures of the model | `known_distance_measures` | PROVED; `hw`: the start distance of `w` is `d` (the promise) |
| the promise can be met for every `d ≥ 1` | `known_distance_satisfiable` | PROVED; `hd`: `1 ≤ d` |
| the algorithm `Arv-D`, section 4.1, p. 20-24 | none | NOT FORMALISED |
| Theorem 4.2 on the infinite line | none | NOT FORMALISED (the instance type is finite) |
| Theorem 4.2 on finite paths | none | NOT FORMALISED (the model has rings only) |
| Theorem 3.4 (known position relative to the smallest label, `O(d)`) | none | NOT STATED |
| survey row 2, `obligation_Miller2025Fast_node_labels_paths_2` | none here | PROVED in KnownDistanceRow.lean, at the model whose agents know `d`, with this bound (since 27 Dec 2026) |

## How the statement reads the source

* **What the agents know** (p. 3 and p. 20): the label of the start node and `D`, but not the delay.  So
  there is one algorithm `a d` for each `d`, the same for both agents, and it has to work only on rings
  with start distance `d`.  A function `a : ℕ → NLAlgo` is an algorithm with the input `d`.  The constant
  `c` comes first: it is the same for all `d`, rings, labels, port numbers, start nodes and delays.
* **Delay** (p. 23): arbitrary.  `NLMeetsBy` ranges over all wake-up patterns with one agent woken in
  round `0`.
* **Time** (p. 2): "the number of rounds until meeting, counted from the starting round of the earlier
  agent".  This is the time of `NLMeetsBy`, and also of `bourreauUpper` and `millerUpper`.
* **A sleeping agent** stands on its start node and can be met (proof of Claim 2, p. 23).
* **Comparison.**  `bourreauUpper` and `millerUpper` ask for ONE algorithm for all `d`, which is not told
  `d`; they have the bounds `d log* σ_min` and `d² (log* σ_max)³`, and an additive constant, which
  start distance `0` would otherwise need.  Here there is no additive constant: at distance `0` the
  agents meet in round `0`, and for `d ≥ 1` the bound is at least `1`.
* `log*` is `logStar1 = max 1 log*` with the engine's `logStar` (rounded-down logarithms).  The source
  takes all labels greater than one (p. 20), so that `log* ≥ 1`.

The lower bound for known `d` (Theorem 4.10, p. 29) is `MillerLower.millerLowerSimultaneous_holds`.
-/

namespace MobilityMatters.Survey.Rendezvous.NodeLabels.KnownDistance

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents.NodeLabelledView
open MobilityMatters.Assemble.GraphAgentsArbitraryLabels
open MobilityMatters.Survey.Rendezvous.Models

/-- **[Miller2025Fast] Theorem 4.2, p. 23 (known start distance), in the ring form of section 1.3,
p. 5**: there are a constant `c` and, for each `d`, an algorithm `a d` such that on every ring whose
start distance is `d`, under every delay, the agents meet within `c · min(n, d log* σ_max)` rounds from
the earlier wake-up.  Nothing is asked of `a d` on rings with another start distance. -/
def millerKnownUpper : Prop :=
  ∃ c : ℕ, ∃ a : ℕ → NLAlgo, ∀ d : ℕ, ∀ w : NLWorld, startDistance w.1 = d →
    NLMeetsBy (a d) w.1 (c * min w.1.n (d * logStar1 (sigmaMax w.1)))

/-- At start distance `0` both agents start on one node. -/
theorem start_eq_of_startDistance_zero (w : NLWorld) (h : startDistance w.1 = 0)
    (i j : Fin w.1.team) : w.1.start i = w.1.start j := by
  have hij : w.1.H.dist (w.1.start i) (w.1.start j) ≤ startDistance w.1 :=
    Finset.le_sup (f := fun ij : Fin w.1.team × Fin w.1.team =>
      w.1.H.dist (w.1.start ij.1) (w.1.start ij.2)) (Finset.mem_univ (i, j))
  exact (w.2.1.1.dist_eq_zero_iff).1 (by omega)

/-- **The bound for unknown `d` gives the bound for known `d`**: the algorithm of `bourreauUpper` is used
for every `d`, and `σ_min ≤ σ_max`.  This is not the algorithm `Arv-D` of [Miller2025Fast]. -/
theorem millerKnownUpper_of_bourreauUpper (h : bourreauUpper) : millerKnownUpper := by
  obtain ⟨a, -, -, -, ⟨⟨C, hC⟩, hb⟩, -, -⟩ := h
  refine ⟨2 * C, fun _ => a, ?_⟩
  rintro d w rfl wake hwake
  rcases Nat.eq_zero_or_pos (startDistance w.1) with h0 | hd
  · refine ⟨0, Nat.zero_le _, fun i j => ?_⟩
    simpa [nlPos, nlRun] using start_eq_of_startDistance_zero w h0 i j
  · have hT : NLMeetsBy a w.1 (nlTime a w.1) := by
      classical
      have hex : ∃ T, NLMeetsBy a w.1 T := hb w trivial
      unfold nlTime
      rw [dite_eq_left hex]
      exact Nat.find_spec hex
    obtain ⟨t, ht, hm⟩ := hT wake hwake
    refine ⟨t, ht.trans ((hC w).trans ?_), hm⟩
    have h1 : min w.1.n (startDistance w.1 * logStar1 (sigmaMin 1 w.1)) ≤
        min w.1.n (startDistance w.1 * logStar1 (sigmaMax w.1)) :=
      min_le_min le_rfl (Nat.mul_le_mul_left _ (logStar1_mono (sigmaMin_le_sigmaMax 1 w.1)))
    have h2 : 1 ≤ min w.1.n (startDistance w.1 * logStar1 (sigmaMax w.1)) :=
      le_min (Nat.zero_lt_of_lt (w.1.start ⟨0, w.1.hteam⟩).isLt)
        (Nat.mul_pos hd (one_le_logStar1 _))
    calc C * min w.1.n (startDistance w.1 * logStar1 (sigmaMin 1 w.1)) + C
        ≤ C * min w.1.n (startDistance w.1 * logStar1 (sigmaMax w.1)) +
          C * min w.1.n (startDistance w.1 * logStar1 (sigmaMax w.1)) :=
          Nat.add_le_add (Nat.mul_le_mul_left C h1) (Nat.le_mul_of_pos_right C h2)
      _ = 2 * C * min w.1.n (startDistance w.1 * logStar1 (sigmaMax w.1)) := by ring

/-- **[Miller2025Fast] Theorem 4.2 on rings**, with the algorithm of [Bourreau2026Optimal]. -/
theorem millerKnownUpper_holds : millerKnownUpper :=
  millerKnownUpper_of_bourreauUpper Assembly.bourreauUpper_holds

/-- The same in the measures of `model_node_labels_paths`, with the bound `O(d log* σ_max)` of
Theorem 4.2: on every ring with start distance `d` the algorithm `a d` solves rendezvous, its time has
a bound that holds for every delay, and this time is at most `c d log* σ_max`. -/
theorem known_distance_measures :
    ∃ c : ℕ, ∃ a : ℕ → model_node_labels_paths.Algo, ∀ d : ℕ,
      ∀ w : model_node_labels_paths.World, model_node_labels_paths.startDistance w = d →
        model_node_labels_paths.Solves (a d) w ∧ model_node_labels_paths.timeBounded (a d) w ∧
          model_node_labels_paths.time (a d) w ≤ c * (d * logStar1 (sigmaMax w.1)) := by
  obtain ⟨c, a, H⟩ := millerKnownUpper_holds
  refine ⟨c, a, fun d w hw => ?_⟩
  have hm := H d w hw
  refine ⟨fun wake hwake => ?_, ⟨_, hm⟩, ?_⟩
  · obtain ⟨t, -, ht⟩ := hm wake hwake
    exact ⟨t, ht⟩
  · classical
    change nlTime (a d) w.1 ≤ _
    unfold nlTime
    rw [dite_eq_left ⟨_, hm⟩]
    exact (Nat.find_min' _ hm).trans (Nat.mul_le_mul_left c (min_le_right _ _))

/-- **The promise can be met**: for every `d ≥ 1` there are rings with start distance `d`, also with
`log* σ_max` as large as we like and `n ≥ d log* σ_max`, where `min(n, d log* σ_max)` is
`d log* σ_max`. -/
theorem known_distance_satisfiable {d : ℕ} (hd : 1 ≤ d) (N : ℕ) :
    ∃ w : NLWorld, startDistance w.1 = d ∧ N ≤ logStar (sigmaMax w.1) ∧
      d * logStar (sigmaMax w.1) ≤ w.1.n := by
  obtain ⟨w, h1, h2, h3, -⟩ := MillerLower.exists_slow_ring hd idleNL N
  exact ⟨w, h1, h2, h3⟩

end MobilityMatters.Survey.Rendezvous.NodeLabels.KnownDistance
