module

public import MobilityMatters.Assemble.GraphAgents.ArbitraryLabelsCore
public import Mathlib.Data.Nat.Log

@[expose] public section

/-!
# Node-label quantities for rendezvous on labelled paths and rings (task #104, Step 2)

The approved Step-1 contract of #104 (coordinator ruling 6 Dec 2026, Q1) found that the engine's
view **already carries** the node label σ(v): `GraphAgentInstance.nodeLabel : Fin n ↪ ℕ` and
`labelsVisible` (`Assemble/GraphAgents/Core.lean` l.1073–1079) reach the agent's view as
`GraphUniformView.node : Option ℕ` whenever `labelsVisible = true`.  The variant
`rendezvous/node-labels-paths` therefore needs no new view type; its model comes from the generator
(`GRAPH_READ["rendezvous"]` reading `node-ids`, coordinator 2b).  This file holds only the
quantities the survey's bounds mention, and their lemmas:

* `sigmaMax w`: the larger node label of the start nodes ([Miller2025Fast] ℓ, the survey's σ_max).
  The engine's labels are any injection into `ℕ` (the papers use σ(v) ≥ 1); the bounds read
  `logStar1`, which is at least `1`, so a label `0` is harmless.
* `sigmaMin c w`: the smallest node label within distance `c · d` of a start node
  ([Bourreau2026Optimal] σ_min; `c` is a parameter fixed before the instance, #882 part 3), with
  `d = startDistance w` (reused from `ArbitraryLabelsCore`, not redefined).
* `logStar`: the iterated binary logarithm, `log* n = 0` for `n ≤ 1`, else `log* (log₂ n) + 1`
  ([Miller2025Fast] p.3 convention); `logStar1 n = max 1 (log* n)` ([Bourreau2026Optimal] fn.1 p.3:
  log* is read as at least 1).  Search done (contract part 2): no iterated logarithm in Mathlib's
  imported set or in the library.

## Table (source → Lean name → status)

| Source | Lean name | Status |
|---|---|---|
| [Miller2025Fast] ℓ = σ_max (Lemma 4.9 p.28, Thm 4.10 p.29) | `sigmaMax`, `nodeLabel_start_le_sigmaMax` | DEFINED / PROVED |
| [Bourreau2026Optimal] σ_min (Thm 1.1, Cor 1.2) | `sigmaMin`, `sigmaMin_le_start`, `sigmaMin_le_sigmaMax` | DEFINED / PROVED |
| [Miller2025Fast] p.3 log* | `logStar`, `logStar_of_le_one`, `logStar_of_one_lt`, `logStar_mono`, `logStar_le_self`, `one_le_logStar` | DEFINED / PROVED |
| [Bourreau2026Optimal] fn.1 p.3 (log* ≥ 1) | `logStar1`, `one_le_logStar1`, `logStar_le_logStar1`, `logStar1_mono` | DEFINED / PROVED |
| rows r0, r1, lb0, tight (Miller2025Fast, Bourreau2026Optimal) | generated `Claims.rendezvous.*_node_labels_paths_*` | STATED ONLY (restated at the coordinator's 2b) |
| [Miller2025Fast] Thm 4.2 (r2, known d) | — | WITHHELD (needs a knows-d sibling variant) |
| paths ("path or ring" in the variant) | — | NOT FORMALISED: `Topology/Ring` admits cycles only (deviation, ruling Q3) |
-/

namespace MobilityMatters.Assemble.GraphAgents.NodeLabelledView

open MobilityMatters.Assemble.GraphAgents MobilityMatters.Assemble.GraphAgentsArbitraryLabels

noncomputable section

/-! ## σ_max and σ_min -/

/-- **σ_max**: the larger node label of the start nodes. -/
def sigmaMax (w : GraphAgentInstance) : ℕ :=
  Finset.univ.sup fun i => w.nodeLabel (w.start i)

/-- The node label of every start node is at most `sigmaMax w`: for each agent `i`, `w.nodeLabel (w.start i) ≤ sigmaMax w`. -/
theorem nodeLabel_start_le_sigmaMax (w : GraphAgentInstance) (i : Fin w.team) :
    w.nodeLabel (w.start i) ≤ sigmaMax w :=
  Finset.le_sup (f := fun i => w.nodeLabel (w.start i)) (Finset.mem_univ i)

/-- **σ_min** with the parameter `c`: the smallest node label within distance `c · d` of a start
node, `d` the initial distance. -/
def sigmaMin (c : ℕ) (w : GraphAgentInstance) : ℕ :=
  sInf {l | ∃ v : Fin w.n, ∃ i : Fin w.team,
    w.H.dist (w.start i) v ≤ c * startDistance w ∧ w.nodeLabel v = l}

/-- σ_min is at most the label of every start node. -/
theorem sigmaMin_le_start (c : ℕ) (w : GraphAgentInstance) (i : Fin w.team) :
    sigmaMin c w ≤ w.nodeLabel (w.start i) :=
  Nat.sInf_le ⟨w.start i, i, by simp, rfl⟩

/-- σ_min ≤ σ_max (every instance has an agent). -/
theorem sigmaMin_le_sigmaMax (c : ℕ) (w : GraphAgentInstance) : sigmaMin c w ≤ sigmaMax w :=
  (sigmaMin_le_start c w ⟨0, w.hteam⟩).trans (nodeLabel_start_le_sigmaMax w _)

/-! ## The iterated logarithm -/

/-- **log\***: the number of times `log₂` must be applied to bring `n` down to at most `1`. -/
def logStar (n : ℕ) : ℕ :=
  if h : n ≤ 1 then 0 else logStar (Nat.log 2 n) + 1
termination_by n
decreasing_by exact Nat.log_lt_self 2 (by omega)

/-- For `n ≤ 1`, `logStar n = 0` (base case of the iterated logarithm). -/
theorem logStar_of_le_one {n : ℕ} (h : n ≤ 1) : logStar n = 0 := by
  rw [logStar]
  simp [h]

/-- For `1 < n`, `logStar n = logStar (Nat.log 2 n) + 1` (recursive case of the iterated logarithm). -/
theorem logStar_of_one_lt {n : ℕ} (h : 1 < n) : logStar n = logStar (Nat.log 2 n) + 1 := by
  rw [logStar]
  simp [show ¬ n ≤ 1 by omega]

/-- For `2 ≤ n`, `logStar n ≥ 1`. -/
theorem one_le_logStar {n : ℕ} (h : 2 ≤ n) : 1 ≤ logStar n := by
  rw [logStar_of_one_lt (by omega)]
  omega

/-- `logStar` is monotone: `m ≤ n` implies `logStar m ≤ logStar n`. -/
theorem logStar_mono : Monotone logStar := by
  intro m n hmn
  induction n using Nat.strong_induction_on generalizing m with
  | _ n ih =>
    by_cases hm : m ≤ 1
    · rw [logStar_of_le_one hm]
      exact Nat.zero_le _
    · have hn : 1 < n := by omega
      rw [logStar_of_one_lt (by omega), logStar_of_one_lt hn]
      exact Nat.succ_le_succ (ih (Nat.log 2 n) (Nat.log_lt_self 2 (by omega))
        (Nat.log_mono_right hmn))

/-- `logStar n ≤ n` for every natural number `n`. -/
theorem logStar_le_self (n : ℕ) : logStar n ≤ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n ≤ 1
    · rw [logStar_of_le_one hn]
      exact Nat.zero_le _
    · rw [logStar_of_one_lt (by omega)]
      have h1 := Nat.log_lt_self 2 (show n ≠ 0 by omega)
      have h2 := ih _ h1
      omega

/-- **log\* read as at least 1** ([Bourreau2026Optimal] fn.1 p.3). -/
def logStar1 (n : ℕ) : ℕ := max 1 (logStar n)

/-- `logStar1 n ≥ 1` for every `n`. -/
theorem one_le_logStar1 (n : ℕ) : 1 ≤ logStar1 n := le_max_left _ _

/-- `logStar n ≤ logStar1 n` for every `n`. -/
theorem logStar_le_logStar1 (n : ℕ) : logStar n ≤ logStar1 n := le_max_right _ _

theorem logStar1_mono : Monotone logStar1 :=
  fun _ _ h => max_le_max le_rfl (logStar_mono h)

end

end MobilityMatters.Assemble.GraphAgents.NodeLabelledView
