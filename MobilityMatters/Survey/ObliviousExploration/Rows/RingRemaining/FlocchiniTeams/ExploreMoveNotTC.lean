module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.Rules
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.ReadingNbr
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.TowersEXDisjoint
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.ExploreMoveTower

@[expose] public section

/-!
# A towers-completed configuration is not uncompleted-towers in any reading

Subtask of hub task 2495 (FlocchiniTeams/ExploreMove.lean, `ex_moveOf`, [Flocchini2013Ring] Thm 3.3,
Section 3.4 pp.17-18). See the brief.

Proof ([Flocchini2013Ring] pp.15-17: towers-completed and uncompleted-towers configurations are
disjoint classes).  Suppose a Tower-Creation move of `D'` remains.  The origin `D'` has `k` robots,
since a selection keeps the total (`nbr_sum`).  If the selection `done'` is empty, `g` is the
tower-free `D'`, but every towers-completed configuration has a tower (`ex_has_tower`, hub #3039).
Otherwise `g` is an uncompleted-towers configuration with a nonempty selection and a remaining move,
and such a configuration is no Exploration configuration of an origin with `k` robots
(`tc_partial_ex_disjoint`, hub #2899).

| Item | Lean | Status | `#print axioms` |
|---|---|---|---|
| no TCFrom reading of an EXFrom configuration has a remaining Tower-Creation move ([Flocchini2013Ring] §3.3–3.4) | `ex_not_tc` | PROVED | propext, Classical.choice, Quot.sound |
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

open MobilityMatters.Assemble.GraphRobots

/-- No `TCFrom` reading of an `EXFrom` configuration has a remaining Tower-Creation move.

Hypotheses: `17 ≤ k < n`, `n` and `k` coprime, `g` has total `k`; `D` (total `k`) is an Exploration configuration reached from `g` (`EXFrom n g D done steps`); `D'` with selection `done'` is a towers-completed reading of `g` (`TCFrom n g D' done'`).

Result: `tcRest n D' done' = []`.

Proof: if a move remained, `D'` has `k` robots (`nbr_sum`). For empty `done'`, `D'` is `g` and tower-free, contradicting `ex_has_tower`. Otherwise `tc_partial_ex_disjoint` shows an uncompleted-towers configuration with a remaining move is no Exploration configuration. Source: [Flocchini2013Ring] Section 3.4, pp.15-18. -/
theorem ex_not_tc (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (g : ℕ → ℕ) (hsum : ∑ z ∈ Finset.range n, g z = k)
    (D : ℕ → ℕ) (done : List (ℕ × ℕ)) (steps : List ℕ) (hex : EXFrom n g D done steps)
    (hDsum : (∑ z ∈ Finset.range n, D z) = k)
    (D' : ℕ → ℕ) (done' : List (ℕ × ℕ)) (htc : TCFrom n g D' done') :
    tcRest n D' done' = [] := by
  by_contra hne
  have hn : 0 < n := by omega
  have hD'sum := nbr_sum n k hn g D' done' htc.2.1 htc.2.2 hsum
  by_cases hd : done' = []
  · subst hd
    apply ex_has_tower n k hk hkn hc g hsum D done steps hex hDsum
    intro z hz
    rw [htc.2.2 z hz]
    unfold applyMoves
    simpa using htc.1.1 z hz
  · exact tc_partial_ex_disjoint n k hk hkn hc g D' D done' done steps hD'sum hDsum htc hd hne hex

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams
