module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.Rules
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.ReadingBlocks
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.TowersEXDisjOdd
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.TowersEXDisjCount
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.TowersEXDisjEXCount
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.TowersEXDisjEXOne
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.TowersEXDisjTCTwo

@[expose] public section

/-!
# Equal-population EX and uncompleted TC configurations are disjoint

Hub task 2899 (subtask of 2485).  [Flocchini2013Ring] Algorithmica 65(3) 2013, Sec. 3.3-3.4
pp.15-18 (uncompleted-towers configurations p.16, Exploration pp.17-18).

Proof (from the five contracts of hub #2927-#2931).  Count the towers (nodes with ≥ 2 robots).
Odd `k`: one odd block, one TC source, so a nonempty selection leaves no remaining move
(`tde_odd`), against `tcRest ≠ []`.  Even `k`: the uncompleted-towers configuration has exactly
`done.length` towers (`tde_count`); an Exploration configuration keeps the inner towers of its
origin, at least 2, and at least 4 when it has two blocks of even size (`tde_ex_count`).  One tower
is therefore impossible.  With two or more towers the TC origin has two blocks of even size `k/2`,
`k % 4 = 0`, at most 3 towers, and no tower is followed by `k/2 - 2` occupied nodes on either side
(`tde_tc_two`).  An EX origin with two blocks would give ≥ 4 towers; one with a single block has a
tower followed by `k/2 - 2` occupied nodes (`tde_ex_one`).  Both are excluded.

| Source | Lean | Status |
|---|---|---|
| Flocchini2013Ring §3.3–3.4 | `tc_partial_ex_disjoint` | PROVED from `tde_odd`, `tde_count`, `tde_ex_count`, `tde_ex_one`, `tde_tc_two` (hub #2927-#2931, proved) |

Axioms: `propext`, `Classical.choice`, `Quot.sound` only.
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

/-- An uncompleted Towers-Completion (TC) configuration and an Exploration (EX) configuration of equal population `k` are never the same configuration.

Hypotheses: ring size `n` and `k` robots with `17 ≤ k < n` and `Nat.Coprime n k`; two occupancy functions `D`, `E` on the ring, each summing to `k`; `TCFrom n g D done` with `done ≠ []` (a nonempty selection of towers already processed) and `tcRest n D done ≠ []` (a move remains, so the TC configuration is uncompleted).

Conclusion: `¬ EXFrom n g E other steps`, i.e. `E` is not an Exploration configuration reached from `g`.

Proof: odd `k` is excluded by `tde_odd`; for even `k` the tower counts of `tde_count` and `tde_ex_count` rule out a single tower, and with two or more towers `tde_tc_two`, `tde_ex_one` and `final_blocks` give a contradiction. -/
theorem tc_partial_ex_disjoint (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (g D E : ℕ → ℕ) (done other : List (ℕ × ℕ)) (steps : List ℕ)
    (hDsum : ∑ x ∈ Finset.range n, D x = k) (hEsum : ∑ x ∈ Finset.range n, E x = k)
    (hTC : TCFrom n g D done) (hne : done ≠ []) (hrest : tcRest n D done ≠ []) :
    ¬ EXFrom n g E other steps := by
  intro hEX
  by_cases hodd : k % 2 = 1
  · exact hrest (tde_odd n k hk hkn hc g D done hDsum hTC hodd hne)
  have hev : k % 2 = 0 := by omega
  have hcnt := tde_count n k hk hkn hc g D done hDsum hTC
  obtain ⟨h2, h4⟩ := tde_ex_count n k hk hkn hc g E other steps hEsum hEX hev
  have hlen : 0 < done.length :=
    Nat.pos_of_ne_zero (fun h => hne (List.eq_nil_of_length_eq_zero h))
  by_cases h1 : done.length = 1
  · omega
  obtain ⟨h4k, hle3, hP⟩ := tde_tc_two n k hk hkn hc g D done hDsum hTC hrest (by omega)
  obtain ⟨-, -, hf1, hf2, -, -⟩ := final_blocks n k hk hkn hc E hEsum hEX.1
  rcases (show (firsts n E).length = 1 ∨ (firsts n E).length = 2 by omega) with h | h
  · obtain ⟨x, hx, hx2, hrun⟩ := tde_ex_one n k hk hkn hc g E other steps hEsum hEX hev h
    obtain ⟨hA, hB⟩ := hP x hx hx2
    rcases hrun with hr | hr
    · exact hA hr
    · exact hB hr
  · have := h4 h4k h
    omega

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams
