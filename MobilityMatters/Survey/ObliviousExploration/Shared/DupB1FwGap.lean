module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpOcc
public import MobilityMatters.Survey.ObliviousExploration.Shared.B1sDminPos

@[expose] public section

/-!
# Shared helpers of SetUpSafeB1 and SetUpSafeB2

Shared helper of hub task 6678, factored out of two identical proofs (`b1_fw_gap` and
`b1_gap_two_of_nolink` in SetUpSafeB1, `b2_fw_gap` and `b2_gap_two` in SetUpSafeB2; credit stays
with those files, whose old names are thin applications).
[Flocchini2013Ring] Algorithmica 65(3) 2013 §3.2 pp.8-12.

| Item | Lean | Status |
|---|---|---|
| moving forward by the gap of robot `j` reaches robot `j + 1` | `fw_gap_pj_succ` | PROVED |
| a robot not linked forward has a gap of at least 2 | `gap_two_of_nolink` | PROVED |
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

open MobilityMatters.Assemble.GraphRobots

/-- Moving forward from the node of robot `j` by the gap `gap n g j` (modulo `n`) reaches the node of robot `j + 1`. Needs at least one robot (`hK`). -/
theorem fw_gap_pj_succ (n : ℕ) (g : ℕ → ℕ) (hK : 0 < kk n g) (j : ℕ) :
    fw n (pj n g j) (gap n g j) = pj n g (j + 1) := by
  have ha := (pj_occupied n g hK j).1
  have hb := (pj_occupied n g hK (j + 1)).1
  unfold fw gap
  rw [sub_mod_eq n _ _ ha hb]
  split_ifs with h
  · rw [show pj n g j + (pj n g (j + 1) - pj n g j) = pj n g (j + 1) by omega, Nat.mod_eq_of_lt hb]
  · rw [show pj n g j + (pj n g (j + 1) + n - pj n g j) = pj n g (j + 1) + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hb]

/-- On a ring with `0 < n` and at least two robots (`hk2 : 2 ≤ kk n g`), a robot `j` that is not linked forward (`hl : link n g j = false`) has a forward gap `gap n g j` of length at least 2. -/
theorem gap_two_of_nolink (n : ℕ) (g : ℕ → ℕ) (hn : 0 < n) (hk2 : 2 ≤ kk n g) (j : ℕ)
    (hl : link n g j = false) : 2 ≤ gap n g j := by
  have h1 := dmin_le_gap n g (by omega) j
  have h2 := dmin_pos_of_two_le n g hn hk2
  simp [link] at hl
  omega

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams
