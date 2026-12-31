module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpOcc

@[expose] public section

/-!
# Injectivity of the robot positions `pj` on indices below `kk`

Shared helper of hub task 4917, factored out of three identical proofs
(`b1p_pj_inj` in SetUpB1Pairs, `b1s_pj_inj` in SetUpB1Sym, `b1_pj_inj` in SetUpSafeB1; credit stays
with those files, whose old names are thin applications).

| Item | Lean | Status |
|---|---|---|
| `pj n g` is injective on `[0, kk n g)` | `pj_inj_of_lt` | PROVED |
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

open MobilityMatters.Assemble.GraphRobots

/-- Two robot indices below `kk n g` with the same position `pj n g` are equal (the occupied nodes `occ n g` are strictly increasing). -/
theorem pj_inj_of_lt (n : ℕ) (g : ℕ → ℕ) (hK : 0 < kk n g) (i i' : ℕ) (hi : i < kk n g)
    (hi' : i' < kk n g) (h : pj n g i = pj n g i') : i = i' := by
  have hp := List.pairwise_iff_getElem.mp (occ_pairwise n g)
  have e1 : pj n g i = (occ n g)[i]'hi := by
    rw [pj_eq n g hK i]; congr 1; exact Nat.mod_eq_of_lt hi
  have e2 : pj n g i' = (occ n g)[i']'hi' := by
    rw [pj_eq n g hK i']; congr 1; exact Nat.mod_eq_of_lt hi'
  rw [e1, e2] at h
  rcases Nat.lt_trichotomy i i' with h1 | h1 | h1
  · have := hp i i' hi hi' h1; omega
  · exact h1
  · have := hp i' i hi' hi h1; omega

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams
