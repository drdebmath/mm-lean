module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpOcc

@[expose] public section

/-!
# The interdistance `dmin` is positive when at least two nodes are occupied

Shared helper of hub task 4934, factored out of three identical proofs
(`b1s_dmin_pos` in SetUpB1Sym, `b1_dmin_pos` in SetUpSafeB1, `b2_dmin_pos` in SetUpSafeB2; credit
stays with those files, whose old names are thin applications).
[Flocchini2013Ring] Algorithmica 65(3) 2013 §3.2 (interdistance of a configuration).

| Item | Lean | Status |
|---|---|---|
| `0 < dmin n g` when `0 < n` and `2 ≤ kk n g` | `dmin_pos_of_two_le` | PROVED |
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

open MobilityMatters.Assemble.GraphRobots

/-- With at least two occupied nodes on a ring of `n > 0` nodes, the interdistance `dmin n g`
(the least gap, folded with `min` from `n`) is positive, since every gap is (`gap_pos`). -/
theorem dmin_pos_of_two_le (n : ℕ) (g : ℕ → ℕ) (hn : 0 < n) (hk2 : 2 ≤ kk n g) :
    0 < dmin n g := by
  unfold dmin
  have key : ∀ l : List ℕ, (∀ x ∈ l, 0 < x) → 0 < l.foldr min n := by
    intro l
    induction l with
    | nil => intro _; simpa using hn
    | cons a l ih =>
      intro h
      simp only [List.foldr_cons]
      exact lt_min_iff.mpr ⟨h a (by simp), ih (fun x hx => h x (by simp [hx]))⟩
  apply key
  intro x hx
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
  exact gap_pos n g hk2 i

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams
