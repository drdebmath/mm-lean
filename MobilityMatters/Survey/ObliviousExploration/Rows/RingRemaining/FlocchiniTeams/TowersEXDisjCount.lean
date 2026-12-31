module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.Rules
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.TowersOrigin

@[expose] public section

/-!
# The towers of an uncompleted-towers configuration are counted by the selection

Hub task 2928 (subtask of 2899).  [Flocchini2013Ring] Algorithmica 65(3) 2013, Sec. 3.3 pp.15-16.

Proof.  By `to_facts`, a node `x < n` holds a tower (`g x = 2`) iff it is the target of a move of
`done`, and by `tc_partial_geometry` no node holds more than two robots.  The targets of a
selection are distinct (`tg_target_src`, the sources being distinct) and lie below `n` (`tg_adj`),
so the nodes with `2 ≤ g x` are a permutation of `done.map Prod.snd`.

| Source | Lean | Status | Axioms |
|---|---|---|---|
| Flocchini2013Ring §3.3–3.4 | `tde_count` | PROVED | propext, Classical.choice, Quot.sound |
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

/-- Counting lemma for uncompleted-towers configurations ([Flocchini2013Ring], Sec. 3.3-3.4).

Hypotheses: `17 ≤ k < n`, `Nat.Coprime n k`, node loads `g` and demand `D` with `∑ x < n, D x = k`, and `TCFrom n g D done`, i.e. `g` is the configuration reached from `D` by the selection `done` of moves.

Result: the number of nodes `x < n` holding at least two robots (`2 ≤ g x`, the towers) equals `done.length`, the number of moves of the selection.  The proof shows the targets of the selection are distinct and below `n`, and that by `to_facts` and `tc_partial_geometry` the towers are exactly these targets, giving a permutation. -/
theorem tde_count (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (g D : ℕ → ℕ) (done : List (ℕ × ℕ))
    (hDsum : ∑ x ∈ Finset.range n, D x = k) (hTC : TCFrom n g D done) :
    ((List.range n).filter fun x => decide (2 ≤ g x)).length = done.length := by
  have hfacts := (to_facts n k hk hkn hc g D done hDsum hTC).1
  have hle := (tc_partial_geometry n k hk hkn hc g D done hDsum hTC).2.2
  obtain ⟨hD, hsel, -⟩ := hTC
  have hsub : ∀ q ∈ done, q ∈ tcPlayers n D := fun q hq => hsel.1.subset hq
  have hnd : (done.map Prod.snd).Nodup := by
    refine List.Nodup.map_on ?_ (List.Nodup.of_map Prod.fst hsel.2)
    intro a ha b hb hab
    exact Prod.ext (tg_target_src n k hk hkn hc D hDsum hD a b (hsub a ha) (hsub b hb) hab) hab
  have hperm : ((List.range n).filter fun x => decide (2 ≤ g x)).Perm (done.map Prod.snd) := by
    rw [List.perm_ext_iff_of_nodup (List.Nodup.filter _ List.nodup_range) hnd]
    intro x
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq, List.mem_map]
    constructor
    · rintro ⟨hx, h2⟩
      obtain ⟨s, hs⟩ := (hfacts x hx).1 (le_antisymm (hle x hx) h2)
      exact ⟨(s, x), hs, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      have hx : q.2 < n := (tg_adj n k hk hkn hc D hDsum hD q (hsub q hq)).2.1
      exact ⟨hx, ((hfacts q.2 hx).2 ⟨q.1, hq⟩).ge⟩
  rw [hperm.length_eq, List.length_map]

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams
