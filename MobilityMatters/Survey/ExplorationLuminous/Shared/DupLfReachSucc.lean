module

public import MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2.A1Wide.Defs

@[expose] public section

/-! Shared helpers for the A1-wide lap files (`Left`, `Right`, `UTurn`), which previously
each proved the same two lemmas under file-local names. -/

namespace MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2.A1W

open MobilityMatters.Assemble.GridEgo

/-- `n + 1` moves: a `Good` first move, then `n` moves. -/
theorem reach_succ {a b : ℕ} {C C1 C' : Finset (ℤ × ℤ)} {n : ℕ} (hG : Good a b C)
    (hN : nxt a b C = C1) (hR : Reach a b C1 n C') : Reach a b C (n + 1) C' := by
  refine ⟨fun m hm => ?_, ?_⟩
  · cases m with
    | zero => simpa [run] using hG
    | succ m =>
      have := hR.1 m (by omega)
      simpa [run, Function.iterate_succ_apply, hN] using this
  · have := hR.2
    simpa [run, Function.iterate_succ_apply, hN] using this

/-- A configuration of four distinct robots on the grid where only `p` is enabled. -/
theorem good_of {a b : ℕ} {p q r t u : ℤ × ℤ}
    (hpq : p ≠ q) (hpr : p ≠ r) (hpt : p ≠ t) (hqr : q ≠ r) (hqt : q ≠ t) (hrt : r ≠ t)
    (gp : inG a b p) (gq : inG a b q) (gr : inG a b r) (gt : inG a b t)
    (hp : hits a b {p, q, r, t} p = [u]) (hq : hits a b {p, q, r, t} q = [])
    (hr : hits a b {p, q, r, t} r = []) (ht : hits a b {p, q, r, t} t = [])
    (hu : inG a b (p + u)) (hn : p + u ∉ ({p, q, r, t} : Finset (ℤ × ℤ))) :
    Good a b {p, q, r, t} := by
  refine ⟨?_, ?_, p, by simp, u, hp, hu, hn, ?_⟩
  · rw [Finset.card_insert_of_notMem (by simp [hpq, hpr, hpt]),
      Finset.card_insert_of_notMem (by simp [hqr, hqt]),
      Finset.card_insert_of_notMem (by simp [hrt]), Finset.card_singleton]
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro z (rfl | rfl | rfl | rfl) <;> assumption
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro z (rfl | rfl | rfl | rfl) hz
    · exact absurd rfl hz
    · exact hq
    · exact hr
    · exact ht

end MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2.A1W
