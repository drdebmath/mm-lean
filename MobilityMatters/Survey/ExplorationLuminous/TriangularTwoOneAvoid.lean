module

public import MobilityMatters.Survey.ExplorationLuminous.TriangularTwoOneInv
public import MobilityMatters.Survey.ExplorationLuminous.TriangularTwoOneOutside

@[expose] public section

/-!
# Two robots, one colour, `φ = 1`: a node of the grid is eventually never visited

Stub of hub task #904.  On a grid with at least eleven columns of at least eleven nodes there are
nine nodes of depth at least four.  Every run of abstract rounds eventually avoids one of them:
outside `Inv` the run is eventually on two nodes (`outside_run`); once `Inv` holds it holds for
ever (`inv_step`), and a robot on depth four or more only stays or steps down (`inv_deep_fst`,
`inv_deep_snd`), so it eventually rests on at most one deep node.
-/

/-!
## Status (hub task #3359, part of #904; [Das2025Triangular] Theorem 3.2, p. 251)

| source | Lean name | status |
|---|---|---|
| abstract game of #904 (adversary of Thm 3.2, p. 251): some node is eventually never visited on grids with `11 ≤ a`, `11 ≤ b` | `avoid` | PROVED |
| three nodes `(4,4)`, `(5,4)`, `(6,4)` of depth ≥ 4: one differs from two given nodes | `avoid_pick` | PROVED |
| a robot that only stays or steps down while deep eventually rests or is never deep again | `avoid_rest` | PROVED |

This is a lemma about the abstract game `AStep` of `TriangularTwoOneGame` (the adversary's
strategy), not about the generated model; the row is booked in #904.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.TriangularTwoOne

open MobilityMatters.Graphs

/-- Among the nodes `(4,4)`, `(5,4)`, `(6,4)` (depth at least four) one differs from `u` and `v`. -/
theorem avoid_pick {a b : ℕ} (ha : 11 ≤ a) (hb : 11 ≤ b) (u v : Fin a × Fin b) :
    ∃ D : Fin a × Fin b, 4 ≤ depth D ∧ D ≠ u ∧ D ≠ v := by
  have key : ∀ c, 4 ≤ c → c ≤ 6 → c ≠ u.1.val → c ≠ v.1.val →
      ∃ D : Fin a × Fin b, 4 ≤ depth D ∧ D ≠ u ∧ D ≠ v := by
    intro c h4 h6 hu hv
    refine ⟨(⟨c, by omega⟩, ⟨4, by omega⟩), ?_, ?_, ?_⟩
    · show 4 ≤ min (min c (a - 1 - c)) (min 4 (b - 1 - 4))
      omega
    · intro h
      exact hu (congrArg (fun p : Fin a × Fin b => p.1.val) h)
    · intro h
      exact hv (congrArg (fun p : Fin a × Fin b => p.1.val) h)
  by_cases h4 : 4 ≠ u.1.val ∧ 4 ≠ v.1.val
  · exact key 4 le_rfl (by omega) h4.1 h4.2
  by_cases h5 : 5 ≠ u.1.val ∧ 5 ≠ v.1.val
  · exact key 5 (by omega) (by omega) h5.1 h5.2
  exact key 6 (by omega) le_rfl (by omega) (by omega)

/-- A sequence that, from round `t0` on, reaches depth four or more only by staying or by one
step down eventually rests on one node or is never again at depth four or more. -/
theorem avoid_rest {α : Type} (d : α → ℕ) (x : ℕ → α) (t0 : ℕ)
    (hF : ∀ t, t0 ≤ t → 4 ≤ d (x (t + 1)) → x (t + 1) = x t ∨ d (x (t + 1)) + 1 = d (x t)) :
    ∃ T, ∃ w, ∀ t, T ≤ t → x t = w ∨ d (x t) < 4 := by
  have M : ∀ t, t0 ≤ t → ∀ m, 4 ≤ d (x (t + m)) → d (x (t + m)) ≤ d (x t) := by
    intro t ht m
    induction m with
    | zero => intro _; exact le_rfl
    | succ m ih =>
      intro hd
      have hd' : 4 ≤ d (x (t + m + 1)) := hd
      change d (x (t + m + 1)) ≤ d (x t)
      rcases hF (t + m) (by omega) hd' with h | h
      · rw [h] at hd' ⊢
        exact ih hd'
      · have := ih (by omega)
        omega
  suffices H : ∀ n t, t0 ≤ t → d (x t) ≤ n →
      ∃ T, ∃ w, ∀ t', T ≤ t' → x t' = w ∨ d (x t') < 4 from H _ t0 le_rfl le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro t ht hn
    by_cases h : ∃ m, x (t + m + 1) ≠ x (t + m) ∧ 4 ≤ d (x (t + m + 1))
    · obtain ⟨m, hne, hd⟩ := h
      rcases hF (t + m) (by omega) hd with h | h
      · exact absurd h hne
      · have := M t ht m (by omega)
        exact ih (d (x (t + m + 1))) (by omega) (t + m + 1) (by omega) le_rfl
    · have h' : ∀ m, x (t + m + 1) = x (t + m) ∨ d (x (t + m + 1)) < 4 := by
        intro m
        by_cases e : x (t + m + 1) = x (t + m)
        · exact Or.inl e
        · right
          by_contra hc
          exact h ⟨m, e, by omega⟩
      have key : ∀ m, x (t + m) = x t ∨ d (x (t + m)) < 4 := by
        intro m
        induction m with
        | zero => exact Or.inl rfl
        | succ m ihm =>
          change x (t + m + 1) = x t ∨ d (x (t + m + 1)) < 4
          rcases h' m with e | e
          · rcases ihm with e2 | e2
            · exact Or.inl (e.trans e2)
            · right; rw [e]; exact e2
          · exact Or.inr e
      refine ⟨t, x t, fun t' ht' => ?_⟩
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht'
      exact key m

/-- **Some node is eventually never visited** in a run of abstract rounds. -/
theorem avoid {a b : ℕ} (ha : 11 ≤ a) (hb : 11 ≤ b) (R : Rules)
    (s : ℕ → (Fin a × Fin b) × (Fin a × Fin b)) (hs : ∀ t, AStep R (s t) (s (t + 1))) :
    ∃ D : Fin a × Fin b, ∃ T, ∀ t, T ≤ t → (s t).1 ≠ D ∧ (s t).2 ≠ D := by
  rcases outside_run R s hs with ⟨t0, h0⟩ | ⟨T, u, v, hT⟩
  · have hinv : ∀ t, t0 ≤ t → Inv (s t) := by
      intro t ht
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht
      clear ht
      induction m with
      | zero => exact h0
      | succ m ih => exact inv_step R ih (hs (t0 + m))
    obtain ⟨T1, w1, h1⟩ := avoid_rest depth (fun t => (s t).1) t0
      (fun t ht hd => inv_deep_fst R (hinv t ht) (hs t) hd)
    obtain ⟨T2, w2, h2⟩ := avoid_rest depth (fun t => (s t).2) t0
      (fun t ht hd => inv_deep_snd R (hinv t ht) (hs t) hd)
    obtain ⟨D, hD4, hD1, hD2⟩ := avoid_pick ha hb w1 w2
    refine ⟨D, max T1 T2, fun t ht => ⟨?_, ?_⟩⟩
    · have e : (s t).1 = w1 ∨ depth (s t).1 < 4 := h1 t (le_trans (le_max_left _ _) ht)
      rcases e with e | e
      · rw [e]; exact Ne.symm hD1
      · intro hc; rw [hc] at e; omega
    · have e : (s t).2 = w2 ∨ depth (s t).2 < 4 := h2 t (le_trans (le_max_right _ _) ht)
      rcases e with e | e
      · rw [e]; exact Ne.symm hD2
      · intro hc; rw [hc] at e; omega
  · obtain ⟨D, -, hD1, hD2⟩ := avoid_pick ha hb u v
    refine ⟨D, T, fun t ht => ?_⟩
    obtain ⟨h1, h2⟩ := hT t ht
    refine ⟨?_, ?_⟩
    · rcases h1 with e | e
      · rw [e]; exact Ne.symm hD1
      · rw [e]; exact Ne.symm hD2
    · rcases h2 with e | e
      · rw [e]; exact Ne.symm hD1
      · rw [e]; exact Ne.symm hD2

end MobilityMatters.Survey.ExplorationLuminous.TriangularTwoOne
