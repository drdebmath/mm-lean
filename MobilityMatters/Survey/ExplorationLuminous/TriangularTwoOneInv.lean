module

public import MobilityMatters.Survey.ExplorationLuminous.TriangularTwoOneGame

@[expose] public section

/-!
# Two robots, one colour, `φ = 1`: the invariant of the abstract game

Stub of hub task #904.  `Inv` is preserved by every abstract round (`inv_step`), and under
`Inv` a robot on a node of depth at least four got there by staying or by one step down
(`inv_deep_fst`, `inv_deep_snd`): no robot climbs to depth four or more.  The key case is the
pair round: two robots on adjacent complete nodes move symmetrically (`x + v`, `y - v`); the
rows of the grid zig-zag in axial coordinates, so the depths of the pair may grow by one.
Simulated first (`ownscratch/lane8/game6.py`): every rule class, every choice of `down`.
-/

/-!
## Status (hub task #3357, part of #904; [Das2025Triangular] Theorem 3.2, p. 251)

| source | Lean name | status |
|---|---|---|
| invariant of the abstract game (adversary of Thm 3.2, p. 251) | `inv_step` | PROVED |
| no climb to depth ≥ 4 under `Inv`, first robot | `inv_deep_fst` | PROVED |
| the same, second robot | `inv_deep_snd` | PROVED |

These are lemmas about the abstract game `AStep` of `TriangularTwoOneGame` (the adversary's
strategy), not about the generated model; the row is booked in #904.  Proof: a robot moves
at most one step, so its depth grows by at most one; lone and tower robots stay or step
`down`.  In the pair round (`some k`) the new nodes differ by `u - 2·triRot^[k] u`
(`u` the unit vector between the robots), of hexagonal norm at least two for `k ≠ 0`
(`pair_gap`), so they are distinct and not adjacent; for `k = 0` the robots swap.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.TriangularTwoOne

open MobilityMatters.Graphs

variable {a b : ℕ}

/-- A rotation maps a unit vector to a unit vector. -/
theorem rot_unit (k : Fin 6) (u : ℤ × ℤ) (hu : hexNorm u = 1) :
    hexNorm (triRot^[k.val] u) = 1 := by
  obtain ⟨p, q⟩ := u
  rcases k with ⟨_ | _ | _ | _ | _ | _ | k, hk⟩ <;>
    simp only [hexNorm, triRot, Function.iterate_succ_apply', Function.iterate_zero, id_eq]
      at hu ⊢ <;> omega

/-- In a pair round with `k ≠ 0` the new nodes of the two robots are at hexagonal norm at
least two. -/
theorem pair_gap (k : Fin 6) (hk : k.val ≠ 0) (X Y : ℤ × ℤ) (h : hexNorm (Y - X) = 1) :
    2 ≤ hexNorm ((Y + triRot^[k.val] (X - Y)) - (X + triRot^[k.val] (Y - X))) := by
  obtain ⟨X1, X2⟩ := X
  obtain ⟨Y1, Y2⟩ := Y
  rcases k with ⟨_ | _ | _ | _ | _ | _ | k, hk6⟩ <;>
    simp only [hexNorm, triRot, Function.iterate_succ_apply', Function.iterate_zero, id_eq,
      Prod.mk_sub_mk, Prod.mk_add_mk] at h hk ⊢ <;> omega

/-- Axial coordinates determine the node. -/
theorem triAxial_inj {p q : Fin a × Fin b} (h : triAxial p = triAxial q) : p = q := by
  obtain ⟨⟨c, hc⟩, ⟨r, hr⟩⟩ := p
  obtain ⟨⟨c', hc'⟩, ⟨r', hr'⟩⟩ := q
  simp only [triAxial, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have e : c = c' := by exact_mod_cast h1
  subst e
  have e : r = r' := by omega
  subst e
  rfl

/-- A pair move with a rotation goes to a neighbour. -/
theorem pairMove_some_adj {k : Fin 6} {x y x' : Fin a × Fin b} (hxy : (triGraph a b).Adj x y)
    (h : triAxial x' = triAxial x + triRot^[k.val] (triAxial y - triAxial x)) :
    (triGraph a b).Adj x x' := by
  show hexNorm (triAxial x' - triAxial x) = 1
  rw [h, add_sub_cancel_left]
  exact rot_unit k _ hxy

/-- In one round the depth of a robot grows by at most one. -/
theorem rmove_depth_le (R : Rules) {x y x' : Fin a × Fin b} (h : RMove R x y x') :
    depth x' ≤ depth x + 1 := by
  obtain ⟨h0, ht, hp, hl⟩ := h
  rcases Nat.eq_zero_or_pos (depth x) with hd | hd
  · rcases h0 hd with rfl | hadj
    · omega
    · exact depth_le_of_adj hadj
  · have hdown := (down_spec x hd).2
    by_cases hxy : x = y
    · rw [ht hd hxy]; split_ifs <;> omega
    by_cases hadj : (triGraph a b).Adj x y
    · have hm := hp hd hadj
      cases hr : R.pair with
      | none =>
        rw [hr] at hm; simp only [PairMove] at hm; rw [hm]; omega
      | some k =>
        rw [hr] at hm; simp only [PairMove] at hm
        exact depth_le_of_adj (pairMove_some_adj hadj hm)
    · rw [hl hd hxy hadj]; split_ifs <;> omega

/-- A robot on a complete node whose partner is not on a neighbour stays or steps down. -/
theorem rmove_stay_or_down (R : Rules) {x y x' : Fin a × Fin b} (h : RMove R x y x')
    (hd : 1 ≤ depth x) (hadj : ¬ (triGraph a b).Adj x y) :
    x' = x ∨ depth x' + 1 = depth x := by
  obtain ⟨-, ht, -, hl⟩ := h
  have hdown := (down_spec x hd).2
  by_cases hxy : x = y
  · rw [ht hd hxy]; split_ifs
    · exact Or.inr hdown
    · exact Or.inl rfl
  · rw [hl hd hxy hadj]; split_ifs
    · exact Or.inr hdown
    · exact Or.inl rfl

/-- `Inv` is symmetric in the two robots. -/
theorem inv_swap {x y : Fin a × Fin b} (h : Inv (x, y)) : Inv (y, x) := by
  have h' : min (depth x) (depth y) ≤ 1 ∨
      (min (depth x) (depth y) = 2 ∧ x ≠ y ∧ ¬ (triGraph a b).Adj x y) := h
  show min (depth y) (depth x) ≤ 1 ∨
      (min (depth y) (depth x) = 2 ∧ y ≠ x ∧ ¬ (triGraph a b).Adj y x)
  rcases h' with h | ⟨h1, h2, h3⟩
  · left; rwa [min_comm]
  · right; exact ⟨by rwa [min_comm], Ne.symm h2, fun h => h3 h.symm⟩

/-- `Inv` after a round from a position whose first robot has depth at most one. -/
theorem inv_step_aux (R : Rules) {x y x' y' : Fin a × Fin b} (hx : depth x ≤ 1)
    (h1 : RMove R x y x') (h2 : RMove R y x y') : Inv (x', y') := by
  have hlow : depth x' ≤ 1 → Inv (x', y') := fun h => Or.inl (le_trans (min_le_left _ _) h)
  have hlow2 : depth y' ≤ 1 → Inv (x', y') := fun h => Or.inl (le_trans (min_le_right _ _) h)
  have hx1 := rmove_depth_le R h1
  rcases Nat.eq_zero_or_pos (depth x) with hd | hd
  · exact hlow (by omega)
  by_cases hadj : (triGraph a b).Adj x y
  swap
  · rcases rmove_stay_or_down R h1 hd hadj with rfl | h
    · exact hlow hx
    · exact hlow (by omega)
  rcases Nat.eq_zero_or_pos (depth y) with hdy | hdy
  · exact hlow2 (by have := rmove_depth_le R h2; omega)
  have hm1 := h1.2.2.1 hd hadj
  have hm2 := h2.2.2.1 hdy hadj.symm
  cases hr : R.pair with
  | none =>
    rw [hr] at hm1; simp only [PairMove] at hm1; subst hm1; exact hlow hx
  | some k =>
    rw [hr] at hm1 hm2; simp only [PairMove] at hm1 hm2
    by_cases hk : k.val = 0
    · have e : y' = x := triAxial_inj (by rw [hm2]; simp [hk])
      subst e; exact hlow2 hx
    · by_cases hmin : min (depth x') (depth y') ≤ 1
      · exact Or.inl hmin
      have hg := pair_gap k hk (triAxial x) (triAxial y) hadj
      rw [← hm1, ← hm2] at hg
      refine Or.inr ⟨?_, ?_, ?_⟩
      · show min (depth x') (depth y') = 2
        omega
      · show x' ≠ y'
        rintro rfl
        have := (TriangularOneRobot.hexNorm_zero_iff _).2 (sub_self (triAxial x'))
        omega
      · show ¬ (triGraph a b).Adj x' y'
        intro h
        have h' : hexNorm (triAxial y' - triAxial x') = 1 := h
        omega

/-- **The invariant is preserved** by every abstract round. -/
theorem inv_step (R : Rules) {s t : (Fin a × Fin b) × (Fin a × Fin b)} (hs : Inv s)
    (h : AStep R s t) : Inv t := by
  obtain ⟨x, y⟩ := s
  obtain ⟨x', y'⟩ := t
  have h' : RMove R x y x' ∧ RMove R y x y' := h
  obtain ⟨h1, h2⟩ := h'
  have hs' : min (depth x) (depth y) ≤ 1 ∨
      (min (depth x) (depth y) = 2 ∧ x ≠ y ∧ ¬ (triGraph a b).Adj x y) := hs
  rcases hs' with hm | ⟨hm, hne, hna⟩
  · rcases le_total (depth x) (depth y) with hle | hle
    · exact inv_step_aux R (by omega) h1 h2
    · exact inv_swap (inv_step_aux R (by omega) h2 h1)
  · have e1 := h1.2.2.2 (by omega) hne hna
    have e2 := h2.2.2.2 (by omega) (Ne.symm hne) (fun h => hna h.symm)
    have d1 := (down_spec x (by omega)).2
    have d2 := (down_spec y (by omega)).2
    cases hR : R.lone
    · simp [hR] at e1 e2
      subst e1 e2
      exact hs
    · simp [hR] at e1 e2
      subst e1 e2
      exact Or.inl (show min (depth (down x)) (depth (down y)) ≤ 1 by omega)

/-- Under the invariant the first robot reaches depth four or more only by staying or by one
step down. -/
theorem inv_deep_fst (R : Rules) {s t : (Fin a × Fin b) × (Fin a × Fin b)} (hs : Inv s)
    (h : AStep R s t) (hd : 4 ≤ depth t.1) : t.1 = s.1 ∨ depth t.1 + 1 = depth s.1 := by
  obtain ⟨x, y⟩ := s
  obtain ⟨x', y'⟩ := t
  have h1 : RMove R x y x' := h.1
  change 4 ≤ depth x' at hd
  change x' = x ∨ depth x' + 1 = depth x
  have hx1 := rmove_depth_le R h1
  by_cases hadj : (triGraph a b).Adj x y
  · exfalso
    have e1 := depth_le_of_adj hadj
    have e2 := depth_le_of_adj hadj.symm
    have hm : min (depth x) (depth y) ≤ 1 := by
      have hs' : min (depth x) (depth y) ≤ 1 ∨
          (min (depth x) (depth y) = 2 ∧ x ≠ y ∧ ¬ (triGraph a b).Adj x y) := hs
      rcases hs' with hm | ⟨-, -, hna⟩
      · exact hm
      · exact absurd hadj hna
    omega
  · rcases Nat.eq_zero_or_pos (depth x) with hd0 | hd0
    · omega
    · exact rmove_stay_or_down R h1 hd0 hadj

/-- The same for the second robot. -/
theorem inv_deep_snd (R : Rules) {s t : (Fin a × Fin b) × (Fin a × Fin b)} (hs : Inv s)
    (h : AStep R s t) (hd : 4 ≤ depth t.2) : t.2 = s.2 ∨ depth t.2 + 1 = depth s.2 := by
  obtain ⟨x, y⟩ := s
  obtain ⟨x', y'⟩ := t
  have h' : RMove R x y x' ∧ RMove R y x y' := h
  exact inv_deep_fst R (s := (y, x)) (t := (y', x')) (inv_swap hs) ⟨h'.2, h'.1⟩ hd

end MobilityMatters.Survey.ExplorationLuminous.TriangularTwoOne
