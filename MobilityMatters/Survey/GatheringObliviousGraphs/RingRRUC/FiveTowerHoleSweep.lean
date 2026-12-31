module

public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerHoleRun

@[expose] public section

/-!
# fixed-order clockwise sweep from sorted full occupancy

| Source | Lean declaration | Status |
| --- | --- | --- |
| Navarra2025Oblivious, Theorem III.3, p. 5, omitted tower placement | `sweep` | PROVED |

The robot at index `i` of the ready order sits, at suffix time `q * k + m` (`m < k`), on node
`b - r i + q + (if i < m then 1 else 0)` (`SweepAux.inv`). Every node except the one ahead of the
active robot is occupied (`SweepAux.occ`), so the clockwise move is legal by `Moves.full` or
`Moves.endNode`, and at least four occupied nodes prevent gathering.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.TowerHole

open MobilityMatters.Assemble.ObliviousGraphGathering
/-- The step-by-step sweep: the active robot moves one node clockwise. -/
def SweepAux.run (alg : RingProgram) (hk : 0 < alg.robots) (π : Equiv.Perm (Fin alg.robots)) (T : ℕ)
    (c : Config alg) : ℕ → Config alg
  | 0 => c
  | t + 1 => Function.update (run alg hk π T c t) (active hk π (T + t))
      (run alg hk π T c t (active hk π (T + t)) + 1)

/-- The active robot is periodic in time with period `k` (the number of robots): shifting the offset `m` by `q * k` does not change `active hk π (T + ·)`. Used by `SweepAux.active_mod` and in the next-round case of `SweepAux.inv`. -/
theorem SweepAux.active_period {k : ℕ} (hk : 0 < k) (π : Equiv.Perm (Fin k)) (T q m : ℕ) :
    active hk π (T + (q * k + m)) = active hk π (T + m) := by
  unfold active
  congr 2
  have : T + (q * k + m) = (T + m) + k * q := by ring
  rw [this, Nat.add_mul_mod_self_left]

/-- The active robot at suffix time `T + t` equals the one at `T + t % k`, so only the position inside the round matters. Follows from `SweepAux.active_period`; used in `SweepAux.occ`. -/
theorem SweepAux.active_mod {k : ℕ} (hk : 0 < k) (π : Equiv.Perm (Fin k)) (T t : ℕ) :
    active hk π (T + t) = active hk π (T + t % k) := by
  conv_lhs => rw [← Nat.div_add_mod' t k]
  exact active_period hk π T _ _

/-- Within one round the active robots at offsets `i, i' < k` are distinct: equal active robots force `i = i'`, because `π` is injective and `i ≡ i' [MOD k]` with both below `k`. Used in `SweepAux.inv` to show a move leaves the other robots in place. -/
theorem SweepAux.active_inj {k : ℕ} (hk : 0 < k) (π : Equiv.Perm (Fin k)) (T : ℕ) (i i' : Fin k)
    (h : active hk π (T + i.val) = active hk π (T + i'.val)) : i = i' := by
  unfold active at h
  have h1 := congrArg Fin.val (π.injective h)
  simp only at h1
  have h2 : i.val ≡ i'.val [MOD k] := Nat.ModEq.add_left_cancel' T h1
  exact Fin.ext (by
    have := h2
    unfold Nat.ModEq at this
    rwa [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt i'.isLt] at this)

/-- Position invariant of the clockwise sweep `SweepAux.run`. If at the start robot `active hk π (T + i)` sits on node `b - r i` (hypothesis `hc`), then after `q * k + m` steps with `m ≤ k` it sits on `b - r i + q + (1 if i < m, else 0)`: one move per completed round, plus one if it was already active in the current round. Proved by induction on `q` and `m` with `SweepAux.active_inj` and `SweepAux.active_period`; used in `SweepAux.occ`. -/
theorem SweepAux.inv (alg : RingProgram) (hk : 0 < alg.robots) (π : Equiv.Perm (Fin alg.robots))
    (T : ℕ) (c : Config alg) (b : ZMod 5) (r : Fin alg.robots → Fin 5)
    (hc : ∀ i : Fin alg.robots, c (active hk π (T + i.val)) = b - (r i).val)
    (i : Fin alg.robots) :
    ∀ q m, m ≤ alg.robots →
      run alg hk π T c (q * alg.robots + m) (active hk π (T + i.val)) =
        b - (r i).val + (q : ZMod 5) + (if i.val < m then 1 else 0) := by
  intro q
  induction q with
  | zero =>
    intro m hm
    induction m with
    | zero => simp [run, hc]
    | succ m ihm =>
      have hm' : m < alg.robots := hm
      have ih := ihm (le_of_lt hm')
      simp only [zero_mul, zero_add] at ih ⊢
      rw [run]
      have ha : active hk π (T + m) = active hk π (T + (⟨m, hm'⟩ : Fin alg.robots).val) := rfl
      rw [ha]
      by_cases hi : i = ⟨m, hm'⟩
      · subst hi
        rw [Function.update_self, ih]
        simp
      · rw [Function.update_of_ne (fun h => hi (active_inj hk π T _ _ h)), ih]
        have : i.val ≠ m := fun h => hi (Fin.ext h)
        by_cases h1 : i.val < m
        · simp [h1, show i.val < m + 1 by omega]
        · simp [h1, show ¬ i.val < m + 1 by omega]
  | succ q ihq =>
    intro m hm
    induction m with
    | zero =>
      have := ihq alg.robots le_rfl
      rw [show (q + 1) * alg.robots + 0 = q * alg.robots + alg.robots by ring, this]
      simp [i.isLt]
      ring
    | succ m ihm =>
      have hm' : m < alg.robots := hm
      have ih := ihm (le_of_lt hm')
      rw [show (q + 1) * alg.robots + (m + 1) = ((q + 1) * alg.robots + m) + 1 by ring, run,
        active_period]
      have ha : active hk π (T + m) = active hk π (T + (⟨m, hm'⟩ : Fin alg.robots).val) := rfl
      rw [ha]
      by_cases hi : i = ⟨m, hm'⟩
      · subst hi
        rw [Function.update_self, ih]
        simp
      · rw [Function.update_of_ne (fun h => hi (active_inj hk π T _ _ h)), ih]
        have : i.val ≠ m := fun h => hi (Fin.ext h)
        by_cases h1 : i.val < m
        · simp [h1, show i.val < m + 1 by omega]
        · simp [h1, show ¬ i.val < m + 1 by omega]

/-- Every node except the one ahead of the active robot is occupied. -/
theorem SweepAux.occ (alg : RingProgram) (hk : 0 < alg.robots) (π : Equiv.Perm (Fin alg.robots))
    (T : ℕ) (c : Config alg) (b : ZMod 5) (r : Fin alg.robots → Fin 5)
    (hmono : Monotone r) (hsurj : Function.Surjective r)
    (hc : ∀ i : Fin alg.robots, c (active hk π (T + i.val)) = b - (r i).val) (t : ℕ)
    (x : ZMod 5) (hx : x ≠ run alg hk π T c t (active hk π (T + t)) + 1) :
    ∃ j, run alg hk π T c t j = x := by
  set q := t / alg.robots
  set m : Fin alg.robots := ⟨t % alg.robots, Nat.mod_lt _ hk⟩
  have ht : t = q * alg.robots + m.val := (Nat.div_add_mod' t alg.robots).symm
  have hI := inv alg hk π T c b r hc
  have hact : active hk π (T + t) = active hk π (T + m.val) := active_mod hk π T t
  have hp : run alg hk π T c t (active hk π (T + t)) = b - (r m).val + (q : ZMod 5) := by
    rw [hact, ht, hI m q m.val m.isLt.le]; simp
  rw [hp] at hx
  -- rank of x
  set y : ZMod 5 := b + q - x
  have hy : ((y.val : ℕ) : ZMod 5) = y := ZMod.natCast_zmod_val y
  have hyl : y.val < 5 := ZMod.val_lt y
  have hxe : x = b + q - (y.val : ZMod 5) := by rw [hy]; ring
  by_cases hge : (r m).val ≤ y.val
  · -- a robot of rank y.val that has not moved yet
    obtain ⟨i, hi, hri⟩ : ∃ i : Fin alg.robots, ¬ i.val < m.val ∧ (r i).val = y.val := by
      by_cases heq : (r m).val = y.val
      · exact ⟨m, lt_irrefl _, heq⟩
      · obtain ⟨i, hi⟩ := hsurj ⟨y.val, hyl⟩
        refine ⟨i, fun hlt => ?_, by rw [hi]⟩
        have := hmono (le_of_lt (show i < m from hlt))
        rw [hi] at this
        have : y.val ≤ (r m).val := this
        omega
    refine ⟨active hk π (T + i.val), ?_⟩
    rw [ht, hI i q m.val m.isLt.le, hri, hxe]; simp only [hi, ↓reduceIte, add_zero]; ring
  · have hne : y.val + 1 ≠ (r m).val := by
      intro h
      apply hx
      rw [hxe, ← h]; push_cast; ring
    have hlt5 : y.val + 1 < 5 := by have := (r m).isLt; omega
    obtain ⟨i, hi⟩ := hsurj ⟨y.val + 1, hlt5⟩
    have hil : i.val < m.val := by
      by_contra hc'
      have := hmono (show m ≤ i from Fin.le_def.mpr (by omega))
      rw [hi] at this
      have : (r m).val ≤ y.val + 1 := this
      omega
    refine ⟨active hk π (T + i.val), ?_⟩
    rw [ht, hI i q m.val m.isLt.le, hi, hxe]; simp only [hil, ↓reduceIte]; push_cast; ring

/-- Navarra2025Oblivious, Theorem III.3, p. 5 (omitted tower placement): from a `Ready` configuration (robots on nodes `b - r i`, `r` monotone and surjective onto `Fin 5`) the fixed-order clockwise sweep `SweepAux.run` is a `Suffix`. Each step moves the active robot one node clockwise; legality comes from `Moves.full` when the next node is occupied, otherwise from `Moves.endNode`, since that node is then a `Hole` (by `SweepAux.occ`). Safety: at least four nodes stay occupied, so the robots never gather. Needs `moving`, a `Moves` witness and `0 < alg.robots`. -/
theorem sweep (alg : RingProgram) (moving : Prop) (moves : Moves alg moving) (hm : moving)
    (hk : 0 < alg.robots) (π : Equiv.Perm (Fin alg.robots)) (T : ℕ)
    (c : Config alg) (hr : Ready (alg := alg) hk π T c) :
    Nonempty (Suffix alg hk π T c) := by
  obtain ⟨b, r, hmono, hsurj, hc⟩ := hr
  have hocc := SweepAux.occ alg hk π T c b r hmono hsurj hc
  refine ⟨{ pos := SweepAux.run alg hk π T c, start_eq := rfl, step := ?_, safe := ?_ }⟩
  · intro t
    set a := active hk π (T + t)
    set p := SweepAux.run alg hk π T c t
    refine ⟨p a + 1, ?_, rfl⟩
    by_cases hfull : Occupied p (p a + 1)
    · have hs : Function.Surjective p := by
        intro x
        by_cases hx : x = p a + 1
        · subst hx; exact hfull
        · exact hocc t x hx
      exact moves.full hm p hs a _ (Or.inl rfl)
    · have hh : Hole p (p a + 1) := by
        intro x
        constructor
        · rintro hx rfl; exact hfull hx
        · intro hx; exact hocc t x hx
      exact moves.endNode p a _ hh (Or.inl rfl) _ (Or.inl rfl)
  · intro t hg
    obtain ⟨j, hj⟩ := hocc t (SweepAux.run alg hk π T c t (active hk π (T + t)) - 1) (by
      intro h
      have : (-1 : ZMod 5) = 1 := by linear_combination h
      exact absurd this (by decide))
    have := hg j (active hk π (T + t))
    rw [hj] at this
    have : (-1 : ZMod 5) = 0 := by linear_combination this
    exact absurd this (by decide)

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.TowerHole
