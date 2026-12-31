module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpOcc

@[expose] public section

/-!
# a type-A configuration has a player [Flocchini2013Ring pp.8-9]

Subtask of hub task 2419 (FlocchiniTeams/SetUpLive.lean, `setup_has_player`). See the brief.

The interdistance `dmin` is a gap (`dmin_mem`), so some link holds and some robot is not isolated.
Walking round the ring from an isolated robot to a non-isolated one (`switch_up`, with the period
`kk` of `isolated`, `isolated_add_kk`) gives an isolated robot with a non-isolated neighbour, so the
list `all` of type-A neighbouring blocks is nonempty. Its largest size `S` is attained
(`foldr_max_mem`), the least distance `m` among the entries of size `S` is attained
(`foldr_min_cases`, the distances being gaps `< n`), and the matching entry is a player
(`playersA_nonempty`).

| Item | Lean | Status | `#print axioms` |
|---|---|---|---|
| In a tower-free type-A configuration some robot is a Set-Up player | `setup_player_A` | PROVED | propext, Classical.choice, Quot.sound |
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

open MobilityMatters.Assemble.GraphRobots

/-- Folding `min` over a list of naturals with start value `n` returns either `n` itself or an entry of the list, so the minimum is attained. Used in `dmin_mem` (the least gap) and `playersA_nonempty` (the least distance among entries of maximal size). -/
theorem foldr_min_cases (n : ℕ) (l : List ℕ) : l.foldr min n = n ∨ l.foldr min n ∈ l := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldr_cons, List.mem_cons]
    rcases min_choice a (t.foldr min n) with h | h <;> rw [h]
    · exact Or.inr (Or.inl rfl)
    · rcases ih with h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inr h')

/-- Folding `max` with start value `0` over a nonempty list of naturals returns an entry of the list, so the maximum is attained. The hypothesis `hl : l ≠ []` is needed because the empty fold is `0`. Used in `playersA_nonempty` for the largest block size `S`. -/
theorem foldr_max_mem (l : List ℕ) (hl : l ≠ []) : l.foldr max 0 ∈ l := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a t ih =>
    simp only [List.foldr_cons, List.mem_cons]
    rcases t with _ | ⟨b, t'⟩
    · left; simp
    · rcases max_choice a ((b :: t').foldr max 0) with h | h <;> rw [h]
      · exact Or.inl rfl
      · exact Or.inr (ih (by simp))

/-- Discrete intermediate-value step: if a predicate `P` on naturals holds at `a` and fails at `a + d`, there is an index `j` with `a ≤ j < a + d` where `P j = true` and `P (j + 1) = false`. Used twice in `exists_nbIso` with `P` the predicate `isolated n g` and its negation. -/
theorem switch_up (P : ℕ → Bool) (a : ℕ) :
    ∀ d, P a = true → P (a + d) = false → ∃ j, a ≤ j ∧ j < a + d ∧ P j = true ∧ P (j + 1) = false := by
  intro d
  induction d with
  | zero => intro h1 h2; simp_all
  | succ d ih =>
    intro h1 h2
    cases h : P (a + d) with
    | true => exact ⟨a + d, by omega, by omega, h, by rw [← h2, Nat.add_assoc]⟩
    | false =>
      obtain ⟨j, hj1, hj2, hj3, hj4⟩ := ih h1 h
      exact ⟨j, hj1, by omega, hj3, hj4⟩

/-- Every gap `gap n g j` is below `n` when `0 < n`, since a gap is a residue modulo `n`. Used in `dmin_mem` and `nbIso_lt` to bound the distances. -/
theorem gap_lt (n : ℕ) (hn : 0 < n) (g : ℕ → ℕ) (j : ℕ) : gap n g j < n := Nat.mod_lt _ hn

/-- The gap sequence has period `kk n g`: `gap n g (m + kk n g) = gap n g m`. Proved by reducing modulo `n` with `gap_mod`. Used in `isolated_add_kk`. -/
theorem gap_add_kk (n : ℕ) (g : ℕ → ℕ) (m : ℕ) : gap n g (m + kk n g) = gap n g m := by
  rw [← gap_mod n g (m + kk n g), Nat.add_mod_right, gap_mod]

theorem isolated_add_kk (n : ℕ) (g : ℕ → ℕ) (hK : 0 < kk n g) (m : ℕ) :
    isolated n g (m + kk n g) = isolated n g m := by
  have e : m + kk n g + kk n g - 1 = (m + kk n g - 1) + kk n g := by omega
  unfold isolated link
  rw [e, gap_add_kk, gap_add_kk]

theorem dmin_mem (n : ℕ) (hn : 0 < n) (g : ℕ → ℕ) (hK : 0 < kk n g) :
    ∃ j < kk n g, gap n g j = dmin n g := by
  have h0 : gap n g 0 ∈ (List.range (kk n g)).map (gap n g) :=
    List.mem_map.mpr ⟨0, List.mem_range.mpr hK, rfl⟩
  have hle := foldr_min_le n _ _ h0
  have hlt := gap_lt n hn g 0
  rcases foldr_min_cases n ((List.range (kk n g)).map (gap n g)) with h | h
  · exfalso; omega
  · obtain ⟨j, hj, e⟩ := List.mem_map.mp h
    exact ⟨j, List.mem_range.mp hj, e⟩

theorem nbIso_lt (n : ℕ) (hn : 0 < n) (g : ℕ → ℕ) (j : ℕ) (q : ℕ × ℕ × ℕ)
    (hq : q ∈ nbIso n g j) : q.2.1 < n ∧ q.2.2 < n := by
  unfold nbIso at hq
  rw [List.mem_append] at hq
  rcases hq with hq | hq <;> split at hq <;> simp only [List.mem_cons, List.not_mem_nil,
    or_false] at hq <;> subst hq <;>
    exact ⟨gap_lt n hn g _, Nat.mod_lt _ hn⟩

/-- An isolated robot with a non-isolated neighbour exists when some robot is isolated. -/
theorem exists_nbIso (n : ℕ) (hn : 0 < n) (g : ℕ → ℕ) (hK : 0 < kk n g)
    (j0 : ℕ) (hj0 : j0 < kk n g) (hi0 : isolated n g j0 = true) :
    ∃ j < kk n g, isolated n g j = true ∧ nbIso n g j ≠ [] := by
  obtain ⟨j1, hj1, e1⟩ := dmin_mem n hn g hK
  have hl1 : link n g j1 = true := by unfold link; rw [e1]; exact beq_self_eq_true _
  have hi1 : isolated n g j1 = false := by unfold isolated; rw [hl1]; rfl
  rcases Nat.lt_or_ge j0 j1 with h | h
  · obtain ⟨j, -, hj, hJ, hJ1⟩ := switch_up (isolated n g) j0 (j1 - j0) hi0
      (by rw [show j0 + (j1 - j0) = j1 by omega]; exact hi1)
    refine ⟨j, by omega, hJ, ?_⟩
    unfold nbIso
    rw [hJ1]
    simp
  · have hne : j1 ≠ j0 := by rintro rfl; rw [hi0] at hi1; cases hi1
    obtain ⟨m, -, hm, hM, hM1⟩ := switch_up (fun x => !isolated n g x) j1 (j0 - j1)
      (by simp [hi1]) (by rw [show j1 + (j0 - j1) = j0 by omega]; simp [hi0])
    simp only [Bool.not_eq_true', Bool.not_eq_false'] at hM hM1
    refine ⟨m + 1, by omega, hM1, ?_⟩
    have e : m + 1 + kk n g - 1 = m + kk n g := by omega
    unfold nbIso
    rw [e, isolated_add_kk n g hK, hM]
    simp

theorem playersA_nonempty (n : ℕ) (hn : 0 < n) (g : ℕ → ℕ) (hK : 0 < kk n g)
    (j0 : ℕ) (hj0 : j0 < kk n g) (hi0 : isolated n g j0 = true) :
    ∃ j < kk n g, ∃ y < n, (pj n g j, y) ∈ playersA n g := by
  set iso := (robots n g).filter (isolated n g) with hiso
  set all := iso.flatMap (nbIso n g) with hall
  set S := (all.map (·.1)).foldr max 0 with hS
  set m := ((all.filter fun q => q.1 == S).map (·.2.1)).foldr min n with hm
  obtain ⟨j, hj, hJ, hne⟩ := exists_nbIso n hn g hK j0 hj0 hi0
  have hjiso : j ∈ iso := List.mem_filter.mpr ⟨List.mem_range.mpr hj, hJ⟩
  obtain ⟨q0, hq0⟩ := List.exists_mem_of_ne_nil _ hne
  have hq0all : q0 ∈ all := List.mem_flatMap.mpr ⟨j, hjiso, hq0⟩
  have hSmem : S ∈ all.map (·.1) := foldr_max_mem _ (by
    intro h; rw [List.map_eq_nil_iff] at h; rw [h] at hq0all; simp at hq0all)
  obtain ⟨q1, hq1, hq1S⟩ := List.mem_map.mp hSmem
  have hq1D : q1.2.1 ∈ (all.filter fun q => q.1 == S).map (·.2.1) :=
    List.mem_map.mpr ⟨q1, List.mem_filter.mpr ⟨hq1, by simp [hq1S]⟩, rfl⟩
  obtain ⟨j1, hj1, hq1nb⟩ := List.mem_flatMap.mp hq1
  have hmle : m ≤ q1.2.1 := foldr_min_le n _ _ hq1D
  have hq1lt := (nbIso_lt n hn g j1 q1 hq1nb).1
  rcases foldr_min_cases n ((all.filter fun q => q.1 == S).map (·.2.1)) with h | h
  · exfalso; rw [← hm] at h; omega
  rw [← hm] at h
  obtain ⟨q2, hq2, hq2m⟩ := List.mem_map.mp h
  obtain ⟨hq2all, hq2S⟩ := List.mem_filter.mp hq2
  obtain ⟨j2, hj2, hq2nb⟩ := List.mem_flatMap.mp hq2all
  refine ⟨j2, List.mem_range.mp (List.mem_filter.mp hj2).1, q2.2.2,
    (nbIso_lt n hn g j2 q2 hq2nb).2, ?_⟩
  show (pj n g j2, q2.2.2) ∈ iso.flatMap fun j =>
    ((nbIso n g j).filter fun q => q.1 == S && q.2.1 == m).map fun q => (pj n g j, q.2.2)
  refine List.mem_flatMap.mpr ⟨j2, hj2, List.mem_map.mpr ⟨q2, List.mem_filter.mpr ⟨hq2nb, ?_⟩, rfl⟩⟩
  rw [hq2S, hq2m]
  simp

/-- In a tower-free type-A configuration some robot is a Set-Up player. -/
theorem setup_player_A (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (c : Fin k → ZMod n) (hfree : ∀ x < n, cfgOf c x ≤ 1)
    (hA : kind n (cfgOf c) = .A) :
    ∃ i : Fin k, ∃ y < n, ((c i).val, y) ∈ setupPlayers n (cfgOf c) := by
  clear hc
  have hn : 0 < n := by omega
  have hK : 0 < kk n (cfgOf c) := by rw [kk_cfgOf n k hn c hfree]; omega
  have hany : (robots n (cfgOf c)).any (isolated n (cfgOf c)) = true := by
    by_contra h
    unfold kind at hA
    simp only [h, ↓reduceIte] at hA
    split_ifs at hA
  obtain ⟨j0, hj0, hi0⟩ := List.any_eq_true.mp hany
  obtain ⟨j, -, y, hy, hmem⟩ :=
    playersA_nonempty n hn (cfgOf c) hK j0 (List.mem_range.mp hj0) hi0
  obtain ⟨hlt, hpos⟩ := pj_occupied n (cfgOf c) hK j
  have hmem' : (pj n (cfgOf c) j, y) ∈ setupPlayers n (cfgOf c) := by
    unfold setupPlayers; rw [hA]; exact hmem
  generalize pj n (cfgOf c) j = x at hlt hpos hmem'
  unfold cfgOf ringCount at hpos
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  refine ⟨i, y, hy, ?_⟩
  rw [hi, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  exact hmem'

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams
