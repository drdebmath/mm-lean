module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.Rules
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.Reading
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpSafeA

@[expose] public section

/-!
# type A: after a Set-Up round two robots are at distance at most the interdistance [Flocchini2013Ring Lemmas 3.1-3.5]

Subtask of hub task 2420 (FlocchiniTeams/SetUpDminMono.lean). See the brief.

Proof. The interdistance `dmin` is a `foldr min n` over the gaps, each below `n`, so some gap `j`
attains it (`dmin_attained`). Then `link j` holds, so robots `j` and `j + 1` are not isolated. In a
tower-free configuration of type A every player is an isolated robot (`mem_playersA`, `pj_inj`,
`isolated_congr`), and a robot that moves plays along a `PlaysAt` pair (`moveOf_spec`), so the
robots on `pj j` and `pj (j + 1)` (they exist: `exists_robot`) stay. Their forward distance is
`gap j = dmin`.

| Item | Lean | Status |
|---|---|---|
| a nonempty `foldr min n` of values below `n` is attained | `foldr_min_mem` | PROVED |
| the interdistance is some gap | `dmin_attained` | PROVED |
| a robot sits on each occupied node | `exists_robot` | PROVED |
| type A: two robots of `c'` at forward distance `d`, `0 < d ≤ dmin` | `setup_pair_A` | PROVED |

`#print axioms setup_pair_A`: `propext`, `Classical.choice`, `Quot.sound` (hub build, 5 Dec 2026).
The fixed statement keeps the hypothesis `hfree'` (tower-free `c'`), which the proof does not use.
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

open MobilityMatters.Assemble.GraphRobots

/-- A `foldr min n` over a nonempty list of values below `n` is attained. -/
theorem foldr_min_mem (n : ℕ) (l : List ℕ) (hl : l ≠ []) (h : ∀ x ∈ l, x < n) :
    l.foldr min n ∈ l := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a l ih =>
    simp only [List.foldr_cons, List.mem_cons]
    by_cases hl' : l = []
    · subst hl'
      left
      simp only [List.foldr_nil]
      exact min_eq_left (le_of_lt (h a (by simp)))
    · have ih' := ih hl' fun x hx => h x (by simp [hx])
      rcases min_choice a (l.foldr min n) with e | e
      · exact Or.inl e
      · rw [e]; exact Or.inr ih'

/-- The interdistance is the gap of some robot. -/
theorem dmin_attained (n : ℕ) (g : ℕ → ℕ) (hn : 0 < n) (hk : 0 < kk n g) :
    ∃ j < kk n g, gap n g j = dmin n g := by
  have hm := foldr_min_mem n ((List.range (kk n g)).map (gap n g))
    (by simp; omega)
    (by
      intro x hx
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
      exact Nat.mod_lt _ hn)
  obtain ⟨j, hj, he⟩ := List.mem_map.mp hm
  exact ⟨j, List.mem_range.mp hj, he⟩

/-- A robot sits on every occupied node. -/
theorem exists_robot (n k : ℕ) (c : Fin k → ZMod n) (x : ℕ) (hx : 0 < cfgOf c x) :
    ∃ i, c i = (x : ZMod n) := by
  unfold cfgOf ringCount at hx
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hx
  exact ⟨i, (Finset.mem_filter.mp hi).2⟩

theorem setup_pair_A (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (c c' : Fin k → ZMod n) (hfree : ∀ x < n, cfgOf c x ≤ 1) (hK : kind n (cfgOf c) = .A)
    (hstep : Step (program k) n c c') (hfree' : ∀ x < n, cfgOf c' x ≤ 1) :
    ∃ (i₁ i₂ : Fin k) (d : ℕ), 0 < d ∧ d ≤ dmin n (cfgOf c) ∧ c' i₂ = c' i₁ + (d : ZMod n) := by
  have : NeZero n := ⟨by omega⟩
  set g := cfgOf c with hg
  have hkk : kk n g = k := kk_cfgOf n k (by omega) c hfree
  have hK0 : 0 < kk n g := by omega
  obtain ⟨j, _, hj⟩ := dmin_attained n g (by omega) hK0
  -- robots `j` and `j + 1` are not isolated
  have hlink : link n g j = true := by simp [link, hj]
  have hgap : gap n g (j + kk n g) = gap n g j := by
    rw [← gap_mod n g (j + kk n g), Nat.add_mod_right, gap_mod]
  have hiso0 : isolated n g j = false := by simp [isolated, hlink]
  have hiso1 : isolated n g (j + 1) = false := by
    have : link n g (j + kk n g) = true := by simp [link, hgap, hj]
    unfold isolated
    rw [show j + 1 + kk n g - 1 = j + kk n g by omega, this]
    simp
  -- a robot on a non-isolated node does not move
  have hstay : ∀ (jj : ℕ) (i : Fin k), isolated n g jj = false → c i = (pj n g jj : ZMod n) →
      c' i = c i := by
    intro jj i hjj hi
    rcases hstep i with h | ⟨b, h⟩
    · exact h
    · rw [h]
      by_contra hne
      have hp := (moveOf_spec n k hk hkn hc c (fun x hx => le_trans (hfree x hx) (by omega)) i b).2
        hne
      unfold PlaysAt at hp
      split_ifs at hp with hcond
      swap
      · exact absurd hfree hcond
      unfold setupPlayers at hp
      rw [hK] at hp
      obtain ⟨j', hj', hx, _⟩ := mem_playersA n g _ _ hp
      have hv : (c i).val = pj n g jj := by
        rw [hi, ZMod.val_natCast, Nat.mod_eq_of_lt (pj_occupied n g hK0 jj).1]
      rw [hv] at hx
      have := isolated_congr n g hK0 _ _ (pj_inj n g hK0 _ _ hx)
      rw [hjj, hj'] at this
      exact absurd this (by decide)
  obtain ⟨i₁, hi₁⟩ := exists_robot n k c _ (pj_occupied n g hK0 j).2
  obtain ⟨i₂, hi₂⟩ := exists_robot n k c _ (pj_occupied n g hK0 (j + 1)).2
  refine ⟨i₁, i₂, dmin n g, one_le_dmin n g (by omega) (by omega), le_refl _, ?_⟩
  rw [hstay j i₁ hiso0 hi₁, hstay (j + 1) i₂ hiso1 hi₂, hi₁, hi₂, ← hj]
  have ha := (pj_occupied n g hK0 j).1
  unfold gap
  rw [ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self]
  ring

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams
