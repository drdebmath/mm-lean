module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.Rules
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpMonoA
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpSafeB1

@[expose] public section

/-!
# type B1 with a single leader: after a Set-Up round two robots are at distance at most the interdistance [Flocchini2013Ring Lemmas 3.1-3.5]

Subtask of hub task 2420 (FlocchiniTeams/SetUpDminMono.lean). See the brief.
[Flocchini2013Ring] Algorithmica 65(3) 2013 §3.2 pp.8-14 (Set-Up type B1, p.9; Lemmas 3.1-3.5).

Proof. In branch 1 of `playersB1` (exactly one leader `j0`) the only players are robots `j` with
`leader j = true` (`b1_mem_playersB1`), so the only player is robot `j0`, and a robot that moves
is a player (`moveOf_spec`). No robot is isolated (type B1), so robot `j0 + 2` has the link
`j0 + 1` or the link `j0 + 2` (`b1o_link_of_not_iso`). The robots `j0 + 1, j0 + 2, j0 + 3` are on
nodes other than that of `j0` (`k ≥ 17`), so both robots of that link stay, at forward distance
`gap = dmin`.

| Item | Lean | Status |
|---|---|---|
| `link` depends on the index mod `kk` | `b1o_link_mod` | PROVED |
| type B1: no robot is isolated | `b1o_not_iso` | PROVED |
| type B1 with a single leader: two robots of `c'` at forward distance `d`, `0 < d ≤ dmin` | `setup_pair_B1_one` | PROVED |

`#print axioms`: `b1o_link_mod`: `propext`; `b1o_not_iso`: `propext`, `Quot.sound`;
`setup_pair_B1_one`: `propext`, `Classical.choice`, `Quot.sound`. This file has no `sorry`.
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

open MobilityMatters.Assemble.GraphRobots

/-- `link` depends only on the index mod `kk`. -/
theorem b1o_link_mod (n : ℕ) (g : ℕ → ℕ) (j : ℕ) : link n g (j % kk n g) = link n g j := by
  simp only [link, gap_mod]

/-- Type B1: no robot is isolated. -/
theorem b1o_not_iso (n : ℕ) (g : ℕ → ℕ) (h : kind n g = .B1) (j : ℕ) (hj : j < kk n g) :
    isolated n g j = false := by
  unfold kind at h
  split_ifs at h with h1
  all_goals first
    | exact absurd h (by decide)
    | (cases hi : isolated n g j
       · rfl
       · exact absurd (List.any_eq_true.mpr ⟨j, by simpa [robots] using hj, hi⟩) h1)

theorem setup_pair_B1_one (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (c c' : Fin k → ZMod n) (hfree : ∀ x < n, cfgOf c x ≤ 1) (hK : kind n (cfgOf c) = .B1)
    (hL : ((robots n (cfgOf c)).filter (leader n (cfgOf c))).length = 1)
    (hstep : Step (program k) n c c') (hfree' : ∀ x < n, cfgOf c' x ≤ 1) :
    ∃ (i₁ i₂ : Fin k) (d : ℕ), 0 < d ∧ d ≤ dmin n (cfgOf c) ∧ c' i₂ = c' i₁ + (d : ZMod n) := by
  have hn : 0 < n := by omega
  have : NeZero n := ⟨by omega⟩
  set g := cfgOf c with hg
  have hkk : kk n g = k := kk_cfgOf n k hn c hfree
  have hK0 : 0 < kk n g := by omega
  -- the single leader
  obtain ⟨j0, hj0⟩ := List.length_eq_one_iff.mp hL
  have hlead : ∀ j < kk n g, leader n g j = true → j = j0 := by
    intro j hj hl
    have : j ∈ (robots n g).filter (leader n g) := by
      simp [robots, List.mem_filter, hj, hl]
    rw [hj0] at this
    simpa using this
  have hj0lt : j0 < kk n g := by
    have : j0 ∈ (robots n g).filter (leader n g) := by rw [hj0]; simp
    simpa [robots] using (List.mem_filter.mp this).1
  -- robots `j0, …, j0 + 3`
  obtain ⟨P, hP⟩ : ∃ P : ℕ → ℕ, ∀ a, P a = pj n g (j0 + a) := ⟨_, fun _ => rfl⟩
  have hPn : ∀ a, P a < n := fun a => by rw [hP]; exact (pj_occupied n g hK0 _).1
  have hPocc : ∀ a, 0 < g (P a) := fun a => by rw [hP]; exact (pj_occupied n g hK0 _).2
  have hd : ∀ a, 0 < a → a < 4 → P a ≠ P 0 := by
    intro a ha0 ha h
    rw [hP, hP, ← b1_pj_mod' n g (j0 + a), ← b1_pj_mod' n g (j0 + 0)] at h
    have := b1_pj_inj n g hK0 _ _ (Nat.mod_lt _ hK0) (Nat.mod_lt _ hK0) h
    rw [b1_mod_lt2 (kk n g) (j0 + a) (by omega), b1_mod_lt2 (kk n g) (j0 + 0) (by omega)] at this
    split_ifs at this <;> omega
  -- a robot that moves sits on the leader's node
  have hpl : ∀ i, c' i ≠ c i → (c i).val = P 0 := by
    intro i hne
    rcases hstep i with h | ⟨b, h⟩
    · exact absurd h hne
    · rw [h] at hne
      have hp := (moveOf_spec n k hk hkn hc c
        (fun x hx => le_trans (hfree x hx) (by omega)) i b).2 hne
      unfold PlaysAt at hp
      split_ifs at hp with hcond
      swap
      · exact absurd hfree hcond
      unfold setupPlayers at hp
      rw [hK] at hp
      obtain ⟨j, hj, hx, -, hl1, -⟩ := b1_mem_playersB1 n g _ _ hp
      rw [hx, hlead j hj (hl1 hL), hP, Nat.add_zero]
  have hval : ∀ i a, c i = ((P a : ℕ) : ZMod n) → (c i).val = P a := by
    intro i a h
    rw [h, ZMod.val_natCast, Nat.mod_eq_of_lt (hPn a)]
  have hstay : ∀ a, 0 < a → a < 4 → ∀ i, c i = ((P a : ℕ) : ZMod n) → c' i = c i := by
    intro a ha0 ha i hi
    by_contra hne
    exact hd a ha0 ha ((hval i a hi).symm.trans (hpl i hne))
  -- a link with both robots staying
  have hdone : ∀ a, 0 < a → a < 3 → link n g (j0 + a) = true →
      ∃ (i₁ i₂ : Fin k) (d : ℕ), 0 < d ∧ d ≤ dmin n g ∧ c' i₂ = c' i₁ + (d : ZMod n) := by
    intro a ha0 ha hla
    obtain ⟨i₁, hi₁⟩ := exists_robot n k c _ (hPocc a)
    obtain ⟨i₂, hi₂⟩ := exists_robot n k c _ (hPocc (a + 1))
    have hgap : gap n g (j0 + a) = dmin n g := by simpa [link] using hla
    refine ⟨i₁, i₂, dmin n g, one_le_dmin n g (by omega) (by omega), le_refl _, ?_⟩
    rw [hstay (a + 1) (by omega) (by omega) i₂ hi₂, hstay a ha0 (by omega) i₁ hi₁, hi₁, hi₂,
      ← hgap, hP, hP]
    have ha' := (pj_occupied n g hK0 (j0 + a)).1
    unfold gap
    rw [show j0 + (a + 1) = j0 + a + 1 by omega, ZMod.natCast_mod, Nat.cast_sub (by omega),
      Nat.cast_add, ZMod.natCast_self]
    ring
  -- robot `j0 + 2` is not isolated
  have hiso := b1o_not_iso n g hK ((j0 + 2) % kk n g) (Nat.mod_lt _ hK0)
  unfold isolated at hiso
  have e1 : ((j0 + 2) % kk n g + kk n g - 1) % kk n g = (j0 + 1) % kk n g := by
    rw [b1_mod_lt2 (kk n g) (j0 + 2) (by omega), b1_mod_lt2 (kk n g) (j0 + 1) (by omega)]
    split_ifs <;> rw [b1_mod_lt2 _ _ (by omega)] <;> split_ifs <;> omega
  have l1 : link n g ((j0 + 2) % kk n g + kk n g - 1) = link n g (j0 + 1) := by
    rw [← b1o_link_mod n g ((j0 + 2) % kk n g + kk n g - 1), e1, b1o_link_mod]
  rw [l1, b1o_link_mod] at hiso
  cases h2 : link n g (j0 + 2)
  · cases h1 : link n g (j0 + 1)
    · rw [h1, h2] at hiso; simp at hiso
    · exact hdone 1 (by omega) (by omega) h1
  · exact hdone 2 (by omega) (by omega) h2

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams
