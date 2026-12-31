module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.Rules
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.Reading
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpSafeB2

@[expose] public section

/-!
# type B2: after a Set-Up round two robots are at distance at most the interdistance [Flocchini2013Ring Lemmas 3.1-3.5]

Subtask of hub task 2420 (FlocchiniTeams/SetUpDminMono.lean). See the brief.
[Flocchini2013Ring] Algorithmica 65(3) 2013 §3.2 pp.8-14 (Set-Up type B2, p.9; Lemmas 3.1-3.5).

Proof. A robot that moves is a player (`moveOf_spec`), and every type B2 player sits on a robot
`j` whose block has the least size `s` (`b2_mem_players`). Since `kind = .B2`, not every block has
the size of block `0` (`b2_kind_ne`), so some robot `r` has `bsize r ≠ s`. Robot `r` is not
isolated (type B2, `b2m_not_iso`), so the link `r` or the link `r - 1` holds; across a link the
block size does not change (`b2_step`), so both robots `q, q + 1` of that link are in a block of
size `≠ s` and stay. They are at forward distance `gap q = dmin`. (This avoids the view argument
suggested in the brief: no bound on the number of players is needed.)

| Item | Lean | Status |
|---|---|---|
| a robot sits on every occupied node | `b2m_exists_robot` | PROVED |
| type B2: no robot is isolated | `b2m_not_iso` | PROVED |
| type B2: two robots of `c'` at forward distance `d`, `0 < d ≤ dmin` | `setup_pair_B2` | PROVED |

`#print axioms`: `b2m_exists_robot`: `propext`; `b2m_not_iso`: `propext`, `Quot.sound`;
`setup_pair_B2`: `propext`, `Classical.choice`, `Quot.sound` (standard axioms only; hub build
5 Dec 2026). This file has no `sorry`. The hypothesis `hfree'` of the fixed statement is not used.
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

open MobilityMatters.Assemble.GraphRobots

/-- A robot sits on every occupied node. -/
theorem b2m_exists_robot (n k : ℕ) (c : Fin k → ZMod n) (x : ℕ) (hx : 0 < cfgOf c x) :
    ∃ i, c i = (x : ZMod n) := by
  unfold cfgOf ringCount at hx
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hx
  exact ⟨i, (Finset.mem_filter.mp hi).2⟩

/-- Type B2: no robot is isolated. -/
theorem b2m_not_iso (n : ℕ) (g : ℕ → ℕ) (h : kind n g = .B2) (j : ℕ) (hj : j < kk n g) :
    isolated n g j = false := by
  unfold kind at h
  split_ifs at h with h1
  all_goals first
    | exact absurd h (by decide)
    | (cases hi : isolated n g j
       · rfl
       · exact absurd (List.any_eq_true.mpr ⟨j, by simpa [robots] using hj, hi⟩) h1)

theorem setup_pair_B2 (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (c c' : Fin k → ZMod n) (hfree : ∀ x < n, cfgOf c x ≤ 1) (hK : kind n (cfgOf c) = .B2)
    (hstep : Step (program k) n c c') (hfree' : ∀ x < n, cfgOf c' x ≤ 1) :
    ∃ (i₁ i₂ : Fin k) (d : ℕ), 0 < d ∧ d ≤ dmin n (cfgOf c) ∧ c' i₂ = c' i₁ + (d : ZMod n) := by
  clear hfree'
  have hn : 0 < n := by omega
  have : NeZero n := ⟨by omega⟩
  set g := cfgOf c with hg
  have hkk : kk n g = k := kk_cfgOf n k hn c hfree
  have hK0 : 0 < kk n g := by omega
  obtain ⟨f, hf⟩ := b2_exists_false n g hK
  -- a robot in a block whose size is not the least
  obtain ⟨r, hr, hrs⟩ : ∃ r < kk n g, bsize n g r ≠ b2s n g := by
    by_contra hcon
    push Not at hcon
    exact b2_kind_ne n g (fun j hj => by rw [hcon j hj, hcon 0 hK0]) hK
  -- a link inside such a block
  obtain ⟨q, hq, hqs, hq1s⟩ : ∃ q, link n g q = true ∧ bsize n g q ≠ b2s n g ∧
      bsize n g (q + 1) ≠ b2s n g := by
    have hiso := b2m_not_iso n g hK r hr
    unfold isolated at hiso
    cases h1 : link n g r
    · cases h2 : link n g (r + kk n g - 1)
      · rw [h1, h2] at hiso; simp at hiso
      · have e : bsize n g (r + kk n g - 1 + 1) = bsize n g r :=
          b2_bsize_congr n g _ _ (by
            rw [show r + kk n g - 1 + 1 = r + kk n g by omega, Nat.add_mod_right])
        refine ⟨_, h2, ?_, ?_⟩
        · rw [← b2_step n g hK0 f hf _ h2, e]; exact hrs
        · rw [e]; exact hrs
    · exact ⟨r, h1, hrs, by rw [b2_step n g hK0 f hf r h1]; exact hrs⟩
  -- a robot that moves sits on a robot of a least block
  have hpl : ∀ i, c' i ≠ c i → ∃ j, bsize n g j = b2s n g ∧ (c i).val = pj n g j := by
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
      obtain ⟨j, e, -, hjs, -, -, hx, -⟩ := b2_mem_players n g _ _ hp
      exact ⟨j, hjs, hx⟩
  have hstay : ∀ a, bsize n g a ≠ b2s n g → ∀ i, c i = ((pj n g a : ℕ) : ZMod n) → c' i = c i := by
    intro a ha i hi
    by_contra hne
    obtain ⟨j, hjs, hx⟩ := hpl i hne
    have hv : (c i).val = pj n g a := by
      rw [hi, ZMod.val_natCast, Nat.mod_eq_of_lt (pj_occupied n g hK0 a).1]
    have hm := b2_pj_inj n g hK0 a j (hv.symm.trans hx)
    exact ha (by rw [b2_bsize_congr n g a j hm, hjs])
  obtain ⟨i₁, hi₁⟩ := b2m_exists_robot n k c _ (pj_occupied n g hK0 q).2
  obtain ⟨i₂, hi₂⟩ := b2m_exists_robot n k c _ (pj_occupied n g hK0 (q + 1)).2
  have hgap : gap n g q = dmin n g := by simpa [link] using hq
  refine ⟨i₁, i₂, dmin n g, b2_dmin_pos n g hn (by omega), le_refl _, ?_⟩
  rw [hstay (q + 1) hq1s i₂ hi₂, hstay q hqs i₁ hi₁, hi₁, hi₂, ← hgap]
  have ha' := (pj_occupied n g hK0 q).1
  unfold gap
  rw [ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self]
  ring

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams
