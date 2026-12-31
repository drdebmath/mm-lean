module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.Rules
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpOcc
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpTypeC
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpMonoA
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpMonoB1One
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpMonoB1Pairs
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpMonoB1Sym
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpMonoB2

@[expose] public section

/-!
# a Set-Up round never raises the interdistance [Flocchini2013Ring Lemmas 3.1-3.5]

Subtask of hub task 2396 (FlocchiniTeams/SetUpTerm.lean). See the brief.

[Flocchini2013Ring] pp.8-14 (Lemmas 3.1-3.5): the interdistance never increases during Set-Up.
Proof: in the tower-free `c'` two robots at forward distance `d` (`0 < d < n`) force a gap of
`c'` of length at most `d` (`dmin_le_of_pair`: the gap starting at the first robot cannot jump over
the occupied node of the second, `between_empty`).  Such a pair with `d ≤ dmin (cfgOf c)` exists in
each Set-Up type: A, B1 (three cases of `playersB1`), B2 (subtasks 2586-2590, `setup_pair_*`);
type C rounds that move lower the interdistance (`setup_typeC_lowers`, sibling SetUpTypeC.lean);
type D is no-towers-final, excluded by `hnot`.

| Item | Lean | Status | `#print axioms` |
|---|---|---|---|
| a robot's node is occupied | `mono_cfgOf_pos` | PROVED | propext, Classical.choice, Quot.sound |
| two robots at distance `d` bound the interdistance by `d` | `dmin_le_of_pair` | PROVED | propext, Classical.choice, Quot.sound |
| the interdistance is non-increasing over a Set-Up round | `setup_dmin_mono` | PROVED (with subtasks 2586-2590 and sibling SetUpTypeC) | propext, Classical.choice, Quot.sound |
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

open MobilityMatters.Assemble.GraphRobots

/-- The node of a robot is occupied. -/
theorem mono_cfgOf_pos {n k : ℕ} [NeZero n] (c : Fin k → ZMod n) (i : Fin k) :
    0 < cfgOf c (c i).val := by
  unfold cfgOf ringCount
  rw [ZMod.natCast_zmod_val]
  exact Finset.card_pos.mpr ⟨i, by simp⟩

/-- Two robots at forward distance `d` (`0 < d < n`) in a tower-free placement: the interdistance
is at most `d`. -/
theorem dmin_le_of_pair (n k : ℕ) (hk : 2 ≤ k) (_hkn : k < n) (c : Fin k → ZMod n)
    (hfree : ∀ x < n, cfgOf c x ≤ 1) (i₁ i₂ : Fin k) (d : ℕ) (hd0 : 0 < d) (hdn : d < n)
    (h : c i₂ = c i₁ + (d : ZMod n)) : dmin n (cfgOf c) ≤ d := by
  have hn : 0 < n := by omega
  have : NeZero n := ⟨by omega⟩
  have hkk : kk n (cfgOf c) = k := kk_cfgOf n k hn c hfree
  have hK0 : 0 < kk n (cfgOf c) := by omega
  set x := (c i₁).val with hx
  have hxn : x < n := ZMod.val_lt _
  have hxocc : x ∈ occ n (cfgOf c) := (mem_occ n _ x).mpr ⟨hxn, mono_cfgOf_pos c i₁⟩
  obtain ⟨m, hm, hmx⟩ := List.getElem_of_mem hxocc
  have hmk : m < kk n (cfgOf c) := hm
  have hpj : pj n (cfgOf c) m = x := by
    rw [pj_eq n _ hK0 m]
    simp only [Nat.mod_eq_of_lt hmk]
    exact hmx
  by_contra hlt
  have hg := dmin_le_gap n (cfgOf c) hK0 m
  have he := between_empty n (cfgOf c) m d hd0 (by omega)
  have hfw : fw n (pj n (cfgOf c) m) d = (c i₂).val := by
    rw [hpj, h, fw, hx]
    have : (c i₁ + (d : ZMod n)) = (((c i₁).val + d : ℕ) : ZMod n) := by
      push_cast; rw [ZMod.natCast_zmod_val]
    rw [this, ZMod.val_natCast]
  rw [hfw] at he
  have := mono_cfgOf_pos c i₂
  omega

theorem setup_dmin_mono (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (c c' : Fin k → ZMod n) (hfree : ∀ x < n, cfgOf c x ≤ 1) (hnot : ¬ IsFinal n (cfgOf c))
    (hstep : Step (program k) n c c') (hfree' : ∀ x < n, cfgOf c' x ≤ 1) :
    dmin n (cfgOf c') ≤ dmin n (cfgOf c) := by
  have hn : 0 < n := by omega
  have hkk := kk_cfgOf n k hn c hfree
  have hdn : dmin n (cfgOf c) < n :=
    lt_of_le_of_lt (dmin_le_gap n _ (by omega) 0) (Nat.mod_lt _ hn)
  have key : (∃ (i₁ i₂ : Fin k) (d : ℕ), 0 < d ∧ d ≤ dmin n (cfgOf c) ∧
      c' i₂ = c' i₁ + (d : ZMod n)) → dmin n (cfgOf c') ≤ dmin n (cfgOf c) := by
    rintro ⟨i₁, i₂, d, h0, hd, h⟩
    exact le_trans (dmin_le_of_pair n k (by omega) hkn c' hfree' i₁ i₂ d h0 (by omega) h) hd
  cases hK : kind n (cfgOf c) with
  | A => exact key (setup_pair_A n k hk hkn hc c c' hfree hK hstep hfree')
  | B1 =>
    by_cases hL : ((robots n (cfgOf c)).filter (leader n (cfgOf c))).length = 1
    · exact key (setup_pair_B1_one n k hk hkn hc c c' hfree hK hL hstep hfree')
    · by_cases h2 : bsize n (cfgOf c) 0 = 2
      · exact key (setup_pair_B1_pairs n k hk hkn hc c c' hfree hK hL h2 hstep hfree')
      · exact key (setup_pair_B1_sym n k hk hkn hc c c' hfree hK hL h2 hstep hfree')
  | B2 => exact key (setup_pair_B2 n k hk hkn hc c c' hfree hK hstep hfree')
  | C =>
    by_cases hne : c' = c
    · subst hne; exact le_refl _
    · exact (setup_typeC_lowers n k hk hkn hc c c' hfree hnot hK hstep hne hfree').le
  | D => exact absurd ⟨hfree, hK⟩ hnot

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams
