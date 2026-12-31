module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpFixedData
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpMonoB1One
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpStep
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpFixedB1OneForward
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpFixedB1OneBackward
public import MobilityMatters.Survey.ObliviousExploration.Shared.FixedB1oInteriorCommon

@[expose] public section


/-!
# Fixed-interdistance progress of type B1 with one leader

Subtask of hub task 2422, [Flocchini2013Ring] Lemmas 3.1–3.5, pp. 10–13, in atomic rounds.

Proof of `fixed_setup_B1_one`: only the leader plays (`b1_mem_playersB1`, `moveOf_spec`), so exactly one
robot `i0` moves, to `outward` of the leader. All blocks have the common size `s = bsize 0`, so the
second clause is vacuous. The leader is not isolated (`b1o_not_iso`); it is a border robot stepping
away from its block (`fixed_b1_one_forward`/`fixed_b1_one_backward`), since an interior step would
break the interdistance (`fixed_b1o_interior`).

| Source item | Lean | Status |
|---|---|---|
| Fixed-interdistance progress of type B1 with one leader | `fixed_setup_B1_one` | PROVED |
| Backward-linked robot does not step backward | `fixed_b1o_interior` (with `fixed_b1_one_interior`, subtask #3019, an application of `Shared.FixedB1oInteriorCommon`, #6754) | PROVED |
| Two robots at distance `d`: interdistance at most `d` | `fixed_b1o_dmin_le_pair` (as `dmin_le_of_pair`) | PROVED |
| Border robot steps forward: joins or targets a block of size `s` | `fixed_b1_one_forward` (`SetUpFixedB1OneForward`) | PROVED (subtask #3020) |
| Border robot steps backward: joins or targets a block of size `s` | `fixed_b1_one_backward` (`SetUpFixedB1OneBackward`) | PROVED (subtask #3021) |
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

open MobilityMatters.Assemble.GraphRobots

/-- Two robots at forward distance `d` (`0 < d < n`) in a tower-free placement: the interdistance
is at most `d` (the argument of `dmin_le_of_pair` in `SetUpDminMono`, repeated here to keep this
file's import closure within 60). -/
theorem fixed_b1o_dmin_le_pair (n k : ℕ) (hk : 2 ≤ k) (_hkn : k < n) (c : Fin k → ZMod n)
    (hfree : ∀ x < n, cfgOf c x ≤ 1) (i₁ i₂ : Fin k) (d : ℕ) (hd0 : 0 < d) (hdn : d < n)
    (h : c i₂ = c i₁ + (d : ZMod n)) : dmin n (cfgOf c) ≤ d := by
  have hn : 0 < n := by omega
  have : NeZero n := ⟨by omega⟩
  have hpos_of : ∀ i : Fin k, 0 < cfgOf c (c i).val := fun i => by
    unfold cfgOf ringCount
    rw [ZMod.natCast_zmod_val]
    exact Finset.card_pos.mpr ⟨i, by simp⟩
  have hkk : kk n (cfgOf c) = k := kk_cfgOf n k hn c hfree
  have hK0 : 0 < kk n (cfgOf c) := by omega
  set x := (c i₁).val with hx
  have hxn : x < n := ZMod.val_lt _
  have hxocc : x ∈ occ n (cfgOf c) := (mem_occ n _ x).mpr ⟨hxn, hpos_of i₁⟩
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
  have := hpos_of i₂
  omega

/-- A robot linked backward does not step backward (the argument of `fixed_b1_one_interior`,
subtask #3019; both apply the shared `fixed_b1o_interior_common`, #6754). -/
theorem fixed_b1o_interior (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (_hc : Nat.Coprime n k)
    (c c' : Fin k → ZMod n) (hr : FixedSetupRound n k c c')
    (j0 : ℕ) (hj0 : j0 < kk n (cfgOf c)) (i0 : Fin k)
    (hi0 : (c i0).val = pj n (cfgOf c) j0)
    (hmv : (c' i0).val = bw n (pj n (cfgOf c) j0) 1)
    (hstay : ∀ i, i ≠ i0 → c' i = c i)
    (hb : link n (cfgOf c) (j0 + kk n (cfgOf c) - 1) = true) : False := by
  exact fixed_b1o_interior_common n k hk hkn
    (fun c' hf i₁ i₂ d h0 hd h => fixed_b1o_dmin_le_pair n k (by omega) hkn c' hf i₁ i₂ d h0 hd h)
    c c' hr j0 hj0 i0 hi0 hmv hstay hb

theorem fixed_setup_B1_one (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (c c' : Fin k → ZMod n) (hr : FixedSetupRound n k c c') (hne : c' ≠ c)
    (hB : kind n (cfgOf c) = .B1)
    (hL : ((robots n (cfgOf c)).filter (leader n (cfgOf c))).length = 1) :
    ∃ s, FixedSetupTransfer s c c' := by
  have : NeZero n := ⟨by omega⟩
  have hfree := hr.free
  set g := cfgOf c with hg
  have hkk : kk n g = k := kk_cfgOf n k (by omega) c hfree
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
  -- every mover is the leader, stepping outward
  have hmover : ∀ i, c' i ≠ c i → (c i).val = pj n g j0 ∧ (c' i).val = outward n g j0 := by
    intro i hne
    rcases hr.step i with h | ⟨b, h⟩
    · exact absurd h hne
    · rw [h] at hne ⊢
      have hp := (moveOf_spec n k hk hkn hc c
        (fun x hx => le_trans (hfree x hx) (by omega)) i b).2 hne
      unfold PlaysAt at hp
      rw [ite_eq_left hfree] at hp
      unfold setupPlayers at hp
      rw [hB] at hp
      obtain ⟨j, hj, hx, hy, hl1, -⟩ := b1_mem_playersB1 n g _ _ hp
      have := hlead j hj (hl1 hL)
      subst this
      exact ⟨hx, hy⟩
  obtain ⟨i0, hi0⟩ := Function.ne_iff.mp hne
  obtain ⟨hpos, hmv⟩ := hmover i0 hi0
  have hinj := injective_of_free c hfree
  have hstay : ∀ i, i ≠ i0 → c' i = c i := by
    intro i hi
    by_contra h
    exact hi (hinj (ZMod.val_injective n ((hmover i h).1.trans hpos.symm)))
  -- all blocks have the size of block 0
  have hall : ∀ j < kk n g, bsize n g j = bsize n g 0 := by
    intro j hj
    have hK' := hB
    unfold kind at hK'
    split_ifs at hK' with h1 h2 h3
    have := List.all_eq_true.mp h3 j (by simpa [robots] using hj)
    simpa using this
  have hsize : ∀ i, fixedBlockSize c i = bsize n g 0 := by
    intro i
    unfold fixedBlockSize
    apply hall
    have hm : (c i).val ∈ occ n g := by
      rw [mem_occ]
      refine ⟨ZMod.val_lt _, ?_⟩
      rw [hg, cfgOf_val]
      unfold ringCount
      exact Finset.card_pos.mpr ⟨i, by simp⟩
    exact List.idxOf_lt_length_of_mem hm
  refine ⟨bsize n g 0, by unfold bsize; omega, fun i hi => by rw [hsize i] at hi; omega, ?_⟩
  have hfin : bsize n g 0 < fixedBlockSize c' i0 ∨
      (kind n (cfgOf c') = .A ∧ bsize n g 0 ≤ fixedATargetSize n (cfgOf c')) := by
    have hiso := b1o_not_iso n g hB j0 hj0lt
    unfold isolated at hiso
    unfold outward at hmv
    cases hf : link n g j0
    · rw [hf, ite_eq_right (by simp)] at hmv
      have hb : link n g (j0 + kk n g - 1) = true := by
        rw [hf] at hiso; simpa using hiso
      exact fixed_b1_one_forward n k hk hkn hc c c' hr hB j0 hj0lt i0 hpos hmv hstay hf hb
    · rw [hf, ite_eq_left rfl] at hmv
      cases hb : link n g (j0 + kk n g - 1)
      · exact fixed_b1_one_backward n k hk hkn hc c c' hr hB j0 hj0lt i0 hpos hmv hstay hf hb
      · exact (fixed_b1o_interior n k hk hkn hc c c' hr j0 hj0lt i0 hpos hmv hstay hb).elim
  rcases hfin with h | h
  · exact Or.inl ⟨i0, (hsize i0).le, h⟩
  · exact Or.inr h

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams
