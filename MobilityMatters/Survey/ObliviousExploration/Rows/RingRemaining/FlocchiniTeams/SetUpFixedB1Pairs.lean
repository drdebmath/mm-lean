module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpFixedData
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpMonoB1Pairs
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpStep
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpFixedB1PairsMoves

@[expose] public section

/-!
# Fixed-interdistance progress of symmetric type B1 with size-two blocks

Subtask of hub task 2422, [Flocchini2013Ring] Lemmas 3.1–3.5, pp. 10–13, in atomic rounds.

Proof of `fixed_setup_B1_pairs` with `s = 2`. Every block has size 2, so the second clause of
`FixedSetupTransfer` is vacuous. A mover is a player (`moveOf_spec`); in branch 2 of `playersB1`
it is a robot `j` of `Q` stepping outward (`fixed_b1_pairs_mem`). Any two players share a view
(`b1m_view`), so three movers are impossible (`b1m_three`), and a second mover `j1` is the mirror of
the first (`fixed_b1_pairs_mirror`: equal views give the reflection exchanging them, which is the
unique axis, `b1p_axis`), hence at least three blocks away on each side. The post-round
alternative is `fixed_b1_pairs_moves` (subtask #2924).

| Source item | Lean | Status |
|---|---|---|
| Fixed-interdistance progress of symmetric type B1 with size-two blocks | `fixed_setup_B1_pairs` | PROVED from `fixed_b1_pairs_moves` |
| Branch-2 players are robots of `Q` stepping outward | `fixed_b1_pairs_mem` | PROVED |
| Two robots with equal views are mirror images | `fixed_b1_pairs_mirror` | PROVED |
| The post-round alternative | `fixed_b1_pairs_moves` (SetUpFixedB1PairsMoves.lean, #2924) | PROVED |
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

open MobilityMatters.Assemble.GraphRobots

/-- Two distinct robots with equal views are mirror images of each other. -/
theorem fixed_b1_pairs_mirror (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (c : Fin k → ZMod n) (hfree : ∀ x < n, cfgOf c x ≤ 1)
    (j0 j1 : ℕ) (hj0 : j0 < kk n (cfgOf c)) (hj1 : j1 < kk n (cfgOf c)) (hne : j0 ≠ j1)
    (hv : viewAt n (cfgOf c) (pj n (cfgOf c) j0) = viewAt n (cfgOf c) (pj n (cfgOf c) j1)) :
    mirror n (cfgOf c) j0 = j1 := by
  have : NeZero n := ⟨by omega⟩
  have hn : 0 < n := by omega
  have hsum : ∑ y : ZMod n, ringCount c y = k := by
    have h := Finset.card_eq_sum_card_fiberwise (f := c) (s := Finset.univ) (t := Finset.univ)
      (fun j _ => Finset.mem_univ (c j))
    rw [Finset.card_univ, Fintype.card_fin] at h
    exact h.symm
  have h1 : ∀ y : ZMod n, ringCount c y ≤ 1 := by
    intro y
    have := hfree y.val (ZMod.val_lt y)
    unfold cfgOf at this
    rwa [ZMod.natCast_zmod_val] at this
  set g := cfgOf c with hg
  have hK0 : 0 < kk n g := by omega
  set p := pj n g j0 with hp
  set q := pj n g j1 with hq
  have hpn : p < n := (pj_occupied n g hK0 j0).1
  have hqn : q < n := (pj_occupied n g hK0 j1).1
  have hpq : p ≠ q := fun h => hne (b1p_pj_inj n g hK0 j0 j1 hj0 hj1 h)
  have hgc : ∀ x, g x = ringCount c x := fun _ => rfl
  have two := b1m_two n k hc (ringCount c) hsum g hgc h1
  have href : ∀ y, ringCount c ((((p + q) % n : ℕ) : ZMod n) - y) = ringCount c y := by
    rw [ZMod.natCast_mod, Nat.cast_add]
    rcases b1p_viewAt_cases n g p with hp' | hp' <;> rcases b1p_viewAt_cases n g q with hq' | hq' <;>
      rw [hp', hq'] at hv
    · exact (two p q hpn hqn hpq (Or.inl hv)).elim
    · intro y
      have := b1p_seqFB (ringCount c) g hgc h1 p q hv (y - p)
      rw [show (p : ZMod n) + (y - p) = y by abel,
        show (q : ZMod n) - (y - p) = p + q - y by abel] at this
      exact this.symm
    · intro y
      have := b1p_seqFB (ringCount c) g hgc h1 q p hv.symm (y - q)
      rw [show (q : ZMod n) + (y - q) = y by abel,
        show (p : ZMod n) - (y - q) = p + q - y by abel] at this
      exact this.symm
    · exact (two p q hpn hqn hpq (Or.inr hv)).elim
  have hax := b1p_axis n k hc (ringCount c) hsum g hgc _ (Nat.mod_lt _ hn) href
  have hbw : bw n (axis n g) p = q := by
    have hlt : bw n (axis n g) p < n := by unfold bw; exact Nat.mod_lt _ hn
    apply b1p_natCast_inj hlt hqn
    rw [b1p_bw_cast n _ _ hn, hax, ZMod.natCast_mod, Nat.cast_add]
    ring
  unfold mirror
  rw [← hp, hbw, hq, pj_eq n g hK0 j1]
  have hnd : (occ n g).Nodup := (occ_pairwise n g).imp (fun h => Nat.ne_of_lt h)
  exact (List.Nodup.idxOf_getElem hnd _ _).trans (Nat.mod_eq_of_lt hj1)

/-- Branch 2 of `playersB1`: a player is a robot of `Q` stepping outward. -/
theorem fixed_b1_pairs_mem (n : ℕ) (g : ℕ → ℕ)
    (hL : ((robots n g).filter (leader n g)).length ≠ 1) (h2 : bsize n g 0 = 2)
    (x y : ℕ) (hm : (x, y) ∈ playersB1 n g) :
    ∃ j < kk n g, x = pj n g j ∧ y = outward n g j ∧
      firstOf n g (mirror n g j) ≠ firstOf n g j ∧
      3 ≤ blocksBetween n g j (mirror n g j) ∧ 3 ≤ blocksBetween n g (mirror n g j) j := by
  unfold playersB1 at hm
  simp only [hL, h2, ↓reduceIte] at hm
  obtain ⟨a, ha, hea⟩ := List.mem_map.mp hm
  simp only [Prod.mk.injEq] at hea
  rw [List.mem_filter] at ha
  have hq := List.mem_filter.mp ha.1
  simp only [robots, List.mem_range, Bool.and_eq_true, bne_iff_ne, ne_eq,
    decide_eq_true_eq] at hq
  exact ⟨a, hq.1, hea.1.symm, hea.2.symm, hq.2.1.1, hq.2.1.2, hq.2.2⟩

theorem fixed_setup_B1_pairs (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (c c' : Fin k → ZMod n) (hr : FixedSetupRound n k c c') (hne : c' ≠ c)
    (hB : kind n (cfgOf c) = .B1)
    (hL : ((robots n (cfgOf c)).filter (leader n (cfgOf c))).length ≠ 1)
    (h2 : bsize n (cfgOf c) 0 = 2) :
    ∃ s, FixedSetupTransfer s c c' := by
  have : NeZero n := ⟨by omega⟩
  have hfree := hr.free
  have hsum : ∑ y : ZMod n, ringCount c y = k := by
    have h := Finset.card_eq_sum_card_fiberwise (f := c) (s := Finset.univ) (t := Finset.univ)
      (fun j _ => Finset.mem_univ (c j))
    rw [Finset.card_univ, Fintype.card_fin] at h
    exact h.symm
  have h1 : ∀ y : ZMod n, ringCount c y ≤ 1 := by
    intro y
    have := hfree y.val (ZMod.val_lt y)
    unfold cfgOf at this
    rwa [ZMod.natCast_zmod_val] at this
  set g := cfgOf c with hg
  have hinj := injective_of_free c hfree
  -- all blocks have size 2
  have hall : ∀ j < kk n g, bsize n g j = bsize n g 0 := by
    intro j hj
    have hK' := hB
    unfold kind at hK'
    split_ifs at hK' with h1 h2 h3
    have := List.all_eq_true.mp h3 j (by simpa [robots] using hj)
    simpa using this
  have hsize : ∀ i, fixedBlockSize c i = 2 := by
    intro i
    unfold fixedBlockSize
    rw [← h2]
    apply hall
    have hm : (c i).val ∈ occ n g := by
      rw [mem_occ]
      refine ⟨ZMod.val_lt _, ?_⟩
      rw [hg, cfgOf_val]
      unfold ringCount
      exact Finset.card_pos.mpr ⟨i, by simp⟩
    exact List.idxOf_lt_length_of_mem hm
  -- a robot that moves is a player
  have hpl : ∀ i, c' i ≠ c i → ((c i).val, (c' i).val) ∈ playersB1 n g := by
    intro i hne
    rcases hr.step i with h | ⟨b, h⟩
    · exact absurd h hne
    · rw [h] at hne ⊢
      have hp := (moveOf_spec n k hk hkn hc c
        (fun x hx => le_trans (hfree x hx) (by omega)) i b).2 hne
      unfold PlaysAt at hp
      split at hp
      · unfold setupPlayers at hp
        rwa [hB] at hp
      · exact absurd hfree ‹_›
  obtain ⟨i0, hi0⟩ := Function.ne_iff.mp hne
  obtain ⟨j0, hj0, hx0, hy0, hQ1, hQ2, hQ3⟩ := fixed_b1_pairs_mem n g hL h2 _ _ (hpl i0 hi0)
  have hrest : ∀ i, i ≠ i0 → c' i = c i ∨
      ∃ j1 < kk n g, (c i).val = pj n g j1 ∧ (c' i).val = outward n g j1 ∧
        firstOf n g j1 ≠ firstOf n g j0 ∧
        3 ≤ blocksBetween n g j0 j1 ∧ 3 ≤ blocksBetween n g j1 j0 := by
    intro i hii
    by_cases hm : c' i = c i
    · exact Or.inl hm
    right
    obtain ⟨j1, hj1, hx1, hy1, -, -, -⟩ := fixed_b1_pairs_mem n g hL h2 _ _ (hpl i hm)
    have hv := b1m_view n g hL h2 _ _ _ _ (hpl i0 hi0) (hpl i hm)
    rw [hx0, hx1] at hv
    have hj : j0 ≠ j1 := by
      rintro rfl
      exact hii (hinj (ZMod.val_injective n (hx1.trans hx0.symm)))
    have hmir := fixed_b1_pairs_mirror n k hk hkn hc c hfree j0 j1 hj0 hj1 hj hv
    rw [hmir] at hQ1 hQ2 hQ3
    exact ⟨j1, hj1, hx1, hy1, hQ1, hQ2, hQ3⟩
  have hone : ∀ i i', i ≠ i0 → i' ≠ i0 → c' i ≠ c i → c' i' ≠ c i' → i = i' := by
    intro i i' hi hi' hm hm'
    by_contra hii'
    have v1 := b1m_view n g hL h2 _ _ _ _ (hpl i0 hi0) (hpl i hm)
    have v2 := b1m_view n g hL h2 _ _ _ _ (hpl i0 hi0) (hpl i' hm')
    have dist : ∀ a b : Fin k, a ≠ b → (c a).val ≠ (c b).val :=
      fun a b hab h => hab (hinj (ZMod.val_injective n h))
    exact b1m_three n k hc (ringCount c) hsum g (fun _ => rfl) h1 _ _ _
      (ZMod.val_lt _) (ZMod.val_lt _) (ZMod.val_lt _) (dist _ _ (Ne.symm hi))
      (dist _ _ (Ne.symm hi')) (dist _ _ hii') v1 v2
  have hfin := fixed_b1_pairs_moves n k hk hkn hc c c' hr hB h2 j0 hj0 i0 hx0 hy0 hrest hone
  refine ⟨2, by omega, fun i hi => by rw [hsize i] at hi; omega, ?_⟩
  rcases hfin with ⟨i, hi⟩ | h
  · exact Or.inl ⟨i, (hsize i).le, hi⟩
  · exact Or.inr h

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams
