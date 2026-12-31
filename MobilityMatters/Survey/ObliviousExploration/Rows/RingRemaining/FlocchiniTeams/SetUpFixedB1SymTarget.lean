module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpFixedData
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpMonoB1Sym
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpFixedB1SymDirFw
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpFixedB1SymDirBw
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpFixedB1SymNoFacing
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpFixedB1SymChaseFw
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpFixedB1SymChaseBw

@[expose] public section

/-!
# Type B1, several leaders, blocks of size ≠ 2: in a fixed-interdistance round some mover faces an unchanged block (or the round already shows progress)

Subtask of hub task 2772 (FlocchiniTeams/SetUpFixedB1Sym.lean), [Flocchini2013Ring] Lemmas 3.1–3.5,
pp. 10–13, in atomic rounds.

Every mover is a robot of `C` (branch 3 of `playersB1`) with the least mirror distance. Take one,
`j0`. If `link j0 = false` it is the last robot of its block and its target block is `j0+1 .. j0+s`;
only the two border robots of that block can be players (`b1y_pattern`, `s ≥ 3`). The first,
`j0+1`, would face `j0` (`b1t_no_facing`, with the directions `b1t_dir_fw`, `b1t_dir_bw`); the last,
`j0+s`, would make `j0+1` a player as well (`b1t_chase_fw`), which faces `j0` again. The case
`link (j0-1) = false` is the mirror image (`b1t_chase_bw`).

| Source item | Lean | Status |
|---|---|---|
| Type B1, several leaders, blocks of size ≠ 2: in a fixed-interdistance round some mover faces an unchanged block | `fixed_b1_sym_target` | PROVED (with the sorry-free lemmas of subtasks 3060–3064) |
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

open MobilityMatters.Assemble.GraphRobots

/-- Type B1, several leaders, blocks of size ≠ 2: in a fixed-interdistance round some mover faces an unchanged block (or the round already shows progress). -/
theorem fixed_b1_sym_target (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (c c' : Fin k → ZMod n) (hr : FixedSetupRound n k c c') (hne : c' ≠ c)
    (hB : kind n (cfgOf c) = .B1)
    (hL : ((robots n (cfgOf c)).filter (leader n (cfgOf c))).length ≠ 1)
    (h2 : bsize n (cfgOf c) 0 ≠ 2)
    (hmov : ∀ i, c' i ≠ c i → ((c i).val, (c' i).val) ∈ playersB1 n (cfgOf c)) :
    (∃ i, bsize n (cfgOf c) 0 < fixedBlockSize c' i) ∨
      (kind n (cfgOf c') = .A ∧ bsize n (cfgOf c) 0 ≤ fixedATargetSize n (cfgOf c')) ∨
      ∃ j0 < kk n (cfgOf c), ∃ i0 : Fin k, (c i0).val = pj n (cfgOf c) j0 ∧ c' i0 ≠ c i0 ∧
        ((link n (cfgOf c) j0 = false ∧ ∀ t, 1 ≤ t → t ≤ bsize n (cfgOf c) 0 → ∀ i,
            (c i).val = pj n (cfgOf c) (j0 + t) → c' i = c i) ∨
          (link n (cfgOf c) (j0 + kk n (cfgOf c) - 1) = false ∧
            ∀ t, 1 ≤ t → t ≤ bsize n (cfgOf c) 0 → ∀ i,
              (c i).val = pj n (cfgOf c) (j0 + kk n (cfgOf c) - t) → c' i = c i)) := by
  have hn : 0 < n := by omega
  have : NeZero n := ⟨by omega⟩
  have hfree := hr.free
  have hK : kk n (cfgOf c) = k := kk_cfgOf n k hn c hfree
  have hK0 : 0 < kk n (cfgOf c) := by omega
  have hbs := b1s_kind n (cfgOf c) hB
  set g := cfgOf c with hg
  set K := kk n g with hKdef
  set S := bsize n g 0 with hSdef
  have hlc : ∀ a b, a % K = b % K → link n g a = link n g b :=
    fun a b h => b1s_link_congr n g a b h
  -- no robot is isolated
  have hiso : ∀ u, link n g (u + K - 1) = false → link n g u = true := by
    have hiso0 : ∀ i < K, isolated n g i = false := by
      intro i hi
      have hB' := hB
      unfold kind at hB'
      split_ifs at hB' with c1 c2 c3
      cases h : isolated n g i
      · rfl
      · exact absurd (List.any_eq_true.mpr ⟨i, by simpa [robots] using hi, h⟩) c1
    intro u hu
    have h := hiso0 (u % K) (Nat.mod_lt _ hK0)
    have e1 : link n g (u % K) = link n g u := hlc _ _ (Nat.mod_mod _ _)
    have e2 : link n g (u % K + K - 1) = link n g (u + K - 1) := hlc _ _ (b1s_mod_pred _ _ hK0)
    unfold isolated at h
    rw [e1, e2, hu] at h
    simpa using h
  -- every mover is a robot of `C` with the least mirror distance
  have hP : ∀ i, c' i ≠ c i → ∃ a < K, pj n g a = (c i).val ∧ b1sC n g a = true ∧
      ∀ i' < K, b1sC n g i' = true → b1sDist n g a ≤ b1sDist n g i' := by
    intro i hi
    obtain ⟨a, ha, hpa, hCa, hDa⟩ := sb_mem n g hL h2 _ _ (hmov i hi)
    refine ⟨a, ha, hpa, hCa, fun i' hi' hC' => ?_⟩
    rw [hDa]
    exact foldr_min_le n _ _ (List.mem_map.mpr ⟨i', List.mem_filter.mpr
      ⟨List.mem_range.mpr hi', hC'⟩, rfl⟩)
  -- a robot whose index is no such robot stays
  have hstay : ∀ x, (b1sC n g (x % K) = true →
      (∀ i' < K, b1sC n g i' = true → b1sDist n g (x % K) ≤ b1sDist n g i') → False) →
      ∀ i, (c i).val = pj n g x → c' i = c i := by
    intro x hx i hi
    by_contra hm
    obtain ⟨a, ha, hpa, hCa, hmina⟩ := hP i hm
    have hax : a = x % K := b1s_pj_inj n g hK0 a _ ha (Nat.mod_lt _ hK0)
      (by rw [hpa, hi]; exact b1s_pj_congr n g _ _ (Nat.mod_mod _ _).symm)
    subst hax
    exact hx hCa hmina
  have hbord : ∀ x, b1sC n g x = true → link n g x ≠ link n g (x + K - 1) := by
    intro x h
    simp only [b1sC, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    exact h.1.1.1
  -- a mover
  obtain ⟨i0, hi0⟩ : ∃ i, c' i ≠ c i := by
    by_contra h
    exact hne (funext fun i => by by_contra hi; exact h ⟨i, hi⟩)
  obtain ⟨j0, hj0, hpj0, hC0, hmin0⟩ := hP i0 hi0
  cases hl0 : link n g j0 with
  | false =>
    obtain ⟨hs2, -, hpat⟩ := b1y_pattern n g hK0 S j0 hl0 hiso hbs
    have hs3 : 3 ≤ S := by omega
    have hface : ∀ j1, (j0 + 1) % K = j1 → b1sC n g j1 = true →
        (∀ i' < K, b1sC n g i' = true → b1sDist n g j1 ≤ b1sDist n g i') → False := by
      intro j1 hj1 hC1 hmin1
      have hl1 : link n g (j1 + K - 1) = false := by
        refine (hlc _ j0 ?_).trans hl0
        rw [← hj1, b1s_mod_pred _ _ hK0, show j0 + 1 + K - 1 = j0 + K by omega, Nat.add_mod_right]
      exact b1t_no_facing n k hk hkn hc c hfree hB hL h2 j0 j1 hj0 hj1 hl0 hC0 hmin0 hC1 hmin1
        (b1t_dir_fw n k hk hkn hc c hfree hB hL h2 j0 hj0 hl0 hC0 hmin0)
        (b1t_dir_bw n k hk hkn hc c hfree hB hL h2 j1 (by rw [← hj1]; exact Nat.mod_lt _ hK0)
          hl1 hC1 hmin1)
    refine Or.inr (Or.inr ⟨j0, hj0, i0, hpj0.symm, hi0, Or.inl ⟨hl0, ?_⟩⟩)
    intro t ht1 hts
    apply hstay (j0 + t)
    intro hCx hminx
    have hb := hbord _ hCx
    rw [hlc _ (j0 + t) (Nat.mod_mod _ _), hlc _ (j0 + t + K - 1) (b1s_mod_pred _ _ hK0)] at hb
    have e1 : link n g (j0 + t) = false ↔ t % S = 0 := by
      have := hpat (t - 1)
      rwa [show j0 + 1 + (t - 1) = j0 + t by omega, show t - 1 + 1 = t by omega] at this
    rcases (by omega : t = 1 ∨ t = S ∨ (2 ≤ t ∧ t < S)) with rfl | rfl | ⟨h2t, hts'⟩
    · exact hface _ rfl hCx hminx
    · have hlS : link n g ((j0 + S) % K) = false :=
        (hlc _ (j0 + S) (Nat.mod_mod _ _)).trans (e1.mpr (Nat.mod_self _))
      obtain ⟨hC1, hmin1⟩ := b1t_chase_fw n k hk hkn hc c hfree hB hL h2 j0 ((j0 + S) % K) hj0
        rfl hl0 hC0 hmin0 hCx hminx
        (b1t_dir_fw n k hk hkn hc c hfree hB hL h2 j0 hj0 hl0 hC0 hmin0)
        (b1t_dir_fw n k hk hkn hc c hfree hB hL h2 _ (Nat.mod_lt _ hK0) hlS hCx hminx)
      exact hface _ rfl hC1 hmin1
    · have ha : link n g (j0 + t) = true := by
        cases h : link n g (j0 + t)
        · exact absurd (e1.mp h) (by rw [Nat.mod_eq_of_lt hts']; omega)
        · rfl
      have hb' : link n g (j0 + t + K - 1) = true := by
        have := hpat (t - 2)
        rw [hlc (j0 + t + K - 1) (j0 + 1 + (t - 2))
          (by rw [show j0 + t + K - 1 = j0 + 1 + (t - 2) + K by omega, Nat.add_mod_right])]
        cases h : link n g (j0 + 1 + (t - 2))
        · exact absurd (this.mp h)
            (by rw [show t - 2 + 1 = t - 1 by omega, Nat.mod_eq_of_lt (by omega)]; omega)
        · rfl
      rw [ha, hb'] at hb
      exact hb rfl
  | true =>
    have hl' : link n g (j0 + K - 1) = false := by
      have := hbord _ hC0
      rw [hl0] at this
      cases h : link n g (j0 + K - 1)
      · rfl
      · rw [h] at this; exact absurd rfl this
    obtain ⟨hs2, hsK, hpat⟩ := b1y_pattern n g hK0 S (j0 + K - 1) hl' hiso hbs
    have hs3 : 3 ≤ S := by omega
    obtain ⟨q, hq⟩ := hsK
    obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by
      rcases Nat.eq_zero_or_pos q with h0 | h0
      · rw [h0, mul_zero] at hq; omega
      · omega⟩
    have hKq : K = S * q' + S := hq.trans (by ring)
    have hface : ∀ jb, (j0 + K - 1) % K = jb → b1sC n g jb = true →
        (∀ i' < K, b1sC n g i' = true → b1sDist n g jb ≤ b1sDist n g i') → False := by
      intro jb hjb hCb hminb
      have hlb : link n g jb = false := by
        rw [← hjb]; exact (hlc _ (j0 + K - 1) (Nat.mod_mod _ _)).trans hl'
      have hjb1 : (jb + 1) % K = j0 := by
        rw [← hjb, Nat.mod_add_mod, show j0 + K - 1 + 1 = j0 + K by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt hj0]
      exact b1t_no_facing n k hk hkn hc c hfree hB hL h2 jb j0
        (by rw [← hjb]; exact Nat.mod_lt _ hK0) hjb1 hlb hCb hminb hC0 hmin0
        (b1t_dir_fw n k hk hkn hc c hfree hB hL h2 jb (by rw [← hjb]; exact Nat.mod_lt _ hK0)
          hlb hCb hminb)
        (b1t_dir_bw n k hk hkn hc c hfree hB hL h2 j0 hj0 hl' hC0 hmin0)
    refine Or.inr (Or.inr ⟨j0, hj0, i0, hpj0.symm, hi0, Or.inr ⟨hl', ?_⟩⟩)
    intro t ht1 hts
    apply hstay (j0 + K - t)
    intro hCx hminx
    have hb := hbord _ hCx
    rw [hlc _ (j0 + K - t) (Nat.mod_mod _ _),
      hlc _ (j0 + K - t + K - 1) (b1s_mod_pred _ _ hK0)] at hb
    have e1 : link n g (j0 + K - t) = false ↔ (S - t + 1) % S = 0 := by
      have := hpat (K - t)
      rwa [hlc (j0 + K - 1 + 1 + (K - t)) (j0 + K - t)
          (by rw [show j0 + K - 1 + 1 + (K - t) = j0 + K - t + K by omega, Nat.add_mod_right]),
        show K - t + 1 = (S - t + 1) + S * q' by omega, Nat.add_mul_mod_self_left] at this
    have e2 : link n g (j0 + K - t + K - 1) = false ↔ (S - t) % S = 0 := by
      have := hpat (2 * K - t - 1)
      have h2q : S * (2 * q' + 1) = 2 * (S * q') + S := by ring
      rwa [hlc (j0 + K - 1 + 1 + (2 * K - t - 1)) (j0 + K - t + K - 1)
          (by rw [show j0 + K - 1 + 1 + (2 * K - t - 1) = j0 + K - t + K - 1 + K by omega,
            Nat.add_mod_right]),
        show 2 * K - t - 1 + 1 = (S - t) + S * (2 * q' + 1) by omega,
        Nat.add_mul_mod_self_left] at this
    rcases (by omega : t = 1 ∨ t = S ∨ (2 ≤ t ∧ t < S)) with rfl | rfl | ⟨h2t, hts'⟩
    · exact hface _ rfl hCx hminx
    · have hlS : link n g ((j0 + K - S) % K + K - 1) = false :=
        (hlc _ (j0 + K - S + K - 1) (b1s_mod_pred _ _ hK0)).trans
          (e2.mpr (by rw [Nat.sub_self, Nat.zero_mod]))
      obtain ⟨hC1, hmin1⟩ := b1t_chase_bw n k hk hkn hc c hfree hB hL h2 j0 ((j0 + K - S) % K)
        hj0 rfl hl' hC0 hmin0 hCx hminx
        (b1t_dir_bw n k hk hkn hc c hfree hB hL h2 j0 hj0 hl' hC0 hmin0)
        (b1t_dir_bw n k hk hkn hc c hfree hB hL h2 _ (Nat.mod_lt _ hK0) hlS hCx hminx)
      exact hface _ rfl hC1 hmin1
    · have ha : link n g (j0 + K - t) = true := by
        cases h : link n g (j0 + K - t)
        · exact absurd (e1.mp h) (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
        · rfl
      have hb' : link n g (j0 + K - t + K - 1) = true := by
        cases h : link n g (j0 + K - t + K - 1)
        · exact absurd (e2.mp h) (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
        · rfl
      rw [ha, hb'] at hb
      exact hb rfl

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams
