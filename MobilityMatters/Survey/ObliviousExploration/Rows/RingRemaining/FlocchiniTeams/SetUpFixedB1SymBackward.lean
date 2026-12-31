module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpFixedData
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpFixedB1OneBackward

@[expose] public section

/-!
# Type B1, blocks of size ≥ 3: a border robot that steps backward toward an unchanged block joins it or is isolated next to it

Subtask of hub task 2772 (FlocchiniTeams/SetUpFixedB1Sym.lean), [Flocchini2013Ring] Lemmas 3.1–3.5,
pp. 10–13, in atomic rounds.

| Source item | Lean | Status |
|---|---|---|
| Type B1, blocks of size ≥ 3: a border robot that steps backward toward an unchanged block joins it or is isolated next to it | `fixed_b1_sym_backward` | PROVED |

Proof (the mirror image of `fixed_b1_sym_forward`, with the geometry of `fixed_b1_one_backward`).
Every mover is a branch-3 player of `playersB1` (`b1_mem_playersB1`): a border robot `j` stepping
to `outward j`, one node forward or backward. Robot `i0 = j0` has `link (j0 - 1) = false`, so
`link j0` holds and it steps backward. All blocks have size `s = bsize 0` (`b1s_kind`) and `s ≠ 2`,
so `s ≥ 3` and `link (j0 + 1)` holds too: robot `j0 + 1` is interior and stays. The robots
`j0 - 1, …, j0 - s` of the previous block `T` stay (`hT`). Any robot of `c'` either stayed or moved
by one node from a robot of `c`, and nodes strictly inside a gap are empty in `c`; hence `T` keeps
its links (`fob_chain`), the gap from the last robot of `T` to `i0` is `gap (j0 - 1) - 1`, and the
gap in front of `i0` is `dmin + 1`. If `gap (j0 - 1) - 1 = dmin` (unchanged by
`hr.sameDistance`), `i0` links to `T`, so its block has more than `s` robots. Otherwise `i0` is
isolated, the type of `c'` is A, and `T` (size ≥ `s`) is an eligible target (`fxb2_target_bwd`).
A single block is excluded as in `fixed_b1_one_backward`.

`#print axioms fixed_b1_sym_backward`: `propext`, `Classical.choice`, `Quot.sound` only.
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

open MobilityMatters.Assemble.GraphRobots

/-- Type B1, blocks of size ≥ 3: a border robot that steps backward toward an unchanged block joins it or is isolated next to it. -/
theorem fixed_b1_sym_backward (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (c c' : Fin k → ZMod n) (hr : FixedSetupRound n k c c') (hB : kind n (cfgOf c) = .B1)
    (hL : ((robots n (cfgOf c)).filter (leader n (cfgOf c))).length ≠ 1)
    (h2 : bsize n (cfgOf c) 0 ≠ 2)
    (hmov : ∀ i, c' i ≠ c i → ((c i).val, (c' i).val) ∈ playersB1 n (cfgOf c))
    (j0 : ℕ) (hj0 : j0 < kk n (cfgOf c)) (i0 : Fin k)
    (hi0 : (c i0).val = pj n (cfgOf c) j0) (hm0 : c' i0 ≠ c i0)
    (hb : link n (cfgOf c) (j0 + kk n (cfgOf c) - 1) = false)
    (hT : ∀ t, 1 ≤ t → t ≤ bsize n (cfgOf c) 0 → ∀ i,
      (c i).val = pj n (cfgOf c) (j0 + kk n (cfgOf c) - t) → c' i = c i) :
    bsize n (cfgOf c) 0 < fixedBlockSize c' i0 ∨
      (kind n (cfgOf c') = .A ∧ bsize n (cfgOf c) 0 ≤ fixedATargetSize n (cfgOf c')) := by
  have _ : Nat.Coprime n k := hc
  have hn : 0 < n := by omega
  have : NeZero n := ⟨by omega⟩
  have hinj := injective_of_free c hr.free
  have hpos : ∀ i, 0 < cfgOf c (c i).val := fun i => by
    unfold cfgOf ringCount; rw [ZMod.natCast_zmod_val]; exact Finset.card_pos.mpr ⟨i, by simp⟩
  have hpos' : ∀ i, 0 < cfgOf c' (c' i).val := fun i => by
    unfold cfgOf ringCount; rw [ZMod.natCast_zmod_val]; exact Finset.card_pos.mpr ⟨i, by simp⟩
  have hval : ∀ y, y < n → 0 < cfgOf c y → ∃ i, (c i).val = y := fun y hy h => by
    obtain ⟨i, hi⟩ := b2m_exists_robot n k c y h
    exact ⟨i, by rw [hi, ZMod.val_natCast, Nat.mod_eq_of_lt hy]⟩
  have hcv : ∀ i, (((c i).val : ℕ) : ZMod n) = c i := fun i => ZMod.natCast_zmod_val _
  have hd := hr.sameDistance
  have hkk : kk n (cfgOf c) = k := kk_cfgOf n k hn c hr.free
  have hkk' : kk n (cfgOf c') = k := kk_cfgOf n k hn c' hr.freeNext
  set g := cfgOf c with hg
  set g' := cfgOf c' with hg'
  have hK0 : 0 < kk n g := by omega
  have hk2' : 2 ≤ kk n g' := by omega
  have hK' : 0 < kk n g' := by omega
  have hdpos := b2_dmin_pos n g hn (by omega)
  -- the movers: border robots stepping to `outward`
  have hmover : ∀ i, c' i ≠ c i → ∃ j < kk n g, (c i).val = pj n g j ∧
      (c' i).val = outward n g j ∧ link n g j ≠ link n g (j + kk n g - 1) := by
    intro i hi
    obtain ⟨j, hj, e1, e2, -, e4⟩ := b1_mem_playersB1 n g _ _ (hmov i hi)
    exact ⟨j, hj, e1, e2, e4 hL h2⟩
  have hstepZ : ∀ i, c' i ≠ c i → c' i = c i + 1 ∨ c' i = c i - 1 := by
    intro i hi
    obtain ⟨j, -, e1, e2, -⟩ := hmover i hi
    unfold outward at e2
    split_ifs at e2
    · right
      rw [← ZMod.natCast_zmod_val (c' i), e2, cast_bw n _ _ hn, ← e1, hcv]
      simp
    · left
      rw [← ZMod.natCast_zmod_val (c' i), e2, cast_fw, ← e1, hcv]
      simp
  -- the move of `i0`
  obtain ⟨j1, hj1, h1a, h1b, h1c⟩ := hmover i0 hm0
  have hj1e : j1 = j0 := by
    have := b2_pj_inj n g hK0 j1 j0 (h1a.symm.trans hi0)
    rwa [Nat.mod_eq_of_lt hj1, Nat.mod_eq_of_lt hj0] at this
  rw [hj1e] at h1b h1c
  have hf : link n g j0 = true := by
    cases h : link n g j0
    · rw [hb, h] at h1c; exact absurd rfl h1c
    · rfl
  have hmv : (c' i0).val = bw n (pj n g j0) 1 := by
    rw [h1b]; simp [outward, hf]
  have hstep0 : c' i0 = c i0 - 1 := by
    rw [← ZMod.natCast_zmod_val (c' i0), hmv, cast_bw n _ _ hn, ← hi0, hcv]
    simp
  -- type B1: all blocks have size `s`
  have hall := b1s_kind n g hB
  set s := bsize n g 0 with hs
  have hbr : ∃ j, link n g j = false := ⟨_, hb⟩
  have hf0 : fwdRun n g (j0 + kk n g - 1) = 0 := by
    rw [b2_fwdRun_eq]; apply b2tw_zero
    show link n g (j0 + kk n g - 1 + 0) = false
    simpa using hb
  have hsT : bsize n g (j0 + kk n g - 1) = s := by
    rw [b2_bsize_congr n g (j0 + kk n g - 1) ((j0 + kk n g - 1) % kk n g)
      (Nat.mod_mod _ _).symm]
    exact hall _ (Nat.mod_lt _ hK0)
  have hbrun : bwdRun n g (j0 + kk n g - 1) + 1 = s := by
    have h := hsT; unfold bsize at h; omega
  have hb0 : bwdRun n g j0 = 0 := by
    rw [b2_bwdRun_eq]; apply b2tw_zero
    show link n g (j0 + kk n g - 1 - 0) = false
    simpa using hb
  have hfr0 : fwdRun n g j0 + 1 = s := by
    have h3 := hall j0 hj0
    unfold bsize at h3; omega
  have hs3 : 3 ≤ s := by
    have h1 : 0 < fwdRun n g j0 := by
      rw [b2_fwdRun_eq]; apply b2tw_pos _ _ hK0
      show link n g (j0 + 0) = true
      simpa using hf
    omega
  have hfw2 : link n g (j0 + 1) = true := by
    have hfr : 1 < fwdRun n g j0 := by omega
    rw [b2_fwdRun_eq] at hfr
    exact fxb2_tw_prefix (kk n g) (fun t => link n g (j0 + t)) 1 hfr
  obtain ⟨-, hl2, -⟩ := sRB_bwd_spec n g (j0 + kk n g - 1)
  -- at least two blocks
  have hsK : s < kk n g := by
    rcases Nat.lt_or_ge s (kk n g) with h | h
    · exact h
    exfalso
    have honly : ∀ m, link n g m = false → m % kk n g = (j0 + kk n g - 1) % kk n g := by
      intro m hm
      obtain ⟨t, ht, htm⟩ := b2_cover_bwd (kk n g) hK0 (j0 + kk n g - 1) m
      rcases Nat.lt_or_ge t (kk n g - 1) with h1 | h1
      · have h3 := hl2 t (by omega)
        rw [b2_link_congr n g _ _ htm, hm] at h3
        exact absurd h3 (by decide)
      · rw [← htm, show j0 + kk n g - 1 + kk n g - 1 - t = j0 + kk n g - 1 by omega]
    have hlast : ∀ j, lastOf n g j = (j0 + kk n g - 1) % kk n g := by
      intro j
      obtain ⟨-, -, h3⟩ := sRB_fwd_spec n g j
      have h4 := sRB_sum_lt n g hK0 hbr j
      exact honly _ (h3 (by omega))
    obtain ⟨x, hx, hxmax⟩ := b1s_exists_max (rview n g) (robots n g) (by
      intro h0
      have h5 := congrArg List.length h0
      simp [robots] at h5
      omega)
    have hxl : x < kk n g := by simpa [robots] using hx
    have hlead : leader n g x = true := by
      unfold leader
      exact List.all_eq_true.mpr (fun y hy => hxmax y hy)
    have hiso := b1o_not_iso n g hB x hxl
    have hnl : (robots n g).any (fun j => !leading n g j) = true := by
      cases h6 : (robots n g).any (fun j => !leading n g j)
      · exfalso
        have e1 : (robots n g).any (isolated n g) = false := by
          rw [List.any_eq_false]
          intro j hj
          rw [b1o_not_iso n g hB j (by simpa [robots] using hj)]
          simp
        have hB' := hB
        unfold kind at hB'
        simp only [e1, h6, Bool.false_eq_true, ↓reduceIte] at hB'
        split_ifs at hB'
      · rfl
    obtain ⟨j, -, hjl⟩ := List.any_eq_true.mp hnl
    have hjlead : leading n g j = true := by
      unfold leading
      apply List.any_eq_true.mpr
      refine ⟨x, List.mem_range.mpr hxl, ?_⟩
      have hfx : firstOf n g x = firstOf n g j :=
        (sRefl_same_block n g hK0 hbr x j).mpr (by rw [hlast, hlast])
      simp [hfx, hiso, hlead]
    rw [hjlead] at hjl
    exact absurd hjl (by decide)
  -- the block `T` before `B`: robots `a, …, a + s - 1 = j0 - 1`, all staying
  obtain ⟨a, ha⟩ : ∃ a, a = j0 + kk n g - s := ⟨_, rfl⟩
  have hlT : ∀ v < s - 1, link n g (a + v) = true := by
    intro v hv
    have h := hl2 (s - 2 - v) (by omega)
    rwa [b2_link_add n g (a + v) _ (by omega)] at h
  have hTst : ∀ u < s, ∀ i, (c i).val = pj n g (a + u) → c' i = c i := fun u hu i hi =>
    hT (s - u) (by omega) (by omega) i
      (by rw [hi, show a + u = j0 + kk n g - (s - u) by omega])
  have hprev : ∀ i, (c i).val = pj n g (j0 + kk n g - 1) → c' i = c i := fun i hi =>
    hTst (s - 1) (by omega) i (by rw [hi, show a + (s - 1) = j0 + kk n g - 1 by omega])
  -- the inner neighbour `j0 + 1` is interior and stays
  have hnext : ∀ i, (c i).val = pj n g (j0 + 1) → c' i = c i := by
    intro i hi
    by_contra hne
    obtain ⟨j, -, e1, -, e3⟩ := hmover i hne
    have hm := b2_pj_inj n g hK0 _ _ (e1.symm.trans hi)
    apply e3
    have hm2 : (j + kk n g - 1) % kk n g = j0 % kk n g := fxb2_pred_mod _ _ _ hK0 hm
    rw [b2_link_congr n g _ _ hm, hfw2, b2_link_congr n g _ _ hm2, hf]
  -- no robot strictly inside a gap; a robot on a robot's node is that robot
  have hgapE : ∀ a u i, 0 < u → u < gap n g a →
      c i ≠ ((pj n g a : ℕ) : ZMod n) + (u : ZMod n) := by
    intro a u i hu0 hu he
    have h3 : (c i).val = fw n (pj n g a) u :=
      fxb2_node n hn _ _ _ (ZMod.val_lt _) (by rw [hcv]; exact he)
    have h4 := between_empty n g a u hu0 hu
    have h5 := hpos i
    rw [h3] at h5; omega
  have hidxE : ∀ a i, c i = ((pj n g a : ℕ) : ZMod n) → (c i).val = pj n g a := fun a i he =>
    eq_of_cast_eq (ZMod.val_lt _) (pj_occupied n g hK0 a).1 (by rw [hcv]; exact he)
  have hland : ∀ y < n, 0 < g' y → ∃ i, c' i = (y : ZMod n) ∧
      (c' i = c i ∨ (c' i ≠ c i ∧ (c' i = c i + 1 ∨ c' i = c i - 1))) := by
    intro y _ hgy
    obtain ⟨i, hi⟩ := b2m_exists_robot n k c' y hgy
    by_cases hst : c' i = c i
    · exact ⟨i, hi, Or.inl hst⟩
    · exact ⟨i, hi, Or.inr ⟨hst, hstepZ i hst⟩⟩
  -- the geometry around robot `j0`
  have hgj0 : gap n g j0 = dmin n g := by simpa [link] using hf
  have hG : gap n g (j0 + kk n g - 1) ≠ dmin n g := by simpa [link] using hb
  have hGge := dmin_le_gap n g hK0 (j0 + kk n g - 1)
  have hPx : fw n (pj n g (j0 + kk n g - 1)) (gap n g (j0 + kk n g - 1)) = pj n g j0 := by
    rw [b2_fw_gap n g hK0]
    exact fxb2_pj_congr n g _ _ (by
      rw [show j0 + kk n g - 1 + 1 = j0 + kk n g by omega, Nat.add_mod_right])
  have hPxc : ((pj n g j0 : ℕ) : ZMod n) =
      ((pj n g (j0 + kk n g - 1) : ℕ) : ZMod n) + (gap n g (j0 + kk n g - 1) : ZMod n) := by
    rw [← hPx, cast_fw]
  -- the block `T` stays linked
  have hTocc : ∀ u ≤ s - 1, 0 < g' (pj n g (a + u)) := by
    intro u hu
    obtain ⟨i, hi⟩ := hval _ (pj_occupied n g hK0 _).1 (pj_occupied n g hK0 _).2
    have h7 := hpos' i
    rw [hTst u (by omega) i hi, hi] at h7
    exact h7
  have hTemp : ∀ v < s - 1, ∀ t, 0 < t → t < dmin n g →
      g' (fw n (pj n g (a + v)) t) = 0 := by
    intro v hv t ht0 ht
    have hgv : gap n g (a + v) = dmin n g := by simpa [link] using hlT v hv
    by_contra hne
    obtain ⟨i, hi, hcase⟩ := hland (fw n (pj n g (a + v)) t) (Nat.mod_lt _ hn)
      (Nat.pos_of_ne_zero hne)
    rw [cast_fw] at hi
    rcases hcase with h | ⟨hm, h | h⟩
    · exact hgapE (a + v) t i ht0 (by omega) (by rw [← h, hi])
    · rcases Nat.lt_or_ge 1 t with ht1 | ht1
      · exact hgapE (a + v) (t - 1) i (by omega) (by omega) (by
          push_cast [Nat.cast_sub (show 1 ≤ t by omega)]; linear_combination hi - h)
      · obtain rfl : t = 1 := by omega
        have hci : c i = ((pj n g (a + v) : ℕ) : ZMod n) := by
          push_cast at hi; linear_combination hi - h
        exact hm (hTst v (by omega) i (hidxE _ i hci))
    · rcases Nat.lt_or_ge (t + 1) (dmin n g) with ht2 | ht2
      · exact hgapE (a + v) (t + 1) i (by omega) (by omega)
          (by push_cast; linear_combination hi - h)
      · have hci : c i = ((pj n g (a + v + 1) : ℕ) : ZMod n) := by
          rw [← b2_fw_gap n g hK0, cast_fw, hgv, show dmin n g = t + 1 by omega]
          push_cast; linear_combination hi - h
        exact hm (hTst (v + 1) (by omega) i (by rw [hidxE _ i hci, Nat.add_assoc a v 1]))
  have hch := fob_chain n g g' hK0 hk2' hd hdpos a (s - 1) hlT hTocc hTemp
  obtain ⟨A, hA⟩ : ∃ A, A = (occ n g').idxOf (pj n g a) := ⟨_, rfl⟩
  rw [← hA] at hch
  -- the gap from the last robot of `T` to `i0`
  have hPn : pj n g (j0 + kk n g - 1) < n := (pj_occupied n g hK0 _).1
  have hPocc : 0 < g' (pj n g (j0 + kk n g - 1)) := by
    have h := hTocc (s - 1) le_rfl
    rwa [show a + (s - 1) = j0 + kk n g - 1 by omega] at h
  have hzn : (c' i0).val < n := ZMod.val_lt _
  have hzocc : 0 < g' (c' i0).val := hpos' i0
  have hzc : (((c' i0).val : ℕ) : ZMod n) = ((pj n g j0 : ℕ) : ZMod n) - 1 := by
    rw [ZMod.natCast_zmod_val, hstep0, ← hcv i0, hi0]
  have hzP : (c' i0).val =
      fw n (pj n g (j0 + kk n g - 1)) (gap n g (j0 + kk n g - 1) - 1) :=
    fxb2_node n hn _ _ _ hzn (by
      rw [hzc]
      push_cast [Nat.cast_sub (show 1 ≤ gap n g (j0 + kk n g - 1) by omega)]
      linear_combination hPxc)
  obtain ⟨hgz, hpz⟩ := fxb2_succ n g' hk2' (pj n g (j0 + kk n g - 1))
    (gap n g (j0 + kk n g - 1) - 1) hPn hPocc (by omega)
    (fun t ht0 ht => by
      by_contra hne
      obtain ⟨i, hi, hcase⟩ := hland (fw n (pj n g (j0 + kk n g - 1)) t) (Nat.mod_lt _ hn)
        (Nat.pos_of_ne_zero hne)
      rw [cast_fw] at hi
      rcases hcase with h | ⟨hm, h | h⟩
      · exact hgapE (j0 + kk n g - 1) t i ht0 (by omega) (by rw [← h, hi])
      · rcases Nat.lt_or_ge 1 t with ht1 | ht1
        · exact hgapE (j0 + kk n g - 1) (t - 1) i (by omega) (by omega) (by
            push_cast [Nat.cast_sub (show 1 ≤ t by omega)]; linear_combination hi - h)
        · obtain rfl : t = 1 := by omega
          have hci : c i = ((pj n g (j0 + kk n g - 1) : ℕ) : ZMod n) := by
            push_cast at hi; linear_combination hi - h
          exact hm (hprev i (hidxE _ i hci))
      · exact hgapE (j0 + kk n g - 1) (t + 1) i (by omega) (by omega)
          (by push_cast; linear_combination hi - h))
    (by rw [← hzP]; exact hzocc)
  have hidxP := fxb2_pj_idx n g' _ hPn hPocc
  obtain ⟨i', hi'⟩ : ∃ i', i' = (occ n g').idxOf (c' i0).val := ⟨_, rfl⟩
  have hidx' := fxb2_pj_idx n g' _ hzn hzocc
  rw [← hi'] at hidx'
  have hmy : ((occ n g').idxOf (pj n g (j0 + kk n g - 1)) + 1) % kk n g' = i' % kk n g' :=
    b2_pj_inj n g' hK' _ _ (by rw [hpz, hidx'.1, ← hzP])
  have hpred : (i' + kk n g' - 1) % kk n g' =
      ((occ n g').idxOf (pj n g (j0 + kk n g - 1))) % kk n g' :=
    fxb2_pred_mod _ _ _ hK' hmy.symm
  have he1 : pj n g' (A + (s - 1)) = pj n g (j0 + kk n g - 1) := by
    have h := (hch (s - 1) le_rfl).1
    rwa [show a + (s - 1) = j0 + kk n g - 1 by omega] at h
  have he2 : (A + (s - 1)) % kk n g' =
      ((occ n g').idxOf (pj n g (j0 + kk n g - 1))) % kk n g' :=
    b2_pj_inj n g' hK' _ _ (he1.trans hidxP.1.symm)
  have hAs : (A + s) % kk n g' = i' % kk n g' := by
    have e3 := fxb2_succ_mod _ _ _ he2
    rw [show A + (s - 1) + 1 = A + s by omega] at e3
    exact e3.trans hmy
  have hsK' : s ≤ kk n g' := by omega
  have hmod : ∀ t, t ≤ s → (i' + kk n g' - t) % kk n g' = (A + (s - t)) % kk n g' :=
    fun t h1 => fob_mod _ _ _ _ _ h1 (by omega) hAs
  rcases Nat.lt_or_ge (dmin n g + 1) (gap n g (j0 + kk n g - 1)) with hGd | hGd
  · -- `i0` is isolated: type A with `T` as a target
    right
    have hfwd : dmin n g' < gap n g' i' := by
      rw [hd, hi']
      apply fxb2_gap_gt n g' hk2' _ _ hzn hzocc
      intro t ht0 htd
      by_contra hne
      obtain ⟨i, hi, hcase⟩ := hland (fw n (c' i0).val t) (Nat.mod_lt _ hn)
        (Nat.pos_of_ne_zero hne)
      rw [cast_fw, hzc] at hi
      rcases hcase with h | ⟨hm, h | h⟩
      · rcases Nat.lt_or_ge 1 t with ht1 | ht1
        · exact hgapE j0 (t - 1) i (by omega) (by omega) (by
            push_cast [Nat.cast_sub (show 1 ≤ t by omega)]; linear_combination hi - h)
        · obtain rfl : t = 1 := by omega
          have hci : c i = ((pj n g j0 : ℕ) : ZMod n) := by
            push_cast at hi; linear_combination hi - h
          have hii : i = i0 := hinj (ZMod.val_injective n ((hidxE _ i hci).trans hi0.symm))
          subst hii
          exact hm0 h
      · rcases Nat.lt_or_ge 2 t with ht2 | ht2
        · exact hgapE j0 (t - 2) i (by omega) (by omega) (by
            push_cast [Nat.cast_sub (show 2 ≤ t by omega)]; linear_combination hi - h)
        · rcases Nat.lt_or_ge t 2 with ht1 | ht1
          · obtain rfl : t = 1 := by omega
            exact hgapE (j0 + kk n g - 1) (gap n g (j0 + kk n g - 1) - 1) i (by omega)
              (by omega) (by
                push_cast [Nat.cast_sub (show 1 ≤ gap n g (j0 + kk n g - 1) by omega)] at hi ⊢
                linear_combination hi - h + hPxc)
          · obtain rfl : t = 2 := by omega
            have hci : c i = ((pj n g j0 : ℕ) : ZMod n) := by
              push_cast at hi; linear_combination hi - h
            have hii : i = i0 := hinj (ZMod.val_injective n ((hidxE _ i hci).trans hi0.symm))
            subst hii
            have h22 : ((2 : ℕ) : ZMod n) = 0 := by
              push_cast; linear_combination hstep0 - h
            rw [ZMod.natCast_eq_zero_iff] at h22
            have := Nat.le_of_dvd (by norm_num) h22
            omega
      · rcases Nat.lt_or_ge t (dmin n g) with ht1 | ht1
        · exact hgapE j0 t i ht0 (by omega) (by linear_combination hi - h)
        · obtain rfl : t = dmin n g := by omega
          have hci : c i = ((pj n g (j0 + 1) : ℕ) : ZMod n) := by
            rw [← b2_fw_gap n g hK0, cast_fw, hgj0]
            linear_combination hi - h
          exact hm (hnext i (hidxE _ i hci))
    have hlb : link n g' (i' + kk n g' - 1) = false := by
      rw [b2_link_congr n g' _ _ hpred]
      exact fxb2_link_false n g' _ (by rw [hgz, hd]; omega)
    have hiso' := fxb2_iso n g' _ (fxb2_link_false n g' _ hfwd) hlb
    refine ⟨fxb2_kind_A n g' _ hidx'.2 hiso', ?_⟩
    have hbsB : s ≤ bsize n g' (A + (s - 1)) := by
      have hr1 : s - 1 ≤ bwdRun n g' (A + (s - 1)) := by
        rw [b2_bwdRun_eq]
        refine fxb2_tw_ge _ _ _ (by omega) (fun t ht => ?_)
        show link n g' (A + (s - 1) + kk n g' - 1 - t) = true
        rw [b2_link_congr n g' _ (A + (s - 2 - t)) (by
          rw [show A + (s - 1) + kk n g' - 1 - t = A + (s - 2 - t) + kk n g' by omega,
            Nat.add_mod_right])]
        exact (hch (s - 2 - t) (by omega)).2 (by omega)
      unfold bsize; omega
    have hcg : bsize n g' (i' + kk n g' - 1) = bsize n g' (A + (s - 1)) :=
      b2_bsize_congr n g' _ _ (by
        exact hmod 1 (by omega))
    have ht := fxb2_target_bwd n g' _ hidx'.2 hiso' (fxb2_not_iso n g' _ (by omega))
    omega
  · -- `i0` joins `T`
    left
    have hgd : gap n g (j0 + kk n g - 1) - 1 = dmin n g := by omega
    have hrun : s ≤ bwdRun n g' i' := by
      rw [b2_bwdRun_eq]
      apply fxb2_tw_ge _ _ _ hsK'
      intro t ht
      rcases t with _ | t
      · show link n g' (i' + kk n g' - 1 - 0) = true
        rw [b2_link_congr n g' _ ((occ n g').idxOf (pj n g (j0 + kk n g - 1))) (by
          rw [show i' + kk n g' - 1 - 0 = i' + kk n g' - 1 by omega]; exact hpred)]
        simp [link, hgz, hd, hgd]
      · show link n g' (i' + kk n g' - 1 - (t + 1)) = true
        rw [b2_link_congr n g' _ (A + (s - (t + 2))) (by
          rw [show i' + kk n g' - 1 - (t + 1) = i' + kk n g' - (t + 2) by omega]
          exact hmod (t + 2) (by omega))]
        exact (hch _ (by omega)).2 (by omega)
    show s < bsize n g' ((occ n g').idxOf (c' i0).val)
    rw [← hi']
    unfold bsize; omega

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams
