module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpFixedData
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpFixedB1OneForward

@[expose] public section

/-!
# Type B1, blocks of size ≥ 3: a border robot that steps forward toward an unchanged block joins it or is isolated next to it

Subtask of hub task 2772 (FlocchiniTeams/SetUpFixedB1Sym.lean), [Flocchini2013Ring] Lemmas 3.1–3.5,
pp. 10–13, in atomic rounds.

| Source item | Lean | Status |
|---|---|---|
| Type B1, blocks of size ≥ 3: a border robot that steps forward toward an unchanged block joins it or is isolated next to it | `fixed_b1_sym_forward` | PROVED |

Proof. Every mover is a branch-3 player of `playersB1` (`b1_mem_playersB1`): a border robot `j`
stepping to `outward j`, i.e. one node forward or backward. Robot `i0 = j0` has `link j0 = false`, so
it steps forward and `link (j0 - 1)` holds. All blocks have size `s = bsize 0` (`b1s_kind`) and
`s ≠ 2`, so `s ≥ 3` and `link (j0 - 2)` holds too: robot `j0 - 1` is interior and stays. The robots
`j0 + 1, …, j0 + s` stay (`hT`). Any robot of `c'` either stayed or moved by one node from a robot of
`c`; since nodes strictly inside a gap are empty in `c`, no robot of `c'` lies strictly inside the
links of the next block `T`, between `i0` and `T`, or between robot `j0 - 1` and `i0`. Hence `T`
keeps its links (`fo_chain`), the gap from `i0` to `T` is `gap j0 - 1`, and the gap behind `i0` is
`dmin + 1`. If `gap j0 - 1 = dmin` (unchanged by `hr.sameDistance`), `i0` links to `T`, so its block
has more than `s` robots. Otherwise `i0` is isolated, the type of `c'` is A, and `T` (size ≥ `s`)
is an eligible target (`fxb2_target_fwd`). A single block is excluded as in
`fixed_b1_one_forward`.

`#print axioms fixed_b1_sym_forward`: `propext`, `Classical.choice`, `Quot.sound` only.
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

open MobilityMatters.Assemble.GraphRobots

/-- Type B1, blocks of size ≥ 3: a border robot that steps forward toward an unchanged block joins it or is isolated next to it. -/
theorem fixed_b1_sym_forward (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (c c' : Fin k → ZMod n) (hr : FixedSetupRound n k c c') (hB : kind n (cfgOf c) = .B1)
    (hL : ((robots n (cfgOf c)).filter (leader n (cfgOf c))).length ≠ 1)
    (h2 : bsize n (cfgOf c) 0 ≠ 2)
    (hmov : ∀ i, c' i ≠ c i → ((c i).val, (c' i).val) ∈ playersB1 n (cfgOf c))
    (j0 : ℕ) (hj0 : j0 < kk n (cfgOf c)) (i0 : Fin k)
    (hi0 : (c i0).val = pj n (cfgOf c) j0) (hm0 : c' i0 ≠ c i0)
    (hf : link n (cfgOf c) j0 = false)
    (hT : ∀ t, 1 ≤ t → t ≤ bsize n (cfgOf c) 0 → ∀ i,
      (c i).val = pj n (cfgOf c) (j0 + t) → c' i = c i) :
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
  have hmv : (c' i0).val = fw n (pj n g j0) 1 := by
    rw [h1b]; simp [outward, hf]
  have hb : link n g (j0 + kk n g - 1) = true := by
    cases h : link n g (j0 + kk n g - 1)
    · rw [hf, h] at h1c; exact absurd rfl h1c
    · rfl
  have hstep0 : c' i0 = c i0 + 1 := by
    rw [← ZMod.natCast_zmod_val (c' i0), hmv, cast_fw, ← hi0, hcv]
    simp
  -- type B1: all blocks have size `s`
  have hall := b1s_kind n g hB
  set s := bsize n g 0 with hs
  have hbr : ∃ j, link n g j = false := ⟨j0, hf⟩
  have hb0 : bwdRun n g (j0 + 1) = 0 := by
    rw [b2_bwdRun_eq]; apply b2tw_zero
    show link n g (j0 + 1 + kk n g - 1 - 0) = false
    rw [show j0 + 1 + kk n g - 1 - 0 = j0 + kk n g by omega, b2_link_add n g j0 _ rfl]
    exact hf
  have hsT : bsize n g (j0 + 1) = s := by
    rw [b2_bsize_congr n g (j0 + 1) ((j0 + 1) % kk n g) (Nat.mod_mod _ _).symm]
    exact hall _ (Nat.mod_lt _ hK0)
  have hfr : fwdRun n g (j0 + 1) + 1 = s := by
    have h := hsT; unfold bsize at h; omega
  have hf0 : fwdRun n g j0 = 0 := by
    rw [b2_fwdRun_eq]; apply b2tw_zero
    show link n g (j0 + 0) = false
    simpa using hf
  have hs3 : 3 ≤ s := by
    have h1 : 0 < bwdRun n g j0 := by
      rw [b2_bwdRun_eq]; apply b2tw_pos _ _ hK0
      show link n g (j0 + kk n g - 1 - 0) = true
      simpa using hb
    have h3 := hall j0 hj0
    unfold bsize at h3; omega
  have hbr2 : link n g (j0 + kk n g - 1 - 1) = true := by
    have h3 := hall j0 hj0
    unfold bsize at h3
    have hbw : 1 < bwdRun n g j0 := by omega
    rw [b2_bwdRun_eq] at hbw
    exact fxb2_tw_prefix (kk n g) (fun t => link n g (j0 + kk n g - 1 - t)) 1 hbw
  have hlT : ∀ v < s - 1, link n g (j0 + 1 + v) = true := fun v hv =>
    fxb2_tw_prefix (kk n g) (fun t => link n g (j0 + 1 + t)) v
      (by show v < fwdRun n g (j0 + 1); omega)
  -- the inner neighbour `j0 - 1` is interior and stays
  have hprev : ∀ i, (c i).val = pj n g (j0 + kk n g - 1) → c' i = c i := by
    intro i hi
    by_contra hne
    obtain ⟨j, -, e1, -, e3⟩ := hmover i hne
    have hm := b2_pj_inj n g hK0 _ _ (e1.symm.trans hi)
    apply e3
    have hm2 : (j + kk n g - 1) % kk n g = (j0 + kk n g - 1 - 1 + kk n g) % kk n g := by
      have := Nat.ModEq.add_right (kk n g - 1) hm
      rw [show j + kk n g - 1 = j + (kk n g - 1) by omega,
        show j0 + kk n g - 1 - 1 + kk n g = j0 + kk n g - 1 + (kk n g - 1) by omega]
      exact this
    rw [exc_link_congr n g _ _ hm, hb, exc_link_congr n g _ _ hm2, b2_link_add n g _ _ rfl, hbr2]
  -- the robots of the next block stay
  have hTst : ∀ u, u < s → ∀ i, (c i).val = pj n g (j0 + 1 + u) → c' i = c i :=
    fun u hu i hi => hT (1 + u) (by omega) (by omega) i (by rw [hi, Nat.add_assoc])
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
  -- at least two blocks
  have hsK : s < kk n g := by
    have hlt := sRB_sum_lt n g hK0 hbr (j0 + 1)
    rcases Nat.lt_or_ge s (kk n g) with h | h
    · exact h
    exfalso
    have honly : ∀ m, link n g m = false → m % kk n g = j0 % kk n g := by
      intro m hm
      obtain ⟨t, ht, htm⟩ := b2_cover (kk n g) hK0 (j0 + 1) m
      rcases Nat.lt_or_ge t (kk n g - 1) with h1 | h1
      · have h3 := hlT t (by omega)
        rw [exc_link_congr n g _ _ htm, hm] at h3
        exact absurd h3 (by decide)
      · rw [← htm, show j0 + 1 + t = j0 + kk n g by omega, Nat.add_mod_right]
    have hlast : ∀ j, lastOf n g j = j0 % kk n g := by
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
  -- the geometry around robot `j0`
  have hx0 : pj n g j0 < n ∧ 0 < g (pj n g j0) := pj_occupied n g hK0 j0
  have hG : gap n g j0 ≠ dmin n g := by simpa [link] using hf
  have hGge := dmin_le_gap n g hK0 j0
  have hGn : gap n g j0 < n := by unfold gap; exact Nat.mod_lt _ hn
  have hgp : gap n g (j0 + kk n g - 1) = dmin n g := by simpa [link] using hb
  have hy1 : fw n (pj n g j0) (gap n g j0) = pj n g (j0 + 1) := b2_fw_gap n g hK0 j0
  have hpx : fw n (pj n g (j0 + kk n g - 1)) (dmin n g) = pj n g j0 := by
    rw [← hgp, b2_fw_gap n g hK0]
    exact exc_pj_congr n g _ _ (by
      rw [show j0 + kk n g - 1 + 1 = j0 + kk n g by omega, Nat.add_mod_right])
  -- the block `T` stays linked
  have hTocc : ∀ u ≤ s - 1, 0 < g' (pj n g (j0 + 1 + u)) := by
    intro u hu
    obtain ⟨i, hi⟩ := hval _ (pj_occupied n g hK0 _).1 (pj_occupied n g hK0 _).2
    have h7 := hpos' i
    rw [hTst u (by omega) i hi, hi] at h7
    exact h7
  have hTemp : ∀ v < s - 1, ∀ t, 0 < t → t < dmin n g →
      g' (fw n (pj n g (j0 + 1 + v)) t) = 0 := by
    intro v hv t ht0 ht
    have hgv : gap n g (j0 + 1 + v) = dmin n g := by simpa [link] using hlT v hv
    by_contra hne
    obtain ⟨i, hi, hcase⟩ := hland (fw n (pj n g (j0 + 1 + v)) t) (Nat.mod_lt _ hn)
      (Nat.pos_of_ne_zero hne)
    rw [cast_fw] at hi
    rcases hcase with h | ⟨hm, h | h⟩
    · exact hgapE (j0 + 1 + v) t i ht0 (by omega) (by rw [← h, hi])
    · rcases Nat.lt_or_ge 1 t with ht1 | ht1
      · exact hgapE (j0 + 1 + v) (t - 1) i (by omega) (by omega) (by
          push_cast [Nat.cast_sub (show 1 ≤ t by omega)]; linear_combination hi - h)
      · obtain rfl : t = 1 := by omega
        have hci : c i = ((pj n g (j0 + 1 + v) : ℕ) : ZMod n) := by
          push_cast at hi; linear_combination hi - h
        exact hm (hTst v (by omega) i (hidxE _ i hci))
    · rcases Nat.lt_or_ge (t + 1) (dmin n g) with ht2 | ht2
      · exact hgapE (j0 + 1 + v) (t + 1) i (by omega) (by omega) (by push_cast; linear_combination hi - h)
      · have hci : c i = ((pj n g (j0 + 1 + v + 1) : ℕ) : ZMod n) := by
          rw [← b2_fw_gap n g hK0, cast_fw, hgv, show dmin n g = t + 1 by omega]
          push_cast; linear_combination hi - h
        exact hm (hTst (v + 1) (by omega) i (by rw [hidxE _ i hci, Nat.add_assoc (j0 + 1) v 1]))
  have hch := fo_chain n g g' hK0 hk2' hd hdpos (j0 + 1) (s - 1) hlT hTocc hTemp
  have hy1occ : 0 < g' (pj n g (j0 + 1)) := by simpa using hTocc 0 (Nat.zero_le _)
  have hy1n := (pj_occupied n g hK0 (j0 + 1)).1
  -- the gap in front of `i0`
  have hx'n : (c' i0).val < n := ZMod.val_lt _
  have hx'occ : 0 < g' (c' i0).val := hpos' i0
  have hzz : ∀ t, fw n (c' i0).val t = fw n (pj n g j0) (1 + t) := fun t => by
    rw [hmv, fxb2_fw_fw]
  obtain ⟨hgz, hpz⟩ := fxb2_succ n g' hk2' (c' i0).val (gap n g j0 - 1) hx'n hx'occ (by omega)
    (fun t ht0 ht => by
      by_contra hne
      obtain ⟨i, hi, hcase⟩ := hland (fw n (c' i0).val t) (Nat.mod_lt _ hn)
        (Nat.pos_of_ne_zero hne)
      rw [hzz, cast_fw] at hi
      rcases hcase with h | ⟨hm, h | h⟩
      · exact hgapE j0 (1 + t) i (by omega) (by omega) (by rw [← h, hi])
      · exact hgapE j0 t i ht0 (by omega) (by push_cast at hi ⊢; linear_combination hi - h)
      · rcases Nat.lt_or_ge (t + 2) (gap n g j0) with ht2 | ht2
        · exact hgapE j0 (t + 2) i (by omega) (by omega)
            (by push_cast at hi ⊢; linear_combination hi - h)
        · have hci : c i = ((pj n g (j0 + 1) : ℕ) : ZMod n) := by
            rw [← b2_fw_gap n g hK0, cast_fw, show gap n g j0 = t + 2 by omega]
            push_cast at hi ⊢; linear_combination hi - h
          exact hm (hTst 0 (by omega) i (hidxE _ i hci)))
    (by rw [hzz, show 1 + (gap n g j0 - 1) = gap n g j0 by omega, hy1]; exact hy1occ)
  have hidx := fxb2_pj_idx n g' _ hy1n hy1occ
  have hidx' := fxb2_pj_idx n g' _ hx'n hx'occ
  have hmy : ((occ n g').idxOf (c' i0).val + 1) % kk n g' =
      ((occ n g').idxOf (pj n g (j0 + 1))) % kk n g' :=
    b2_pj_inj n g' hK' _ _ (by
      rw [hpz, hzz, show 1 + (gap n g j0 - 1) = gap n g j0 by omega, hidx.1, hy1])
  have hTl : ∀ u < s - 1, link n g' ((occ n g').idxOf (c' i0).val + 1 + u) = true := by
    intro u hu
    rw [exc_link_congr n g' _ ((occ n g').idxOf (pj n g (j0 + 1)) + u)
      (Nat.ModEq.add_right u hmy)]
    exact (hch u hu.le).2 hu
  have hsK' : s ≤ kk n g' := by omega
  rcases Nat.lt_or_ge (dmin n g + 1) (gap n g j0) with hGd | hGd
  · -- `i0` is isolated: type A with `T` as a target
    right
    have hfwd : dmin n g' < gap n g' ((occ n g').idxOf (c' i0).val) := by rw [hgz, hd]; omega
    have hpxc : ((pj n g j0 : ℕ) : ZMod n) =
        ((pj n g (j0 + kk n g - 1) : ℕ) : ZMod n) + (dmin n g : ZMod n) := by
      rw [← hpx, cast_fw]
    have hbwd : dmin n g' < gap n g' ((occ n g').idxOf (c' i0).val + kk n g' - 1) := by
      rw [hd]
      apply fxb2_gap_gt_bwd n g' hk2' _ _ hx'n hx'occ
      intro t ht0 htd w hw hwe
      rw [ZMod.natCast_zmod_val, hstep0, ← hcv i0, hi0] at hwe
      by_contra hne
      obtain ⟨i, hi, hcase⟩ := hland w hw (Nat.pos_of_ne_zero hne)
      rcases hcase with h | ⟨hm, h | h⟩
      · rcases Nat.lt_or_ge 1 t with ht1 | ht1
        · exact hgapE (j0 + kk n g - 1) (dmin n g + 1 - t) i (by omega) (by rw [hgp]; omega)
            (by
              push_cast [Nat.cast_sub (show t ≤ dmin n g + 1 by omega)]
              linear_combination -h + hi + hwe + hpxc)
        · obtain rfl : t = 1 := by omega
          have hci : c i = ((pj n g j0 : ℕ) : ZMod n) := by
            push_cast at hwe; linear_combination -h + hi + hwe
          have hii : i = i0 := hinj (ZMod.val_injective n ((hidxE _ i hci).trans hi0.symm))
          subst hii
          exact hm0 h
      · rcases Nat.lt_or_ge t (dmin n g) with ht1 | ht1
        · exact hgapE (j0 + kk n g - 1) (dmin n g - t) i (by omega) (by rw [hgp]; omega)
            (by
              push_cast [Nat.cast_sub (show t ≤ dmin n g by omega)]
              linear_combination -h + hi + hwe + hpxc)
        · obtain rfl : t = dmin n g := by omega
          have hci : c i = ((pj n g (j0 + kk n g - 1) : ℕ) : ZMod n) := by
            linear_combination -h + hi + hwe + hpxc
          exact hm (hprev i (hidxE _ i hci))
      · rcases Nat.lt_or_ge 2 t with ht3 | ht3
        · exact hgapE (j0 + kk n g - 1) (dmin n g + 2 - t) i (by omega) (by rw [hgp]; omega)
            (by
              push_cast [Nat.cast_sub (show t ≤ dmin n g + 2 by omega)]
              linear_combination -h + hi + hwe + hpxc)
        · rcases Nat.lt_or_ge t 2 with ht2 | ht2
          · obtain rfl : t = 1 := by omega
            exact hgapE j0 1 i (by omega) (by omega)
              (by push_cast at hwe ⊢; linear_combination -h + hi + hwe)
          · obtain rfl : t = 2 := by omega
            have hci : c i = ((pj n g j0 : ℕ) : ZMod n) := by
              push_cast at hwe; linear_combination -h + hi + hwe
            have hii : i = i0 := hinj (ZMod.val_injective n ((hidxE _ i hci).trans hi0.symm))
            subst hii
            have h22 : ((2 : ℕ) : ZMod n) = 0 := by
              push_cast; linear_combination h - hstep0
            rw [ZMod.natCast_eq_zero_iff] at h22
            have := Nat.le_of_dvd (by norm_num) h22
            omega
    have hiso' := fxb2_iso n g' _ (fxb2_link_false n g' _ hfwd) (fxb2_link_false n g' _ hbwd)
    refine ⟨fxb2_kind_A n g' _ hidx'.2 hiso', ?_⟩
    have hbs : s ≤ bsize n g' ((occ n g').idxOf (c' i0).val + 1) := by
      have hr1 : s - 1 ≤ fwdRun n g' ((occ n g').idxOf (c' i0).val + 1) := by
        rw [b2_fwdRun_eq]
        exact fxb2_tw_ge _ _ _ (by omega) (fun t ht => hTl t ht)
      unfold bsize; omega
    have ht := fxb2_target_fwd n g' _ hidx'.2 hiso' (fxb2_not_iso n g' _ (by omega))
    omega
  · -- `i0` joins `T`
    left
    have hgd : gap n g j0 - 1 = dmin n g := by omega
    have hrun : s ≤ fwdRun n g' ((occ n g').idxOf (c' i0).val) := by
      rw [b2_fwdRun_eq]
      apply fxb2_tw_ge _ _ _ hsK'
      intro t ht
      rcases t with _ | t
      · simp [link, hgz, hd, hgd]
      · show link n g' ((occ n g').idxOf (c' i0).val + (t + 1)) = true
        rw [show (occ n g').idxOf (c' i0).val + (t + 1) =
          (occ n g').idxOf (c' i0).val + 1 + t by omega]
        exact hTl t (by omega)
    show s < bsize n g' ((occ n g').idxOf (c' i0).val)
    unfold bsize; omega

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams
