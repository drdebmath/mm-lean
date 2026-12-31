module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpFixedData
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpFixedB2
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpMonoB1One
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpB1Sym
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.ReadingSetupReflBlocks
public import MobilityMatters.Survey.ObliviousExploration.Shared.DupFobChain

@[expose] public section

/-!
# Border robot of a B1 configuration steps forward

Subtask of hub task 2770 (`SetUpFixedB1One.lean`), [Flocchini2013Ring] Lemmas 3.1–3.5, pp. 10–13,
in atomic rounds. The last robot of a block steps toward the next block: it joins it, or it becomes isolated with that block as an eligible target.

| Source item | Lean | Status |
|---|---|---|
| Border robot of a B1 configuration steps forward | `fixed_b1_one_forward` | PROVED |
| A chain of linked robots that stay, with empty link interiors, stays linked | `fo_chain` | PROVED |

Proof. All blocks have the common size `s = bsize 0` (`b1s_kind`). The next block `T` starts at
robot `j0 + 1` (its backward link is the broken link `j0`), so its links `j0 + 1, …, j0 + s - 1`
hold, and `s ≥ 2` since `j0` is linked backward. A single block (`s = kk`) is excluded: then every
broken link is `j0`, every robot has the same block, and the leader's block contains every robot,
so every robot is leading, against type B1. Only `i0` moves, from `x = pj j0` to `x + 1`, so the
robots of `T` stay and nothing lands inside their links (`fo_chain`): `T` keeps its links in `c'`.
The gap from `i0` to `T` becomes `gap j0 - 1` (`fxb2_succ`). If it equals `dmin` (unchanged by
`hr.sameDistance`), `i0` is linked to `T`, so its block has size at least `s + 1`. Otherwise `i0`
is isolated (the gap behind it is `dmin + 1`), so the type is A and `T`, of size at least `s`,
is an eligible target (`fxb2_target_fwd`).

`#print axioms fixed_b1_one_forward`: `propext`, `Classical.choice`, `Quot.sound` only.
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

open MobilityMatters.Assemble.GraphRobots

/-- Robots `a, …, a + m` linked in `g`, all occupied in `g'` with empty link interiors, are
consecutive and linked in `g'` when the interdistance is unchanged. -/
theorem fo_chain (n : ℕ) (g g' : ℕ → ℕ) (hK : 0 < kk n g) (hk2' : 2 ≤ kk n g')
    (hd : dmin n g' = dmin n g) (hdpos : 0 < dmin n g) (a m : ℕ)
    (hl : ∀ v < m, link n g (a + v) = true)
    (hocc : ∀ u ≤ m, 0 < g' (pj n g (a + u)))
    (hemp : ∀ v < m, ∀ t, 0 < t → t < dmin n g → g' (fw n (pj n g (a + v)) t) = 0) :
    ∀ u ≤ m, pj n g' ((occ n g').idxOf (pj n g a) + u) = pj n g (a + u) ∧
      (u < m → link n g' ((occ n g').idxOf (pj n g a) + u) = true) :=
  dup_fob_chain n g g' hK hk2' hd hdpos a m hl hocc hemp

/-- [Flocchini2013Ring] Lemmas 3.1–3.5, pp. 10–13: the border robot of a B1 configuration steps
forward. Take `k` robots on a ring of `n` nodes with `17 ≤ k < n` and `n`, `k` coprime, and a
round `c → c'` of the fixed set-up (`FixedSetupRound`) from a configuration of type B1. Let `j0`
be a robot index (in ring order) whose forward link is broken (`link j0 = false`) and whose
backward link holds (`link (j0 + kk - 1) = true`), so it is the last robot of its block. If
the robot `i0` at node `pj j0` moves one node forward and every other robot stays, then
either the block of `i0` in `c'` is longer than the common block size `bsize 0` of `c`
(`i0` joined the next block), or `c'` has type A and its eligible target block has size at
least `bsize 0` (`i0` became isolated with the next block as a target). -/
theorem fixed_b1_one_forward (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (c c' : Fin k → ZMod n) (hr : FixedSetupRound n k c c') (hB : kind n (cfgOf c) = .B1)
    (j0 : ℕ) (hj0 : j0 < kk n (cfgOf c)) (i0 : Fin k)
    (hi0 : (c i0).val = pj n (cfgOf c) j0)
    (hmv : (c' i0).val = fw n (pj n (cfgOf c) j0) 1)
    (hstay : ∀ i, i ≠ i0 → c' i = c i)
    (hf : link n (cfgOf c) j0 = false)
    (hb : link n (cfgOf c) (j0 + kk n (cfgOf c) - 1) = true) :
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
  have hval' : ∀ y, y < n → 0 < cfgOf c' y → ∃ i, (c' i).val = y := fun y hy h => by
    obtain ⟨i, hi⟩ := b2m_exists_robot n k c' y h
    exact ⟨i, by rw [hi, ZMod.val_natCast, Nat.mod_eq_of_lt hy]⟩
  have hd := hr.sameDistance
  have hkk : kk n (cfgOf c) = k := kk_cfgOf n k hn c hr.free
  have hkk' : kk n (cfgOf c') = k := kk_cfgOf n k hn c' hr.freeNext
  set g := cfgOf c with hg
  set g' := cfgOf c' with hg'
  have hK0 : 0 < kk n g := by omega
  have hk2' : 2 ≤ kk n g' := by omega
  have hK' : 0 < kk n g' := by omega
  have hdpos := b2_dmin_pos n g hn (by omega)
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
  have hs2 : 2 ≤ s := by
    have h1 : 0 < bwdRun n g j0 := by
      rw [b2_bwdRun_eq]; apply b2tw_pos _ _ hK0
      show link n g (j0 + kk n g - 1 - 0) = true
      simpa using hb
    have h2 := hall j0 hj0
    unfold bsize at h2; omega
  have hlT : ∀ v < s - 1, link n g (j0 + 1 + v) = true := fun v hv =>
    fxb2_tw_prefix (kk n g) (fun t => link n g (j0 + 1 + t)) v
      (by show v < fwdRun n g (j0 + 1); omega)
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
  set x := pj n g j0 with hx
  have hx0 : x < n ∧ 0 < g x := pj_occupied n g hK0 j0
  have hG : gap n g j0 ≠ dmin n g := by simpa [link] using hf
  have hGge := dmin_le_gap n g hK0 j0
  have hGn : gap n g j0 < n := by unfold gap; exact Nat.mod_lt _ hn
  have hgp : gap n g (j0 + kk n g - 1) = dmin n g := by simpa [link] using hb
  have hy1 : fw n x (gap n g j0) = pj n g (j0 + 1) := b2_fw_gap n g hK0 j0
  have hpx : fw n (pj n g (j0 + kk n g - 1)) (dmin n g) = x := by
    rw [← hgp, b2_fw_gap n g hK0]
    exact exc_pj_congr n g _ _ (by
      rw [show j0 + kk n g - 1 + 1 = j0 + kk n g by omega, Nat.add_mod_right])
  have hne_idx : ∀ t, 0 < t → t < kk n g → pj n g (j0 + t) ≠ x := by
    intro t ht0 ht h
    exact b2_mod_add_ne _ hK0 j0 t ht0 ht (b2_pj_inj n g hK0 _ _ h)
  have hland : ∀ y < n, 0 < g' y → y = (c' i0).val ∨ (0 < g y ∧ y ≠ x) := by
    intro y hy hgy
    obtain ⟨i, hi⟩ := hval' y hy hgy
    by_cases hii : i = i0
    · left; rw [← hi, hii]
    · right
      rw [hstay i hii] at hi
      refine ⟨by rw [← hi]; exact hpos i, fun hyx => hii (hinj (ZMod.val_injective n ?_))⟩
      rw [hi, hyx, hi0]
  have hkeep : ∀ y < n, 0 < g y → y ≠ x → 0 < g' y := by
    intro y hy hgy hyx
    obtain ⟨i, hi⟩ := hval y hy hgy
    have hii : i ≠ i0 := by rintro rfl; exact hyx (hi.symm.trans hi0)
    have h7 := hpos' i
    rw [hstay i hii, hi] at h7
    exact h7
  have hfw_inj : ∀ a b, a < n → b < n → fw n x a = fw n x b → a = b := by
    intro a b ha hb h
    have h2 := congrArg (fun z : ℕ => (z : ZMod n)) h
    simp only [cast_fw] at h2
    exact eq_of_cast_eq ha hb (add_left_cancel h2)
  have hE0 : g' x = 0 := by
    by_contra hne
    rcases hland x hx0.1 (Nat.pos_of_ne_zero hne) with h | h
    · have h8 := hfw_inj 0 1 hn (by omega) (by
        rw [← hmv, ← h]
        show (x + 0) % n = x
        rw [Nat.add_zero, Nat.mod_eq_of_lt hx0.1])
      omega
    · exact h.2 rfl
  have hnode1 : ∀ j u, 0 < u → u < gap n g j → fw n (pj n g j) u = fw n x 1 → pj n g j = x := by
    intro j u hu0 hug he
    have hxj := pj_occupied n g hK0 j
    have he' := congrArg (fun z : ℕ => (z : ZMod n)) he
    simp only [cast_fw, Nat.cast_one] at he'
    rcases Nat.lt_or_ge 1 u with hu1 | hu1
    · exfalso
      have e : x = fw n (pj n g j) (u - 1) := fxb2_node n hn _ _ _ hx0.1 (by
        push_cast [Nat.cast_sub (show 1 ≤ u by omega)]; linear_combination -he')
      have h9 := between_empty n g j (u - 1) (by omega) (by omega)
      rw [← e] at h9; omega
    · have hu : u = 1 := by omega
      subst hu
      exact eq_of_cast_eq hxj.1 hx0.1 (by push_cast at he'; linear_combination he')
  -- the block `T` stays linked
  have hTocc : ∀ u ≤ s - 1, 0 < g' (pj n g (j0 + 1 + u)) := by
    intro u hu
    have hp := pj_occupied n g hK0 (j0 + 1 + u)
    refine hkeep _ hp.1 hp.2 ?_
    rw [show j0 + 1 + u = j0 + (1 + u) by omega]
    exact hne_idx _ (by omega) (by omega)
  have hTemp : ∀ v < s - 1, ∀ t, 0 < t → t < dmin n g →
      g' (fw n (pj n g (j0 + 1 + v)) t) = 0 := by
    intro v hv t ht0 ht
    have hgv : gap n g (j0 + 1 + v) = dmin n g := by simpa [link] using hlT v hv
    by_contra hne
    rcases hland (fw n (pj n g (j0 + 1 + v)) t) (Nat.mod_lt _ hn) (Nat.pos_of_ne_zero hne)
      with h | h
    · rw [hmv] at h
      have h10 := hnode1 _ t ht0 (by omega) h
      rw [show j0 + 1 + v = j0 + (1 + v) by omega] at h10
      exact hne_idx _ (by omega) (by omega) h10
    · have h11 := between_empty n g (j0 + 1 + v) t ht0 (by omega)
      omega
  have hch := fo_chain n g g' hK0 hk2' hd hdpos (j0 + 1) (s - 1) hlT hTocc hTemp
  have hy1occ : 0 < g' (pj n g (j0 + 1)) := by simpa using hTocc 0 (Nat.zero_le _)
  have hy1n := (pj_occupied n g hK0 (j0 + 1)).1
  -- the gap in front of `i0`
  have hx'n : (c' i0).val < n := ZMod.val_lt _
  have hx'occ : 0 < g' (c' i0).val := hpos' i0
  have hzz : ∀ t, fw n (c' i0).val t = fw n x (1 + t) := fun t => by rw [hmv, fxb2_fw_fw]
  have hdn : dmin n g < n := lt_of_le_of_lt hGge hGn
  obtain ⟨hgz, hpz⟩ := fxb2_succ n g' hk2' (c' i0).val (gap n g j0 - 1) hx'n hx'occ (by omega)
    (fun t ht0 ht => by
      rw [hzz]
      by_contra hne
      rcases hland (fw n x (1 + t)) (Nat.mod_lt _ hn) (Nat.pos_of_ne_zero hne) with h | h
      · rw [hmv] at h
        have h12 := hfw_inj _ _ (by omega) (by omega) h
        omega
      · have h13 : g (fw n x (1 + t)) = 0 := between_empty n g j0 (1 + t) (by omega) (by omega)
        omega)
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
    have hpxc : (x : ZMod n) = (pj n g (j0 + kk n g - 1) : ZMod n) + (dmin n g : ZMod n) := by
      rw [← hpx, cast_fw]
    have hzc : (((c' i0).val : ℕ) : ZMod n) = (x : ZMod n) + 1 := by
      rw [hmv, cast_fw, Nat.cast_one]
    have hbwd : dmin n g' < gap n g' ((occ n g').idxOf (c' i0).val + kk n g' - 1) := by
      rw [hd]
      apply fxb2_gap_gt_bwd n g' hk2' _ _ hx'n hx'occ
      intro t ht0 htd w hw hwe
      by_contra hne
      rcases hland w hw (Nat.pos_of_ne_zero hne) with h | h
      · rw [h] at hwe
        have h0 : ((t : ℕ) : ZMod n) = 0 := by linear_combination hwe
        rw [ZMod.natCast_eq_zero_iff] at h0
        have := Nat.le_of_dvd ht0 h0
        omega
      · rcases Nat.lt_or_ge 1 t with ht1 | ht1
        · have hw' : w = fw n (pj n g (j0 + kk n g - 1)) (dmin n g + 1 - t) :=
            fxb2_node n hn _ _ _ hw (by
              rw [hwe, hzc, hpxc]
              push_cast [Nat.cast_sub (show t ≤ dmin n g + 1 by omega)]; ring)
          have h14 := between_empty n g (j0 + kk n g - 1) (dmin n g + 1 - t) (by omega)
            (by omega)
          rw [← hw'] at h14; omega
        · have hwx : w = x := eq_of_cast_eq hw hx0.1 (by
            rw [hwe, hzc, show t = 1 by omega]; push_cast; ring)
          exact h.2 hwx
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
