module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpFixedData
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpFixedB2
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpMonoB1One
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpB1Sym
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.ReadingSetupReflBlocks
public import MobilityMatters.Survey.ObliviousExploration.Shared.DupFobChain

@[expose] public section

/-!
# Border robot of a B1 configuration steps backward

Subtask of hub task 2770 (`SetUpFixedB1One.lean`), [Flocchini2013Ring] Lemmas 3.1–3.5, pp. 10–13,
in atomic rounds. The first robot of a block steps toward the previous block: it joins it, or it becomes isolated with that block as an eligible target.

| Source item | Lean | Status |
|---|---|---|
| Border robot of a B1 configuration steps backward | `fixed_b1_one_backward` | PROVED |
| A chain of linked robots that stay, with empty link interiors, stays linked | `fob_chain` | PROVED |
| Index arithmetic modulo the number of robots | `fob_mod` | PROVED |

Proof (the mirror image of `fixed_b1_one_forward`, proved directly). All blocks have the common
size `s = bsize 0` (`b1s_kind`). The previous block `T` ends at robot `p = j0 - 1` (its forward
link is the broken link `p`), so its links `p - s + 1, …, p - 1` hold, and `s ≥ 2` since `j0` is
linked forward. A single block (`s = kk`) is excluded: then every broken link is `p`, every robot
has the same block, so every robot is leading, against type B1. Only `i0` moves, from
`x = pj j0` to `x - 1`, so the robots of `T` stay and nothing lands inside their links
(`fob_chain`): `T` keeps its links in `c'`. The gap from the last robot of `T` to `i0` becomes
`gap p - 1` (`fxb2_succ`). If it equals `dmin` (unchanged by `hr.sameDistance`), `i0` is linked
backward to `T`, so its block has size at least `s + 1`. Otherwise `i0` is isolated (the gap in
front of it is `dmin + 1`), so the type is A and `T`, of size at least `s`, is an eligible target
(`fxb2_target_bwd`).

`#print axioms fixed_b1_one_backward`: `propext`, `Classical.choice`, `Quot.sound` only.
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

open MobilityMatters.Assemble.GraphRobots

/-- Robots `a, …, a + m` linked in `g`, all occupied in `g'` with empty link interiors, are
consecutive and linked in `g'` when the interdistance is unchanged. -/
theorem fob_chain (n : ℕ) (g g' : ℕ → ℕ) (hK : 0 < kk n g) (hk2' : 2 ≤ kk n g')
    (hd : dmin n g' = dmin n g) (hdpos : 0 < dmin n g) (a m : ℕ)
    (hl : ∀ v < m, link n g (a + v) = true)
    (hocc : ∀ u ≤ m, 0 < g' (pj n g (a + u)))
    (hemp : ∀ v < m, ∀ t, 0 < t → t < dmin n g → g' (fw n (pj n g (a + v)) t) = 0) :
    ∀ u ≤ m, pj n g' ((occ n g').idxOf (pj n g a) + u) = pj n g (a + u) ∧
      (u < m → link n g' ((occ n g').idxOf (pj n g a) + u) = true) :=
  dup_fob_chain n g g' hK hk2' hd hdpos a m hl hocc hemp

/-- Counting back `t` robots from `i` when `A + s ≡ i`. -/
theorem fob_mod (K i A s t : ℕ) (ht : t ≤ s) (htK : t ≤ K) (h : (A + s) % K = i % K) :
    (i + K - t) % K = (A + (s - t)) % K := by
  have h1 : (i + K - t + t) % K = (A + (s - t) + t) % K := by
    rw [show i + K - t + t = i + K by omega, show A + (s - t) + t = A + s by omega,
      Nat.add_mod_right, h]
  exact Nat.ModEq.add_right_cancel' t h1

/-- Border robot of a B1 configuration steps backward. Let `c → c'` be a fixed-setup round with `17 ≤ k < n`, `n` and `k` coprime, and `c` of type B1. If exactly one robot `i0`, the first robot `j0` of a block (linked forward, with the last robot of the previous block `T` not linked forward, i.e. a broken link), moves one node backward toward `T` while all others stay, then either `i0` joins `T`, so its block in `c'` is larger than the common block size `bsize 0`, or `c'` is of type A and `T`, of size at least `bsize 0`, is an eligible target (`fixedATargetSize`). Mirror image of `fixed_b1_one_forward` ([Flocchini2013Ring] Lemmas 3.1–3.5). -/
theorem fixed_b1_one_backward (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (c c' : Fin k → ZMod n) (hr : FixedSetupRound n k c c') (hB : kind n (cfgOf c) = .B1)
    (j0 : ℕ) (hj0 : j0 < kk n (cfgOf c)) (i0 : Fin k)
    (hi0 : (c i0).val = pj n (cfgOf c) j0)
    (hmv : (c' i0).val = bw n (pj n (cfgOf c) j0) 1)
    (hstay : ∀ i, i ≠ i0 → c' i = c i)
    (hf : link n (cfgOf c) j0 = true)
    (hb : link n (cfgOf c) (j0 + kk n (cfgOf c) - 1) = false) :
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
  have hs2 : 2 ≤ s := by
    have h1 : 0 < fwdRun n g j0 := by
      rw [b2_fwdRun_eq]; apply b2tw_pos _ _ hK0
      show link n g (j0 + 0) = true
      simpa using hf
    have h2 := hall j0 hj0
    unfold bsize at h2; omega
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
        rw [exc_link_congr n g _ _ htm, hm] at h3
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
  -- the block `T` before `B`: robots `a, …, a + s - 1 = j0 - 1`
  obtain ⟨a, ha⟩ : ∃ a, a = j0 + kk n g - s := ⟨_, rfl⟩
  have hlT : ∀ v < s - 1, link n g (a + v) = true := by
    intro v hv
    have h := hl2 (s - 2 - v) (by omega)
    rwa [b2_link_add n g (a + v) _ (by omega)] at h
  -- the geometry around robot `j0`
  set x := pj n g j0 with hx
  have hx0 : x < n ∧ 0 < g x := pj_occupied n g hK0 j0
  have hgj0 : gap n g j0 = dmin n g := by simpa [link] using hf
  have hG : gap n g (j0 + kk n g - 1) ≠ dmin n g := by simpa [link] using hb
  have hGge := dmin_le_gap n g hK0 (j0 + kk n g - 1)
  have hGn : gap n g (j0 + kk n g - 1) < n := by unfold gap; exact Nat.mod_lt _ hn
  have hdn : dmin n g < n := lt_of_le_of_lt hGge hGn
  set P := pj n g (j0 + kk n g - 1) with hP
  have hPx : fw n P (gap n g (j0 + kk n g - 1)) = x := by
    rw [b2_fw_gap n g hK0]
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
  have hfw_inj : ∀ b a a', a < n → a' < n → fw n b a = fw n b a' → a = a' := by
    intro b a a' ha ha' h
    have h2 := congrArg (fun z : ℕ => (z : ZMod n)) h
    simp only [cast_fw] at h2
    exact eq_of_cast_eq ha ha' (add_left_cancel h2)
  have hzn : (c' i0).val < n := ZMod.val_lt _
  have hzocc : 0 < g' (c' i0).val := hpos' i0
  have hxz : (x : ZMod n) = (((c' i0).val : ℕ) : ZMod n) + 1 := by
    rw [hmv, cast_bw n _ _ hn, Nat.cast_one]; ring
  have hx1 : x = fw n (c' i0).val 1 :=
    fxb2_node n hn _ _ _ hx0.1 (by rw [hxz, Nat.cast_one])
  have hE0 : g' x = 0 := by
    by_contra hne
    rcases hland x hx0.1 (Nat.pos_of_ne_zero hne) with h | h
    · have h1 : ((1 : ℕ) : ZMod n) = 0 := by
        have h' := hxz
        rw [← h] at h'
        push_cast
        linear_combination -h'
      rw [ZMod.natCast_eq_zero_iff] at h1
      have := Nat.le_of_dvd one_pos h1
      omega
    · exact h.2 rfl
  have hnode1 : ∀ j u, 0 < u → u < gap n g j → fw n (pj n g j) u = (c' i0).val →
      pj n g (j + 1) = x := by
    intro j u hu0 hug he
    have he' := congrArg (fun z : ℕ => (z : ZMod n)) he
    simp only [cast_fw] at he'
    have e : x = fw n (pj n g j) (u + 1) :=
      fxb2_node n hn _ _ _ hx0.1 (by push_cast; linear_combination hxz - he')
    rcases Nat.lt_or_ge (u + 1) (gap n g j) with h1 | h1
    · exfalso
      have h9 := between_empty n g j (u + 1) (by omega) h1
      rw [← e] at h9; omega
    · rw [show u + 1 = gap n g j by omega, b2_fw_gap n g hK0] at e
      exact e.symm
  -- the block `T` stays linked
  have hTocc : ∀ u ≤ s - 1, 0 < g' (pj n g (a + u)) := by
    intro u hu
    have hp := pj_occupied n g hK0 (a + u)
    refine hkeep _ hp.1 hp.2 ?_
    rw [show a + u = j0 + (kk n g - s + u) by omega]
    exact hne_idx _ (by omega) (by omega)
  have hTemp : ∀ v < s - 1, ∀ t, 0 < t → t < dmin n g →
      g' (fw n (pj n g (a + v)) t) = 0 := by
    intro v hv t ht0 ht
    have hgv : gap n g (a + v) = dmin n g := by simpa [link] using hlT v hv
    by_contra hne
    rcases hland (fw n (pj n g (a + v)) t) (Nat.mod_lt _ hn) (Nat.pos_of_ne_zero hne)
      with h | h
    · have h10 := hnode1 _ t ht0 (by omega) h
      rw [show a + v + 1 = j0 + (kk n g - s + v + 1) by omega] at h10
      exact hne_idx _ (by omega) (by omega) h10
    · have h11 := between_empty n g (a + v) t ht0 (by omega)
      omega
  have hch := fob_chain n g g' hK0 hk2' hd hdpos a (s - 1) hlT hTocc hTemp
  obtain ⟨A, hA⟩ : ∃ A, A = (occ n g').idxOf (pj n g a) := ⟨_, rfl⟩
  rw [← hA] at hch
  -- the gap from the last robot of `T` to `i0`
  have hPn : P < n := (pj_occupied n g hK0 _).1
  have hPocc : 0 < g' P := by
    have hp := pj_occupied n g hK0 (j0 + kk n g - 1)
    refine hkeep _ hp.1 hp.2 ?_
    rw [hP, show j0 + kk n g - 1 = j0 + (kk n g - 1) by omega]
    exact hne_idx _ (by omega) (by omega)
  have hPxc : (x : ZMod n) = (P : ZMod n) + (gap n g (j0 + kk n g - 1) : ZMod n) := by
    rw [← hPx, cast_fw]
  have hzP : (c' i0).val = fw n P (gap n g (j0 + kk n g - 1) - 1) :=
    fxb2_node n hn _ _ _ hzn (by
      push_cast [Nat.cast_sub (show 1 ≤ gap n g (j0 + kk n g - 1) by omega)]
      linear_combination hPxc - hxz)
  obtain ⟨hgz, hpz⟩ := fxb2_succ n g' hk2' P (gap n g (j0 + kk n g - 1) - 1) hPn hPocc
    (by omega)
    (fun t ht0 ht => by
      by_contra hne
      rcases hland (fw n P t) (Nat.mod_lt _ hn) (Nat.pos_of_ne_zero hne) with h | h
      · rw [hzP] at h
        have h12 := hfw_inj _ _ _ (by omega) (by omega) h
        omega
      · have h13 : g (fw n P t) = 0 :=
          between_empty n g (j0 + kk n g - 1) t ht0 (by omega)
        omega)
    (by rw [← hzP]; exact hzocc)
  have hidxP := fxb2_pj_idx n g' P hPn hPocc
  obtain ⟨i', hi'⟩ : ∃ i', i' = (occ n g').idxOf (c' i0).val := ⟨_, rfl⟩
  have hidx' := fxb2_pj_idx n g' _ hzn hzocc
  rw [← hi'] at hidx'
  have hmy : ((occ n g').idxOf P + 1) % kk n g' = i' % kk n g' :=
    b2_pj_inj n g' hK' _ _ (by rw [hpz, hidx'.1, ← hzP])
  have hpred : (i' + kk n g' - 1) % kk n g' = ((occ n g').idxOf P) % kk n g' :=
    fxb2_pred_mod _ _ _ hK' hmy.symm
  have he1 : pj n g' (A + (s - 1)) = P := by
    have h := (hch (s - 1) le_rfl).1
    rwa [show a + (s - 1) = j0 + kk n g - 1 by omega] at h
  have he2 : (A + (s - 1)) % kk n g' = ((occ n g').idxOf P) % kk n g' :=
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
      rcases Nat.lt_or_ge t 2 with ht2 | ht2
      · rw [show t = 1 by omega, ← hx1]; exact hE0
      · rw [show t = 1 + (t - 1) by omega, ← fxb2_fw_fw, ← hx1]
        by_contra hne
        rcases hland (fw n x (t - 1)) (Nat.mod_lt _ hn) (Nat.pos_of_ne_zero hne) with h | h
        · have h' := congrArg (fun w : ℕ => (w : ZMod n)) h
          simp only [cast_fw] at h'
          have h0 : ((t : ℕ) : ZMod n) = 0 := by
            push_cast [Nat.cast_sub (show 1 ≤ t by omega)] at h'
            linear_combination h' - hxz
          rw [ZMod.natCast_eq_zero_iff] at h0
          have := Nat.le_of_dvd ht0 h0
          omega
        · have h13 := between_empty n g j0 (t - 1) (by omega) (by omega)
          rw [← hx] at h13; omega
    have hlb : link n g' (i' + kk n g' - 1) = false := by
      rw [exc_link_congr n g' _ _ hpred]
      exact fxb2_link_false n g' _ (by rw [hgz, hd]; omega)
    have hiso' := fxb2_iso n g' _ (fxb2_link_false n g' _ hfwd) hlb
    refine ⟨fxb2_kind_A n g' _ hidx'.2 hiso', ?_⟩
    have hbsB : s ≤ bsize n g' (A + (s - 1)) := by
      have hr1 : s - 1 ≤ bwdRun n g' (A + (s - 1)) := by
        rw [b2_bwdRun_eq]
        refine fxb2_tw_ge _ _ _ (by omega) (fun t ht => ?_)
        show link n g' (A + (s - 1) + kk n g' - 1 - t) = true
        rw [exc_link_congr n g' _ (A + (s - 2 - t)) (by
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
        rw [exc_link_congr n g' _ ((occ n g').idxOf P) (by
          rw [show i' + kk n g' - 1 - 0 = i' + kk n g' - 1 by omega]; exact hpred)]
        simp [link, hgz, hd, hgd]
      · show link n g' (i' + kk n g' - 1 - (t + 1)) = true
        rw [exc_link_congr n g' _ (A + (s - (t + 2))) (by
          rw [show i' + kk n g' - 1 - (t + 1) = i' + kk n g' - (t + 2) by omega]
          exact hmod (t + 2) (by omega))]
        exact (hch _ (by omega)).2 (by omega)
    show s < bsize n g' ((occ n g').idxOf (c' i0).val)
    rw [← hi']
    unfold bsize; omega

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams
