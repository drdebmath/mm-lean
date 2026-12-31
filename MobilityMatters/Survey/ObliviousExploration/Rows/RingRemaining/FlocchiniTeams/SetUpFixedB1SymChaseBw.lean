module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpLiveB1Sym

@[expose] public section

/-!
# First robots of consecutive blocks both least-distance in C: the last robot between them is one too

Subtask of hub task 3027 (FlocchiniTeams/SetUpFixedB1SymTarget.lean), [Flocchini2013Ring]
Lemmas 3.1–3.5, pp. 10–13: type B1, blocks of size ≥ 3, not a single leader.

| Source item | Lean | Status |
|---|---|---|
| First robots of consecutive blocks both least-distance in C: the last robot between them is one too | `b1t_chase_bw` | PROVED |

Proof (the mirror image of `b1t_chase_fw`). The configuration is symmetric about `a = axis`
(`b1s_two_leaders`, `b1s_refl`, `b1s_axis`) and `b1sDist i = ‖a - 2 pj i‖`. Both `j` and `js` are
least-distance robots of `C`, so their distances are equal, `D`; with `a - 2 pj j = a - 2 pj js = D`
and `pj j = pj js + e + G` (`G = gap (j - 1)`, `e = (s - 1) d`, the block `js .. j - 1` has links)
we get `2 (G + e) = 0` in `ZMod n`.

* `D < e` is impossible: with `q = D / d`, the robot `j + q + 1` of the block of `j` reflects to
  `pj j - (d - D % d)`, strictly inside the empty gap before `j` (`link (j - 1) = false`).
* So `D ≥ e`, and `a - 2 pj (j - 1) = D - 2e`, whose norm is at most `D`.
* Robot `j - 1` is in `C` (`b1y_mirror_step`: the gap after `mirror (j - 1)` equals `gap (j - 2) = d`,
  so `mirror (j - 1) ≠ j - 1`; if it were `j`, then `mirror j = j - 1`, against `j ∈ C`; if it were
  `j - 2`, then `mirror j = j - 3`, whose gap `d` would equal `gap (j - 1) > d`). Its distance is at
  most `D`, the least distance over `C`.
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

open MobilityMatters.Assemble.GraphRobots

/-- The mirror `mirror n g` depends on its index only through `j % kk n g`: congruent indices have equal mirrors. Used to transport mirrors of cyclically shifted indices in `b1t_chase_bw`. -/
theorem b1tb_mirror_congr (n : ℕ) (g : ℕ → ℕ) (a b : ℕ) (h : a % kk n g = b % kk n g) :
    mirror n g a = mirror n g b := by
  unfold mirror; rw [b1s_pj_congr n g a b h]

/-- If `j = (m + 1) % K` is the cyclic successor of `m` with `m < K`, then `(m + K - j) % K = K - 1`, so the offset from `j` back to `m` is `-1` modulo `K`. Used to check the border-robot condition of `C` in `b1t_chase_bw`. -/
theorem b1tb_idx_prev (K m j : ℕ) (hK : 2 ≤ K) (hm : m < K) (h : (m + 1) % K = j) :
    (m + K - j) % K = K - 1 := by
  rcases Nat.lt_or_ge (m + 1) K with h1 | h1
  · rw [Nat.mod_eq_of_lt h1] at h
    rw [show m + K - j = K - 1 by omega, Nat.mod_eq_of_lt (by omega)]
  · rw [show m + 1 = K by omega, Nat.mod_self] at h
    rw [show m + K - j = (K - 1) + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- Successor cancellation modulo `K`: `(m + 1) % K = (x + 1) % K` implies `m % K = x % K`. Used to cancel a step from both sides of the mirror equation in `b1t_chase_bw`. -/
theorem b1tb_mod_succ_cancel (K m x : ℕ) (h : (m + 1) % K = (x + 1) % K) : m % K = x % K := by
  have h' := (ZMod.natCast_eq_natCast_iff' (m + 1) (x + 1) K).mpr h
  push_cast at h'
  exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp (add_right_cancel h')

/-- The first robots of two consecutive blocks are not both least-distance robots of `C`, unless
the last robot of the first block is one as well. -/
theorem b1t_chase_bw
    (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (c : Fin k → ZMod n) (hfree : ∀ x < n, cfgOf c x ≤ 1) (hB : kind n (cfgOf c) = .B1)
    (hL : ((robots n (cfgOf c)).filter (leader n (cfgOf c))).length ≠ 1)
    (h2 : bsize n (cfgOf c) 0 ≠ 2)
    (j js : ℕ) (hj : j < kk n (cfgOf c))
    (hjs : (j + kk n (cfgOf c) - bsize n (cfgOf c) 0) % kk n (cfgOf c) = js)
    (hl : link n (cfgOf c) (j + kk n (cfgOf c) - 1) = false)
    (hC : b1sC n (cfgOf c) j = true)
    (hmin : ∀ i < kk n (cfgOf c), b1sC n (cfgOf c) i = true →
      b1sDist n (cfgOf c) j ≤ b1sDist n (cfgOf c) i)
    (hCs : b1sC n (cfgOf c) js = true)
    (hmins : ∀ i < kk n (cfgOf c), b1sC n (cfgOf c) i = true →
      b1sDist n (cfgOf c) js ≤ b1sDist n (cfgOf c) i)
    (hδ : ((axis n (cfgOf c) : ℕ) : ZMod n) - 2 * ((pj n (cfgOf c) j : ℕ) : ZMod n) =
      ((b1sDist n (cfgOf c) j : ℕ) : ZMod n))
    (hδs : ((axis n (cfgOf c) : ℕ) : ZMod n) - 2 * ((pj n (cfgOf c) js : ℕ) : ZMod n) =
      ((b1sDist n (cfgOf c) js : ℕ) : ZMod n)) :
    b1sC n (cfgOf c) ((j + kk n (cfgOf c) - 1) % kk n (cfgOf c)) = true ∧
      ∀ i < kk n (cfgOf c), b1sC n (cfgOf c) i = true →
        b1sDist n (cfgOf c) ((j + kk n (cfgOf c) - 1) % kk n (cfgOf c)) ≤
          b1sDist n (cfgOf c) i := by
  have hn : 0 < n := by omega
  have : NeZero n := ⟨by omega⟩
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
  have hK : kk n (cfgOf c) = k := kk_cfgOf n k hn c hfree
  have hg : ∀ x : ℕ, cfgOf c x = ringCount c (x : ZMod n) := fun _ => rfl
  generalize cfgOf c = g at *
  generalize ringCount c = cnt at *
  have hK0 : 0 < kk n g := by omega
  have hK2 : 2 ≤ kk n g := by omega
  have hbs := b1s_kind n g hB
  have hiso0 : ∀ i < kk n g, isolated n g i = false := by
    unfold kind at hB
    split_ifs at hB with c1 c2 c3
    intro i hi
    cases h : isolated n g i
    · rfl
    · exact absurd (List.any_eq_true.mpr ⟨i, by simp [robots, hi], h⟩) c1
  have hiso : ∀ u, link n g (u + kk n g - 1) = false → link n g u = true := by
    intro u hu
    have h := hiso0 (u % kk n g) (Nat.mod_lt _ hK0)
    have e1 : link n g (u % kk n g) = link n g u := b1s_link_congr n g _ _ (Nat.mod_mod _ _)
    have e2 : link n g (u % kk n g + kk n g - 1) = link n g (u + kk n g - 1) :=
      b1s_link_congr n g _ _ (b1s_mod_pred _ _ hK0)
    unfold isolated at h
    rw [e1, e2, hu] at h
    simpa using h
  -- the reflection
  obtain ⟨i₁, i₂, hi₁, hi₂, hne, hv⟩ := b1s_two_leaders n g hK0 hL
  have hpne : ((pj n g i₁ : ℕ) : ZMod n) ≠ pj n g i₂ := fun e =>
    hne (b1s_pj_inj n g hK0 _ _ hi₁ hi₂ (b1s_natCast_inj (pj_occupied n g hK0 i₁).1
      (pj_occupied n g hK0 i₂).1 e))
  have hr := b1s_refl n k hc cnt hsum g hg h1 _ _ hpne hv
  have hax := b1s_axis n k hc cnt hsum g hg _ (Nat.mod_lt _ hn) hr
  generalize (pj n g i₁ + pj n g i₂) % n = a0 at hr hax
  have hmir := b1s_mirror n g cnt hg hK0 a0 hax hr
  have hdist : ∀ i, b1sDist n g i = b1sNrm ((a0 : ZMod n) - 2 * (pj n g i : ZMod n)) := by
    intro i
    have hm1 := (pj_occupied n g hK0 (mirror n g i)).1
    have hp1 := (pj_occupied n g hK0 i).1
    unfold b1sDist b1sNrm
    rw [b1s_subval n _ _ hm1 hp1, b1s_subval n _ _ hp1 hm1, (hmir i).2]
    congr 2 <;> ring
  have hocc : ∀ i, cnt (pj n g i : ZMod n) ≠ 0 := by
    intro i; have := (pj_occupied n g hK0 i).2; rw [hg] at this; omega
  rw [hax] at hδ hδs
  -- equal distances
  have hjsK : js < kk n g := by rw [← hjs]; exact Nat.mod_lt _ hK0
  have hDeq : b1sDist n g js = b1sDist n g j :=
    le_antisymm (hmins j hj hC) (hmin js hjsK hCs)
  rw [hDeq] at hδs
  have hDn : b1sDist n g j < n := by
    unfold b1sDist; exact lt_of_le_of_lt (min_le_left _ _) (Nat.mod_lt _ hn)
  generalize hD : b1sDist n g j = D at hδ hδs hDn hmin
  -- the blocks around `j`
  obtain ⟨hs2, hsK, hpat⟩ := b1y_pattern n g hK0 (bsize n g 0) (j + kk n g - 1) hl hiso hbs
  have hs3 : 3 ≤ bsize n g 0 := by omega
  generalize bsize n g 0 = s at hs2 hsK hpat hs3 hjs
  have hsle : s ≤ kk n g := Nat.le_of_dvd hK0 hsK
  have hlinF : ∀ r, r < s - 1 → link n g (j + r) = true := by
    intro r hr
    rw [b1s_link_congr n g (j + r) (j + kk n g - 1 + 1 + r)
      (by rw [show j + kk n g - 1 + 1 + r = j + r + kk n g by omega, Nat.add_mod_right])]
    cases h : link n g (j + kk n g - 1 + 1 + r) with
    | true => rfl
    | false =>
      have := (hpat r).mp h
      rw [Nat.mod_eq_of_lt (by omega)] at this; omega
  have hlinB : ∀ u, 1 ≤ u → u < s → link n g (j + kk n g - 1 - u) = true := by
    intro u hu1 hus
    rw [b1s_link_congr n g (j + kk n g - 1 - u) (j + kk n g - 1 + 1 + (kk n g - 1 - u))
      (by rw [show j + kk n g - 1 + 1 + (kk n g - 1 - u) = (j + kk n g - 1 - u) + kk n g by omega,
        Nat.add_mod_right])]
    cases h : link n g (j + kk n g - 1 + 1 + (kk n g - 1 - u)) with
    | true => rfl
    | false =>
      have h0 := (hpat _).mp h
      rw [show kk n g - 1 - u + 1 = kk n g - u by omega] at h0
      have hsum' : s ∣ (kk n g - u) + u := by rw [show kk n g - u + u = kk n g by omega]; exact hsK
      have hd := (Nat.dvd_add_right (Nat.dvd_of_mod_eq_zero h0)).mp hsum'
      exact absurd (Nat.le_of_dvd (by omega) hd) (by omega)
  have hgap_link : ∀ r, link n g r = true → gap n g r = dmin n g := by
    intro r h; simpa [link] using h
  have hbig : ∀ r, link n g r = false → dmin n g < gap n g r := by
    intro r h
    have a := dmin_le_gap n g hK0 r
    have b : gap n g r ≠ dmin n g := by intro e; simp [link, e] at h
    omega
  have hG := hbig _ hl
  have hd0 : 0 < dmin n g := b1s_dmin_pos n g hn hK2
  have hprev : ((pj n g j : ℕ) : ZMod n) = (pj n g (j + kk n g - 1) : ZMod n) +
      (gap n g (j + kk n g - 1) : ZMod n) := by
    rw [← b1s_pj_succ n g hK0, b1s_pj_congr n g j (j + kk n g - 1 + 1)
      (by rw [show j + kk n g - 1 + 1 = j + kk n g by omega, Nat.add_mod_right])]
  have hback : ∀ u, u ≤ s - 1 → ((pj n g (j + kk n g - 1 - u) : ℕ) : ZMod n) =
      (pj n g (j + kk n g - 1) : ZMod n) - (u : ZMod n) * (dmin n g : ZMod n) := by
    intro u
    induction u with
    | zero => intro _; simp
    | succ u ih =>
      intro hu
      have e1 := b1s_pj_succ n g hK0 (j + kk n g - 1 - (u + 1))
      rw [show j + kk n g - 1 - (u + 1) + 1 = j + kk n g - 1 - u by omega, ih (by omega),
        hgap_link _ (hlinB (u + 1) (by omega) (by omega))] at e1
      push_cast
      linear_combination -e1
  have hpjs : ((pj n g js : ℕ) : ZMod n) = (pj n g (j + kk n g - 1) : ZMod n) -
      ((s - 1 : ℕ) : ZMod n) * (dmin n g : ZMod n) := by
    rw [b1s_pj_congr n g js (j + kk n g - 1 - (s - 1))
      (by rw [← hjs, Nat.mod_mod, show j + kk n g - 1 - (s - 1) = j + kk n g - s by omega])]
    exact hback _ le_rfl
  have h2L : 2 * ((gap n g (j + kk n g - 1) : ZMod n) +
      ((s - 1 : ℕ) : ZMod n) * (dmin n g : ZMod n)) = 0 := by
    linear_combination hδs - hδ - 2 * hprev + 2 * hpjs
  have hfw : ∀ r, r ≤ s - 1 → ((pj n g (j + r) : ℕ) : ZMod n) =
      (pj n g j : ZMod n) + (r : ZMod n) * (dmin n g : ZMod n) := by
    intro r
    induction r with
    | zero => intro _; simp
    | succ r ih =>
      intro hr
      rw [show j + (r + 1) = (j + r) + 1 by omega, b1s_pj_succ n g hK0, ih (by omega),
        hgap_link _ (hlinF r (by omega))]
      push_cast; ring
  -- `D < (s - 1) d` is impossible
  have hDe : (s - 1) * dmin n g ≤ D := by
    by_contra hlt
    replace hlt := Nat.lt_of_not_le hlt
    have hq : D / dmin n g < s - 1 := Nat.div_lt_of_lt_mul (by rwa [mul_comm] at hlt)
    have hdm := Nat.div_add_mod D (dmin n g)
    have hRl := Nat.mod_lt D hd0
    generalize D / dmin n g = q at hq hdm
    generalize D % dmin n g = R at hdm hRl
    have hP := hfw (q + 1) (by omega)
    have hocc' := hocc (j + (q + 1))
    rw [← hr, hP] at hocc'
    apply hocc'
    have he := between_empty n g (j + kk n g - 1) (gap n g (j + kk n g - 1) - (dmin n g - R))
      (by omega) (by omega)
    rw [hg, b1s_fw_cast] at he
    rw [← he]
    congr 1
    have hD' : (D : ZMod n) = (dmin n g : ZMod n) * q + R := by rw [← hdm]; push_cast; ring
    rw [Nat.cast_sub (show dmin n g - R ≤ gap n g (j + kk n g - 1) by omega),
      Nat.cast_sub hRl.le]
    push_cast
    linear_combination hδ + hprev + hD'
  -- robot `j - 1` is in `C`
  have hgc : ∀ a b, a % kk n g = b % kk n g → gap n g a = gap n g b := fun a b h => by
    rw [← gap_mod n g a, h, gap_mod]
  obtain ⟨hstep, hgstep⟩ := b1y_mirror_step n g cnt hg hK2 a0 hax hr (j + kk n g - 1)
  have hmj : mirror n g (j + kk n g - 1 + 1) = mirror n g j :=
    b1tb_mirror_congr n g _ _ (by rw [show j + kk n g - 1 + 1 = j + kk n g by omega,
      Nat.add_mod_right])
  rw [hmj] at hstep hgstep
  have hgstep2 := (b1y_mirror_step n g cnt hg hK2 a0 hax hr (j + kk n g - 1 - 1)).2
  rw [show j + kk n g - 1 - 1 + 1 = j + kk n g - 1 by omega,
    hgap_link _ (hlinB 1 (by omega) (by omega))] at hgstep2
  have hmc : mirror n g ((j + kk n g - 1) % kk n g) = mirror n g (j + kk n g - 1) :=
    b1tb_mirror_congr n g _ _ (Nat.mod_mod _ _)
  have hM := (hmir (j + kk n g - 1)).1
  have hMj := (hmir j).1
  have hi1 : (j + kk n g - 1) % kk n g < kk n g := Nat.mod_lt _ hK0
  have cj := hC
  simp only [b1sC, Bool.and_eq_true, bne_iff_ne, ne_eq] at cj
  have hCi : b1sC n g ((j + kk n g - 1) % kk n g) = true := by
    simp only [b1sC, Bool.and_eq_true, bne_iff_ne, ne_eq]
    rw [hmc]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · rw [b1s_link_congr n g ((j + kk n g - 1) % kk n g) (j + kk n g - 1) (Nat.mod_mod _ _), hl,
        b1s_link_congr n g ((j + kk n g - 1) % kk n g + kk n g - 1) (j + kk n g - 1 - 1) (by
          rw [b1s_mod_pred _ _ hK0, show j + kk n g - 1 + kk n g - 1 = (j + kk n g - 1 - 1) + kk n g
            by omega, Nat.add_mod_right]),
        hlinB 1 (by omega) (by omega)]
      simp
    · intro e
      have := hgc _ _ (show mirror n g (j + kk n g - 1) % kk n g = (j + kk n g - 1) % kk n g by
        rw [e, Nat.mod_mod])
      rw [hgstep2] at this; omega
    · intro e
      have hm := b1s_idx_succ _ _ _ hM hi1 e
      rw [Nat.mod_add_mod, show j + kk n g - 1 + 1 = j + kk n g by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hM, Nat.mod_eq_of_lt hj] at hm
      rw [hm] at hstep
      exact cj.2 (b1tb_idx_prev _ _ _ hK2 hMj hstep)
    · intro e
      have hm := b1s_idx_pred _ _ _ hM hi1 e
      rw [b1s_mod_pred _ _ hK0, Nat.mod_eq_of_lt hM] at hm
      rw [hm] at hstep
      have h3 : mirror n g j % kk n g = (j + kk n g - 1 - 2) % kk n g := by
        apply b1tb_mod_succ_cancel
        rw [hstep, show j + kk n g - 1 - 2 + 1 = j + kk n g - 2 by omega,
          show j + kk n g - 1 + kk n g - 1 = (j + kk n g - 2) + kk n g by omega, Nat.add_mod_right]
      have := hgc _ _ h3
      rw [hgstep, hgap_link _ (hlinB 2 (by omega) (by omega))] at this
      omega
  -- its distance is at most `D`
  have hle : b1sDist n g ((j + kk n g - 1) % kk n g) ≤ D := by
    rw [hdist, b1s_pj_congr n g _ (j + kk n g - 1) (Nat.mod_mod _ _)]
    have hx : (a0 : ZMod n) - 2 * (pj n g (j + kk n g - 1) : ZMod n) =
        D - 2 * (((s - 1 : ℕ) : ZMod n) * (dmin n g : ZMod n)) := by
      linear_combination hδ + 2 * hprev + h2L
    rw [hx, ← Nat.cast_mul]
    generalize (s - 1) * dmin n g = e at hDe
    rcases Nat.lt_or_ge D (2 * e) with h | h
    · exact le_trans (b1s_nrm_le (2 * e - D) (by omega) _
        (Or.inr (by rw [Nat.cast_sub h.le]; push_cast; ring))) (by omega)
    · exact le_trans (b1s_nrm_le (D - 2 * e) (by omega) _
        (Or.inl (by rw [Nat.cast_sub h]; push_cast; ring))) (by omega)
  exact ⟨hCi, fun i hi hCi' => le_trans hle (hmin i hi hCi')⟩

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams
