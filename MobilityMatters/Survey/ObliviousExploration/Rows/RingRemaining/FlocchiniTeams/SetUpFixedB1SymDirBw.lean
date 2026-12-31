module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpLiveB1Sym

@[expose] public section

/-!
# A least-distance robot of C that is the first of its block has its mirror D ahead of it

Subtask of hub task 3027 (FlocchiniTeams/SetUpFixedB1SymTarget.lean), [Flocchini2013Ring]
Lemmas 3.1–3.5, pp. 10–13: type B1, blocks of size ≥ 3, not a single leader.

| Source item | Lean | Status |
|---|---|---|
| A least-distance robot of C that is the first of its block has its mirror D ahead of it | `b1t_dir_bw` | PROVED |

Proof. The configuration is symmetric about `a = axis` (`b1s_two_leaders`, `b1s_refl`, `b1s_axis`),
the mirror of robot `i` sits on `a - pj i` and `b1sDist i = ‖a - 2 pj i‖`. So `a - 2p = ±D` with
`p = pj j`, `D = b1sDist j`. Suppose `a - 2p = -D` (mirror `D` behind). Let `G = gap (j - 1) > dmin`;
the nodes strictly between `p - G` and `p` are empty, so `D ≥ G`; `D ≠ 0` and `D ≠ G` because the
mirror of `j` is neither `j` nor `j - 1` (`j ∈ C`). Robot `j - 1` (on `p - G`, the last robot of the
previous block) has `a - 2(p - G) = 2G - D`, of norm `< D`. It is in `C`: `link (j - 1) = false`,
`link (j - 2) = true` (no isolated robot), and its mirror is not `j - 1` nor `j - 2` (the reflection
would put robot `j - 2`, resp. `j - 3`, on `p - G + dmin` inside the empty gap; `link (j - 3)` holds as
blocks have size `s ≥ 3`, `b1y_pattern`) nor `j` (that gives `D = G`). This contradicts `hmin`.
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

open MobilityMatters.Assemble.GraphRobots

/-- Index arithmetic for the robot before `j` on a ring of `K` robots. For `0 < K` and `j < K`, the predecessor index `(j + K - 1) % K`, shifted by `K - j` and reduced mod `K`, is `K - 1`. It is a pure `Nat` fact (cases `j = 0` and `j > 0`). `b1t_dir_bw` uses it to show that the mirror of `j` is not robot `j - 1`. -/
theorem b1t_idx_prev (K j : ℕ) (hK : 0 < K) (hj : j < K) :
    ((j + K - 1) % K + K - j) % K = K - 1 := by
  rcases Nat.eq_zero_or_pos j with rfl | h
  · rw [Nat.mod_eq_of_lt (by omega : 0 + K - 1 < K), show 0 + K - 1 + K - 0 = (K - 1) + K by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · rw [show j + K - 1 = (j - 1) + K by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : j - 1 < K), show j - 1 + K - j = K - 1 by omega,
      Nat.mod_eq_of_lt (by omega)]

/-- A least-distance robot of `C` that is the first of its block: its mirror lies `D` ahead. -/
theorem b1t_dir_bw
    (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (c : Fin k → ZMod n) (hfree : ∀ x < n, cfgOf c x ≤ 1) (hB : kind n (cfgOf c) = .B1)
    (hL : ((robots n (cfgOf c)).filter (leader n (cfgOf c))).length ≠ 1)
    (h2 : bsize n (cfgOf c) 0 ≠ 2)
    (j : ℕ) (hj : j < kk n (cfgOf c)) (hl : link n (cfgOf c) (j + kk n (cfgOf c) - 1) = false)
    (hC : b1sC n (cfgOf c) j = true)
    (hmin : ∀ i < kk n (cfgOf c), b1sC n (cfgOf c) i = true →
      b1sDist n (cfgOf c) j ≤ b1sDist n (cfgOf c) i) :
    ((axis n (cfgOf c) : ℕ) : ZMod n) - 2 * ((pj n (cfgOf c) j : ℕ) : ZMod n) =
      ((b1sDist n (cfgOf c) j : ℕ) : ZMod n) := by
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
  rw [hax]
  -- the two cases for the mirror of `j`
  have hDn : b1sDist n g j < n := by
    unfold b1sDist; exact lt_of_le_of_lt (min_le_left _ _) (Nat.mod_lt _ hn)
  have hcase : (a0 : ZMod n) - 2 * (pj n g j : ZMod n) = (b1sDist n g j : ZMod n) ∨
      (a0 : ZMod n) - 2 * (pj n g j : ZMod n) = -(b1sDist n g j : ZMod n) := by
    have hd := hdist j
    generalize (a0 : ZMod n) - 2 * (pj n g j : ZMod n) = x at hd ⊢
    unfold b1sNrm at hd
    rcases min_choice x.val (-x).val with h | h <;> rw [h] at hd
    · left; rw [← ZMod.natCast_zmod_val x, hd]
    · right; rw [← neg_neg x, ← ZMod.natCast_zmod_val (-x), hd]
  rcases hcase with hpos | hneg
  · exact hpos
  exfalso
  generalize hD : b1sDist n g j = D at hneg hDn hmin
  have cj := hC
  simp only [b1sC, Bool.and_eq_true, bne_iff_ne, ne_eq] at cj
  -- the gap behind `j`
  have hd0 : 0 < dmin n g := b1s_dmin_pos n g hn hK2
  have hdG : dmin n g < gap n g (j + kk n g - 1) := by
    have a := dmin_le_gap n g hK0 (j + kk n g - 1)
    have b : gap n g (j + kk n g - 1) ≠ dmin n g := by intro e; simp [link, e] at hl
    omega
  have hGn : gap n g (j + kk n g - 1) < n := by unfold gap; exact Nat.mod_lt _ hn
  generalize hG : gap n g (j + kk n g - 1) = G at hdG hGn
  have hq1 : ((pj n g j : ℕ) : ZMod n) = pj n g (j + kk n g - 1) + G := by
    rw [← hG, ← b1s_pj_succ n g hK0, b1s_pj_congr n g (j + kk n g - 1 + 1) j
      (by rw [show j + kk n g - 1 + 1 = j + kk n g by omega, Nat.add_mod_right])]
  have hemp : ∀ t, 0 < t → t < G →
      cnt ((pj n g (j + kk n g - 1) : ZMod n) + (t : ℕ)) = 0 := by
    intro t ht0 ht
    have := between_empty n g (j + kk n g - 1) t ht0 (by omega)
    rwa [hg, b1s_fw_cast] at this
  -- the links before `j - 1`
  have hl2 : link n g (j + kk n g - 2) = true := by
    cases h : link n g (j + kk n g - 2) with
    | true => rfl
    | false =>
      have := hiso (j + kk n g - 1) (by
        rw [b1s_link_congr n g _ (j + kk n g - 2)
          (by rw [show j + kk n g - 1 + kk n g - 1 = j + kk n g - 2 + kk n g by omega,
            Nat.add_mod_right])]
        exact h)
      rw [hl] at this; exact absurd this (by simp)
  obtain ⟨hs2, hsK, hpat⟩ := b1y_pattern n g hK0 (bsize n g 0) (j + kk n g - 1) hl hiso hbs
  have hl3 : link n g (j + kk n g - 3) = true := by
    cases h : link n g (j + kk n g - 3) with
    | true => rfl
    | false =>
      exfalso
      have e := (hpat (kk n g - 3)).mp (by
        rw [b1s_link_congr n g _ (j + kk n g - 3)
          (by rw [show j + kk n g - 1 + 1 + (kk n g - 3) = j + kk n g - 3 + kk n g by omega,
            Nat.add_mod_right])]
        exact h)
      rw [show kk n g - 3 + 1 = kk n g - 2 by omega] at e
      have d1 : bsize n g 0 ∣ kk n g - 2 := Nat.dvd_of_mod_eq_zero e
      have d2 : bsize n g 0 ∣ kk n g - (kk n g - 2) := Nat.dvd_sub hsK d1
      rw [show kk n g - (kk n g - 2) = 2 by omega] at d2
      have := Nat.le_of_dvd (by norm_num) d2
      omega
  have hgap_link : ∀ r, link n g r = true → gap n g r = dmin n g := by
    intro r h; simpa [link] using h
  have hq2 : ((pj n g (j + kk n g - 1) : ℕ) : ZMod n) =
      pj n g (j + kk n g - 2) + (dmin n g : ℕ) := by
    rw [← hgap_link _ hl2, ← b1s_pj_succ n g hK0,
      show j + kk n g - 2 + 1 = j + kk n g - 1 by omega]
  have hq3 : ((pj n g (j + kk n g - 2) : ℕ) : ZMod n) =
      pj n g (j + kk n g - 3) + (dmin n g : ℕ) := by
    rw [← hgap_link _ hl3, ← b1s_pj_succ n g hK0,
      show j + kk n g - 3 + 1 = j + kk n g - 2 by omega]
  have hcnt1 : cnt ((pj n g (j + kk n g - 1) : ZMod n) + (dmin n g : ℕ)) = 0 :=
    hemp _ hd0 hdG
  -- `G < D`
  have hD0 : D ≠ 0 := by
    intro e
    subst e
    apply cj.1.1.2
    apply b1s_pj_inj n g hK0 _ _ (hmir j).1 hj
    apply b1s_natCast_inj (pj_occupied n g hK0 _).1 (pj_occupied n g hK0 _).1
    rw [(hmir j).2]; simp only [Nat.cast_zero, neg_zero] at hneg; linear_combination hneg
  have hGD : G < D := by
    rcases Nat.lt_trichotomy G D with h | h | h
    · exact h
    · exfalso
      subst h
      apply cj.2
      have hm : mirror n g j = (j + kk n g - 1) % kk n g := by
        apply b1s_pj_inj n g hK0 _ _ (hmir j).1 (Nat.mod_lt _ hK0)
        apply b1s_natCast_inj (pj_occupied n g hK0 _).1 (pj_occupied n g hK0 _).1
        rw [(hmir j).2, b1s_pj_congr n g _ (j + kk n g - 1) (Nat.mod_mod _ _)]
        linear_combination hneg + hq1
      rw [hm]; exact b1t_idx_prev _ _ hK0 hj
    · exfalso
      apply hocc (mirror n g j)
      rw [(hmir j).2, show (a0 : ZMod n) - pj n g j =
        (pj n g (j + kk n g - 1) : ZMod n) + ((G - D : ℕ) : ZMod n) by
          rw [Nat.cast_sub h.le]; linear_combination hneg + hq1]
      exact hemp _ (by omega) (by omega)
  -- robot `j - 1` is in `C`
  obtain ⟨i1, hI⟩ : ∃ i1, i1 = (j + kk n g - 1) % kk n g := ⟨_, rfl⟩
  have hi1 : i1 < kk n g := by rw [hI]; exact Nat.mod_lt _ hK0
  have hpi1 : ((pj n g i1 : ℕ) : ZMod n) = pj n g (j + kk n g - 1) := by
    rw [b1s_pj_congr n g i1 (j + kk n g - 1) (by rw [hI, Nat.mod_mod])]
  obtain ⟨hM, hpM⟩ := hmir i1
  rw [hpi1] at hpM
  have hCi : b1sC n g i1 = true := by
    simp only [b1sC, Bool.and_eq_true, bne_iff_ne, ne_eq]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · rw [b1s_link_congr n g i1 (j + kk n g - 1) (by rw [hI, Nat.mod_mod]), hl,
        b1s_link_congr n g _ (j + kk n g - 2) (by
          rw [hI, b1s_mod_pred _ _ hK0,
            show j + kk n g - 1 + kk n g - 1 = j + kk n g - 2 + kk n g by omega,
            Nat.add_mod_right]), hl2]
      simp
    · intro e
      rw [e, hpi1] at hpM
      apply hocc (j + kk n g - 2)
      have h := hr (pj n g (j + kk n g - 2) : ZMod n)
      rw [show (a0 : ZMod n) - pj n g (j + kk n g - 2) =
        (pj n g (j + kk n g - 1) : ZMod n) + (dmin n g : ℕ) by linear_combination -hpM + hq2] at h
      rw [← h]; exact hcnt1
    · intro e
      have hm := b1s_idx_succ _ _ _ hM hi1 e
      rw [b1s_pj_congr n g _ j (by
        rw [hm, hI, Nat.mod_add_mod, show j + kk n g - 1 + 1 = j + kk n g by omega,
          Nat.add_mod_right])] at hpM
      have e2 : ((G : ℕ) : ZMod n) = (D : ℕ) := by linear_combination -hpM - hneg - hq1
      have := b1s_natCast_inj hGn hDn e2
      omega
    · intro e
      have hm := b1s_idx_pred _ _ _ hM hi1 e
      rw [b1s_pj_congr n g _ (j + kk n g - 2) (by
        rw [hm, hI, b1s_mod_pred _ _ hK0,
          show j + kk n g - 1 + kk n g - 1 = j + kk n g - 2 + kk n g by omega,
          Nat.add_mod_right])] at hpM
      apply hocc (j + kk n g - 3)
      have h := hr (pj n g (j + kk n g - 3) : ZMod n)
      rw [show (a0 : ZMod n) - pj n g (j + kk n g - 3) =
        (pj n g (j + kk n g - 1) : ZMod n) + (dmin n g : ℕ) by
          linear_combination -hpM + hq3] at h
      rw [← h]; exact hcnt1
  -- its mirror distance is smaller
  have hle := hmin i1 hi1 hCi
  rw [hdist i1, hpi1] at hle
  have hx : (a0 : ZMod n) - 2 * (pj n g (j + kk n g - 1) : ZMod n) =
      2 * (G : ZMod n) - D := by linear_combination hneg + 2 * hq1
  rw [hx] at hle
  rcases Nat.lt_or_ge (2 * G) D with h | h
  · have := b1s_nrm_le (D - 2 * G) (by omega) (2 * (G : ZMod n) - (D : ZMod n)) (Or.inr (by
      rw [Nat.cast_sub h.le]; push_cast; ring))
    omega
  · have := b1s_nrm_le (2 * G - D) (by omega) (2 * (G : ZMod n) - (D : ZMod n)) (Or.inl (by
      rw [Nat.cast_sub h]; push_cast; ring))
    omega

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams
