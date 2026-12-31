module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpLiveB1Sym

@[expose] public section

/-!
# Last robots of consecutive blocks both least-distance in C: the first robot between them is one too

Subtask of hub task 3027 (FlocchiniTeams/SetUpFixedB1SymTarget.lean), [Flocchini2013Ring]
Lemmas 3.1–3.5, pp. 10–13: type B1, blocks of size ≥ 3, not a single leader.

| Source item | Lean | Status |
|---|---|---|
| Last robots of consecutive blocks both least-distance in C: the first robot between them is one too | `b1t_chase_fw` | PROVED |

Proof. The configuration is symmetric about `a = axis` (`b1s_two_leaders`, `b1s_refl`, `b1s_axis`)
and `b1sDist i = ‖a - 2 pj i‖`. Both `j` and `js` are least-distance robots of `C`, so their
distances are equal, `D`; with `a - 2 pj j = a - 2 pj js = -D` and `pj js = pj j + G + e`
(`G = gap j`, `e = (s - 1) d`, the block `j + 1 .. j + s` has links) we get `2 (G + e) = 0` in
`ZMod n`.

* `D < e` is impossible: with `q = D / d`, the robot `j + s - 1 - q` of the block reflects to
  `pj js + (d - D % d)`, strictly inside the empty gap after `js` (`link js = false`).
* So `D ≥ e`, and `a - 2 pj (j + 1) = 2e - D`, whose norm is at most `D`.
* Robot `j + 1` is in `C` (`b1y_mirror_step`: the gap after `mirror (j + 1)` equals `gap j > d`, so
  `mirror (j + 1)` is neither `j + 1` nor `j + 2`; if it were `j`, then `mirror j = j + 1`, against
  `j ∈ C`). Its distance is at most `D`, the least distance over `C`.
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

open MobilityMatters.Assemble.GraphRobots

/-- `mirror n g` only depends on the index modulo `kk n g`: if `a` and `b` have the same residue modulo `kk n g`, then `mirror n g a = mirror n g b`. -/
theorem b1t_mirror_congr (n : ℕ) (g : ℕ → ℕ) (a b : ℕ) (h : a % kk n g = b % kk n g) :
    mirror n g a = mirror n g b := by
  unfold mirror; rw [b1s_pj_congr n g a b h]

/-- For `K ≥ 2` and `j < K`, the cyclic index difference from `j` to `(j + 1) % K` is `1`, that is `((j + 1) % K + K - j) % K = 1`. -/
theorem b1t_idx_next (K j : ℕ) (hK : 2 ≤ K) (hj : j < K) :
    ((j + 1) % K + K - j) % K = 1 := by
  rcases Nat.lt_or_ge (j + 1) K with h | h
  · rw [Nat.mod_eq_of_lt h, show j + 1 + K - j = 1 + K by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  · rw [show j + 1 = K by omega, Nat.mod_self, show 0 + K - j = 1 by omega,
      Nat.mod_eq_of_lt (by omega)]

/-- The last robots of two consecutive blocks are not both least-distance robots of `C`, unless
the first robot of the second block is one as well. -/
theorem b1t_chase_fw
    (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (c : Fin k → ZMod n) (hfree : ∀ x < n, cfgOf c x ≤ 1) (hB : kind n (cfgOf c) = .B1)
    (hL : ((robots n (cfgOf c)).filter (leader n (cfgOf c))).length ≠ 1)
    (h2 : bsize n (cfgOf c) 0 ≠ 2)
    (j js : ℕ) (hj : j < kk n (cfgOf c))
    (hjs : (j + bsize n (cfgOf c) 0) % kk n (cfgOf c) = js)
    (hl : link n (cfgOf c) j = false)
    (hC : b1sC n (cfgOf c) j = true)
    (hmin : ∀ i < kk n (cfgOf c), b1sC n (cfgOf c) i = true →
      b1sDist n (cfgOf c) j ≤ b1sDist n (cfgOf c) i)
    (hCs : b1sC n (cfgOf c) js = true)
    (hmins : ∀ i < kk n (cfgOf c), b1sC n (cfgOf c) i = true →
      b1sDist n (cfgOf c) js ≤ b1sDist n (cfgOf c) i)
    (hδ : ((axis n (cfgOf c) : ℕ) : ZMod n) - 2 * ((pj n (cfgOf c) j : ℕ) : ZMod n) =
      -((b1sDist n (cfgOf c) j : ℕ) : ZMod n))
    (hδs : ((axis n (cfgOf c) : ℕ) : ZMod n) - 2 * ((pj n (cfgOf c) js : ℕ) : ZMod n) =
      -((b1sDist n (cfgOf c) js : ℕ) : ZMod n)) :
    b1sC n (cfgOf c) ((j + 1) % kk n (cfgOf c)) = true ∧
      ∀ i < kk n (cfgOf c), b1sC n (cfgOf c) i = true →
        b1sDist n (cfgOf c) ((j + 1) % kk n (cfgOf c)) ≤ b1sDist n (cfgOf c) i := by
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
  -- the block after `j`
  obtain ⟨hs2, hsK, hpat⟩ := b1y_pattern n g hK0 (bsize n g 0) j hl hiso hbs
  have hs3 : 3 ≤ bsize n g 0 := by omega
  generalize bsize n g 0 = s at hs2 hsK hpat hs3 hjs
  have hjs' : js % kk n g = (j + 1 + (s - 1)) % kk n g := by
    rw [← hjs, Nat.mod_mod, show j + 1 + (s - 1) = j + s by omega]
  have hlin : ∀ r, r < s - 1 → link n g (j + 1 + r) = true := by
    intro r hr
    cases h : link n g (j + 1 + r) with
    | true => rfl
    | false =>
      have := (hpat r).mp h
      rw [Nat.mod_eq_of_lt (by omega)] at this; omega
  have hljs : link n g js = false := by
    rw [b1s_link_congr n g js _ hjs']
    exact (hpat (s - 1)).mpr (by rw [Nat.sub_add_cancel (by omega), Nat.mod_self])
  have hgap_link : ∀ r, link n g r = true → gap n g r = dmin n g := by
    intro r h; simpa [link] using h
  have hbig : ∀ r, link n g r = false → dmin n g < gap n g r := by
    intro r h
    have a := dmin_le_gap n g hK0 r
    have b : gap n g r ≠ dmin n g := by intro e; simp [link, e] at h
    omega
  have hGs := hbig js hljs
  have hd0 : 0 < dmin n g := b1s_dmin_pos n g hn hK2
  have hpos : ∀ r, r ≤ s - 1 → ((pj n g (j + 1 + r) : ℕ) : ZMod n) =
      (pj n g j : ZMod n) + (gap n g j : ZMod n) + (r : ZMod n) * (dmin n g : ZMod n) := by
    intro r
    induction r with
    | zero => intro _; rw [Nat.add_zero, b1s_pj_succ n g hK0]; simp
    | succ r ih =>
      intro hr
      rw [show j + 1 + (r + 1) = (j + 1 + r) + 1 by omega, b1s_pj_succ n g hK0, ih (by omega),
        hgap_link _ (hlin r (by omega))]
      push_cast; ring
  have hpjs : ((pj n g js : ℕ) : ZMod n) = (pj n g j : ZMod n) + (gap n g j : ZMod n) +
      ((s - 1 : ℕ) : ZMod n) * (dmin n g : ZMod n) := by
    rw [b1s_pj_congr n g js _ hjs']
    exact hpos _ le_rfl
  have h2L : 2 * ((gap n g j : ZMod n) + ((s - 1 : ℕ) : ZMod n) * (dmin n g : ZMod n)) = 0 := by
    linear_combination hδ - hδs - 2 * hpjs
  -- `D < (s - 1) d` is impossible
  have hDe : (s - 1) * dmin n g ≤ D := by
    by_contra hlt
    replace hlt := Nat.lt_of_not_le hlt
    have hq : D / dmin n g < s - 1 := Nat.div_lt_of_lt_mul (by rwa [mul_comm] at hlt)
    have hdm := Nat.div_add_mod D (dmin n g)
    have hRl := Nat.mod_lt D hd0
    generalize D / dmin n g = q at hq hdm
    generalize D % dmin n g = R at hdm hRl
    obtain ⟨A, hA⟩ : ∃ A, A = s - 2 - q := ⟨_, rfl⟩
    have hsA : s - 1 = A + q + 1 := by omega
    have hP := hpos A (by omega)
    have hocc' := hocc (j + 1 + A)
    rw [← hr, hP] at hocc'
    apply hocc'
    have he := between_empty n g js (dmin n g - R) (by omega) (by omega)
    rw [hg, b1s_fw_cast] at he
    rw [← he]
    congr 1
    have hD' : (D : ZMod n) = (dmin n g : ZMod n) * q + R := by rw [← hdm]; push_cast; ring
    rw [hsA] at hpjs h2L
    push_cast at hpjs h2L
    rw [Nat.cast_sub hRl.le, hpjs]
    linear_combination hδ - hD' - h2L
  -- robot `j + 1` is in `C`
  have hgc : ∀ a b, a % kk n g = b % kk n g → gap n g a = gap n g b := fun a b h => by
    rw [← gap_mod n g a, h, gap_mod]
  obtain ⟨hstep, hgstep⟩ := b1y_mirror_step n g cnt hg hK2 a0 hax hr j
  have hmc : mirror n g ((j + 1) % kk n g) = mirror n g (j + 1) :=
    b1t_mirror_congr n g _ _ (Nat.mod_mod _ _)
  have hM := (hmir (j + 1)).1
  have hi1 : (j + 1) % kk n g < kk n g := Nat.mod_lt _ hK0
  have hGj := hbig j hl
  have hg1 : gap n g (j + 1) = dmin n g := by
    have := hgap_link _ (hlin 0 (by omega)); simpa using this
  have hg2 : gap n g (j + 1 + 1) = dmin n g := hgap_link _ (hlin 1 (by omega))
  have hCi : b1sC n g ((j + 1) % kk n g) = true := by
    simp only [b1sC, Bool.and_eq_true, bne_iff_ne, ne_eq]
    rw [hmc]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · rw [b1s_link_congr n g _ (j + 1 + 0) (by rw [Nat.mod_mod, Nat.add_zero]),
        hlin 0 (by omega),
        b1s_link_congr n g _ j (by
          rw [b1s_mod_pred _ _ hK0, show j + 1 + kk n g - 1 = j + kk n g by omega,
            Nat.add_mod_right]), hl]
      simp
    · intro e
      have := hgc _ _ (show mirror n g (j + 1) % kk n g = (j + 1) % kk n g by
        rw [e, Nat.mod_mod])
      rw [hgstep, hg1] at this; omega
    · intro e
      have hm := b1s_idx_succ _ _ _ hM hi1 e
      have := hgc _ _ (show mirror n g (j + 1) % kk n g = (j + 1 + 1) % kk n g by
        rw [hm, Nat.mod_add_mod])
      rw [hgstep, hg2] at this; omega
    · intro e
      have hm := b1s_idx_pred _ _ _ hM hi1 e
      rw [b1s_mod_pred _ _ hK0, show j + 1 + kk n g - 1 = j + kk n g by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hM, Nat.mod_eq_of_lt hj] at hm
      rw [hm] at hstep
      have cj := hC
      simp only [b1sC, Bool.and_eq_true, bne_iff_ne, ne_eq] at cj
      apply cj.1.2
      rw [← hstep]
      exact b1t_idx_next _ _ hK2 hj
  -- its distance is at most `D`
  have hle : b1sDist n g ((j + 1) % kk n g) ≤ D := by
    rw [hdist, b1s_pj_congr n g _ (j + 1) (Nat.mod_mod _ _), b1s_pj_succ n g hK0]
    have hx : (a0 : ZMod n) - 2 * ((pj n g j : ZMod n) + (gap n g j : ZMod n)) =
        2 * (((s - 1 : ℕ) : ZMod n) * (dmin n g : ZMod n)) - D := by
      linear_combination hδ - h2L
    rw [hx, ← Nat.cast_mul]
    generalize (s - 1) * dmin n g = e at hDe
    rcases Nat.lt_or_ge (2 * e) D with h | h
    · exact le_trans (b1s_nrm_le (D - 2 * e) (by omega) _
        (Or.inr (by rw [Nat.cast_sub h.le]; push_cast; ring))) (by omega)
    · exact le_trans (b1s_nrm_le (2 * e - D) (by omega) _
        (Or.inl (by rw [Nat.cast_sub h]; push_cast; ring))) (by omega)
  exact ⟨hCi, fun i hi hCi' => le_trans hle (hmin i hi hCi')⟩

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams
