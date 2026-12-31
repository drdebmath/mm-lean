module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpLiveB1Sym

@[expose] public section

/-!
# A least-distance robot of C that is the last of its block has its mirror D behind it

Subtask of hub task 3027 (FlocchiniTeams/SetUpFixedB1SymTarget.lean), [Flocchini2013Ring]
Lemmas 3.1–3.5, pp. 10–13: type B1, blocks of size ≥ 3, not a single leader.

Proof (route of the brief). With the axis `a`, put `δ = a - 2 pj j`, so that the mirror distance
is `D = b1sNrm δ` (`b1t_dist`). If `δ = D ≠ -D`, the mirror of `j` lies `D` ahead; the gap
after `j` (a broken link, so `G > d`) is empty, hence `G < D` (`G = D` would make the mirror of
`j` its index neighbour, excluded from `C`). Robot `j + 1` is then in `C` (its links follow the
block pattern, `s ≥ 3`; each excluded mirror would put a robot inside the empty gap or force
`D = G`), and its mirror distance `b1sNrm (D - 2G) < D` contradicts the minimality of `j`.

| Source item | Lean | Status |
|---|---|---|
| A least-distance robot of C that is the last of its block has its mirror D behind it | `b1t_dir_fw` | PROVED |
| (helper) generic form over a count function | `b1t_fw_core` | PROVED |
| (helper) the mirror distance is the ring norm of `a - 2 pj i` | `b1t_dist` | PROVED |
| (helper) equal positions give equal indices mod `kk` | `b1t_idx` | PROVED |
| (helper) a robot of `C` is not one index behind its mirror | `b1t_C_one` | PROVED |
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

open MobilityMatters.Assemble.GraphRobots

/-- Two robots on the same node have indices equal modulo `kk`. -/
theorem b1t_idx (n : ℕ) (g : ℕ → ℕ) (hK : 0 < kk n g) (a b : ℕ)
    (h : ((pj n g a : ℕ) : ZMod n) = pj n g b) :
    ((a : ℕ) : ZMod (kk n g)) = b := by
  have e := b1s_natCast_inj (pj_occupied n g hK a).1 (pj_occupied n g hK b).1 h
  rw [b1s_pj_congr n g a (a % kk n g) (Nat.mod_mod _ _).symm,
    b1s_pj_congr n g b (b % kk n g) (Nat.mod_mod _ _).symm] at e
  exact (ZMod.natCast_eq_natCast_iff' a b _).mpr
    (b1s_pj_inj n g hK _ _ (Nat.mod_lt _ hK) (Nat.mod_lt _ hK) e)

/-- A robot of `C` is not one index behind its mirror. -/
theorem b1t_C_one (n : ℕ) (g : ℕ → ℕ) (j : ℕ) (hj : j < kk n g) (hK2 : 2 ≤ kk n g)
    (hC : b1sC n g j = true) : ((mirror n g j : ℕ) : ZMod (kk n g)) - j ≠ 1 := by
  simp only [b1sC, Bool.and_eq_true, bne_iff_ne, ne_eq] at hC
  obtain ⟨⟨⟨-, -⟩, h1⟩, -⟩ := hC
  intro e
  apply h1
  have hc : ((mirror n g j + kk n g - j : ℕ) : ZMod (kk n g)) = ((1 : ℕ) : ZMod (kk n g)) := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero, Nat.cast_one]
    exact e
  have := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hc
  rwa [Nat.mod_eq_of_lt (show 1 < kk n g by omega)] at this

/-- With the axis `a0`, the mirror distance of robot `i` is the ring norm of `a0 - 2 pj i`. -/
theorem b1t_dist (n : ℕ) [NeZero n] (g : ℕ → ℕ) (hK0 : 0 < kk n g) (a0 : ℕ)
    (hmir : ∀ i, mirror n g i < kk n g ∧
      ((pj n g (mirror n g i) : ℕ) : ZMod n) = a0 - pj n g i) (i : ℕ) :
    b1sDist n g i = b1sNrm ((a0 : ZMod n) - 2 * ((pj n g i : ℕ) : ZMod n)) := by
  unfold b1sDist b1sNrm
  rw [b1s_subval n (pj n g (mirror n g i)) (pj n g i) (pj_occupied n g hK0 _).1
      (pj_occupied n g hK0 _).1,
    b1s_subval n (pj n g i) (pj n g (mirror n g i)) (pj_occupied n g hK0 _).1
      (pj_occupied n g hK0 _).1, (hmir i).2]
  have e1 : (a0 : ZMod n) - pj n g i - pj n g i = a0 - 2 * pj n g i := by ring
  have e2 : (pj n g i : ZMod n) - (a0 - pj n g i) = -(a0 - 2 * pj n g i) := by ring
  rw [e1, e2]

/-- `b1t_dir_fw` over a count function `cnt`. -/
theorem b1t_fw_core (n k : ℕ) [NeZero n] (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (cnt : ZMod n → ℕ) (hsum : ∑ x, cnt x = k) (g : ℕ → ℕ) (hg : ∀ x : ℕ, g x = cnt x)
    (h1 : ∀ y, cnt y ≤ 1) (hK : kk n g = k) (hB : kind n g = .B1)
    (hL : ((robots n g).filter (leader n g)).length ≠ 1) (h2 : bsize n g 0 ≠ 2)
    (j : ℕ) (hj : j < kk n g) (hl : link n g j = false) (hC : b1sC n g j = true)
    (hmin : ∀ i < kk n g, b1sC n g i = true → b1sDist n g j ≤ b1sDist n g i) :
    ((axis n g : ℕ) : ZMod n) - 2 * ((pj n g j : ℕ) : ZMod n) =
      -((b1sDist n g j : ℕ) : ZMod n) := by
  have hn : 0 < n := by omega
  have hK0 : 0 < kk n g := by omega
  have hK2 : 2 ≤ kk n g := by omega
  have hbs := b1s_kind n g hB
  obtain ⟨hiso0, -⟩ : (∀ i < kk n g, isolated n g i = false) ∧
      ∃ j0 < kk n g, leading n g j0 = false := by
    unfold kind at hB
    split_ifs at hB with c1 c2 c3
    refine ⟨fun i hi => ?_, ?_⟩
    · cases h : isolated n g i
      · rfl
      · exact absurd (List.any_eq_true.mpr ⟨i, by simp [robots, hi], h⟩) c1
    · obtain ⟨j, hj, hj'⟩ := List.any_eq_true.mp c2
      exact ⟨j, by simpa [robots] using hj, by simpa using hj'⟩
  have hiso : ∀ u, link n g (u + kk n g - 1) = false → link n g u = true := by
    intro u hu
    have h := hiso0 (u % kk n g) (Nat.mod_lt _ hK0)
    have e1 : link n g (u % kk n g) = link n g u := b1s_link_congr n g _ _ (Nat.mod_mod _ _)
    have e2 : link n g (u % kk n g + kk n g - 1) = link n g (u + kk n g - 1) :=
      b1s_link_congr n g _ _ (b1s_mod_pred _ _ hK0)
    unfold isolated at h
    rw [e1, e2, hu] at h
    simpa using h
  -- the axis
  obtain ⟨x, y, hxK, hyK, hxy, hv⟩ := b1s_two_leaders n g hK0 hL
  have hpne : ((pj n g x : ℕ) : ZMod n) ≠ pj n g y := fun e =>
    hxy (b1s_pj_inj n g hK0 _ _ hxK hyK (b1s_natCast_inj (pj_occupied n g hK0 x).1
      (pj_occupied n g hK0 y).1 e))
  have hr := b1s_refl n k hc cnt hsum g hg h1 _ _ hpne hv
  have hax := b1s_axis n k hc cnt hsum g hg _ (Nat.mod_lt _ hn) hr
  have hmir := b1s_mirror n g cnt hg hK0 _ hax hr
  rw [hax]
  clear hax
  generalize (pj n g x + pj n g y) % n = a0 at hr hmir ⊢
  have hocc : ∀ i, cnt ((pj n g i : ℕ) : ZMod n) ≠ 0 := by
    intro i; have := (pj_occupied n g hK0 i).2; rw [hg] at this; omega
  have hrob : ∀ i, cnt ((a0 : ZMod n) - pj n g i) ≠ 0 := fun i => by rw [hr]; exact hocc i
  have hdist := b1t_dist n g hK0 a0 hmir
  rw [hdist j]
  by_contra hne
  obtain ⟨D, hD⟩ : ∃ D, b1sNrm ((a0 : ZMod n) - 2 * ((pj n g j : ℕ) : ZMod n)) = D :=
    ⟨_, rfl⟩
  rw [hD] at hne
  have hDv : (a0 : ZMod n) - 2 * ((pj n g j : ℕ) : ZMod n) = (D : ZMod n) := by
    have hD' := hD
    unfold b1sNrm at hD'
    rcases min_choice ((a0 : ZMod n) - 2 * ((pj n g j : ℕ) : ZMod n)).val
        (-((a0 : ZMod n) - 2 * ((pj n g j : ℕ) : ZMod n))).val with h | h
    · rw [h] at hD'; rw [← hD', ZMod.natCast_zmod_val]
    · rw [h] at hD'; exfalso; apply hne; rw [← hD', ZMod.natCast_zmod_val, neg_neg]
  have hDn : D < n := by
    rw [← hD]; unfold b1sNrm; exact lt_of_le_of_lt (min_le_left _ _) (ZMod.val_lt _)
  have hD0 : 0 < D := by
    rcases Nat.eq_zero_or_pos D with h | h
    · exfalso; apply hne; rw [hDv, h]; simp
    · exact h
  have ha0 : (a0 : ZMod n) = D + 2 * ((pj n g j : ℕ) : ZMod n) := by linear_combination hDv
  -- the broken link after `j` and its empty gap
  have hGn : gap n g j < n := by unfold gap; exact Nat.mod_lt _ hn
  have hd0 : 0 < dmin n g := b1s_dmin_pos n g hn hK2
  have hdG : dmin n g < gap n g j :=
    lt_of_le_of_ne (dmin_le_gap n g hK0 j) (fun e => by simp [link, e] at hl)
  have hemp : ∀ t, 0 < t → t < gap n g j →
      cnt (((pj n g j : ℕ) : ZMod n) + ((t : ℕ) : ZMod n)) = 0 := by
    intro t h0 ht
    have h := between_empty n g j t h0 ht
    rw [hg, b1s_fw_cast] at h
    exact h
  have hGD : gap n g j ≤ D := by
    rcases Nat.lt_or_ge D (gap n g j) with hlt | hge
    · exfalso
      apply hrob j
      rw [show (a0 : ZMod n) - pj n g j = pj n g j + D by linear_combination ha0]
      exact hemp D hD0 hlt
    · exact hge
  -- the links after `j`
  obtain ⟨hs2, -, hpat⟩ := b1y_pattern n g hK0 (bsize n g 0) j hl hiso hbs
  have hs3 : 3 ≤ bsize n g 0 := by omega
  have hl1 : link n g (j + 1) = true := by
    cases h : link n g (j + 1) with
    | true => rfl
    | false =>
      have := (hpat 0).mp (by simpa using h)
      rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at this
      exact absurd this (by norm_num)
  have hl2 : link n g (j + 1 + 1) = true := by
    cases h : link n g (j + 1 + 1) with
    | true => rfl
    | false =>
      have := (hpat 1).mp h
      rw [Nat.mod_eq_of_lt (by omega)] at this
      omega
  have hg1 : gap n g (j + 1) = dmin n g := by simpa [link] using hl1
  have hg2 : gap n g (j + 1 + 1) = dmin n g := by simpa [link] using hl2
  have hp1 : ((pj n g (j + 1) : ℕ) : ZMod n) = pj n g j + gap n g j := b1s_pj_succ n g hK0 j
  have hp2 : ((pj n g (j + 1 + 1) : ℕ) : ZMod n) = pj n g j + gap n g j + dmin n g := by
    rw [b1s_pj_succ n g hK0 (j + 1), hp1, hg1]
  have hp3 : ((pj n g (j + 1 + 1 + 1) : ℕ) : ZMod n) =
      pj n g j + gap n g j + 2 * dmin n g := by
    rw [b1s_pj_succ n g hK0 (j + 1 + 1), hp2, hg2]; ring
  -- `G ≠ D`: else the mirror of `j` is `j + 1`
  have hGD' : gap n g j ≠ D := by
    intro e
    apply b1t_C_one n g j hj hK2 hC
    have hi := b1t_idx n g hK0 (mirror n g j) (j + 1)
      (by rw [(hmir j).2, hp1, e]; linear_combination ha0)
    rw [hi]; push_cast; ring
  have hGlt : gap n g j < D := lt_of_le_of_ne hGD hGD'
  -- robot `j + 1` is in `C`
  obtain ⟨j1, hj1⟩ : ∃ j1, j1 = (j + 1) % kk n g := ⟨_, rfl⟩
  have hj1K : j1 < kk n g := by rw [hj1]; exact Nat.mod_lt _ hK0
  have hj1z : ((j1 : ℕ) : ZMod (kk n g)) = ((j + 1 : ℕ) : ZMod (kk n g)) := by
    rw [hj1, ZMod.natCast_mod]
  have hpj1 : ((pj n g j1 : ℕ) : ZMod n) = pj n g j + gap n g j := by
    rw [hj1, b1s_pj_congr n g _ (j + 1) (Nat.mod_mod _ _), hp1]
  obtain ⟨hm1K, hm1p⟩ := hmir j1
  rw [hpj1] at hm1p
  have hto : ∀ z : ℕ, ((mirror n g j1 : ℕ) : ZMod (kk n g)) = ((z : ℕ) : ZMod (kk n g)) →
      (a0 : ZMod n) - (pj n g j + gap n g j) = pj n g z := by
    intro z hz
    rw [← hm1p, b1s_pj_congr n g _ z ((ZMod.natCast_eq_natCast_iff' _ _ _).mp hz)]
  have hbj1 : link n g j1 ≠ link n g (j1 + kk n g - 1) := by
    rw [hj1, b1s_link_congr n g _ (j + 1) (Nat.mod_mod _ _),
      b1s_link_congr n g ((j + 1) % kk n g + kk n g - 1) j (by
        rw [b1s_mod_pred _ _ hK0, show j + 1 + kk n g - 1 = j + kk n g by omega,
          Nat.add_mod_right]), hl1, hl]
    simp
  push_cast at hj1z
  have hC1 : b1sC n g j1 = true := by
    refine b1y_C n g j1 hj1K hm1K hbj1 ?_ ?_ ?_
    · intro e
      have hz : ((mirror n g j1 : ℕ) : ZMod (kk n g)) = ((j + 1 : ℕ) : ZMod (kk n g)) := by
        push_cast; linear_combination e + hj1z
      have hq := hto _ hz
      rw [hp1] at hq
      apply hrob (j + 1 + 1)
      rw [show (a0 : ZMod n) - pj n g (j + 1 + 1) =
          pj n g j + ((gap n g j - dmin n g : ℕ) : ZMod n) by
        rw [Nat.cast_sub hdG.le, hp2]; linear_combination hq]
      exact hemp _ (by omega) (by omega)
    · intro e
      have hz : ((mirror n g j1 : ℕ) : ZMod (kk n g)) = ((j + 1 + 1 : ℕ) : ZMod (kk n g)) := by
        push_cast; linear_combination e + hj1z
      have hq := hto _ hz
      rw [hp2] at hq
      apply hrob (j + 1 + 1 + 1)
      rw [show (a0 : ZMod n) - pj n g (j + 1 + 1 + 1) =
          pj n g j + ((gap n g j - dmin n g : ℕ) : ZMod n) by
        rw [Nat.cast_sub hdG.le, hp3]; linear_combination hq]
      exact hemp _ (by omega) (by omega)
    · intro e
      have hz : ((mirror n g j1 : ℕ) : ZMod (kk n g)) = ((j : ℕ) : ZMod (kk n g)) := by
        linear_combination e + hj1z
      have hq := hto _ hz
      apply hGD'
      apply b1s_natCast_inj hGn hDn
      linear_combination ha0 - hq
  -- its mirror distance is smaller
  have hm := hmin j1 hj1K hC1
  rw [hdist j, hdist j1, hD, hpj1] at hm
  have hlt : b1sNrm ((a0 : ZMod n) - 2 * (((pj n g j : ℕ) : ZMod n) + ((gap n g j : ℕ) : ZMod n))) < D := by
    rcases le_or_gt (2 * gap n g j) D with h | h
    · refine lt_of_le_of_lt (b1s_nrm_le (D - 2 * gap n g j) (by omega) _ (Or.inl ?_)) (by omega)
      rw [Nat.cast_sub h, ha0]; push_cast; ring
    · refine lt_of_le_of_lt (b1s_nrm_le (2 * gap n g j - D) (by omega) _ (Or.inr ?_)) (by omega)
      rw [Nat.cast_sub h.le, ha0]; push_cast; ring
  omega

/-- A least-distance robot of `C` that is the last of its block: its mirror lies `D` behind it. -/
theorem b1t_dir_fw
    (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (c : Fin k → ZMod n) (hfree : ∀ x < n, cfgOf c x ≤ 1) (hB : kind n (cfgOf c) = .B1)
    (hL : ((robots n (cfgOf c)).filter (leader n (cfgOf c))).length ≠ 1)
    (h2 : bsize n (cfgOf c) 0 ≠ 2)
    (j : ℕ) (hj : j < kk n (cfgOf c)) (hl : link n (cfgOf c) j = false)
    (hC : b1sC n (cfgOf c) j = true)
    (hmin : ∀ i < kk n (cfgOf c), b1sC n (cfgOf c) i = true →
      b1sDist n (cfgOf c) j ≤ b1sDist n (cfgOf c) i) :
    ((axis n (cfgOf c) : ℕ) : ZMod n) - 2 * ((pj n (cfgOf c) j : ℕ) : ZMod n) =
      -((b1sDist n (cfgOf c) j : ℕ) : ZMod n) := by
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
  have hK := kk_cfgOf n k hn c hfree
  exact b1t_fw_core n k hk hkn hc (ringCount c) hsum (cfgOf c) (fun _ => rfl) h1 hK hB hL h2
    j hj hl hC hmin

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams
