module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.Rules
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpSafeC
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.Reading

@[expose] public section

/-!
# a non-trivial type C round lowers the interdistance [Flocchini2013Ring p.9, Thm 3.1]

Subtask of hub task 2396 (FlocchiniTeams/SetUpTerm.lean). See the brief.
Source: [Flocchini2013Ring] Algorithmica 65(3) 2013, p.9 (type C) and the type C case of the proof
of Theorem 3.1, pp.10-14.

Proof.  A robot that moves in a type C round is a leader stepping to `inward` (`moveOf_spec`,
`playersC`): forward by one node when its link `j, j+1` is a block link (`gap j = dmin = d ≥ 2`),
backward otherwise (`typeC_move`).  Every robot moves by at most one node.
* **Backward** (robot `j`, no link `j`): `j` is not isolated, so `j - 1, j` is a block link; robot
  `j - 1` cannot step backward (that needs no link at `j - 1`), so in `c'` the two robots are at
  distance `d - 1` or `d - 2`.
* **Forward**: follow the robots `j, j+1, …` that step forward; each has a block link.  They cannot
  all step forward, since then every gap is `d` and the robots are evenly spaced, `n ∣ k·d`,
  impossible with `gcd(n,k) = 1` and `0 < d < n` (`typeC_not_all_links`).  The last robot `a` of
  that run steps forward and robot `a+1` does not: distance `d - 1` or `d - 2` in `c'`.
Distance `0` would be a tower, excluded by `hfree'`; a positive distance `e < d` bounds
`dmin (cfgOf c')` by `e` (`typeC_dmin_le_of_pair`, as `dmin_le_of_pair` of SetUpDminMono, which
imports this file).  Both ends of a block of size 2 moving inward is the `d - 2` case.

| Item | Lean | Status | `#print axioms` |
|---|---|---|---|
| a moving type C robot steps one node along its link, else backward | `typeC_move` | PROVED | propext, Classical.choice, Quot.sound |
| not every link is a block link (`gcd(n,k) = 1`) | `typeC_not_all_links` | PROVED | propext, Classical.choice, Quot.sound |
| two robots at distance `d`, then `e < d`: the new interdistance is `< d` | `typeC_finish` | PROVED | propext, Classical.choice, Quot.sound |
| a type C round that moves a robot lowers the interdistance | `setup_typeC_lowers` | PROVED | propext, Classical.choice, Quot.sound |
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

open MobilityMatters.Assemble.GraphRobots

/-- The node of a robot is occupied. -/
theorem typeC_cfgOf_pos {n k : ℕ} [NeZero n] (c : Fin k → ZMod n) (i : Fin k) :
    0 < cfgOf c (c i).val := by
  unfold cfgOf ringCount
  rw [ZMod.natCast_zmod_val]
  exact Finset.card_pos.mpr ⟨i, by simp⟩

/-- Two robots at forward distance `d` (`0 < d < n`) in a tower-free placement: the interdistance
is at most `d`. -/
theorem typeC_dmin_le_of_pair (n k : ℕ) (hk : 2 ≤ k) (hkn : k < n) (c : Fin k → ZMod n)
    (hfree : ∀ x < n, cfgOf c x ≤ 1) (i₁ i₂ : Fin k) (d : ℕ) (hd0 : 0 < d) (hdn : d < n)
    (h : c i₂ = c i₁ + (d : ZMod n)) : dmin n (cfgOf c) ≤ d := by
  have hn : 0 < n := by omega
  have : NeZero n := ⟨by omega⟩
  have hkk : kk n (cfgOf c) = k := kk_cfgOf n k hn c hfree
  have hK0 : 0 < kk n (cfgOf c) := by omega
  set x := (c i₁).val with hx
  have hxn : x < n := ZMod.val_lt _
  have hxocc : x ∈ occ n (cfgOf c) := (mem_occ n _ x).mpr ⟨hxn, typeC_cfgOf_pos c i₁⟩
  obtain ⟨m, hm, hmx⟩ := List.getElem_of_mem hxocc
  have hmk : m < kk n (cfgOf c) := hm
  have hpj : pj n (cfgOf c) m = x := by
    rw [pj_eq n _ hK0 m]
    simp only [Nat.mod_eq_of_lt hmk]
    exact hmx
  by_contra hlt
  have hg := dmin_le_gap n (cfgOf c) hK0 m
  have he := between_empty n (cfgOf c) m d hd0 (by omega)
  have hfw : fw n (pj n (cfgOf c) m) d = (c i₂).val := by
    rw [hpj, h, fw, hx]
    have : (c i₁ + (d : ZMod n)) = (((c i₁).val + d : ℕ) : ZMod n) := by
      push_cast; rw [ZMod.natCast_zmod_val]
    rw [this, ZMod.val_natCast]
  rw [hfw] at he
  have := typeC_cfgOf_pos c i₂
  omega

/-- Tower-free: two robots on one node are the same robot. -/
theorem typeC_inj {n k : ℕ} [NeZero n] (c : Fin k → ZMod n) (hfree : ∀ x < n, cfgOf c x ≤ 1)
    (r r' : Fin k) (h : c r = c r') : r = r' := by
  have h1 := hfree _ (ZMod.val_lt (c r))
  unfold cfgOf ringCount at h1
  rw [ZMod.natCast_zmod_val] at h1
  exact Finset.card_le_one.mp h1 r (by simp) r' (by simp [h])

/-- A robot stands on the node of every robot index. -/
theorem typeC_robot_at {n k : ℕ} (c : Fin k → ZMod n) (hK0 : 0 < kk n (cfgOf c)) (a : ℕ) :
    ∃ r : Fin k, c r = (pj n (cfgOf c) a : ZMod n) := by
  have h := (pj_occupied n (cfgOf c) hK0 a).2
  unfold cfgOf ringCount at h
  obtain ⟨r, hr⟩ := Finset.card_pos.mp h
  exact ⟨r, (Finset.mem_filter.mp hr).2⟩

/-- Every robot has an index. -/
theorem typeC_index {n k : ℕ} [NeZero n] (c : Fin k → ZMod n) (r : Fin k) :
    ∃ a < kk n (cfgOf c), c r = (pj n (cfgOf c) a : ZMod n) := by
  have hxocc : (c r).val ∈ occ n (cfgOf c) :=
    (mem_occ n _ _).mpr ⟨ZMod.val_lt _, typeC_cfgOf_pos c r⟩
  obtain ⟨m, hm, hmx⟩ := List.getElem_of_mem hxocc
  have hmk : m < kk n (cfgOf c) := hm
  have hK0 : 0 < kk n (cfgOf c) := lt_of_le_of_lt (Nat.zero_le m) hmk
  have hpj : pj n (cfgOf c) m = (c r).val := by
    rw [pj_eq n _ hK0 m]
    simp only [Nat.mod_eq_of_lt hmk]
    exact hmx
  exact ⟨m, hmk, by rw [hpj, ZMod.natCast_zmod_val]⟩

/-- `0 < m < n` is not `0` in `ZMod n`. -/
theorem typeC_cast_ne_zero (n m : ℕ) (h0 : 0 < m) (hm : m < n) : ((m : ℕ) : ZMod n) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h
  have := Nat.le_of_dvd h0 h
  omega

/-- On a ring of more than two nodes, the two neighbours `x + 1` and `x - 1` of a node `x` differ. -/
theorem typeC_two_ne (n : ℕ) (hn : 2 < n) (x : ZMod n) : x + 1 ≠ x - 1 := by
  intro h
  have h2 : ((2 : ℕ) : ZMod n) = 0 := by
    have : ((2 : ℕ) : ZMod n) = (x + 1) - (x - 1) := by push_cast; ring
    rw [this, h, sub_self]
  exact typeC_cast_ne_zero n 2 (by norm_num) hn h2

/-- In type C a robot that moves is a leader stepping into its block: forward along its link
when it has one, else backward. -/
theorem typeC_move (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (c c' : Fin k → ZMod n) (hfree : ∀ x < n, cfgOf c x ≤ 1) (hK : kind n (cfgOf c) = .C)
    (hstep : Step (program k) n c c') (r : Fin k) (a : ℕ)
    (ha : c r = (pj n (cfgOf c) a : ZMod n)) (hmv : c' r ≠ c r) :
    c' r = if link n (cfgOf c) a then c r + 1 else c r - 1 := by
  have : NeZero n := ⟨by omega⟩
  have hn : 0 < n := by omega
  have hK0 : 0 < kk n (cfgOf c) := by rw [kk_cfgOf n k hn c hfree]; omega
  obtain ⟨b, hb⟩ : ∃ b, c' r = moveOf (program k) n c r b := by
    rcases hstep r with h | h
    · exact absurd h hmv
    · exact h
  have hP := (moveOf_spec n k hk hkn hc c (fun x hx => le_trans (hfree x hx) one_le_two) r b).2 (by rw [← hb]; exact hmv)
  rw [← hb] at hP
  unfold PlaysAt at hP
  rw [if_pos hfree] at hP
  unfold setupPlayers at hP
  rw [hK] at hP
  simp only [playersC, robots, List.mem_map, List.mem_filter, List.mem_range,
    Prod.mk.injEq] at hP
  obtain ⟨j, ⟨hj, _⟩, hx, hy⟩ := hP
  have hja : link n (cfgOf c) j = link n (cfgOf c) a := by
    apply safeC_link_congr
    apply safeC_pj_inj n _ hK0
    apply safeC_cast_inj n _ _ (pj_occupied n _ hK0 j).1 (pj_occupied n _ hK0 a).1
    rw [hx, ZMod.natCast_zmod_val, ha]
  have hcr : ((pj n (cfgOf c) j : ℕ) : ZMod n) = c r := by rw [hx, ZMod.natCast_zmod_val]
  rw [← ZMod.natCast_zmod_val (c' r), ← hy, ← hja]
  unfold inward
  split_ifs
  · rw [safeC_fw_cast, hcr, Nat.cast_one]
  · rw [safeC_bw_cast n _ _ hn, hcr, Nat.cast_one]

/-- If every link is a block link, the robots are evenly spaced, so `k ∣ n`: impossible. -/
theorem typeC_not_all_links (n k : ℕ) (hc : Nat.Coprime n k) (g : ℕ → ℕ)
    (hkk : kk n g = k) (hk0 : 0 < k) (hd0 : 0 < dmin n g) (hdn : dmin n g < n)
    (h : ∀ i, link n g i = true) : False := by
  have hK0 : 0 < kk n g := by omega
  have hgap : ∀ i, gap n g i = dmin n g := fun i => by
    have := h i
    simpa [link] using this
  have hpos : ∀ m : ℕ, (pj n g m : ZMod n) = pj n g 0 + (m : ZMod n) * (dmin n g : ZMod n) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have e := safeC_gap_cast n g hK0 m
      rw [hgap m] at e
      have e2 : (pj n g (m + 1) : ZMod n) = pj n g m + dmin n g := by rw [e]; ring
      rw [e2, ih]
      push_cast
      ring
  have e0 : pj n g k = pj n g 0 := by
    have := safeC_pj_add n g 0
    rwa [zero_add, hkk] at this
  have h1 : (pj n g 0 : ZMod n) + (k : ZMod n) * (dmin n g : ZMod n) = pj n g 0 + 0 := by
    rw [← hpos k, e0, add_zero]
  have h0 : ((k * dmin n g : ℕ) : ZMod n) = 0 := by
    push_cast
    exact add_left_cancel h1
  rw [ZMod.natCast_eq_zero_iff] at h0
  have hd : n ∣ dmin n g := Nat.Coprime.dvd_of_dvd_mul_left hc h0
  have := Nat.le_of_dvd hd0 hd
  omega

/-- Two robots at distance `d` in `c` and at distance `e < d` in the tower-free `c'`. -/
theorem typeC_finish (n k : ℕ) (hk : 2 ≤ k) (hkn : k < n) (c c' : Fin k → ZMod n)
    (hfree' : ∀ x < n, cfgOf c' x ≤ 1) (d : ℕ) (hd0 : 0 < d) (hdn : d < n)
    (r₁ r₂ : Fin k) (hcd : c r₂ = c r₁ + (d : ZMod n))
    (e : ℕ) (he : e < d) (h' : c' r₂ = c' r₁ + (e : ZMod n)) : dmin n (cfgOf c') < d := by
  have : NeZero n := ⟨by omega⟩
  have hne : r₁ ≠ r₂ := by
    rintro rfl
    have h0 : ((d : ℕ) : ZMod n) = 0 := add_left_cancel (a := c r₁) (by rw [← hcd, add_zero])
    exact typeC_cast_ne_zero n d hd0 hdn h0
  rcases Nat.eq_zero_or_pos e with rfl | he0
  · rw [Nat.cast_zero, add_zero] at h'
    exact absurd (typeC_inj c' hfree' r₂ r₁ h').symm hne
  · exact lt_of_le_of_lt (typeC_dmin_le_of_pair n k hk hkn c' hfree' r₁ r₂ e he0 (by omega) h') he

/-- A type C round that moves a robot lowers the interdistance. For `17 ≤ k < n` with `gcd(n,k) = 1`, a tower-free non-final placement `c` of type C, and a step `c → c'` of the program with `c' ≠ c` and `c'` tower-free, `dmin n (cfgOf c') < dmin n (cfgOf c)`. [Flocchini2013Ring, type C case of Thm 3.1] -/
theorem setup_typeC_lowers (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (c c' : Fin k → ZMod n) (hfree : ∀ x < n, cfgOf c x ≤ 1) (hnot : ¬ IsFinal n (cfgOf c))
    (hK : kind n (cfgOf c) = .C) (hstep : Step (program k) n c c') (hne : c' ≠ c)
    (hfree' : ∀ x < n, cfgOf c' x ≤ 1) :
    dmin n (cfgOf c') < dmin n (cfgOf c) := by
  have : NeZero n := ⟨by omega⟩
  have hn : 0 < n := by omega
  have hkk : kk n (cfgOf c) = k := kk_cfgOf n k hn c hfree
  have hK0 : 0 < kk n (cfgOf c) := by omega
  obtain ⟨hiso, -, hd2⟩ := safeC_kindC n (cfgOf c) hK
  have hdn : dmin n (cfgOf c) < n :=
    lt_of_le_of_lt (dmin_le_gap n (cfgOf c) hK0 0) (Nat.mod_lt _ hn)
  have h2n : 2 < n := by omega
  have mv : ∀ r a, c r = (pj n (cfgOf c) a : ZMod n) → c' r ≠ c r →
      c' r = if link n (cfgOf c) a then c r + 1 else c r - 1 :=
    fun r a ha hm => typeC_move n k hk hkn hc c c' hfree hK hstep r a ha hm
  have one_ne : ((1 : ℕ) : ZMod n) ≠ 0 := typeC_cast_ne_zero n 1 (by norm_num) (by omega)
  have three : ∀ r, c' r = c r ∨ c' r = c r + 1 ∨ c' r = c r - 1 := by
    intro r
    by_cases hm : c' r = c r
    · exact Or.inl hm
    · obtain ⟨a, -, ha⟩ := typeC_index c r
      have := mv r a ha hm
      split_ifs at this
      · exact Or.inr (Or.inl this)
      · exact Or.inr (Or.inr this)
  have fwd_link : ∀ r a, c r = (pj n (cfgOf c) a : ZMod n) → c' r = c r + 1 →
      link n (cfgOf c) a = true := by
    intro r a ha hf
    have hm : c' r ≠ c r := by
      rw [hf]; intro h
      exact one_ne (by rw [Nat.cast_one]; exact add_left_cancel (h.trans (add_zero _).symm))
    have := mv r a ha hm
    by_contra hl
    rw [if_neg hl, hf] at this
    exact typeC_two_ne n h2n _ this
  have bwd_link : ∀ r a, c r = (pj n (cfgOf c) a : ZMod n) → c' r = c r - 1 →
      link n (cfgOf c) a = false := by
    intro r a ha hb
    have hm : c' r ≠ c r := by
      rw [hb]; intro h
      exact one_ne (by
        rw [Nat.cast_one]
        have : (c r - 1) + 1 = c r + 1 := by rw [h]
        rw [sub_add_cancel] at this
        exact (add_left_cancel (this.symm.trans (add_zero _).symm)))
    have := mv r a ha hm
    by_contra hl
    rw [Bool.not_eq_false] at hl
    rw [if_pos hl, hb] at this
    exact typeC_two_ne n h2n _ this.symm
  have hgapd : ∀ a, link n (cfgOf c) a = true → gap n (cfgOf c) a = dmin n (cfgOf c) := by
    intro a h; simpa [link] using h
  have hnext : ∀ a, (pj n (cfgOf c) (a + 1) : ZMod n) =
      (pj n (cfgOf c) a : ZMod n) + (gap n (cfgOf c) a : ZMod n) := by
    intro a; rw [safeC_gap_cast n _ hK0 a]; ring
  have hcast1 : ((dmin n (cfgOf c) - 1 : ℕ) : ZMod n) = (dmin n (cfgOf c) : ZMod n) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hcast2 : ((dmin n (cfgOf c) - 2 : ℕ) : ZMod n) = (dmin n (cfgOf c) : ZMod n) - 2 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  -- a robot that moves
  obtain ⟨r0, hr0⟩ : ∃ r, c' r ≠ c r := by
    by_contra h; push_neg at h; exact hne (funext h)
  obtain ⟨j0, hj0, hc0⟩ := typeC_index c r0
  have hm0 := mv r0 j0 hc0 hr0
  by_cases hl0 : link n (cfgOf c) j0 = true
  · -- forward: follow the robots stepping forward until one does not
    rw [if_pos hl0] at hm0
    let P : ℕ → Prop := fun m => ∀ r, c r = (pj n (cfgOf c) (j0 + m) : ZMod n) → c' r = c r + 1
    have P0 : P 0 := by
      intro r hr
      have : r = r0 := typeC_inj c hfree r r0 (by rw [hr, hc0, add_zero])
      rw [this, hm0]
    obtain ⟨m, hPm, hPm1⟩ : ∃ m, P m ∧ ¬ P (m + 1) := by
      by_contra hno
      push_neg at hno
      have hall : ∀ m, P m := by
        intro m
        induction m with
        | zero => exact P0
        | succ m ih => exact hno m ih
      apply typeC_not_all_links n k hc (cfgOf c) hkk (by omega) (by omega) hdn
      intro i
      have e : link n (cfgOf c) i = link n (cfgOf c) (j0 + (i + kk n (cfgOf c) - j0)) := by
        apply safeC_link_congr
        rw [show j0 + (i + kk n (cfgOf c) - j0) = i + kk n (cfgOf c) by omega, Nat.add_mod_right]
      rw [e]
      obtain ⟨r, hr⟩ := typeC_robot_at c hK0 (j0 + (i + kk n (cfgOf c) - j0))
      exact fwd_link r _ hr (hall _ r hr)
    obtain ⟨r, hr⟩ := typeC_robot_at c hK0 (j0 + m)
    have hfr := hPm r hr
    have hla := fwd_link r _ hr hfr
    simp only [P, not_forall] at hPm1
    obtain ⟨r', hr', hnf⟩ := hPm1
    have hcd : c r' = c r + (dmin n (cfgOf c) : ZMod n) := by
      rw [hr', hr, show j0 + (m + 1) = j0 + m + 1 by omega, hnext, hgapd _ hla]
    rcases three r' with h' | h' | h'
    · refine typeC_finish n k (by omega) hkn c c' hfree' _ (by omega) hdn r r' hcd
        (dmin n (cfgOf c) - 1) (by omega) ?_
      rw [h', hcd, hfr, hcast1]; ring
    · exact absurd h' hnf
    · refine typeC_finish n k (by omega) hkn c c' hfree' _ (by omega) hdn r r' hcd
        (dmin n (cfgOf c) - 2) (by omega) ?_
      rw [h', hcd, hfr, hcast2]; ring
  · -- backward: the robot behind, across a block link, does not step backward
    rw [Bool.not_eq_true] at hl0
    rw [if_neg (by rw [hl0]; decide)] at hm0
    have hiso0 := hiso j0 hj0
    simp only [isolated, hl0, Bool.not_false, Bool.true_and, Bool.not_eq_false'] at hiso0
    set b := j0 + kk n (cfgOf c) - 1 with hb
    obtain ⟨r', hr'⟩ := typeC_robot_at c hK0 b
    have hcd : c r0 = c r' + (dmin n (cfgOf c) : ZMod n) := by
      rw [hc0, hr', ← hgapd b hiso0, ← hnext, show b + 1 = j0 + kk n (cfgOf c) by omega,
        safeC_pj_add]
    rcases three r' with h' | h' | h'
    · refine typeC_finish n k (by omega) hkn c c' hfree' _ (by omega) hdn r' r0 hcd
        (dmin n (cfgOf c) - 1) (by omega) ?_
      rw [hm0, hcd, h', hcast1]; ring
    · refine typeC_finish n k (by omega) hkn c c' hfree' _ (by omega) hdn r' r0 hcd
        (dmin n (cfgOf c) - 2) (by omega) ?_
      rw [hm0, hcd, h', hcast2]; ring
    · have := bwd_link r' b hr' h'
      rw [hiso0] at this
      exact absurd this (by decide)

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams
