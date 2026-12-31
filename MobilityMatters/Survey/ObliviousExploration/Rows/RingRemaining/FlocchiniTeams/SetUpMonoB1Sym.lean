module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.Rules
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpMonoA
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpSafeB1
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpLiveB1Sym

@[expose] public section

/-!
# type B1, several leaders, blocks of size ≠ 2: after a Set-Up round two robots are at distance at most the interdistance [Flocchini2013Ring Lemmas 3.1-3.5]

Subtask of hub task 2420 (FlocchiniTeams/SetUpDminMono.lean). See the brief.
[Flocchini2013Ring] Algorithmica 65(3) 2013 §3.2 pp.8-14 (Set-Up type B1, p.9; Lemmas 3.1-3.5).

Proof. Type B1 has no isolated robot and all blocks of the same size `s = bsize 0`; with
`s ≠ 2`, `s ≥ 3`. With a broken link `e` (`b1y_exists_false`) the links follow the pattern of
`b1y_pattern`: robots `e + 1, …, e + s` form a block, then the next block, and so on. In branch 3
of `playersB1` every player is in `C`, a border robot (`link j ≠ link (j - 1)`), so an interior
robot of a block never moves (a mover is a player: `moveOf_spec`).
* `s ≥ 4`: the robots `e + 2` and `e + 3` are interior, both stay, and their link has length
  `dmin`.
* `s = 3`: every player `j` has mirror distance `b1sDist j = DM` (the least over `C`). The mirror
  of `j` sits on `axis - pj j` or (when that node is empty, `idxOf` falls off the list) on `pj 0`,
  so `2 pj j` is one of `axis ± DM`, `2 pj 0 ± 2 DM` (`sb_player`). At most two nodes `p < n`
  share a value of `2 p` (`sb_three`), so at most eight nodes are player nodes (`sb_count`). Among
  the first five blocks after `e` some block has a border robot that stays (else ten border
  robots on distinct nodes would be players), and that robot and the middle robot of its block
  keep their link of length `dmin`.
No symmetry argument is needed: the bound holds whether or not `axis` is a valid axis.

| Item | Lean | Status |
|---|---|---|
| no three distinct nodes share `2 p` | `sb_three`, `sb_card` | PROVED |
| ten distinct nodes do not fit in four values of `2 p` | `sb_count` | PROVED |
| the mirror of a robot is on `axis - pj j` or on `pj 0` | `sb_mirror_cases` | PROVED |
| a branch-3 player is in `C` with mirror distance `sbDM` | `sb_mem` | PROVED |
| a node of mirror distance `D`: `2 p ∈ {axis ± D, 2 pj 0 ± 2 D}` | `sb_player` | PROVED |
| type B1, several leaders, blocks of size ≠ 2: two robots of `c'` at forward distance `d`, `0 < d ≤ dmin` | `setup_pair_B1_sym` | PROVED |

`#print axioms`: `sb_three`, `sb_card`, `sb_count`, `sb_mirror_cases`, `sb_mem`, `sb_player`,
`setup_pair_B1_sym`: `propext`, `Classical.choice`, `Quot.sound` (or a subset). This file has
no `sorry`. The hypothesis `hfree'` of the fixed statement is not needed.
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

open MobilityMatters.Assemble.GraphRobots

/-- Three distinct nodes never have the same double. -/
theorem sb_three (n p q r : ℕ) (hp : p < n) (hq : q < n) (hr : r < n) (hpq : p ≠ q)
    (hpr : p ≠ r) (hqr : q ≠ r) (e1 : 2 * ((p : ℕ) : ZMod n) = 2 * ((q : ℕ) : ZMod n))
    (e2 : 2 * ((p : ℕ) : ZMod n) = 2 * ((r : ℕ) : ZMod n)) : False := by
  have h1 : (2 * p) % n = (2 * q) % n :=
    (ZMod.natCast_eq_natCast_iff' _ _ _).mp (by push_cast; exact e1)
  have h2 : (2 * p) % n = (2 * r) % n :=
    (ZMod.natCast_eq_natCast_iff' _ _ _).mp (by push_cast; exact e2)
  rw [b1_mod_lt2 n (2 * p) (by omega), b1_mod_lt2 n (2 * q) (by omega)] at h1
  rw [b1_mod_lt2 n (2 * p) (by omega), b1_mod_lt2 n (2 * r) (by omega)] at h2
  split_ifs at h1 h2 <;> omega

/-- The nodes `p < n` with `2 p = A`. -/
def sbS (n : ℕ) (A : ZMod n) : Finset ℕ :=
  (Finset.range n).filter fun p => 2 * ((p : ℕ) : ZMod n) = A

theorem sb_card (n : ℕ) (A : ZMod n) : (sbS n A).card ≤ 2 := by
  by_contra h
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp (by omega : 2 < (sbS n A).card)
  simp only [sbS, Finset.mem_filter, Finset.mem_range] at ha hb hc
  exact sb_three n a b c ha.1 hb.1 hc.1 hab hac hbc (ha.2.trans hb.2.symm)
    (ha.2.trans hc.2.symm)

/-- Ten distinct nodes do not fit in four values of `2 p`. -/
theorem sb_count (n : ℕ) (A1 A2 A3 A4 : ZMod n) (f : Fin 10 → ℕ)
    (hf : Function.Injective f) (hlt : ∀ i, f i < n)
    (hA : ∀ i, 2 * ((f i : ℕ) : ZMod n) = A1 ∨ 2 * ((f i : ℕ) : ZMod n) = A2 ∨
      2 * ((f i : ℕ) : ZMod n) = A3 ∨ 2 * ((f i : ℕ) : ZMod n) = A4) : False := by
  have hsub : Finset.univ.image f ⊆ sbS n A1 ∪ sbS n A2 ∪ sbS n A3 ∪ sbS n A4 := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    simp only [sbS, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    rcases hA i with h | h | h | h <;> simp [hlt i, h]
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin] at h1
  have h2 := Finset.card_union_le (sbS n A1 ∪ sbS n A2 ∪ sbS n A3) (sbS n A4)
  have h3 := Finset.card_union_le (sbS n A1 ∪ sbS n A2) (sbS n A3)
  have h4 := Finset.card_union_le (sbS n A1) (sbS n A2)
  have := sb_card n A1
  have := sb_card n A2
  have := sb_card n A3
  have := sb_card n A4
  omega

/-- The mirror of robot `i` sits on `axis - pj i`, or (when that node is empty) on `pj 0`. -/
theorem sb_mirror_cases (n : ℕ) [NeZero n] (g : ℕ → ℕ) (hK : 0 < kk n g) (i : ℕ) :
    ((pj n g (mirror n g i) : ℕ) : ZMod n) = (axis n g : ZMod n) - pj n g i ∨
      pj n g (mirror n g i) = pj n g 0 := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  unfold mirror
  by_cases hmem : bw n (axis n g) (pj n g i) ∈ occ n g
  · left
    have hlt : (occ n g).idxOf (bw n (axis n g) (pj n g i)) < kk n g :=
      List.idxOf_lt_length_of_mem hmem
    have hpj : pj n g ((occ n g).idxOf (bw n (axis n g) (pj n g i))) =
        bw n (axis n g) (pj n g i) := by
      rw [pj_eq n g hK]
      simp only [Nat.mod_eq_of_lt hlt]
      exact List.getElem_idxOf hlt
    rw [hpj, b1s_bw_cast _ _ _ hn]
  · right
    rw [List.idxOf_eq_length hmem]
    unfold pj kk
    simp

/-- The least mirror distance over `C` (branch 3 of `playersB1`). -/
def sbDM (n : ℕ) (g : ℕ → ℕ) : ℕ :=
  (((robots n g).filter (b1sC n g)).map (b1sDist n g)).foldr min n

/-- A player of branch 3 of `playersB1` is a robot of `C` with mirror distance `sbDM`. -/
theorem sb_mem (n : ℕ) (g : ℕ → ℕ)
    (hL : ((robots n g).filter (leader n g)).length ≠ 1) (h2 : bsize n g 0 ≠ 2) (x y : ℕ)
    (hm : (x, y) ∈ playersB1 n g) :
    ∃ a < kk n g, pj n g a = x ∧ b1sC n g a = true ∧ b1sDist n g a = sbDM n g := by
  unfold playersB1 at hm
  simp only [hL, h2, ↓reduceIte] at hm
  obtain ⟨a, ha, hea⟩ := List.mem_map.mp hm
  rw [List.mem_filter] at ha
  have haC := List.mem_filter.mp ha.1
  have halt : a < kk n g := by simpa [robots] using haC.1
  simp only [Prod.mk.injEq] at hea
  exact ⟨a, halt, hea.1, haC.2, beq_iff_eq.mp ha.2⟩

/-- A robot of mirror distance `D`: twice its node is `axis ± D` or `2 pj 0 ± 2 D`. -/
theorem sb_player (n : ℕ) [NeZero n] (g : ℕ → ℕ) (hK : 0 < kk n g) (a D : ℕ)
    (hd : b1sDist n g a = D) :
    2 * ((pj n g a : ℕ) : ZMod n) = (axis n g : ZMod n) - D ∨
      2 * ((pj n g a : ℕ) : ZMod n) = (axis n g : ZMod n) + D ∨
      2 * ((pj n g a : ℕ) : ZMod n) = 2 * ((pj n g 0 : ℕ) : ZMod n) - 2 * D ∨
      2 * ((pj n g a : ℕ) : ZMod n) = 2 * ((pj n g 0 : ℕ) : ZMod n) + 2 * D := by
  have hp := (pj_occupied n g hK a).1
  have hm := (pj_occupied n g hK (mirror n g a)).1
  unfold b1sDist at hd
  rw [b1s_subval n _ _ hm hp, b1s_subval n _ _ hp hm] at hd
  have hD : ((pj n g (mirror n g a) : ℕ) : ZMod n) - ((pj n g a : ℕ) : ZMod n) = D ∨
      ((pj n g a : ℕ) : ZMod n) - ((pj n g (mirror n g a) : ℕ) : ZMod n) = D := by
    rcases min_choice (((pj n g (mirror n g a) : ℕ) : ZMod n) - ((pj n g a : ℕ) : ZMod n)).val
        (((pj n g a : ℕ) : ZMod n) - ((pj n g (mirror n g a) : ℕ) : ZMod n)).val with h | h <;>
      rw [h] at hd
    · left; rw [← hd, ZMod.natCast_zmod_val]
    · right; rw [← hd, ZMod.natCast_zmod_val]
  rcases sb_mirror_cases n g hK a with hmc | hmc
  · rw [hmc] at hD
    rcases hD with h | h
    · left; linear_combination -h
    · right; left; linear_combination h
  · rw [hmc] at hD
    rcases hD with h | h
    · right; right; left; linear_combination -2 * h
    · right; right; right; linear_combination 2 * h

theorem setup_pair_B1_sym (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (c c' : Fin k → ZMod n) (hfree : ∀ x < n, cfgOf c x ≤ 1) (hK : kind n (cfgOf c) = .B1)
    (hL : ((robots n (cfgOf c)).filter (leader n (cfgOf c))).length ≠ 1)
    (h2 : bsize n (cfgOf c) 0 ≠ 2)
    (hstep : Step (program k) n c c') (hfree' : ∀ x < n, cfgOf c' x ≤ 1) :
    ∃ (i₁ i₂ : Fin k) (d : ℕ), 0 < d ∧ d ≤ dmin n (cfgOf c) ∧ c' i₂ = c' i₁ + (d : ZMod n) := by
  clear hfree'
  have hn : 0 < n := by omega
  have : NeZero n := ⟨by omega⟩
  set g := cfgOf c with hg
  have hkk : kk n g = k := kk_cfgOf n k hn c hfree
  have hK0 : 0 < kk n g := by omega
  have hbs := b1s_kind n g hK
  -- no isolated robot
  have hiso0 : ∀ i < kk n g, isolated n g i = false := by
    have hK' := hK
    unfold kind at hK'
    split_ifs at hK' with c1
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
  -- the pattern of links after a broken link `e`
  obtain ⟨e, he, hef⟩ := b1y_exists_false n k hc g hkk (by omega)
  obtain ⟨hs2, -, hpat⟩ := b1y_pattern n g hK0 (bsize n g 0) e hef hiso hbs
  have hlk : ∀ t, (t + 1) % bsize n g 0 ≠ 0 → link n g (e + 1 + t) = true := by
    intro t ht
    cases h : link n g (e + 1 + t)
    · exact absurd ((hpat t).mp h) ht
    · rfl
  -- the robots `e + 1, e + 2, …`
  obtain ⟨P, hP⟩ : ∃ P : ℕ → ℕ, ∀ a, P a = pj n g (e + 1 + a) := ⟨_, fun _ => rfl⟩
  have hPn : ∀ a, P a < n := fun a => by rw [hP]; exact (pj_occupied n g hK0 _).1
  have hPocc : ∀ a, 0 < g (P a) := fun a => by rw [hP]; exact (pj_occupied n g hK0 _).2
  have hd : ∀ a b, a < 16 → b < 16 → a ≠ b → P a ≠ P b := by
    intro a b ha hb hab h
    rw [hP, hP, ← b1_pj_mod' n g (e + 1 + a), ← b1_pj_mod' n g (e + 1 + b)] at h
    have := b1s_pj_inj n g hK0 _ _ (Nat.mod_lt _ hK0) (Nat.mod_lt _ hK0) h
    rw [b1_mod_lt2 (kk n g) (e + 1 + a) (by omega),
      b1_mod_lt2 (kk n g) (e + 1 + b) (by omega)] at this
    split_ifs at this <;> omega
  have hval : ∀ i a, c i = ((P a : ℕ) : ZMod n) → (c i).val = P a := by
    intro i a h
    rw [h, ZMod.val_natCast, Nat.mod_eq_of_lt (hPn a)]
  -- a robot that moves is a player
  have hpl : ∀ i, c' i ≠ c i → ∃ y, ((c i).val, y) ∈ playersB1 n g := by
    intro i hne
    rcases hstep i with h | ⟨b, h⟩
    · exact absurd h hne
    · rw [h] at hne
      have hp := (moveOf_spec n k hk hkn hc c
        (fun x hx => le_trans (hfree x hx) (by omega)) i b).2 hne
      unfold PlaysAt at hp
      split_ifs at hp with hcond
      swap
      · exact absurd hfree hcond
      unfold setupPlayers at hp
      rw [hK] at hp
      exact ⟨_, hp⟩
  -- a link with no mover keeps its length
  have hdone : ∀ a, link n g (e + 1 + a) = true →
      (∀ i, (c i = ((P a : ℕ) : ZMod n) ∨ c i = ((P (a + 1) : ℕ) : ZMod n)) → c' i = c i) →
      ∃ (i₁ i₂ : Fin k) (d : ℕ), 0 < d ∧ d ≤ dmin n g ∧ c' i₂ = c' i₁ + (d : ZMod n) := by
    intro a hla hst
    obtain ⟨i₁, hi₁⟩ := exists_robot n k c _ (hPocc a)
    obtain ⟨i₂, hi₂⟩ := exists_robot n k c _ (hPocc (a + 1))
    have hgap : gap n g (e + 1 + a) = dmin n g := by simpa [link] using hla
    refine ⟨i₁, i₂, dmin n g, one_le_dmin n g (by omega) (by omega), le_refl _, ?_⟩
    rw [hst i₂ (Or.inr hi₂), hst i₁ (Or.inl hi₁), hi₁, hi₂, ← hgap, hP, hP]
    have ha := (pj_occupied n g hK0 (e + 1 + a)).1
    unfold gap
    rw [show e + 1 + (a + 1) = e + 1 + a + 1 by omega, ZMod.natCast_mod, Nat.cast_sub (by omega),
      Nat.cast_add, ZMod.natCast_self]
    ring
  -- a robot between two links never moves
  have hint : ∀ a, a < 15 → link n g (e + 1 + a) = true → link n g (e + 1 + (a + 1)) = true →
      ∀ i, c i = ((P (a + 1) : ℕ) : ZMod n) → c' i = c i := by
    intro a ha l1 l2 i hi
    by_contra hne
    obtain ⟨y, hy⟩ := hpl i hne
    obtain ⟨a', ha', hpa, hC, -⟩ := sb_mem n g hL h2 _ _ hy
    rw [hval i _ hi, hP, ← b1_pj_mod' n g (e + 1 + (a + 1))] at hpa
    have hia := b1s_pj_inj n g hK0 _ _ ha' (Nat.mod_lt _ hK0) hpa
    have e1 : link n g a' = link n g (e + 1 + (a + 1)) :=
      b1s_link_congr n g _ _ (by rw [hia, Nat.mod_mod])
    have e2 : link n g (a' + kk n g - 1) = link n g (e + 1 + a) :=
      b1s_link_congr n g _ _ (by
        rw [hia, b1s_mod_pred _ _ hK0,
          show e + 1 + (a + 1) + kk n g - 1 = e + 1 + a + kk n g by omega, Nat.add_mod_right])
    unfold b1sC at hC
    rw [e1, e2, l1, l2] at hC
    simp at hC
  rcases Nat.lt_or_ge 3 (bsize n g 0) with hs4 | hs3
  · -- blocks of size `≥ 4`: the link between the interior robots `e + 2`, `e + 3`
    have l0 := hlk 0 (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
    have l1 := hlk 1 (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
    have l2 := hlk 2 (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
    have m1 := hint 0 (by omega) l0 l1
    have m2 := hint 1 (by omega) l1 l2
    exact hdone 1 l1 (fun i hi => hi.elim (m1 i) (m2 i))
  · -- blocks of size `3`
    have hs : bsize n g 0 = 3 := by omega
    by_contra hgoal
    have hmov : ∀ t < 5, (∃ i, c i = ((P (3 * t) : ℕ) : ZMod n) ∧ c' i ≠ c i) ∧
        (∃ i, c i = ((P (3 * t + 1 + 1) : ℕ) : ZMod n) ∧ c' i ≠ c i) := by
      intro t ht
      have l0 := hlk (3 * t) (by rw [hs]; omega)
      have l1 := hlk (3 * t + 1) (by rw [hs]; omega)
      have mid := hint (3 * t) (by omega) l0 l1
      constructor
      · by_contra hno
        push Not at hno
        exact hgoal (hdone (3 * t) l0 (fun i hi => hi.elim (hno i) (mid i)))
      · by_contra hno
        push Not at hno
        exact hgoal (hdone (3 * t + 1) l1 (fun i hi => hi.elim (mid i) (hno i)))
    have hQ : ∀ a i, c i = ((P a : ℕ) : ZMod n) → c' i ≠ c i →
        2 * ((P a : ℕ) : ZMod n) = (axis n g : ZMod n) - (sbDM n g : ℕ) ∨
          2 * ((P a : ℕ) : ZMod n) = (axis n g : ZMod n) + (sbDM n g : ℕ) ∨
          2 * ((P a : ℕ) : ZMod n) = 2 * ((pj n g 0 : ℕ) : ZMod n) - 2 * (sbDM n g : ℕ) ∨
          2 * ((P a : ℕ) : ZMod n) = 2 * ((pj n g 0 : ℕ) : ZMod n) + 2 * (sbDM n g : ℕ) := by
      intro a i hi hne
      obtain ⟨y, hy⟩ := hpl i hne
      obtain ⟨a', -, hpa, -, hdist⟩ := sb_mem n g hL h2 _ _ hy
      have := sb_player n g hK0 a' _ hdist
      rw [hpa, hval i a hi] at this
      exact this
    refine sb_count n ((axis n g : ZMod n) - (sbDM n g : ℕ)) ((axis n g : ZMod n) + (sbDM n g : ℕ))
      (2 * ((pj n g 0 : ℕ) : ZMod n) - 2 * (sbDM n g : ℕ))
      (2 * ((pj n g 0 : ℕ) : ZMod n) + 2 * (sbDM n g : ℕ))
      (fun b : Fin 10 => P (3 * (b.val / 2) + 2 * (b.val % 2))) ?_ (fun b => hPn _) ?_
    · intro b b' h
      dsimp only at h
      have := b.isLt
      have := b'.isLt
      apply Fin.ext
      by_contra hne
      exact hd _ _ (by omega) (by omega) (by omega) h
    · intro b
      have hb := b.isLt
      rcases Nat.mod_two_eq_zero_or_one b.val with h0 | h1
      · obtain ⟨i, hi, hm⟩ := (hmov (b.val / 2) (by omega)).1
        rw [show 3 * (b.val / 2) + 2 * (b.val % 2) = 3 * (b.val / 2) by omega]
        exact hQ _ i hi hm
      · obtain ⟨i, hi, hm⟩ := (hmov (b.val / 2) (by omega)).2
        rw [show 3 * (b.val / 2) + 2 * (b.val % 2) = 3 * (b.val / 2) + 1 + 1 by omega]
        exact hQ _ i hi hm

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams
