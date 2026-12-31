module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.Rules
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpMonoA
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpB1Pairs
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpSafeB1
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpLiveB1Pairs

@[expose] public section

/-!
# type B1, several leaders, blocks of size 2: after a Set-Up round two robots are at distance at most the interdistance [Flocchini2013Ring Lemmas 3.1-3.5]

Subtask of hub task 2420 (FlocchiniTeams/SetUpDminMono.lean). See the brief.
[Flocchini2013Ring] Algorithmica 65(3) 2013 §3.2 pp.8-14 (Set-Up type B1, p.9; Lemmas 3.1-3.5).

Proof. In branch 2 of `playersB1` (not exactly one leader, blocks of size 2) every player is a
robot of `Q` of minimal view, so any two players have equal views (`b1m_view`). Three robots on
distinct nodes never share a view (`b1m_three`): each view is the forward or the backward
occupancy sequence, two of the three agree in kind, and equal forward (backward) sequences of two
nodes give a rotation fixing the configuration, excluded by `rotation_eq_zero` (`b1m_two`).
Every block has size 2, so links alternate (`link (x + 1) = !link x`); with `gap j0 = dmin`
(`dmin_attained`) the robots `j0, j0 + 2, j0 + 4` start blocks (links). The six robots
`j0, …, j0 + 5` sit on distinct nodes (`k ≥ 17`). If each of the three blocks had a mover (a
mover is a player: `moveOf_spec`), three players on distinct nodes would share a view. So both
robots of one block stay, at forward distance `gap = dmin`.

| Item | Lean | Status |
|---|---|---|
| equal forward or backward sequences of two distinct nodes: impossible | `b1m_two` | PROVED |
| three distinct nodes never share a view | `b1m_three` | PROVED |
| branch 2 of `playersB1`: all players have the same view | `b1m_view` | PROVED |
| type B1, several leaders, blocks of size 2: two robots of `c'` at forward distance `d`, `0 < d ≤ dmin` | `setup_pair_B1_pairs` | PROVED |

`#print axioms`: `b1m_two`, `b1m_three`: `propext`, `Classical.choice`, `Quot.sound`; `b1m_view`: `propext`, `Quot.sound`.
`setup_pair_B1_pairs`: `propext`, `Classical.choice`, `Quot.sound` (hub build, 5 Dec 2026, after
`moveOf_spec` in Reading.lean became sorry-free). This file has no `sorry`.
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

open MobilityMatters.Assemble.GraphRobots

/-- Two distinct nodes never have equal forward, or equal backward, occupancy sequences. -/
theorem b1m_two (n k : ℕ) [NeZero n] (hc : Nat.Coprime n k) (cnt : ZMod n → ℕ)
    (hsum : ∑ x, cnt x = k) (g : ℕ → ℕ) (hg : ∀ x, g x = cnt x) (h1 : ∀ y, cnt y ≤ 1)
    (p q : ℕ) (hp : p < n) (hq : q < n) (hpq : p ≠ q)
    (h : seqF n g p = seqF n g q ∨ seqB n g p = seqB n g q) : False := by
  apply hpq
  have hr : (q : ZMod n) - p = 0 := by
    apply rotation_eq_zero hc cnt hsum
    intro x
    rcases h with h | h
    · have := b1p_seqF cnt g hg h1 p q h (x - p)
      rw [show (p : ZMod n) + (x - p) = x by abel,
        show (q : ZMod n) + (x - p) = x + ((q : ZMod n) - p) by abel] at this
      exact this.symm
    · have := b1p_seqB cnt g hg h1 p q h (p - x)
      rw [show (p : ZMod n) - (p - x) = x by abel,
        show (q : ZMod n) - (p - x) = x + ((q : ZMod n) - p) by abel] at this
      exact this.symm
  exact (b1p_natCast_inj hq hp (sub_eq_zero.mp hr)).symm

/-- Three distinct nodes never share a view. -/
theorem b1m_three (n k : ℕ) [NeZero n] (hc : Nat.Coprime n k) (cnt : ZMod n → ℕ)
    (hsum : ∑ x, cnt x = k) (g : ℕ → ℕ) (hg : ∀ x, g x = cnt x) (h1 : ∀ y, cnt y ≤ 1)
    (p q r : ℕ) (hp : p < n) (hq : q < n) (hr : r < n) (hpq : p ≠ q) (hpr : p ≠ r)
    (hqr : q ≠ r) (e1 : viewAt n g p = viewAt n g q) (e2 : viewAt n g p = viewAt n g r) :
    False := by
  have e3 : viewAt n g q = viewAt n g r := e1.symm.trans e2
  have two := b1m_two n k hc cnt hsum g hg h1
  rcases b1p_viewAt_cases n g p with vp | vp <;> rcases b1p_viewAt_cases n g q with vq | vq <;>
    rcases b1p_viewAt_cases n g r with vr | vr <;>
    rw [vp, vq] at e1 <;> rw [vp, vr] at e2 <;> rw [vq, vr] at e3 <;>
    first
    | exact two p q hp hq hpq (Or.inl e1)
    | exact two p q hp hq hpq (Or.inr e1)
    | exact two p r hp hr hpr (Or.inl e2)
    | exact two p r hp hr hpr (Or.inr e2)
    | exact two q r hq hr hqr (Or.inl e3)
    | exact two q r hq hr hqr (Or.inr e3)

/-- Branch 2 of `playersB1` (not exactly one leader, blocks of size 2): any two players have the
same view. -/
theorem b1m_view (n : ℕ) (g : ℕ → ℕ)
    (hL : ((robots n g).filter (leader n g)).length ≠ 1) (h2 : bsize n g 0 = 2)
    (x y x' y' : ℕ) (hm : (x, y) ∈ playersB1 n g) (hm' : (x', y') ∈ playersB1 n g) :
    viewAt n g x = viewAt n g x' := by
  unfold playersB1 at hm hm'
  simp only [hL, h2, ↓reduceIte] at hm hm'
  obtain ⟨a, ha, hea⟩ := List.mem_map.mp hm
  obtain ⟨b, hb, heb⟩ := List.mem_map.mp hm'
  simp only [Prod.mk.injEq] at hea heb
  rw [List.mem_filter] at ha hb
  have v1 := (List.all_eq_true.mp ha.2) b hb.1
  have v2 := (List.all_eq_true.mp hb.2) a ha.1
  rw [← hea.1, ← heb.1]
  exact b1p_lexLe_antisymm _ _ v1 v2

theorem setup_pair_B1_pairs (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (c c' : Fin k → ZMod n) (hfree : ∀ x < n, cfgOf c x ≤ 1) (hK : kind n (cfgOf c) = .B1)
    (hL : ((robots n (cfgOf c)).filter (leader n (cfgOf c))).length ≠ 1)
    (h2 : bsize n (cfgOf c) 0 = 2)
    (hstep : Step (program k) n c c') (hfree' : ∀ x < n, cfgOf c' x ≤ 1) :
    ∃ (i₁ i₂ : Fin k) (d : ℕ), 0 < d ∧ d ≤ dmin n (cfgOf c) ∧ c' i₂ = c' i₁ + (d : ZMod n) := by
  clear hfree'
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
  set g := cfgOf c with hg
  have hkk : kk n g = k := kk_cfgOf n k hn c hfree
  have hK0 : 0 < kk n g := by omega
  -- links alternate: every block has two robots
  have hbs := b1s_kind n g hK
  have halt : ∀ i < kk n g, link n g (i + kk n g - 1) = !link n g i := by
    intro i hi
    have hb : bsize n g i = 2 := (hbs i hi).trans h2
    unfold bsize at hb
    cases hli : link n g i <;> cases hlp : link n g (i + kk n g - 1)
    · exfalso
      rw [b1q_fwd_zero n g i hK0 hli, b1q_bwd_zero n g i hK0 hlp] at hb
      omega
    · rfl
    · rfl
    · exfalso
      have a := b1q_fwd_pos n g i hK0 hli
      have b := b1q_bwd_pos n g i hK0 hlp
      omega
  have hstep2 : ∀ x, link n g (x + 1) = !link n g x := by
    intro x
    have e := halt _ (Nat.mod_lt (x + 1) hK0)
    have e1 : ((x + 1) % kk n g + kk n g - 1) % kk n g = x % kk n g := by
      rw [b1s_mod_pred _ _ hK0, show x + 1 + kk n g - 1 = x + kk n g by omega, Nat.add_mod_right]
    rw [b1s_link_congr n g _ x e1, b1s_link_congr n g ((x + 1) % kk n g) (x + 1)
      (Nat.mod_mod _ _)] at e
    rw [e, Bool.not_not]
  -- a link of length `dmin` and the next two links
  obtain ⟨j0, hj0, hjd⟩ := dmin_attained n g hn hK0
  have hl0 : link n g j0 = true := by simp [link, hjd]
  have hl2 : link n g (j0 + 2) = true := by
    have a1 := hstep2 j0
    have a2 := hstep2 (j0 + 1)
    rw [hl0] at a1
    rw [a1] at a2
    simpa using a2
  have hl4 : link n g (j0 + 4) = true := by
    have a1 := hstep2 (j0 + 2)
    have a2 := hstep2 (j0 + 2 + 1)
    rw [hl2] at a1
    rw [a1] at a2
    simpa using a2
  -- the six robots `j0, …, j0 + 5`
  obtain ⟨P, hP⟩ : ∃ P : ℕ → ℕ, ∀ a, P a = pj n g (j0 + a) := ⟨_, fun _ => rfl⟩
  have hPn : ∀ a, P a < n := fun a => by rw [hP]; exact (pj_occupied n g hK0 _).1
  have hPocc : ∀ a, 0 < g (P a) := fun a => by rw [hP]; exact (pj_occupied n g hK0 _).2
  have hd : ∀ a b, a < 6 → b < 6 → a ≠ b → P a ≠ P b := by
    intro a b ha hb hab h
    rw [hP, hP, ← b1_pj_mod' n g (j0 + a), ← b1_pj_mod' n g (j0 + b)] at h
    have := b1p_pj_inj n g hK0 _ _ (Nat.mod_lt _ hK0) (Nat.mod_lt _ hK0) h
    rw [b1_mod_lt2 (kk n g) (j0 + a) (by omega), b1_mod_lt2 (kk n g) (j0 + b) (by omega)] at this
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
  -- a block with no mover keeps its link
  have hdone : ∀ a, link n g (j0 + a) = true →
      (∀ i, (c i = ((P a : ℕ) : ZMod n) ∨ c i = ((P (a + 1) : ℕ) : ZMod n)) → c' i = c i) →
      ∃ (i₁ i₂ : Fin k) (d : ℕ), 0 < d ∧ d ≤ dmin n g ∧ c' i₂ = c' i₁ + (d : ZMod n) := by
    intro a hla hst
    obtain ⟨i₁, hi₁⟩ := exists_robot n k c _ (hPocc a)
    obtain ⟨i₂, hi₂⟩ := exists_robot n k c _ (hPocc (a + 1))
    have hgap : gap n g (j0 + a) = dmin n g := by simpa [link] using hla
    refine ⟨i₁, i₂, dmin n g, one_le_dmin n g (by omega) (by omega), le_refl _, ?_⟩
    rw [hst i₂ (Or.inr hi₂), hst i₁ (Or.inl hi₁), hi₁, hi₂, ← hgap, hP, hP]
    have ha := (pj_occupied n g hK0 (j0 + a)).1
    unfold gap
    rw [show j0 + (a + 1) = j0 + a + 1 by omega, ZMod.natCast_mod, Nat.cast_sub (by omega),
      Nat.cast_add, ZMod.natCast_self]
    ring
  by_cases s0 : ∀ i, (c i = ((P 0 : ℕ) : ZMod n) ∨ c i = ((P 1 : ℕ) : ZMod n)) → c' i = c i
  · exact hdone 0 (by simpa using hl0) s0
  by_cases s2 : ∀ i, (c i = ((P 2 : ℕ) : ZMod n) ∨ c i = ((P 3 : ℕ) : ZMod n)) → c' i = c i
  · exact hdone 2 hl2 s2
  by_cases s4 : ∀ i, (c i = ((P 4 : ℕ) : ZMod n) ∨ c i = ((P 5 : ℕ) : ZMod n)) → c' i = c i
  · exact hdone 4 hl4 s4
  exfalso
  push Not at s0 s2 s4
  obtain ⟨i0, hp0, hm0⟩ := s0
  obtain ⟨i2, hp2, hm2⟩ := s2
  obtain ⟨i4, hp4, hm4⟩ := s4
  obtain ⟨y0, hy0⟩ := hpl i0 hm0
  obtain ⟨y2, hy2⟩ := hpl i2 hm2
  obtain ⟨y4, hy4⟩ := hpl i4 hm4
  have hv1 := b1m_view n g hL h2 _ _ _ _ hy0 hy2
  have hv2 := b1m_view n g hL h2 _ _ _ _ hy0 hy4
  apply b1m_three n k hc (ringCount c) hsum g (fun _ => rfl) h1 (c i0).val (c i2).val (c i4).val
    (ZMod.val_lt _) (ZMod.val_lt _) (ZMod.val_lt _) ?_ ?_ ?_ hv1 hv2
  · rcases hp0 with h | h <;> rcases hp2 with h' | h' <;> rw [hval _ _ h, hval _ _ h'] <;>
      exact hd _ _ (by omega) (by omega) (by omega)
  · rcases hp0 with h | h <;> rcases hp4 with h' | h' <;> rw [hval _ _ h, hval _ _ h'] <;>
      exact hd _ _ (by omega) (by omega) (by omega)
  · rcases hp2 with h | h <;> rcases hp4 with h' | h' <;> rw [hval _ _ h, hval _ _ h'] <;>
      exact hd _ _ (by omega) (by omega) (by omega)

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams
