module

public import MobilityMatters.Survey.Dispersion.DynRingChains

@[expose] public section

/-!
# One round of `VP-1-Interval-Chain` (11 Nov 2026)

Lemma 4 of the plan of `proof/dispersion-dynamics.md` §9, abstract: agents at positions `p` on a ring
`(V, f, g)` with pairwise distinct keys; `W x` the number of agents at `x`; `Ed u` the edge `u – f u`
present.  The rule of [Agarwalla2018DynamicRings] (`dirOf`): a singleton inside a good clockwise
chain moves clockwise, else inside a good anticlockwise chain whose multinode is in no good
clockwise chain moves anticlockwise; the least agent of a multinode moves clockwise if its node
starts a good clockwise chain, else anticlockwise if it starts a good anticlockwise chain; every
other agent stays.  A move through an absent edge fails (`next`).

* dispersed agents stay (`next_of_disp`);
* no occupied node is emptied (`keep`);
* with a multinode and a hole, and at most one missing edge, a hole is filled (`fill`).
-/

namespace MobilityMatters.Survey.Dispersion.DynRingRound

open Function MobilityMatters.Survey.Dispersion.DynRingChains

/-- A direction of the ring. -/
inductive Dir | stay | cw | ccw
  deriving DecidableEq

section round

variable {V : Type} (f g : V → V) (Ed : V → Prop) {k : ℕ} (p : Fin k → V) (key : Fin k → ℕ)

/-- The number of agents at `x`. -/
noncomputable def cnt (x : V) : ℕ := by
  classical
  exact (Finset.univ.filter fun i => p i = x).card

/-- The agent has the least key at its node. -/
def IsLeast (i : Fin k) : Prop := ∀ j, p j = p i → key i ≤ key j

/-- **The rule** of `VP-1-Interval-Chain`. -/
noncomputable def dirOf (i : Fin k) : Dir := by
  classical
  exact
    if cnt p (p i) = 1 then
      (if InCw f g (cnt p) Ed (p i) then .cw
       else if InAcw f g (cnt p) Ed (p i) then .ccw else .stay)
    else if 2 ≤ cnt p (p i) ∧ IsLeast p key i then
      (if ∃ d, GoodCw f (cnt p) Ed (p i) d then .cw
       else if ∃ d, GoodAcw g (cnt p) Ed (p i) d then .ccw else .stay)
    else .stay

/-- **The move**: through a present edge, otherwise the agent stays. -/
noncomputable def next (i : Fin k) : V := by
  classical
  exact match dirOf f g Ed p key i with
    | .cw => if Ed (p i) then f (p i) else p i
    | .ccw => if Ed (g (p i)) then g (p i) else p i
    | .stay => p i

/-! ### Counting -/

theorem cnt_pos (i : Fin k) : 1 ≤ cnt p (p i) := by
  classical
  unfold cnt
  exact Finset.card_pos.2 ⟨i, by simp⟩

theorem cnt_one {x : V} (h : cnt p x = 1) {i j : Fin k} (hi : p i = x) (hj : p j = x) : i = j := by
  classical
  unfold cnt at h
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h
  have hi' : i ∈ Finset.univ.filter fun i => p i = x := by simp [hi]
  have hj' : j ∈ Finset.univ.filter fun i => p i = x := by simp [hj]
  rw [ha, Finset.mem_singleton] at hi' hj'
  exact hi'.trans hj'.symm

theorem cnt_two {x : V} (h : 2 ≤ cnt p x) : ∃ i j, i ≠ j ∧ p i = x ∧ p j = x := by
  classical
  unfold cnt at h
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1 h
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
  exact ⟨i, j, hij, hi, hj⟩

theorem cnt_zero {x : V} (h : cnt p x = 0) (i : Fin k) : p i ≠ x := by
  classical
  unfold cnt at h
  intro hi
  have : i ∈ Finset.univ.filter fun i => p i = x := by simp [hi]
  rw [Finset.card_eq_zero.1 h] at this
  exact absurd this (Finset.notMem_empty _)

theorem exists_agent {x : V} (h : 1 ≤ cnt p x) : ∃ i, p i = x := by
  classical
  unfold cnt at h
  obtain ⟨i, hi⟩ := Finset.card_pos.1 h
  exact ⟨i, by simpa using hi⟩

theorem exists_least {x : V} (h : 1 ≤ cnt p x) : ∃ j, p j = x ∧ IsLeast p key j := by
  classical
  unfold cnt at h
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image _ key (Finset.card_pos.1 h)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj hmin
  exact ⟨j, hj, fun i hi => hmin i (hi.trans hj)⟩

/-! ### The rule -/

theorem dir_single_cw {i : Fin k} (h1 : cnt p (p i) = 1) (h : InCw f g (cnt p) Ed (p i)) :
    dirOf f g Ed p key i = .cw := by
  unfold dirOf; simp [h1, h]

theorem dir_single_ccw {i : Fin k} (h1 : cnt p (p i) = 1) (h : ¬ InCw f g (cnt p) Ed (p i))
    (h' : InAcw f g (cnt p) Ed (p i)) : dirOf f g Ed p key i = .ccw := by
  unfold dirOf; simp [h1, h, h']

theorem dir_multi_cw {i : Fin k} (h2 : 2 ≤ cnt p (p i)) (hl : IsLeast p key i)
    (h : ∃ d, GoodCw f (cnt p) Ed (p i) d) : dirOf f g Ed p key i = .cw := by
  unfold dirOf
  rw [ite_eq_right (by omega), ite_eq_left ⟨h2, hl⟩, ite_eq_left h]

theorem dir_multi_ccw {i : Fin k} (h2 : 2 ≤ cnt p (p i)) (hl : IsLeast p key i)
    (h : ¬ ∃ d, GoodCw f (cnt p) Ed (p i) d) (h' : ∃ d, GoodAcw g (cnt p) Ed (p i) d) :
    dirOf f g Ed p key i = .ccw := by
  unfold dirOf
  rw [ite_eq_right (by omega), ite_eq_left ⟨h2, hl⟩, ite_eq_right h, ite_eq_left h']

theorem dir_notLeast {i : Fin k} (h2 : 2 ≤ cnt p (p i)) (hl : ¬ IsLeast p key i) :
    dirOf f g Ed p key i = .stay := by
  unfold dirOf
  rw [ite_eq_right (by omega), ite_eq_right (fun h => hl h.2)]

theorem next_cw {i : Fin k} (h : dirOf f g Ed p key i = .cw) (he : Ed (p i)) :
    next f g Ed p key i = f (p i) := by
  unfold next; simp [h, he]

theorem next_ccw {i : Fin k} (h : dirOf f g Ed p key i = .ccw) (he : Ed (g (p i))) :
    next f g Ed p key i = g (p i) := by
  unfold next; simp [h, he]

theorem next_stay {i : Fin k} (h : dirOf f g Ed p key i = .stay) : next f g Ed p key i = p i := by
  unfold next; simp [h]

theorem dir_cases (i : Fin k) :
    dirOf f g Ed p key i = .stay ∨
    (dirOf f g Ed p key i = .cw ∧ (cnt p (p i) = 1 ∧ InCw f g (cnt p) Ed (p i))) ∨
    (dirOf f g Ed p key i = .ccw ∧ cnt p (p i) = 1 ∧ ¬ InCw f g (cnt p) Ed (p i) ∧
      InAcw f g (cnt p) Ed (p i)) ∨
    (dirOf f g Ed p key i ≠ .stay ∧ 2 ≤ cnt p (p i)) := by
  classical
  unfold dirOf
  by_cases h1 : cnt p (p i) = 1
  · simp only [h1, if_true]
    by_cases h : InCw f g (cnt p) Ed (p i)
    · simp [h, h1]
    · by_cases h' : InAcw f g (cnt p) Ed (p i)
      · simp [h, h', h1]
      · simp [h, h']
  · rw [ite_eq_right h1]
    by_cases h2 : 2 ≤ cnt p (p i) ∧ IsLeast p key i
    · rw [ite_eq_left h2]
      split_ifs <;> simp_all
    · rw [ite_eq_right h2]; exact Or.inl rfl

/-! ### The round -/

theorem gf {f g : V → V} (hgf : ∀ x, g (f x) = x) (x : V) (a : ℕ) : g^[a] (f^[a] x) = x := by
  simpa using g_f_iter hgf x 0 a

theorem fg {f g : V → V} (hfg : ∀ x, f (g x) = x) (x : V) (a : ℕ) : f^[a] (g^[a] x) = x := by
  simpa using f_g_iter hfg x 0 a

variable {f g Ed p key} (hgf : ∀ x, g (f x) = x) (hfg : ∀ x, f (g x) = x)
  (hkey : Injective key)
include hgf hfg hkey

/-- **Dispersed agents stay.** -/
theorem next_of_disp (hd : ∀ x, cnt p x ≤ 1) (i : Fin k) : next f g Ed p key i = p i := by
  apply next_stay
  have h1 : cnt p (p i) = 1 := le_antisymm (hd _) (cnt_pos p i)
  have hc : ∀ m d, ¬ Cw f (cnt p) m d := fun m d ⟨_, h, _⟩ => by have := hd m; omega
  have hc' : ∀ m d, ¬ Cw g (cnt p) m d := fun m d ⟨_, h, _⟩ => by have := hd m; omega
  have hn : ¬ InCw f g (cnt p) Ed (p i) := fun ⟨_, _, _, _, h, _⟩ => hc _ _ h
  have hn' : ¬ InAcw f g (cnt p) Ed (p i) := fun ⟨_, _, _, _, ⟨h, _⟩, _⟩ => hc' _ _ h
  unfold dirOf
  simp [h1, hn, hn']

/-- The least agent of a multinode starting a good clockwise chain moves to its next node. -/
theorem least_cw {m : V} {d : ℕ} (hgc : GoodCw f (cnt p) Ed m d) :
    ∃ j, p j = m ∧ next f g Ed p key j = f m := by
  obtain ⟨j, hj, hl⟩ := exists_least p key (show 1 ≤ cnt p m by have := hgc.1.2.1; omega)
  refine ⟨j, hj, ?_⟩
  rw [← hj]
  apply next_cw _ _ _ _ _ (dir_multi_cw _ _ _ _ _ (hj ▸ hgc.1.2.1) hl ⟨d, hj ▸ hgc⟩)
  rw [hj]; exact hgc.2 0 hgc.1.1

/-- The least agent of a multinode in no good clockwise chain but starting a good anticlockwise
chain moves to its previous node. -/
theorem least_ccw {m : V} {d : ℕ} (hga : GoodAcw g (cnt p) Ed m d)
    (hno : ¬ ∃ d', GoodCw f (cnt p) Ed m d') :
    ∃ j, p j = m ∧ next f g Ed p key j = g m := by
  obtain ⟨j, hj, hl⟩ := exists_least p key (show 1 ≤ cnt p m by have := hga.1.2.1; omega)
  refine ⟨j, hj, ?_⟩
  rw [← hj]
  apply next_ccw _ _ _ _ _ (dir_multi_ccw _ _ _ _ _ (hj ▸ hga.1.2.1) hl (hj ▸ hno) ⟨d, hj ▸ hga⟩)
  rw [hj]; exact hga.2 0 hga.1.1

/-- The agent at `f^[b] m` inside a good clockwise chain from `m` (`0 < b < d`) moves on. -/
theorem single_cw {m : V} {d b : ℕ} (hgc : GoodCw f (cnt p) Ed m d) (hb : 0 < b) (hbd : b < d) :
    ∃ j, p j = f^[b] m ∧ next f g Ed p key j = f^[b + 1] m := by
  have h1 : cnt p (f^[b] m) = 1 := hgc.1.2.2.1 b hb hbd
  obtain ⟨j, hj⟩ := exists_agent p (show 1 ≤ cnt p (f^[b] m) by omega)
  refine ⟨j, hj, ?_⟩
  have hin : InCw f g (cnt p) Ed (p j) := by
    refine ⟨b, d, hb, hbd, ?_⟩
    rw [hj, gf hgf]
    exact hgc
  rw [next_cw _ _ _ _ _ (dir_single_cw _ _ _ _ _ (hj ▸ h1) hin) (hj ▸ hgc.2 b hbd), hj,
    iterate_succ_apply']

/-- The agent at `g^[b] m` inside a good anticlockwise chain from `m` (`0 < b < d`), whose
multinode is in no good clockwise chain, moves on. -/
theorem single_ccw {m : V} {d b : ℕ} (hga : GoodAcw g (cnt p) Ed m d)
    (hno : ¬ ∃ d', GoodCw f (cnt p) Ed m d') (hb : 0 < b) (hbd : b < d) :
    ∃ j, p j = g^[b] m ∧ next f g Ed p key j = g^[b + 1] m := by
  have h1 : cnt p (g^[b] m) = 1 := hga.1.2.2.1 b hb hbd
  obtain ⟨j, hj⟩ := exists_agent p (show 1 ≤ cnt p (g^[b] m) by omega)
  refine ⟨j, hj, ?_⟩
  have hnin : ¬ InCw f g (cnt p) Ed (p j) := by
    rintro ⟨a', d', ha', had', hgc'⟩
    refine interior_disjoint hgf hgc'.1 hga.1 ha' had' hb hbd ?_
    rw [fg hfg, hj]
  have hin : InAcw f g (cnt p) Ed (p j) := by
    have hm : f^[b] (p j) = m := by rw [hj, fg hfg]
    refine ⟨b, d, hb, hbd, hm ▸ hga, hm ▸ hno⟩
  rw [next_ccw _ _ _ _ _ (dir_single_ccw _ _ _ _ _ (hj ▸ h1) hnin hin) (by
      rw [hj, ← iterate_succ_apply' g]; exact hga.2 b hbd), hj, iterate_succ_apply']

/-- **No occupied node is emptied.** -/
theorem keep (i : Fin k) : ∃ j, next f g Ed p key j = p i := by
  rcases dir_cases f g Ed p key i with h | ⟨-, h1, a, d, ha, had, hgc⟩ |
      ⟨-, h1, -, a, d, ha, had, hga, hno⟩ | ⟨-, h2⟩
  · exact ⟨i, next_stay _ _ _ _ _ h⟩
  · -- inside a good clockwise chain from `m = g^[a] (p i)`: the agent before it arrives
    set m := g^[a] (p i)
    have hy : f^[a] m = p i := fg hfg _ _
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    rcases Nat.eq_zero_or_pos a' with h0 | h0
    · subst h0
      obtain ⟨j, -, hj⟩ := least_cw hgf hfg hkey hgc
      exact ⟨j, hj.trans (by simpa using hy)⟩
    · obtain ⟨j, -, hj⟩ := single_cw hgf hfg hkey hgc h0 (by omega)
      exact ⟨j, hj.trans hy⟩
  · -- inside a good anticlockwise chain from `m = f^[a] (p i)`
    set m := f^[a] (p i)
    have hy : g^[a] m = p i := gf hgf _ _
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    rcases Nat.eq_zero_or_pos a' with h0 | h0
    · subst h0
      obtain ⟨j, -, hj⟩ := least_ccw hgf hfg hkey hga hno
      exact ⟨j, hj.trans (by simpa using hy)⟩
    · obtain ⟨j, -, hj⟩ := single_ccw hgf hfg hkey hga hno h0 (by omega)
      exact ⟨j, hj.trans hy⟩
  · -- a multinode: an agent that is not the least stays
    obtain ⟨a, b, hab, ha, hb⟩ := cnt_two p h2
    by_cases hla : IsLeast p key a
    · have hlb : ¬ IsLeast p key b := fun hlb =>
        hab (hkey (le_antisymm (hla b (hb.trans ha.symm)) (hlb a (ha.trans hb.symm))))
      exact ⟨b, (next_stay _ _ _ _ _ (dir_notLeast _ _ _ _ _ (hb ▸ h2) hlb)).trans hb⟩
    · exact ⟨a, (next_stay _ _ _ _ _ (dir_notLeast _ _ _ _ _ (ha ▸ h2) hla)).trans ha⟩

/-- **A hole is filled** when a multinode and a hole exist, every node is reached from every node,
and at most one edge is missing. -/
theorem fill (hsurj : ∀ x y, ∃ a, f^[a] x = y) (hmiss : ∀ u u', ¬ Ed u → ¬ Ed u' → u = u')
    (hm : ∃ m, 2 ≤ cnt p m) (hh : ∃ h, cnt p h = 0) :
    ∃ j h, cnt p h = 0 ∧ next f g Ed p key j = h := by
  have hsurj' : ∀ x y, ∃ a, g^[a] x = y := by
    intro x y
    obtain ⟨a, ha⟩ := hsurj y x
    exact ⟨a, by rw [← ha, gf hgf]⟩
  obtain ⟨m, d, hc⟩ := exists_chain f hsurj hm hh
  obtain ⟨m', d', ha⟩ := exists_chain g hsurj' hm hh
  by_cases hany : ∃ m d, GoodCw f (cnt p) Ed m d
  · obtain ⟨m, d, hgc⟩ := hany
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by have := hgc.1.1; omega⟩
    rcases Nat.eq_zero_or_pos d' with h0 | h0
    · subst h0
      obtain ⟨j, -, hj⟩ := least_cw hgf hfg hkey hgc
      exact ⟨j, _, hgc.1.2.2.2, hj⟩
    · obtain ⟨j, -, hj⟩ := single_cw hgf hfg hkey hgc h0 (by omega)
      exact ⟨j, _, hgc.1.2.2.2, hj⟩
  · have hga : GoodAcw g (cnt p) Ed m' d' := by
      rcases one_good hgf hfg hmiss hc ha with h | h
      · exact absurd ⟨m, d, h⟩ hany
      · exact h
    have hno : ¬ ∃ d'', GoodCw f (cnt p) Ed m' d'' := fun ⟨d'', h⟩ => hany ⟨m', d'', h⟩
    obtain ⟨e, rfl⟩ : ∃ e, d' = e + 1 := ⟨d' - 1, by have := hga.1.1; omega⟩
    rcases Nat.eq_zero_or_pos e with h0 | h0
    · subst h0
      obtain ⟨j, -, hj⟩ := least_ccw hgf hfg hkey hga hno
      exact ⟨j, _, hga.1.2.2.2, hj⟩
    · obtain ⟨j, -, hj⟩ := single_ccw hgf hfg hkey hga hno h0 (by omega)
      exact ⟨j, _, hga.1.2.2.2, hj⟩

end round

end MobilityMatters.Survey.Dispersion.DynRingRound
