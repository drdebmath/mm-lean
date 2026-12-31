module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.Rules
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.ReadingBlocks

@[expose] public section

/-!
# Tower-Creation: no target of a Tower-Creation move is a source

Subtask of hub task 2486 (FlocchiniTeams/TowersRound.lean, [Flocchini2013Ring] Algorithmica 65(3)
2013, Sec. 3.3 p.15: the centre of an odd block moves to a neighbour in its block; the two central
robots of an even block move outwards inside their block).

Proof.  By `final_blocks` (ReadingBlocks.lean) a no-towers-final configuration with `17 ≤ k < n`,
`gcd(n, k) = 1` has `kk = k`, interdistance `1`, and every block has `m ≥ k / 2 ≥ 9` robots.  A
Tower-Creation pair of the block starting at robot `f` is `(pj (f + s), pj (f + t))` with source
offset `s` and target offset `t`, both `< m` (`tt_shape`, `tt_players`): `s = m/2`,
`t = m/2 ± 1` (odd `m`), or `(s, t) = (m/2 - 1, m/2 - 2)`, `(m/2, m/2 + 1)` (even `m`).  If a
target equals a source, `pj` is injective on indices mod `kk` (`fb_pj_inj`), so
`f' + t' ≡ f + s (mod kk)`.  The offsets are equal: if `t' < s`, the robot `f + (s - t' - 1)`, inside
the block of `f` (a link), would be robot `f' - 1` (no link, `f'` starts a block); symmetrically
(`tt_off_lt`).  Then `f' = f`, the two pairs come from one block of size `m ≥ 9`, and no target
offset is a source offset.  (For `m = 2` the code gives target = source: the size bound is
essential.)

| Item | Lean | Status | `#print axioms` |
|---|---|---|---|
| in a no-towers-final configuration no Tower-Creation target is a Tower-Creation source ([Flocchini2013Ring] p.15) | `tc_target_ne_source` | PROVED | propext, Classical.choice, Quot.sound |
| the shape of a Tower-Creation pair | `tt_shape` | PROVED | propext, Classical.choice, Quot.sound |
| offsets from block starts agree mod `kk` | `tt_off_lt` | PROVED | propext, Classical.choice, Quot.sound |
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

open MobilityMatters.Assemble.GraphRobots

/-- The shape of a Tower-Creation pair, read on the block of its first robot `f`. -/
theorem tt_shape (n : ℕ) (g : ℕ → ℕ) (p : ℕ × ℕ) (hp : p ∈ tcPlayers n g) :
    ∃ f ∈ firsts n g,
      (bsize n g f % 2 = 1 ∧ p.1 = (blockNodes n g f).getD (bsize n g f / 2) 0 ∧
        (p.2 = (blockNodes n g f).getD (bsize n g f / 2 - 1) 0 ∨
          p.2 = (blockNodes n g f).getD (bsize n g f / 2 + 1) 0)) ∨
      (bsize n g f % 2 = 0 ∧
        ((p.1 = (blockNodes n g f).getD (bsize n g f / 2 - 1) 0 ∧
            p.2 = (blockNodes n g f).getD (bsize n g f / 2 - 2) 0) ∨
          (p.1 = (blockNodes n g f).getD (bsize n g f / 2) 0 ∧
            p.2 = (blockNodes n g f).getD (bsize n g f / 2 + 1) 0))) := by
  unfold tcPlayers at hp
  rw [List.mem_flatMap] at hp
  obtain ⟨f, hf, hp⟩ := hp
  refine ⟨f, hf, ?_⟩
  have hlen : (blockNodes n g f).length = bsize n g f := by simp [blockNodes]
  dsimp only at hp
  rw [hlen] at hp
  by_cases hm : bsize n g f % 2 = 1
  · left
    refine ⟨hm, ?_⟩
    simp only [hm, ↓reduceIte, List.mem_append] at hp
    rcases hp with hp | hp
    · split_ifs at hp
      · rw [List.mem_singleton] at hp
        exact ⟨by rw [hp], Or.inl (by rw [hp])⟩
      · simp at hp
    · split_ifs at hp
      · rw [List.mem_singleton] at hp
        exact ⟨by rw [hp], Or.inr (by rw [hp])⟩
      · simp at hp
  · right
    refine ⟨by omega, ?_⟩
    simp only [hm, ↓reduceIte] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with hp | hp
    · exact Or.inl ⟨by rw [hp], by rw [hp]⟩
    · exact Or.inr ⟨by rw [hp], by rw [hp]⟩

/-- Offsets from two block starts: if robot `f + a` is robot `f' + b` (mod `kk`), `f` starts a
block and the `b` links after `f'` hold, then `b ≤ a`. -/
theorem tt_off_lt (n : ℕ) (g : ℕ → ℕ) (hK : 0 < kk n g) (f f' a b : ℕ)
    (hf : link n g (f + kk n g - 1) = false) (hb : ∀ t < b, link n g (f' + t) = true)
    (hmod : (f + a) % kk n g = (f' + b) % kk n g) (hab : a < b) : False := by
  have h1 : (f' + (b - a - 1) + (a + 1)) % kk n g = (f + kk n g - 1 + (a + 1)) % kk n g := by
    rw [show f' + (b - a - 1) + (a + 1) = f' + b by omega,
      show f + kk n g - 1 + (a + 1) = f + a + kk n g by omega, Nat.add_mod_right, hmod]
  have h2 := Nat.ModEq.add_right_cancel' (a + 1) h1
  have h3 := exc_link_congr n g _ _ h2
  rw [hb _ (by omega), hf] at h3
  exact Bool.noConfusion h3

theorem tc_target_ne_source (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (D : ℕ → ℕ) (hsum : ∑ z ∈ Finset.range n, D z = k) (hD : IsFinal n D)
    (p q : ℕ × ℕ) (hp : p ∈ tcPlayers n D) (hq : q ∈ tcPlayers n D) : q.2 ≠ p.1 := by
  obtain ⟨hKk, hd, -, -, hbig, -⟩ := final_blocks n k hk hkn hc D hsum hD
  have hK : 2 ≤ kk n D := by omega
  have hK0 : 0 < kk n D := by omega
  obtain ⟨m0, hm0⟩ := fb_exists_false n D hK (by omega) hd
  have blk : ∀ f ∈ firsts n D, f < kk n D ∧ link n D (f + kk n D - 1) = false ∧
      (∀ t, t + 1 < bsize n D f → link n D (f + t) = true) := by
    intro f hf
    obtain ⟨hfK, hfl⟩ := exc_of_mem_firsts n D m0 hm0 f hf
    obtain ⟨r, _, hlen, hall, _⟩ :=
      exc_tw_range (fun t => link n D (f + t)) (kk n D) (exc_wit_fwd n D f m0 hfK hm0)
    have hb0 := exc_bwd_zero n D f hK0 hfl
    have hfr : fwdRun n D f = r := hlen
    have hbs : bsize n D f = r + 1 := by unfold bsize; omega
    exact ⟨hfK, hfl, fun t ht => hall t (by omega)⟩
  have shape : ∀ x ∈ tcPlayers n D, ∃ f ∈ firsts n D, ∃ s t,
      x.1 = pj n D (f + s) ∧ x.2 = pj n D (f + t) ∧ s < bsize n D f ∧ t < bsize n D f ∧
      9 ≤ bsize n D f ∧
      ((bsize n D f % 2 = 1 ∧ s = bsize n D f / 2 ∧
          (t = bsize n D f / 2 - 1 ∨ t = bsize n D f / 2 + 1)) ∨
        (bsize n D f % 2 = 0 ∧ ((s = bsize n D f / 2 - 1 ∧ t = bsize n D f / 2 - 2) ∨
          (s = bsize n D f / 2 ∧ t = bsize n D f / 2 + 1)))) := by
    intro x hx
    obtain ⟨f, hf, h⟩ := tt_shape n D x hx
    have h9 : k ≤ 2 * bsize n D f := hbig f hf
    refine ⟨f, hf, ?_⟩
    obtain ⟨m, hmd⟩ : ∃ m, bsize n D f = m := ⟨_, rfl⟩
    rw [hmd] at h
    rw [hmd]
    rcases h with ⟨hm, h1, h2 | h2⟩ | ⟨hm, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact ⟨m / 2, m / 2 - 1, by rw [h1, exc_block_getD n D f _ (by omega)],
        by rw [h2, exc_block_getD n D f _ (by omega)], by omega, by omega, by omega,
        Or.inl ⟨hm, rfl, Or.inl rfl⟩⟩
    · exact ⟨m / 2, m / 2 + 1, by rw [h1, exc_block_getD n D f _ (by omega)],
        by rw [h2, exc_block_getD n D f _ (by omega)], by omega, by omega, by omega,
        Or.inl ⟨hm, rfl, Or.inr rfl⟩⟩
    · exact ⟨m / 2 - 1, m / 2 - 2, by rw [h1, exc_block_getD n D f _ (by omega)],
        by rw [h2, exc_block_getD n D f _ (by omega)], by omega, by omega, by omega,
        Or.inr ⟨hm, Or.inl ⟨rfl, rfl⟩⟩⟩
    · exact ⟨m / 2, m / 2 + 1, by rw [h1, exc_block_getD n D f _ (by omega)],
        by rw [h2, exc_block_getD n D f _ (by omega)], by omega, by omega, by omega,
        Or.inr ⟨hm, Or.inr ⟨rfl, rfl⟩⟩⟩
  intro heq
  obtain ⟨f, hf, s, t, hp1, -, hs, -, h9, hoff⟩ := shape p hp
  obtain ⟨f', hf', s', t', -, hq2, -, ht', -, hoff'⟩ := shape q hq
  obtain ⟨hfK, hfl, hfb⟩ := blk f hf
  obtain ⟨hfK', hfl', hfb'⟩ := blk f' hf'
  rw [hq2, hp1] at heq
  have hmod : (f' + t') % kk n D = (f + s) % kk n D := by
    apply fb_pj_inj n D hK0 _ _ (Nat.mod_lt _ hK0) (Nat.mod_lt _ hK0)
    rw [exc_pj_congr n D _ (f' + t') (Nat.mod_mod _ _),
      exc_pj_congr n D _ (f + s) (Nat.mod_mod _ _)]
    exact heq
  rcases lt_trichotomy t' s with hlt | heq' | hgt
  · exact tt_off_lt n D hK0 f' f t' s hfl' (fun t ht => hfb t (by omega)) hmod hlt
  · subst heq'
    have hff : f' % kk n D = f % kk n D := Nat.ModEq.add_right_cancel' t' hmod
    rw [Nat.mod_eq_of_lt hfK', Nat.mod_eq_of_lt hfK] at hff
    subst hff
    omega
  · exact tt_off_lt n D hK0 f f' s t' hfl (fun t ht => hfb' t (by omega)) hmod.symm hgt

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams
