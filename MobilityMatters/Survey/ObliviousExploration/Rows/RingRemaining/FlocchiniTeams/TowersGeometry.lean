module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.Rules
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.TowersRound

@[expose] public section

/-!
# TC moves are adjacent and a partial selection marks each move with a tower

Hub task 2896 (subtask of 2485).  [Flocchini2013Ring] Algorithmica 65(3) 2013, Sec. 3.3
pp.15-16 (Tower-Creation).

Proof.  By `final_blocks` a no-towers-final configuration `D` with `17 ≤ k < n`, `gcd(n, k) = 1`
has `k` robots, interdistance `1` and blocks of at least `9` robots.  A Tower-Creation pair of the
block starting at robot `f` is `(pj (f + s), pj (f + t))` with `t = s ± 1`, both offsets inside the
block (`tg_shape`), and inside a block `pj (f + t) = pj f + t` (`exc_run_pos`): the move is to an
adjacent node, and its target is a robot of `D`.  Two pairs with the same target have the same
source (`tg_target_src`: the offsets from block starts agree, `tt_off_lt`; inside one block the
target offset fixes the source offset, the two even moves having distinct targets, the two odd
moves sharing their source).  A selection has distinct sources, hence distinct targets, so every
node gains at most one robot (`≤ 2` robots).  A selected move puts a second robot on its target,
which is a robot of `D` and is no source (`tc_target_ne_source`): a tower exists iff `done ≠ []`.

| Source | Lean | Status | `#print axioms` |
|---|---|---|---|
| Flocchini2013Ring §3.3–3.4 | `tc_partial_geometry` | PROVED | propext, Classical.choice, Quot.sound |
| shape of a TC pair with offsets | `tg_shape` | PROVED | propext, Classical.choice, Quot.sound |
| TC pairs are adjacent, targets occupied | `tg_adj` | PROVED | propext, Classical.choice, Quot.sound |
| equal targets give equal sources | `tg_target_src` | PROVED | propext, Classical.choice, Quot.sound |
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

/-- A Tower-Creation pair of a no-towers-final configuration, read with offsets in its block. -/
theorem tg_shape (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (D : ℕ → ℕ) (hsum : ∑ z ∈ Finset.range n, D z = k) (hD : IsFinal n D)
    (x : ℕ × ℕ) (hx : x ∈ tcPlayers n D) :
    ∃ f s t, f < kk n D ∧ link n D (f + kk n D - 1) = false ∧
      (∀ t, t + 1 < bsize n D f → link n D (f + t) = true) ∧
      x.1 = pj n D (f + s) ∧ x.2 = pj n D (f + t) ∧ s < bsize n D f ∧ t < bsize n D f ∧
      9 ≤ bsize n D f ∧
      ((bsize n D f % 2 = 1 ∧ s = bsize n D f / 2 ∧
          (t = bsize n D f / 2 - 1 ∨ t = bsize n D f / 2 + 1)) ∨
        (bsize n D f % 2 = 0 ∧ ((s = bsize n D f / 2 - 1 ∧ t = bsize n D f / 2 - 2) ∨
          (s = bsize n D f / 2 ∧ t = bsize n D f / 2 + 1)))) := by
  obtain ⟨hKk, hd, -, -, hbig, -⟩ := final_blocks n k hk hkn hc D hsum hD
  have hK : 2 ≤ kk n D := by omega
  have hK0 : 0 < kk n D := by omega
  obtain ⟨m0, hm0⟩ := fb_exists_false n D hK (by omega) hd
  obtain ⟨f, hf, h⟩ := tt_shape n D x hx
  obtain ⟨hfK, hfl⟩ := exc_of_mem_firsts n D m0 hm0 f hf
  obtain ⟨r, _, hlen, hall, _⟩ :=
    exc_tw_range (fun t => link n D (f + t)) (kk n D) (exc_wit_fwd n D f m0 hfK hm0)
  have hb0 := exc_bwd_zero n D f hK0 hfl
  have hfr : fwdRun n D f = r := hlen
  have hbs : bsize n D f = r + 1 := by unfold bsize; omega
  have hlk : ∀ t, t + 1 < bsize n D f → link n D (f + t) = true :=
    fun t ht => hall t (by omega)
  have h9 : k ≤ 2 * bsize n D f := hbig f hf
  obtain ⟨m, hmd⟩ : ∃ m, bsize n D f = m := ⟨_, rfl⟩
  rw [hmd] at h hlk h9
  refine ⟨f, ?_⟩
  rw [hmd]
  rcases h with ⟨hm, h1, h2 | h2⟩ | ⟨hm, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · exact ⟨m / 2, m / 2 - 1, hfK, hfl, hlk, by rw [h1, ← hmd, exc_block_getD n D f _ (by omega)],
      by rw [h2, ← hmd, exc_block_getD n D f _ (by omega)], by omega, by omega, by omega,
      Or.inl ⟨hm, rfl, Or.inl rfl⟩⟩
  · exact ⟨m / 2, m / 2 + 1, hfK, hfl, hlk, by rw [h1, ← hmd, exc_block_getD n D f _ (by omega)],
      by rw [h2, ← hmd, exc_block_getD n D f _ (by omega)], by omega, by omega, by omega,
      Or.inl ⟨hm, rfl, Or.inr rfl⟩⟩
  · exact ⟨m / 2 - 1, m / 2 - 2, hfK, hfl, hlk,
      by rw [h1, ← hmd, exc_block_getD n D f _ (by omega)],
      by rw [h2, ← hmd, exc_block_getD n D f _ (by omega)], by omega, by omega, by omega,
      Or.inr ⟨hm, Or.inl ⟨rfl, rfl⟩⟩⟩
  · exact ⟨m / 2, m / 2 + 1, hfK, hfl, hlk, by rw [h1, ← hmd, exc_block_getD n D f _ (by omega)],
      by rw [h2, ← hmd, exc_block_getD n D f _ (by omega)], by omega, by omega, by omega,
      Or.inr ⟨hm, Or.inr ⟨rfl, rfl⟩⟩⟩

/-- One step back undoes one step forward. -/
theorem tg_bw_fw (n y : ℕ) (hn : 1 < n) (hy : y < n) : bw n (fw n y 1) 1 = y := by
  unfold bw fw
  rw [Nat.mod_eq_of_lt hn]
  rcases Nat.lt_or_ge (y + 1) n with h | h
  · rw [Nat.mod_eq_of_lt h, show y + 1 + n - 1 = y + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hy]
  · rw [show y + 1 = n by omega, Nat.mod_self, show 0 + n - 1 = y by omega, Nat.mod_eq_of_lt hy]

/-- A Tower-Creation move goes to an adjacent node, which holds a robot of `D`. -/
theorem tg_adj (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (D : ℕ → ℕ) (hsum : ∑ z ∈ Finset.range n, D z = k) (hD : IsFinal n D)
    (x : ℕ × ℕ) (hx : x ∈ tcPlayers n D) :
    x.1 < n ∧ x.2 < n ∧ (x.2 = fw n x.1 1 ∨ x.2 = bw n x.1 1) ∧ 0 < D x.2 := by
  have hn : 0 < n := by omega
  obtain ⟨hKk, hd, -⟩ := final_blocks n k hk hkn hc D hsum hD
  have hK : 2 ≤ kk n D := by omega
  obtain ⟨f, s, t, -, -, hlk, h1, h2, hs, ht, h9, hoff⟩ := tg_shape n k hk hkn hc D hsum hD x hx
  have hrun := exc_run_pos n D hK (by omega) f (bsize n D f - 1)
    (fun t ht => hlk t (by omega))
  have hx1 : x.1 < n := by rw [h1]; exact tcr_pj_lt n D _ hn
  have hx2 : x.2 < n := by rw [h2]; exact tcr_pj_lt n D _ hn
  have hocc : 0 < D x.2 := by
    rw [h2]; exact ((tcr_mem_occ n D _).1 (tcr_pj_mem n D _ (by omega))).2
  refine ⟨hx1, hx2, ?_, hocc⟩
  have es : x.1 = fw n (pj n D f) s := by rw [h1]; exact hrun s (by omega)
  have et : x.2 = fw n (pj n D f) t := by rw [h2]; exact hrun t (by omega)
  have hst : t = s + 1 ∨ s = t + 1 := by omega
  rcases hst with e | e
  · left
    rw [et, es, e]; unfold fw; rw [Nat.mod_add_mod, Nat.add_assoc]
  · right
    have : x.1 = fw n x.2 1 := by
      rw [es, et, e]; unfold fw; rw [Nat.mod_add_mod, Nat.add_assoc]
    rw [this, tg_bw_fw n x.2 (by omega) hx2]

/-- Two Tower-Creation pairs with the same target have the same source. -/
theorem tg_target_src (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (D : ℕ → ℕ) (hsum : ∑ z ∈ Finset.range n, D z = k) (hD : IsFinal n D)
    (p q : ℕ × ℕ) (hp : p ∈ tcPlayers n D) (hq : q ∈ tcPlayers n D) (h : p.2 = q.2) :
    p.1 = q.1 := by
  obtain ⟨hKk, -⟩ := final_blocks n k hk hkn hc D hsum hD
  have hK0 : 0 < kk n D := by omega
  obtain ⟨f, s, t, hfK, hfl, hfb, hp1, hp2, hs, ht, h9, hoff⟩ :=
    tg_shape n k hk hkn hc D hsum hD p hp
  obtain ⟨f', s', t', hfK', hfl', hfb', hq1, hq2, hs', ht', h9', hoff'⟩ :=
    tg_shape n k hk hkn hc D hsum hD q hq
  rw [hp2, hq2] at h
  have hmod : (f + t) % kk n D = (f' + t') % kk n D := by
    apply fb_pj_inj n D hK0 _ _ (Nat.mod_lt _ hK0) (Nat.mod_lt _ hK0)
    rw [exc_pj_congr n D _ (f + t) (Nat.mod_mod _ _),
      exc_pj_congr n D _ (f' + t') (Nat.mod_mod _ _)]
    exact h
  rcases lt_trichotomy t t' with hlt | heq' | hgt
  · exact (tt_off_lt n D hK0 f f' t t' hfl (fun u hu => hfb' u (by omega)) hmod hlt).elim
  · subst heq'
    have hff : f % kk n D = f' % kk n D := Nat.ModEq.add_right_cancel' t hmod
    rw [Nat.mod_eq_of_lt hfK, Nat.mod_eq_of_lt hfK'] at hff
    subst hff
    have : s = s' := by omega
    rw [hp1, hq1, this]
  · exact (tt_off_lt n D hK0 f' f t' t hfl' (fun u hu => hfb u (by omega)) hmod.symm
      hgt).elim

theorem tc_partial_geometry (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (g D : ℕ → ℕ) (done : List (ℕ × ℕ))
    (hsum : ∑ x ∈ Finset.range n, D x = k) (hTC : TCFrom n g D done) :
    (∀ x y, (x, y) ∈ tcRest n D done →
      x < n ∧ y < n ∧ (y = fw n x 1 ∨ y = bw n x 1)) ∧
    ((∀ x < n, g x ≤ 1) ↔ done = []) ∧ (∀ x < n, g x ≤ 2) := by
  obtain ⟨hD, hsel, hsame⟩ := hTC
  have hDle : ∀ x < n, D x ≤ 1 := hD.1
  have hsub : ∀ q ∈ done, q ∈ tcPlayers n D := fun q hq => hsel.1.subset hq
  -- distinct targets
  have hnd : (done.map Prod.snd).Nodup := by
    refine List.Nodup.map_on ?_ (List.Nodup.of_map Prod.fst hsel.2)
    intro a ha b hb hab
    have h1 := tg_target_src n k hk hkn hc D hsum hD a b (hsub a ha) (hsub b hb) hab
    exact Prod.ext h1 hab
  have hT : ∀ z, (done.filter fun q => q.2 == z).length ≤ 1 := by
    intro z
    have hcnt : (done.filter fun q => q.2 == z).length = (done.map Prod.snd).count z := by
      rw [List.count_eq_length_filter, List.filter_map, List.length_map]
      congr 1
    rw [hcnt]
    exact List.nodup_iff_count_le_one.1 hnd z
  refine ⟨?_, ?_, ?_⟩
  · intro x y hxy
    unfold tcRest at hxy
    have := tg_adj n k hk hkn hc D hsum hD (x, y) (List.mem_filter.1 hxy).1
    exact ⟨this.1, this.2.1, this.2.2.1⟩
  · constructor
    · intro hg
      rcases done with _ | ⟨q, rest⟩
      · rfl
      · exfalso
        have hq : q ∈ tcPlayers n D := hsub q (by simp)
        obtain ⟨-, hq2, -, hocc⟩ := tg_adj n k hk hkn hc D hsum hD q hq
        have hS : ((q :: rest).filter fun r => r.1 == q.2) = [] := by
          rw [List.filter_eq_nil_iff]
          intro r hr hrq
          have : r.1 = q.2 := by simpa using hrq
          exact tc_target_ne_source n k hk hkn hc D hsum hD r q (hsub r hr) hq this.symm
        have hT1 : 1 ≤ ((q :: rest).filter fun r => r.2 == q.2).length := by
          simp
        have := hg q.2 hq2
        rw [hsame q.2 hq2] at this
        unfold applyMoves at this
        rw [hS] at this
        simp only [List.length_nil] at this
        omega
    · rintro rfl x hx
      rw [hsame x hx]
      unfold applyMoves
      simpa using hDle x hx
  · intro x hx
    rw [hsame x hx]
    unfold applyMoves
    have := hT x
    have := hDle x hx
    omega

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams
