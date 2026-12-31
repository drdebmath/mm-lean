module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.Rules
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.TowersGeometry
public import MobilityMatters.Survey.ObliviousExploration.Shared.DupCdrPlayersCongr

@[expose] public section

/-!
# Every TC origin of an uncompleted-towers configuration gives the same remaining pairs

Hub task 2897 (subtask of 2485).  [Flocchini2013Ring] Algorithmica 65(3) 2013, Sec. 3.3 pp.15-16
(Tower-Creation, uncompleted-towers configurations, Fig. 2).

Proof.  Let `g` be the no-towers-final `D` after the Tower-Creation moves `done`.  The targets of
`done` are distinct, no target is a source, and every target and source holds a robot of `D`
(`tg_target_src`, `tc_target_ne_source`, `tg_adj`), so the towers of `g` (nodes with two robots)
are exactly the targets of `done`, and every source of `done` is empty in `g`.  Inside a block the
node beyond the target, on the side away from the source, is a robot of `D` and no source of any
Tower-Creation move (`to_other_side`, offsets from block starts as in `tc_target_ne_source`), so it is
occupied in `g`: **each tower of `g` has exactly one empty neighbour, the source of its move**
(`to_facts`).  This reads the moves off `g` alone.  A second origin `E` with moves `other` has the
same towers, and the source of each is the same empty neighbour (`to_sub`): `done` and `other` hold
the same pairs.  Then `D = g + sources - targets = E` on the ring, so `tcPlayers n D = tcPlayers n E`
(`to_players_congr`), and the remaining moves `tcRest` are the same list.  The hypotheses
`done ≠ []` and `tcRest n D done ≠ []` are not needed.

| Source | Lean | Status | `#print axioms` |
|---|---|---|---|
| Flocchini2013Ring §3.3–3.4 | `tc_partial_rest_unique` | PROVED | propext, Classical.choice, Quot.sound |
| a tower's other neighbour is an occupied non-source | `to_other_side` | PROVED | propext, Classical.choice, Quot.sound |
| towers, empty sources and occupied far sides of `g` | `to_facts` | PROVED | propext, Classical.choice, Quot.sound |
| one origin's moves are among the other's | `to_sub` | PROVED | propext, Classical.choice, Quot.sound |
| `tcPlayers` reads only the nodes `0, …, n - 1` | `to_players_congr` | PROVED | propext, Classical.choice, Quot.sound |
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

/-- The Tower-Creation players read only the nodes `0, …, n - 1`. -/
theorem to_players_congr (n : ℕ) (hn : 0 < n) (g D : ℕ → ℕ) (h : SameOn n g D) :
    tcPlayers n g = tcPlayers n D := by
  exact dup_tcPlayers_congr n hn g D h

/-- The node beyond the target of a Tower-Creation move, away from its source, holds a robot of
`D` and is the source of no Tower-Creation move. -/
theorem to_other_side (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (D : ℕ → ℕ) (hsum : ∑ z ∈ Finset.range n, D z = k) (hD : IsFinal n D)
    (q : ℕ × ℕ) (hq : q ∈ tcPlayers n D) :
    ∃ o, ((q.1 = fw n q.2 1 ∧ o = bw n q.2 1) ∨ (q.1 = bw n q.2 1 ∧ o = fw n q.2 1)) ∧
      o < n ∧ 0 < D o ∧ ∀ p ∈ tcPlayers n D, p.1 ≠ o := by
  have hn : 0 < n := by omega
  have hn1 : 1 < n := by omega
  obtain ⟨hKk, hd, -⟩ := final_blocks n k hk hkn hc D hsum hD
  have hK : 2 ≤ kk n D := by omega
  have hK0 : 0 < kk n D := by omega
  obtain ⟨f, s, t, hfK, hfl, hlk, h1, h2, hs, ht, h9, hoff⟩ :=
    tg_shape n k hk hkn hc D hsum hD q hq
  have hu : ∃ u, u < bsize n D f ∧ ((t = s + 1 ∧ u = t + 1) ∨ (s = t + 1 ∧ t = u + 1)) ∧
      (bsize n D f % 2 = 1 → u ≠ bsize n D f / 2) ∧
      (bsize n D f % 2 = 0 → u ≠ bsize n D f / 2 - 1 ∧ u ≠ bsize n D f / 2) := by
    rcases hoff with ⟨hm, hs', ht' | ht'⟩ | ⟨hm, ⟨hs', ht'⟩ | ⟨hs', ht'⟩⟩
    · exact ⟨t - 1, by omega, Or.inr ⟨by omega, by omega⟩, fun _ => by omega,
        fun h => by omega⟩
    · exact ⟨t + 1, by omega, Or.inl ⟨by omega, rfl⟩, fun _ => by omega, fun h => by omega⟩
    · exact ⟨t - 1, by omega, Or.inr ⟨by omega, by omega⟩, fun h => by omega,
        fun _ => ⟨by omega, by omega⟩⟩
    · exact ⟨t + 1, by omega, Or.inl ⟨by omega, rfl⟩, fun h => by omega,
        fun _ => ⟨by omega, by omega⟩⟩
  obtain ⟨u, hub, hcase, hodd, hev⟩ := hu
  have hrun := exc_run_pos n D hK (by omega) f (bsize n D f - 1)
    (fun t ht => hlk t (by omega))
  have eu : pj n D (f + u) = fw n (pj n D f) u := hrun u (by omega)
  have es : q.1 = fw n (pj n D f) s := by rw [h1]; exact hrun s (by omega)
  have et : q.2 = fw n (pj n D f) t := by rw [h2]; exact hrun t (by omega)
  have hq1 : q.1 < n := by rw [h1]; exact tcr_pj_lt n D _ hn
  have fwfw : ∀ a, fw n (fw n (pj n D f) a) 1 = fw n (pj n D f) (a + 1) := by
    intro a; unfold fw; rw [Nat.mod_add_mod, Nat.add_assoc]
  refine ⟨pj n D (f + u), ?_, tcr_pj_lt n D _ hn, (pj_occupied n D hK0 _).2, ?_⟩
  · rcases hcase with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · right
      have h2' : q.2 = fw n q.1 1 := by rw [et, es, e1, fwfw]
      refine ⟨?_, ?_⟩
      · rw [h2', tg_bw_fw n q.1 hn1 hq1]
      · rw [eu, et, e2, fwfw]
    · left
      refine ⟨by rw [es, et, e1, fwfw], ?_⟩
      have : q.2 = fw n (pj n D (f + u)) 1 := by rw [et, eu, e2, fwfw]
      rw [this, tg_bw_fw n _ hn1 (tcr_pj_lt n D _ hn)]
  · intro p hp heq
    obtain ⟨f', s', t', hfK', hfl', hlk', hp1, -, hs', -, -, hoff'⟩ :=
      tg_shape n k hk hkn hc D hsum hD p hp
    rw [hp1] at heq
    have hmod : (f' + s') % kk n D = (f + u) % kk n D := by
      apply fb_pj_inj n D hK0 _ _ (Nat.mod_lt _ hK0) (Nat.mod_lt _ hK0)
      rw [exc_pj_congr n D _ (f' + s') (Nat.mod_mod _ _),
        exc_pj_congr n D _ (f + u) (Nat.mod_mod _ _)]
      exact heq
    rcases lt_trichotomy s' u with hlt | heq' | hgt
    · exact tt_off_lt n D hK0 f' f s' u hfl' (fun t ht => hlk t (by omega)) hmod hlt
    · subst heq'
      have hff : f' % kk n D = f % kk n D := Nat.ModEq.add_right_cancel' s' hmod
      rw [Nat.mod_eq_of_lt hfK', Nat.mod_eq_of_lt hfK] at hff
      subst hff
      rcases hoff' with ⟨hm, hs2, -⟩ | ⟨hm, ⟨hs2, -⟩ | ⟨hs2, -⟩⟩
      · exact hodd hm (by omega)
      · exact (hev hm).1 (by omega)
      · exact (hev hm).2 (by omega)
    · exact tt_off_lt n D hK0 f f' u s' hfl (fun t ht => hlk' t (by omega)) hmod.symm hgt

/-- What `g` shows of one origin: its towers are the targets of the moves, every source is empty,
and the node beyond each target, away from its source, is occupied. -/
theorem to_facts (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (g D : ℕ → ℕ) (done : List (ℕ × ℕ))
    (hsum : ∑ x ∈ Finset.range n, D x = k) (hTC : TCFrom n g D done) :
    (∀ x < n, (g x = 2 ↔ ∃ s, (s, x) ∈ done)) ∧
    (∀ q ∈ done, g q.1 = 0) ∧
    (∀ q ∈ done, ∃ o, ((q.1 = fw n q.2 1 ∧ o = bw n q.2 1) ∨
      (q.1 = bw n q.2 1 ∧ o = fw n q.2 1)) ∧ 0 < g o) := by
  have hn : 0 < n := by omega
  obtain ⟨hD, hsel, hsame⟩ := hTC
  have hDle : ∀ x < n, D x ≤ 1 := hD.1
  have hsub : ∀ q ∈ done, q ∈ tcPlayers n D := fun q hq => hsel.1.subset hq
  have hnd : (done.map Prod.snd).Nodup := by
    refine List.Nodup.map_on ?_ (List.Nodup.of_map Prod.fst hsel.2)
    intro a ha b hb hab
    exact Prod.ext (tg_target_src n k hk hkn hc D hsum hD a b (hsub a ha) (hsub b hb) hab) hab
  have cT : ∀ z, (done.filter fun q => q.2 == z).length ≤ 1 := by
    intro z
    have hcnt : (done.filter fun q => q.2 == z).length = (done.map Prod.snd).count z := by
      rw [List.count_eq_length_filter, List.filter_map, List.length_map]
      congr 1
    rw [hcnt]
    exact List.nodup_iff_count_le_one.1 hnd z
  have cS : ∀ z, (done.filter fun q => q.1 == z).length ≤ D z := exc_src_le n hn D done hsel
  have hg : ∀ x < n, g x = D x + (done.filter fun q => q.2 == x).length -
      (done.filter fun q => q.1 == x).length := fun x hx => hsame x hx
  have noS : ∀ x, (∃ s, (s, x) ∈ done) → (done.filter fun q => q.1 == x) = [] := by
    rintro x ⟨s, hs⟩
    rw [List.filter_eq_nil_iff]
    intro r hr hrx
    have : r.1 = x := by simpa using hrx
    exact tc_target_ne_source n k hk hkn hc D hsum hD r (s, x) (hsub r hr) (hsub _ hs) this.symm
  have noT : ∀ q ∈ done, (done.filter fun r => r.2 == q.1) = [] := by
    intro q hq
    rw [List.filter_eq_nil_iff]
    intro r hr hrx
    have : r.2 = q.1 := by simpa using hrx
    exact tc_target_ne_source n k hk hkn hc D hsum hD q r (hsub q hq) (hsub r hr) this
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    constructor
    · intro h2
      by_contra hno
      have h0 : (done.filter fun q => q.2 == x) = [] := by
        rw [List.filter_eq_nil_iff]
        intro r hr hrx
        have : r.2 = x := by simpa using hrx
        exact hno ⟨r.1, by rw [← this]; exact hr⟩
      have e := hg x hx
      rw [h0] at e
      have := hDle x hx
      simp only [List.length_nil] at e
      omega
    · rintro ⟨s, hs⟩
      have h1 : 0 < (done.filter fun q => q.2 == x).length :=
        List.length_pos_of_mem (List.mem_filter.2 ⟨hs, by simp⟩)
      have e := hg x hx
      rw [noS x ⟨s, hs⟩] at e
      have hocc := (tg_adj n k hk hkn hc D hsum hD (s, x) (hsub _ hs)).2.2.2
      have := cT x
      have := hDle x hx
      simp only [List.length_nil] at e hocc
      omega
  · intro q hq
    have hq1 : q.1 < n := (tg_adj n k hk hkn hc D hsum hD q (hsub q hq)).1
    have h1 : 0 < (done.filter fun r => r.1 == q.1).length :=
      List.length_pos_of_mem (List.mem_filter.2 ⟨hq, by simp⟩)
    have e := hg q.1 hq1
    rw [noT q hq] at e
    have := cS q.1
    have := hDle q.1 hq1
    simp only [List.length_nil] at e
    omega
  · intro q hq
    obtain ⟨o, ho, hon, hpos, hns⟩ := to_other_side n k hk hkn hc D hsum hD q (hsub q hq)
    refine ⟨o, ho, ?_⟩
    have h0 : (done.filter fun r => r.1 == o) = [] := by
      rw [List.filter_eq_nil_iff]
      intro r hr hro
      have : r.1 = o := by simpa using hro
      exact hns r (hsub r hr) this
    have e := hg o hon
    rw [h0] at e
    simp only [List.length_nil] at e
    omega

/-- The moves of one origin are among those of another, read off the towers and empty nodes. -/
theorem to_sub (n : ℕ) (g : ℕ → ℕ) (done other : List (ℕ × ℕ))
    (A1 : ∀ x < n, (g x = 2 ↔ ∃ s, (s, x) ∈ done))
    (A3 : ∀ q ∈ done, ∃ o, ((q.1 = fw n q.2 1 ∧ o = bw n q.2 1) ∨
      (q.1 = bw n q.2 1 ∧ o = fw n q.2 1)) ∧ 0 < g o)
    (B1 : ∀ x < n, (g x = 2 ↔ ∃ s, (s, x) ∈ other))
    (B2 : ∀ q ∈ other, g q.1 = 0)
    (B3 : ∀ q ∈ other, ∃ o, ((q.1 = fw n q.2 1 ∧ o = bw n q.2 1) ∨
      (q.1 = bw n q.2 1 ∧ o = fw n q.2 1)) ∧ 0 < g o)
    (hlt : ∀ q ∈ other, q.2 < n) :
    ∀ q ∈ other, q ∈ done := by
  rintro ⟨a, b⟩ hq
  have hb : b < n := hlt _ hq
  obtain ⟨s, hs⟩ := (A1 b hb).1 ((B1 b hb).2 ⟨a, hq⟩)
  obtain ⟨o, ho, hgo⟩ := A3 _ hs
  obtain ⟨o', ho', -⟩ := B3 _ hq
  have hz : g a = 0 := B2 _ hq
  dsimp only at ho ho'
  have hsa : a = s := by
    rcases ho with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases ho' with ⟨e3, -⟩ | ⟨e3, -⟩
    · rw [e1, e3]
    · exfalso; rw [e3, ← e2] at hz; omega
    · exfalso; rw [e3, ← e2] at hz; omega
    · rw [e1, e3]
  subst hsa
  exact hs

theorem tc_partial_rest_unique (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (g D E : ℕ → ℕ) (done other : List (ℕ × ℕ))
    (hDsum : ∑ x ∈ Finset.range n, D x = k) (hEsum : ∑ x ∈ Finset.range n, E x = k)
    (hTC : TCFrom n g D done) (hne : done ≠ []) (hrest : tcRest n D done ≠ [])
    (hother : TCFrom n g E other) (x y : ℕ) :
    (x, y) ∈ tcRest n D done ↔ (x, y) ∈ tcRest n E other := by
  -- the moves are read off `g` alone; these two hypotheses are not needed
  clear hne hrest
  have hn : 0 < n := by omega
  obtain ⟨A1, A2, A3⟩ := to_facts n k hk hkn hc g D done hDsum hTC
  obtain ⟨B1, B2, B3⟩ := to_facts n k hk hkn hc g E other hEsum hother
  have hDp : ∀ q ∈ done, q ∈ tcPlayers n D := fun q hq => hTC.2.1.1.subset hq
  have hEp : ∀ q ∈ other, q ∈ tcPlayers n E := fun q hq => hother.2.1.1.subset hq
  have hmem : ∀ q, q ∈ done ↔ q ∈ other := fun q =>
    ⟨to_sub n g other done B1 B3 A1 A2 A3
      (fun q hq => (tg_adj n k hk hkn hc D hDsum hTC.1 q (hDp q hq)).2.1) q,
     to_sub n g done other A1 A3 B1 B2 B3
      (fun q hq => (tg_adj n k hk hkn hc E hEsum hother.1 q (hEp q hq)).2.1) q⟩
  have hperm : done.Perm other :=
    (List.perm_ext_iff_of_nodup (List.Nodup.of_map Prod.fst hTC.2.1.2)
      (List.Nodup.of_map Prod.fst hother.2.1.2)).2 hmem
  have hsame : SameOn n D E := by
    intro z hz
    have h1 := hTC.2.2 z hz
    have h2 := hother.2.2 z hz
    rw [h1] at h2
    unfold applyMoves at h2
    have c1 := exc_src_le n hn D done hTC.2.1 z
    have c2 := exc_src_le n hn E other hother.2.1 z
    rw [(hperm.filter (fun q => q.2 == z)).length_eq,
      (hperm.filter (fun q => q.1 == z)).length_eq] at h2
    rw [(hperm.filter (fun q => q.1 == z)).length_eq] at c1
    omega
  have hP : tcPlayers n D = tcPlayers n E := to_players_congr n hn D E hsame
  have hc' : ∀ z, (done.map Prod.fst).contains z = (other.map Prod.fst).contains z := by
    intro z
    rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem]
    simp only [List.mem_map]
    exact ⟨fun ⟨q, hq, e⟩ => ⟨q, (hmem q).1 hq, e⟩, fun ⟨q, hq, e⟩ => ⟨q, (hmem q).2 hq, e⟩⟩
  have hfilt : tcRest n D done = tcRest n E other := by
    unfold tcRest
    rw [hP]
    apply List.filter_congr
    intro q _
    rw [hc' q.1]
  rw [hfilt]

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams
