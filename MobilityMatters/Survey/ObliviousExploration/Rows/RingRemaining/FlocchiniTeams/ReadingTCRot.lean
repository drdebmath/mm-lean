module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.Rules
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.ReadingSetupRot

@[expose] public section

/-!
# Tower-Creation readings commute with rotations

Subtask of hub task 2394 (FlocchiniTeams/Reading.lean, `moveOf_spec`). See the brief.
[Flocchini2013Ring] Algorithmica 65(3) 2013, Section 3: Tower-Creation p.15.

Proof.  An origin `D` (moves `done`) of `g` gives the origin `D' z = D (fw n r z)` of the rotated
configuration: `D` has `k` robots (`tcRot_mass`), so by `final_blocks` its blocks have at least
`k / 2 ≥ 9` robots, `IsFinal` is rotation invariant (`setupRot_kind`) and the Tower-Creation players
of `D'` are those of `D` moved back by `r` (`setupRot_D'`).  The selection `done'` is the
duplicate-free list of the players of `D'` whose rotated pair lies in `done`; mapped by the rotation
it is a permutation of `done` (`tcRot_back`), so it moves the same robots and `applyMoves` and
`tcRest` follow.  The converse applies the same construction with the inverse rotation
`n - r % n` (`tcRot_inv`, `tcRot_sum`).

| Item | Lean | Status | `#print axioms` |
|---|---|---|---|
| Tower-Creation readings commute with rotations | `tc_rot` | PROVED | propext, Classical.choice, Quot.sound |
| one direction, for any rotation | `tcRot_back` | PROVED | propext, Classical.choice, Quot.sound |
| an origin has the robots of the configuration | `tcRot_mass` | PROVED | propext, Classical.choice, Quot.sound |
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

open MobilityMatters.Assemble.GraphRobots

/-- A pair of nodes rotated by `r`. -/
def tcRotPair (n r : ℕ) (q : ℕ × ℕ) : ℕ × ℕ := (fw n r q.1, fw n r q.2)

/-- Rotation by `r` and rotation by `n - r % n` are mutually inverse on nodes `z < n` (as `fw n _`), in both orders. Used by `tcRot_sum`, `tcRot_back` and `tc_rot` to pass between a configuration and its rotation. -/
theorem tcRot_inv (n : ℕ) [NeZero n] (r z : ℕ) (hz : z < n) :
    fw n r (fw n (n - r % n) z) = z ∧ fw n (n - r % n) (fw n r z) = z := by
  have hr : r % n ≤ n := (Nat.mod_lt _ (NeZero.pos n)).le
  have hc : ((n - r % n : ℕ) : ZMod n) = -(r : ZMod n) := by
    rw [Nat.cast_sub hr, ZMod.natCast_self, ZMod.natCast_mod, zero_sub]
  constructor
  · apply fb_cast_inj (sRot_fw_lt n _ _) hz
    simp only [sRot_fw_cast, hc]; ring
  · apply fb_cast_inj (sRot_fw_lt n _ _) hz
    simp only [sRot_fw_cast, hc]; ring

/-- A sum of `g` over the nodes `range n` is unchanged when `g` is precomposed with the rotation `fw n r`, since the rotation permutes `range n` (inverse `fw n (n - r % n)`, by `tcRot_inv`). Used in `tc_rot` to transfer the robot count `k` to the rotated configuration. -/
theorem tcRot_sum (n : ℕ) [NeZero n] (g : ℕ → ℕ) (r : ℕ) :
    ∑ z ∈ Finset.range n, g (fw n r z) = ∑ z ∈ Finset.range n, g z := by
  apply Finset.sum_nbij' (fun z => fw n r z) (fun z => fw n (n - r % n) z)
  · intro a _; exact Finset.mem_range.2 (sRot_fw_lt n _ _)
  · intro a _; exact Finset.mem_range.2 (sRot_fw_lt n _ _)
  · intro a ha; exact (tcRot_inv n r a (Finset.mem_range.1 ha)).2
  · intro a ha; exact (tcRot_inv n r a (Finset.mem_range.1 ha)).1
  · intro a _; rfl

/-- An origin of `g` has as many robots as `g`. -/
theorem tcRot_mass (n : ℕ) (hn : 0 < n) (g D : ℕ → ℕ) (done : List (ℕ × ℕ))
    (hTC : TCFrom n g D done) :
    ∑ z ∈ Finset.range n, D z = ∑ z ∈ Finset.range n, g z := by
  obtain ⟨_, hsel, hsame⟩ := hTC
  have hpt : ∀ z, applyMoves D done z + (done.filter fun q => q.1 == z).length =
      D z + (done.filter fun q => q.2 == z).length := by
    intro z
    have := exc_src_le n hn D done hsel z
    unfold applyMoves
    omega
  have hs := Finset.sum_congr rfl (fun z (_ : z ∈ Finset.range n) => hpt z)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    exc_sum_filter n Prod.fst done (fun q hq =>
      ((mem_occ n D _).1 (exc_players n D hn q (hsel.1.subset hq)).1).1),
    exc_sum_filter n Prod.snd done (fun q hq => (exc_players n D hn q (hsel.1.subset hq)).2)] at hs
  have h2 : ∑ z ∈ Finset.range n, applyMoves D done z = ∑ z ∈ Finset.range n, g z :=
    Finset.sum_congr rfl (fun z hz => (hsame z (Finset.mem_range.1 hz)).symm)
  omega

/-- Both nodes of a Tower-Creation player pair `q ∈ tcPlayers n D` are below `n` (needs `0 < n`). Used in `tcRot_back` to bound the selected pairs `done'` and to show that the rotation of pairs is injective on them. -/
theorem tcRot_lt (n : ℕ) (hn : 0 < n) (D : ℕ → ℕ) (q : ℕ × ℕ) (hq : q ∈ tcPlayers n D) :
    q.1 < n ∧ q.2 < n :=
  ⟨((mem_occ n D _).1 (exc_players n D hn q hq).1).1, (exc_players n D hn q hq).2⟩

/-- An origin of `g` whose remaining moves contain the rotated pair gives an origin of the rotated
configuration whose remaining moves contain the pair. -/
theorem tcRot_back (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (g : ℕ → ℕ) (hsum : ∑ z ∈ Finset.range n, g z = k) (r a b : ℕ) (ha : a < n) (hb : b < n)
    (D : ℕ → ℕ) (done : List (ℕ × ℕ)) (hTC : TCFrom n g D done)
    (hmem : (fw n r a, fw n r b) ∈ tcRest n D done) :
    ∃ D' done', TCFrom n (fun z => g (fw n r z)) D' done' ∧ (a, b) ∈ tcRest n D' done' := by
  have hn : 0 < n := by omega
  have : NeZero n := ⟨by omega⟩
  have hsumD : ∑ z ∈ Finset.range n, D z = k := (tcRot_mass n hn g D done hTC).trans hsum
  obtain ⟨hfin, hsel, hsame⟩ := hTC
  have hfb := final_blocks n k hk hkn hc D hsumD hfin
  have hk0 : 0 < kk n D := by rw [hfb.1]; omega
  obtain ⟨hK, s, hS⟩ := setupRot_shift n D r hn hk0
  have hbig : ∀ f ∈ firsts n D, 3 ≤ bsize n D f := fun f hf => by
    have := hfb.2.2.2.2.1 f hf; omega
  have hP : ∀ x y, x < n → y < n →
      ((x, y) ∈ tcPlayers n (fun z => D (fw n r z)) ↔ (fw n r x, fw n r y) ∈ tcPlayers n D) :=
    fun x y hx hy => setupRot_D' n D r hn hk0 hK s hS hbig x y hx hy
  obtain ⟨done', hmem', hnd', hsub'⟩ : ∃ l : List (ℕ × ℕ),
      (∀ q, q ∈ l ↔ q ∈ tcPlayers n (fun z => D (fw n r z)) ∧ tcRotPair n r q ∈ done) ∧
        l.Nodup ∧ l.Sublist (tcPlayers n (fun z => D (fw n r z))) :=
    ⟨((tcPlayers n (fun z => D (fw n r z))).filter fun q => decide (tcRotPair n r q ∈ done)).dedup,
      fun q => by simp only [List.mem_dedup, List.mem_filter, decide_eq_true_eq],
      List.nodup_dedup _, (List.dedup_sublist _).trans (List.filter_sublist ..)⟩
  have hlt' : ∀ q ∈ done', q.1 < n ∧ q.2 < n := fun q hq =>
    tcRot_lt n hn _ q ((hmem' q).1 hq).1
  have hinj : ∀ q ∈ done', ∀ q' ∈ done', tcRotPair n r q = tcRotPair n r q' → q = q' := by
    intro q hq q' hq' h
    simp only [tcRotPair, Prod.mk.injEq] at h
    exact Prod.ext (sRot_fw_inj n r _ _ (hlt' q hq).1 (hlt' q' hq').1 h.1)
      (sRot_fw_inj n r _ _ (hlt' q hq).2 (hlt' q' hq').2 h.2)
  have hperm : (done'.map (tcRotPair n r)).Perm done := by
    rw [List.perm_ext_iff_of_nodup (List.Nodup.map_on hinj hnd') (List.Nodup.of_map Prod.fst hsel.2)]
    intro z
    constructor
    · intro hz
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hz
      exact ((hmem' q).1 hq).2
    · intro hz
      have hzl := tcRot_lt n hn D z (hsel.1.subset hz)
      have e1 := tcRot_inv n r z.1 hzl.1
      have e2 := tcRot_inv n r z.2 hzl.2
      have hz' : tcRotPair n r (fw n (n - r % n) z.1, fw n (n - r % n) z.2) = z := by
        simp only [tcRotPair, e1.1, e2.1]
      refine List.mem_map.2 ⟨(fw n (n - r % n) z.1, fw n (n - r % n) z.2), ?_, hz'⟩
      rw [hmem']
      refine ⟨(hP _ _ (sRot_fw_lt n _ _) (sRot_fw_lt n _ _)).2 ?_, by rw [hz']; exact hz⟩
      rw [e1.1, e2.1]; exact hsel.1.subset hz
  have hfst : (done'.map Prod.fst).Nodup := by
    apply List.Nodup.of_map (fw n r)
    rw [List.map_map]
    have h := (hperm.map Prod.fst).symm
    rw [List.map_map] at h
    exact h.nodup_iff.1 hsel.2
  have hcnt : ∀ f : ℕ × ℕ → ℕ, (∀ q ∈ done', f q < n) →
      (∀ q, f (tcRotPair n r q) = fw n r (f q)) → ∀ z < n,
      (done'.filter fun q => f q == z).length = (done.filter fun q => f q == fw n r z).length := by
    intro f hf hfr z hz
    rw [← (hperm.filter (fun q => f q == fw n r z)).length_eq, List.filter_map, List.length_map]
    congr 1
    apply List.filter_congr
    intro q hq
    simp only [Function.comp_apply, hfr]
    rw [Bool.eq_iff_iff]
    simp only [beq_iff_eq]
    exact ⟨fun h => by rw [h], fun h => sRot_fw_inj n r _ _ (hf q hq) hz h⟩
  have hsame' : SameOn n (fun z => g (fw n r z)) (applyMoves (fun z => D (fw n r z)) done') := by
    intro z hz
    have h := hsame (fw n r z) (sRot_fw_lt n _ _)
    simp only [applyMoves] at h ⊢
    rw [h, hcnt Prod.snd (fun q hq => (hlt' q hq).2) (fun _ => rfl) z hz,
      hcnt Prod.fst (fun q hq => (hlt' q hq).1) (fun _ => rfl) z hz]
  have hrest : (a, b) ∈ tcRest n (fun z => D (fw n r z)) done' := by
    unfold tcRest at hmem ⊢
    rw [List.mem_filter] at hmem ⊢
    refine ⟨(hP a b ha hb).2 hmem.1, ?_⟩
    have h2 : fw n r a ∉ done.map Prod.fst := by simpa using hmem.2
    have h3 : a ∉ done'.map Prod.fst := by
      intro h
      obtain ⟨q, hq, hqa⟩ := List.mem_map.1 h
      exact h2 (List.mem_map.2 ⟨tcRotPair n r q, ((hmem' q).1 hq).2, by simp [tcRotPair, hqa]⟩)
    simpa using h3
  exact ⟨_, done', ⟨⟨fun z _ => hfin.1 _ (sRot_fw_lt n _ _),
    (setupRot_kind n D r hn hk0 hK s hS).trans hfin.2⟩, ⟨hsub', hfst⟩, hsame'⟩, hrest⟩

/-- Tower-Creation readings commute with rotations: for `k ≥ 17` robots, `k < n`, `Nat.Coprime n k` and `g` with `k` robots in total, the pair `(x, y)` (both `< n`) is a remaining move of some Tower-Creation origin of the rotated configuration `g ∘ fw n r` iff the rotated pair `(fw n r x, fw n r y)` is a remaining move of some origin of `g`. The forward direction applies `tcRot_back` with the inverse rotation `n - r % n`; the converse is `tcRot_back` with `r`. -/
theorem tc_rot (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (g : ℕ → ℕ) (hsum : ∑ z ∈ Finset.range n, g z = k) (r x y : ℕ) (hx : x < n) (hy : y < n) :
    (∃ D done, TCFrom n (fun z => g (fw n r z)) D done ∧ (x, y) ∈ tcRest n D done) ↔
      ∃ D done, TCFrom n g D done ∧ (fw n r x, fw n r y) ∈ tcRest n D done := by
  have : NeZero n := ⟨by omega⟩
  constructor
  · rintro ⟨D, done, hTC, hmem⟩
    have hsum' : ∑ z ∈ Finset.range n, g (fw n r z) = k := (tcRot_sum n g r).trans hsum
    have hx' := tcRot_inv n r x hx
    have hy' := tcRot_inv n r y hy
    obtain ⟨D', done', hTC', hmem'⟩ := tcRot_back n k hk hkn hc (fun z => g (fw n r z)) hsum'
      (n - r % n) (fw n r x) (fw n r y) (sRot_fw_lt n _ _) (sRot_fw_lt n _ _) D done hTC
      (by rw [hx'.2, hy'.2]; exact hmem)
    refine ⟨D', done', ⟨hTC'.1, hTC'.2.1, fun z hz => ?_⟩, hmem'⟩
    rw [← hTC'.2.2 z hz]
    show g z = g (fw n r (fw n (n - r % n) z))
    rw [(tcRot_inv n r z hz).1]
  · rintro ⟨D, done, hTC, hmem⟩
    exact tcRot_back n k hk hkn hc g hsum r x y hx hy D done hTC hmem

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams
