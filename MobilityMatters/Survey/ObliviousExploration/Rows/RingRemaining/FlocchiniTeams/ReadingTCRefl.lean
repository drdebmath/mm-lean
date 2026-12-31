module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.Rules
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.ReadingTCRot
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.ReadingSetupRefl

@[expose] public section

/-!
# Tower-Creation readings commute with reflections

Subtask of hub task 2394 (FlocchiniTeams/Reading.lean, `moveOf_spec`). See the brief.
[Flocchini2013Ring] Algorithmica 65(3) 2013, Section 3: Tower-Creation p.15.

Proof.  As `tc_rot` (ReadingTCRot.lean), with the reflection `z ↦ bw n a z`, an involution of the
nodes `0, …, n - 1` (`tcRefl_inv`).  An origin `D` (moves `done`) of `g` gives the origin
`D' z = D (bw n a z)` of the reflected configuration: `D` has `k` robots (`tcRot_mass`), `IsFinal`
is reflection invariant and the Tower-Creation players of `D'` are those of `D` reflected
(`tcRefl_final`: the type `D` is kept by `setupRot_kind` and `sRefl_kind`, the players by
`setupPlayers_refl`, ReadingSetupRefl.lean, task 2512).  The selection `done'` is the
duplicate-free list of the players of `D'` whose reflected pair lies in `done`; mapped by the
reflection it is a permutation of `done`, so it moves the same robots and `applyMoves` and `tcRest`
follow (`tcRefl_back`).  The converse is the same construction, the reflection being its own inverse.

| Item | Lean | Status | `#print axioms` |
|---|---|---|---|
| Tower-Creation readings commute with reflections | `tc_refl` | PROVED | propext, Classical.choice, Quot.sound |
| one direction | `tcRefl_back` | PROVED | propext, Classical.choice, Quot.sound |
| reflected no-towers-final configurations | `tcRefl_final` | PROVED | propext, Classical.choice, Quot.sound |
| the reflection is an involution, keeps the robots | `tcRefl_inv`, `tcRefl_sum` | PROVED | propext, Classical.choice, Quot.sound |
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

open MobilityMatters.Assemble.GraphRobots

/-- A pair of nodes reflected by `z ↦ bw n a z`. -/
def tcReflPair (n a : ℕ) (q : ℕ × ℕ) : ℕ × ℕ := (bw n a q.1, bw n a q.2)

/-- The reflection `z ↦ bw n a z` is an involution on the nodes `0, …, n - 1`: applying it twice returns `z` when `z < n`. Used by `tcRefl_inj`, `tcRefl_sum`, `tcRefl_back`, `tc_refl` and by ReadingEXRefl.lean (with `a = 0`). -/
theorem tcRefl_inv (n : ℕ) [NeZero n] (a z : ℕ) (hz : z < n) : bw n a (bw n a z) = z := by
  apply fb_cast_inj (sRot_bw_lt n _ _) hz
  simp only [sRot_bw_cast]; ring

/-- The reflection `bw n a` is injective on nodes below `n`: `bw n a u = bw n a v` with `u, v < n` gives `u = v`, by applying `tcRefl_inv` to both sides. Used in `tcRefl_back` (permutation and counting of the selection) and in ReadingEXRefl.lean. -/
theorem tcRefl_inj (n : ℕ) [NeZero n] (a u v : ℕ) (hu : u < n) (hv : v < n)
    (h : bw n a u = bw n a v) : u = v := by
  rw [← tcRefl_inv n a u hu, ← tcRefl_inv n a v hv, h]

/-- Reflecting a configuration `g` by `bw n a` keeps the total number of robots: the sum of `g (bw n a z)` over `z < n` equals the sum of `g z`. Proved by `Finset.sum_nbij'` with `bw n a` as its own inverse (`tcRefl_inv`). Used in `tc_refl` and in ReadingEXRefl.lean. -/
theorem tcRefl_sum (n : ℕ) [NeZero n] (g : ℕ → ℕ) (a : ℕ) :
    ∑ z ∈ Finset.range n, g (bw n a z) = ∑ z ∈ Finset.range n, g z := by
  apply Finset.sum_nbij' (fun z => bw n a z) (fun z => bw n a z)
  · intro z _; exact Finset.mem_range.2 (sRot_bw_lt n _ _)
  · intro z _; exact Finset.mem_range.2 (sRot_bw_lt n _ _)
  · intro z hz; exact tcRefl_inv n a z (Finset.mem_range.1 hz)
  · intro z hz; exact tcRefl_inv n a z (Finset.mem_range.1 hz)
  · intro z _; rfl

/-- The reflection of a no-towers-final configuration with `k` robots is no-towers-final, and its
Tower-Creation players are the reflected ones. -/
theorem tcRefl_final (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hcop : Nat.Coprime n k)
    (D : ℕ → ℕ) (hsumD : ∑ z ∈ Finset.range n, D z = k) (hfin : IsFinal n D) (a : ℕ) :
    IsFinal n (fun z => D (bw n a z)) ∧
      ∀ x y, x < n → y < n →
        ((x, y) ∈ tcPlayers n (fun z => D (bw n a z)) ↔ (bw n a x, bw n a y) ∈ tcPlayers n D) := by
  have hn : 0 < n := by omega
  have : NeZero n := ⟨by omega⟩
  have hkk : kk n D = k := by
    show (occ n D).length = k
    unfold occ
    exact (filter_length_eq_sum D n hfin.1).trans hsumD
  have hk0 : 0 < kk n D := by omega
  obtain ⟨hKE, s, hS⟩ := setupRot_shift n D a hn hk0
  have hkindE := setupRot_kind n D a hn hk0 hKE s hS
  let E : ℕ → ℕ := fun w => D (fw n a w)
  have hsumE : ∑ z ∈ Finset.range n, E z = k := (sRefl_sum_rot n hn D a).trans hsumD
  have hfreeE : ∀ z < n, E z ≤ 1 := fun z _ => hfin.1 _ (Nat.mod_lt _ hn)
  have hkE : 0 < kk n E := by rw [show kk n E = kk n D from hKE]; exact hk0
  obtain ⟨hK, c, hc, hσ⟩ := sRefl_index n E hn hkE
  have hbr := sRefl_exists_broken n k (by omega) hkn hcop E hsumE hfreeE
  have hkind0 := sRefl_kind n E hn hkE c hc hK hσ hbr
  have hfun : (fun z => D (bw n a z)) = fun z => E (bw n 0 z) := by
    funext z
    show D (bw n a z) = D (fw n a (bw n 0 z))
    rw [sRefl_bw_fw n hn]
  have hkindD' : kind n (fun z => D (bw n a z)) = .D := by
    rw [hfun]; exact hkind0.trans (hkindE.trans hfin.2)
  have e1 : setupPlayers n D = tcPlayers n D := by unfold setupPlayers; rw [hfin.2]
  have e2 : setupPlayers n (fun z => D (bw n a z)) = tcPlayers n (fun z => D (bw n a z)) := by
    unfold setupPlayers; rw [hkindD']
  refine ⟨⟨fun z _ => hfin.1 _ (sRot_bw_lt n _ _), hkindD'⟩, fun x y hx hy => ?_⟩
  rw [← e1, ← e2]
  exact setupPlayers_refl n k hk hkn hcop D hsumD hfin.1 a x y hx hy

/-- An origin of `g` whose remaining moves contain the reflected pair gives an origin of the
reflected configuration whose remaining moves contain the pair. -/
theorem tcRefl_back (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hcop : Nat.Coprime n k)
    (g : ℕ → ℕ) (hsum : ∑ z ∈ Finset.range n, g z = k) (a x y : ℕ) (hx : x < n) (hy : y < n)
    (D : ℕ → ℕ) (done : List (ℕ × ℕ)) (hTC : TCFrom n g D done)
    (hmem : (bw n a x, bw n a y) ∈ tcRest n D done) :
    ∃ D' done', TCFrom n (fun z => g (bw n a z)) D' done' ∧ (x, y) ∈ tcRest n D' done' := by
  have hn : 0 < n := by omega
  have : NeZero n := ⟨by omega⟩
  have hsumD : ∑ z ∈ Finset.range n, D z = k := (tcRot_mass n hn g D done hTC).trans hsum
  obtain ⟨hfin, hsel, hsame⟩ := hTC
  obtain ⟨hfin', hP⟩ := tcRefl_final n k hk hkn hcop D hsumD hfin a
  obtain ⟨done', hmem', hnd', hsub'⟩ : ∃ l : List (ℕ × ℕ),
      (∀ q, q ∈ l ↔ q ∈ tcPlayers n (fun z => D (bw n a z)) ∧ tcReflPair n a q ∈ done) ∧
        l.Nodup ∧ l.Sublist (tcPlayers n (fun z => D (bw n a z))) :=
    ⟨((tcPlayers n (fun z => D (bw n a z))).filter
        fun q => decide (tcReflPair n a q ∈ done)).dedup,
      fun q => by simp only [List.mem_dedup, List.mem_filter, decide_eq_true_eq],
      List.nodup_dedup _, (List.dedup_sublist _).trans (List.filter_sublist ..)⟩
  have hlt' : ∀ q ∈ done', q.1 < n ∧ q.2 < n := fun q hq =>
    tcRot_lt n hn _ q ((hmem' q).1 hq).1
  have hinj : ∀ q ∈ done', ∀ q' ∈ done', tcReflPair n a q = tcReflPair n a q' → q = q' := by
    intro q hq q' hq' h
    simp only [tcReflPair, Prod.mk.injEq] at h
    exact Prod.ext (tcRefl_inj n a _ _ (hlt' q hq).1 (hlt' q' hq').1 h.1)
      (tcRefl_inj n a _ _ (hlt' q hq).2 (hlt' q' hq').2 h.2)
  have hperm : (done'.map (tcReflPair n a)).Perm done := by
    rw [List.perm_ext_iff_of_nodup (List.Nodup.map_on hinj hnd')
      (List.Nodup.of_map Prod.fst hsel.2)]
    intro z
    constructor
    · intro hz
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hz
      exact ((hmem' q).1 hq).2
    · intro hz
      have hzl := tcRot_lt n hn D z (hsel.1.subset hz)
      have e1 := tcRefl_inv n a z.1 hzl.1
      have e2 := tcRefl_inv n a z.2 hzl.2
      have hz' : tcReflPair n a (bw n a z.1, bw n a z.2) = z := by
        simp only [tcReflPair, e1, e2]
      refine List.mem_map.2 ⟨(bw n a z.1, bw n a z.2), ?_, hz'⟩
      rw [hmem']
      refine ⟨(hP _ _ (sRot_bw_lt n _ _) (sRot_bw_lt n _ _)).2 ?_, by rw [hz']; exact hz⟩
      rw [e1, e2]; exact hsel.1.subset hz
  have hfst : (done'.map Prod.fst).Nodup := by
    apply List.Nodup.of_map (bw n a)
    rw [List.map_map]
    have h := (hperm.map Prod.fst).symm
    rw [List.map_map] at h
    exact h.nodup_iff.1 hsel.2
  have hcnt : ∀ f : ℕ × ℕ → ℕ, (∀ q ∈ done', f q < n) →
      (∀ q, f (tcReflPair n a q) = bw n a (f q)) → ∀ z < n,
      (done'.filter fun q => f q == z).length = (done.filter fun q => f q == bw n a z).length := by
    intro f hf hfr z hz
    rw [← (hperm.filter (fun q => f q == bw n a z)).length_eq, List.filter_map, List.length_map]
    congr 1
    apply List.filter_congr
    intro q hq
    simp only [Function.comp_apply, hfr]
    rw [Bool.eq_iff_iff]
    simp only [beq_iff_eq]
    exact ⟨fun h => by rw [h], fun h => tcRefl_inj n a _ _ (hf q hq) hz h⟩
  have hsame' : SameOn n (fun z => g (bw n a z)) (applyMoves (fun z => D (bw n a z)) done') := by
    intro z hz
    have h := hsame (bw n a z) (sRot_bw_lt n _ _)
    simp only [applyMoves] at h ⊢
    rw [h, hcnt Prod.snd (fun q hq => (hlt' q hq).2) (fun _ => rfl) z hz,
      hcnt Prod.fst (fun q hq => (hlt' q hq).1) (fun _ => rfl) z hz]
  have hrest : (x, y) ∈ tcRest n (fun z => D (bw n a z)) done' := by
    unfold tcRest at hmem ⊢
    rw [List.mem_filter] at hmem ⊢
    refine ⟨(hP x y hx hy).2 hmem.1, ?_⟩
    have h2 : bw n a x ∉ done.map Prod.fst := by simpa using hmem.2
    have h3 : x ∉ done'.map Prod.fst := by
      intro h
      obtain ⟨q, hq, hqa⟩ := List.mem_map.1 h
      exact h2 (List.mem_map.2 ⟨tcReflPair n a q, ((hmem' q).1 hq).2, by simp [tcReflPair, hqa]⟩)
    simpa using h3
  exact ⟨_, done', ⟨hfin', ⟨hsub', hfst⟩, hsame'⟩, hrest⟩

/-- Tower-Creation readings commute with reflections ([Flocchini2013Ring], Section 3, p. 15): for `17 ≤ k < n`, `n` coprime to `k` and `g` with `k` robots, some origin of the reflected configuration `g ∘ bw n a` has the pair `(x, y)` among its remaining moves iff some origin of `g` has the reflected pair `(bw n a x, bw n a y)` among its remaining moves (`x, y < n`). Each direction is `tcRefl_back`; the forward one first transports `g` back with `tcRefl_inv`. Used in Reading.lean and TowersReading.lean. -/
theorem tc_refl (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (g : ℕ → ℕ) (hsum : ∑ z ∈ Finset.range n, g z = k) (a x y : ℕ) (hx : x < n) (hy : y < n) :
    (∃ D done, TCFrom n (fun z => g (bw n a z)) D done ∧ (x, y) ∈ tcRest n D done) ↔
      ∃ D done, TCFrom n g D done ∧ (bw n a x, bw n a y) ∈ tcRest n D done := by
  have : NeZero n := ⟨by omega⟩
  constructor
  · rintro ⟨D, done, hTC, hmem⟩
    have hsum' : ∑ z ∈ Finset.range n, g (bw n a z) = k := (tcRefl_sum n g a).trans hsum
    obtain ⟨D', done', hTC', hmem'⟩ := tcRefl_back n k hk hkn hc (fun z => g (bw n a z)) hsum'
      a (bw n a x) (bw n a y) (sRot_bw_lt n _ _) (sRot_bw_lt n _ _) D done hTC
      (by rw [tcRefl_inv n a x hx, tcRefl_inv n a y hy]; exact hmem)
    refine ⟨D', done', ⟨hTC'.1, hTC'.2.1, fun z hz => ?_⟩, hmem'⟩
    rw [← hTC'.2.2 z hz]
    show g z = g (bw n a (bw n a z))
    rw [tcRefl_inv n a z hz]
  · rintro ⟨D, done, hTC, hmem⟩
    exact tcRefl_back n k hk hkn hc g hsum a x y hx hy D done hTC hmem

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams
