module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.Rules
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.ReadingBlocks
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.TowersTargets
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.TowersGeometry
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.TowersOrigin

@[expose] public section

/-!
# An uncompleted-towers configuration with two or more towers comes from two even blocks, and no tower has k/2-2 occupied nodes on a side

Hub task 2931 (subtask of 2899).  [Flocchini2013Ring] Algorithmica 65(3) 2013, Sec. 3.3 pp.15-16
(Tower-Creation, uncompleted-towers configurations).

Proof.  A selection `done` (distinct sources, sublist of `tcPlayers`) that leaves a move undone
has fewer pairs than any list covering the sources of `tcPlayers` (`tct_count`).  By
`final_blocks` the origin `D` has one block, or two blocks; one block has at most two sources
(`tt_shape`), against `2 ≤ done.length`.  Two blocks have `k / 2` robots each (they partition the
`k` robots); for odd `k / 2` they have two sources, again too few, so `k % 4 = 0`, and there are at
most four sources, so `done.length ≤ 3`.  A tower `x` is a target of `done` (`to_facts`), at block
offset `k/4 - 2` or `k/4 + 1` (`tt_shape`, even branch).  Its source, at distance `1` on one side,
is empty in `g`.  On the other side the node next to the block (offset `-1` or `k/2`) is empty in
`D` and is no target (targets are occupied in `D`, `tg_adj`), so it is empty in `g`; it lies at
distance `k/4 - 1 < k/2 - 2`.

| Source | Lean | Status | Axioms |
|---|---|---|---|
| Flocchini2013Ring §3.3–3.4 | `tde_tc_two` | PROVED | propext, Classical.choice, Quot.sound |
| counting the sources | `tct_count` | PROVED | propext, Classical.choice, Quot.sound |
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

/-- A selection with distinct sources that leaves a pair of `P` undone is shorter than every list
covering the sources of `P`. -/
theorem tct_count (P done : List (ℕ × ℕ)) (T : List ℕ) (hsub : done.Sublist P)
    (hnd : (done.map Prod.fst).Nodup) (hT : ∀ p ∈ P, p.1 ∈ T)
    (hrest : P.filter (fun q => !(done.map Prod.fst).contains q.1) ≠ []) :
    done.length + 1 ≤ T.length := by
  obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ hrest
  rw [List.mem_filter] at hp
  obtain ⟨hpP, hpn⟩ := hp
  have hpn' : p.1 ∉ done.map Prod.fst := by
    intro h
    rw [List.contains_iff_mem.mpr h] at hpn
    simp at hpn
  have hL : (p.1 :: done.map Prod.fst).Nodup := List.nodup_cons.2 ⟨hpn', hnd⟩
  have hsubT : (p.1 :: done.map Prod.fst) ⊆ T := by
    intro a ha
    rcases List.mem_cons.1 ha with rfl | ha
    · exact hT p hpP
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ha
      exact hT q (hsub.subset hq)
  have := (hL.subperm hsubT).length_le
  simpa using this

/-- Moving forward by `i` from the node reached by moving forward by `a` from `P` on the ring of `n` nodes is the same as moving forward by `a + i` from `P`. -/
theorem tct_fw_add (n P a i : ℕ) : fw n (fw n P a) i = fw n P (a + i) := by
  unfold fw; rw [Nat.mod_add_mod, Nat.add_assoc]

/-- For `17 ≤ k < n` with `n` and `k` coprime, an origin `D` with `k` robots in total, and an uncompleted-towers configuration `g` (`TCFrom n g D done`) with moves left undone (`tcRest n D done ≠ []`) and at least two selected moves, we get `k % 4 = 0` and `done.length ≤ 3`. Moreover no tower node `x` (with `2 ≤ g x`) has all of the `k/2 - 2` nodes on one side occupied, in the forward or in the backward direction. -/
theorem tde_tc_two (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (g D : ℕ → ℕ) (done : List (ℕ × ℕ))
    (hDsum : ∑ x ∈ Finset.range n, D x = k) (hTC : TCFrom n g D done)
    (hrest : tcRest n D done ≠ []) (h2 : 2 ≤ done.length) :
    k % 4 = 0 ∧ done.length ≤ 3 ∧
      ∀ x < n, 2 ≤ g x →
        ¬ (∀ i < k / 2 - 2, 0 < g (fw n x i)) ∧ ¬ (∀ i < k / 2 - 2, 0 < g (bw n x i)) := by
  have hn : 0 < n := by omega
  have : NeZero n := ⟨by omega⟩
  obtain ⟨A1, A2, -⟩ := to_facts n k hk hkn hc g D done hDsum hTC
  have hle2 := (tc_partial_geometry n k hk hkn hc g D done hDsum hTC).2.2
  obtain ⟨hD, hsel, hsame⟩ := hTC
  obtain ⟨hKk, hd, hl1, hl2, hbig, hone⟩ := final_blocks n k hk hkn hc D hDsum hD
  have hK : 2 ≤ kk n D := by omega
  have hK0 : 0 < kk n D := by omega
  obtain ⟨m0, hm0⟩ := fb_exists_false n D hK (by omega) hd
  have hsubP : ∀ q ∈ done, q ∈ tcPlayers n D := fun q hq => hsel.1.subset hq
  have hcount : ∀ T : List ℕ, (∀ p ∈ tcPlayers n D, p.1 ∈ T) → done.length + 1 ≤ T.length :=
    fun T hT => tct_count _ _ T hsel.1 hsel.2 hT hrest
  have hpw : (firsts n D).Pairwise (· < ·) := by
    unfold firsts robots; exact List.pairwise_lt_range.filter _
  obtain ⟨f1, f2, hl, h12⟩ : ∃ f1 f2, firsts n D = [f1, f2] ∧ f1 < f2 := by
    match h : firsts n D, hl1, hl2, hpw with
    | [], h1, _, _ => simp at h1
    | [f], _, _, _ =>
      exfalso
      have := hcount [(blockNodes n D f).getD (bsize n D f / 2 - 1) 0,
        (blockNodes n D f).getD (bsize n D f / 2) 0] (by
          intro p hp
          obtain ⟨f', hf', hsh⟩ := tt_shape n D p hp
          have hff : f' = f := by rw [h] at hf'; simpa using hf'
          rw [hff] at hsh
          rcases hsh with ⟨-, e, -⟩ | ⟨-, ⟨e, -⟩ | ⟨e, -⟩⟩ <;> rw [e] <;> simp)
      simp only [List.length_cons, List.length_nil] at this
      omega
    | [f1, f2], _, _, hp => exact ⟨f1, f2, rfl, by simpa using hp⟩
    | _ :: _ :: _ :: _, _, h2', _ => simp only [List.length_cons] at h2'; omega
  have hf1 : f1 ∈ firsts n D := by rw [hl]; simp
  have hf2 : f2 ∈ firsts n D := by rw [hl]; simp
  obtain ⟨hf1K, hfl1, r1, hr1, hbs1, hall1, hfalse1⟩ := fb_first_data n D hK m0 hm0 f1 hf1
  obtain ⟨hf2K, hfl2, r2, hr2, hbs2, hall2, hfalse2⟩ := fb_first_data n D hK m0 hm0 f2 hf2
  have hn1 : (f1 + r1 + 1) % kk n D = f1 ∨ (f1 + r1 + 1) % kk n D = f2 := by
    have := exc_next_first n D (f1 + r1) hK0 hfalse1; rw [hl] at this; simpa using this
  have hn2 : (f2 + r2 + 1) % kk n D = f1 ∨ (f2 + r2 + 1) % kk n D = f2 := by
    have := exc_next_first n D (f2 + r2) hK0 hfalse2; rw [hl] at this; simpa using this
  have hm1 := exc_mod2 (f1 + r1 + 1) (kk n D) (by omega)
  have hm2 := exc_mod2 (f2 + r2 + 1) (kk n D) (by omega)
  have hne1 : (f1 + r1 + 1) % kk n D ≠ f1 := by
    intro h
    have h1 := hall1 (f2 - 1 - f1) (by omega)
    have e : link n D (f1 + (f2 - 1 - f1)) = link n D (f2 + kk n D - 1) := by
      apply exc_link_congr
      have := exc_mod2 (f1 + (f2 - 1 - f1)) (kk n D) (by omega)
      have := exc_mod2 (f2 + kk n D - 1) (kk n D) (by omega)
      omega
    rw [e, hfl2] at h1; simp at h1
  have hne2 : (f2 + r2 + 1) % kk n D ≠ f2 := by
    intro h
    have h1 := hall2 (f1 + kk n D - 1 - f2) (by omega)
    have e : f2 + (f1 + kk n D - 1 - f2) = f1 + kk n D - 1 := by omega
    rw [e, hfl1] at h1; simp at h1
  have hsum2 : r1 + r2 + 2 = kk n D := by omega
  have hb1 := hbig f1 hf1
  have hb2 := hbig f2 hf2
  have hkev : k % 2 = 0 := by
    by_contra hko
    have := hone (by omega)
    rw [hl] at this
    simp at this
  have hs1 : bsize n D f1 = k / 2 := by omega
  have hs2 : bsize n D f2 = k / 2 := by omega
  have hmem2 : ∀ f ∈ firsts n D, f = f1 ∨ f = f2 := by
    intro f hf; rw [hl] at hf; simpa using hf
  have hk4 : k % 4 = 0 := by
    by_contra h4
    have := hcount [(blockNodes n D f1).getD (k / 2 / 2) 0,
      (blockNodes n D f2).getD (k / 2 / 2) 0] (by
        intro p hp
        obtain ⟨f', hf', hsh⟩ := tt_shape n D p hp
        rcases hmem2 f' hf' with hff | hff
        · rw [hff, hs1] at hsh
          rcases hsh with ⟨-, e, -⟩ | ⟨hev, -⟩
          · rw [e]; simp
          · omega
        · rw [hff, hs2] at hsh
          rcases hsh with ⟨-, e, -⟩ | ⟨hev, -⟩
          · rw [e]; simp
          · omega)
    simp only [List.length_cons, List.length_nil] at this
    omega
  have hle3 : done.length ≤ 3 := by
    have := hcount [(blockNodes n D f1).getD (k / 2 / 2 - 1) 0,
      (blockNodes n D f1).getD (k / 2 / 2) 0, (blockNodes n D f2).getD (k / 2 / 2 - 1) 0,
      (blockNodes n D f2).getD (k / 2 / 2) 0] (by
        intro p hp
        obtain ⟨f', hf', hsh⟩ := tt_shape n D p hp
        rcases hmem2 f' hf' with hff | hff
        · rw [hff, hs1] at hsh
          rcases hsh with ⟨-, e, -⟩ | ⟨-, ⟨e, -⟩ | ⟨e, -⟩⟩ <;> rw [e] <;> simp
        · rw [hff, hs2] at hsh
          rcases hsh with ⟨-, e, -⟩ | ⟨-, ⟨e, -⟩ | ⟨e, -⟩⟩ <;> rw [e] <;> simp)
    simp only [List.length_cons, List.length_nil] at this
    omega
  refine ⟨hk4, hle3, ?_⟩
  intro x hx hx2
  have hgx : g x = 2 := le_antisymm (hle2 x hx) hx2
  obtain ⟨s, hs⟩ := (A1 x hx).1 hgx
  have hsz : g s = 0 := A2 _ hs
  have hzero : ∀ z < n, D z = 0 → g z = 0 := by
    intro z hz hDz
    rw [hsame z hz]
    unfold applyMoves
    have e : (done.filter fun q => q.2 == z) = [] := by
      rw [List.filter_eq_nil_iff]
      intro q hq hqz
      have h1 := (tg_adj n k hk hkn hc D hDsum hD q (hsubP q hq)).2.2.2
      rw [beq_iff_eq.mp hqz, hDz] at h1
      omega
    rw [e, hDz]; simp
  obtain ⟨f, hf, hsh⟩ := tt_shape n D _ (hsubP _ hs)
  have hbs : bsize n D f = k / 2 := by
    rcases hmem2 f hf with rfl | rfl
    · exact hs1
    · exact hs2
  obtain ⟨hfK, hfl, r, hr, hbsr, hall, hfalse⟩ := fb_first_data n D hK m0 hm0 f hf
  have hrk : r + 1 = k / 2 := by omega
  have hPn : pj n D f < n := (pj_occupied n D hK0 f).1
  have hrun := exc_run_pos n D hK (by omega) f r hall
  have hblk : ∀ t < k / 2, (blockNodes n D f).getD t 0 = fw n (pj n D f) t := by
    intro t ht
    rw [exc_block_getD n D f t (by omega), hrun t (by omega)]
  rw [hbs] at hsh
  dsimp only at hsh
  rcases hsh with ⟨hodd2, -⟩ | ⟨-, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩
  · omega
  · -- the tower at offset `k/4 - 2`, its source at `k/4 - 1`
    rw [hblk _ (by omega)] at e1
    rw [hblk _ (by omega)] at e2
    refine ⟨fun hA => ?_, fun hB => ?_⟩
    · have := hA 1 (by omega)
      have e : fw n x 1 = s := by
        rw [e1, e2, tct_fw_add]; congr 1; omega
      rw [e, hsz] at this; omega
    · have := hB (k / 2 / 2 - 1) (by omega)
      have e : bw n x (k / 2 / 2 - 1) = ((pj n D f : ZMod n) - 1).val := by
        obtain ⟨a, ha⟩ : ∃ a, k / 2 / 2 - 2 = a := ⟨_, rfl⟩
        rw [e2, fb_bw_cast n _ _ (by omega), fb_fw_cast, ZMod.natCast_zmod_val, ha,
          show k / 2 / 2 - 1 = a + 1 by omega]
        congr 1; push_cast; ring
      rw [e, hzero _ (ZMod.val_lt _) (fb_before_empty n D hK hd f hfl)] at this
      omega
  · -- the tower at offset `k/4 + 1`, its source at `k/4`
    rw [hblk _ (by omega)] at e1
    rw [hblk _ (by omega)] at e2
    refine ⟨fun hA => ?_, fun hB => ?_⟩
    · have := hA (k / 2 / 2 - 1) (by omega)
      have e : fw n x (k / 2 / 2 - 1) = ((pj n D f : ZMod n) + r + 1).val := by
        rw [e2, tct_fw_add, show k / 2 / 2 + 1 + (k / 2 / 2 - 1) = r + 1 by omega, fb_fw_cast]
        congr 1; push_cast; ring
      rw [e, hzero _ (ZMod.val_lt _) (fb_after_empty n D hK hd f r hall hfalse)] at this
      omega
    · have := hB 1 (by omega)
      have e : bw n x 1 = s := by
        obtain ⟨a, ha⟩ : ∃ a, k / 2 / 2 = a := ⟨_, rfl⟩
        rw [e1, e2, ha, fb_bw_cast n _ 1 (by omega), fb_fw_cast, fb_fw_cast,
          ZMod.natCast_zmod_val]
        congr 1; push_cast; ring
      rw [e, hsz] at this; omega

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams
