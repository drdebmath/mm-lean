module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpOcc
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.Aperiodic

@[expose] public section

/-!
# Set-Up type C: the players move to empty nodes, one player per destination

Subtask of hub task 2395 (FlocchiniTeams/SetUpStep.lean). See the brief.
Source: [Flocchini2013Ring] Algorithmica 65(3) 2013, Section 3.2, pp. 8-12 (type C, p. 9).

In type C (`safeC_kindC`) no robot is isolated, every block is leading and `dmin ≥ 2`. A type-C player
is a leader `j`; it steps to `inward j`. If `link j`, that is `fw (pj j) 1`, strictly inside the
gap `gap j = dmin ≥ 2`; otherwise `link (j - 1)` holds (not isolated) and `bw (pj j) 1` is the node
`gap (j-1) - 1` after robot `j - 1`, strictly inside that gap. Both are empty (`between_empty`).

Two leaders with one destination either have the same source, or are a leader `j` stepping forward
and a leader `j'` stepping backward with `pj j' = pj j + 2` (`safeC_no_meet`). Then `gap j = 2 = dmin`,
`j' ≡ j + 1`, and `gap j' > 2`. Equal views (`safeC_leader_view`, `fb_lexLe_antisymm`) give a rotation or a
reflection of the configuration (`safeC_view_eq_cases`); aperiodicity (`rotation_eq_zero`) rules out the
rotation, so the reflection with axis `pj j + pj j'` holds. It maps the empty node `pj j' + 2` to
`pj j - 2`, so `link (j - 1)` fails and `{j, j+1}` is a whole block. The block starting at `j + 2`
(`k ≥ 17` robots) must contain a leader `j''` (type C: every block leading); its view equals that
of `j`, so `pj j''` is `pj j` (rotation) or `pj j'` (the unique axis, `reflection_unique`), whose
block starts at `j`, not at `j + 2`: contradiction.

| Item | Lean | Status | `#print axioms` |
|---|---|---|---|
| type C players: empty destinations, distinct sources have distinct destinations | `playersC_safe` | PROVED | propext, Classical.choice, Quot.sound |
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

open MobilityMatters.Assemble.GraphRobots

/-- For `a < 2 * K`, `a % K` is `a` when `a < K` and `a - K` otherwise (one wrap-around of the modulus). -/
theorem safeC_mod2 (a K : ℕ) (h : a < 2 * K) : a % K = if a < K then a else a - K := by
  split_ifs with ha
  · exact Nat.mod_eq_of_lt ha
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- For `a, b < 2 * K`, if the two case-split reductions `if a < K then a else a - K` and `if b < K then b else b - K` agree, then `a % K = b % K`. Follows from `safeC_mod2`. -/
theorem safeC_mod2_eq (a b K : ℕ) (ha : a < 2 * K) (hb : b < 2 * K)
    (h : (if a < K then a else a - K) = (if b < K then b else b - K)) : a % K = b % K := by
  rw [safeC_mod2 a K ha, safeC_mod2 b K hb]; exact h

/-- `vmax l m` is one of its two arguments, `l` or `m`. -/
theorem safeC_vmax_cases (l m : List ℕ) : vmax l m = l ∨ vmax l m = m := by
  unfold vmax; split_ifs <;> simp

/-- Old name of `cast_fw`, for files outside the scope of hub task 4638. -/
alias safeC_fw_cast := cast_fw

/-- Old name of `cast_bw`, for files outside the scope of hub task 4638. -/
alias safeC_bw_cast := cast_bw

/-- Old name of `exc_link_congr`, for files outside the scope of hub task 4638. -/
alias safeC_link_congr := exc_link_congr

/-- For `0 < n`, the node `fw n x t` reached by moving `t` steps forward from `x` on the ring of `n` nodes is `< n` (it is a residue mod `n`). -/
theorem safeC_fw_lt (n x t : ℕ) (hn : 0 < n) : fw n x t < n := Nat.mod_lt _ hn

/-- For `0 < n`, the node `bw n x t` reached by moving `t` steps backward from `x` on the ring of `n` nodes is `< n` (it is a residue mod `n`). -/
theorem safeC_bw_lt (n x t : ℕ) (hn : 0 < n) : bw n x t < n := Nat.mod_lt _ hn

/-- For nodes `x` and `y` on the ring of `n` nodes, both below `n` (`hx : x < n` and `hy : y < n`), equality of their casts to `ZMod n` (`(x : ZMod n) = y`) implies `x = y`. Thus casting nodes in range to `ZMod n` is injective. -/
theorem safeC_cast_inj (n x y : ℕ) (hx : x < n) (hy : y < n) (h : (x : ZMod n) = y) : x = y := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h

/-- With `0 < kk n g` (`hk`), the forward distance `gap n g i` from robot `i` to robot `i + 1` casts in `ZMod n` to the difference of the casts of their occupied nodes: `((gap n g i : ℕ) : ZMod n) = (pj n g (i + 1) : ZMod n) - pj n g i`. No bound on `i` is needed, since `pj n g` is indexed modulo `kk n g`. -/
theorem safeC_gap_cast (n : ℕ) (g : ℕ → ℕ) (hk : 0 < kk n g) (i : ℕ) :
    ((gap n g i : ℕ) : ZMod n) = (pj n g (i + 1) : ZMod n) - pj n g i := by
  have h := (pj_occupied n g hk i).1
  rw [gap, ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self]
  ring

/-- The occupied-node function `pj n g` is periodic with period `kk n g`: for every `j`, `pj n g (j + kk n g) = pj n g j`. This holds because `pj` reads the occupied-node list at index `j % kk n g`. -/
theorem safeC_pj_add (n : ℕ) (g : ℕ → ℕ) (j : ℕ) : pj n g (j + kk n g) = pj n g j := by
  unfold pj; rw [Nat.add_mod_right]

/-- With `0 < kk n g` (`hk`), if two robot indices `j` and `j'` occupy the same node (`pj n g j = pj n g j'`), then they are the same robot modulo the number of robots: `j % kk n g = j' % kk n g`. The occupied-node list has no duplicates, so equal nodes force equal indices in that list. -/
theorem safeC_pj_inj (n : ℕ) (g : ℕ → ℕ) (hk : 0 < kk n g) (j j' : ℕ) (h : pj n g j = pj n g j') :
    j % kk n g = j' % kk n g := by
  rw [pj_eq n g hk j, pj_eq n g hk j'] at h
  exact (List.Nodup.getElem_inj_iff (occ_pairwise n g).nodup).mp h

/-- With `0 < kk n g` (`hk`), if the link into robot `i` from the preceding robot fails, i.e. `link n g (i + kk n g - 1) = false`, then `bwdRun n g i = 0`. The backward run counts consecutive links `i - 1, i - 2, …` from `i`, and its first checked link is exactly the one that fails. -/
theorem safeC_bwdRun_zero (n : ℕ) (g : ℕ → ℕ) (hk : 0 < kk n g) (i : ℕ)
    (h : link n g (i + kk n g - 1) = false) : bwdRun n g i = 0 := by
  unfold bwdRun
  obtain ⟨K', hK'⟩ : ∃ K', kk n g = K' + 1 := ⟨kk n g - 1, by omega⟩
  rw [hK'] at h ⊢
  rw [show i + (K' + 1) - 1 = i + K' by omega] at h
  rw [List.range_succ_eq_map, List.takeWhile_cons]
  simp [h]

/-- With `2 ≤ kk n g` (`hk`), if the link into robot `i` holds (`link n g (i + kk n g - 1) = true`) but the next link backward fails (`link n g (i + kk n g - 1 - 1) = false`), then `bwdRun n g i = 1`: exactly one backward link in a row. -/
theorem safeC_bwdRun_one (n : ℕ) (g : ℕ → ℕ) (hk : 2 ≤ kk n g) (i : ℕ)
    (h1 : link n g (i + kk n g - 1) = true) (h2 : link n g (i + kk n g - 1 - 1) = false) :
    bwdRun n g i = 1 := by
  unfold bwdRun
  obtain ⟨K', hK'⟩ : ∃ K', kk n g = K' + 2 := ⟨kk n g - 2, by omega⟩
  rw [hK'] at h1 h2 ⊢
  rw [show i + (K' + 2) - 1 = i + (K' + 1) by omega] at h1
  rw [show i + (K' + 2) - 1 - 1 = i + K' by omega] at h2
  rw [List.range_succ_eq_map, List.range_succ_eq_map]
  simp [h1, h2]

/-- If `kind n g = .C` (`hK`), then the configuration has no isolated robot and every block is leading, and its interdistance is at least `2`: for all `i < kk n g`, `isolated n g i = false` and `leading n g i = true`, and `2 ≤ dmin n g`. These are exactly the three conditions selecting type `C` in `kind`, after the type `A` and type `B1`/`B2` cases have been excluded. -/
theorem safeC_kindC (n : ℕ) (g : ℕ → ℕ) (hK : kind n g = .C) :
    (∀ i < kk n g, isolated n g i = false) ∧ (∀ i < kk n g, leading n g i = true) ∧
      2 ≤ dmin n g := by
  unfold kind at hK
  split_ifs at hK with h1 h2 h3 h4
  simp only [robots, List.any_eq_true, List.mem_range, not_exists, not_and,
    Bool.not_eq_true] at h1 h2
  refine ⟨h1, fun i hi => ?_, h4⟩
  have := h2 i hi
  simpa using this

/-- For a robot placement `c : Fin k → ZMod n`, the occupancy `cfgOf c` at the node `fw n x t` reached by `t` forward steps from `x` equals the number of robots at the corresponding residue: `ringCount c ((x : ZMod n) + t)`. -/
theorem safeC_cfg_fw {n k : ℕ} (c : Fin k → ZMod n) (x t : ℕ) :
    cfgOf c (fw n x t) = ringCount c ((x : ZMod n) + t) := by
  unfold cfgOf; rw [cast_fw]

/-- For `0 < n` (`hn`) and a robot placement `c : Fin k → ZMod n`, the occupancy `cfgOf c` at the node `bw n x t` reached by `t` backward steps from `x` equals the number of robots at the corresponding residue: `ringCount c ((x : ZMod n) - t)`. -/
theorem safeC_cfg_bw {n k : ℕ} (hn : 0 < n) (c : Fin k → ZMod n) (x t : ℕ) :
    cfgOf c (bw n x t) = ringCount c ((x : ZMod n) - t) := by
  unfold cfgOf; rw [cast_bw n x t hn]

/-- For a robot placement `c : Fin k → ZMod n` with `NeZero n`, counting robots node by node over the whole ring gives all `k` robots: `∑ z, ringCount c z = k`. The fibers of `c` over the nodes `z : ZMod n` partition the `k` robots. -/
theorem safeC_sum_ring {n k : ℕ} [NeZero n] (c : Fin k → ZMod n) : ∑ z, ringCount c z = k := by
  have h := Finset.card_eq_sum_card_fiberwise (f := c) (s := Finset.univ) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_univ, Fintype.card_fin] at h
  exact h.symm

/-- Let `f1` and `f2` map every step `t` to a node below `n` (`hf1`, `hf2`), and let `g` have at most one robot per node (`hfree : ∀ x < n, g x ≤ 1`). If the capped occupancy sequences along `f1` and `f2` agree over all `t < n` (`h`, with `min (g _) 2` capping each value), then the uncapped occupancies agree pointwise: for all `t < n`, `g (f1 t) = g (f2 t)`. The cap is inert because every value is at most `1`. -/
theorem safeC_seq_pt (n : ℕ) (g : ℕ → ℕ) (f1 f2 : ℕ → ℕ) (hf1 : ∀ t, f1 t < n) (hf2 : ∀ t, f2 t < n)
    (hfree : ∀ x < n, g x ≤ 1)
    (h : (List.range n).map (fun t => min (g (f1 t)) 2) =
      (List.range n).map (fun t => min (g (f2 t)) 2)) : ∀ t < n, g (f1 t) = g (f2 t) := by
  intro t ht
  have e := List.map_inj_left.mp h t (List.mem_range.mpr ht)
  have a := hfree _ (hf1 t)
  have b := hfree _ (hf2 t)
  omega

/-- Two nodes with the same view: equal, or swapped by a reflection of the configuration. -/
theorem safeC_view_eq_cases {n k : ℕ} (hn : 0 < n) (hc : Nat.Coprime n k) (c : Fin k → ZMod n)
    (hfree : ∀ x < n, cfgOf c x ≤ 1) (x y : ℕ) (hx : x < n) (hy : y < n)
    (h : viewAt n (cfgOf c) x = viewAt n (cfgOf c) y) :
    x = y ∨ ∀ z : ZMod n, ringCount c (((x : ZMod n) + y) - z) = ringCount c z := by
  have : NeZero n := ⟨by omega⟩
  have hsum := safeC_sum_ring c
  have fwl : ∀ a t, fw n a t < n := fun a t => Nat.mod_lt _ hn
  have bwl : ∀ a t, bw n a t < n := fun a t => Nat.mod_lt _ hn
  have rot : (∀ z : ZMod n, ringCount c (z + ((y : ZMod n) - x)) = ringCount c z) → x = y := by
    intro hr
    have := rotation_eq_zero hc (ringCount c) hsum _ hr
    exact (safeC_cast_inj n y x hy hx (sub_eq_zero.mp this)).symm
  unfold viewAt at h
  rcases safeC_vmax_cases (seqF n (cfgOf c) x) (seqB n (cfgOf c) x) with hx' | hx' <;>
    rcases safeC_vmax_cases (seqF n (cfgOf c) y) (seqB n (cfgOf c) y) with hy' | hy' <;>
    rw [hx', hy'] at h <;> simp only [seqF, seqB] at h
  · have H := safeC_seq_pt n _ _ _ (fwl x) (fwl y) hfree h
    left; apply rot; intro z
    have e := H _ (ZMod.val_lt (z - (x : ZMod n)))
    rw [safeC_cfg_fw, safeC_cfg_fw, ZMod.natCast_zmod_val] at e
    rw [show (x : ZMod n) + (z - (x : ZMod n)) = z by ring, show (y : ZMod n) + (z - (x : ZMod n)) = z + (y - x) by ring]
      at e
    exact e.symm
  · have H := safeC_seq_pt n _ _ _ (fwl x) (bwl y) hfree h
    right; intro z
    have e := H _ (ZMod.val_lt (z - (x : ZMod n)))
    rw [safeC_cfg_fw, safeC_cfg_bw hn, ZMod.natCast_zmod_val] at e
    rw [show (x : ZMod n) + (z - (x : ZMod n)) = z by ring,
      show (y : ZMod n) - (z - (x : ZMod n)) = (x + y) - z by ring] at e
    exact e.symm
  · have H := safeC_seq_pt n _ _ _ (bwl x) (fwl y) hfree h
    right; intro z
    have e := H _ (ZMod.val_lt ((x : ZMod n) - z))
    rw [safeC_cfg_bw hn, safeC_cfg_fw, ZMod.natCast_zmod_val] at e
    rw [show (x : ZMod n) - ((x : ZMod n) - z) = z by ring,
      show (y : ZMod n) + ((x : ZMod n) - z) = (x + y) - z by ring] at e
    exact e.symm
  · have H := safeC_seq_pt n _ _ _ (bwl x) (bwl y) hfree h
    left; apply rot; intro z
    have e := H _ (ZMod.val_lt ((x : ZMod n) - z))
    rw [safeC_cfg_bw hn, safeC_cfg_bw hn, ZMod.natCast_zmod_val] at e
    rw [show (x : ZMod n) - ((x : ZMod n) - z) = z by ring,
      show (y : ZMod n) - ((x : ZMod n) - z) = z + (y - x) by ring] at e
    exact e.symm

/-- Two leaders have the same view. -/
theorem safeC_leader_view (n : ℕ) (g : ℕ → ℕ) (j j' : ℕ) (hj : j < kk n g) (hj' : j' < kk n g)
    (lj : leader n g j = true) (lj' : leader n g j' = true) :
    viewAt n g (pj n g j) = viewAt n g (pj n g j') := by
  simp only [leader, List.all_eq_true, List.mem_range] at lj lj'
  exact fb_lexLe_antisymm _ _ (lj' j hj) (lj j' hj')

/-- A leader stepping forward and a leader two nodes ahead stepping backward cannot both be
type-C players. -/
theorem safeC_no_meet {n k : ℕ} (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (c : Fin k → ZMod n) (g : ℕ → ℕ) (hgc : g = cfgOf c) (hfree : ∀ x < n, g x ≤ 1)
    (hK : kind n g = .C) (j j' : ℕ) (hj : j < kk n g) (hj' : j' < kk n g)
    (lj : leader n g j = true) (lj' : leader n g j' = true)
    (hl : link n g j = true) (hl' : link n g j' = false)
    (hpos : (pj n g j' : ZMod n) = pj n g j + 2) : False := by
  have hn : 0 < n := by omega
  have : NeZero n := ⟨by omega⟩
  have hcnt : ∀ x : ℕ, g x = ringCount c (x : ZMod n) := fun x => by rw [hgc]; rfl
  have hKk : kk n g = k := by subst hgc; exact kk_cfgOf n k hn c hfree
  obtain ⟨_, hlead, hd⟩ := safeC_kindC n g hK
  have hK0 : 0 < kk n g := by omega
  have hpj := pj_occupied n g hK0 j
  have hpj' := pj_occupied n g hK0 j'
  have hgj : gap n g j = dmin n g := by simpa [link] using hl
  have hg2 : gap n g j = 2 := by
    by_contra hne
    have e := between_empty n g j 2 (by omega) (by have := dmin_le_gap n g hK0 j; omega)
    have h2 : fw n (pj n g j) 2 = pj n g j' :=
      safeC_cast_inj n _ _ (safeC_fw_lt n _ _ hn) hpj'.1 (by rw [cast_fw, hpos]; push_cast; rfl)
    rw [h2] at e; omega
  have hdm : dmin n g = 2 := by omega
  have hnext : pj n g (j + 1) = pj n g j' := by
    apply safeC_cast_inj n _ _ (pj_occupied n g hK0 (j + 1)).1 hpj'.1
    have e := safeC_gap_cast n g hK0 j
    rw [hg2] at e
    push_cast at e
    rw [hpos, ← sub_eq_iff_eq_add', ← e]
  have hj'eq : j' = (j + 1) % kk n g := by
    have := safeC_pj_inj n g hK0 _ _ hnext
    rw [Nat.mod_eq_of_lt hj'] at this
    exact this.symm
  have hgj' : 2 < gap n g j' := by
    have := dmin_le_gap n g hK0 j'
    have : gap n g j' ≠ dmin n g := by simpa [link] using hl'
    omega
  have hpp : pj n g j ≠ pj n g j' := by
    intro e
    have := safeC_pj_inj n g hK0 _ _ e
    rw [Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hj'] at this
    subst this
    rw [hl] at hl'
    exact absurd hl' (by decide)
  have hfree' : ∀ x < n, cfgOf c x ≤ 1 := by rw [← hgc]; exact hfree
  have hR : ∀ z : ZMod n,
      ringCount c (((pj n g j : ZMod n) + pj n g j') - z) = ringCount c z := by
    rcases safeC_view_eq_cases hn hc c hfree' _ _ hpj.1 hpj'.1
      (by rw [← hgc]; exact safeC_leader_view n g j j' hj hj' lj lj') with e | e
    · exact absurd e hpp
    · exact e
  have hG : ringCount c ((pj n g j : ZMod n) - 2) = 0 := by
    have e := between_empty n g j' 2 (by omega) hgj'
    rw [hcnt, cast_fw, ← hR] at e
    push_cast at e
    rw [show ((pj n g j : ZMod n) + pj n g j') - (pj n g j' + 2) = pj n g j - 2 by ring] at e
    exact e
  have hlm : link n g (j + kk n g - 1) = false := by
    by_contra hne
    have hl1 : link n g (j + kk n g - 1) = true := by simpa using hne
    have hg1 : gap n g (j + kk n g - 1) = 2 := by simp [link] at hl1; omega
    have e := safeC_gap_cast n g hK0 (j + kk n g - 1)
    rw [hg1, show j + kk n g - 1 + 1 = j + kk n g by omega, safeC_pj_add] at e
    push_cast at e
    have hq : ((pj n g (j + kk n g - 1) : ℕ) : ZMod n) = pj n g j - 2 := by rw [e]; ring
    have hocc := pj_occupied n g hK0 (j + kk n g - 1)
    rw [hcnt, hq, hG] at hocc
    omega
  have hj'v : j' = if j + 1 < kk n g then j + 1 else j + 1 - kk n g := by
    rw [hj'eq, safeC_mod2 _ _ (by omega)]
  have hm := Nat.mod_lt (j' + 1) hK0
  have hmv : (j' + 1) % kk n g = if j' + 1 < kk n g then j' + 1 else j' + 1 - kk n g :=
    safeC_mod2 _ _ (by omega)
  have hb0 : bwdRun n g ((j' + 1) % kk n g) = 0 := by
    apply safeC_bwdRun_zero n g hK0
    rw [← hl']
    apply exc_link_congr
    apply safeC_mod2_eq _ _ _ (by omega) (by omega)
    rw [hmv]; split_ifs at hj'v ⊢ <;> omega
  have hfm : firstOf n g ((j' + 1) % kk n g) = (j' + 1) % kk n g := by
    rw [firstOf, hb0, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hm]
  have hlm' := hlead _ hm
  simp only [leading, List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq,
    Bool.not_eq_true'] at hlm'
  obtain ⟨j'', hj'', ⟨hf, _⟩, l''⟩ := hlm'
  rw [hfm] at hf
  have hpj'' := pj_occupied n g hK0 j''
  rcases safeC_view_eq_cases hn hc c hfree' _ _ hpj''.1 hpj.1
      (by rw [← hgc]; exact safeC_leader_view n g j'' j hj'' hj l'' lj) with e | e
  · have := safeC_pj_inj n g hK0 _ _ e
    rw [Nat.mod_eq_of_lt hj'', Nat.mod_eq_of_lt hj] at this
    subst this
    rw [firstOf, safeC_bwdRun_zero n g hK0 _ hlm, Nat.sub_zero, Nat.add_mod_right,
      Nat.mod_eq_of_lt hj] at hf
    rw [hmv] at hf
    split_ifs at hj'v hf <;> omega
  · have ha := reflection_unique hc (ringCount c) (safeC_sum_ring c) _ _ e hR
    have hq : pj n g j'' = pj n g j' :=
      safeC_cast_inj n _ _ hpj''.1 hpj'.1 (by rw [add_comm] at ha; exact add_left_cancel ha)
    have := safeC_pj_inj n g hK0 _ _ hq
    rw [Nat.mod_eq_of_lt hj'', Nat.mod_eq_of_lt hj'] at this
    subst this
    have hb1 : bwdRun n g j'' = 1 := by
      apply safeC_bwdRun_one n g (by omega)
      · rw [← hl]
        apply exc_link_congr
        apply safeC_mod2_eq _ _ _ (by omega) (by omega)
        split_ifs at hj'v ⊢ <;> omega
      · rw [← hlm]
        apply exc_link_congr
        apply safeC_mod2_eq _ _ _ (by omega) (by omega)
        split_ifs at hj'v ⊢ <;> omega
    rw [firstOf, hb1, safeC_mod2 _ _ (by omega), hmv] at hf
    split_ifs at hj'v hf <;> omega

/-- Type-C set-up is safe. Assume `17 ≤ k` (`hk`), `k < n` (`hkn`), `Nat.Coprime n k` (`hc`), no towers in the occupancy `cfgOf c` (`hfree : ∀ x < n, cfgOf c x ≤ 1`), and `kind n (cfgOf c) = .C` (`hK`). Then every type-C player pair `(x, y)` in `playersC n (cfgOf c)` has an empty destination (`cfgOf c y = 0`), and two players with the same destination `y` have the same source: `(x, y)` and `(x', y)` in `playersC n (cfgOf c)` imply `x = x'`. That is, distinct leaders step to distinct empty nodes. -/
theorem playersC_safe (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (c : Fin k → ZMod n) (hfree : ∀ x < n, cfgOf c x ≤ 1) (hK : kind n (cfgOf c) = .C) :
    (∀ x y, (x, y) ∈ playersC n (cfgOf c) → cfgOf c y = 0) ∧
      (∀ x x' y, (x, y) ∈ playersC n (cfgOf c) → (x', y) ∈ playersC n (cfgOf c) → x = x') := by
  have hn : 0 < n := by omega
  have hKk := kk_cfgOf n k hn c hfree
  have hK0 : 0 < kk n (cfgOf c) := by omega
  obtain ⟨hiso, _, hd⟩ := safeC_kindC n _ hK
  have mem : ∀ x y, (x, y) ∈ playersC n (cfgOf c) → ∃ j < kk n (cfgOf c),
      leader n (cfgOf c) j = true ∧ x = pj n (cfgOf c) j ∧ y = inward n (cfgOf c) j := by
    intro x y h
    simp only [playersC, robots, List.mem_map, List.mem_filter, List.mem_range,
      Prod.mk.injEq] at h
    obtain ⟨j, ⟨hj, hl⟩, rfl, rfl⟩ := h
    exact ⟨j, hj, hl, rfl, rfl⟩
  have dest : ∀ j, ((inward n (cfgOf c) j : ℕ) : ZMod n) =
      if link n (cfgOf c) j then (pj n (cfgOf c) j : ZMod n) + 1 else pj n (cfgOf c) j - 1 := by
    intro j
    unfold inward
    split_ifs
    · rw [cast_fw]; push_cast; rfl
    · rw [cast_bw _ _ _ hn]; push_cast; rfl
  constructor
  · intro x y hxy
    obtain ⟨j, hj, _, rfl, rfl⟩ := mem x y hxy
    have hle := dmin_le_gap n _ hK0
    unfold inward
    split_ifs with hl
    · exact between_empty n _ j 1 one_pos (by simp [link] at hl; omega)
    · have hl1 : link n (cfgOf c) (j + kk n (cfgOf c) - 1) = true := by
        have := hiso j hj
        simp only [isolated, Bool.and_eq_false_iff, Bool.not_eq_false'] at this
        rcases this with h | h
        · exact absurd h hl
        · exact h
      have hg1 : gap n (cfgOf c) (j + kk n (cfgOf c) - 1) = dmin n (cfgOf c) := by
        simpa [link] using hl1
      have e : bw n (pj n (cfgOf c) j) 1 =
          fw n (pj n (cfgOf c) (j + kk n (cfgOf c) - 1))
            (gap n (cfgOf c) (j + kk n (cfgOf c) - 1) - 1) := by
        apply safeC_cast_inj n _ _ (safeC_bw_lt n _ _ hn) (safeC_fw_lt n _ _ hn)
        rw [cast_bw _ _ _ hn, cast_fw, Nat.cast_sub (by omega), safeC_gap_cast n _ hK0,
          show j + kk n (cfgOf c) - 1 + 1 = j + kk n (cfgOf c) by omega, safeC_pj_add]
        push_cast
        ring
      rw [e]
      exact between_empty n _ _ _ (by omega) (by omega)
  · intro x x' y h1 h2
    obtain ⟨j, hj, lj, rfl, rfl⟩ := mem _ _ h1
    obtain ⟨j', hj', lj', rfl, e⟩ := mem _ _ h2
    have ec := congrArg (fun a : ℕ => (a : ZMod n)) e
    rw [dest, dest] at ec
    have hp := (pj_occupied n _ hK0 j).1
    have hp' := (pj_occupied n _ hK0 j').1
    cases hl : link n (cfgOf c) j <;> cases hl' : link n (cfgOf c) j' <;>
      simp only [hl, hl', Bool.false_eq_true, ite_true, ite_false] at ec
    · exact safeC_cast_inj n _ _ hp hp' (sub_left_injective ec)
    · exfalso
      refine safeC_no_meet hk hkn hc c _ rfl hfree hK j' j hj' hj lj' lj hl' hl ?_
      calc (pj n (cfgOf c) j : ZMod n) = (pj n (cfgOf c) j - 1) + 1 := by ring
        _ = (pj n (cfgOf c) j' + 1) + 1 := by rw [ec]
        _ = pj n (cfgOf c) j' + 2 := by ring
    · exfalso
      refine safeC_no_meet hk hkn hc c _ rfl hfree hK j j' hj hj' lj lj' hl hl' ?_
      calc (pj n (cfgOf c) j' : ZMod n) = (pj n (cfgOf c) j' - 1) + 1 := by ring
        _ = (pj n (cfgOf c) j + 1) + 1 := by rw [ec]
        _ = pj n (cfgOf c) j + 2 := by ring
    · exact safeC_cast_inj n _ _ hp hp' (add_left_injective _ ec)

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams
