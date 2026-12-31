module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpOcc
public import MobilityMatters.Survey.ObliviousExploration.Shared.B1pPjInj
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.Aperiodic

@[expose] public section

/-!
# Set-Up type B1, blocks of size 2: no two players face the same gap

Subtask of hub task 2403 (FlocchiniTeams/SetUpSafeB1.lean, `playersB1_safe`); hub task 2542.
[Flocchini2013Ring] Algorithmica 65(3) 2013 §3.2 pp.8-12 (Set-Up type B1, p.9).

Branch 2 of `playersB1` (several leaders, blocks of size 2): the players are the robots of the
set `Q` with lexicographically minimal view. If robots `j` and `j + 1` (gap 2, no link) were both
players, the sources fix the indices (`b1p_pj_inj`), so their views are `lexLe` both ways and equal
(`fb_lexLe_antisymm`). With `q = p + 2` the equal views give a rotation by 2 fixing the
configuration (excluded by `rotation_eq_zero`, `n ≥ 18`) or a reflection about `p + q`
(`b1p_refl`); by `reflection_unique` that is the computed `axis` (`b1p_axis`), so
`mirror j = j + 1`. Then `lastOf j = j`, `firstOf (j + 1) = j + 1` and
`blocksBetween j (mirror j) = 0 < 3`, so `j ∉ Q` (`b1p_core`).

| Item | Lean | Status | `#print axioms` |
|---|---|---|---|
| no facing players in branch 2 of playersB1 | `playersB1_pairs_no_facing` | PROVED | propext, Classical.choice, Quot.sound |
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

open MobilityMatters.Assemble.GraphRobots

/-- Old name of `fb_lexLe_antisymm`, for files outside the scope of hub task 4638. -/
alias b1p_lexLe_antisymm := fb_lexLe_antisymm

/-- Old name of `eq_of_cast_eq`, for files outside the scope of hub task 4638. -/
alias b1p_natCast_inj := eq_of_cast_eq

/-- Old name of `cast_bw`, for files outside the scope of hub task 4638. -/
alias b1p_bw_cast := cast_bw

/-- The view `viewAt n g x` of a robot at node `x` is one of the two directional sequences: the forward reading `seqF n g x` or the backward reading `seqB n g x` (it is the lexicographic maximum `vmax` of the two). Used in `b1p_refl` to split into four cases (forward/forward, forward/backward, backward/forward, backward/backward). -/
theorem b1p_viewAt_cases (n : ℕ) (g : ℕ → ℕ) (x : ℕ) :
    viewAt n g x = seqF n g x ∨ viewAt n g x = seqB n g x := by
  unfold viewAt vmax
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- If two functions agree as lists `(List.range n).map f = (List.range n).map h`, then `f t = h t` for every `t < n` (compare the `t`-th entries). Used in `b1p_seqF`, `b1p_seqB` and `b1p_seqFB` to read off pointwise equality from equal view sequences. -/
theorem b1p_map_range {n : ℕ} {f h : ℕ → ℕ} (e : (List.range n).map f = (List.range n).map h)
    (t : ℕ) (ht : t < n) : f t = h t := by
  have := congrArg (fun l => l[t]?) e
  simpa [ht] using this

/-- If every value of `cnt : ZMod n → ℕ` is at most `1` (`h1`), then capping the value at `y` by `2` changes nothing: `min (cnt y) 2 = cnt y`. This removes the `min _ 2` truncation from the view sequences in `b1p_seqF`, `b1p_seqB` and `b1p_seqFB`. -/
theorem b1p_min {n : ℕ} (cnt : ZMod n → ℕ) (h1 : ∀ y, cnt y ≤ 1) (y : ZMod n) :
    min (cnt y) 2 = cnt y := Nat.min_eq_left (by have := h1 y; omega)

/-- Equality of the forward view sequences `seqF n g p = seqF n g q` (`e`), where `g` reads the occupancy counts `cnt` (`hg : ∀ x, g x = cnt x`) and every count is at most `1` (`h1`), implies the counts agree at every common forward shift: for all `t : ZMod n`, `cnt (p + t) = cnt (q + t)`. The hypothesis `[NeZero n]` gives the index bound used to read off the `t`-th entry of the two sequences. -/
theorem b1p_seqF {n : ℕ} [NeZero n] (cnt : ZMod n → ℕ) (g : ℕ → ℕ) (hg : ∀ x, g x = cnt x)
    (h1 : ∀ y, cnt y ≤ 1)
    (p q : ℕ) (e : seqF n g p = seqF n g q) (t : ZMod n) :
    cnt (p + t) = cnt (q + t) := by
  have e' : (List.range n).map (fun t => min (g (fw n p t)) 2) =
      (List.range n).map (fun t => min (g (fw n q t)) 2) := e
  have h : min (g (fw n p t.val)) 2 = min (g (fw n q t.val)) 2 :=
    b1p_map_range e' t.val (ZMod.val_lt t)
  rwa [hg, hg, cast_fw, cast_fw, ZMod.natCast_zmod_val, b1p_min cnt h1,
    b1p_min cnt h1] at h

/-- Equality of the backward view sequences `seqB n g p = seqB n g q` (`e`), where `g` reads the occupancy counts `cnt` (`hg : ∀ x, g x = cnt x`) and every count is at most `1` (`h1`), implies the counts agree at every common backward shift: for all `t : ZMod n`, `cnt (p - t) = cnt (q - t)`. The hypothesis `[NeZero n]` gives the index bound used to read off the `t`-th entry of the two sequences. -/
theorem b1p_seqB {n : ℕ} [NeZero n] (cnt : ZMod n → ℕ) (g : ℕ → ℕ) (hg : ∀ x, g x = cnt x)
    (h1 : ∀ y, cnt y ≤ 1)
    (p q : ℕ) (e : seqB n g p = seqB n g q) (t : ZMod n) :
    cnt (p - t) = cnt (q - t) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have e' : (List.range n).map (fun t => min (g (bw n p t)) 2) =
      (List.range n).map (fun t => min (g (bw n q t)) 2) := e
  have h : min (g (bw n p t.val)) 2 = min (g (bw n q t.val)) 2 :=
    b1p_map_range e' t.val (ZMod.val_lt t)
  rwa [hg, hg, cast_bw _ _ _ hn, cast_bw _ _ _ hn, ZMod.natCast_zmod_val,
    b1p_min cnt h1, b1p_min cnt h1] at h

/-- Equality of a forward view sequence at `p` with a backward view sequence at `q`, `seqF n g p = seqB n g q` (`e`), where `g` reads the occupancy counts `cnt` (`hg : ∀ x, g x = cnt x`) and every count is at most `1` (`h1`), implies the counts are mirror images under the common shift: for all `t : ZMod n`, `cnt (p + t) = cnt (q - t)`. The hypothesis `[NeZero n]` gives the index bound used to read off the `t`-th entry of the two sequences. -/
theorem b1p_seqFB {n : ℕ} [NeZero n] (cnt : ZMod n → ℕ) (g : ℕ → ℕ) (hg : ∀ x, g x = cnt x)
    (h1 : ∀ y, cnt y ≤ 1)
    (p q : ℕ) (e : seqF n g p = seqB n g q) (t : ZMod n) :
    cnt (p + t) = cnt (q - t) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have e' : (List.range n).map (fun t => min (g (fw n p t)) 2) =
      (List.range n).map (fun t => min (g (bw n q t)) 2) := e
  have h : min (g (fw n p t.val)) 2 = min (g (bw n q t.val)) 2 :=
    b1p_map_range e' t.val (ZMod.val_lt t)
  rwa [hg, hg, cast_fw, cast_bw _ _ _ hn, ZMod.natCast_zmod_val,
    b1p_min cnt h1, b1p_min cnt h1] at h


/-- Equal views of two robots at distance 2: the configuration is symmetric about their
midpoint (a rotation by 2 is excluded by aperiodicity). -/
theorem b1p_refl (n k : ℕ) [NeZero n] (hn : 3 ≤ n) (hc : Nat.Coprime n k) (cnt : ZMod n → ℕ)
    (hsum : ∑ x, cnt x = k) (g : ℕ → ℕ) (hg : ∀ x, g x = cnt x) (h1 : ∀ y, cnt y ≤ 1)
    (p q : ℕ) (hq : (q : ZMod n) = p + 2) (hv : viewAt n g p = viewAt n g q) :
    ∀ y, cnt ((((p + q) % n : ℕ) : ZMod n) - y) = cnt y := by
  have h2 : (2 : ZMod n) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod n) = ((0 : ℕ) : ZMod n) := by exact_mod_cast h
    have := eq_of_cast_eq (by omega) (by omega) h'
    omega
  have rot : (∀ x, cnt (x + 2) = cnt x) → False := fun h => h2 (rotation_eq_zero hc cnt hsum 2 h)
  rw [ZMod.natCast_mod, Nat.cast_add]
  rcases b1p_viewAt_cases n g p with hp | hp <;> rcases b1p_viewAt_cases n g q with hq' | hq' <;>
    rw [hp, hq'] at hv
  · exfalso; apply rot; intro x
    have := b1p_seqF cnt g hg h1 p q hv (x - p)
    rw [hq, show (p : ZMod n) + (x - p) = x by abel,
      show (p : ZMod n) + 2 + (x - p) = x + 2 by abel] at this
    exact this.symm
  · intro y
    have := b1p_seqFB cnt g hg h1 p q hv (y - p)
    rw [show (p : ZMod n) + (y - p) = y by abel,
      show (q : ZMod n) - (y - p) = p + q - y by abel] at this
    exact this.symm
  · intro y
    have := b1p_seqFB cnt g hg h1 q p hv.symm (y - q)
    rw [show (q : ZMod n) + (y - q) = y by abel,
      show (p : ZMod n) - (y - q) = p + q - y by abel] at this
    exact this.symm
  · exfalso; apply rot; intro x
    have := b1p_seqB cnt g hg h1 p q hv (p - x)
    rw [hq, show (p : ZMod n) - (p - x) = x by abel,
      show (p : ZMod n) + 2 - (p - x) = x + 2 by abel] at this
    exact this.symm

/-- The axis of a configuration symmetric about `a0` is `a0`. -/
theorem b1p_axis (n k : ℕ) [NeZero n] (hc : Nat.Coprime n k) (cnt : ZMod n → ℕ)
    (hsum : ∑ x, cnt x = k) (g : ℕ → ℕ) (hg : ∀ x, g x = cnt x) (a0 : ℕ) (ha0 : a0 < n)
    (hr : ∀ y, cnt ((a0 : ZMod n) - y) = cnt y) : axis n g = a0 := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have key : ∀ a : ℕ, ((List.range n).all fun x => g (bw n a x) == g x) = true ↔
      ∀ y : ZMod n, cnt ((a : ZMod n) - y) = cnt y := by
    intro a
    simp only [List.all_eq_true, List.mem_range, beq_iff_eq]
    constructor
    · intro h y
      have := h y.val (ZMod.val_lt y)
      rwa [hg, hg, cast_bw n a _ hn, ZMod.natCast_zmod_val] at this
    · intro h x _
      rw [hg, hg, cast_bw n a _ hn, h]
  unfold axis
  cases hf : List.find? (fun a => (List.range n).all fun x => g (bw n a x) == g x)
      (List.range n) with
  | none =>
    exfalso
    exact List.find?_eq_none.mp hf a0 (List.mem_range.mpr ha0) ((key a0).mpr hr)
  | some a =>
    have hpa := List.find?_some hf
    have hp := (key a).mp hpa
    have ha := List.mem_range.mp (List.mem_of_find?_eq_some hf)
    have := reflection_unique hc cnt hsum _ _ hp hr
    simpa using eq_of_cast_eq ha ha0 this

/-- If `m` is positive (`hm`), so `List.range m` starts at `0`, and the predicate fails at `0` (`h : P 0 = false`), then `takeWhile P` stops before any element: `((List.range m).takeWhile P).length = 0`. -/
theorem b1p_takeWhile_zero (m : ℕ) (hm : 0 < m) (P : ℕ → Bool) (h : P 0 = false) :
    ((List.range m).takeWhile P).length = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  simp [List.range_succ_eq_map, h]

/-- The player-index map `pj n g` is injective on indices below `kk n g`: if `0 < kk n g` (`hK`) and `i` and `i'` are both below `kk n g` (`hi`, `hi'`), then `pj n g i = pj n g i'` (`h`) implies `i = i'`. This is `pj_inj_of_lt` specialised to the `b1p` names. -/
theorem b1p_pj_inj (n : ℕ) (g : ℕ → ℕ) (hK : 0 < kk n g) (i i' : ℕ) (hi : i < kk n g)
    (hi' : i' < kk n g) (h : pj n g i = pj n g i') : i = i' :=
  pj_inj_of_lt n g hK i i' hi hi' h

/-- Core contradiction for type B1 with blocks of size `2` and not a single leader. Given `17 ≤ k` (`hk`), `k < n` (`hkn`), `Nat.Coprime n k` (`hc`), a configuration counted by `cnt` with `∑ x, cnt x = k` (`hsum`), read by `g` (`hg : ∀ x, g x = cnt x`) and tower-free (`h1 : ∀ y, cnt y ≤ 1`), with `kk n g = k` (`hK`), no single leader (`hL`), `bsize n g 0 = 2` (`h2`), and an index `j < kk n g` (`hj`) with no link (`hl : link n g j = false`) and gap `2` (`hgap : gap n g j = 2`), it is impossible (`False`) that both `(pj n g j, outward n g j)` and the next player `(pj n g ((j + 1) % kk n g), outward n g ((j + 1) % kk n g))` belong to `playersB1 n g` (`hm`, `hm'`). -/
theorem b1p_core (n k : ℕ) [NeZero n] (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (cnt : ZMod n → ℕ) (hsum : ∑ x, cnt x = k) (g : ℕ → ℕ) (hg : ∀ x, g x = cnt x)
    (h1 : ∀ y, cnt y ≤ 1) (hK : kk n g = k)
    (hL : ((robots n g).filter (leader n g)).length ≠ 1) (h2 : bsize n g 0 = 2)
    (j : ℕ) (hj : j < kk n g) (hl : link n g j = false) (hgap : gap n g j = 2)
    (hm : (pj n g j, outward n g j) ∈ playersB1 n g)
    (hm' : (pj n g ((j + 1) % kk n g), outward n g ((j + 1) % kk n g)) ∈ playersB1 n g) :
    False := by
  have hn : 0 < n := by omega
  have hK0 : 0 < kk n g := by omega
  have hj1lt : (j + 1) % kk n g < kk n g := Nat.mod_lt _ hK0
  have hj1val : (j + 1) % kk n g = j + 1 ∨ ((j + 1) % kk n g = 0 ∧ j + 1 = kk n g) := by
    rcases succ_mod_cases (kk n g) j hK0 with ⟨a, b⟩ | ⟨a, b⟩
    · left; rw [b, Nat.mod_eq_of_lt hj]
    · right; rw [Nat.mod_eq_of_lt hj] at a; exact ⟨b, a⟩
  generalize hJ : (j + 1) % kk n g = j1 at hj1lt hj1val hm'
  -- unpack the memberships
  unfold playersB1 at hm hm'
  simp only [hL, h2, ↓reduceIte] at hm hm'
  obtain ⟨a, ha, hea⟩ := List.mem_map.mp hm
  obtain ⟨b, hb, heb⟩ := List.mem_map.mp hm'
  simp only [Prod.mk.injEq] at hea heb
  rw [List.mem_filter] at ha hb
  have haQ := ha.1
  have hbQ := hb.1
  have halt : a < kk n g := by
    have := (List.mem_filter.mp haQ).1; simpa [robots] using this
  have hblt : b < kk n g := by
    have := (List.mem_filter.mp hbQ).1; simpa [robots] using this
  have hab : a = j := b1p_pj_inj n g hK0 a j halt hj hea.1
  have hbb : b = j1 := b1p_pj_inj n g hK0 b j1 hblt hj1lt heb.1
  rw [hab] at ha haQ
  rw [hbb] at hb hbQ
  have v1 : lexLe (rview n g j) (rview n g j1) = true := (List.all_eq_true.mp ha.2) j1 hbQ
  have v2 : lexLe (rview n g j1) (rview n g j) = true := (List.all_eq_true.mp hb.2) j haQ
  have hv : viewAt n g (pj n g j) = viewAt n g (pj n g j1) := fb_lexLe_antisymm _ _ v1 v2
  -- positions
  have hpn := (pj_occupied n g hK0 j).1
  have hqn := (pj_occupied n g hK0 j1).1
  have hpq : pj n g j1 = pj n g (j + 1) := by rw [← hJ]; simp [pj]
  have hq : (pj n g j1 : ZMod n) = pj n g j + 2 := by
    have e := congrArg (fun x : ℕ => (x : ZMod n)) hgap
    simp only [gap] at e
    rw [ZMod.natCast_mod, Nat.cast_sub (by rw [← hpq]; omega), Nat.cast_add, ZMod.natCast_self,
      add_zero, ← hpq] at e
    rw [← sub_eq_iff_eq_add']
    exact_mod_cast e
  have hr := b1p_refl n k (by omega) hc cnt hsum g hg h1 _ _ hq hv
  have hax : axis n g = (pj n g j + pj n g j1) % n :=
    b1p_axis n k hc cnt hsum g hg _ (Nat.mod_lt _ hn) hr
  have hbw : bw n ((pj n g j + pj n g j1) % n) (pj n g j) = pj n g j1 := by
    have e : ((bw n ((pj n g j + pj n g j1) % n) (pj n g j) : ℕ) : ZMod n) = pj n g j1 := by
      rw [cast_bw _ _ _ hn, ZMod.natCast_mod, Nat.cast_add]
      abel
    exact eq_of_cast_eq (by unfold bw; exact Nat.mod_lt _ hn) hqn e
  have hnd : (occ n g).Nodup := (occ_pairwise n g).imp Nat.ne_of_lt
  have hqocc : pj n g j1 = (occ n g)[j1]'hj1lt := by
    rw [pj_eq n g hK0 j1]; congr 1; exact Nat.mod_eq_of_lt hj1lt
  have hmir : mirror n g j = j1 := by
    unfold mirror
    rw [hax, hbw, hqocc]
    exact List.Nodup.idxOf_getElem hnd j1 hj1lt
  -- blocks
  have hlast : lastOf n g j = j := by
    unfold lastOf fwdRun
    rw [b1p_takeWhile_zero _ hK0 _ (by simpa using hl), add_zero, Nat.mod_eq_of_lt hj]
  have hmod : (j1 + kk n g - 1) % kk n g = j := by
    rcases hj1val with h | ⟨h, h'⟩
    · rw [show j1 + kk n g - 1 = j + kk n g by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    · rw [show j1 + kk n g - 1 = j by omega, Nat.mod_eq_of_lt hj]
  have hl1 : link n g (j1 + kk n g - 1) = false := by
    unfold link at hl ⊢
    rw [← gap_mod n g (j1 + kk n g - 1), hmod]
    exact hl
  have hfirst : firstOf n g j1 = j1 := by
    unfold firstOf bwdRun
    rw [b1p_takeWhile_zero _ hK0 _ (by simpa using hl1), Nat.sub_zero, Nat.add_mod_right,
      Nat.mod_eq_of_lt hj1lt]
  have hone : (j1 + kk n g - j) % kk n g = 1 := by
    rcases hj1val with h | ⟨h, h'⟩
    · rw [show j1 + kk n g - j = 1 + kk n g by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    · rw [show j1 + kk n g - j = 1 by omega, Nat.mod_eq_of_lt (by omega)]
  have hbb0 : blocksBetween n g j j1 = 0 := by
    unfold blocksBetween
    rw [hfirst, hlast, hone]
    apply List.length_eq_zero_iff.mpr
    apply List.filter_eq_nil_iff.mpr
    intro t _
    simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
    intro h0 h1
    omega
  have hQ := (List.mem_filter.mp haQ).2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hQ
  rw [hmir, hbb0] at hQ
  omega

/-- Type B1, blocks of size 2, not a single leader: two players never face the same gap of
length 2. -/
theorem playersB1_pairs_no_facing (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (c : Fin k → ZMod n) (hfree : ∀ x < n, cfgOf c x ≤ 1) (hK : kind n (cfgOf c) = .B1)
    (hL : ((robots n (cfgOf c)).filter (leader n (cfgOf c))).length ≠ 1)
    (h2 : bsize n (cfgOf c) 0 = 2) (j : ℕ) (hj : j < kk n (cfgOf c))
    (hl : link n (cfgOf c) j = false) (hg : gap n (cfgOf c) j = 2)
    (hm : (pj n (cfgOf c) j, outward n (cfgOf c) j) ∈ playersB1 n (cfgOf c))
    (hm' : (pj n (cfgOf c) ((j + 1) % kk n (cfgOf c)),
      outward n (cfgOf c) ((j + 1) % kk n (cfgOf c))) ∈ playersB1 n (cfgOf c)) : False := by
  have _hB1 : kind n (cfgOf c) = .B1 := hK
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
  exact b1p_core n k hk hkn hc (ringCount c) hsum (cfgOf c) (fun _ => rfl) h1
    (kk_cfgOf n k hn c hfree) hL h2 j hj hl hg hm hm'

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams
