module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.Rules
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.ExploreStarts

@[expose] public section

/-!
# Exploration: the node of an unfinished walker holds one robot

Subtask of hub task 2496 (FlocchiniTeams/ExploreRound.lean, [Flocchini2013Ring] Thm 3.3). See the brief.
[Flocchini2013Ring] Algorithmica 65(3) 2013, Sec. 3.4 pp.17-18 (Exploration phase).

Proof.  With `∑ D = k` (`hsum`), `final_blocks` gives `kk n D = k`, interdistance `1`, one or two
blocks of at least `9` robots, one block when `k` is odd.  Every walker belongs to the gap after a
robot `m` that ends its block (`link m = false`, gap `G ≥ 2`): it starts at `pj m` and walks
forward, or starts at `pj (m + 1)` and walks backward, and its length is at most `G - 1`, and at
most `G / 2` when `k` is even (`xs_spec`: for odd `k` the length is `G - 1`; for even `k` the pair of
walkers of the gap after block `i` is read through `exc_prev_block`, and their length is `G / 2`).
So after `s ≥ 1` steps a walker stands at `pj m + t` with `0 < t < G`, a node empty in `D`
(`between_empty`) where no Tower-Creation move ends (targets are robots of `D`, `tg_adj`): there
`applyMoves D done = 0`.  Two such positions in gaps `m`, `m'` coincide only when `m ≡ m'` and the
offsets agree (`xs_unique`); two walkers of one gap with the same direction start on one node,
which `ex_starts_le` excludes (a border robot is no Tower-Creation target, so `applyMoves D done ≤ 1`
there); a forward and a backward walker of one gap meet only when their steps add up to `G`, while
one is unfinished their steps add up to less than `G` (even `k`; odd `k` has one walker).  Counting
the moves into and out of the walker's node (`applyMoves (applyMoves D done) walkerMoves`) gives at
most one robot: no other walker stands there, and at the start node the walker's own move out
cancels its move in.

| Item | Lean | Status | `#print axioms` |
|---|---|---|---|
| the current node of an unfinished walker holds at most one robot | `ex_walker_single` | PROVED | propext, Classical.choice, Quot.sound |
| every walker in the gap after a block end, with its length | `xs_spec` | PROVED | propext, Classical.choice, Quot.sound |
| positions inside gaps determine the gap and the offset | `xs_unique` | PROVED | propext, Classical.choice, Quot.sound |
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

open MobilityMatters.Assemble.GraphRobots

/-- `applyMoves`, unfolded once. -/
theorem xs_am (g : ℕ → ℕ) (mv : List (ℕ × ℕ)) (x : ℕ) :
    applyMoves g mv x = g x + (mv.filter fun q => q.2 == x).length -
      (mv.filter fun q => q.1 == x).length := rfl

/-- Filtering a zip on its first component keeps as many entries as filtering the first list. -/
theorem xs_zip_filter_length {α β : Type*} (p : α → Bool) :
    ∀ (W : List α) (s : List β), s.length = W.length →
      ((W.zip s).filter fun q => p q.1).length = (W.filter p).length
  | [], _, _ => by simp
  | _ :: _, [], h => by simp at h
  | a :: W, b :: s, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [List.zip_cons_cons, List.filter_cons]
    by_cases hp : p a <;> simp [hp, xs_zip_filter_length p W s h]

/-- Stepping back `s ≤ G` from `x + G` lands on `x + (G - s)`. -/
theorem xs_bw_fw (n x G s : ℕ) (hs : s ≤ G) (hG : G < n) :
    bw n (fw n x G) s = fw n x (G - s) := by
  rw [fb_bw_cast n _ s (by omega), fb_fw_cast n x (G - s)]
  congr 1
  unfold fw
  rw [ZMod.natCast_mod, Nat.cast_sub hs]
  push_cast
  ring

/-- If the entries of a list with property `P` sit at one index, at most one entry has it. -/
theorem xs_filter_le_one {α : Type*} (P : α → Bool) :
    ∀ l : List α, (∀ i i' (hi : i < l.length) (hi' : i' < l.length),
      P l[i] = true → P l[i'] = true → i = i') → (l.filter P).length ≤ 1
  | [], _ => by simp
  | a :: l, h => by
    rw [List.filter_cons]
    have ih := xs_filter_le_one P l (fun i i' hi hi' h1 h2 => by
      have := h (i + 1) (i' + 1) (by simp; omega) (by simp; omega) (by simpa using h1)
        (by simpa using h2)
      omega)
    split
    · rename_i ha
      have hnil : l.filter P = [] := List.filter_eq_nil_iff.mpr (fun b hb hPb => by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
        have := h 0 (i + 1) (by simp) (by simp; omega) (by simpa using ha) (by simpa using hPb)
        omega)
      simp [hnil]
    · exact ih

/-- If `k ≥ 2` robots stand in `D`, the walker positions `fw (pj m) t` and `fw (pj m') t'` coincide, `t ≤ t'` and `t' < gap m'`, then `t = t'` and `pj m = pj m'`: the nearer position would otherwise lie strictly inside a gap, where `D` is empty, yet it is a robot node. -/
theorem xs_unique_le (n : ℕ) (D : ℕ → ℕ) (hK : 2 ≤ kk n D) (m m' t t' : ℕ) (htt : t ≤ t')
    (ht' : t' < gap n D m') (h : fw n (pj n D m) t = fw n (pj n D m') t') :
    t = t' ∧ pj n D m = pj n D m' := by
  have hK0 : 0 < kk n D := by omega
  have hP := pj_occupied n D hK0 m
  have hP' := (pj_occupied n D hK0 m').1
  have hn : 0 < n := by omega
  have hc : ((pj n D m : ℕ) : ZMod n) + t = (pj n D m' : ZMod n) + t' := by
    have := congrArg (fun a : ℕ => (a : ZMod n)) h
    simp only [fw, ZMod.natCast_mod, Nat.cast_add] at this
    exact this
  have e : pj n D m = fw n (pj n D m') (t' - t) := by
    apply fb_cast_inj hP.1 (Nat.mod_lt _ hn)
    rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub htt]
    linear_combination hc
  rcases Nat.eq_or_lt_of_le htt with h1 | h1
  · refine ⟨h1, ?_⟩
    rw [e, h1, Nat.sub_self]
    unfold fw
    rw [Nat.add_zero, Nat.mod_eq_of_lt hP']
  · exfalso
    have := between_empty n D m' (t' - t) (by omega) (by omega)
    rw [← e] at this
    omega

/-- Two positions strictly inside gaps coincide only in one gap, at one offset. -/
theorem xs_unique (n : ℕ) (D : ℕ → ℕ) (hK : 2 ≤ kk n D) (m m' t t' : ℕ)
    (ht : t < gap n D m) (ht' : t' < gap n D m') (h : fw n (pj n D m) t = fw n (pj n D m') t') :
    t = t' ∧ m % kk n D = m' % kk n D := by
  rcases le_total t t' with h1 | h1
  · obtain ⟨e1, e2⟩ := xs_unique_le n D hK m m' t t' h1 ht' h
    exact ⟨e1, txc_pj_mod n D (by omega) _ _ e2⟩
  · obtain ⟨e1, e2⟩ := xs_unique_le n D hK m' m t' t h1 ht h.symm
    exact ⟨e1.symm, (txc_pj_mod n D (by omega) _ _ e2).symm⟩

/-- Every walker belongs to the gap after a robot `m` ending its block: it starts at `pj m`
forward or at `pj (m + 1)` backward, with length `≤ gap m - 1`, and `≤ gap m / 2` for even `k`. -/
theorem xs_spec (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (D : ℕ → ℕ) (done : List (ℕ × ℕ)) (hD : IsFinal n D)
    (hsum : (∑ z ∈ Finset.range n, D z) = k) (i : ℕ) (hi : i < (walkers n D done).length) :
    ∃ m, link n D m = false ∧
      ((((walkers n D done).getD i (0, 0, true)).2.2 = true ∧
          ((walkers n D done).getD i (0, 0, true)).1 = pj n D m) ∨
        (((walkers n D done).getD i (0, 0, true)).2.2 = false ∧
          ((walkers n D done).getD i (0, 0, true)).1 = pj n D (m + 1))) ∧
      ((walkers n D done).getD i (0, 0, true)).2.1 + 1 ≤ gap n D m ∧
      (kk n D % 2 = 0 → 2 * ((walkers n D done).getD i (0, 0, true)).2.1 ≤ gap n D m) := by
  have hn : 0 < n := by omega
  obtain ⟨hKk, hd, hl1, hl2, hbig, hone⟩ := final_blocks n k hk hkn hc D hsum hD
  have hK : 2 ≤ kk n D := by omega
  have hK0 : 0 < kk n D := by omega
  obtain ⟨m0, hm0⟩ := fb_exists_false n D hK (by omega) hd
  have h1n : 1 % n = 1 := Nat.mod_eq_of_lt (by omega)
  by_cases ho : kk n D % 2 = 1
  · have hlen1 := es_walkers_odd_length n D done ho
    have hi0 : i = 0 := by omega
    subst hi0
    obtain ⟨f, hl⟩ : ∃ f, firsts n D = [f] := by
      have h1 := hone (by omega)
      match h : firsts n D, h1 with
      | [f], _ => exact ⟨f, rfl⟩
    have hf : f ∈ firsts n D := by rw [hl]; simp
    obtain ⟨hfK, hfl, r, hr, hbs, hall, hfalse⟩ := fb_first_data n D hK m0 hm0 f hf
    have hnx : (f + r + 1) % kk n D = f := by
      have := exc_next_first n D (f + r) hK0 hfalse; rw [hl] at this; simpa using this
    have hQ : pj n D (f + r + 1) = pj n D f :=
      exc_pj_congr n D _ _ (by rw [hnx, Nat.mod_eq_of_lt hfK])
    have hPQ := exc_fw_gap n D hK0 (f + r)
    rw [hQ] at hPQ
    have hg2 := fb_gap_two n D hK hd (f + r) hfalse
    have hgl := exc_gap_le n D hK (f + r)
    have hP := tcr_pj_lt n D f hn
    have hL := tcr_pj_lt n D (f + r) hn
    have hlenb : (blockNodes n D f).length = r + 1 := by simp [blockNodes, hbs]
    have hfirst : (blockNodes n D f).getD 0 0 = pj n D f := by
      rw [exc_block_getD n D f 0 (by omega)]; rfl
    have hlast : (blockNodes n D f).getD (r + 1 - 1) 0 = pj n D (f + r) := by
      rw [exc_block_getD n D f _ (by omega), Nat.add_sub_cancel]
    refine ⟨f + r, hfalse, ?_⟩
    unfold fw at hPQ
    have e1 := exc_mod2 (pj n D (f + r) + gap n D (f + r)) n (by omega)
    unfold walkers
    rw [ite_eq_left_of_eq_true _ _ (eq_true ho)]
    dsimp only
    rw [hl, List.getD_cons_zero, hlenb, hfirst, hlast]
    split_ifs
    · simp only [List.getD_cons_zero]
      have e2 := exc_mod3 (pj n D f + 2 * n - 1 - pj n D (f + r)) n (by omega)
      exact ⟨by simp, by omega, fun _ => by omega⟩
    · simp only [List.getD_cons_zero]
      have e2 := exc_mod3 (pj n D f + 2 * n - pj n D (f + r) - 1) n (by omega)
      exact ⟨by simp [hQ], by omega, fun _ => by omega⟩
  · have hlenA : ∀ f, (blockNodes n D f).length = bsize n D f := fun f => by simp [blockNodes]
    have hpair : ∀ q < (firsts n D).length, ∃ m, link n D m = false ∧
        (blockNodes n D ((firsts n D).getD q 0)).getD
          ((blockNodes n D ((firsts n D).getD q 0)).length - 1) 0 = pj n D m ∧
        (blockNodes n D ((firsts n D).getD ((q + 1) % (firsts n D).length) 0)).getD 0 0 =
          pj n D (m + 1) := by
      intro q hq
      have hfq : (firsts n D).getD q 0 ∈ firsts n D := by
        rw [exc_getD _ _ _ hq]; exact List.getElem_mem _
      obtain ⟨hfK, hfl, r, hr, hbs, hall, hfalse⟩ := fb_first_data n D hK m0 hm0 _ hfq
      obtain ⟨i', hi', hA, hB⟩ := exc_prev_block n D hK _ hfalse
      have hfi' : (firsts n D).getD i' 0 ∈ firsts n D := by
        rw [exc_getD _ _ _ hi']; exact List.getElem_mem _
      obtain ⟨-, -, r', -, hbs', -, -⟩ := fb_first_data n D hK m0 hm0 _ hfi'
      rw [hlenA, hbs', Nat.add_sub_cancel, exc_block_getD n D _ _ (by omega)] at hA
      obtain ⟨he, -⟩ := txc_off_eq n D hK m0 hm0 _ _ r' r hfi' hfq (by omega) (by omega)
        (txc_pj_mod n D hK0 _ _ hA)
      have hii : i' = q := by
        rw [exc_getD _ _ _ hi', exc_getD _ _ _ hq] at he
        exact (List.Nodup.getElem_inj_iff (by unfold firsts robots; exact List.nodup_range.filter _)).mp he
      subst hii
      refine ⟨_, hfalse, ?_, hB⟩
      rw [hlenA, hbs, Nat.add_sub_cancel, exc_block_getD n D _ _ (by omega)]
    have hlenW : (walkers n D done).length = 2 * (firsts n D).length := by
      unfold walkers; rw [ite_eq_right_of_eq_false _ _ (eq_false ho)]; dsimp only; rw [exc_fm_len]
    rw [hlenW] at hi
    obtain ⟨q, hq⟩ : ∃ q, q = i / 2 := ⟨_, rfl⟩
    have hqlt : q < (firsts n D).length := by omega
    obtain ⟨m, hm, hA, hB⟩ := hpair q hqlt
    have hg2 := fb_gap_two n D hK hd m hm
    have hgl := exc_gap_le n D hK m
    have hPQ := exc_fw_gap n D hK0 m
    have hP := tcr_pj_lt n D m hn
    have hQ := tcr_pj_lt n D (m + 1) hn
    refine ⟨m, hm, ?_⟩
    unfold fw at hPQ
    have e1 := exc_mod2 (pj n D m + gap n D m) n (by omega)
    have e3 := exc_mod2 (pj n D (m + 1) + 1) n (by omega)
    have e4 := exc_mod2 (pj n D m + n - 1) n (by omega)
    have b3 := Nat.mod_lt (pj n D (m + 1) + 1) hn
    have e5 := exc_mod2 ((pj n D (m + 1) + 1) % n + n - (pj n D m + n - 1) % n) n (by omega)
    unfold walkers
    rw [ite_eq_right_of_eq_false _ _ (eq_false ho)]
    dsimp only
    rcases Nat.even_or_odd' i with ⟨q', rfl | rfl⟩
    · have hqq : q' = q := by omega
      subst hqq
      rw [(exc_fm_get _ _ _ _ q' hqlt).1]
      dsimp only
      rw [hA, hB]
      unfold fw bw
      rw [h1n]
      exact ⟨Or.inl ⟨rfl, rfl⟩, by omega, fun _ => by omega⟩
    · have hqq : q' = q := by omega
      subst hqq
      rw [(exc_fm_get _ _ _ _ q' hqlt).2]
      dsimp only
      rw [hA, hB]
      unfold fw bw
      rw [h1n]
      exact ⟨Or.inr ⟨rfl, rfl⟩, by omega, fun _ => by omega⟩

/-- In the Exploration phase for `17 ≤ k < n` with `gcd n k = 1`, `D` of total `k` and an execution `EXFrom` in progress, the current node of walker `j`, which has not yet finished (`steps j < ` its length), holds at most one robot in `cfgOf c`. -/
theorem ex_walker_single (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (D : ℕ → ℕ) (done : List (ℕ × ℕ)) (steps : List ℕ) (c : Fin k → ZMod n)
    (hex : EXFrom n (cfgOf c) D done steps)
    (hsum : (∑ z ∈ Finset.range n, D z) = k)
    (j : ℕ) (hj : j < (walkers n D done).length)
    (hlt : steps.getD j 0 < ((walkers n D done).getD j (0, 0, true)).2.1) :
    cfgOf c (stepFrom n ((walkers n D done).getD j (0, 0, true)).1 (steps.getD j 0)
      ((walkers n D done).getD j (0, 0, true)).2.2) ≤ 1 := by
  have hn : 0 < n := by omega
  have hex' := hex
  obtain ⟨hD, hsel, -, hlen, hle, hsame⟩ := hex'
  obtain ⟨hKk, hd, hl1, hl2, hbig, hone⟩ := final_blocks n k hk hkn hc D hsum hD
  have hK : 2 ≤ kk n D := by omega
  have hK0 : 0 < kk n D := by omega
  obtain ⟨m0, hm0⟩ := fb_exists_false n D hK (by omega) hd
  have hspec := xs_spec n k hk hkn hc D done hD hsum
  -- `applyMoves D done` vanishes where `D` does: Tower-Creation targets are robots of `D`
  have hA0 : ∀ y, D y = 0 → applyMoves D done y = 0 := by
    intro y hy
    have hnil : (done.filter fun q => q.2 == y) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro q hq hqy
      have h1 := (tg_adj n k hk hkn hc D hsum hD q (hsel.1.subset hq)).2.2.2
      have e : q.2 = y := by simpa using hqy
      rw [e, hy] at h1
      omega
    rw [xs_am, hnil, hy]
    simp
  -- every walker starts at a border robot
  have hstart : ∀ w ∈ walkers n D done, ∃ f ∈ firsts n D,
      w.1 = pj n D f ∨ w.1 = pj n D (f + (bsize n D f - 1)) := by
    intro w hw
    by_cases ho : kk n D % 2 = 1
    · exact es_walkers_odd n D done ho hl1 w hw
    · exact txc_walkers n D done ho w hw
  -- at a start, `applyMoves D done ≤ 1`: a border robot is no Tower-Creation target
  have hA1 : ∀ w ∈ walkers n D done, applyMoves D done w.1 ≤ 1 ∧ w.1 < n := by
    intro w hw
    obtain ⟨f, hf, hst⟩ := hstart w hw
    obtain ⟨a, ha, hwa⟩ : ∃ a, (a = 0 ∨ a = bsize n D f - 1) ∧ w.1 = pj n D (f + a) := by
      rcases hst with h | h
      · exact ⟨0, Or.inl rfl, by rw [Nat.add_zero]; exact h⟩
      · exact ⟨_, Or.inr rfl, h⟩
    have hb9 := hbig f hf
    have hwn : w.1 < n := by rw [hwa]; exact tcr_pj_lt n D _ hn
    have hD1 := hD.1 w.1 hwn
    have hnil : (done.filter fun q => q.2 == w.1) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro q hq hqy
      obtain ⟨f', s, t, hfK', hfl', -, -, hq2, -, ht, -, hsh⟩ :=
        tg_shape n k hk hkn hc D hsum hD q (hsel.1.subset hq)
      have hf' : f' ∈ firsts n D := exc_mem_firsts n D m0 hm0 f' hfK' hfl'
      have e : q.2 = w.1 := by simpa using hqy
      rw [hq2, hwa] at e
      have hab : a < bsize n D f := by omega
      obtain ⟨rfl, h2⟩ := txc_off_eq n D hK m0 hm0 f' f t a hf' hf ht hab
        (txc_pj_mod n D hK0 _ _ e)
      omega
    refine ⟨?_, hwn⟩
    rw [xs_am, hnil]
    simp only [List.length_nil, Nat.add_zero]
    omega
  -- the walkers start on distinct nodes
  have hcnt : ∀ y, ((walkers n D done).map Prod.fst).count y =
      ((walkers n D done).filter fun q => q.1 == y).length := by
    intro y
    rw [List.count_eq_length_filter, List.filter_map, List.length_map]
    congr 1
  have hnd : ((walkers n D done).map Prod.fst).Nodup := by
    rw [List.nodup_iff_count_le_one]
    intro y
    rw [hcnt]
    rcases Nat.eq_zero_or_pos ((walkers n D done).filter fun q => q.1 == y).length with h0 | hp
    · omega
    · obtain ⟨w, hw⟩ := List.exists_mem_of_length_pos hp
      rw [List.mem_filter] at hw
      have hwy : w.1 = y := by simpa using hw.2
      have h1 := hA1 w hw.1
      rw [hwy] at h1
      exact (ex_starts_le n k hk hkn hc D done steps c hex hsum y h1.2).trans h1.1
  have hinj : ∀ i i', i < (walkers n D done).length → i' < (walkers n D done).length →
      ((walkers n D done).getD i (0, 0, true)).1 = ((walkers n D done).getD i' (0, 0, true)).1 →
      i = i' := by
    intro i i' hi hi' h
    rw [exc_getD _ _ _ hi, exc_getD _ _ _ hi'] at h
    have h' : ((walkers n D done).map Prod.fst)[i]'(by simpa using hi) =
        ((walkers n D done).map Prod.fst)[i']'(by simpa using hi') := by simpa using h
    exact (List.Nodup.getElem_inj_iff hnd).mp h'
  -- the position of a walker after `s ≥ 1` steps: strictly inside the gap after `m`
  have hposn : ∀ i < (walkers n D done).length, ∀ s, 1 ≤ s →
      s ≤ ((walkers n D done).getD i (0, 0, true)).2.1 →
      ∃ m t, link n D m = false ∧ 0 < t ∧ t < gap n D m ∧
        stepFrom n ((walkers n D done).getD i (0, 0, true)).1 s
          ((walkers n D done).getD i (0, 0, true)).2.2 = fw n (pj n D m) t ∧
        ((((walkers n D done).getD i (0, 0, true)).2.2 = true ∧ t = s ∧
            ((walkers n D done).getD i (0, 0, true)).1 = pj n D m) ∨
          (((walkers n D done).getD i (0, 0, true)).2.2 = false ∧ t + s = gap n D m ∧
            ((walkers n D done).getD i (0, 0, true)).1 = pj n D (m + 1))) ∧
        (kk n D % 2 = 0 → 2 * ((walkers n D done).getD i (0, 0, true)).2.1 ≤ gap n D m) := by
    intro i hi s hs1 hsl
    obtain ⟨m, hm, hdir, hl1', hev⟩ := hspec i hi
    have hg2 := fb_gap_two n D hK hd m hm
    have hgl := exc_gap_le n D hK m
    rcases hdir with ⟨hdt, hst⟩ | ⟨hdf, hst⟩
    · refine ⟨m, s, hm, by omega, by omega, ?_, Or.inl ⟨hdt, rfl, hst⟩, hev⟩
      simp only [stepFrom, hdt, hst, ↓reduceIte]
    · refine ⟨m, gap n D m - s, hm, by omega, by omega, ?_, Or.inr ⟨hdf, by omega, hst⟩, hev⟩
      have hPQ := exc_fw_gap n D hK0 m
      simp only [stepFrom, hdf, hst, Bool.false_eq_true, ↓reduceIte]
      rw [← hPQ]
      exact xs_bw_fw n _ _ _ (by omega) (by omega)
  -- inside a gap `D` is empty
  have hint : ∀ i < (walkers n D done).length, ∀ s, 1 ≤ s →
      s ≤ ((walkers n D done).getD i (0, 0, true)).2.1 →
      D (stepFrom n ((walkers n D done).getD i (0, 0, true)).1 s
        ((walkers n D done).getD i (0, 0, true)).2.2) = 0 := by
    intro i hi s h1 h2
    obtain ⟨m, t, -, ht0, htg, he, -⟩ := hposn i hi s h1 h2
    rw [he]
    exact between_empty n D m t ht0 htg
  -- starts are robots of `D`
  have hstD : ∀ i < (walkers n D done).length,
      0 < D ((walkers n D done).getD i (0, 0, true)).1 ∧
        ((walkers n D done).getD i (0, 0, true)).1 < n := by
    intro i hi
    obtain ⟨m, -, hdir, -⟩ := hspec i hi
    rcases hdir with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;>
      exact ⟨(pj_occupied n D hK0 _).2, (pj_occupied n D hK0 _).1⟩
  have hstep0 : ∀ i < (walkers n D done).length,
      stepFrom n ((walkers n D done).getD i (0, 0, true)).1 0
        ((walkers n D done).getD i (0, 0, true)).2.2 = ((walkers n D done).getD i (0, 0, true)).1 := by
    intro i hi
    have h := (hstD i hi).2
    unfold stepFrom fw bw
    split_ifs
    · rw [Nat.add_zero, Nat.mod_eq_of_lt h]
    · rw [Nat.zero_mod, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt h]
  -- a walker that made a step meets the unfinished walker `j` only if it is `j`
  have hmeet : ∀ i < (walkers n D done).length, 1 ≤ steps.getD i 0 → 1 ≤ steps.getD j 0 →
      stepFrom n ((walkers n D done).getD i (0, 0, true)).1 (steps.getD i 0)
          ((walkers n D done).getD i (0, 0, true)).2.2 =
        stepFrom n ((walkers n D done).getD j (0, 0, true)).1 (steps.getD j 0)
          ((walkers n D done).getD j (0, 0, true)).2.2 → i = j := by
    intro i hi h1 h1j he
    obtain ⟨m, t, hm, ht0, htg, hx, hd1, hev⟩ := hposn i hi _ h1 (hle i)
    obtain ⟨m', t', hm', ht0', htg', hx', hd1', hev'⟩ := hposn j hj _ h1j (hle j)
    rw [hx, hx'] at he
    obtain ⟨htt, hmm⟩ := xs_unique n D hK m m' t t' htg htg' he
    have hG : gap n D m = gap n D m' := by rw [← gap_mod n D m, hmm, gap_mod]
    have hP : pj n D m = pj n D m' := exc_pj_congr n D _ _ hmm
    have hP1 : pj n D (m + 1) = pj n D (m' + 1) :=
      exc_pj_congr n D _ _ (by rw [Nat.add_mod, hmm, ← Nat.add_mod])
    have hli := hle i
    by_contra hij
    rcases hd1 with ⟨hdi, hti, hsi⟩ | ⟨hdi, hti, hsi⟩ <;>
      rcases hd1' with ⟨hdj, htj, hsj⟩ | ⟨hdj, htj, hsj⟩
    · exact hij (hinj i j hi hj (by rw [hsi, hsj, hP]))
    · by_cases ho : kk n D % 2 = 1
      · have := es_walkers_odd_length n D done ho
        omega
      · have := hev (by omega)
        have := hev' (by omega)
        omega
    · by_cases ho : kk n D % 2 = 1
      · have := es_walkers_odd_length n D done ho
        omega
      · have := hev (by omega)
        have := hev' (by omega)
        omega
    · exact hij (hinj i j hi hj (by rw [hsi, hsj, hP1]))
  -- counting at the node `x` of walker `j`
  obtain ⟨x, hx⟩ : ∃ x, stepFrom n ((walkers n D done).getD j (0, 0, true)).1 (steps.getD j 0)
      ((walkers n D done).getD j (0, 0, true)).2.2 = x := ⟨_, rfl⟩
  rw [hx]
  have hxn : x < n := by
    rw [← hx]; unfold stepFrom fw bw; split_ifs <;> exact Nat.mod_lt _ hn
  have hjmem : (walkers n D done).getD j (0, 0, true) ∈ walkers n D done := by
    rw [exc_getD _ _ _ hj]; exact List.getElem_mem _
  -- every walker standing on `x` is `j`
  have key : ∀ i < (walkers n D done).length,
      stepFrom n ((walkers n D done).getD i (0, 0, true)).1 (steps.getD i 0)
        ((walkers n D done).getD i (0, 0, true)).2.2 = x → i = j := by
    intro i hi hP
    by_cases hj0 : steps.getD j 0 = 0
    · have hxe : x = ((walkers n D done).getD j (0, 0, true)).1 := by
        rw [← hx, hj0, hstep0 j hj]
      by_cases hi0 : steps.getD i 0 = 0
      · rw [hi0, hstep0 i hi] at hP
        exact hinj i j hi hj (hP.trans hxe)
      · have h0 := hint i hi _ (by omega) (hle i)
        rw [hP, hxe] at h0
        have := (hstD j hj).1
        omega
    · by_cases hi0 : steps.getD i 0 = 0
      · rw [hi0, hstep0 i hi] at hP
        have h0 := hint j hj _ (by omega) (hle j)
        rw [hx, ← hP] at h0
        have := (hstD i hi).1
        omega
      · exact hmeet i hi (by omega) (by omega) (hP.trans hx.symm)
  have hin : ((walkerMoves n (walkers n D done) steps).filter fun q => q.2 == x).length ≤ 1 := by
    have e : ((walkerMoves n (walkers n D done) steps).filter fun q => q.2 == x).length =
        (((walkers n D done).zip steps).filter
          fun q => stepFrom n q.1.1 q.2 q.1.2.2 == x).length := by
      unfold walkerMoves; rw [List.filter_map, List.length_map]; rfl
    rw [e]
    have key' : ∀ i (hi : i < ((walkers n D done).zip steps).length),
        (stepFrom n (((walkers n D done).zip steps)[i]).1.1 (((walkers n D done).zip steps)[i]).2
          (((walkers n D done).zip steps)[i]).1.2.2 == x) = true → i = j := by
      intro i hi hP
      have hiW : i < (walkers n D done).length := by
        simp only [List.length_zip] at hi; omega
      have hiS : i < steps.length := by rw [hlen]; exact hiW
      simp only [List.getElem_zip, beq_iff_eq] at hP
      rw [← exc_getD (walkers n D done) (0, 0, true) i hiW, ← exc_getD steps 0 i hiS] at hP
      exact key i hiW hP
    apply xs_filter_le_one
    intro i i' hi hi' h1 h2
    rw [key' i hi h1, key' i' hi' h2]
  have hout : ((walkerMoves n (walkers n D done) steps).filter fun q => q.1 == x).length =
      ((walkers n D done).filter fun q => q.1 == x).length := by
    unfold walkerMoves
    rw [List.filter_map, List.length_map]
    exact xs_zip_filter_length (fun q : ℕ × ℕ × Bool => q.1 == x) _ _ hlen
  rw [hsame x hxn, xs_am (applyMoves D done), hout]
  by_cases hj0 : steps.getD j 0 = 0
  · have hxe : x = ((walkers n D done).getD j (0, 0, true)).1 := by
      rw [← hx, hj0, hstep0 j hj]
    have hA := (hA1 _ hjmem).1
    rw [← hxe] at hA
    have hpos : 0 < ((walkers n D done).filter fun q => q.1 == x).length :=
      List.length_pos_of_mem (List.mem_filter.mpr ⟨hjmem, by simp [hxe]⟩)
    omega
  · have hD0 : D x = 0 := by rw [← hx]; exact hint j hj _ (by omega) (hle j)
    rw [hA0 x hD0]
    omega

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams
