module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpFixedData
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpSafeB2
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpMonoA
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpStep

@[expose] public section

/-!
# Fixed-interdistance progress of type A

Subtask of hub task 2422, [Flocchini2013Ring] Lemmas 3.1–3.5, pp. 10–13, in atomic rounds.

Proof plan (#2769): robots keep their cyclic order, so the ring index of every robot shifts by
one `s` (`fixedA_transport`). Links persist; a new link comes from an isolated mover reaching a
block of the target size, and a mover's gap drops by one (`fixedA_links`). Block sizes then grow
(`fixedA_bsize_mono_shift`). A new link is a join (`fixedA_join_shift`); with no join the links
are unchanged and the target data improve (`fixedA_nojoin_targets`).

Every robot stays or steps by one to an empty node (`fA_disp`); in integer offsets from one robot,
three robots keep their cyclic order (`fA_next_step`), which gives the uniform shift.

`#print axioms fixed_setup_A`: `propext`, `Classical.choice`, `Quot.sound` (single-core check,
7 Dec 2026).

| Source item | Lean | Status |
|---|---|---|
| Fixed-interdistance progress of type A | `fixed_setup_A` | PROVED |
| run-length monotonicity and shift invariance | `fixedA_bsize_mono_shift`, `fixedA_link_shift_eq` | PROVED |
| a new link is a join | `fixedA_join_shift` | PROVED |
| robots and ring indices | `fixedA_rank` | PROVED |
| a type A move (`moveOf_spec`, `playersA` with its priority filter) | `fixedA_move`, `fA_mem_playersA` | PROVED |
| uniform index shift (the next robot stays next: `fA_next_step`) | `fixedA_transport` | PROVED |
| links after the round | `fixedA_links` | PROVED |
| targets with no join | `fixedA_nojoin_targets` | PROVED |
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

open MobilityMatters.Assemble.GraphRobots

/-- If the Boolean predicates `p` and `q` agree on every element of `l`, then truncating `l` at the first failure of `p` and at the first failure of `q` gives the same list: `l.takeWhile p = l.takeWhile q`. -/
theorem fixedA_takeWhile_congr {p q : ℕ → Bool} :
    ∀ l : List ℕ, (∀ t ∈ l, p t = q t) → l.takeWhile p = l.takeWhile q
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.takeWhile_cons, h a (by simp)]
    rw [fixedA_takeWhile_congr l (fun t ht => h t (by simp [ht]))]

/-- If `p t = true` implies `q t = true` for every `t` occurring in `l`, then the initial run of `true` values of `p` in `l` is no longer than that of `q`: `(l.takeWhile p).length ≤ (l.takeWhile q).length`. -/
theorem fixedA_takeWhile_length_mono {p q : ℕ → Bool} :
    ∀ l : List ℕ, (∀ t ∈ l, p t = true → q t = true) →
      (l.takeWhile p).length ≤ (l.takeWhile q).length
  | [], _ => le_rfl
  | a :: l, h => by
    have ih := fixedA_takeWhile_length_mono l (fun t ht => h t (by simp [ht]))
    cases hp : p a
    · simp [List.takeWhile_cons, hp]
    · simp [hp, h a (by simp) hp, ih]

/-- Let `g` and `h` be configurations with `kk n h = kk n g`, and let every link of `g` persist in `h` shifted by `s`, i.e. `link n g t = true` implies `link n h (t + s) = true`. Then the block size at `j` in `g` is at most the block size at `j + s` in `h`: `bsize n g j ≤ bsize n h (j + s)`. -/
theorem fixedA_bsize_mono_shift (n : ℕ) (g h : ℕ → ℕ) (_hK : 0 < kk n g)
    (hKh : kk n h = kk n g) (s : ℕ)
    (hl : ∀ t, link n g t = true → link n h (t + s) = true) (j : ℕ) :
    bsize n g j ≤ bsize n h (j + s) := by
  have hf : fwdRun n g j ≤ fwdRun n h (j + s) := by
    unfold fwdRun
    rw [hKh]
    apply fixedA_takeWhile_length_mono
    intro t _ ht
    rw [show j + s + t = (j + t) + s by omega]
    exact hl _ ht
  have hb : bwdRun n g j ≤ bwdRun n h (j + s) := by
    unfold bwdRun
    rw [hKh]
    apply fixedA_takeWhile_length_mono
    intro t ht h1
    have := List.mem_range.mp ht
    rw [show j + s + kk n g - 1 - t = (j + kk n g - 1 - t) + s by omega]
    exact hl _ h1
  unfold bsize
  omega

/-- Let `g` and `h` have the same number of occupied nodes (`kk n h = kk n g`) and suppose the links of `h` are exactly those of `g` shifted by `s`: `link n h (t + s) = link n g t` for all `t`. Then block sizes and isolation shift with the links: `bsize n h (j + s) = bsize n g j` and `isolated n h (j + s) = isolated n g j`. -/
theorem fixedA_link_shift_eq (n : ℕ) (g h : ℕ → ℕ) (hK : 0 < kk n g)
    (hKh : kk n h = kk n g) (s : ℕ)
    (hl : ∀ t, link n h (t + s) = link n g t) (j : ℕ) :
    bsize n h (j + s) = bsize n g j ∧ isolated n h (j + s) = isolated n g j := by
  have hf : fwdRun n h (j + s) = fwdRun n g j := by
    unfold fwdRun
    rw [hKh]
    congr 2
    funext t
    rw [show j + s + t = (j + t) + s by omega, hl]
  have hb : bwdRun n h (j + s) = bwdRun n g j := by
    unfold bwdRun
    rw [hKh]
    congr 1
    apply fixedA_takeWhile_congr
    intro t ht
    have := List.mem_range.mp ht
    rw [show j + s + kk n g - 1 - t = (j + kk n g - 1 - t) + s by omega, hl]
  refine ⟨by unfold bsize; rw [hf, hb], ?_⟩
  unfold isolated
  rw [hKh, show j + s + kk n g - 1 = (j + kk n g - 1) + s by omega, hl, hl]

/-- Recall `b2tw p K` is the length of the initial run of `true` values of `p` in `List.range K`. If `p K = false`, extending the range from `K` to `K + 1` adds no further initial `true` values, so `b2tw p (K + 1) = b2tw p K`. -/
theorem fixedA_b2tw_succ_of_false (p : ℕ → Bool) (K : ℕ) (h : p K = false) :
    b2tw p (K + 1) = b2tw p K := by
  induction K generalizing p with
  | zero => rw [b2tw_succ, h]; rfl
  | succ K ih =>
    rw [b2tw_succ, b2tw_succ (p := p) (K := K), ih (fun t => p (t + 1)) h]

/-- If `p t = true` implies `q t = true` for every `t < K`, then the initial run of `true` values of `p` within `List.range K` is no longer than that of `q`: `b2tw p K ≤ b2tw q K`. -/
theorem fixedA_b2tw_mono (p q : ℕ → Bool) (K : ℕ) (h : ∀ t < K, p t = true → q t = true) :
    b2tw p K ≤ b2tw q K :=
  fixedA_takeWhile_length_mono _ (fun t ht => h t (List.mem_range.mp ht))

/-- Suppose `kk n g ≥ 2`, `kk n h = kk n g`, links of `g` persist in `h` shifted by `s`, and a new link appears at `t`: `link n g t = false` but `link n h (t + s) = true`. Then the block containing the new link in `h` is strictly larger than the blocks at both `t` and `t + 1` in `g`, and `t + s` and `t + 1 + s` lie in the same block of `h`: `bsize n h (t + 1 + s) = bsize n h (t + s)`. -/
theorem fixedA_join_shift (n : ℕ) (g h : ℕ → ℕ) (hK : 2 ≤ kk n g)
    (hKh : kk n h = kk n g) (s : ℕ)
    (hl : ∀ t, link n g t = true → link n h (t + s) = true) (t : ℕ)
    (h0 : link n g t = false) (h1 : link n h (t + s) = true) :
    bsize n g t < bsize n h (t + s) ∧ bsize n g (t + 1) < bsize n h (t + s) ∧
      bsize n h (t + 1 + s) = bsize n h (t + s) := by
  obtain ⟨K, hKe⟩ : ∃ K, kk n g = K + 1 := ⟨kk n g - 1, by omega⟩
  have hKe' : kk n h = K + 1 := by rw [hKh, hKe]
  have hwrap : (t + 1 + K) % kk n g = t % kk n g := by
    rw [hKe, show t + 1 + K = t + (K + 1) by omega, Nat.add_mod_right]
  have hwrap' : (t + 1 + kk n g - 1 - 0) % kk n g = t % kk n g := by
    rw [show t + 1 + kk n g - 1 - 0 = t + kk n g by omega, Nat.add_mod_right]
  have fg0 : fwdRun n g t = 0 := by
    rw [b2_fwdRun_eq]; exact b2tw_zero _ _ (by simpa using h0)
  have bg1 : bwdRun n g (t + 1) = 0 := by
    rw [b2_bwdRun_eq]
    apply b2tw_zero
    rw [exc_link_congr n g _ t hwrap']
    exact h0
  have fg1 : fwdRun n g (t + 1) = b2tw (fun u => link n g (t + 1 + u)) K := by
    rw [b2_fwdRun_eq, hKe]
    apply fixedA_b2tw_succ_of_false
    rw [exc_link_congr n g _ t hwrap]
    exact h0
  have fh : fwdRun n h (t + s) = b2tw (fun u => link n h (t + s + (u + 1))) K + 1 := by
    rw [b2_fwdRun_eq, hKe', b2tw_succ]
    simp [h1]
  have fmono : b2tw (fun u => link n g (t + 1 + u)) K ≤
      b2tw (fun u => link n h (t + s + (u + 1))) K := by
    apply fixedA_b2tw_mono
    intro u _ hu
    rw [show t + s + (u + 1) = (t + 1 + u) + s by omega]
    exact hl _ hu
  have bmono : bwdRun n g t ≤ bwdRun n h (t + s) := by
    unfold bwdRun
    rw [hKh]
    apply fixedA_takeWhile_length_mono
    intro u hu h2
    have := List.mem_range.mp hu
    rw [show t + s + kk n g - 1 - u = (t + kk n g - 1 - u) + s by omega]
    exact hl _ h2
  refine ⟨?_, ?_, ?_⟩
  · unfold bsize; omega
  · unfold bsize; omega
  · by_cases hf : ∃ f, link n h f = false
    · obtain ⟨f, hf⟩ := hf
      rw [show t + 1 + s = t + s + 1 by omega]
      exact b2_step n h (by omega) f hf (t + s) h1
    · have hf' : ∀ x, link n h x = true := fun x => by
        cases e : link n h x
        · exact absurd ⟨x, e⟩ hf
        · rfl
      have hall : ∀ x, bsize n h x = 2 * kk n h + 1 := by
        intro x
        unfold bsize
        rw [b2_fwdRun_eq, b2_bwdRun_eq, b2tw_all _ _ (fun u _ => hf' _),
          b2tw_all _ _ (fun u _ => hf' _)]
        omega
      rw [hall, hall]

/-- If `j < (occ n g).length`, then the `j`-th occupied node `pj n g j` is exactly the `j`-th element of the occupied-node list `occ n g`, written `(occ n g)[j]`. -/
theorem fixedA_pj_lt (n : ℕ) (g : ℕ → ℕ) (j : ℕ) (h : j < (occ n g).length) :
    pj n g j = (occ n g)[j] := by
  have h' : j < kk n g := h
  unfold pj
  rw [Nat.mod_eq_of_lt h']
  simp [h]

/-- Assuming `0 < kk n g`, the block size at the position `(occ n g).idxOf (pj n g j)` of the occupied node `pj n g j` in `occ n g` equals the block size at `j` itself: `bsize n g ((occ n g).idxOf (pj n g j)) = bsize n g j`. -/
theorem fixedA_bsize_idxOf (n : ℕ) (g : ℕ → ℕ) (hK : 0 < kk n g) (j : ℕ) :
    bsize n g ((occ n g).idxOf (pj n g j)) = bsize n g j := by
  have hmem : pj n g j ∈ occ n g := (mem_occ n g _).mpr (pj_occupied n g hK j)
  have hlt : (occ n g).idxOf (pj n g j) < kk n g := List.idxOf_lt_length_iff.mpr hmem
  have hp : pj n g ((occ n g).idxOf (pj n g j)) = pj n g j := by
    have hlt' : (occ n g).idxOf (pj n g j) < (occ n g).length := hlt
    rw [fixedA_pj_lt n g _ hlt']
    exact List.getElem_idxOf hlt'
  exact b2_bsize_congr n g _ _ (b2_pj_inj n g hK _ _ hp)

/-- For a configuration `c : Fin k → ZMod n` with `NeZero n`, the node `(c i).val` occupied by robot `i` is an occupied node of `cfgOf c`: it belongs to `occ n (cfgOf c)`. -/
theorem fixedA_val_occ (n k : ℕ) [NeZero n] (c : Fin k → ZMod n) (i : Fin k) :
    (c i).val ∈ occ n (cfgOf c) := by
  refine (mem_occ _ _ _).mpr ⟨ZMod.val_lt _, ?_⟩
  rw [cfgOf_val]
  unfold ringCount
  exact Finset.card_pos.mpr ⟨i, by simp⟩

/-- Let `hr : FixedSetupRound n k c c'` be a fixed setup round from `c` to `c'`, with `17 ≤ k` and `k < n`, and let `s` be a shift such that every robot whose node in `c` is `pj n (cfgOf c) t` has node `pj n (cfgOf c') (t + s)` in `c'`. Then every index `t` is occupied in `c` by some robot, every robot `i` occurs at some index `t` in `c`, and for such a pair the labelled block sizes agree with the index-based ones: `fixedBlockSize c i = bsize n (cfgOf c) t` and `fixedBlockSize c' i = bsize n (cfgOf c') (t + s)`. -/
theorem fixedA_rank (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n)
    (c c' : Fin k → ZMod n) (hr : FixedSetupRound n k c c') (s : ℕ)
    (hs : ∀ (i : Fin k) (t : ℕ), (c i).val = pj n (cfgOf c) t →
      (c' i).val = pj n (cfgOf c') (t + s)) :
    (∀ t, ∃ i : Fin k, (c i).val = pj n (cfgOf c) t) ∧
    (∀ i : Fin k, ∃ t, (c i).val = pj n (cfgOf c) t) ∧
    (∀ (i : Fin k) (t : ℕ), (c i).val = pj n (cfgOf c) t →
      fixedBlockSize c i = bsize n (cfgOf c) t ∧
        fixedBlockSize c' i = bsize n (cfgOf c') (t + s)) := by
  have : NeZero n := ⟨by omega⟩
  have hkk : kk n (cfgOf c) = k := kk_cfgOf n k (by omega) c hr.free
  have hkk' : kk n (cfgOf c') = k := kk_cfgOf n k (by omega) c' hr.freeNext
  have hK : 0 < kk n (cfgOf c) := by omega
  have hK' : 0 < kk n (cfgOf c') := by omega
  refine ⟨fun t => ?_, fun i => ?_, fun i t ht => ?_⟩
  · obtain ⟨hlt, hpos⟩ := pj_occupied n _ hK t
    obtain ⟨i, hi⟩ := exists_robot n k c _ hpos
    exact ⟨i, by rw [hi, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]⟩
  · have hmem := fixedA_val_occ n k c i
    have hlt : (occ n (cfgOf c)).idxOf (c i).val < kk n (cfgOf c) :=
      List.idxOf_lt_length_iff.mpr hmem
    refine ⟨(occ n (cfgOf c)).idxOf (c i).val, ?_⟩
    have hlt' : (occ n (cfgOf c)).idxOf (c i).val < (occ n (cfgOf c)).length := hlt
    rw [fixedA_pj_lt n _ _ hlt']
    exact (List.getElem_idxOf hlt').symm
  · constructor
    · unfold fixedBlockSize
      rw [ht]
      exact fixedA_bsize_idxOf n _ hK t
    · unfold fixedBlockSize
      rw [hs i t ht]
      exact fixedA_bsize_idxOf n _ hK' (t + s)

/-! ## Integer and cast tools -/

/-- For integers `n` and `z`, if `n` does not divide `z` (`¬ n ∣ z`), then `z` is distinct from each of `0`, `n` and `-n`. -/
theorem fA_ndvd (n z : ℤ) (h : ¬ n ∣ z) : z ≠ 0 ∧ z ≠ n ∧ z ≠ -n :=
  ⟨by rintro rfl; exact h (dvd_zero _), by rintro rfl; exact h dvd_rfl,
    by rintro rfl; exact h (dvd_neg.mpr dvd_rfl)⟩

/-- For integers `n` and `v` with `-n ≤ v` and `v < 2 * n` (the hypothesis `0 < n` is unused), the remainder `v % n` is one of `v`, `v - n` or `v + n`: if `0 ≤ v < n` it is `v`; if `n ≤ v` it is `v - n`; if `v < 0` it is `v + n`. -/
theorem fA_emod (n v : ℤ) (_hn : 0 < n) (h1 : -n ≤ v) (h2 : v < 2 * n) :
    (v % n = v ∧ 0 ≤ v ∧ v < n) ∨ (v % n = v - n ∧ n ≤ v) ∨ (v % n = v + n ∧ v < 0) := by
  rcases lt_or_ge v 0 with h | h
  · right; right
    refine ⟨?_, h⟩
    have e : (v + n) % n = v % n := Int.emod_eq_add_self_emod.symm
    have e2 : (v + n) % n = v + n := Int.emod_eq_of_lt (by omega) (by omega)
    rw [← e, e2]
  · rcases lt_or_ge v n with h' | h'
    · exact Or.inl ⟨Int.emod_eq_of_lt h h', h, h'⟩
    · right; left
      refine ⟨?_, h'⟩
      have e : (v - n + n) % n = (v - n) % n := Int.emod_eq_add_self_emod.symm
      have e2 : (v - n) % n = v - n := Int.emod_eq_of_lt (by omega) (by omega)
      rw [show v - n + n = v by ring] at e
      rw [e, e2]

/-- For `X` and `Y` in `ZMod n` written as offsets from a common base `A`, namely `X = A + (x : ZMod n)` and `Y = A + (y : ZMod n)`, the nodes agree exactly when the integer offsets differ by a multiple of `n`: `X = Y ↔ (n : ℤ) ∣ y - x`. -/
theorem fA_eq_iff {n : ℕ} (A X Y : ZMod n) (x y : ℤ) (hx : X = A + (x : ZMod n))
    (hy : Y = A + (y : ZMod n)) : X = Y ↔ (n : ℤ) ∣ y - x := by
  rw [hx, hy, add_right_inj, ZMod.intCast_eq_intCast_iff_dvd_sub]

/-- With `3 ≤ n`, the offsets `e1` and `e2` in `[-1, 1]` are determined by the node reached from `x`: if `x + (e1 : ZMod n) = x + (e2 : ZMod n)` then `e1 = e2`. -/
theorem fA_e_inj {n : ℕ} (hn : 3 ≤ n) (x : ZMod n) (e1 e2 : ℤ) (h1 : -1 ≤ e1 ∧ e1 ≤ 1)
    (h2 : -1 ≤ e2 ∧ e2 ≤ 1) (h : x + (e1 : ZMod n) = x + (e2 : ZMod n)) : e1 = e2 := by
  have hd := (fA_eq_iff x _ _ e1 e2 rfl rfl).mp h
  have := Int.eq_zero_of_abs_lt_dvd hd (abs_lt.mpr ⟨by omega, by omega⟩)
  omega

/-- If robots `a` and `b` move from `c` to `c'` by integer offsets `ea` and `eb`, i.e. `c' a = c a + (ea : ZMod n)` and `c' b = c b + (eb : ZMod n)`, then the representative of the new difference `c' b - c' a` is the old representative `((c b - c a).val : ℤ)` adjusted by `eb - ea` and reduced modulo `n`. -/
theorem fA_val_sub {n k : ℕ} [NeZero n] (c c' : Fin k → ZMod n) (a b : Fin k) (ea eb : ℤ)
    (ha : c' a = c a + (ea : ZMod n)) (hb : c' b = c b + (eb : ZMod n)) :
    ((c' b - c' a).val : ℤ) = (((c b - c a).val : ℤ) + eb - ea) % n := by
  have e : c' b - c' a = (((((c b - c a).val : ℕ) : ℤ) + eb - ea : ℤ) : ZMod n) := by
    rw [ha, hb]; push_cast; rw [ZMod.natCast_zmod_val]; ring
  rw [e, ZMod.val_intCast]

/-- The node `c x` is recovered from the node `c a` of robot `a` by adding the canonical representative `((c x - c a).val : ℕ)` of the difference `c x - c a`, cast to `ZMod n`. -/
theorem fA_rep {n k : ℕ} [NeZero n] (c : Fin k → ZMod n) (a x : Fin k) :
    c x = c a + ((((c x - c a).val : ℕ) : ℤ) : ZMod n) := by
  rw [Int.cast_natCast, ZMod.natCast_zmod_val]; ring

/-- Assuming `0 < kk n (cfgOf c)`, every occupied-node index `t` is realised by some robot `i`: `(c i).val = pj n (cfgOf c) t`. -/
theorem fA_robot_at {n k : ℕ} [NeZero n] (c : Fin k → ZMod n) (hK : 0 < kk n (cfgOf c)) (t : ℕ) :
    ∃ i, (c i).val = pj n (cfgOf c) t := by
  obtain ⟨hlt, hpos⟩ := pj_occupied n _ hK t
  obtain ⟨i, hi⟩ := exists_robot n k c _ hpos
  exact ⟨i, by rw [hi, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]⟩

/-- Every robot `i` of `c` occupies some occupied-node index: there is `t` with `(c i).val = pj n (cfgOf c) t`. -/
theorem fA_idx {n k : ℕ} [NeZero n] (c : Fin k → ZMod n) (i : Fin k) :
    ∃ t, (c i).val = pj n (cfgOf c) t := by
  have hmem := fixedA_val_occ n k c i
  have hlt : (occ n (cfgOf c)).idxOf (c i).val < (occ n (cfgOf c)).length :=
    List.idxOf_lt_length_iff.mpr hmem
  refine ⟨(occ n (cfgOf c)).idxOf (c i).val, ?_⟩
  rw [fixedA_pj_lt n _ _ hlt]
  exact (List.getElem_idxOf hlt).symm

/-- Assuming `0 < kk n (cfgOf c)`, if robot `a` occupies index `t` and robot `b` occupies the next index `t + 1` in `cfgOf c`, then the gap at `t` equals the representative of the node difference `c b - c a`: `gap n (cfgOf c) t = (c b - c a).val`. -/
theorem fA_gap {n k : ℕ} [NeZero n] (c : Fin k → ZMod n) (hK : 0 < kk n (cfgOf c)) (a b : Fin k)
    (t : ℕ) (ha : (c a).val = pj n (cfgOf c) t) (hb : (c b).val = pj n (cfgOf c) (t + 1)) :
    gap n (cfgOf c) t = (c b - c a).val := by
  have hlt := (pj_occupied n _ hK t).1
  have e : (((pj n (cfgOf c) (t + 1) + n - pj n (cfgOf c) t) % n : ℕ) : ZMod n) = c b - c a := by
    rw [ZMod.natCast_mod, Nat.cast_sub (by omega), ← ha, ← hb]
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_self]; ring
  unfold gap
  rw [← e, ZMod.val_natCast, Nat.mod_mod]

/-- The gap depends only on the index modulo `kk n g`: if `x % kk n g = y % kk n g` then `gap n g x = gap n g y`. -/
theorem fA_gap_congr (n : ℕ) (g : ℕ → ℕ) (x y : ℕ) (h : x % kk n g = y % kk n g) :
    gap n g x = gap n g y := by
  rw [← gap_mod n g x, ← gap_mod n g y, h]

/-- Membership in `playersA`, keeping the priority filter. -/
theorem fA_mem_playersA (n : ℕ) (g : ℕ → ℕ) (x y : ℕ) (h : (x, y) ∈ playersA n g) :
    ∃ j, isolated n g j = true ∧ x = pj n g j ∧
      ((isolated n g (j + 1) = false ∧ bsize n g (j + 1) = fixedATargetSize n g ∧
          gap n g j = fixedATargetGap n g ∧ y = fw n (pj n g j) 1) ∨
        (isolated n g (j + kk n g - 1) = false ∧
          bsize n g (j + kk n g - 1) = fixedATargetSize n g ∧
          gap n g (j + kk n g - 1) = fixedATargetGap n g ∧ y = bw n (pj n g j) 1)) := by
  unfold playersA at h
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter] at h
  obtain ⟨j, ⟨_, hiso⟩, q, ⟨hq, hf⟩, he⟩ := h
  refine ⟨j, hiso, (Prod.mk.inj he).1.symm, ?_⟩
  have hy := (Prod.mk.inj he).2
  simp only [Bool.and_eq_true, beq_iff_eq] at hf
  obtain ⟨hS, hm⟩ := hf
  unfold nbIso at hq
  rw [List.mem_append] at hq
  rcases hq with hq | hq
  · split_ifs at hq with hc
    · left
      simp only [List.mem_singleton] at hq
      subst hq
      simp only [Bool.not_eq_true'] at hc
      exact ⟨hc, hS, hm, hy.symm⟩
    · simp at hq
  · split_ifs at hq with hc
    · right
      simp only [List.mem_singleton] at hq
      subst hq
      simp only [Bool.not_eq_true'] at hc
      exact ⟨hc, hS, hm, hy.symm⟩
    · simp at hq

/-- In a `FixedSetupRound` from `c` to `c'` with `17 ≤ k`, `k < n`, `Nat.Coprime n k` and `kind n (cfgOf c) = .A`, a robot `i` that moves (`c' i ≠ c i`) is a type A player: the pair of its old and new nodes, `((c i).val, (c' i).val)`, belongs to `playersA n (cfgOf c)`. -/
theorem fA_players {n k : ℕ} (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (c c' : Fin k → ZMod n) (hr : FixedSetupRound n k c c') (hA : kind n (cfgOf c) = .A)
    (i : Fin k) (hne : c' i ≠ c i) : ((c i).val, (c' i).val) ∈ playersA n (cfgOf c) := by
  rcases hr.step i with h | ⟨b, h⟩
  · exact absurd h hne
  · have hne' : moveOf (program k) n c i b ≠ c i := by rw [← h]; exact hne
    have hp := (moveOf_spec n k hk hkn hc c
      (fun x hx => le_trans (hr.free x hx) (by omega)) i b).2 hne'
    rw [← h] at hp
    unfold PlaysAt at hp
    split_ifs at hp with hcond
    · unfold setupPlayers at hp
      rw [hA] at hp
      exact hp
    · exact absurd hr.free hcond

/-- A mover lands on a node that no robot occupied. -/
theorem fA_empty {n k : ℕ} (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (c c' : Fin k → ZMod n) (hr : FixedSetupRound n k c c') (hA : kind n (cfgOf c) = .A)
    (i : Fin k) (hne : c' i ≠ c i) (q : Fin k) : c q ≠ c' i := by
  have : NeZero n := ⟨by omega⟩
  have h0 := (playersA_safe n k hk hkn hc c hr.free hA).1 _ _ (fA_players hk hkn hc c c' hr hA i hne)
  intro heq
  rw [← heq, cfgOf_val] at h0
  unfold ringCount at h0
  rw [Finset.card_eq_zero] at h0
  have hq : q ∈ (Finset.univ.filter fun m => c m = c q) := by simp
  rw [h0] at hq
  simp at hq

/-- In a `FixedSetupRound` from `c` to `c'` with `17 ≤ k`, `k < n`, `Nat.Coprime n k` and `kind n (cfgOf c) = .A`, a robot `i` at occupied-node index `t` (`(c i).val = pj n (cfgOf c) t`) either stays (`c' i = c i`) or is isolated at `t` and steps by one to a neighbouring block of the target size with the target gap: forward to `c i + 1` when the next index `t + 1` is not isolated, has block size `fixedATargetSize n (cfgOf c)` and gap `fixedATargetGap n (cfgOf c)`; or backward to `c i - 1` when the preceding index `t + k - 1` satisfies the same three conditions. -/
theorem fixedA_move (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (c c' : Fin k → ZMod n) (hr : FixedSetupRound n k c c') (hA : kind n (cfgOf c) = .A)
    (i : Fin k) (t : ℕ) (ht : (c i).val = pj n (cfgOf c) t) :
    c' i = c i ∨
      (isolated n (cfgOf c) t = true ∧
        ((isolated n (cfgOf c) (t + 1) = false ∧
            bsize n (cfgOf c) (t + 1) = fixedATargetSize n (cfgOf c) ∧
            gap n (cfgOf c) t = fixedATargetGap n (cfgOf c) ∧ c' i = c i + 1) ∨
          (isolated n (cfgOf c) (t + k - 1) = false ∧
            bsize n (cfgOf c) (t + k - 1) = fixedATargetSize n (cfgOf c) ∧
            gap n (cfgOf c) (t + k - 1) = fixedATargetGap n (cfgOf c) ∧ c' i = c i - 1))) := by
  have : NeZero n := ⟨by omega⟩
  have hkk : kk n (cfgOf c) = k := kk_cfgOf n k (by omega) c hr.free
  have hK0 : 0 < kk n (cfgOf c) := by omega
  by_cases hne : c' i = c i
  · exact Or.inl hne
  right
  have hp := fA_players hk hkn hc c c' hr hA i hne
  obtain ⟨j, hj, hx, hcase⟩ := fA_mem_playersA n _ _ _ hp
  have hjt : j % kk n (cfgOf c) = t % kk n (cfgOf c) := pj_inj n _ hK0 _ _ (hx.symm.trans ht)
  refine ⟨by rw [← isolated_congr n _ hK0 _ _ hjt]; exact hj, ?_⟩
  have hc'v : c' i = (((c' i).val : ℕ) : ZMod n) := (ZMod.natCast_zmod_val _).symm
  have hci : ((pj n (cfgOf c) j : ℕ) : ZMod n) = c i := by rw [← hx, ZMod.natCast_zmod_val]
  rcases hcase with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩
  · left
    have e1 : (j + 1) % kk n (cfgOf c) = (t + 1) % kk n (cfgOf c) := Nat.ModEq.add_right 1 hjt
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← isolated_congr n _ hK0 _ _ e1]; exact a1
    · rw [← b2_bsize_congr n _ _ _ e1]; exact a2
    · rw [← fA_gap_congr n _ _ _ hjt]; exact a3
    · rw [hc'v, a4, cast_fw, hci]; simp
  · right
    have e1 : (j + kk n (cfgOf c) - 1) % kk n (cfgOf c) = (t + k - 1) % kk n (cfgOf c) := by
      have := Nat.ModEq.add_right (k - 1) (show j ≡ t [MOD kk n (cfgOf c)] from hjt)
      rw [show j + kk n (cfgOf c) - 1 = j + (k - 1) by omega, show t + k - 1 = t + (k - 1) by omega]
      exact this
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← isolated_congr n _ hK0 _ _ e1]; exact a1
    · rw [← b2_bsize_congr n _ _ _ e1]; exact a2
    · rw [← fA_gap_congr n _ _ _ e1]; exact a3
    · rw [hc'v, a4, cast_bw n _ _ (by omega), hci]; simp

/-- In a `FixedSetupRound` from `c` to `c'` with `17 ≤ k`, `k < n`, `Nat.Coprime n k` and `kind n (cfgOf c) = .A`, every robot `i` moves by an integer offset `e` with `-1 ≤ e ∧ e ≤ 1`, so `c' i = c i + (e : ZMod n)`; moreover either `e = 0` (the robot stays) or `e ≠ 0` and `c' i` was occupied by no robot of `c` (`∀ q, c q ≠ c' i`). -/
theorem fA_disp {n k : ℕ} (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (c c' : Fin k → ZMod n) (hr : FixedSetupRound n k c c') (hA : kind n (cfgOf c) = .A)
    (i : Fin k) :
    ∃ e : ℤ, -1 ≤ e ∧ e ≤ 1 ∧ c' i = c i + (e : ZMod n) ∧ (e = 0 ∨ ∀ q, c q ≠ c' i) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨t, ht⟩ := fA_idx c i
  by_cases hne : c' i = c i
  · exact ⟨0, by norm_num, by norm_num, by simp [hne], Or.inl rfl⟩
  have he := fA_empty hk hkn hc c c' hr hA i hne
  rcases fixedA_move n k hk hkn hc c c' hr hA i t ht with h | ⟨_, ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩⟩
  · exact absurd h hne
  · exact ⟨1, by norm_num, by norm_num, by simp [h], Or.inr he⟩
  · exact ⟨-1, by norm_num, by norm_num, by simp [h, sub_eq_add_neg], Or.inr he⟩

/-- `b` is the next robot after `a`, going forward. -/
def fANext {n k : ℕ} (c : Fin k → ZMod n) (a b : Fin k) : Prop :=
  0 < (c b - c a).val ∧ ∀ l, (c l - c a).val = 0 ∨ (c b - c a).val ≤ (c l - c a).val

theorem fA_next_of_pj {n k : ℕ} [NeZero n] (c : Fin k → ZMod n) (hK2 : 2 ≤ kk n (cfgOf c))
    (a b : Fin k) (t : ℕ) (ha : (c a).val = pj n (cfgOf c) t)
    (hb : (c b).val = pj n (cfgOf c) (t + 1)) : fANext c a b := by
  have hK : 0 < kk n (cfgOf c) := by omega
  have hgap := fA_gap c hK a b t ha hb
  refine ⟨hgap ▸ gap_pos n _ hK2 t, fun l => ?_⟩
  rcases Nat.eq_zero_or_pos (c l - c a).val with h0 | h0
  · exact Or.inl h0
  right
  by_contra h1
  rw [not_le, ← hgap] at h1
  have he := between_empty n (cfgOf c) t _ h0 h1
  have hv : fw n (pj n (cfgOf c) t) (c l - c a).val = (c l).val := by
    unfold fw
    rw [← ha]
    have e : (((c a).val + (c l - c a).val : ℕ) : ZMod n) = c l := by
      push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
    rw [← ZMod.val_natCast, e]
  rw [hv, cfgOf_val] at he
  unfold ringCount at he
  rw [Finset.card_eq_zero] at he
  have hq : l ∈ (Finset.univ.filter fun m => c m = c l) := by simp
  rw [he] at hq
  simp at hq

theorem fA_pj_of_next {n k : ℕ} [NeZero n] (c : Fin k → ZMod n) (hK2 : 2 ≤ kk n (cfgOf c))
    (a b : Fin k) (t : ℕ) (ha : (c a).val = pj n (cfgOf c) t) (hN : fANext c a b) :
    (c b).val = pj n (cfgOf c) (t + 1) := by
  obtain ⟨b', hb'⟩ := fA_robot_at c (by omega) (t + 1)
  have hN' := fA_next_of_pj c hK2 a b' t ha hb'
  have h1 := hN.2 b'
  have h2 := hN'.2 b
  have heq : (c b - c a).val = (c b' - c a).val := by
    have := hN.1; have := hN'.1; omega
  have e : c b = c b' := sub_left_inj.mp (ZMod.val_injective n heq)
  rw [e, hb']

theorem fA_next_step {n k : ℕ} [NeZero n] (hn : 3 ≤ n) (c c' : Fin k → ZMod n)
    (hinj : Function.Injective c) (hinj' : Function.Injective c')
    (hd : ∀ i, ∃ e : ℤ, -1 ≤ e ∧ e ≤ 1 ∧ c' i = c i + (e : ZMod n) ∧ (e = 0 ∨ ∀ q, c q ≠ c' i))
    (a b : Fin k) (hab : a ≠ b) (hN : fANext c a b) : fANext c' a b := by
  refine ⟨?_, fun l => ?_⟩
  · apply Nat.pos_of_ne_zero
    intro h0
    rw [ZMod.val_eq_zero, sub_eq_zero] at h0
    exact hab (hinj' h0).symm
  by_cases hla : l = a
  · subst hla; left; simp
  by_cases hlb : l = b
  · subst hlb; right; exact le_rfl
  obtain ⟨ea, ea1, ea2, hea, ma⟩ := hd a
  obtain ⟨eb, eb1, eb2, heb, mb⟩ := hd b
  obtain ⟨el, el1, el2, hel, ml⟩ := hd l
  have hD := fA_val_sub c c' a b ea eb hea heb
  have hV := fA_val_sub c c' a l ea el hea hel
  have rb := fA_rep c a b
  have rl := fA_rep c a l
  have hu0 : (c l - c a).val ≠ 0 := by
    intro h; rw [ZMod.val_eq_zero, sub_eq_zero] at h; exact hla (hinj h)
  have hud : (c l - c a).val ≠ (c b - c a).val := by
    intro h; exact hlb (hinj (sub_left_inj.mp (ZMod.val_injective n h)))
  have hdu : (c b - c a).val < (c l - c a).val := by rcases hN.2 l with h | h <;> omega
  have hun : (c l - c a).val < n := ZMod.val_lt _
  have hd0 : 0 < (c b - c a).val := hN.1
  generalize (c b - c a).val = d at rb hD hu0 hud hdu hd0
  generalize (c l - c a).val = u at rl hV hu0 hud hdu hun
  generalize (c' b - c' a).val = D at hD ⊢
  generalize (c' l - c' a).val = V at hV ⊢
  have ra : c a = c a + ((0 : ℤ) : ZMod n) := by simp
  have ra' : c' a = c a + ((0 + ea : ℤ) : ZMod n) := by rw [hea]; push_cast; ring
  have rb' : c' b = c a + ((d + eb : ℤ) : ZMod n) := by rw [heb, rb]; push_cast; ring
  have rl' : c' l = c a + ((u + el : ℤ) : ZMod n) := by rw [hel, rl]; push_cast; ring
  have key : ∀ (X Y : ZMod n) (x y : ℤ), X = c a + (x : ZMod n) → Y = c a + (y : ZMod n) →
      X ≠ Y → y - x ≠ 0 ∧ y - x ≠ n ∧ y - x ≠ -n := fun X Y x y hx hy hne =>
    fA_ndvd _ _ (fun h => hne ((fA_eq_iff (c a) X Y x y hx hy).mpr h))
  have i1 := key _ _ _ _ ra' rb' (fun h => hab (hinj' h))
  have i2 := key _ _ _ _ ra' rl' (fun h => hla (hinj' h).symm)
  have i3 := key _ _ _ _ rb' rl' (fun h => hlb (hinj' h).symm)
  have Ma : ea = 0 ∨ ((((0 + ea) - d ≠ 0 ∧ (0 + ea) - d ≠ n ∧ (0 + ea) - d ≠ -n)) ∧
      ((0 + ea) - u ≠ 0 ∧ (0 + ea) - u ≠ n ∧ (0 + ea) - u ≠ -n)) :=
    ma.imp id fun h => ⟨key _ _ _ _ rb ra' (h b), key _ _ _ _ rl ra' (h l)⟩
  have Mb : eb = 0 ∨ ((((d + eb) - 0 ≠ 0 ∧ (d + eb) - 0 ≠ n ∧ (d + eb) - 0 ≠ -n)) ∧
      ((d + eb) - u ≠ 0 ∧ (d + eb) - u ≠ n ∧ (d + eb) - u ≠ -n)) :=
    mb.imp id fun h => ⟨key _ _ _ _ ra rb' (h a), key _ _ _ _ rl rb' (h l)⟩
  have Ml : el = 0 ∨ ((((u + el) - 0 ≠ 0 ∧ (u + el) - 0 ≠ n ∧ (u + el) - 0 ≠ -n)) ∧
      ((u + el) - d ≠ 0 ∧ (u + el) - d ≠ n ∧ (u + el) - d ≠ -n)) :=
    ml.imp id fun h => ⟨key _ _ _ _ ra rl' (h a), key _ _ _ _ rb rl' (h b)⟩
  rcases fA_emod n ((d : ℤ) + eb - ea) (by omega) (by omega) (by omega) with w1 | w1 | w1 <;>
  rcases fA_emod n ((u : ℤ) + el - ea) (by omega) (by omega) (by omega) with w2 | w2 | w2 <;>
  omega

theorem fixedA_transport (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (c c' : Fin k → ZMod n) (hr : FixedSetupRound n k c c') (hA : kind n (cfgOf c) = .A) :
    ∃ s, ∀ (i : Fin k) (t : ℕ), (c i).val = pj n (cfgOf c) t →
      (c' i).val = pj n (cfgOf c') (t + s) := by
  have : NeZero n := ⟨by omega⟩
  have hkk := kk_cfgOf n k (by omega) c hr.free
  have hkk' := kk_cfgOf n k (by omega) c' hr.freeNext
  have hK2 : 2 ≤ kk n (cfgOf c) := by omega
  have hK2' : 2 ≤ kk n (cfgOf c') := by omega
  have hinj := injective_of_free c hr.free
  have hinj' := injective_of_free c' hr.freeNext
  have hd := fun i => fA_disp hk hkn hc c c' hr hA i
  obtain ⟨i0, hi0⟩ := fA_robot_at c (by omega) 0
  obtain ⟨s, hs0⟩ := fA_idx c' i0
  refine ⟨s, fun i t => ?_⟩
  induction t generalizing i with
  | zero =>
    intro ht
    have : i = i0 := hinj (ZMod.val_injective n (ht.trans hi0.symm))
    subst this
    simpa using hs0
  | succ t ih =>
    intro ht
    obtain ⟨a, ha⟩ := fA_robot_at c (by omega) t
    have hN := fA_next_of_pj c hK2 a i t ha ht
    have hab : a ≠ i := by
      rintro rfl
      have := hN.1
      simp at this
    have hN' := fA_next_step (by omega) c c' hinj hinj' hd a i hab hN
    have := fA_pj_of_next c' hK2' a i (t + s) (ih a ha) hN'
    rw [show t + 1 + s = t + s + 1 by omega]
    exact this

theorem fixedA_links (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (c c' : Fin k → ZMod n) (hr : FixedSetupRound n k c c') (hA : kind n (cfgOf c) = .A)
    (s : ℕ) (hs : ∀ (i : Fin k) (t : ℕ), (c i).val = pj n (cfgOf c) t →
      (c' i).val = pj n (cfgOf c') (t + s)) :
    (∀ t, link n (cfgOf c) t = true → link n (cfgOf c') (t + s) = true) ∧
    (∀ t, link n (cfgOf c') (t + s) = true → link n (cfgOf c) t = false →
      (isolated n (cfgOf c) t = true ∧ isolated n (cfgOf c) (t + 1) = false ∧
          bsize n (cfgOf c) (t + 1) = fixedATargetSize n (cfgOf c)) ∨
        (isolated n (cfgOf c) (t + 1) = true ∧ isolated n (cfgOf c) t = false ∧
          bsize n (cfgOf c) t = fixedATargetSize n (cfgOf c))) ∧
    (∀ (i : Fin k) (t : ℕ), (c i).val = pj n (cfgOf c) t → c' i = c i + 1 →
      gap n (cfgOf c') (t + s) + 1 = gap n (cfgOf c) t) ∧
    (∀ (i : Fin k) (t : ℕ), (c i).val = pj n (cfgOf c) t → c' i = c i - 1 →
      gap n (cfgOf c') (t + k - 1 + s) + 1 = gap n (cfgOf c) (t + k - 1)) := by
  have : NeZero n := ⟨by omega⟩
  have hkk : kk n (cfgOf c) = k := kk_cfgOf n k (by omega) c hr.free
  have hkk' : kk n (cfgOf c') = k := kk_cfgOf n k (by omega) c' hr.freeNext
  have hK : 0 < kk n (cfgOf c) := by omega
  have hK' : 0 < kk n (cfgOf c') := by omega
  have hmv := fun i t ht => fixedA_move n k hk hkn hc c c' hr hA i t ht
  have hgap := fun a b t ha hb => fA_gap c hK a b t ha hb
  have hgap' : ∀ a b t, (c a).val = pj n (cfgOf c) t → (c b).val = pj n (cfgOf c) (t + 1) →
      gap n (cfgOf c') (t + s) = (c' b - c' a).val := by
    intro a b t ha hb
    refine fA_gap c' hK' a b (t + s) (hs a t ha) ?_
    rw [show t + s + 1 = t + 1 + s by omega]; exact hs b (t + 1) hb
  have hlk : ∀ t, link n (cfgOf c) (t + 1 + kk n (cfgOf c) - 1) = link n (cfgOf c) t :=
    fun t => b2_link_add _ _ _ _ (by omega)
  have hisuc : ∀ t, isolated n (cfgOf c) (t + 1 + k - 1) = isolated n (cfgOf c) t := fun t =>
    isolated_congr _ _ hK _ _ (by rw [hkk, show t + 1 + k - 1 = t + k by omega, Nat.add_mod_right])
  have hbsuc : ∀ t, bsize n (cfgOf c) (t + 1 + k - 1) = bsize n (cfgOf c) t := fun t =>
    b2_bsize_congr _ _ _ _ (by rw [hkk, show t + 1 + k - 1 = t + k by omega, Nat.add_mod_right])
  have stay : ∀ i t, (c i).val = pj n (cfgOf c) t → isolated n (cfgOf c) t = false →
      c' i = c i := by
    intro i t ht hi
    rcases hmv i t ht with h | ⟨h, _⟩
    · exact h
    · rw [hi] at h; exact absurd h (by simp)
  have e0 : ∀ i, c' i = c i → c' i = c i + ((0 : ℤ) : ZMod n) := fun i h => by simp [h]
  have e1 : ∀ i, c' i = c i + 1 → c' i = c i + ((1 : ℤ) : ZMod n) := fun i h => by simp [h]
  have em : ∀ i, c' i = c i - 1 → c' i = c i + ((-1 : ℤ) : ZMod n) := fun i h => by
    simp [h, sub_eq_add_neg]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t hl
    obtain ⟨a, ha⟩ := fA_robot_at c hK t
    obtain ⟨b, hb⟩ := fA_robot_at c hK (t + 1)
    have sa := stay a t ha (by simp [isolated, hl])
    have sb := stay b (t + 1) hb (by unfold isolated; rw [hlk t, hl]; simp)
    have h1 := hgap' a b t ha hb
    rw [sa, sb, ← hgap a b t ha hb] at h1
    simp only [link] at hl ⊢
    rw [h1, hr.sameDistance]; exact hl
  · intro t hl1 hl0
    obtain ⟨a, ha⟩ := fA_robot_at c hK t
    obtain ⟨b, hb⟩ := fA_robot_at c hK (t + 1)
    have hga := hgap a b t ha hb
    have hgb := hgap' a b t ha hb
    have hlt : (c b - c a).val < n := ZMod.val_lt _
    have hdm := dmin_le_gap n (cfgOf c) hK t
    have hd1 := one_le_dmin n (cfgOf c) (by omega) (by omega)
    simp only [link, beq_iff_eq, beq_eq_false_iff_ne, ne_eq] at hl1 hl0
    rw [hr.sameDistance] at hl1
    rcases hmv a t ha with sa | ⟨hia, ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩⟩
    · rcases hmv b (t + 1) hb with sb | ⟨hib, ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩⟩
      · exfalso
        have hv := fA_val_sub c c' a b 0 0 (e0 a sa) (e0 b sb)
        rcases fA_emod n (((c b - c a).val : ℤ) + 0 - 0) (by omega) (by omega) (by omega)
          with h | h | h <;> omega
      · exfalso
        have hv := fA_val_sub c c' a b 0 1 (e0 a sa) (e1 b b4)
        rcases fA_emod n (((c b - c a).val : ℤ) + 1 - 0) (by omega) (by omega) (by omega)
          with h | h | h <;> omega
      · right
        exact ⟨hib, by rw [← hisuc t]; exact b1, by rw [← hbsuc t]; exact b2⟩
    · left; exact ⟨hia, a1, a2⟩
    · rcases hmv b (t + 1) hb with sb | ⟨hib, ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩⟩
      · exfalso
        have hv := fA_val_sub c c' a b (-1) 0 (em a a4) (e0 b sb)
        rcases fA_emod n (((c b - c a).val : ℤ) + 0 - -1) (by omega) (by omega) (by omega)
          with h | h | h <;> omega
      · exfalso
        have hna : c' a ≠ c a := fun h => by
          have := fA_e_inj (by omega) (c a) (-1) 0 (by norm_num) (by norm_num)
            (by rw [← em a a4, ← e0 a h])
          omega
        have hcb := fA_empty hk hkn hc c c' hr hA a hna b
        have hnd := fA_ndvd _ _ (fun h => hcb ((fA_eq_iff (c a) (c b) (c' a) _ _
          (fA_rep c a b) (em a a4)).mpr h))
        have hv := fA_val_sub c c' a b (-1) 1 (em a a4) (e1 b b4)
        rcases fA_emod n (((c b - c a).val : ℤ) + 1 - -1) (by omega) (by omega) (by omega)
          with h | h | h <;> omega
      · exfalso
        rw [hisuc t, hia] at b1
        exact absurd b1 (by simp)
  · intro i t ht hi1
    rcases hmv i t ht with h0 | ⟨hia, ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩⟩
    · exfalso
      have := fA_e_inj (by omega) (c i) 1 0 (by norm_num) (by norm_num)
        (by rw [← e1 i hi1, ← e0 i h0])
      omega
    · obtain ⟨b, hb⟩ := fA_robot_at c hK (t + 1)
      have sb := stay b (t + 1) hb a1
      have hv := fA_val_sub c c' i b 1 0 (e1 i hi1) (e0 b sb)
      have hga := hgap i b t ht hb
      have hgb := hgap' i b t ht hb
      have hlt : (c b - c i).val < n := ZMod.val_lt _
      have h2 := (iso_gap n (cfgOf c) (by omega) (by omega) t hia).1
      rcases fA_emod n (((c b - c i).val : ℤ) + 0 - 1) (by omega) (by omega) (by omega)
        with h | h | h <;> omega
    · exfalso
      have := fA_e_inj (by omega) (c i) 1 (-1) (by norm_num) (by norm_num)
        (by rw [← e1 i hi1, ← em i a4])
      omega
  · intro i t ht hi1
    rcases hmv i t ht with h0 | ⟨hia, ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩⟩
    · exfalso
      have := fA_e_inj (by omega) (c i) (-1) 0 (by norm_num) (by norm_num)
        (by rw [← em i hi1, ← e0 i h0])
      omega
    · exfalso
      have := fA_e_inj (by omega) (c i) (-1) 1 (by norm_num) (by norm_num)
        (by rw [← em i hi1, ← e1 i a4])
      omega
    · obtain ⟨b, hb⟩ := fA_robot_at c hK (t + k - 1)
      have sb := stay b (t + k - 1) hb a1
      have hi' : (c i).val = pj n (cfgOf c) (t + k - 1 + 1) := by
        rw [show t + k - 1 + 1 = t + kk n (cfgOf c) by omega, b1_pj_add_kk]; exact ht
      have hga := hgap b i (t + k - 1) hb hi'
      have hgb := hgap' b i (t + k - 1) hb hi'
      have hv := fA_val_sub c c' b i 0 (-1) (e0 b sb) (em i hi1)
      have hlt : (c i - c b).val < n := ZMod.val_lt _
      have h2 := (iso_gap n (cfgOf c) (by omega) (by omega) t hia).2
      rw [hkk] at h2
      rcases fA_emod n (((c i - c b).val : ℤ) + -1 - 0) (by omega) (by omega) (by omega)
        with h | h | h <;> omega

/-! ## Candidates with no join -/

theorem fA_foldr_max_le (l : List ℕ) (B : ℕ) (h : ∀ x ∈ l, x ≤ B) : l.foldr max 0 ≤ B := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldr_cons]
    exact max_le (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

theorem fA_cand_inv (n : ℕ) (g : ℕ → ℕ) (q : ℕ × ℕ × ℕ) (hq : q ∈ fixedACandidates n g) :
    ∃ j, isolated n g j = true ∧
      ((isolated n g (j + 1) = false ∧ q.1 = bsize n g (j + 1)) ∨
        (isolated n g (j + kk n g - 1) = false ∧ q.1 = bsize n g (j + kk n g - 1))) := by
  unfold fixedACandidates at hq
  simp only [List.mem_flatMap, List.mem_filter] at hq
  obtain ⟨j, ⟨_, hiso⟩, hq⟩ := hq
  refine ⟨j, hiso, ?_⟩
  unfold nbIso at hq
  rw [List.mem_append] at hq
  rcases hq with hq | hq
  · split_ifs at hq with hc
    · left; simp only [List.mem_singleton] at hq; subst hq
      simp only [Bool.not_eq_true'] at hc; exact ⟨hc, rfl⟩
    · simp at hq
  · split_ifs at hq with hc
    · right; simp only [List.mem_singleton] at hq; subst hq
      simp only [Bool.not_eq_true'] at hc; exact ⟨hc, rfl⟩
    · simp at hq

theorem fA_cand_fwd (n : ℕ) (g : ℕ → ℕ) (hK : 0 < kk n g) (j : ℕ) (hj : isolated n g j = true)
    (h1 : isolated n g (j + 1) = false) :
    ∃ q ∈ fixedACandidates n g, q.1 = bsize n g (j + 1) ∧ q.2.1 = gap n g j := by
  have e0 : j % kk n g % kk n g = j % kk n g := Nat.mod_mod _ _
  have e1 : (j % kk n g + 1) % kk n g = (j + 1) % kk n g :=
    Nat.ModEq.add_right 1 (Nat.mod_modEq j _)
  refine ⟨(bsize n g (j % kk n g + 1), gap n g (j % kk n g), fw n (pj n g (j % kk n g)) 1), ?_,
    b2_bsize_congr n g _ _ e1, gap_mod n g j⟩
  unfold fixedACandidates
  refine List.mem_flatMap.mpr ⟨j % kk n g,
    List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.mod_lt _ hK), ?_⟩, ?_⟩
  · rw [isolated_congr n g hK _ _ e0]; exact hj
  · unfold nbIso
    rw [isolated_congr n g hK _ _ e1, h1]
    simp

theorem fA_cand_bwd (n : ℕ) (g : ℕ → ℕ) (hK : 0 < kk n g) (j : ℕ) (hj : isolated n g j = true)
    (h1 : isolated n g (j + kk n g - 1) = false) :
    ∃ q ∈ fixedACandidates n g, q.1 = bsize n g (j + kk n g - 1) ∧
      q.2.1 = gap n g (j + kk n g - 1) := by
  have e0 : j % kk n g % kk n g = j % kk n g := Nat.mod_mod _ _
  have e1 : (j % kk n g + kk n g - 1) % kk n g = (j + kk n g - 1) % kk n g := by
    have := Nat.ModEq.add_right (kk n g - 1) (Nat.mod_modEq j (kk n g))
    rw [show j % kk n g + kk n g - 1 = j % kk n g + (kk n g - 1) by omega,
      show j + kk n g - 1 = j + (kk n g - 1) by omega]
    exact this
  refine ⟨(bsize n g (j % kk n g + kk n g - 1), gap n g (j % kk n g + kk n g - 1),
    bw n (pj n g (j % kk n g)) 1), ?_, b2_bsize_congr n g _ _ e1, fA_gap_congr n g _ _ e1⟩
  unfold fixedACandidates
  refine List.mem_flatMap.mpr ⟨j % kk n g,
    List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.mod_lt _ hK), ?_⟩, ?_⟩
  · rw [isolated_congr n g hK _ _ e0]; exact hj
  · unfold nbIso
    rw [isolated_congr n g hK _ _ e1, h1]
    simp

theorem fixedA_nojoin_targets (n : ℕ) (g h : ℕ → ℕ) (hK : 2 ≤ kk n g)
    (hKh : kk n h = kk n g) (s : ℕ)
    (hl : ∀ t, link n h (t + s) = link n g t) (_hA : kind n g = .A)
    (hmove : ∃ t, (isolated n g t = true ∧ isolated n g (t + 1) = false ∧
        bsize n g (t + 1) = fixedATargetSize n g ∧ gap n g t = fixedATargetGap n g ∧
        gap n h (t + s) < gap n g t) ∨
      (isolated n g t = true ∧ isolated n g (t + kk n g - 1) = false ∧
        bsize n g (t + kk n g - 1) = fixedATargetSize n g ∧
        gap n g (t + kk n g - 1) = fixedATargetGap n g ∧
        gap n h (t + kk n g - 1 + s) < gap n g (t + kk n g - 1))) :
    kind n h = .A ∧ fixedATargetSize n h = fixedATargetSize n g ∧
      fixedATargetGap n h < fixedATargetGap n g := by
  have hK0 : 0 < kk n g := by omega
  have hK' : 0 < kk n h := by omega
  have shI : ∀ j, isolated n h (j + s) = isolated n g j := fun j =>
    (fixedA_link_shift_eq n g h hK0 hKh s hl j).2
  have shB : ∀ j, bsize n h (j + s) = bsize n g j := fun j =>
    (fixedA_link_shift_eq n g h hK0 hKh s hl j).1
  have pre : ∀ j', ∃ j, (j + s) % kk n h = j' % kk n h := by
    intro j'
    refine ⟨j' + kk n h * s - s, ?_⟩
    have h1 : s ≤ kk n h * s := Nat.le_mul_of_pos_left s hK'
    have e : j' + kk n h * s - s + s = j' + kk n h * s := by
      generalize kk n h * s = M at h1 ⊢; omega
    rw [e, Nat.add_mul_mod_self_left]
  have hS : fixedATargetSize n h = fixedATargetSize n g := by
    apply le_antisymm
    · apply fA_foldr_max_le
      intro x hx
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
      obtain ⟨j', hj', hcase⟩ := fA_cand_inv n h q hq
      obtain ⟨j, hj⟩ := pre j'
      have hiso : isolated n g j = true := by
        rw [← shI, isolated_congr n h hK' _ _ hj]; exact hj'
      apply b2_le_foldr_max
      rcases hcase with ⟨h1, e⟩ | ⟨h1, e⟩
      · have c1 : (j + 1 + s) % kk n h = (j' + 1) % kk n h := by
          rw [show j + 1 + s = j + s + 1 by omega]; exact Nat.ModEq.add_right 1 hj
        have i1 : isolated n g (j + 1) = false := by
          rw [← shI, isolated_congr n h hK' _ _ c1]; exact h1
        obtain ⟨q', hq', q1, -⟩ := fA_cand_fwd n g hK0 j hiso i1
        refine List.mem_map.mpr ⟨q', hq', ?_⟩
        show q'.1 = q.1
        rw [q1, e, ← b2_bsize_congr n h _ _ c1, shB]
      · have c1 : (j + kk n g - 1 + s) % kk n h = (j' + kk n h - 1) % kk n h := by
          have := Nat.ModEq.add_right (kk n h - 1) hj
          rw [show j + kk n g - 1 + s = j + s + (kk n h - 1) by omega,
            show j' + kk n h - 1 = j' + (kk n h - 1) by omega]
          exact this
        have i1 : isolated n g (j + kk n g - 1) = false := by
          rw [← shI, isolated_congr n h hK' _ _ c1]; exact h1
        obtain ⟨q', hq', q1, -⟩ := fA_cand_bwd n g hK0 j hiso i1
        refine List.mem_map.mpr ⟨q', hq', ?_⟩
        show q'.1 = q.1
        rw [q1, e, ← b2_bsize_congr n h _ _ c1, shB]
    · apply fA_foldr_max_le
      intro x hx
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
      obtain ⟨j, hj, hcase⟩ := fA_cand_inv n g q hq
      have hiso : isolated n h (j + s) = true := by rw [shI]; exact hj
      apply b2_le_foldr_max
      rcases hcase with ⟨h1, e⟩ | ⟨h1, e⟩
      · have i1 : isolated n h (j + s + 1) = false := by
          rw [show j + s + 1 = j + 1 + s by omega, shI]; exact h1
        obtain ⟨q', hq', q1, -⟩ := fA_cand_fwd n h hK' (j + s) hiso i1
        refine List.mem_map.mpr ⟨q', hq', ?_⟩
        show q'.1 = q.1
        rw [q1, e, show j + s + 1 = j + 1 + s by omega, shB]
      · have i1 : isolated n h (j + s + kk n h - 1) = false := by
          rw [show j + s + kk n h - 1 = j + kk n g - 1 + s by omega, shI]; exact h1
        obtain ⟨q', hq', q1, -⟩ := fA_cand_bwd n h hK' (j + s) hiso i1
        refine List.mem_map.mpr ⟨q', hq', ?_⟩
        show q'.1 = q.1
        rw [q1, e, show j + s + kk n h - 1 = j + kk n g - 1 + s by omega, shB]
  obtain ⟨t, ht⟩ := hmove
  have hit : isolated n g t = true := by rcases ht with ht | ht; exact ht.1; exact ht.1
  refine ⟨?_, hS, ?_⟩
  · have hany : (robots n h).any (isolated n h) = true :=
      List.any_eq_true.mpr ⟨(t + s) % kk n h, List.mem_range.mpr (Nat.mod_lt _ hK'), by
        rw [isolated_congr n h hK' _ _ (Nat.mod_mod _ _), shI]; exact hit⟩
    unfold kind
    simp only [hany, ↓reduceIte]
  · have hmem : ∀ q ∈ fixedACandidates n h, q.1 = fixedATargetSize n g →
        fixedATargetGap n h ≤ q.2.1 := by
      intro q hq hq1
      apply foldr_min_le
      refine List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨hq, ?_⟩, rfl⟩
      rw [hS, hq1]; simp
    rcases ht with ⟨hi, hi1, hb1, hg, hlt⟩ | ⟨hi, hi1, hb1, hg, hlt⟩
    · obtain ⟨q, hq, q1, q2⟩ := fA_cand_fwd n h hK' (t + s) (by rw [shI]; exact hi)
        (by rw [show t + s + 1 = t + 1 + s by omega, shI]; exact hi1)
      have := hmem q hq (by rw [q1, show t + s + 1 = t + 1 + s by omega, shB, hb1])
      omega
    · have e : t + s + kk n h - 1 = t + kk n g - 1 + s := by omega
      obtain ⟨q, hq, q1, q2⟩ := fA_cand_bwd n h hK' (t + s) (by rw [shI]; exact hi)
        (by rw [e, shI]; exact hi1)
      have := hmem q hq (by rw [q1, e, shB, hb1])
      rw [q2, e] at this
      omega

/-! ## Glue -/

theorem fixedA_bsize_isolated (n : ℕ) (g : ℕ → ℕ) (hK : 0 < kk n g) (t : ℕ)
    (h : isolated n g t = true) : bsize n g t = 1 := by
  unfold isolated at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨K, hKe⟩ : ∃ K, kk n g = K + 1 := ⟨kk n g - 1, by omega⟩
  unfold bsize fwdRun bwdRun
  rw [hKe, List.range_succ_eq_map]
  rw [hKe] at h
  have h2 : link n g (t + K) = false := by rw [← h.2]; congr 1
  simp [h.1, h2]

theorem fixed_setup_A (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (c c' : Fin k → ZMod n) (hr : FixedSetupRound n k c c') (hne : c' ≠ c)
    (hA : kind n (cfgOf c) = .A) :
    FixedSetupAProgress c c' := by
  have hkk : kk n (cfgOf c) = k := kk_cfgOf n k (by omega) c hr.free
  have hkk' : kk n (cfgOf c') = k := kk_cfgOf n k (by omega) c' hr.freeNext
  have hKh : kk n (cfgOf c') = kk n (cfgOf c) := by rw [hkk, hkk']
  have hK2 : 2 ≤ kk n (cfgOf c) := by omega
  obtain ⟨s, hs⟩ := fixedA_transport n k hk hkn hc c c' hr hA
  obtain ⟨hex, hrk, hsz⟩ := fixedA_rank n k hk hkn c c' hr s hs
  obtain ⟨hla, hlb, hgf, hgb⟩ := fixedA_links n k hk hkn hc c c' hr hA s hs
  refine ⟨fun i => ?_, ?_⟩
  · obtain ⟨t, ht⟩ := hrk i
    rw [(hsz i t ht).1, (hsz i t ht).2]
    exact fixedA_bsize_mono_shift n (cfgOf c) (cfgOf c') (by omega) hKh s hla t
  by_cases hJ : ∃ i, fixedBlockSize c i = 1 ∧
      max 1 (fixedATargetSize n (cfgOf c)) < fixedBlockSize c' i
  · exact Or.inl hJ
  right
  push Not at hJ
  have hl : ∀ t, link n (cfgOf c') (t + s) = link n (cfgOf c) t := by
    intro t
    cases hg0 : link n (cfgOf c) t
    · by_contra hne1
      have h1 : link n (cfgOf c') (t + s) = true := by simpa using hne1
      obtain ⟨j1, j2, j3⟩ := fixedA_join_shift n (cfgOf c) (cfgOf c') hK2 hKh s hla t hg0 h1
      rcases hlb t h1 hg0 with ⟨hi0, _, hS⟩ | ⟨hi1, _, hS⟩
      · obtain ⟨i, hi⟩ := hex t
        have e1 := fixedA_bsize_isolated n (cfgOf c) (by omega) t hi0
        have := hJ i (by rw [(hsz i t hi).1, e1])
        rw [(hsz i t hi).2, ← hS] at this
        omega
      · obtain ⟨i, hi⟩ := hex (t + 1)
        have e1 := fixedA_bsize_isolated n (cfgOf c) (by omega) (t + 1) hi1
        have := hJ i (by rw [(hsz i (t + 1) hi).1, e1])
        rw [(hsz i (t + 1) hi).2, j3, ← hS] at this
        omega
    · exact hla t hg0
  have hmove : ∃ t, (isolated n (cfgOf c) t = true ∧ isolated n (cfgOf c) (t + 1) = false ∧
        bsize n (cfgOf c) (t + 1) = fixedATargetSize n (cfgOf c) ∧ gap n (cfgOf c) t = fixedATargetGap n (cfgOf c) ∧
        gap n (cfgOf c') (t + s) < gap n (cfgOf c) t) ∨
      (isolated n (cfgOf c) t = true ∧ isolated n (cfgOf c) (t + kk n (cfgOf c) - 1) = false ∧
        bsize n (cfgOf c) (t + kk n (cfgOf c) - 1) = fixedATargetSize n (cfgOf c) ∧
        gap n (cfgOf c) (t + kk n (cfgOf c) - 1) = fixedATargetGap n (cfgOf c) ∧
        gap n (cfgOf c') (t + kk n (cfgOf c) - 1 + s) < gap n (cfgOf c) (t + kk n (cfgOf c) - 1)) := by
    obtain ⟨i, hi⟩ : ∃ i, c' i ≠ c i := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    obtain ⟨t, ht⟩ := hrk i
    rcases fixedA_move n k hk hkn hc c c' hr hA i t ht with h0 | ⟨hiso, ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩⟩
    · exact absurd h0 hi
    · have := hgf i t ht a4
      exact ⟨t, Or.inl ⟨hiso, a1, a2, a3, by omega⟩⟩
    · have := hgb i t ht a4
      rw [hkk]
      exact ⟨t, Or.inr ⟨hiso, a1, a2, a3, by omega⟩⟩
  obtain ⟨r1, r2, r3⟩ := fixedA_nojoin_targets n (cfgOf c) (cfgOf c') hK2 hKh s hl hA hmove
  refine ⟨fun i => ?_, r1, r2, r3⟩
  obtain ⟨t, ht⟩ := hrk i
  rw [(hsz i t ht).1, (hsz i t ht).2]
  exact (fixedA_link_shift_eq n (cfgOf c) (cfgOf c') (by omega) hKh s hl t).1

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams
