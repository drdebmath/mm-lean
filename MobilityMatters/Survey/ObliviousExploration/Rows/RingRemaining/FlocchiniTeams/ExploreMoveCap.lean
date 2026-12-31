module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.Rules
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.ExploreRound

@[expose] public section

/-!
# A towers-completed configuration has at most two robots per node

Subtask of hub task 2495 (FlocchiniTeams/ExploreMove.lean, `ex_moveOf`, [Flocchini2013Ring] Thm 3.3,
Section 3.4 pp.17-18). See the brief.

Proof ([Flocchini2013Ring] pp.15-18: Tower-Creation makes towers of two robots, the walkers are
border robots that walk into the empty segments).  Let `A = applyMoves D done`, the
towers-completed configuration before the walkers move.  `A` holds at most two robots per node
(`tc_partial_geometry`, read with `TCFrom n A D done`).  By `er_apply`,
`g x = A x + #{walkers standing on x} - #{walkers starting on x}`.
* If no walker that made a step stands on `x`, every walker standing on `x` starts there, so
  `g x ≤ A x ≤ 2`.
* Otherwise `x` lies strictly inside the gap after a block end (`xs_spec`), a node empty in `D`
  where no Tower-Creation move ends, so `A x = 0`.  Every walker standing on `x` has made a step;
  two of them in the same direction stand in the same gap (`xs_unique`) and start on the same
  node, hence are the same walker (the walkers start on distinct nodes, `cap_nodup`, the argument
  of `ex_starts_le`).  So at most two walkers (one per direction) stand on `x`: `g x ≤ 2`.

The hypothesis `hsum` on `g` is not used (it follows from `hDsum`).

| Item | Lean | Status | `#print axioms` |
|---|---|---|---|
| every EXFrom reading (origin of k robots) has at most two robots per node | `ex_cap` | PROVED | propext, Classical.choice, Quot.sound |
| the walkers start on distinct nodes | `cap_nodup` | PROVED | propext, Classical.choice, Quot.sound |
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

open MobilityMatters.Assemble.GraphRobots

/-- The walkers of a no-towers-final origin of `k` robots start on distinct nodes (the argument of
`ex_starts_le`, without a robot placement). -/
theorem cap_nodup (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (D : ℕ → ℕ) (done : List (ℕ × ℕ)) (hD : IsFinal n D)
    (hsum : (∑ z ∈ Finset.range n, D z) = k) :
    ((walkers n D done).map Prod.fst).Nodup := by
  obtain ⟨hKk, hd, hl1, hl2, hbig, hone⟩ := final_blocks n k hk hkn hc D hsum hD
  have hK : 2 ≤ kk n D := by omega
  have hK0 : 0 < kk n D := by omega
  obtain ⟨m0, hm0⟩ := fb_exists_false n D hK (by omega) hd
  have hb9 : ∀ f ∈ firsts n D, 9 ≤ bsize n D f := fun f hf => by have := hbig f hf; omega
  have hlen : ∀ f, (blockNodes n D f).length = bsize n D f := fun f => by simp [blockNodes]
  have hdist : ∀ f ∈ firsts n D, ∀ f' ∈ firsts n D, ∀ a b, a < bsize n D f →
      b < bsize n D f' → (f ≠ f' ∨ a ≠ b) → pj n D (f + a) ≠ pj n D (f' + b) := by
    intro f hf f' hf' a b ha hb hne he
    obtain ⟨h1, h2⟩ := txc_off_eq n D hK m0 hm0 f f' a b hf hf' ha hb (txc_pj_mod n D hK0 _ _ he)
    rcases hne with h | h
    · exact h h1
    · exact h h2
  by_cases ho : kk n D % 2 = 1
  · have h1 := es_walkers_odd_length n D done ho
    match h : walkers n D done, h1 with
    | [w], _ => simp
  · have hpw : (firsts n D).Nodup := by
      unfold firsts robots; exact List.nodup_range.filter _
    rcases (show (firsts n D).length = 1 ∨ (firsts n D).length = 2 by omega) with h1 | h2
    · obtain ⟨f, hl⟩ : ∃ f, firsts n D = [f] := by
        match h : firsts n D, h1 with
        | [f], _ => exact ⟨f, rfl⟩
      have hf : f ∈ firsts n D := by rw [hl]; simp
      have hf9 := hb9 f hf
      have e : (walkers n D done).map Prod.fst =
          [(blockNodes n D f).getD ((blockNodes n D f).length - 1) 0,
            (blockNodes n D f).getD 0 0] := by
        unfold walkers
        simp only [ho, ↓reduceIte, hl]
        simp [List.range_succ]
      rw [e, hlen, exc_block_getD n D f (bsize n D f - 1) (by omega),
        exc_block_getD n D f 0 (by omega)]
      simpa using hdist f hf f hf _ 0 (by omega) (by omega) (Or.inr (by omega))
    · obtain ⟨f1, f2, hl⟩ : ∃ f1 f2, firsts n D = [f1, f2] := by
        match h : firsts n D, h2 with
        | [f1, f2], _ => exact ⟨f1, f2, rfl⟩
      have hf1 : f1 ∈ firsts n D := by rw [hl]; simp
      have hf2 : f2 ∈ firsts n D := by rw [hl]; simp
      have h12 : f1 ≠ f2 := by have := hpw; rw [hl] at this; simpa using this
      have q1 := hb9 f1 hf1
      have q2 := hb9 f2 hf2
      have e : (walkers n D done).map Prod.fst =
          [(blockNodes n D f1).getD ((blockNodes n D f1).length - 1) 0,
            (blockNodes n D f2).getD 0 0,
            (blockNodes n D f2).getD ((blockNodes n D f2).length - 1) 0,
            (blockNodes n D f1).getD 0 0] := by
        unfold walkers
        simp only [ho, ↓reduceIte, hl]
        simp [List.range_succ]
      rw [e, hlen, hlen, exc_block_getD n D f1 (bsize n D f1 - 1) (by omega),
        exc_block_getD n D f1 0 (by omega),
        exc_block_getD n D f2 (bsize n D f2 - 1) (by omega), exc_block_getD n D f2 0 (by omega)]
      have x12 := hdist f1 hf1 f2 hf2 (bsize n D f1 - 1) 0 (by omega) (by omega) (Or.inl h12)
      have x13 := hdist f1 hf1 f2 hf2 (bsize n D f1 - 1) (bsize n D f2 - 1) (by omega)
        (by omega) (Or.inl h12)
      have x14 := hdist f1 hf1 f1 hf1 (bsize n D f1 - 1) 0 (by omega) (by omega)
        (Or.inr (by omega))
      have x23 := hdist f2 hf2 f2 hf2 0 (bsize n D f2 - 1) (by omega) (by omega)
        (Or.inr (by omega))
      have x24 := hdist f2 hf2 f1 hf1 0 0 (by omega) (by omega) (Or.inl h12.symm)
      have x34 := hdist f2 hf2 f1 hf1 (bsize n D f2 - 1) 0 (by omega) (by omega)
        (Or.inl h12.symm)
      simp only [Nat.add_zero] at x12 x14 x23 x24 x34
      simp [List.nodup_cons, x12, x13, x14, x23, x24, x34]

/-- At most two robots per node in an `EXFrom` reading. Hypotheses: `17 ≤ k < n`, `n` and `k` coprime, `g` places `k` robots on the ring (`hsum`, not used in the proof), `D` is a final configuration (`IsFinal`) of `k` robots (`hDsum`), and `EXFrom n g D done steps` says `g` is obtained from `applyMoves D done` (the Tower-Creation moves already done) by letting each walker take its recorded number of steps. Conclusion: `g x ≤ 2` for every node `x < n`. Proof: if no walker that moved stands on `x`, then `g x ≤ applyMoves D done x ≤ 2`; otherwise `x` lies strictly inside a gap of `D`, so `applyMoves D done x = 0`, and the walkers on `x` have distinct starts (`cap_nodup`) and, per direction, share a gap (`xs_unique`), hence at most one per direction stands there. -/
theorem ex_cap (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (g : ℕ → ℕ) (hsum : ∑ z ∈ Finset.range n, g z = k)
    (D : ℕ → ℕ) (done : List (ℕ × ℕ)) (steps : List ℕ) (hex : EXFrom n g D done steps)
    (hDsum : (∑ z ∈ Finset.range n, D z) = k) :
    ∀ x < n, g x ≤ 2 := by
  intro x hxn
  have hn : 0 < n := by omega
  obtain ⟨hD, hsel, -, hlen, hle, hsame⟩ := hex
  obtain ⟨hKk, hd, hl1, hl2, hbig, hone⟩ := final_blocks n k hk hkn hc D hDsum hD
  have hK : 2 ≤ kk n D := by omega
  have hK0 : 0 < kk n D := by omega
  have hspec := xs_spec n k hk hkn hc D done hD hDsum
  have hA2 : applyMoves D done x ≤ 2 :=
    (tc_partial_geometry n k hk hkn hc _ D done hDsum ⟨hD, hsel, fun _ _ => rfl⟩).2.2 x hxn
  -- `applyMoves D done` vanishes where `D` does: Tower-Creation targets are robots of `D`
  have hA0 : ∀ y, D y = 0 → applyMoves D done y = 0 := by
    intro y hy
    have hnil : (done.filter fun q => q.2 == y) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro q hq hqy
      have h1 := (tg_adj n k hk hkn hc D hDsum hD q (hsel.1.subset hq)).2.2.2
      have e : q.2 = y := by simpa using hqy
      rw [e, hy] at h1
      omega
    rw [xs_am, hnil, hy]
    simp
  have hnd := cap_nodup n k hk hkn hc D done hD hDsum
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
        ((((walkers n D done).getD i (0, 0, true)).2.2 = true ∧
            ((walkers n D done).getD i (0, 0, true)).1 = pj n D m) ∨
          (((walkers n D done).getD i (0, 0, true)).2.2 = false ∧
            ((walkers n D done).getD i (0, 0, true)).1 = pj n D (m + 1))) := by
    intro i hi s hs1 hsl
    obtain ⟨m, hm, hdir, hl1', -⟩ := hspec i hi
    have hg2 := fb_gap_two n D hK hd m hm
    have hgl := exc_gap_le n D hK m
    rcases hdir with ⟨hdt, hst⟩ | ⟨hdf, hst⟩
    · refine ⟨m, s, hm, by omega, by omega, ?_, Or.inl ⟨hdt, hst⟩⟩
      simp only [stepFrom, hdt, hst, ↓reduceIte]
    · refine ⟨m, gap n D m - s, hm, by omega, by omega, ?_, Or.inr ⟨hdf, hst⟩⟩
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
        ((walkers n D done).getD i (0, 0, true)).2.2 =
          ((walkers n D done).getD i (0, 0, true)).1 := by
    intro i hi
    have h := (hstD i hi).2
    unfold stepFrom fw bw
    split_ifs
    · rw [Nat.add_zero, Nat.mod_eq_of_lt h]
    · rw [Nat.zero_mod, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt h]
  -- two walkers that made a step, stand on one node and go the same way are the same walker
  have hsamedir : ∀ i i', i < (walkers n D done).length → i' < (walkers n D done).length →
      1 ≤ steps.getD i 0 → 1 ≤ steps.getD i' 0 →
      erCur n (walkers n D done) steps i = erCur n (walkers n D done) steps i' →
      ((walkers n D done).getD i (0, 0, true)).2.2 =
        ((walkers n D done).getD i' (0, 0, true)).2.2 → i = i' := by
    intro i i' hi hi' h1 h1' he hdd
    obtain ⟨m, t, -, -, htg, hx, hd1⟩ := hposn i hi _ h1 (hle i)
    obtain ⟨m', t', -, -, htg', hx', hd1'⟩ := hposn i' hi' _ h1' (hle i')
    unfold erCur at he
    rw [hx, hx'] at he
    obtain ⟨-, hmm⟩ := xs_unique n D hK m m' t t' htg htg' he
    have hP : pj n D m = pj n D m' := exc_pj_congr n D _ _ hmm
    have hP1 : pj n D (m + 1) = pj n D (m' + 1) :=
      exc_pj_congr n D _ _ (by rw [Nat.add_mod, hmm, ← Nat.add_mod])
    rcases hd1 with ⟨hdi, hsi⟩ | ⟨hdi, hsi⟩ <;>
      rcases hd1' with ⟨hdj, hsj⟩ | ⟨hdj, hsj⟩
    · exact hinj i i' hi hi' (by rw [hsi, hsj, hP])
    · rw [hdi, hdj] at hdd; exact absurd hdd (by decide)
    · rw [hdi, hdj] at hdd; exact absurd hdd (by decide)
    · exact hinj i i' hi hi' (by rw [hsi, hsj, hP1])
  rw [hsame x hxn, er_apply n _ _ _ hlen x]
  by_cases hcase : ∃ j < (walkers n D done).length, 1 ≤ steps.getD j 0 ∧
      erCur n (walkers n D done) steps j = x
  · obtain ⟨j, hj, hj1, hjx⟩ := hcase
    have hD0 : D x = 0 := by
      rw [← hjx]; exact hint j hj _ hj1 (hle j)
    rw [hA0 x hD0]
    have hS : ((Finset.range (walkers n D done).length).filter
        fun j => erCur n (walkers n D done) steps j = x).card ≤ 2 := by
      have hcard := Finset.card_le_card_of_injOn
        (s := (Finset.range (walkers n D done).length).filter
          fun j => erCur n (walkers n D done) steps j = x)
        (t := (Finset.univ : Finset Bool))
        (fun i => ((walkers n D done).getD i (0, 0, true)).2.2)
        (by intro a _; exact Finset.mem_univ _)
        (by
          intro i hi i' hi' hdd
          obtain ⟨hi, hix⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hi)
          obtain ⟨hi', hix'⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hi')
          rw [Finset.mem_range] at hi hi'
          have hpos : ∀ i, i < (walkers n D done).length →
              erCur n (walkers n D done) steps i = x → 1 ≤ steps.getD i 0 := by
            intro i hi hix
            by_contra h0
            have h0' : steps.getD i 0 = 0 := by omega
            have := (hstD i hi).1
            unfold erCur at hix
            rw [h0', hstep0 i hi] at hix
            rw [hix, hD0] at this
            omega
          exact hsamedir i i' hi hi' (hpos i hi hix) (hpos i' hi' hix') (hix.trans hix'.symm) hdd)
      simpa using hcard
    omega
  · push Not at hcase
    have hST : ((Finset.range (walkers n D done).length).filter
          fun j => erCur n (walkers n D done) steps j = x) ⊆
        ((Finset.range (walkers n D done).length).filter
          fun j => ((walkers n D done).getD j (0, 0, true)).1 = x) := by
      intro i hi
      obtain ⟨hi, hix⟩ := Finset.mem_filter.1 hi
      have hir := Finset.mem_range.1 hi
      refine Finset.mem_filter.2 ⟨hi, ?_⟩
      have h0 : steps.getD i 0 = 0 := by
        by_contra h0
        exact hcase i hir (by omega) hix
      unfold erCur at hix
      rw [h0, hstep0 i hir] at hix
      exact hix
    have := Finset.card_le_card hST
    omega

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams
