module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.Rules
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpOcc
public import MobilityMatters.Survey.ObliviousExploration.Shared.DupExcSumFilter

@[expose] public section

/-!
# Exploration: the walker paths cover every node empty in D

Subtask of hub task 2398 (FlocchiniTeams/Explore.lean, [Flocchini2013Ring] Thm 3.3, Section 3.4
pp.17-18).  Every node that is empty in the no-towers-final configuration `D` lies on the path of
some walker of the Exploration phase.

Proof.  `D` has `k ≥ 17` robots (`exc_sum`: the Tower-Creation moves keep the number of robots) and
interdistance at most `1` (type D).  An empty node `x` lies strictly inside the gap after some robot
`m` (`exc_locate`), and that gap is longer than the interdistance, so robot `m` ends its block and
robot `m + 1` starts the next one.
* odd `k`: the walker starts at an end of the first block of `D`; the block covers the nodes from its
  first to its last robot (`exc_run_pos`), and the walker path covers every other node;
* even `k`: the firsts of the blocks are the occupied nodes of an indicator on `0, …, k - 1`
  (`exc_ind`), so the first before `(m + 1) mod k` starts the block ending at `m`; its pair of
  walkers walk `⌊G / 2⌋` steps from both ends of the gap of length `G ≤ n - 3` (`exc_gap_le`), which
  covers it.

| Item | Lean | Status |
|---|---|---|
| every node empty in the no-towers-final D lies on the path of some walker | `ex_cover` | PROVED |

`#print axioms ex_cover`: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

open MobilityMatters.Assemble.GraphRobots

/-! ### Arithmetic -/

/-- For `a < 2 * n`, reducing `a` modulo `n` either leaves `a` unchanged, when `a < n`,
or subtracts one copy of `n`, when `n ≤ a`. -/
theorem exc_mod2 (a n : ℕ) (h : a < 2 * n) :
    (a < n ∧ a % n = a) ∨ (n ≤ a ∧ a % n = a - n) := by
  rcases Nat.lt_or_ge a n with h1 | h1
  · exact Or.inl ⟨h1, Nat.mod_eq_of_lt h1⟩
  · refine Or.inr ⟨h1, ?_⟩
    rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]

/-- For `a < 3 * n`, reducing `a` modulo `n` either leaves `a` unchanged, when `a < n`,
subtracts one copy of `n`, when `n ≤ a < 2 * n`, or subtracts two copies of `n`, when
`2 * n ≤ a`. -/
theorem exc_mod3 (a n : ℕ) (h : a < 3 * n) :
    (a < n ∧ a % n = a) ∨ (n ≤ a ∧ a < 2 * n ∧ a % n = a - n) ∨
      (2 * n ≤ a ∧ a % n = a - 2 * n) := by
  rcases Nat.lt_or_ge a n with h1 | h1
  · exact Or.inl ⟨h1, Nat.mod_eq_of_lt h1⟩
  · rcases Nat.lt_or_ge a (2 * n) with h2 | h2
    · refine Or.inr (Or.inl ⟨h1, h2, ?_⟩)
      rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]
    · refine Or.inr (Or.inr ⟨h2, ?_⟩)
      rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega

/-- At an index `i` inside `l`, the defaulted lookup `l.getD i d` agrees with the indexed
entry `l[i]`; the default `d` is not used. -/
theorem exc_getD {α : Type*} (l : List α) (d : α) (i : ℕ) (h : i < l.length) :
    l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

/-! ### Lists -/

/-- If `p` is `true` at the `r` positions `s, s + 1, …, s + r - 1` and `false` at `s + r`,
then `takeWhile p` on the window `List.range' s N` (with `r < N`) stops after exactly those
`r` entries, so the truncated list has length `r`. -/
theorem exc_tw (p : ℕ → Bool) (r : ℕ) : ∀ (s N : ℕ), r < N → (∀ t < r, p (s + t) = true) →
    p (s + r) = false → ((List.range' s N).takeWhile p).length = r := by
  induction r with
  | zero =>
    intro s N hN _ h
    obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    have h' : ¬ p s = true := by simpa using h
    rw [List.range'_succ, List.takeWhile_cons_of_neg h']
    rfl
  | succ r ih =>
    intro s N hN h h'
    obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    have h0 : p s = true := by simpa using h 0 (by omega)
    rw [List.range'_succ, List.takeWhile_cons_of_pos h0, List.length_cons,
      ih (s + 1) N (by omega) (fun t ht => by
        have := h (t + 1) (by omega); rwa [show s + (t + 1) = s + 1 + t by omega] at this)
        (by rwa [show s + 1 + r = s + (r + 1) by omega])]

/-- Specialisation of `exc_tw` to the window starting at `0`: if `p` is `true` on
`0, …, r - 1` and `false` at `r`, with `r < N`, then
`((List.range N).takeWhile p).length = r`. -/
theorem exc_tw_range_eq (p : ℕ → Bool) (N r : ℕ) (hr : r < N) (h : ∀ t < r, p t = true)
    (h' : p r = false) : ((List.range N).takeWhile p).length = r := by
  rw [List.range_eq_range']
  exact exc_tw p r 0 N hr (by simpa using h) (by simpa using h')

/-- If some index below `N` makes `p` false, let `r` be the first such index: then `r < N`,
`((List.range N).takeWhile p).length = r`, `p` is `true` below `r`, and `p r = false`. -/
theorem exc_tw_range (p : ℕ → Bool) (N : ℕ) (h : ∃ t < N, p t = false) :
    ∃ r < N, ((List.range N).takeWhile p).length = r ∧ (∀ t < r, p t = true) ∧ p r = false := by
  classical
  have hex : ∃ t, t < N ∧ p t = false := h
  obtain ⟨hr1, hr2⟩ := Nat.find_spec hex
  have hmin : ∀ t < Nat.find hex, p t = true := by
    intro t ht
    have := Nat.find_min hex ht
    cases hpt : p t
    · exact absurd ⟨by omega, hpt⟩ this
    · rfl
  exact ⟨_, hr1, exc_tw_range_eq p N _ hr1 hmin hr2, hmin, hr2⟩

/-- The interleaving of the two lists `[a i, b i]` for `i` in `List.range N` has length
`2 * N`, two entries per index. -/
theorem exc_fm_len {α : Type*} (a b : ℕ → α) (N : ℕ) :
    ((List.range N).flatMap fun i => [a i, b i]).length = 2 * N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp; omega

/-- In the interleaving `((List.range N).flatMap fun i => [a i, b i])`, the entry at the even
index `2 * i` (for `i < N`) is `a i`, and the entry at the odd index `2 * i + 1` is `b i`;
the default `d` is not used. -/
theorem exc_fm_get {α : Type*} (a b : ℕ → α) (d : α) : ∀ N i, i < N →
    ((List.range N).flatMap fun i => [a i, b i]).getD (2 * i) d = a i ∧
    ((List.range N).flatMap fun i => [a i, b i]).getD (2 * i + 1) d = b i := by
  intro N
  induction N with
  | zero => intro i hi; omega
  | succ N ih =>
    intro i hi
    have hlen := exc_fm_len a b N
    rw [List.range_succ, List.flatMap_append]
    simp only [List.getD_eq_getElem?_getD]
    rcases Nat.lt_or_ge i N with h | h
    · rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
      have := ih i h
      simp only [List.getD_eq_getElem?_getD] at this
      exact this
    · have : i = N := by omega
      subst this
      rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), hlen]
      simp

/-! ### Occupied nodes, gaps and links -/

/-- The number `kk n g` of occupied nodes of `g` on the ring of `n` nodes is at most `n`,
since `occ n g` is a filtered sublist of `List.range n`. -/
theorem exc_kk_le (n : ℕ) (g : ℕ → ℕ) : kk n g ≤ n := by
  unfold kk occ
  exact (List.length_filter_le _ _).trans (by simp)

/-- Walking forward from `pj n g j` by the gap `gap n g j` lands on the next occupied node
`pj n g (j + 1)`, provided there is at least one occupied node (`0 < kk n g`). -/
theorem exc_fw_gap (n : ℕ) (g : ℕ → ℕ) (hk : 0 < kk n g) (j : ℕ) :
    fw n (pj n g j) (gap n g j) = pj n g (j + 1) := by
  have h1 := (pj_occupied n g hk j).1
  have h2 := (pj_occupied n g hk (j + 1)).1
  unfold fw gap
  have e1 := exc_mod2 (pj n g (j + 1) + n - pj n g j) n (by omega)
  have b1 := Nat.mod_lt (pj n g (j + 1) + n - pj n g j) (show 0 < n by omega)
  have e2 := exc_mod2 (pj n g j + (pj n g (j + 1) + n - pj n g j) % n) n (by omega)
  omega

/-- If there are at least two occupied nodes (`2 ≤ kk n g`), the interdistance satisfies
`dmin n g ≤ 1`, and `link n g j = true` (i.e. `gap n g j = dmin n g`), then the gap after
`pj n g j` is `1`: consecutive occupied nodes. -/
theorem exc_link_gap (n : ℕ) (g : ℕ → ℕ) (hK : 2 ≤ kk n g) (hd : dmin n g ≤ 1) (j : ℕ)
    (h : link n g j = true) : gap n g j = 1 := by
  have := gap_pos n g hK j
  unfold link at h
  have : gap n g j = dmin n g := by simpa using h
  omega

/-- If `dmin n g ≤ 1` and the gap after `pj n g j` has length at least `2`, then that gap
exceeds the interdistance, so `link n g j = false`. -/
theorem exc_link_false_of (n : ℕ) (g : ℕ → ℕ) (hd : dmin n g ≤ 1) (j : ℕ)
    (h : 2 ≤ gap n g j) : link n g j = false := by
  unfold link
  simp only [beq_eq_false_iff_ne, ne_eq]
  omega

theorem exc_occ_spread (n : ℕ) (g : ℕ → ℕ) (i : ℕ) : ∀ j (hij : i ≤ j)
    (hj : j < (occ n g).length), (occ n g)[i]'(by omega) + (j - i) ≤ (occ n g)[j] := by
  intro j
  induction j with
  | zero => intro hij hj; have : i = 0 := by omega
            subst this; simp
  | succ j ih =>
    intro hij hj
    rcases Nat.eq_or_lt_of_le hij with h | h
    · subst h; simp
    · have := ih (by omega) (by omega)
      have h2 := List.pairwise_iff_getElem.mp (occ_pairwise n g) j (j + 1) (by omega) hj (by omega)
      omega

/-- A gap is at most `n + 1 - kk`. -/
theorem exc_gap_le (n : ℕ) (g : ℕ → ℕ) (hK : 2 ≤ kk n g) (j : ℕ) :
    gap n g j + kk n g ≤ n + 1 := by
  have hK0 : 0 < kk n g := by omega
  have hlen : kk n g = (occ n g).length := rfl
  have hpo := pj_occupied n g hK0 j
  have hpo' := pj_occupied n g hK0 (j + 1)
  have hlast : (occ n g)[(occ n g).length - 1]'(by omega) < n :=
    ((mem_occ n g _).mp (List.getElem_mem _)).1
  unfold gap
  rw [sub_mod_eq n _ _ hpo.1 hpo'.1]
  rcases succ_mod_cases (kk n g) j hK0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have ea : pj n g j = (occ n g)[j % kk n g]'(by omega) := pj_eq n g hK0 j
    have eb : pj n g (j + 1) = (occ n g)[j % kk n g + 1]'(by omega) := by
      rw [pj_eq n g hK0 (j + 1)]; simp only [h2]
    have s1 := exc_occ_spread n g 0 (j % kk n g) (by omega) (by omega)
    have s2 := exc_occ_spread n g (j % kk n g + 1) ((occ n g).length - 1) (by omega) (by omega)
    have hab := List.pairwise_iff_getElem.mp (occ_pairwise n g) (j % kk n g) (j % kk n g + 1)
      (by omega) (by omega) (by omega)
    have h0 : 0 ≤ (occ n g)[0]'(by omega) := Nat.zero_le _
    split_ifs <;> omega
  · have ea : pj n g j = (occ n g)[(occ n g).length - 1]'(by omega) := by
      rw [pj_eq n g hK0 j]; congr 1; omega
    have eb : pj n g (j + 1) = (occ n g)[0]'(by omega) := by
      rw [pj_eq n g hK0 (j + 1)]; simp only [h2]
    have s1 := exc_occ_spread n g 0 ((occ n g).length - 1) (by omega) (by omega)
    split_ifs <;> omega

/-- Every empty node lies strictly inside the gap after some robot. -/
theorem exc_locate (n : ℕ) (g : ℕ → ℕ) (hK : 2 ≤ kk n g) (x : ℕ) (hx : x < n) (h0 : g x = 0) :
    ∃ m < kk n g, ∃ s, 0 < s ∧ s < gap n g m ∧ fw n (pj n g m) s = x := by
  classical
  have hK0 : 0 < kk n g := by omega
  have hp0 := pj_occupied n g hK0 0
  have hn : 0 < n := by omega
  have hex : ∃ s, 0 < s ∧ s < n ∧ 0 < g (bw n x s) := by
    have hne : x ≠ pj n g 0 := by intro e; rw [e] at h0; omega
    have h1 := exc_mod2 (x + n - pj n g 0) n (by omega)
    refine ⟨(x + n - pj n g 0) % n, by omega, Nat.mod_lt _ hn, ?_⟩
    have e : bw n x ((x + n - pj n g 0) % n) = pj n g 0 := by
      unfold bw
      rw [Nat.mod_mod]
      have h2 := exc_mod2 (x + n - (x + n - pj n g 0) % n) n (by omega)
      omega
    rw [e]; exact hp0.2
  obtain ⟨s, ⟨hs0, hsn, hsg⟩, hmin⟩ : ∃ s, (0 < s ∧ s < n ∧ 0 < g (bw n x s)) ∧
      ∀ t < s, ¬ (0 < t ∧ t < n ∧ 0 < g (bw n x t)) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun t ht => Nat.find_min hex ht⟩
  have hsmod : s % n = s := Nat.mod_eq_of_lt hsn
  have hb1 := exc_mod2 (x + n - s % n) n (by omega)
  have hy : bw n x s ∈ occ n g := (mem_occ n g _).mpr ⟨Nat.mod_lt _ hn, hsg⟩
  obtain ⟨m, hm, hmeq⟩ := List.mem_iff_getElem.mp hy
  have hmm : m % kk n g = m := Nat.mod_eq_of_lt hm
  have hpm : pj n g m = bw n x s := by
    rw [pj_eq n g hK0 m]; simp only [hmm]; exact hmeq
  refine ⟨m, hm, s, hs0, ?_, ?_⟩
  · by_contra hge
    have hge' : gap n g m ≤ s := by omega
    have hg1 := gap_pos n g hK m
    have hfw := exc_fw_gap n g hK0 m
    have hocc := pj_occupied n g hK0 (m + 1)
    rw [hpm] at hfw
    have e : fw n (bw n x s) (gap n g m) = bw n x (s - gap n g m) := by
      unfold fw bw
      have hsm : (s - gap n g m) % n = s - gap n g m := Nat.mod_eq_of_lt (by omega)
      have b0 := Nat.mod_lt (x + n - s % n) hn
      have e2 := exc_mod2 ((x + n - s % n) % n + gap n g m) n (by omega)
      have e3 := exc_mod2 (x + n - (s - gap n g m) % n) n (by omega)
      omega
    rcases Nat.eq_or_lt_of_le hge' with heq | hlt
    · have e0 : bw n x (s - gap n g m) = x := by
        rw [← heq, Nat.sub_self]; unfold bw
        rw [Nat.zero_mod, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
      rw [e, e0] at hfw
      rw [hfw] at h0; omega
    · exact hmin (s - gap n g m) (by omega) ⟨by omega, by omega, by rw [← e, hfw]; exact hocc.2⟩
  · rw [hpm]; unfold fw bw
    have b0 := Nat.mod_lt (x + n - s % n) hn
    have e2 := exc_mod2 ((x + n - s % n) % n + s) n (by omega)
    omega

/-! ### Firsts of blocks -/

theorem exc_wit_bwd (n : ℕ) (g : ℕ → ℕ) (j m : ℕ) (hj : j < kk n g) (hm : link n g m = false) :
    ∃ t < kk n g, (fun t => link n g (j + kk n g - 1 - t)) t = false := by
  have hK : 0 < kk n g := by omega
  have hM := Nat.mod_lt m hK
  refine ⟨(j + kk n g - 1 - m % kk n g) % kk n g, Nat.mod_lt _ hK, ?_⟩
  show link n g _ = false
  rw [← hm]
  apply exc_link_congr
  have h1 := exc_mod2 (j + kk n g - 1 - m % kk n g) (kk n g) (by omega)
  have h2 := exc_mod2 (j + kk n g - 1 - (j + kk n g - 1 - m % kk n g) % kk n g) (kk n g)
    (by omega)
  omega

theorem exc_wit_fwd (n : ℕ) (g : ℕ → ℕ) (f m : ℕ) (hf : f < kk n g) (hm : link n g m = false) :
    ∃ t < kk n g, (fun t => link n g (f + t)) t = false := by
  have hK : 0 < kk n g := by omega
  have hM := Nat.mod_lt m hK
  refine ⟨(m % kk n g + kk n g - f) % kk n g, Nat.mod_lt _ hK, ?_⟩
  show link n g _ = false
  rw [← hm]
  apply exc_link_congr
  have h1 := exc_mod2 (m % kk n g + kk n g - f) (kk n g) (by omega)
  have b1 := Nat.mod_lt (m % kk n g + kk n g - f) hK
  have h2 := exc_mod2 (f + (m % kk n g + kk n g - f) % kk n g) (kk n g) (by omega)
  omega

theorem exc_bwd_zero (n : ℕ) (g : ℕ → ℕ) (j : ℕ) (hK : 0 < kk n g)
    (h : link n g (j + kk n g - 1) = false) : bwdRun n g j = 0 := by
  unfold bwdRun
  exact exc_tw_range_eq _ _ 0 hK (fun t ht => absurd ht (by omega)) (by simpa using h)

theorem exc_first_iff (n : ℕ) (g : ℕ → ℕ) (j m : ℕ) (hj : j < kk n g)
    (hm : link n g m = false) :
    firstOf n g j = j ↔ link n g (j + kk n g - 1) = false := by
  constructor
  · intro h
    by_contra hl
    have hl' : link n g (j + kk n g - 1) = true := by simpa using hl
    obtain ⟨r, hr, hlen, _, hfalse⟩ :=
      exc_tw_range (fun t => link n g (j + kk n g - 1 - t)) (kk n g) (exc_wit_bwd n g j m hj hm)
    have hr0 : r ≠ 0 := by
      rintro rfl
      simp only [Nat.sub_zero] at hfalse
      rw [hfalse] at hl'
      exact Bool.false_ne_true hl'
    unfold firstOf bwdRun at h
    rw [hlen] at h
    have := exc_mod2 (j + kk n g - r) (kk n g) (by omega)
    omega
  · intro h
    unfold firstOf
    rw [exc_bwd_zero n g j (by omega) h, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hj]

theorem exc_of_mem_firsts (n : ℕ) (g : ℕ → ℕ) (m : ℕ) (hm : link n g m = false) (f : ℕ)
    (hf : f ∈ firsts n g) : f < kk n g ∧ link n g (f + kk n g - 1) = false := by
  unfold firsts robots at hf
  rw [List.mem_filter, List.mem_range] at hf
  have h2 : firstOf n g f = f := by simpa using hf.2
  exact ⟨hf.1, (exc_first_iff n g f m hf.1 hm).mp h2⟩

theorem exc_mem_firsts (n : ℕ) (g : ℕ → ℕ) (m : ℕ) (hm : link n g m = false) (f : ℕ)
    (hf : f < kk n g) (h : link n g (f + kk n g - 1) = false) : f ∈ firsts n g := by
  unfold firsts robots
  rw [List.mem_filter, List.mem_range]
  exact ⟨hf, by simpa using (exc_first_iff n g f m hf hm).mpr h⟩

theorem exc_next_first (n : ℕ) (g : ℕ → ℕ) (m : ℕ) (hK : 0 < kk n g)
    (hm : link n g m = false) : (m + 1) % kk n g ∈ firsts n g := by
  apply exc_mem_firsts n g m hm _ (Nat.mod_lt _ hK)
  rw [← hm]
  apply exc_link_congr
  have hM := Nat.mod_lt m hK
  have h1 := succ_mod_cases (kk n g) m hK
  have h2 := exc_mod2 ((m + 1) % kk n g + kk n g - 1) (kk n g) (by omega)
  omega

/-- Along a run of links (gaps `1`), the robots are on consecutive nodes. -/
theorem exc_run_pos (n : ℕ) (g : ℕ → ℕ) (hK : 2 ≤ kk n g) (hd : dmin n g ≤ 1) (f r : ℕ)
    (h : ∀ t < r, link n g (f + t) = true) : ∀ t ≤ r, pj n g (f + t) = fw n (pj n g f) t := by
  intro t
  induction t with
  | zero =>
    intro _
    simp only [Nat.add_zero, fw]
    exact (Nat.mod_eq_of_lt (pj_occupied n g (by omega) f).1).symm
  | succ t ih =>
    intro ht
    rw [← Nat.add_assoc, ← exc_fw_gap n g (by omega) (f + t),
      exc_link_gap n g hK hd _ (h t (by omega)), ih (by omega)]
    unfold fw
    rw [Nat.mod_add_mod, Nat.add_assoc]

/-! ### The number of robots -/

theorem exc_players (n : ℕ) (g : ℕ → ℕ) (hn : 0 < n) (p : ℕ × ℕ) (hp : p ∈ tcPlayers n g) :
    p.1 ∈ occ n g ∧ p.2 < n := by
  unfold tcPlayers at hp
  rw [List.mem_flatMap] at hp
  obtain ⟨f, hf, hp⟩ := hp
  have hfk : f < kk n g := by
    unfold firsts robots at hf
    rw [List.mem_filter, List.mem_range] at hf
    exact hf.1
  have hm : 1 ≤ bsize n g f := by unfold bsize; omega
  have hlen : (blockNodes n g f).length = bsize n g f := by simp [blockNodes]
  have hlt : ∀ j, (blockNodes n g f).getD j 0 < n := by
    intro j
    by_cases hj : j < bsize n g f
    · rw [exc_block_getD n g f j hj]
      exact (pj_occupied n g (by omega) _).1
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; exact hn
  have key : ∀ i, i < bsize n g f → ∀ j, p = ((blockNodes n g f).getD i 0,
      (blockNodes n g f).getD j 0) → p.1 ∈ occ n g ∧ p.2 < n := by
    rintro i hi j rfl
    refine ⟨?_, hlt j⟩
    rw [exc_block_getD n g f i hi]
    exact (mem_occ n g _).mpr (pj_occupied n g (by omega) _)
  dsimp only at hp
  rw [hlen] at hp
  split_ifs at hp
  all_goals simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    false_or] at hp
  all_goals first
    | exact hp.elim
    | exact key _ (by omega) _ hp
    | (rcases hp with hp | hp
       · exact key _ (by omega) _ hp
       · exact key _ (by omega) _ hp)

theorem exc_src_le (n : ℕ) (hn : 0 < n) (D : ℕ → ℕ) (done : List (ℕ × ℕ))
    (hsel : Selection n D done) (z : ℕ) :
    (done.filter fun q => q.1 == z).length ≤ D z := by
  have hcnt : (done.filter fun q => q.1 == z).length = (done.map Prod.fst).count z := by
    rw [List.count_eq_length_filter, List.filter_map, List.length_map]
    congr 1
  have h1 : (done.map Prod.fst).count z ≤ 1 := List.nodup_iff_count_le_one.1 hsel.2 z
  rcases Nat.lt_or_ge 0 (done.filter fun q => q.1 == z).length with h | h
  · obtain ⟨q, hq⟩ := List.length_pos_iff_exists_mem.1 h
    rw [List.mem_filter] at hq
    have hq1 : q.1 = z := by simpa using hq.2
    have := ((mem_occ n D _).1 (exc_players n D hn q (hsel.1.subset hq.1)).1).2
    rw [hq1] at this
    omega
  · omega

/-- The total of `D` is the number of robots. -/
theorem exc_sum (n k : ℕ) (hn : 0 < n) (D : ℕ → ℕ) (done : List (ℕ × ℕ))
    (hsel : Selection n D done) (c : Fin k → ZMod n)
    (hcfg : SameOn n (cfgOf c) (applyMoves D done)) :
    ∑ z ∈ Finset.range n, D z = k := by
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
  have h2 : ∑ z ∈ Finset.range n, applyMoves D done z = ∑ z ∈ Finset.range n, cfgOf c z :=
    Finset.sum_congr rfl (fun z hz => (hcfg z (Finset.mem_range.1 hz)).symm)
  rw [sum_cfgOf n k hn c] at h2
  omega

/-! ### Odd `k`: the walker goes round the complement of the first block -/

theorem exc_odd (n : ℕ) (D : ℕ → ℕ) (done : List (ℕ × ℕ)) (hK : 2 ≤ kk n D)
    (hd : dmin n D ≤ 1) (hodd : kk n D % 2 = 1) (m : ℕ) (hlm : link n D m = false) (x : ℕ)
    (hx : x < n) (hx0 : D x = 0) :
    ∃ j < (walkers n D done).length, ∃ s ≤ ((walkers n D done).getD j (0, 0, true)).2.1,
      stepFrom n ((walkers n D done).getD j (0, 0, true)).1 s
        ((walkers n D done).getD j (0, 0, true)).2.2 = x := by
  have hK0 : 0 < kk n D := by omega
  have hKn := exc_kk_le n D
  have hn : 0 < n := by omega
  have hfB := exc_next_first n D m hK0 hlm
  have hne : 0 < (firsts n D).length := List.length_pos_of_mem hfB
  obtain ⟨f, hf⟩ : ∃ f, (firsts n D).getD 0 0 = f := ⟨_, rfl⟩
  have hfmem : f ∈ firsts n D := by
    rw [← hf, exc_getD _ _ _ hne]; exact List.getElem_mem _
  obtain ⟨hfK, hfl⟩ := exc_of_mem_firsts n D m hlm f hfmem
  have hb0 := exc_bwd_zero n D f hK0 hfl
  obtain ⟨r, hr, hlen, hall, _⟩ :=
    exc_tw_range (fun t => link n D (f + t)) (kk n D) (exc_wit_fwd n D f m hfK hlm)
  have hfr : fwdRun n D f = r := hlen
  have hbs : bsize n D f = r + 1 := by unfold bsize; omega
  have hpos := exc_run_pos n D hK hd f r hall
  have hlenb : (blockNodes n D f).length = r + 1 := by simp [blockNodes, hbs]
  have hfirst : (blockNodes n D f).getD 0 0 = pj n D f := by
    rw [exc_block_getD n D f 0 (by omega)]; rfl
  have hlast : (blockNodes n D f).getD (r + 1 - 1) 0 = fw n (pj n D f) r := by
    rw [exc_block_getD n D f _ (by omega), Nat.add_sub_cancel, hpos r le_rfl]
  have hP := (pj_occupied n D hK0 f).1
  have hu1 := exc_mod2 (x + n - pj n D f) n (by omega)
  have hu2 := Nat.mod_lt (x + n - pj n D f) hn
  have hu3 := exc_mod2 (pj n D f + (x + n - pj n D f) % n) n (by omega)
  have hPu : (pj n D f + (x + n - pj n D f) % n) % n = x := by omega
  have hur : r < (x + n - pj n D f) % n := by
    by_contra hle
    have e1 : pj n D (f + (x + n - pj n D f) % n) = x := by
      rw [hpos _ (by omega)]; exact hPu
    have := (pj_occupied n D hK0 (f + (x + n - pj n D f) % n)).2
    rw [e1] at this; omega
  obtain ⟨u, hu2, hPu, hur⟩ : ∃ u, u < n ∧ (pj n D f + u) % n = x ∧ r < u :=
    ⟨_, hu2, hPu, hur⟩
  clear hu1 hu3
  have hl1 := exc_mod2 (pj n D f + r) n (by omega)
  have hl3 := exc_mod2 (pj n D f + u) n (by omega)
  unfold walkers
  rw [ite_eq_left_of_eq_true _ _ (eq_true hodd)]
  dsimp only
  rw [hf, hlenb, hfirst, hlast]
  unfold fw at hlast ⊢
  split_ifs with hc
  · refine ⟨0, by simp, u - r, ?_, ?_⟩
    · simp only [List.getD_cons_zero]
      have hl2 := exc_mod3 (pj n D f + 2 * n - 1 - (pj n D f + r) % n) n (by omega)
      omega
    · simp only [List.getD_cons_zero]
      simp only [stepFrom, fw, ↓reduceIte]
      have hl2 := exc_mod2 ((pj n D f + r) % n + (u - r)) n (by omega)
      omega
  · refine ⟨0, by simp, n - u, ?_, ?_⟩
    · simp only [List.getD_cons_zero]
      have hl2 := exc_mod3 (pj n D f + 2 * n - (pj n D f + r) % n - 1) n (by omega)
      omega
    · simp only [List.getD_cons_zero]
      simp only [stepFrom, bw, Bool.false_eq_true, ↓reduceIte]
      have hnu : (n - u) % n = n - u := Nat.mod_eq_of_lt (by omega)
      rw [hnu]
      have hl2 := exc_mod2 (pj n D f + n - (n - u)) n (by omega)
      omega

/-! ### Even `k`: the two walkers of the gap after robot `m` -/

/-- The indicator of the firsts of the blocks, on the robot indices. -/
def exc_ind (n : ℕ) (g : ℕ → ℕ) (j : ℕ) : ℕ := if firstOf n g j = j then 1 else 0

theorem exc_firsts_eq (n : ℕ) (g : ℕ → ℕ) : firsts n g = occ (kk n g) (exc_ind n g) := by
  unfold firsts robots occ
  apply List.filter_congr
  intro j _
  by_cases h : firstOf n g j = j <;> simp [exc_ind, h]

/-- The block that ends at robot `m` (a robot followed by a gap of length `≥ 2`) is listed in
`firsts` just before the block that starts at robot `m + 1`. -/
theorem exc_prev_block (n : ℕ) (D : ℕ → ℕ) (hK : 2 ≤ kk n D) (m : ℕ)
    (hlm : link n D m = false) :
    ∃ i < (firsts n D).length,
      (blockNodes n D ((firsts n D).getD i 0)).getD
          ((blockNodes n D ((firsts n D).getD i 0)).length - 1) 0 = pj n D m ∧
      (blockNodes n D ((firsts n D).getD ((i + 1) % (firsts n D).length) 0)).getD 0 0 =
        pj n D (m + 1) := by
  have hK0 : 0 < kk n D := by omega
  have hfs := exc_firsts_eq n D
  have hkk' : kk (kk n D) (exc_ind n D) = (firsts n D).length := by rw [hfs]; rfl
  have hpj' : ∀ i < (firsts n D).length, pj (kk n D) (exc_ind n D) i = (firsts n D).getD i 0 := by
    intro i hi
    unfold pj
    rw [hkk', Nat.mod_eq_of_lt hi, ← hfs]
  have hfB := exc_next_first n D m hK0 hlm
  obtain ⟨i', hi', hi'eq⟩ := List.mem_iff_getElem.mp hfB
  have hnb : 0 < (firsts n D).length := by omega
  have hpB : pj (kk n D) (exc_ind n D) i' = (m + 1) % (kk n D) := by
    rw [hpj' i' hi', exc_getD _ _ _ hi', hi'eq]
  obtain ⟨i, hi, hii⟩ : ∃ i < (firsts n D).length, (i + 1) % (firsts n D).length = i' := by
    refine ⟨(i' + (firsts n D).length - 1) % (firsts n D).length, Nat.mod_lt _ hnb, ?_⟩
    have h1 := exc_mod2 (i' + (firsts n D).length - 1) (firsts n D).length (by omega)
    have h2 := exc_mod2 ((i' + (firsts n D).length - 1) % (firsts n D).length + 1)
      (firsts n D).length (by omega)
    omega
  have hpB' : pj (kk n D) (exc_ind n D) (i + 1) = (m + 1) % (kk n D) := by
    rw [← hpB]; apply exc_pj_congr
    rw [hkk', hii, Nat.mod_eq_of_lt hi']
  obtain ⟨fA, hfA⟩ : ∃ fA, (firsts n D).getD i 0 = fA := ⟨_, rfl⟩
  have hfAmem : fA ∈ firsts n D := by rw [← hfA, exc_getD _ _ _ hi]; exact List.getElem_mem _
  obtain ⟨hfAK, hfAl⟩ := exc_of_mem_firsts n D m hlm fA hfAmem
  have hpA : pj (kk n D) (exc_ind n D) i = fA := by rw [hpj' i hi, hfA]
  -- the distance `δ` from the first `fA` to the next first `(m + 1) % (kk n D)`
  obtain ⟨δ, hδ1, hδK, hδB, hδnot⟩ : ∃ δ, 1 ≤ δ ∧ δ ≤ (kk n D) ∧ (fA + δ) % (kk n D) = (m + 1) % (kk n D) ∧
      ∀ t, 0 < t → t < δ → firstOf n D ((fA + t) % (kk n D)) ≠ (fA + t) % (kk n D) := by
    by_cases hnb2 : 2 ≤ (firsts n D).length
    · have hk2 : 2 ≤ kk (kk n D) (exc_ind n D) := by rw [hkk']; exact hnb2
      refine ⟨gap (kk n D) (exc_ind n D) i, gap_pos (kk n D) (exc_ind n D) hk2 i, ?_, ?_, ?_⟩
      · unfold gap; exact (Nat.mod_lt _ hK0).le
      · have := exc_fw_gap (kk n D) (exc_ind n D) (by omega) i
        unfold fw at this
        rw [hpA, hpB'] at this
        exact this
      · intro t ht0 ht hc
        have := between_empty (kk n D) (exc_ind n D) i t ht0 ht
        unfold fw at this
        rw [hpA] at this
        unfold exc_ind at this
        rw [ite_eq_left_of_eq_true _ _ (eq_true hc)] at this
        omega
    · have h1 : (firsts n D).length = 1 := by omega
      have hi0 : i = 0 := by omega
      have hi'0 : i' = 0 := by omega
      subst hi0
      have hAB : fA = (m + 1) % (kk n D) := by
        rw [← hpA, ← hpB, hi'0]
      refine ⟨(kk n D), by omega, le_rfl, by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hfAK, hAB], ?_⟩
      intro t ht0 ht hc
      have hy : (fA + t) % (kk n D) < (kk n D) := Nat.mod_lt _ hK0
      have hmem : (fA + t) % (kk n D) ∈ firsts n D := by
        unfold firsts robots
        rw [List.mem_filter, List.mem_range]
        exact ⟨hy, by simpa using hc⟩
      obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hmem
      have hj0 : j = 0 := by omega
      subst hj0
      have : (fA + t) % (kk n D) = fA := by rw [← hjeq, ← exc_getD _ 0 _ hj, hfA]
      have h3 := exc_mod2 (fA + t) (kk n D) (by omega)
      omega
  -- the links of the block of `fA`
  have hrun : ∀ t < δ - 1, link n D (fA + t) = true := by
    intro t ht
    have hnf := hδnot (t + 1) (by omega) (by omega)
    have hy : (fA + (t + 1)) % (kk n D) < (kk n D) := Nat.mod_lt _ hK0
    have hnl : ¬ link n D ((fA + (t + 1)) % (kk n D) + (kk n D) - 1) = false :=
      fun h => hnf ((exc_first_iff n D _ m hy hlm).mpr h)
    have e := exc_link_congr n D ((fA + (t + 1)) % (kk n D) + (kk n D) - 1) (fA + t) (by
      have h1 := exc_mod2 (fA + (t + 1)) (kk n D) (by omega)
      have h2 := exc_mod2 ((fA + (t + 1)) % (kk n D) + (kk n D) - 1) (kk n D) (by omega)
      have h3 := exc_mod2 (fA + t) (kk n D) (by omega)
      omega)
    rw [e] at hnl
    simpa using hnl
  have hmod : (fA + (δ - 1)) % (kk n D) = m % (kk n D) := by
    have h1 := succ_mod_cases (kk n D) m hK0
    have h2 := exc_mod2 (fA + δ) (kk n D) (by omega)
    have h3 := exc_mod2 (fA + (δ - 1)) (kk n D) (by omega)
    omega
  have hend : link n D (fA + (δ - 1)) = false := by
    rw [← hlm]; exact exc_link_congr n D _ _ hmod
  have hfr : fwdRun n D fA = δ - 1 :=
    exc_tw_range_eq (fun t => link n D (fA + t)) (kk n D) (δ - 1) (by omega) hrun hend
  have hb0 := exc_bwd_zero n D fA hK0 hfAl
  have hbs : bsize n D fA = δ := by unfold bsize; omega
  have hlenA : (blockNodes n D fA).length = δ := by simp [blockNodes, hbs]
  refine ⟨i, hi, ?_, ?_⟩
  · rw [hfA, hlenA, exc_block_getD n D fA _ (by omega)]
    exact exc_pj_congr n D _ _ hmod
  · rw [hii, exc_getD _ _ _ hi', hi'eq, exc_block_getD n D _ 0 (by unfold bsize; omega)]
    apply exc_pj_congr
    rw [Nat.add_zero, Nat.mod_mod]

theorem exc_even (n : ℕ) (D : ℕ → ℕ) (done : List (ℕ × ℕ)) (hK : 4 ≤ kk n D)
    (hodd : ¬ kk n D % 2 = 1) (m : ℕ) (hlm : link n D m = false) (x : ℕ)
    (s : ℕ) (hs0 : 0 < s) (hsG : s < gap n D m) (hxs : fw n (pj n D m) s = x) :
    ∃ j < (walkers n D done).length, ∃ s ≤ ((walkers n D done).getD j (0, 0, true)).2.1,
      stepFrom n ((walkers n D done).getD j (0, 0, true)).1 s
        ((walkers n D done).getD j (0, 0, true)).2.2 = x := by
  have hK0 : 0 < kk n D := by omega
  have hKn := exc_kk_le n D
  have hn : 0 < n := by omega
  obtain ⟨i, hi, hA, hB⟩ := exc_prev_block n D (by omega) m hlm
  have hP := (pj_occupied n D hK0 m).1
  have hQ := (pj_occupied n D hK0 (m + 1)).1
  have hPQ := exc_fw_gap n D hK0 m
  have hGle := exc_gap_le n D (by omega) m
  have hGn : gap n D m < n := by unfold gap; exact Nat.mod_lt _ hn
  unfold fw at hPQ hxs
  have e1 := exc_mod2 (pj n D m + gap n D m) n (by omega)
  have e2 := exc_mod2 (pj n D m + s) n (by omega)
  have h1n : 1 % n = 1 := Nat.mod_eq_of_lt (by omega)
  have e3 := exc_mod2 (pj n D (m + 1) + 1) n (by omega)
  have e4 := exc_mod2 (pj n D m + n - 1) n (by omega)
  have b3 := Nat.mod_lt (pj n D (m + 1) + 1) hn
  have e5 := exc_mod2 ((pj n D (m + 1) + 1) % n + n - (pj n D m + n - 1) % n) n (by omega)
  unfold walkers
  rw [ite_eq_right_of_eq_false _ _ (eq_false hodd)]
  dsimp only
  by_cases hsh : s ≤ gap n D m / 2
  · refine ⟨2 * i, by rw [exc_fm_len]; omega, ?_⟩
    rw [(exc_fm_get _ _ _ _ i hi).1]
    dsimp only
    rw [hA, hB]
    refine ⟨s, ?_, ?_⟩
    · unfold fw bw
      rw [h1n]
      omega
    · simp only [stepFrom, fw, ↓reduceIte]
      exact hxs
  · refine ⟨2 * i + 1, by rw [exc_fm_len]; omega, ?_⟩
    rw [(exc_fm_get _ _ _ _ i hi).2]
    dsimp only
    rw [hA, hB]
    refine ⟨gap n D m - s, ?_, ?_⟩
    · unfold fw bw
      rw [h1n]
      omega
    · simp only [stepFrom, bw, Bool.false_eq_true, ↓reduceIte]
      have hgs : (gap n D m - s) % n = gap n D m - s := Nat.mod_eq_of_lt (by omega)
      rw [hgs]
      have e6 := exc_mod2 (pj n D (m + 1) + n - (gap n D m - s)) n (by omega)
      clear e3 e4 e5 b3 hA hB
      omega

/-! ### The theorem -/

theorem ex_cover (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (D : ℕ → ℕ) (done : List (ℕ × ℕ)) (hD : IsFinal n D) (hsel : Selection n D done)
    (hrest : tcRest n D done = []) (c : Fin k → ZMod n)
    (h0 : SameOn n (cfgOf c) (applyMoves D done)) :
    ∀ x < n, 0 < D x ∨ ∃ j < (walkers n D done).length,
      ∃ s ≤ ((walkers n D done).getD j (0, 0, true)).2.1,
        stepFrom n ((walkers n D done).getD j (0, 0, true)).1 s
          ((walkers n D done).getD j (0, 0, true)).2.2 = x := by
  intro x hx
  have _ := hkn
  have _ := hc
  have _ := hrest
  have hn : 0 < n := by omega
  have hsum := exc_sum n k hn D done hsel c h0
  have hKk : kk n D = k := (filter_length_eq_sum D n hD.1).trans hsum
  have hdmin : dmin n D ≤ 1 := by
    have h := hD.2
    unfold kind at h
    split_ifs at h
    omega
  by_cases hx0 : 0 < D x
  · exact Or.inl hx0
  right
  have hx0' : D x = 0 := by omega
  have hK : 2 ≤ kk n D := by omega
  obtain ⟨m, _, s, hs0, hsG, hxs⟩ := exc_locate n D hK x hx hx0'
  have hlm : link n D m = false := exc_link_false_of n D hdmin m (by omega)
  by_cases hodd : kk n D % 2 = 1
  · exact exc_odd n D done hK hdmin hodd m hlm x hx hx0'
  · exact exc_even n D done (by omega) hodd m hlm x s hs0 hsG hxs

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams
