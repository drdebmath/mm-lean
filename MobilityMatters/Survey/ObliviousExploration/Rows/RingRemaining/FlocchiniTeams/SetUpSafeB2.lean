module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpOcc
public import MobilityMatters.Survey.ObliviousExploration.Shared.B1sDminPos
public import MobilityMatters.Survey.ObliviousExploration.Shared.DupB1FwGap

@[expose] public section

/-!
# Set-Up type B2: the players move to empty nodes, one player per destination

Subtask of hub task 2395 (FlocchiniTeams/SetUpStep.lean). Source: [Flocchini2013Ring]
Algorithmica 65(3) 2013, Section 3.2 pp.8-12 (Set-Up type B2, p.9).

Proof. Since `kind = .B2`, not every block has the same size, so some link is broken
(`b2_exists_false`; if all links held, every block size would be `2 kk + 1`). Hence every run of
links is shorter than `kk`, so a robot `j` with `lastOf j = j` has `link j = false` and one with
`firstOf j = j` has `link (j - 1) = false` (`b2_link_of_last`, `b2_link_of_first`). A broken link
spans a gap `> dmin ≥ 1`, so the node next to the border robot is empty (`between_empty`).
Two players with one destination: both moving forward (or both backward) come from the same node;
one forward from `a` and one backward from `b` force `pj b = pj a + 2`, so the gap after `a` is
`2` and `b ≡ a + 1`; then the block next to `a` has the least size `s`, so `S = s`, and walking
around the ring (`b2_step` inside blocks, maximality of `S` across broken links) every block has
size `s` (`b2_no_bigger`), contradicting `kind = .B2`.

| Item | Lean | Status | `#print axioms` |
|---|---|---|---|
| type B2 players: empty destinations, distinct sources have distinct destinations | `playersB2_safe` | PROVED | propext, Classical.choice, Quot.sound |
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

open MobilityMatters.Assemble.GraphRobots

/-- If `x < 2 * n`, then `x % n` is `x` when `x < n` and `x - n` otherwise. This is the two-case form of reduction modulo `n` for a value known to be below `2 * n`. -/
theorem b2_mod_lt2 (n x : ℕ) (h : x < 2 * n) : x % n = if x < n then x else x - n := by
  split_ifs with h1
  · exact Nat.mod_eq_of_lt h1
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- The length of the initial run of `true` values of `p` on `0, …, K - 1`. -/
def b2tw (p : ℕ → Bool) (K : ℕ) : ℕ := ((List.range K).takeWhile p).length

/-- Recursion for the initial run of `true` values of `p` on `0, …, K`. If `p 0` is `false`, the run has length `0`; if it is `true`, the run is one longer than the initial run of `p` shifted by one, on `0, …, K - 1`. -/
theorem b2tw_succ (p : ℕ → Bool) (K : ℕ) :
    b2tw p (K + 1) = if p 0 then b2tw (fun t => p (t + 1)) K + 1 else 0 := by
  unfold b2tw
  rw [List.range_succ_eq_map, List.takeWhile_cons]
  cases h : p 0 <;> simp [List.takeWhile_map, Function.comp_def]

/-- If `p t = true` for every `t < K`, then the initial run of `true` values of `p` on `0, …, K - 1` has length `K`. -/
theorem b2tw_all (p : ℕ → Bool) (K : ℕ) (h : ∀ t < K, p t = true) : b2tw p K = K := by
  induction K generalizing p with
  | zero => rfl
  | succ K ih =>
    rw [b2tw_succ, if_pos (h 0 (by omega)), ih (fun t => p (t + 1)) (fun t ht => h _ (by omega))]

/-- If `p t = false` for some `t < K`, then the initial run of `true` values of `p` on `0, …, K - 1` is shorter than `K`. -/
theorem b2tw_lt (p : ℕ → Bool) (K : ℕ) (h : ∃ t < K, p t = false) : b2tw p K < K := by
  induction K generalizing p with
  | zero => obtain ⟨t, ht, _⟩ := h; omega
  | succ K ih =>
    rw [b2tw_succ]
    split_ifs with h0
    · obtain ⟨t, ht, hf⟩ := h
      cases t with
      | zero => simp [h0] at hf
      | succ t =>
        have := ih (fun t => p (t + 1)) ⟨t, by omega, hf⟩
        omega
    · omega

/-- If `p t = false` for some `t < K`, then extending the range from `K` to `K + 1` does not change the initial run of `true` values of `p`: the false value already stops the run before the new final index. -/
theorem b2tw_succ_false (p : ℕ → Bool) (K : ℕ) (h : ∃ t < K, p t = false) :
    b2tw p (K + 1) = b2tw p K := by
  induction K generalizing p with
  | zero => obtain ⟨t, ht, _⟩ := h; omega
  | succ K ih =>
    rw [b2tw_succ p (K + 1), b2tw_succ p K]
    split_ifs with h0
    · obtain ⟨t, ht, hf⟩ := h
      cases t with
      | zero => simp [h0] at hf
      | succ t => rw [ih (fun t => p (t + 1)) ⟨t, by omega, hf⟩]
    · rfl

/-- If `p 0 = false`, then the initial run of `true` values of `p` on `0, …, K - 1` has length `0`, for every `K`. -/
theorem b2tw_zero (p : ℕ → Bool) (K : ℕ) (h : p 0 = false) : b2tw p K = 0 := by
  cases K with
  | zero => rfl
  | succ K => rw [b2tw_succ, if_neg (by simp [h])]

/-- If `K` is positive and `p 0 = true`, then the initial run of `true` values of `p` on `0, …, K - 1` has positive length. -/
theorem b2tw_pos (p : ℕ → Bool) (K : ℕ) (hK : 0 < K) (h : p 0 = true) : 0 < b2tw p K := by
  obtain ⟨K, rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
  rw [b2tw_succ, if_pos h]
  omega

/-- If `p` and `q` agree on every `t < K`, then they have the same initial run of `true` values on `0, …, K - 1`. -/
theorem b2tw_congr (p q : ℕ → Bool) (K : ℕ) (h : ∀ t < K, p t = q t) : b2tw p K = b2tw q K := by
  induction K generalizing p q with
  | zero => rfl
  | succ K ih =>
    rw [b2tw_succ, b2tw_succ, h 0 (by omega),
      ih (fun t => p (t + 1)) (fun t => q (t + 1)) (fun t ht => h _ (by omega))]

/-- For positive `K`, every residue `r % K` is reached by `(i + t) % K` for some `t < K`, starting from `i` and stepping forward one at a time. -/
theorem b2_cover (K : ℕ) (hK : 0 < K) (i r : ℕ) : ∃ t < K, (i + t) % K = r % K := by
  have ha := Nat.mod_lt i hK
  have hr := Nat.mod_lt r hK
  by_cases h : i % K ≤ r % K
  · refine ⟨r % K - i % K, by omega, ?_⟩
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show r % K - i % K < K by omega),
      show i % K + (r % K - i % K) = r % K by omega, Nat.mod_mod]
  · refine ⟨r % K + K - i % K, by omega, ?_⟩
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show r % K + K - i % K < K by omega),
      show i % K + (r % K + K - i % K) = r % K + K by omega, Nat.add_mod_right, Nat.mod_mod]

/-- For positive `K`, every residue `r % K` is reached by `(i + K - 1 - t) % K` for some `t < K`, starting from `i` and stepping backward one at a time. -/
theorem b2_cover_bwd (K : ℕ) (hK : 0 < K) (i r : ℕ) : ∃ t < K, (i + K - 1 - t) % K = r % K := by
  obtain ⟨t, ht, h⟩ := b2_cover K hK i r
  exact ⟨K - 1 - t, by omega, by rw [show i + K - 1 - (K - 1 - t) = i + t by omega]; exact h⟩

/-- For positive `K` and `0 < m < K`, adding `m` changes the residue modulo `K`: `(a + m) % K ≠ a % K`. -/
theorem b2_mod_add_ne (K : ℕ) (hK : 0 < K) (a m : ℕ) (hm0 : 0 < m) (hm : m < K) :
    (a + m) % K ≠ a % K := by
  intro h
  rw [Nat.add_mod, Nat.mod_eq_of_lt hm] at h
  have := Nat.mod_lt a hK
  rw [b2_mod_lt2 K _ (by omega)] at h
  split_ifs at h <;> omega


/-- Old name of `exc_link_congr`, for files outside the scope of hub task 4638. -/
alias b2_link_congr := exc_link_congr

/-- The link at `x` depends only on `x` modulo `kk n g`: if `x = i + kk n g`, then `link n g x = link n g i`. -/
theorem b2_link_add (n : ℕ) (g : ℕ → ℕ) (i x : ℕ) (h : x = i + kk n g) : link n g x = link n g i :=
  exc_link_congr n g x i (by rw [h, Nat.add_mod_right])

theorem b2_some_false (n : ℕ) (g : ℕ → ℕ) (hK : 0 < kk n g) (f : ℕ) (hf : link n g f = false) (i : ℕ) :
    ∃ t < kk n g, link n g (i + t) = false := by
  obtain ⟨t, ht, h⟩ := b2_cover _ hK i f
  exact ⟨t, ht, by rw [exc_link_congr n g _ _ h]; exact hf⟩

theorem b2_some_false_bwd (n : ℕ) (g : ℕ → ℕ) (hK : 0 < kk n g) (f : ℕ) (hf : link n g f = false) (i : ℕ) :
    ∃ t < kk n g, link n g (i + kk n g - 1 - t) = false := by
  obtain ⟨t, ht, h⟩ := b2_cover_bwd _ hK i f
  exact ⟨t, ht, by rw [exc_link_congr n g _ _ h]; exact hf⟩

theorem b2_fwdRun_eq (n : ℕ) (g : ℕ → ℕ) (j : ℕ) : fwdRun n g j = b2tw (fun t => link n g (j + t)) (kk n g) := rfl

theorem b2_bwdRun_eq (n : ℕ) (g : ℕ → ℕ) (j : ℕ) :
    bwdRun n g j = b2tw (fun t => link n g (j + kk n g - 1 - t)) (kk n g) := rfl

theorem b2_link_of_last (n : ℕ) (g : ℕ → ℕ) (hK : 0 < kk n g) (f : ℕ) (hf : link n g f = false) (j : ℕ)
    (h : lastOf n g j = j % kk n g) : link n g j = false := by
  by_contra hl
  have h1 : 0 < fwdRun n g j := by
    rw [b2_fwdRun_eq]; exact b2tw_pos _ _ hK (by simpa using hl)
  have h2 : fwdRun n g j < kk n g := by
    rw [b2_fwdRun_eq]; exact b2tw_lt _ _ (b2_some_false n g hK f hf j)
  exact b2_mod_add_ne _ hK j _ h1 h2 h

theorem b2_link_of_first (n : ℕ) (g : ℕ → ℕ) (hK : 0 < kk n g) (f : ℕ) (hf : link n g f = false) (j : ℕ)
    (h : firstOf n g j = j % kk n g) : link n g (j + kk n g - 1) = false := by
  by_contra hl
  have h1 : 0 < bwdRun n g j := by
    rw [b2_bwdRun_eq]; exact b2tw_pos _ _ hK (by simpa using hl)
  have h2 : bwdRun n g j < kk n g := by
    rw [b2_bwdRun_eq]; exact b2tw_lt _ _ (b2_some_false_bwd n g hK f hf j)
  unfold firstOf at h
  rw [show j + kk n g - bwdRun n g j = j + (kk n g - bwdRun n g j) by omega] at h
  exact b2_mod_add_ne _ hK j _ (by omega) (by omega) h

theorem b2_bsize_congr (n : ℕ) (g : ℕ → ℕ) (x y : ℕ) (h : x % kk n g = y % kk n g) : bsize n g x = bsize n g y := by
  unfold bsize
  rw [b2_fwdRun_eq, b2_fwdRun_eq, b2_bwdRun_eq, b2_bwdRun_eq,
    b2tw_congr _ (fun t => link n g (y + t)) _
      (fun t _ => exc_link_congr n g _ _ (Nat.ModEq.add_right t h)),
    b2tw_congr _ (fun t => link n g (y + kk n g - 1 - t)) _
      (fun t ht => exc_link_congr n g _ _ (by
        rw [show x + kk n g - 1 - t = x + (kk n g - 1 - t) by omega,
          show y + kk n g - 1 - t = y + (kk n g - 1 - t) by omega]
        exact Nat.ModEq.add_right _ h))]

/-- Inside a block (when some link is broken), the next robot has the same block size. -/
theorem b2_step (n : ℕ) (g : ℕ → ℕ) (hK : 0 < kk n g) (f : ℕ) (hf : link n g f = false) (i : ℕ)
    (hl : link n g i = true) : bsize n g (i + 1) = bsize n g i := by
  obtain ⟨K, hKe⟩ : ∃ K, kk n g = K + 1 := ⟨kk n g - 1, by omega⟩
  have fi : fwdRun n g i = b2tw (fun t => link n g (i + 1 + t)) K + 1 := by
    rw [b2_fwdRun_eq, hKe, b2tw_succ, if_pos (by simpa using hl)]
    congr 1
    exact b2tw_congr _ _ _ fun t _ => by rw [show i + (t + 1) = i + 1 + t by omega]
  have fi1 : fwdRun n g (i + 1) = b2tw (fun t => link n g (i + 1 + t)) K := by
    rw [b2_fwdRun_eq, hKe]
    apply b2tw_succ_false
    obtain ⟨t, ht, htf⟩ := b2_some_false n g hK f hf (i + 1)
    refine ⟨t, ?_, htf⟩
    by_contra hc
    rw [b2_link_add n g i _ (by omega), hl] at htf
    exact absurd htf (by simp)
  have bi1 : bwdRun n g (i + 1) = b2tw (fun t => link n g (i + K - t)) K + 1 := by
    rw [b2_bwdRun_eq, hKe, b2tw_succ, if_pos (by rw [b2_link_add n g i _ (by omega)]; exact hl)]
    congr 1
    exact b2tw_congr _ _ _ fun t _ => by rw [show i + 1 + (K + 1) - 1 - (t + 1) = i + K - t by omega]
  have bi : bwdRun n g i = b2tw (fun t => link n g (i + K - t)) K := by
    rw [b2_bwdRun_eq, hKe, b2tw_succ_false]
    · exact b2tw_congr _ _ _ fun t _ => by rw [show i + (K + 1) - 1 - t = i + K - t by omega]
    obtain ⟨t, ht, htf⟩ := b2_some_false_bwd n g hK f hf i
    refine ⟨t, ?_, by rw [← hKe]; exact htf⟩
    by_contra hc
    rw [show i + kk n g - 1 - t = i by omega, hl] at htf
    exact absurd htf (by simp)
  unfold bsize
  rw [fi, fi1, bi, bi1]
  omega

theorem b2_kind_ne (n : ℕ) (g : ℕ → ℕ) (h : ∀ j < kk n g, bsize n g j = bsize n g 0) : kind n g ≠ .B2 := by
  intro hK
  unfold kind at hK
  have e : ((robots n g).all fun j => bsize n g j == bsize n g 0) = true := by
    simp only [List.all_eq_true, robots, List.mem_range, beq_iff_eq]
    exact h
  rw [e] at hK
  split_ifs at hK
  simp_all

theorem b2_exists_false (n : ℕ) (g : ℕ → ℕ) (hK2 : kind n g = .B2) : ∃ f, link n g f = false := by
  by_contra hc
  have h : ∀ x, link n g x = true := fun x => by
    by_contra h'; exact hc ⟨x, by simpa using h'⟩
  have hb : ∀ j, bsize n g j = 2 * kk n g + 1 := fun j => by
    unfold bsize
    rw [b2_fwdRun_eq, b2_bwdRun_eq, b2tw_all _ _ (fun t _ => h _), b2tw_all _ _ (fun t _ => h _)]
    omega
  exact b2_kind_ne n g (fun j _ => by rw [hb, hb]) hK2

/-- The least block size. -/
def b2s (n : ℕ) (g : ℕ → ℕ) : ℕ := ((robots n g).map (bsize n g)).foldr min n

/-- The robots in blocks of the least size. -/
def b2sl (n : ℕ) (g : ℕ → ℕ) : List ℕ := (robots n g).filter fun j => bsize n g j == b2s n g

/-- The largest size of a block next to a block of the least size. -/
def b2S (n : ℕ) (g : ℕ → ℕ) : ℕ := (((b2sl n g).flatMap (nbBlk n g)).map (·.1)).foldr max 0

theorem b2_le_foldr_max (l : List ℕ) (x : ℕ) (hx : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | h
    · exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

theorem b2_mem_nbBlk (n : ℕ) (g : ℕ → ℕ) (j : ℕ) (e : ℕ × ℕ × ℕ) (h : e ∈ nbBlk n g j) :
    (lastOf n g j = j % kk n g ∧ e = (bsize n g (j + 1), gap n g j, fw n (pj n g j) 1)) ∨
      (firstOf n g j = j % kk n g ∧
        e = (bsize n g (j + kk n g - 1), gap n g (j + kk n g - 1), bw n (pj n g j) 1)) := by
  unfold nbBlk at h
  rw [List.mem_append] at h
  rcases h with h | h
  · split_ifs at h with hc
    · left
      simp only [List.mem_singleton] at h
      exact ⟨beq_iff_eq.mp hc, h⟩
    · simp at h
  · split_ifs at h with hc
    · right
      simp only [List.mem_singleton] at h
      exact ⟨beq_iff_eq.mp hc, h⟩
    · simp at h

theorem b2_le_S (n : ℕ) (g : ℕ → ℕ) (j : ℕ) (hj : j < kk n g) (hs : bsize n g j = b2s n g) (e : ℕ × ℕ × ℕ)
    (he : e ∈ nbBlk n g j) : e.1 ≤ b2S n g := by
  show e.1 ≤ (((b2sl n g).flatMap (nbBlk n g)).map (·.1)).foldr max 0
  refine b2_le_foldr_max _ _ ?_
  refine List.mem_map.mpr ⟨e, List.mem_flatMap.mpr ⟨j, ?_, he⟩, rfl⟩
  simp only [b2sl, robots, List.mem_filter, List.mem_range, beq_iff_eq]
  exact ⟨hj, hs⟩

theorem b2_s_le (n : ℕ) (g : ℕ → ℕ) (hK : 0 < kk n g) (i : ℕ) : b2s n g ≤ bsize n g i := by
  rw [b2_bsize_congr n g i (i % kk n g) (Nat.mod_mod _ _).symm]
  exact foldr_min_le n _ _
    (List.mem_map.mpr ⟨i % kk n g, by simp [robots, Nat.mod_lt _ hK], rfl⟩)

theorem b2_mem_players (n : ℕ) (g : ℕ → ℕ) (x y : ℕ) (h : (x, y) ∈ playersB2 n g) :
    ∃ j e, j < kk n g ∧ bsize n g j = b2s n g ∧ e ∈ nbBlk n g j ∧ e.1 = b2S n g ∧
      x = pj n g j ∧ y = e.2.2 := by
  unfold playersB2 at h
  simp only [List.mem_map, List.mem_filter, List.mem_flatMap, robots, List.mem_range,
    beq_iff_eq] at h
  obtain ⟨q, ⟨⟨⟨j, ⟨hj, hs⟩, e, ⟨he, heS⟩, rfl⟩, -⟩, -⟩, hq⟩ := h
  simp only [Prod.mk.injEq] at hq
  exact ⟨j, e, hj, hs, he, heS, hq.1.symm, hq.2.symm⟩

/-- If every block next to a block of least size has the least size, all blocks have it. -/
theorem b2_no_bigger (n : ℕ) (g : ℕ → ℕ) (hK : 0 < kk n g) (hK2 : kind n g = .B2) (f : ℕ) (hf : link n g f = false)
    (hSs : b2S n g = b2s n g) (j0 : ℕ) (hj0k : j0 < kk n g) (hj0 : bsize n g j0 = b2s n g) :
    False := by
  have step : ∀ i, bsize n g i = b2s n g → bsize n g (i + 1) = b2s n g := by
    intro i hi
    cases hl : link n g i
    · have hm : i % kk n g < kk n g := Nat.mod_lt _ hK
      have hi' : bsize n g (i % kk n g) = b2s n g := by
        rw [b2_bsize_congr n g _ i (Nat.mod_mod _ _)]; exact hi
      have hlast : lastOf n g (i % kk n g) = i % kk n g % kk n g := by
        unfold lastOf
        rw [b2_fwdRun_eq, b2tw_zero _ _ (by
          rw [Nat.add_zero, exc_link_congr n g _ i (Nat.mod_mod _ _)]; exact hl), Nat.add_zero]
      have hmem : (bsize n g (i % kk n g + 1), gap n g (i % kk n g), fw n (pj n g (i % kk n g)) 1)
          ∈ nbBlk n g (i % kk n g) := by
        unfold nbBlk
        rw [List.mem_append]
        left
        rw [if_pos (beq_iff_eq.mpr hlast)]
        exact List.mem_singleton_self _
      have h1 := b2_le_S n g _ hm hi' _ hmem
      have e : bsize n g (i % kk n g + 1) = bsize n g (i + 1) :=
        b2_bsize_congr n g _ _ (Nat.ModEq.add_right 1 (Nat.mod_modEq i _))
      have h2 := b2_s_le n g hK (i + 1)
      simp only at h1
      omega
    · rw [b2_step n g hK f hf i hl]; exact hi
  have all : ∀ t, bsize n g (j0 + t) = b2s n g := by
    intro t
    induction t with
    | zero => exact hj0
    | succ t ih => exact step _ ih
  have hc : ∀ j, bsize n g j = b2s n g := by
    intro j
    rw [b2_bsize_congr n g j (j + kk n g) (by rw [Nat.add_mod_right]),
      show j + kk n g = j0 + (j + kk n g - j0) by omega]
    exact all _
  exact b2_kind_ne n g (fun j _ => by rw [hc, hc]) hK2

theorem b2_bw_eq_fw (n : ℕ) (g : ℕ → ℕ) (hn : 2 ≤ n) (hk : 2 ≤ kk n g) (j : ℕ) :
    bw n (pj n g j) 1 = fw n (pj n g (j + kk n g - 1)) (gap n g (j + kk n g - 1) - 1) := by
  have hK : 0 < kk n g := by omega
  have e : pj n g (j + kk n g - 1 + 1) = pj n g j := by
    unfold pj; congr 1
    rw [show j + kk n g - 1 + 1 = j + kk n g by omega, Nat.add_mod_right]
  have hg := gap_pos n g hk (j + kk n g - 1)
  have ha := (pj_occupied n g hK j).1
  have hb := (pj_occupied n g hK (j + kk n g - 1)).1
  unfold gap at hg ⊢
  rw [e] at hg ⊢
  unfold bw fw
  rw [sub_mod_eq n _ _ hb ha] at hg ⊢
  rw [Nat.mod_eq_of_lt (show 1 < n by omega)]
  split_ifs at hg ⊢ with hab
  · rw [b2_mod_lt2 _ _ (by omega), b2_mod_lt2 _ _ (by omega)]
    split_ifs <;> omega
  · rw [b2_mod_lt2 _ _ (by omega), b2_mod_lt2 _ _ (by omega)]
    split_ifs <;> omega

theorem b2_fw_gap (n : ℕ) (g : ℕ → ℕ) (hK : 0 < kk n g) (j : ℕ) :
    fw n (pj n g j) (gap n g j) = pj n g (j + 1) :=
  fw_gap_pj_succ n g hK j

theorem b2_pj_inj (n : ℕ) (g : ℕ → ℕ) (hK : 0 < kk n g) (j j' : ℕ) (h : pj n g j = pj n g j') :
    j % kk n g = j' % kk n g := by
  rw [pj_eq n g hK j, pj_eq n g hK j'] at h
  exact (List.Nodup.getElem_inj_iff (occ_pairwise n g).nodup).mp h

/-- Old name of `dmin_pos_of_two_le` (Shared/B1sDminPos, hub task 4934). -/
theorem b2_dmin_pos (n : ℕ) (g : ℕ → ℕ) (hn : 0 < n) (hk2 : 2 ≤ kk n g) : 0 < dmin n g :=
  dmin_pos_of_two_le n g hn hk2

theorem b2_gap_two (n : ℕ) (g : ℕ → ℕ) (hn : 0 < n) (hk2 : 2 ≤ kk n g) (j : ℕ) (hl : link n g j = false) :
    2 ≤ gap n g j :=
  gap_two_of_nolink n g hn hk2 j hl

/-- A forward destination is never the backward destination of another player. -/
theorem b2_cross (n : ℕ) (g : ℕ → ℕ) (hn : 3 ≤ n) (hk2 : 2 ≤ kk n g) (hK2 : kind n g = .B2) (f : ℕ)
    (hf : link n g f = false) (a b : ℕ) (ha : a < kk n g) (has : bsize n g a = b2s n g)
    (hbs : bsize n g b = b2s n g) (la : lastOf n g a = a % kk n g)
    (hS : bsize n g (a + 1) = b2S n g) (hy : fw n (pj n g a) 1 = bw n (pj n g b) 1) : False := by
  have hK : 0 < kk n g := by omega
  have hga := b2_gap_two n g (by omega) hk2 a (b2_link_of_last n g hK f hf a la)
  have hpa := (pj_occupied n g hK a).1
  have hpb := pj_occupied n g hK b
  have e2 : fw n (pj n g a) 2 = pj n g b := by
    unfold fw bw at *
    rw [Nat.mod_eq_of_lt (show 1 < n by omega)] at hy
    rw [b2_mod_lt2 _ _ (by omega), b2_mod_lt2 _ _ (by omega)] at hy
    rw [b2_mod_lt2 _ _ (by omega)]
    split_ifs at hy ⊢ <;> omega
  rcases Nat.lt_or_ge 2 (gap n g a) with h3 | h3
  · have := between_empty n g a 2 (by omega) h3
    rw [e2] at this
    omega
  · have e : pj n g (a + 1) = pj n g b := by
      rw [← b2_fw_gap n g hK a, show gap n g a = 2 by omega, e2]
    have hb := b2_bsize_congr n g _ _ (b2_pj_inj n g hK _ _ e)
    exact b2_no_bigger n g hK hK2 f hf (by rw [← hS, hb, hbs]) a ha has


theorem playersB2_safe (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (c : Fin k → ZMod n) (hfree : ∀ x < n, cfgOf c x ≤ 1) (hK : kind n (cfgOf c) = .B2) :
    (∀ x y, (x, y) ∈ playersB2 n (cfgOf c) → cfgOf c y = 0) ∧
      (∀ x x' y, (x, y) ∈ playersB2 n (cfgOf c) → (x', y) ∈ playersB2 n (cfgOf c) → x = x') := by
  have hkk : kk n (cfgOf c) = k := kk_cfgOf n k (by omega) c hfree
  have hk2 : 2 ≤ kk n (cfgOf c) := by omega
  have hK0 : 0 < kk n (cfgOf c) := by omega
  obtain ⟨f, hf⟩ := b2_exists_false n (cfgOf c) hK
  constructor
  · intro x y hxy
    obtain ⟨j, e, -, -, he, -, -, rfl⟩ := b2_mem_players n _ x y hxy
    rcases b2_mem_nbBlk n _ j e he with ⟨hl, rfl⟩ | ⟨hl, rfl⟩
    · have := b2_gap_two n _ (by omega) hk2 j (b2_link_of_last n _ hK0 f hf j hl)
      exact between_empty n _ j 1 (by omega) (by omega)
    · have := b2_gap_two n _ (by omega) hk2 _ (b2_link_of_first n _ hK0 f hf j hl)
      show cfgOf c (bw n (pj n (cfgOf c) j) 1) = 0
      rw [b2_bw_eq_fw n _ (by omega) hk2 j]
      exact between_empty n _ _ _ (by omega) (by omega)
  · intro x x' y h1 h2
    obtain ⟨a, e, ha, has, he, heS, rfl, rfl⟩ := b2_mem_players n _ x y h1
    obtain ⟨b, e', hb, hbs, he', heS', rfl, hy⟩ := b2_mem_players n _ x' _ h2
    have hpa := (pj_occupied n _ hK0 a).1
    have hpb := (pj_occupied n _ hK0 b).1
    rcases b2_mem_nbBlk n _ a e he with ⟨la, rfl⟩ | ⟨fa, rfl⟩ <;>
      rcases b2_mem_nbBlk n _ b e' he' with ⟨lb, rfl⟩ | ⟨fb, rfl⟩
    · simp only [fw] at hy
      rw [b2_mod_lt2 _ _ (by omega), b2_mod_lt2 _ _ (by omega)] at hy
      split_ifs at hy <;> omega
    · exact (b2_cross n _ (by omega) hk2 hK f hf a b ha has hbs la heS hy).elim
    · exact (b2_cross n _ (by omega) hk2 hK f hf b a hb hbs has lb heS' hy.symm).elim
    · simp only [bw] at hy
      rw [Nat.mod_eq_of_lt (show 1 < n by omega)] at hy
      rw [b2_mod_lt2 _ _ (by omega), b2_mod_lt2 _ _ (by omega)] at hy
      split_ifs at hy <;> omega

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams
