module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.Rules
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.ReadingBlocks
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.TowersTargets
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.TowersEXDisjEXCount

@[expose] public section

/-!
# An EX origin for an admissible partial-tower population has the same robot count

| Source | Lean | Status |
|---|---|---|
| Flocchini2013Ring §3.3–3.4 | `tc_ex_origin_mass` | PROVED |
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

/-!
### Proof

Proof ([Flocchini2013Ring] §3.3–3.4, exact `Rules.lean` semantics).  `applyMoves` with in-range
moves changes the total only by unmet departures (`tem_sum`, `tem_excess_le`): the Tower-Creation
moves of the origin `E` have distinct occupied sources (`exc_src_le`), so they keep the total; the
walker moves add at most one robot per walker.  Hence `kk ≤ k < n`, which excludes the full ring,
and `kk ≤ 1` leaves at most `2 < 17` robots.  For `kk ≥ 2` every block has a leader
(`fb_not_shorter`): all blocks have the same size `r0 + 1 ≥ 2` (no isolated robot in type D), and
the walker sources are distinct (`tem_nodup`).  Blocks of size `≥ 3`: no walker starts on a
Tower-Creation source (`tem_shape_src`, offsets), so every walker leaves an occupied node and the
total is kept.  Blocks of size 2: each block sends its second robot to the fallback target `0`
(`tem_two_done`), at most one walker leaves `0` and `g 0 ≤ 2`, so there are at most 3 blocks,
`kk ≤ 6` robots and at most `6` walkers: `k ≤ 12`, contrary to `k ≥ 17`.

Status of `tc_ex_origin_mass`: PROVED; `#print axioms`: propext, Classical.choice, Quot.sound.
-/

/-! ### Mass of a move list -/

/-- `List.getD l i 0` is `0` when `h` says `i` is at or beyond the end of `l` (i.e. `l.length ≤ i`). -/
theorem tem_getD_out (l : List ℕ) (i : ℕ) (h : l.length ≤ i) : l.getD i 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]; rfl

/-- The pointwise form of the mass change at a single node `z`: applying the moves `mv` to the population `a` gives `a z` plus the number of moves arriving at `z` minus the number departing from `z`. The conclusion rearranges this as `applyMoves a mv z` plus the number of departures from `z`, equalling `a z` plus the number of arrivals at `z`, together with the (truncated) excess of departures over `a z` plus arrivals. -/
theorem tem_pt (a : ℕ → ℕ) (mv : List (ℕ × ℕ)) (z : ℕ) :
    applyMoves a mv z + (mv.filter fun q => q.1 == z).length =
      a z + (mv.filter fun q => q.2 == z).length +
        ((mv.filter fun q => q.1 == z).length - (a z + (mv.filter fun q => q.2 == z).length)) := by
  unfold applyMoves; omega

/-- Summing `tem_pt` over all nodes `z < n`, assuming every source `q.1` and every target `q.2` of a move `q ∈ mv` lies in `Finset.range n`. The total population after applying `mv` to `a` equals the total before, plus the sum over `z < n` of the truncated excess of departures from `z` over `a z` plus arrivals at `z`. -/
theorem tem_sum (n : ℕ) (a : ℕ → ℕ) (mv : List (ℕ × ℕ)) (h1 : ∀ q ∈ mv, q.1 < n)
    (h2 : ∀ q ∈ mv, q.2 < n) :
    ∑ z ∈ Finset.range n, applyMoves a mv z = ∑ z ∈ Finset.range n, a z +
      ∑ z ∈ Finset.range n, ((mv.filter fun q => q.1 == z).length -
        (a z + (mv.filter fun q => q.2 == z).length)) := by
  have hs := Finset.sum_congr rfl (fun z (_ : z ∈ Finset.range n) => tem_pt a mv z)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    exc_sum_filter n Prod.fst mv h1, exc_sum_filter n Prod.snd mv h2] at hs
  omega

/-- Under the hypothesis `h1` that every source `q.1` of a move `q ∈ mv` is `< n`, the total truncated excess of departures over `a z` plus arrivals, summed over `z ∈ Finset.range n`, is at most the number `mv.length` of moves: each summand is at most the number of departures from its node, and those counts add up to `mv.length`. -/
theorem tem_excess_le (n : ℕ) (a : ℕ → ℕ) (mv : List (ℕ × ℕ)) (h1 : ∀ q ∈ mv, q.1 < n) :
    ∑ z ∈ Finset.range n, ((mv.filter fun q => q.1 == z).length -
        (a z + (mv.filter fun q => q.2 == z).length)) ≤ mv.length :=
  calc _ ≤ ∑ z ∈ Finset.range n, (mv.filter fun q => q.1 == z).length :=
        Finset.sum_le_sum (fun _ _ => Nat.sub_le _ _)
    _ = mv.length := exc_sum_filter n Prod.fst mv h1

/-- The number of moves in `mv` whose source `q.1` equals `z` is the number of occurrences of `z` among the sources `(mv.map Prod.fst)`. -/
theorem tem_out_count (mv : List (ℕ × ℕ)) (z : ℕ) :
    (mv.filter fun q => q.1 == z).length = (mv.map Prod.fst).count z := by
  rw [List.count_eq_length_filter, List.filter_map, List.length_map]
  congr 1

/-! ### Walker moves -/

/-- Assuming `h : steps.length = W.length`, the sources of the walker moves `walkerMoves n W steps` are exactly the starts of the walkers in `W`, in order. -/
theorem tem_wm_fst (n : ℕ) (W : List (ℕ × ℕ × Bool)) (steps : List ℕ)
    (h : steps.length = W.length) :
    (walkerMoves n W steps).map Prod.fst = W.map Prod.fst := by
  unfold walkerMoves
  rw [List.map_map]
  have e : (Prod.fst ∘ fun q : (ℕ × ℕ × Bool) × ℕ => (q.1.1, stepFrom n q.1.1 q.2 q.1.2.2)) =
      Prod.fst ∘ Prod.fst := rfl
  rw [e, ← List.map_map, List.map_fst_zip (by omega)]

/-- Assuming `h : steps.length = W.length`, `walkerMoves n W steps` has one move per walker in `W`, so its length is `W.length`. -/
theorem tem_wm_len (n : ℕ) (W : List (ℕ × ℕ × Bool)) (steps : List ℕ)
    (h : steps.length = W.length) : (walkerMoves n W steps).length = W.length := by
  unfold walkerMoves; simp [List.length_zip, h]

/-- Assuming `0 < n` and `hW` that every walker start `w.1` in `W` is `< n`, every walker move `q ∈ walkerMoves n W steps` stays on the ring: both its source `q.1` and its target `q.2` are `< n` (the target is taken modulo `n` via `stepFrom`). -/
theorem tem_wm_lt (n : ℕ) (hn : 0 < n) (W : List (ℕ × ℕ × Bool)) (steps : List ℕ)
    (hW : ∀ w ∈ W, w.1 < n) : ∀ q ∈ walkerMoves n W steps, q.1 < n ∧ q.2 < n := by
  intro q hq
  unfold walkerMoves at hq
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
  refine ⟨hW _ (List.of_mem_zip hp).1, ?_⟩
  dsimp only
  unfold stepFrom fw bw
  split <;> exact Nat.mod_lt _ hn

/-! ### Firsts and walkers -/

/-- The list `firsts n g` of first robots of the blocks of `g` contains no repetitions: it is a filter of `robots n g = List.range (kk n g)`. -/
theorem tem_firsts_nodup (n : ℕ) (g : ℕ → ℕ) : (firsts n g).Nodup := by
  unfold firsts robots; exact List.nodup_range.filter _

/-- A robot index `f` occurring in `firsts n g` (by `hf`) is a robot index, i.e. `f < kk n g`, the number of occupied nodes. -/
theorem tem_firsts_lt (n : ℕ) (g : ℕ → ℕ) (f : ℕ) (hf : f ∈ firsts n g) : f < kk n g := by
  unfold firsts robots at hf; exact List.mem_range.1 (List.mem_filter.1 hf).1

/-- The number of blocks, `(firsts n g).length`, is at most `kk n g`, the number of occupied nodes, since `firsts n g` is a filter of `List.range (kk n g)`. -/
theorem tem_nb_le (n : ℕ) (g : ℕ → ℕ) : (firsts n g).length ≤ kk n g := by
  unfold firsts robots; exact (List.length_filter_le _ _).trans (by simp)

/-- When `hodd : kk n g % 2 = 1` (an odd number of occupied nodes), `walkers n g done` is a singleton `[w]`, and the walker's start `w.1` is either the occupied node of the first robot of the first block, `pj n g ((firsts n g).getD 0 0)`, or the occupied node of its last robot, `pj n g ((firsts n g).getD 0 0 + (bsize n g ((firsts n g).getD 0 0) - 1))`, according to whether the relevant Tower-Creation move is in `done`. -/
theorem tem_walkers_odd (n : ℕ) (g : ℕ → ℕ) (done : List (ℕ × ℕ)) (hodd : kk n g % 2 = 1) :
    ∃ w, walkers n g done = [w] ∧
      (w.1 = pj n g ((firsts n g).getD 0 0) ∨
        w.1 = pj n g ((firsts n g).getD 0 0 + (bsize n g ((firsts n g).getD 0 0) - 1))) := by
  have hpos : 0 < bsize n g ((firsts n g).getD 0 0) := by unfold bsize; omega
  have hlen : (blockNodes n g ((firsts n g).getD 0 0)).length =
      bsize n g ((firsts n g).getD 0 0) := by simp [blockNodes]
  unfold walkers
  simp only [hodd, ↓reduceIte]
  split_ifs
  · exact ⟨_, rfl, Or.inr (by dsimp only; rw [hlen, exc_block_getD n g _ _ (by omega)])⟩
  · exact ⟨_, rfl, Or.inl (by dsimp only; rw [exc_block_getD n g _ _ hpos, Nat.add_zero])⟩

theorem tem_src_even (n : ℕ) (g : ℕ → ℕ) (done : List (ℕ × ℕ)) (hev : ¬ kk n g % 2 = 1) :
    (walkers n g done).map Prod.fst = (List.range (firsts n g).length).flatMap fun i =>
      [pj n g ((firsts n g).getD i 0 + (bsize n g ((firsts n g).getD i 0) - 1)),
       pj n g ((firsts n g).getD ((i + 1) % (firsts n g).length) 0)] := by
  have hpos : ∀ f, 0 < bsize n g f := fun f => by unfold bsize; omega
  have hlen : ∀ f, (blockNodes n g f).length = bsize n g f := fun f => by simp [blockNodes]
  unfold walkers
  simp only [hev, ↓reduceIte]
  rw [List.map_flatMap]
  congr 1; funext i
  simp only [List.map_cons, List.map_nil, hlen]
  rw [exc_block_getD n g _ _ (by have := hpos ((firsts n g).getD i 0); omega),
    exc_block_getD n g _ _ (hpos _), Nat.add_zero]

theorem tem_wlen (n : ℕ) (g : ℕ → ℕ) (done : List (ℕ × ℕ)) :
    (walkers n g done).length = if kk n g % 2 = 1 then 1 else 2 * (firsts n g).length := by
  by_cases hodd : kk n g % 2 = 1
  · obtain ⟨w, hw, -⟩ := tem_walkers_odd n g done hodd
    rw [hw]; simp [hodd]
  · simp only [hodd, ↓reduceIte]
    have h := congrArg List.length (tem_src_even n g done hodd)
    rw [List.length_map, exc_fm_len] at h
    exact h

theorem tem_src (n : ℕ) (g : ℕ → ℕ) (done : List (ℕ × ℕ)) (hne : firsts n g ≠ [])
    (w : ℕ × ℕ × Bool) (hw : w ∈ walkers n g done) :
    ∃ f ∈ firsts n g, w.1 = pj n g f ∨ w.1 = pj n g (f + (bsize n g f - 1)) := by
  by_cases hodd : kk n g % 2 = 1
  · obtain ⟨w', hw', h⟩ := tem_walkers_odd n g done hodd
    rw [hw', List.mem_singleton] at hw
    subst hw
    refine ⟨_, ?_, h⟩
    obtain ⟨a, l, hl⟩ := List.exists_cons_of_ne_nil hne
    rw [hl]; simp
  · exact txc_walkers n g done hodd w hw

theorem tem_w_lt (n : ℕ) (g : ℕ → ℕ) (done : List (ℕ × ℕ)) :
    ∀ w ∈ walkers n g done, w.1 < n := by
  intro w hw
  by_cases hodd : kk n g % 2 = 1
  · obtain ⟨w', hw', h⟩ := tem_walkers_odd n g done hodd
    rw [hw', List.mem_singleton] at hw
    subst hw
    rcases h with h | h <;> rw [h] <;> exact (pj_occupied n g (by omega) _).1
  · obtain ⟨f, hf, h⟩ := txc_walkers n g done hodd w hw
    have := tem_firsts_lt n g f hf
    rcases h with h | h <;> rw [h] <;> exact (pj_occupied n g (by omega) _).1

/-! ### Blocks -/

theorem tem_inj (n : ℕ) (g : ℕ → ℕ) (hK : 2 ≤ kk n g) (m0 : ℕ) (hm0 : link n g m0 = false)
    (f f' a b : ℕ) (hf : f ∈ firsts n g) (hf' : f' ∈ firsts n g) (ha : a < bsize n g f)
    (hb : b < bsize n g f') (h : pj n g (f + a) = pj n g (f' + b)) : f = f' ∧ a = b :=
  txc_off_eq n g hK m0 hm0 f f' a b hf hf' ha hb (txc_pj_mod n g (by omega) _ _ h)

theorem tem_noiso (n : ℕ) (g : ℕ → ℕ) (h : kind n g = .D) (j : ℕ) (hj : j ∈ robots n g) :
    isolated n g j = false := by
  unfold kind at h
  by_cases h1 : (robots n g).any (isolated n g) = true
  · simp only [h1, ↓reduceIte] at h; exact absurd h (by decide)
  · by_contra hc
    exact h1 (List.any_eq_true.mpr ⟨j, hj, by simpa using hc⟩)

theorem tem_block_of (n : ℕ) (g : ℕ → ℕ) (hK : 2 ≤ kk n g) (m0 : ℕ) (hm0 : link n g m0 = false)
    (j : ℕ) (hj : j < kk n g) :
    ∃ f ∈ firsts n g, ∃ b < bsize n g f, pj n g j = pj n g (f + b) := by
  obtain ⟨b, hb, hlen, -, hfb⟩ :=
    exc_tw_range (fun t => link n g (j + kk n g - 1 - t)) (kk n g) (exc_wit_bwd n g j m0 hj hm0)
  have hm2 := exc_mod2 (j + kk n g - b) (kk n g) (by omega)
  have hf : (j + kk n g - b) % kk n g ∈ firsts n g := by
    apply exc_mem_firsts n g m0 hm0 _ (Nat.mod_lt _ (by omega))
    have hfb' : link n g (j + kk n g - 1 - b) = false := hfb
    rw [← hfb']
    apply exc_link_congr
    have := exc_mod2 ((j + kk n g - b) % kk n g + kk n g - 1) (kk n g) (by omega)
    have := exc_mod2 (j + kk n g - 1 - b) (kk n g) (by omega)
    omega
  obtain ⟨hfK, -, r, hr, hbs, -, hfalse⟩ := fb_first_data n g hK m0 hm0 _ hf
  obtain ⟨b', hb', he⟩ := fb_in_block n g hK m0 hm0 _ r hr hfK hfalse j hj
    (by unfold firstOf; rw [show bwdRun n g j = b from hlen])
  exact ⟨_, hf, b', by omega, he⟩

theorem tem_nodup (n : ℕ) (g : ℕ → ℕ) (hK : 2 ≤ kk n g) (m0 : ℕ) (hm0 : link n g m0 = false)
    (M : ℕ) (hM : 2 ≤ M) (hbs : ∀ f ∈ firsts n g, bsize n g f = M) :
    ((List.range (firsts n g).length).flatMap fun i =>
      [pj n g ((firsts n g).getD i 0 + (bsize n g ((firsts n g).getD i 0) - 1)),
       pj n g ((firsts n g).getD ((i + 1) % (firsts n g).length) 0)]).Nodup := by
  have hmem : ∀ i < (firsts n g).length, (firsts n g).getD i 0 ∈ firsts n g := fun i hi => by
    rw [exc_getD _ _ _ hi]; exact List.getElem_mem hi
  have hgi : ∀ i i', i < (firsts n g).length → i' < (firsts n g).length →
      (firsts n g).getD i 0 = (firsts n g).getD i' 0 → i = i' := by
    intro i i' hi hi' h
    rw [exc_getD _ _ _ hi, exc_getD _ _ _ hi'] at h
    exact (tem_firsts_nodup n g).getElem_inj_iff.mp h
  have hsucc : ∀ i i', i < (firsts n g).length → i' < (firsts n g).length →
      (i + 1) % (firsts n g).length = (i' + 1) % (firsts n g).length → i = i' := by
    intro i i' hi hi' h
    have := exc_mod2 (i + 1) (firsts n g).length (by omega)
    have := exc_mod2 (i' + 1) (firsts n g).length (by omega)
    omega
  have hml : ∀ i < (firsts n g).length, (i + 1) % (firsts n g).length < (firsts n g).length :=
    fun i hi => Nat.mod_lt _ (by omega)
  have key : ∀ f f' a b, f ∈ firsts n g → f' ∈ firsts n g → a < M → b < M →
      pj n g (f + a) = pj n g (f' + b) → f = f' ∧ a = b := fun f f' a b hf hf' ha hb h =>
    tem_inj n g hK m0 hm0 f f' a b hf hf' (by rw [hbs f hf]; exact ha)
      (by rw [hbs f' hf']; exact hb) h
  rw [List.nodup_flatMap]
  refine ⟨fun i hi => ?_, ?_⟩
  · rw [List.mem_range] at hi
    have h1 := hmem i hi
    have h2 := hmem _ (hml i hi)
    rw [hbs _ h1]
    simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
      List.nodup_nil, and_true]
    intro h
    have := key _ _ (M - 1) 0 h1 h2 (by omega) (by omega) (by simp only [Nat.add_zero]; exact h)
    omega
  · apply List.Nodup.pairwise_of_forall_ne List.nodup_range
    intro i hi i' hi' hne z hz1 hz2
    rw [List.mem_range] at hi hi'
    have h1 := hmem i hi
    have h2 := hmem _ (hml i hi)
    have h1' := hmem i' hi'
    have h2' := hmem _ (hml i' hi')
    dsimp only at hz1 hz2
    rw [hbs _ h1] at hz1
    rw [hbs _ h1'] at hz2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz1 hz2
    rcases hz1 with rfl | rfl <;> rcases hz2 with h | h
    · obtain ⟨e, -⟩ := key _ _ (M - 1) (M - 1) h1 h1' (by omega) (by omega) h
      exact hne (hgi i i' hi hi' e)
    · have := key _ _ (M - 1) 0 h1 h2' (by omega) (by omega) (by simp only [Nat.add_zero]; exact h)
      omega
    · have := key _ _ 0 (M - 1) h2 h1' (by omega) (by omega) (by simp only [Nat.add_zero]; exact h)
      omega
    · obtain ⟨e, -⟩ := key _ _ 0 0 h2 h2' (by omega) (by omega)
        (by simp only [Nat.add_zero]; exact h)
      exact hne (hsucc i i' hi hi' (hgi _ _ (hml i hi) (hml i' hi') e))

theorem tem_count_le (n : ℕ) (g : ℕ → ℕ) (done : List (ℕ × ℕ)) (hK : 2 ≤ kk n g) (m0 : ℕ)
    (hm0 : link n g m0 = false) (M : ℕ) (hM : 2 ≤ M) (hbs : ∀ f ∈ firsts n g, bsize n g f = M)
    (z : ℕ) : ((walkers n g done).map Prod.fst).count z ≤ 1 := by
  by_cases hodd : kk n g % 2 = 1
  · obtain ⟨w, hw, -⟩ := tem_walkers_odd n g done hodd
    rw [hw]
    exact List.count_le_length.trans (by simp)
  · rw [tem_src_even n g done hodd]
    exact List.nodup_iff_count_le_one.1 (tem_nodup n g hK m0 hm0 M hM hbs) z

theorem tem_shape_src (n : ℕ) (g : ℕ → ℕ) (M : ℕ) (hbs : ∀ f ∈ firsts n g, bsize n g f = M)
    (q : ℕ × ℕ) (hq : q ∈ tcPlayers n g) :
    ∃ f ∈ firsts n g, ∃ b < M, q.1 = pj n g (f + b) ∧
      ((M % 2 = 1 ∧ b = M / 2) ∨ (M % 2 = 0 ∧ (b = M / 2 - 1 ∨ b = M / 2))) := by
  obtain ⟨f, hf, hsh⟩ := tt_shape n g q hq
  have hpos : 0 < bsize n g f := by unfold bsize; omega
  have hb := hbs f hf
  refine ⟨f, hf, ?_⟩
  rcases hsh with ⟨hm, h1, -⟩ | ⟨hm, ⟨h1, -⟩ | ⟨h1, -⟩⟩
  · refine ⟨M / 2, by omega, ?_, Or.inl ⟨by omega, rfl⟩⟩
    rw [h1, exc_block_getD n g f _ (by omega), hb]
  · refine ⟨M / 2 - 1, by omega, ?_, Or.inr ⟨by omega, Or.inl rfl⟩⟩
    rw [h1, exc_block_getD n g f _ (by omega), hb]
  · refine ⟨M / 2, by omega, ?_, Or.inr ⟨by omega, Or.inr rfl⟩⟩
    rw [h1, exc_block_getD n g f _ (by omega), hb]

theorem tem_shape_two (n : ℕ) (g : ℕ → ℕ) (hbs : ∀ f ∈ firsts n g, bsize n g f = 2)
    (q : ℕ × ℕ) (hq : q ∈ tcPlayers n g) :
    ∃ f ∈ firsts n g, (q.1 = pj n g f ∧ q.2 = pj n g f) ∨ (q.1 = pj n g (f + 1) ∧ q.2 = 0) := by
  obtain ⟨f, hf, hsh⟩ := tt_shape n g q hq
  have hb := hbs f hf
  have hlen : (blockNodes n g f).length = 2 := by simp [blockNodes, hb]
  refine ⟨f, hf, ?_⟩
  rw [hb] at hsh
  have e0 : (2 : ℕ) / 2 - 1 = 0 := by norm_num
  have e3 : (2 : ℕ) / 2 - 2 = 0 := by norm_num
  have e2 : (2 : ℕ) / 2 + 1 = 2 := by norm_num
  have e1 : (2 : ℕ) / 2 = 1 := by norm_num
  rcases hsh with ⟨hm, -⟩ | ⟨-, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · exact absurd hm (by decide)
  · left
    rw [e0] at h1
    rw [e3] at h2
    rw [exc_block_getD n g f 0 (by omega), Nat.add_zero] at h1 h2
    exact ⟨h1, h2⟩
  · right
    rw [e1] at h1
    rw [e2] at h2
    rw [exc_block_getD n g f 1 (by omega)] at h1
    rw [tem_getD_out _ _ (by omega)] at h2
    exact ⟨h1, h2⟩

theorem tem_two_done (n : ℕ) (g : ℕ → ℕ) (hK : 2 ≤ kk n g) (m0 : ℕ)
    (hm0 : link n g m0 = false) (hbs : ∀ f ∈ firsts n g, bsize n g f = 2) (done : List (ℕ × ℕ))
    (hsel : Selection n g done) (hrest : tcRest n g done = []) (f : ℕ) (hf : f ∈ firsts n g) :
    (pj n g (f + 1), 0) ∈ done := by
  have hlen : (blockNodes n g f).length = 2 := by simp [blockNodes, hbs f hf]
  have hP : (pj n g (f + 1), 0) ∈ tcPlayers n g := by
    have h := ((txc_mem n g f hf).2 (by rw [hbs f hf])).2
    rw [hbs f hf, show (2 : ℕ) / 2 + 1 = 2 by norm_num, show (2 : ℕ) / 2 = 1 by norm_num,
      exc_block_getD n g f 1 (by rw [hbs f hf]; omega), tem_getD_out _ _ (by omega)] at h
    exact h
  have h := List.filter_eq_nil_iff.1 hrest _ hP
  simp at h
  obtain ⟨y, hy⟩ := h
  obtain ⟨f', hf', hsh⟩ := tem_shape_two n g hbs _ (hsel.1.subset hy)
  rcases hsh with ⟨h1, -⟩ | ⟨h1, h2⟩
  · have := tem_inj n g hK m0 hm0 f f' 1 0 hf hf' (by rw [hbs f hf]; omega)
      (by rw [hbs f' hf']; omega) (by simp only [Nat.add_zero]; exact h1)
    omega
  · dsimp only at h2
    rw [h2] at hy
    exact hy

theorem tc_ex_origin_mass (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n)
    (g E : ℕ → ℕ) (other : List (ℕ × ℕ)) (steps : List ℕ)
    (hsum : ∑ x ∈ Finset.range n, g x = k) (hcap : ∀ x < n, g x ≤ 2)
    (hEX : EXFrom n g E other steps) :
    (∑ x ∈ Finset.range n, E x) = k := by
  obtain ⟨hfin, hsel, hrest, hlen, -, hsame⟩ := hEX
  have hn : 0 < n := by omega
  have hEK : ∑ x ∈ Finset.range n, E x = kk n E := by
    show _ = (occ n E).length
    unfold occ
    exact (filter_length_eq_sum E n hfin.1).symm
  have hr1 : ∀ q ∈ other, q.1 < n := fun q hq =>
    ((mem_occ n E _).1 (exc_players n E hn q (hsel.1.subset hq)).1).1
  have hr2 : ∀ q ∈ other, q.2 < n := fun q hq => (exc_players n E hn q (hsel.1.subset hq)).2
  have hE1 : ∑ x ∈ Finset.range n, applyMoves E other x = ∑ x ∈ Finset.range n, E x := by
    rw [tem_sum n E other hr1 hr2]
    have : ∑ z ∈ Finset.range n, ((other.filter fun q => q.1 == z).length -
        (E z + (other.filter fun q => q.2 == z).length)) = 0 :=
      Finset.sum_eq_zero (fun z _ => by have := exc_src_le n hn E other hsel z; omega)
    rw [this, Nat.add_zero]
  have hg : ∑ x ∈ Finset.range n, g x = ∑ x ∈ Finset.range n,
      applyMoves (applyMoves E other) (walkerMoves n (walkers n E other) steps) x :=
    Finset.sum_congr rfl (fun x hx => hsame x (Finset.mem_range.1 hx))
  have hWM := tem_wm_lt n hn (walkers n E other) steps (tem_w_lt n E other)
  have hmass := tem_sum n (applyMoves E other) (walkerMoves n (walkers n E other) steps)
    (fun q hq => (hWM q hq).1) (fun q hq => (hWM q hq).2)
  have hexc := tem_excess_le n (applyMoves E other) (walkerMoves n (walkers n E other) steps)
    (fun q hq => (hWM q hq).1)
  rw [tem_wm_len n _ steps hlen] at hexc
  have hwl := tem_wlen n E other
  have hnbK := tem_nb_le n E
  -- `k = kk + excess`, `excess ≤ #walkers`
  rcases Nat.lt_or_ge (kk n E) 2 with hK2 | hK2
  · exfalso
    split_ifs at hwl <;> omega
  obtain ⟨hlead, hd2⟩ := fb_kind n E hfin.2
  have hd : dmin n E = 1 := by have := fb_dmin_pos n E hn hK2; omega
  have hKn : kk n E < n := by omega
  obtain ⟨m0, hm0⟩ := fb_exists_false n E hK2 hKn hd
  have hK0 : 0 < kk n E := by omega
  obtain ⟨f0, hf0⟩ : ∃ f, f ∈ firsts n E := ⟨_, exc_next_first n E m0 hK0 hm0⟩
  obtain ⟨hf0K, hfl0, r0, hr0, hbs0, hall0, hfalse0⟩ := fb_first_data n E hK2 m0 hm0 f0 hf0
  have hbs : ∀ f ∈ firsts n E, bsize n E f = r0 + 1 := by
    intro f hf
    obtain ⟨-, -, r, hr, hbsf, hall, hfalse⟩ := fb_first_data n E hK2 m0 hm0 f hf
    have a := fb_not_shorter n E hfin.1 hK2 hKn hd m0 hm0 hlead f f0 r r0 hf hf0 hr hall hfalse
      hr0 hall0
    have b := fb_not_shorter n E hfin.1 hK2 hKn hd m0 hm0 hlead f0 f r0 r hf0 hf hr0 hall0
      hfalse0 hr hall
    omega
  have hr01 : 1 ≤ r0 := by
    by_contra h0
    have hiso := tem_noiso n E hfin.2 f0 (List.mem_range.2 hf0K)
    unfold isolated at hiso
    have : link n E f0 = false := by
      have := hfalse0; rwa [show f0 + r0 = f0 by omega] at this
    rw [this, hfl0] at hiso; simp at hiso
  have hcnt : ∀ z, ((walkerMoves n (walkers n E other) steps).filter fun q => q.1 == z).length ≤ 1 := by
    intro z
    rw [tem_out_count, tem_wm_fst n _ steps hlen]
    exact tem_count_le n E other hK2 m0 hm0 (r0 + 1) (by omega) hbs z
  have hnb0 : 0 < (firsts n E).length := List.length_pos_of_mem hf0
  rcases Nat.lt_or_ge r0 2 with hr2 | hr2
  · -- blocks of two robots: the Tower-Creation moves pile up on node `0`
    exfalso
    have hbs2 : ∀ f ∈ firsts n E, bsize n E f = 2 := fun f hf => by rw [hbs f hf]; omega
    have hin : (firsts n E).length ≤ (other.filter fun q => q.2 == 0).length := by
      have hPnd : ((firsts n E).map fun f => (pj n E (f + 1), 0)).Nodup := by
        apply List.Nodup.map_on _ (tem_firsts_nodup n E)
        intro f hf f' hf' h
        simp only [Prod.mk.injEq, and_true] at h
        exact (tem_inj n E hK2 m0 hm0 f f' 1 1 hf hf' (by rw [hbs2 f hf]; omega)
          (by rw [hbs2 f' hf']; omega) h).1
      have hPsub : ((firsts n E).map fun f => (pj n E (f + 1), 0)) ⊆
          other.filter fun q => q.2 == 0 := by
        intro q hq
        obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hq
        exact List.mem_filter.2 ⟨tem_two_done n E hK2 m0 hm0 hbs2 other hsel hrest f hf, by simp⟩
      have := (List.subperm_of_subset hPnd hPsub).length_le
      rwa [List.length_map] at this
    have h0E1 : (other.filter fun q => q.2 == 0).length ≤ applyMoves E other 0 := by
      have := exc_src_le n hn E other hsel 0
      unfold applyMoves; omega
    have hg0 := hsame 0 hn
    have hc0 := hcap 0 hn
    have hcnt0 := hcnt 0
    have hle0 : applyMoves E other 0 ≤
        applyMoves (applyMoves E other) (walkerMoves n (walkers n E other) steps) 0 + 1 := by
      unfold applyMoves at hcnt0 ⊢; omega
    have hKle : kk n E ≤ 2 * (firsts n E).length := by
      have hsub : occ n E ⊆ (firsts n E).flatMap fun f => [pj n E f, pj n E (f + 1)] := by
        intro x hx
        obtain ⟨i, hi, hx'⟩ := List.getElem_of_mem hx
        have hiK : i < kk n E := hi
        have hxp : x = pj n E i := by
          rw [← hx']; unfold pj; rw [Nat.mod_eq_of_lt hiK]; exact (exc_getD _ _ _ hi).symm
        rw [hxp]
        obtain ⟨f, hf, b, hb, hpb⟩ := tem_block_of n E hK2 m0 hm0 i hiK
        rw [hbs2 f hf] at hb
        rw [List.mem_flatMap]
        refine ⟨f, hf, ?_⟩
        rw [hpb]
        interval_cases b <;> simp
      have hnd : (occ n E).Nodup := by unfold occ; exact List.nodup_range.filter _
      have := (List.subperm_of_subset hnd hsub).length_le
      have hl2 : ∀ l : List ℕ, (l.flatMap fun f => [pj n E f, pj n E (f + 1)]).length =
          2 * l.length := by
        intro l; induction l with
        | nil => simp
        | cons a l ih => simp only [List.flatMap_cons, List.length_append, ih]; simp; ring
      rw [hl2] at this
      exact this
    split_ifs at hwl <;> omega
  · -- blocks of at least three robots: no walker starts from a vacated node
    have hgood : ∀ z, ((walkerMoves n (walkers n E other) steps).filter fun q => q.1 == z).length
        ≤ applyMoves E other z := by
      intro z
      by_cases hz : ((walkerMoves n (walkers n E other) steps).filter fun q => q.1 == z).length = 0
      · omega
      have hpos : 0 < ((walkers n E other).map Prod.fst).count z := by
        rw [← tem_wm_fst n _ steps hlen, ← tem_out_count]; omega
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 (List.count_pos_iff.1 hpos)
      obtain ⟨f, hf, hwf⟩ := tem_src n E other (List.ne_nil_of_mem hf0) w hw
      have hEw : 0 < E w.1 := by
        rcases hwf with h | h <;> rw [h] <;> exact (pj_occupied n E hK0 _).2
      have hns : ∀ q ∈ other, q.1 ≠ w.1 := by
        intro q hq hqw
        obtain ⟨f', hf', b, hb, hq1, hpar⟩ :=
          tem_shape_src n E (r0 + 1) hbs q (hsel.1.subset hq)
        rw [hq1] at hqw
        rcases hwf with h | h
        · rw [h] at hqw
          have := tem_inj n E hK2 m0 hm0 f' f b 0 hf' hf (by rw [hbs f' hf']; omega)
            (by rw [hbs f hf]; omega) (by simp only [Nat.add_zero]; exact hqw)
          omega
        · rw [h, hbs f hf] at hqw
          have := tem_inj n E hK2 m0 hm0 f' f b (r0 + 1 - 1) hf' hf (by rw [hbs f' hf']; omega)
            (by rw [hbs f hf]; omega) hqw
          omega
      have := txc_am_ge E other w.1 hns
      have := hcnt w.1
      omega
    have hX : ∑ z ∈ Finset.range n,
        (((walkerMoves n (walkers n E other) steps).filter fun q => q.1 == z).length -
          (applyMoves E other z +
            ((walkerMoves n (walkers n E other) steps).filter fun q => q.2 == z).length)) = 0 :=
      Finset.sum_eq_zero (fun z _ => by have := hgood z; omega)
    omega

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams
