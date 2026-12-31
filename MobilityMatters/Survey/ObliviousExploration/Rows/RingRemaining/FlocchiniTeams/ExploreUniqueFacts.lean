module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.Rules
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.ExploreSingle
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.TowersOrigin

@[expose] public section

/-!
# a towers-completed configuration shows its Tower-Creation moves [Flocchini2013Ring Sec. 3.3-3.4]

Subtask of hub task 3041 (FlocchiniTeams/ExploreMoveUnique.lean, `ex_players_unique`,
[Flocchini2013Ring] Algorithmica 65(3) 2013, Sec. 3.3-3.4 pp.15-18, Thm 3.3). See the brief.

Proof.  Write `A = applyMoves D done`; `to_facts` (with `TCFrom n A D done`) gives the Tower-Creation
facts for `A`.  By `final_blocks` there are one or two blocks of at least `9` robots.  The
Tower-Creation sources and targets, and the node beyond each target, lie at offsets `1 … size - 2`
of their block (`tg_shape`), while every walker starts at a border robot (offset `0` or `size - 1`,
`txc_walkers`, `es_walkers_odd`), so no walker move leaves such an *interior* node; a walker that made
a step stands strictly inside a gap, on a node empty in `D` (`xs_spec`, `between_empty`), so no
walker move ends on an interior node either: there `g = A`.  This gives items (2) and (3) and the
direction "target ⇒ guarded tower" of item (1).  Conversely let `g x = 2`.  If `x` is a robot of `D`,
every walker move into `x` is the zero move of a walker starting at `x`, so `g x ≤ A x`, and `A x = 2`
only at a target.  If `x` is empty in `D`, then `A x = 0`, no walker starts at `x`, and two walker
moves end at `x`; they lie in one gap `m` (`xs_unique`), whose walkers start at `pj m` and
`pj (m + 1)`, and the walker starts are distinct, so both walkers of the gap stand on `x`.  Then no
walker move ends on a neighbour of `x`, and a neighbour is either empty in `D` or one of the two
vacated border robots (no Tower-Creation target): both neighbours are empty in `g`.

| Item | Lean | Status | `#print axioms` |
|---|---|---|---|
| towers of g with an occupied neighbour = targets of done (a meeting tower of two finished walkers has both neighbours empty; the unguarded form is refuted: ownscratch/lane1/exu_refute.lean, n = 19, k = 18); sources empty; far side of each target occupied | `exu_facts` | PROVED | propext, Classical.choice, Quot.sound |
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

open MobilityMatters.Assemble.GraphRobots

/-- Filter monotonicity: if every element of `l` satisfying `p` also satisfies `p'`, then filtering `l` by `p` gives a list no longer than filtering by `p'`. -/
theorem exuf_filter_mono {α : Type*} (p p' : α → Bool) :
    ∀ l : List α, (∀ a ∈ l, p a = true → p' a = true) →
      (l.filter p).length ≤ (l.filter p').length
  | [], _ => by simp
  | a :: l, h => by
    have ih := exuf_filter_mono p p' l (fun b hb => h b (List.mem_cons_of_mem _ hb))
    cases hpa : p a <;> cases hpa' : p' a
    · simp only [List.filter_cons, hpa, hpa', Bool.false_eq_true, ↓reduceIte]; exact ih
    · simp only [List.filter_cons, hpa, hpa', Bool.false_eq_true, ↓reduceIte,
        List.length_cons]; omega
    · have := h a List.mem_cons_self hpa
      rw [hpa'] at this; exact absurd this (by decide)
    · simp only [List.filter_cons, hpa, hpa', ↓reduceIte, List.length_cons]; omega

/-- Moving forward `a` steps and then `b` steps on a ring of `n` nodes is moving forward `a + b` steps: `fw n (fw n P a) b = fw n P (a + b)`. -/
theorem exuf_fw_fw (n P a b : ℕ) : fw n (fw n P a) b = fw n P (a + b) := by
  unfold fw; rw [Nat.mod_add_mod, Nat.add_assoc]

/-- For `0 < n`, the forward move `fw n x t` stays on the ring: it is a node below `n`. -/
theorem exuf_fw_lt (n x t : ℕ) (hn : 0 < n) : fw n x t < n := Nat.mod_lt _ hn

/-- For a node `P < n`, moving forward `0` steps stays at `P`. -/
theorem exuf_fw_zero (n P : ℕ) (h : P < n) : fw n P 0 = P := by
  unfold fw; rw [Nat.add_zero, Nat.mod_eq_of_lt h]

/-- On a ring with `1 < n` nodes, one forward step from a node `x < n` reaches a different node. -/
theorem exuf_fw_ne (n x : ℕ) (hn : 1 < n) (hx : x < n) : fw n x 1 ≠ x := by
  unfold fw
  intro h
  by_cases hx1 : x + 1 < n
  · rw [Nat.mod_eq_of_lt hx1] at h; omega
  · rw [show x + 1 = n by omega, Nat.mod_self] at h; omega

/-- On a ring with `1 < n` nodes, one backward step from a node `x < n` reaches a different node. -/
theorem exuf_bw_ne (n x : ℕ) (hn : 1 < n) (hx : x < n) : bw n x 1 ≠ x := by
  unfold bw
  rw [Nat.mod_eq_of_lt hn]
  intro h
  rcases Nat.eq_zero_or_pos x with rfl | hx0
  · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
  · rw [show x + n - 1 = (x - 1) + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)] at h
    omega

/-- Tower-Creation facts for a towers-completed configuration `g` (`EXFrom n g D done steps`, with `17 ≤ k < n`, `n` coprime to `k`): (1) a node `x < n` is a tower of `g` (`g x = 2`) with an occupied neighbour exactly when it is the target of a move in `done`; (2) every source of `done` is empty in `g`; (3) every move has, on the far side of its target from its source, an occupied node in `g`. -/
theorem exu_facts (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (g D : ℕ → ℕ) (done : List (ℕ × ℕ)) (steps : List ℕ)
    (hDsum : ∑ z ∈ Finset.range n, D z = k) (hex : EXFrom n g D done steps) :
    (∀ x < n, ((g x = 2 ∧ (0 < g (fw n x 1) ∨ 0 < g (bw n x 1))) ↔ ∃ s, (s, x) ∈ done)) ∧
    (∀ q ∈ done, g q.1 = 0) ∧
    (∀ q ∈ done, ∃ o, ((q.1 = fw n q.2 1 ∧ o = bw n q.2 1) ∨
      (q.1 = bw n q.2 1 ∧ o = fw n q.2 1)) ∧ 0 < g o) := by
  have hn : 0 < n := by omega
  have hn1 : 1 < n := by omega
  have hex' := hex
  obtain ⟨hD, hsel, -, hlen, hle, hsame⟩ := hex'
  obtain ⟨hKk, hd, hl1, hl2, hbig, -⟩ := final_blocks n k hk hkn hc D hDsum hD
  have hK : 2 ≤ kk n D := by omega
  have hK0 : 0 < kk n D := by omega
  obtain ⟨m0, hm0⟩ := fb_exists_false n D hK (by omega) hd
  have hb9 : ∀ f ∈ firsts n D, 9 ≤ bsize n D f := fun f hf => by have := hbig f hf; omega
  have hpos : ∀ f, 0 < bsize n D f := fun f => by unfold bsize; omega
  have hlenB : ∀ f, (blockNodes n D f).length = bsize n D f := fun f => by simp [blockNodes]
  have hsub : ∀ q ∈ done, q ∈ tcPlayers n D := fun q hq => hsel.1.subset hq
  have hspec := xs_spec n k hk hkn hc D done hD hDsum
  -- the Tower-Creation facts for `A = applyMoves D done`
  obtain ⟨T1, T2, T3⟩ := to_facts n k hk hkn hc (applyMoves D done) D done hDsum
    ⟨hD, hsel, fun x _ => rfl⟩
  -- `A` vanishes where `D` does
  have hA0 : ∀ y, D y = 0 → applyMoves D done y = 0 := by
    intro y hy
    have hnil : (done.filter fun q => q.2 == y) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro q hq hqy
      have h1 := (tg_adj n k hk hkn hc D hDsum hD q (hsub q hq)).2.2.2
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
  -- interior block nodes are no walker starts
  have hnotst : ∀ f ∈ firsts n D, ∀ u, 1 ≤ u → u + 2 ≤ bsize n D f →
      ∀ w ∈ walkers n D done, w.1 ≠ pj n D (f + u) := by
    intro f hf u hu1 hu2 w hw he
    obtain ⟨f', hf', h | h⟩ := hstart w hw
    · rw [h] at he
      have := txc_off_eq n D hK m0 hm0 f' f 0 u hf' hf (hpos f') (by omega)
        (by simpa using txc_pj_mod n D hK0 _ _ he)
      omega
    · rw [h] at he
      obtain ⟨rfl, h2⟩ := txc_off_eq n D hK m0 hm0 f' f _ u hf' hf
        (by have := hpos f'; omega) (by omega) (txc_pj_mod n D hK0 _ _ he)
      omega
  -- distinct block positions are distinct nodes
  have hdist : ∀ f ∈ firsts n D, ∀ f' ∈ firsts n D, ∀ a b, a < bsize n D f →
      b < bsize n D f' → (f ≠ f' ∨ a ≠ b) → pj n D (f + a) ≠ pj n D (f' + b) := by
    intro f hf f' hf' a b ha hb hne he
    obtain ⟨h1, h2⟩ := txc_off_eq n D hK m0 hm0 f f' a b hf hf' ha hb (txc_pj_mod n D hK0 _ _ he)
    rcases hne with h | h
    · exact h h1
    · exact h h2
  -- the walkers start at distinct nodes
  have hnodup : ((walkers n D done).map Prod.fst).Nodup := by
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
        rw [e, hlenB, exc_block_getD n D f (bsize n D f - 1) (by omega),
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
        rw [e, hlenB, hlenB, exc_block_getD n D f1 (bsize n D f1 - 1) (by omega),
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
  -- the walker moves leave distinct nodes
  have hfstWM : (walkerMoves n (walkers n D done) steps).map Prod.fst =
      (walkers n D done).map Prod.fst := by
    unfold walkerMoves
    rw [List.map_map]
    have e : (Prod.fst ∘ fun q : (ℕ × ℕ × Bool) × ℕ => (q.1.1, stepFrom n q.1.1 q.2 q.1.2.2)) =
        Prod.fst ∘ Prod.fst := rfl
    rw [e, ← List.map_map, List.map_fst_zip (by omega)]
  have hWMnd : ((walkerMoves n (walkers n D done) steps).map Prod.fst).Nodup := by
    rw [hfstWM]; exact hnodup
  have hinjWM : ∀ q ∈ walkerMoves n (walkers n D done) steps,
      ∀ q' ∈ walkerMoves n (walkers n D done) steps, q.1 = q'.1 → q = q' :=
    fun q hq q' hq' h => List.inj_on_of_nodup_map hWMnd hq hq' h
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
  -- the position of a walker after `s ≥ 1` steps: strictly inside the gap after `m`
  have hposn : ∀ i < (walkers n D done).length, ∀ s, 1 ≤ s →
      s ≤ ((walkers n D done).getD i (0, 0, true)).2.1 →
      ∃ m t, link n D m = false ∧ 0 < t ∧ t < gap n D m ∧
        stepFrom n ((walkers n D done).getD i (0, 0, true)).1 s
          ((walkers n D done).getD i (0, 0, true)).2.2 = fw n (pj n D m) t ∧
        (((walkers n D done).getD i (0, 0, true)).1 = pj n D m ∨
          ((walkers n D done).getD i (0, 0, true)).1 = pj n D (m + 1)) := by
    intro i hi s hs1 hsl
    obtain ⟨m, hm, hdir, hl1', -⟩ := hspec i hi
    have hg2 := fb_gap_two n D hK hd m hm
    have hgl := exc_gap_le n D hK m
    rcases hdir with ⟨hdt, hst⟩ | ⟨hdf, hst⟩
    · refine ⟨m, s, hm, by omega, by omega, ?_, Or.inl hst⟩
      simp only [stepFrom, hdt, hst, ↓reduceIte]
    · refine ⟨m, gap n D m - s, hm, by omega, by omega, ?_, Or.inr hst⟩
      have hPQ := exc_fw_gap n D hK0 m
      simp only [stepFrom, hdf, hst, Bool.false_eq_true, ↓reduceIte]
      rw [← hPQ]
      exact xs_bw_fw n _ _ _ (by omega) (by omega)
  -- the walker moves, by index
  have hmemWM : ∀ q ∈ walkerMoves n (walkers n D done) steps, ∃ i < (walkers n D done).length,
      q = (((walkers n D done).getD i (0, 0, true)).1,
        stepFrom n ((walkers n D done).getD i (0, 0, true)).1 (steps.getD i 0)
          ((walkers n D done).getD i (0, 0, true)).2.2) := by
    intro q hq
    unfold walkerMoves at hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    have hiW : i < (walkers n D done).length := by
      simp only [List.length_zip] at hi; omega
    have hiS : i < steps.length := by rw [hlen]; exact hiW
    refine ⟨i, hiW, ?_⟩
    simp only [List.getElem_zip]
    rw [← exc_getD (walkers n D done) (0, 0, true) i hiW, ← exc_getD steps 0 i hiS]
  -- what a walker move is: a zero move, or a move into a gap
  have hWMC : ∀ q ∈ walkerMoves n (walkers n D done) steps,
      q.1 < n ∧ 0 < D q.1 ∧ (∃ w ∈ walkers n D done, w.1 = q.1) ∧
      (q.2 = q.1 ∨ ∃ m t, link n D m = false ∧ 0 < t ∧ t < gap n D m ∧
        q.2 = fw n (pj n D m) t ∧ (q.1 = pj n D m ∨ q.1 = pj n D (m + 1))) := by
    intro q hq
    obtain ⟨i, hi, rfl⟩ := hmemWM q hq
    have hmem : (walkers n D done).getD i (0, 0, true) ∈ walkers n D done := by
      rw [exc_getD _ _ _ hi]; exact List.getElem_mem _
    refine ⟨(hstD i hi).2, (hstD i hi).1, ⟨_, hmem, rfl⟩, ?_⟩
    dsimp only
    rcases Nat.eq_zero_or_pos (steps.getD i 0) with h0 | h1
    · left; rw [h0, hstep0 i hi]
    · right
      exact hposn i hi _ h1 (hle i)
  -- a walker move into a robot of `D` is a zero move
  have H1 : ∀ q ∈ walkerMoves n (walkers n D done) steps, 0 < D q.2 → q.2 = q.1 := by
    intro q hq hpos2
    obtain ⟨-, -, -, h | ⟨m, t, -, ht0, htg, he, -⟩⟩ := hWMC q hq
    · exact h
    · have := between_empty n D m t ht0 htg
      rw [← he] at this
      omega
  -- on an interior node of a block, `g = A`
  have hinter : ∀ f ∈ firsts n D, ∀ u, 1 ≤ u → u + 2 ≤ bsize n D f →
      g (pj n D (f + u)) = applyMoves D done (pj n D (f + u)) := by
    intro f hf u hu1 hu2
    have hyn := pj_occupied n D hK0 (f + u)
    rw [hsame _ hyn.1, xs_am (applyMoves D done)]
    have hin : ((walkerMoves n (walkers n D done) steps).filter
        fun q => q.2 == pj n D (f + u)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro q hq hqe
      have e : q.2 = pj n D (f + u) := by simpa using hqe
      have h1 := H1 q hq (by rw [e]; exact hyn.2)
      obtain ⟨-, -, ⟨w, hw, hwq⟩, -⟩ := hWMC q hq
      exact hnotst f hf u hu1 hu2 w hw (by rw [hwq, ← h1, e])
    have hout : ((walkerMoves n (walkers n D done) steps).filter
        fun q => q.1 == pj n D (f + u)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro q hq hqe
      have e : q.1 = pj n D (f + u) := by simpa using hqe
      obtain ⟨-, -, ⟨w, hw, hwq⟩, -⟩ := hWMC q hq
      exact hnotst f hf u hu1 hu2 w hw (by rw [hwq, e])
    rw [hin, hout]
    simp
  -- the Tower-Creation moves are interior
  have hshape : ∀ q ∈ done, ∃ f ∈ firsts n D, ∃ s t, q.1 = pj n D (f + s) ∧
      q.2 = pj n D (f + t) ∧ 1 ≤ s ∧ s + 2 ≤ bsize n D f ∧ 2 ≤ t ∧ t + 3 ≤ bsize n D f ∧
      ∀ a, a < bsize n D f → pj n D (f + a) = fw n (pj n D f) a := by
    intro q hq
    obtain ⟨f, s, t, hfK, hfl, hlk, h1, h2, hs, ht, h9, hoff⟩ :=
      tg_shape n k hk hkn hc D hDsum hD q (hsub q hq)
    have hf : f ∈ firsts n D := exc_mem_firsts n D m0 hm0 f hfK hfl
    have hrun := exc_run_pos n D hK (by omega) f (bsize n D f - 1)
      (fun t ht => hlk t (by omega))
    refine ⟨f, hf, s, t, h1, h2, ?_, ?_, ?_, ?_, fun a ha => hrun a (by omega)⟩ <;>
      rcases hoff with ⟨hm, hs', ht' | ht'⟩ | ⟨hm, ⟨hs', ht'⟩ | ⟨hs', ht'⟩⟩ <;> omega
  -- the targets: `g = A` there
  have htgt : ∀ q ∈ done, g q.2 = applyMoves D done q.2 := by
    intro q hq
    obtain ⟨f, hf, s, t, -, h2, -, -, ht2, ht3, -⟩ := hshape q hq
    rw [h2]; exact hinter f hf t (by omega) (by omega)
  -- the neighbours of a target: `g = A` there
  have hfar : ∀ q ∈ done, ∀ o, (o = fw n q.2 1 ∨ o = bw n q.2 1) →
      g o = applyMoves D done o := by
    intro q hq o ho
    obtain ⟨f, hf, s, t, -, h2, -, -, ht2, ht3, hrun⟩ := hshape q hq
    rcases ho with rfl | rfl
    · have e : fw n q.2 1 = pj n D (f + (t + 1)) := by
        rw [h2, hrun t (by omega), hrun (t + 1) (by omega), exuf_fw_fw]
      rw [e]; exact hinter f hf (t + 1) (by omega) (by omega)
    · have e1 : fw n (pj n D f) t = fw n (fw n (pj n D f) (t - 1)) 1 := by
        rw [exuf_fw_fw]; congr 1; omega
      have e : bw n q.2 1 = pj n D (f + (t - 1)) := by
        rw [h2, hrun t (by omega), e1, tg_bw_fw n _ hn1 (exuf_fw_lt _ _ _ hn),
          ← hrun (t - 1) (by omega)]
      rw [e]; exact hinter f hf (t - 1) (by omega) (by omega)
  -- the item (3) witness, occupied in `g`
  have hT3 : ∀ q ∈ done, ∃ o, ((q.1 = fw n q.2 1 ∧ o = bw n q.2 1) ∨
      (q.1 = bw n q.2 1 ∧ o = fw n q.2 1)) ∧ 0 < g o := by
    intro q hq
    obtain ⟨o, ho, hpos'⟩ := T3 q hq
    refine ⟨o, ho, ?_⟩
    rw [hfar q hq o (by rcases ho with ⟨-, h⟩ | ⟨-, h⟩; exact Or.inr h; exact Or.inl h)]
    exact hpos'
  -- no Tower-Creation target is a walker start
  have hnotgt : ∀ w ∈ walkers n D done, applyMoves D done w.1 ≤ D w.1 := by
    intro w hw
    have hnil : (done.filter fun q => q.2 == w.1) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro q hq hqy
      obtain ⟨f, hf, s, t, -, h2, -, -, ht2, ht3, -⟩ := hshape q hq
      have e : q.2 = w.1 := by simpa using hqy
      exact hnotst f hf t (by omega) (by omega) w hw (by rw [← e, h2])
    rw [xs_am, hnil]
    simp
  refine ⟨?_, ?_, hT3⟩
  · intro x hx
    constructor
    · rintro ⟨hg2, hnb⟩
      by_contra hnt
      have hgx := hsame x hx
      rw [xs_am (applyMoves D done)] at hgx
      rcases Nat.eq_zero_or_pos (D x) with hD0 | hDp
      · -- `x` is empty in `D`: two walkers of one gap stand on `x`
        have hAx := hA0 x hD0
        have hout : ((walkerMoves n (walkers n D done) steps).filter
            fun q => q.1 == x) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro q hq hqe
          have e : q.1 = x := by simpa using hqe
          have := (hWMC q hq).2.1
          rw [e, hD0] at this
          omega
        rw [hout, hAx] at hgx
        simp only [List.length_nil, Nat.sub_zero, Nat.zero_add] at hgx
        have hto : ((walkerMoves n (walkers n D done) steps).filter
            fun q => q.2 == x).length = 2 := by omega
        obtain ⟨q0, hq0⟩ := List.exists_mem_of_length_pos
          (show 0 < ((walkerMoves n (walkers n D done) steps).filter
            fun q => q.2 == x).length by omega)
        rw [List.mem_filter] at hq0
        have hq0x : q0.2 = x := by simpa using hq0.2
        obtain ⟨-, hq0D, -, hq0c⟩ := hWMC q0 hq0.1
        obtain ⟨m, t, hm, ht0, htg, hxe, -⟩ : ∃ m t, link n D m = false ∧ 0 < t ∧
            t < gap n D m ∧ x = fw n (pj n D m) t ∧ True := by
          rcases hq0c with h | ⟨m, t, hm, ht0, htg, he, -⟩
          · rw [← h, hq0x, hD0] at hq0D; omega
          · exact ⟨m, t, hm, ht0, htg, by rw [← hq0x, he], trivial⟩
        -- a walker move into the gap interior comes from `pj m` or `pj (m + 1)`
        have hfrom : ∀ q ∈ walkerMoves n (walkers n D done) steps, ∀ t', 0 < t' → t' < gap n D m →
            q.2 = fw n (pj n D m) t' → q.1 = pj n D m ∨ q.1 = pj n D (m + 1) := by
          intro q hq t' ht0' htg' he
          obtain ⟨-, hqD, -, hqc⟩ := hWMC q hq
          rcases hqc with h | ⟨m', t'', hm', ht0'', htg'', he', hdir⟩
          · have := between_empty n D m t' ht0' htg'
            rw [← he, h] at this; omega
          · rw [he] at he'
            obtain ⟨-, hmm⟩ := xs_unique n D hK m m' t' t'' htg' htg'' he'
            have hP : pj n D m = pj n D m' := exc_pj_congr n D _ _ hmm
            have hP1 : pj n D (m + 1) = pj n D (m' + 1) :=
              exc_pj_congr n D _ _ (by rw [Nat.add_mod, hmm, ← Nat.add_mod])
            rw [hP, hP1]; exact hdir
        have hboth : ∀ a b, (∀ q ∈ walkerMoves n (walkers n D done) steps, q.2 = x →
            q.1 = a ∨ q.1 = b) → (a, x) ∈ walkerMoves n (walkers n D done) steps := by
          intro a b hab
          by_contra hnot
          have hnd' : (((walkerMoves n (walkers n D done) steps).filter
              fun q => q.2 == x).map Prod.fst).Nodup :=
            hWMnd.sublist (List.filter_sublist.map Prod.fst)
          have hsubp : (((walkerMoves n (walkers n D done) steps).filter
              fun q => q.2 == x).map Prod.fst).Subperm [b] := by
            apply hnd'.subperm
            intro y hy
            obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hy
            rw [List.mem_filter] at hq
            have e : q.2 = x := by simpa using hq.2
            rcases hab q hq.1 e with h | h
            · exfalso
              have hqe : q = (a, x) := Prod.ext h e
              rw [hqe] at hq
              exact hnot hq.1
            · simp [h]
          have := hsubp.length_le
          simp only [List.length_map, List.length_singleton] at this
          omega
        have hab : ∀ q ∈ walkerMoves n (walkers n D done) steps, q.2 = x →
            q.1 = pj n D m ∨ q.1 = pj n D (m + 1) :=
          fun q hq e => hfrom q hq t ht0 htg (by rw [e, hxe])
        have hPm := hboth _ _ hab
        have hQm := hboth (pj n D (m + 1)) (pj n D m) (fun q hq e => (hab q hq e).symm)
        -- the neighbours of `x` are empty in `g`
        have hPQst : ∀ y, (y = pj n D m ∨ y = pj n D (m + 1)) →
            (y, x) ∈ walkerMoves n (walkers n D done) steps := by
          rintro y (rfl | rfl)
          · exact hPm
          · exact hQm
        have hzero : ∀ y, y < n → y ≠ x → ((∃ t', 0 < t' ∧ t' < gap n D m ∧
            y = fw n (pj n D m) t') ∨ y = pj n D m ∨ y = pj n D (m + 1)) → g y = 0 := by
          intro y hy hyx hcase
          have hin : ((walkerMoves n (walkers n D done) steps).filter fun q => q.2 == y) = [] := by
            apply List.filter_eq_nil_iff.mpr
            intro q hq hqe
            have e : q.2 = y := by simpa using hqe
            have hq1 : q.1 = pj n D m ∨ q.1 = pj n D (m + 1) := by
              rcases hcase with ⟨t', ht0', htg', hye⟩ | hPQ
              · exact hfrom q hq t' ht0' htg' (by rw [e, hye])
              · have hDy : 0 < D y := by
                  rcases hPQ with rfl | rfl <;> exact (pj_occupied n D hK0 _).2
                have h1 := H1 q hq (by rw [e]; exact hDy)
                rw [← h1, e]; exact hPQ
            have := hinjWM q hq _ (hPQst q.1 hq1) rfl
            rw [this] at e
            exact hyx e.symm
          rw [hsame y hy, xs_am (applyMoves D done), hin]
          rcases hcase with ⟨t', ht0', htg', hye⟩ | hPQ
          · have hDy : D y = 0 := by rw [hye]; exact between_empty n D m t' ht0' htg'
            rw [hA0 y hDy]; simp
          · have hmv := hPQst y hPQ
            have hpos1 : 0 < ((walkerMoves n (walkers n D done) steps).filter
                fun q => q.1 == y).length :=
              List.length_pos_of_mem (List.mem_filter.mpr ⟨hmv, by simp⟩)
            obtain ⟨-, -, ⟨w, hw, hwy⟩, -⟩ := hWMC _ hmv
            have hwy' : w.1 = y := hwy
            have h1 := hnotgt w hw
            rw [hwy'] at h1
            have hDy1 := hD.1 y hy
            simp only [List.length_nil, Nat.add_zero]
            omega
        have hxn : x < n := hx
        have hPn := (pj_occupied n D hK0 m).1
        have hgl := exc_gap_le n D hK m
        have hgap2 := fb_gap_two n D hK hd m hm
        have hfwx : g (fw n x 1) = 0 := by
          apply hzero _ (exuf_fw_lt _ _ _ hn) (exuf_fw_ne n x hn1 hxn)
          rw [hxe, exuf_fw_fw]
          rcases Nat.lt_or_ge (t + 1) (gap n D m) with h | h
          · exact Or.inl ⟨t + 1, by omega, h, rfl⟩
          · right; right
            rw [show t + 1 = gap n D m by omega, exc_fw_gap n D hK0 m]
        have hbwx : g (bw n x 1) = 0 := by
          apply hzero _ (by unfold bw; exact Nat.mod_lt _ hn) (exuf_bw_ne n x hn1 hxn)
          have e1 : fw n (pj n D m) t = fw n (fw n (pj n D m) (t - 1)) 1 := by
            rw [exuf_fw_fw]; congr 1; omega
          rw [hxe, e1, tg_bw_fw n _ hn1 (exuf_fw_lt _ _ _ hn)]
          rcases Nat.eq_zero_or_pos (t - 1) with h | h
          · right; left
            rw [h, exuf_fw_zero n _ hPn]
          · exact Or.inl ⟨t - 1, h, by omega, rfl⟩
        rcases hnb with h | h <;> omega
      · -- `x` is a robot of `D`: every walker move into `x` is a zero move from `x`
        have hAx : applyMoves D done x ≤ D x := by
          rw [xs_am]
          have hnil : (done.filter fun q => q.2 == x) = [] := by
            apply List.filter_eq_nil_iff.mpr
            intro q hq hqx
            have e : q.2 = x := by simpa using hqx
            exact hnt ⟨q.1, by rw [← e]; exact hq⟩
          rw [hnil]
          simp
        have hDx1 := hD.1 x hx
        have hmono := exuf_filter_mono (fun q : ℕ × ℕ => q.2 == x) (fun q => q.1 == x)
          (walkerMoves n (walkers n D done) steps) (by
            intro q hq hqx
            have e : q.2 = x := by simpa using hqx
            have h1 := H1 q hq (by rw [e]; exact hDp)
            rw [h1] at e
            simp [e])
        omega
    · rintro ⟨s, hs⟩
      have hgx : g x = 2 := by
        rw [show x = (s, x).2 from rfl, htgt _ hs]
        exact (T1 x hx).2 ⟨s, hs⟩
      refine ⟨hgx, ?_⟩
      obtain ⟨o, ho, hpo⟩ := hT3 _ hs
      rcases ho with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact Or.inr hpo
      · exact Or.inl hpo
  · intro q hq
    obtain ⟨f, hf, s, t, h1, -, hs1, hs2, -, -, -⟩ := hshape q hq
    rw [h1, hinter f hf s hs1 hs2, ← h1]
    exact T2 q hq

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams
