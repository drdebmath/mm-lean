module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.Rules
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.TowersEXDisjEXCount

@[expose] public section

/-!
# Exploration: the walkers start on distinct robots of the towers-completed configuration

Subtask of hub task 2496 (FlocchiniTeams/ExploreRound.lean), [Flocchini2013Ring] Algorithmica 65(3)
2013, Sec. 3.4 pp.17-18 (Exploration phase), Theorem 3.3.

Proof.  With `∑ D = k` (`hsum`), `final_blocks` gives `kk n D = k`, interdistance `1`, one or two
blocks of at least `k / 2 ≥ 9` robots, one block when `k` is odd.  Every walker starts at a border
robot `pj (f)` or `pj (f + bsize f - 1)` of a block `f` (`txc_walkers` for even `k`,
`es_walkers_odd` for odd `k`).  A border robot is a robot of `D`, and no move of `done` leaves it:
the Tower-Creation sources sit at offsets `m/2` or `m/2 - 1` of a block of size `m ≥ 9`
(`tg_shape`), and positions in blocks are determined by block and offset (`txc_off_eq`); so
`applyMoves D done ≥ 1` there (`txc_am_ge`).  The walkers start at distinct nodes: one walker for
odd `k`; for even `k` the list is `[last f, first f]` (one block) or
`[last f1, first f2, last f2, first f1]` (two blocks), distinct by `txc_off_eq`.  Hence at most one
walker starts on any node (`es_filter_le_one`), and only on a node where `applyMoves D done ≥ 1`.

| Item | Lean | Status | `#print axioms` |
|---|---|---|---|
| at most `applyMoves D done x` walkers start on the node `x` | `ex_starts_le` | PROVED | propext, Classical.choice, Quot.sound |
| distinct images: at most one entry maps to `x` | `es_filter_le_one` | PROVED | propext, Classical.choice, Quot.sound |
| the odd-branch walker starts at a border robot | `es_walkers_odd` | PROVED | propext, Classical.choice, Quot.sound |
| the odd branch has one walker | `es_walkers_odd_length` | PROVED | propext, Classical.choice, Quot.sound |
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

open MobilityMatters.Assemble.GraphRobots

/-- If the images of a list under `f` are distinct, at most one entry maps to `x`. -/
theorem es_filter_le_one {α : Type*} (f : α → ℕ) (x : ℕ) :
    ∀ l : List α, (l.map f).Nodup → (l.filter fun q => f q == x).length ≤ 1
  | [], _ => by simp
  | a :: l, h => by
    rw [List.map_cons, List.nodup_cons] at h
    by_cases hx : f a = x
    · have e : (l.filter fun q => f q == x) = [] := List.filter_eq_nil_iff.mpr (fun q hq => by
        have : f q ≠ x := fun e => h.1 (List.mem_map.mpr ⟨q, hq, e.trans hx.symm⟩)
        simpa using this)
      simp [hx, e]
    · have e : ((a :: l).filter fun q => f q == x) = l.filter fun q => f q == x := by
        simp [hx]
      rw [e]; exact es_filter_le_one f x l h.2

/-- The walker of the odd branch starts at the first or the last robot of the block. -/
theorem es_walkers_odd (n : ℕ) (D : ℕ → ℕ) (done : List (ℕ × ℕ)) (ho : kk n D % 2 = 1)
    (hne : 1 ≤ (firsts n D).length) (w : ℕ × ℕ × Bool) (hw : w ∈ walkers n D done) :
    ∃ f ∈ firsts n D, w.1 = pj n D f ∨ w.1 = pj n D (f + (bsize n D f - 1)) := by
  have hfm : (firsts n D).getD 0 0 ∈ firsts n D := by
    rw [exc_getD _ _ _ (by omega)]; exact List.getElem_mem _
  have hpos : ∀ f, 0 < bsize n D f := fun f => by unfold bsize; omega
  have hlen : ∀ f, (blockNodes n D f).length = bsize n D f := fun f => by simp [blockNodes]
  refine ⟨_, hfm, ?_⟩
  unfold walkers at hw
  simp only [ho, ↓reduceIte] at hw
  split_ifs at hw <;> rw [List.mem_singleton] at hw <;> rw [hw] <;> dsimp only <;> (try rw [hlen])
  · exact Or.inr (exc_block_getD n D _ _ (by have := hpos ((firsts n D).getD 0 0); omega))
  · exact Or.inl (by rw [exc_block_getD n D _ 0 (hpos _), Nat.add_zero])

/-- The walker list of the odd branch has one entry. -/
theorem es_walkers_odd_length (n : ℕ) (D : ℕ → ℕ) (done : List (ℕ × ℕ)) (ho : kk n D % 2 = 1) :
    (walkers n D done).length = 1 := by
  unfold walkers
  simp only [ho, ↓reduceIte]
  split_ifs <;> rfl

theorem ex_starts_le (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (D : ℕ → ℕ) (done : List (ℕ × ℕ)) (steps : List ℕ) (c : Fin k → ZMod n)
    (hex : EXFrom n (cfgOf c) D done steps)
    (hsum : (∑ z ∈ Finset.range n, D z) = k) (x : ℕ) (hx : x < n) :
    ((walkers n D done).filter fun q => q.1 == x).length ≤ applyMoves D done x := by
  clear hx
  obtain ⟨hD, ⟨hsub, -⟩, -, -, -, -⟩ := hex
  obtain ⟨hKk, hd, hl1, hl2, hbig, hone⟩ := final_blocks n k hk hkn hc D hsum hD
  have hK : 2 ≤ kk n D := by omega
  have hK0 : 0 < kk n D := by omega
  obtain ⟨m0, hm0⟩ := fb_exists_false n D hK (by omega) hd
  have hb9 : ∀ f ∈ firsts n D, 9 ≤ bsize n D f := fun f hf => by have := hbig f hf; omega
  have hpos : ∀ f, 0 < bsize n D f := fun f => by unfold bsize; omega
  have hlen : ∀ f, (blockNodes n D f).length = bsize n D f := fun f => by simp [blockNodes]
  -- a border robot of a block is a robot of `D` that no Tower-Creation move leaves
  have hborder : ∀ f ∈ firsts n D, ∀ a, (a = 0 ∨ a = bsize n D f - 1) →
      1 ≤ applyMoves D done (pj n D (f + a)) := by
    intro f hf a ha
    have hocc : 0 < D (pj n D (f + a)) := ((tcr_mem_occ n D _).mp (tcr_pj_mem n D _ hK0)).2
    have hge := txc_am_ge D done (pj n D (f + a)) (by
      intro q hq he
      obtain ⟨f', s, t, hfK', hfl', -, hq1, -, hs, -, -, hsh⟩ :=
        tg_shape n k hk hkn hc D hsum hD q (hsub.subset hq)
      have hf' : f' ∈ firsts n D := exc_mem_firsts n D m0 hm0 f' hfK' hfl'
      rw [hq1] at he
      have hf9 := hb9 f hf
      obtain ⟨rfl, h2⟩ := txc_off_eq n D hK m0 hm0 f' f s a hf' hf hs (by omega)
        (txc_pj_mod n D hK0 _ _ he)
      omega)
    omega
  -- distinct block positions are distinct nodes
  have hdist : ∀ f ∈ firsts n D, ∀ f' ∈ firsts n D, ∀ a b, a < bsize n D f →
      b < bsize n D f' → (f ≠ f' ∨ a ≠ b) → pj n D (f + a) ≠ pj n D (f' + b) := by
    intro f hf f' hf' a b ha hb hne he
    obtain ⟨h1, h2⟩ := txc_off_eq n D hK m0 hm0 f f' a b hf hf' ha hb (txc_pj_mod n D hK0 _ _ he)
    rcases hne with h | h
    · exact h h1
    · exact h h2
  -- every walker starts at a border robot
  have hstart : ∀ w ∈ walkers n D done, ∃ f ∈ firsts n D,
      w.1 = pj n D f ∨ w.1 = pj n D (f + (bsize n D f - 1)) := by
    intro w hw
    by_cases ho : kk n D % 2 = 1
    · exact es_walkers_odd n D done ho hl1 w hw
    · exact txc_walkers n D done ho w hw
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
        rw [e, hlen, exc_block_getD n D f (bsize n D f - 1) (by omega), exc_block_getD n D f 0 (by omega)]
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
        rw [e, hlen, hlen, exc_block_getD n D f1 (bsize n D f1 - 1) (by omega), exc_block_getD n D f1 0 (by omega),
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
  -- conclusion
  have hle1 := es_filter_le_one Prod.fst x (walkers n D done) hnodup
  rcases Nat.eq_zero_or_pos ((walkers n D done).filter fun q => q.1 == x).length with h0 | hp
  · rw [h0]; exact Nat.zero_le _
  · obtain ⟨w, hw⟩ := List.exists_mem_of_length_pos hp
    rw [List.mem_filter] at hw
    obtain ⟨hw, hwx⟩ := hw
    have hwx' : w.1 = x := by simpa using hwx
    obtain ⟨f, hf, h | h⟩ := hstart w hw
    · have := hborder f hf 0 (Or.inl rfl)
      rw [Nat.add_zero, ← h, hwx'] at this
      omega
    · have := hborder f hf _ (Or.inr rfl)
      rw [← h, hwx'] at this
      omega

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams
