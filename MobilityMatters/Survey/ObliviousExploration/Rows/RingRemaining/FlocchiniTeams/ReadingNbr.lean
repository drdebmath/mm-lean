module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.Rules
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.ReadingBlocks

@[expose] public section

/-!
# every PlaysAt destination is a neighbour

Subtask of hub task 2394 (FlocchiniTeams/Reading.lean, `moveOf_spec`). See the brief.
[Flocchini2013Ring] Algorithmica 65(3) 2013, Set-Up types pp.8-9, Tower-Creation p.15,
Exploration pp.17-18.

Proof.  Set-Up players of types A, B1, B2 and C move the robot on `pj j` to `fw (pj j) 1` or
`bw (pj j) 1` (`nbIso`, `outward`, `nbBlk`, `inward`).  Tower-Creation players (type D, and the
remaining moves `tcRest` of an origin `D`) are pairs of consecutive nodes of a block: `D` has `k`
robots (the moves of a selection keep the count, `nbr_sum`), so by `final_blocks` the
interdistance is `1` and every block has at least `9` robots, and consecutive block robots are on
consecutive nodes (`exc_run_pos`).  Walker pairs are `(stepFrom s t d, stepFrom s (t + 1) d)`.

| Item | Lean | Status | `#print axioms` |
|---|---|---|---|
| every PlaysAt destination is a neighbour | `playsAt_neighbour` | PROVED | propext, Classical.choice, Quot.sound |
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

open MobilityMatters.Assemble.GraphRobots

/-- One further forward step after `t` forward steps equals `t + 1` forward steps from `s`: `fw n (fw n s t) 1 = fw n s (t + 1)`. Used by `nbr_tc` (consecutive block nodes) and `nbr_walker`. -/
theorem nbr_fw_succ (n s t : ℕ) : fw n (fw n s t) 1 = fw n s (t + 1) := by
  unfold fw; rw [Nat.mod_add_mod, Nat.add_assoc]

/-- A backward move `bw n a t` stays below `n`, i.e. is a node of the ring, when `0 < n`. Used by `cast_bw` callers `nbr_bw_succ` and `nbr_bw_fw` to apply `eq_of_cast_eq`. -/
theorem nbr_bw_lt (n a t : ℕ) (hn : 0 < n) : bw n a t < n := Nat.mod_lt _ hn

/-- Backward analogue of `nbr_fw_succ`: `bw n (bw n s t) 1 = bw n s (t + 1)` for `0 < n`. Proved by comparing casts in `ZMod n` with `eq_of_cast_eq`. Used by `nbr_walker` for walkers moving backward. -/
theorem nbr_bw_succ (n s t : ℕ) (hn : 0 < n) : bw n (bw n s t) 1 = bw n s (t + 1) := by
  refine eq_of_cast_eq (nbr_bw_lt n _ 1 hn) (nbr_bw_lt n s (t + 1) hn) ?_
  rw [cast_bw n _ _ hn, cast_bw n _ _ hn, cast_bw n _ _ hn]
  push_cast; ring

theorem nbr_bw_fw (n a : ℕ) (ha : a < n) : bw n (fw n a 1) 1 = a := by
  refine eq_of_cast_eq (nbr_bw_lt n (fw n a 1) 1 (by omega)) ha ?_
  rw [cast_bw n _ _ (by omega), cast_fw]
  ring

theorem nbr_mem_ite {α : Type*} {c : Prop} [Decidable c] {a q : α}
    (h : q ∈ (if c then [a] else [])) : q = a := by
  split_ifs at h <;> simp_all

/-- The total of the origin `D` is the number of robots. -/
theorem nbr_sum (n k : ℕ) (hn : 0 < n) (g D : ℕ → ℕ) (done : List (ℕ × ℕ))
    (hsel : Selection n D done) (hsame : SameOn n g (applyMoves D done))
    (hsum : ∑ z ∈ Finset.range n, g z = k) : ∑ z ∈ Finset.range n, D z = k := by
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
  have h2 : ∑ z ∈ Finset.range n, applyMoves D done z = ∑ z ∈ Finset.range n, g z :=
    Finset.sum_congr rfl (fun z hz => (hsame z (Finset.mem_range.1 hz)).symm)
  rw [hsum] at h2
  omega

/-- Tower-Creation players of a no-towers-final configuration with `k` robots move to a
neighbour. -/
theorem nbr_tc (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k) (D : ℕ → ℕ)
    (hsum : ∑ z ∈ Finset.range n, D z = k) (hD : IsFinal n D) (p : ℕ × ℕ)
    (hp : p ∈ tcPlayers n D) : p.2 = fw n p.1 1 ∨ p.2 = bw n p.1 1 := by
  obtain ⟨hKk, hd, -, -, hbig, -⟩ := final_blocks n k hk hkn hc D hsum hD
  have hK : 2 ≤ kk n D := by omega
  have hKn : kk n D < n := by omega
  obtain ⟨m0, hm0⟩ := fb_exists_false n D hK hKn hd
  unfold tcPlayers at hp
  obtain ⟨f, hf, hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨-, -, r, -, hbs, hall, -⟩ := fb_first_data n D hK m0 hm0 f hf
  have hb9 := hbig f hf
  have hlen : (blockNodes n D f).length = bsize n D f := by simp [blockNodes]
  have hpos := exc_run_pos n D hK (by omega) f r hall
  have hnext : ∀ i, i + 1 < (blockNodes n D f).length →
      (blockNodes n D f).getD (i + 1) 0 = fw n ((blockNodes n D f).getD i 0) 1 := by
    intro i hi
    rw [hlen] at hi
    rw [exc_block_getD n D f (i + 1) hi, exc_block_getD n D f i (by omega),
      hpos (i + 1) (by omega), hpos i (by omega), nbr_fw_succ]
  have hprev : ∀ i, i + 1 < (blockNodes n D f).length →
      (blockNodes n D f).getD i 0 = bw n ((blockNodes n D f).getD (i + 1) 0) 1 := by
    intro i hi
    have hlt : (blockNodes n D f).getD i 0 < n := by
      rw [hlen] at hi
      rw [exc_block_getD n D f i (by omega)]
      exact (pj_occupied n D (by omega) _).1
    rw [hnext i hi, nbr_bw_fw n _ hlt]
  dsimp only at hp
  generalize blockNodes n D f = b at hp hnext hprev hlen
  have hR := hnext (b.length / 2) (by omega)
  have hL := hprev (b.length / 2 - 1) (by omega)
  rw [show b.length / 2 - 1 + 1 = b.length / 2 by omega] at hL
  have hL2 := hprev (b.length / 2 - 2) (by omega)
  rw [show b.length / 2 - 2 + 1 = b.length / 2 - 1 by omega] at hL2
  split_ifs at hp
  all_goals simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.nil_append, List.append_nil] at hp
  all_goals first
    | exact hp.elim
    | (rcases hp with rfl | rfl <;> first | exact Or.inl hR | exact Or.inr hL | exact Or.inr hL2)

theorem nbr_outward (n : ℕ) (g : ℕ → ℕ) (j : ℕ) :
    outward n g j = fw n (pj n g j) 1 ∨ outward n g j = bw n (pj n g j) 1 := by
  unfold outward; split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem nbr_inward (n : ℕ) (g : ℕ → ℕ) (j : ℕ) :
    inward n g j = fw n (pj n g j) 1 ∨ inward n g j = bw n (pj n g j) 1 := by
  unfold inward; split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem nbr_nbIso (n : ℕ) (g : ℕ → ℕ) (j : ℕ) (q : ℕ × ℕ × ℕ) (hq : q ∈ nbIso n g j) :
    q.2.2 = fw n (pj n g j) 1 ∨ q.2.2 = bw n (pj n g j) 1 := by
  unfold nbIso at hq
  rcases List.mem_append.mp hq with h | h
  · rw [nbr_mem_ite h]; exact Or.inl rfl
  · rw [nbr_mem_ite h]; exact Or.inr rfl

theorem nbr_nbBlk (n : ℕ) (g : ℕ → ℕ) (j : ℕ) (q : ℕ × ℕ × ℕ) (hq : q ∈ nbBlk n g j) :
    q.2.2 = fw n (pj n g j) 1 ∨ q.2.2 = bw n (pj n g j) 1 := by
  unfold nbBlk at hq
  rcases List.mem_append.mp hq with h | h
  · rw [nbr_mem_ite h]; exact Or.inl rfl
  · rw [nbr_mem_ite h]; exact Or.inr rfl

/-- Set-Up players move to a neighbour. -/
theorem nbr_setup (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k) (g : ℕ → ℕ)
    (hsum : ∑ z ∈ Finset.range n, g z = k) (hfree : ∀ z < n, g z ≤ 1) (x y : ℕ)
    (h : (x, y) ∈ setupPlayers n g) : y = fw n x 1 ∨ y = bw n x 1 := by
  unfold setupPlayers at h
  cases hkd : kind n g <;> rw [hkd] at h <;> dsimp only at h
  · -- type A
    dsimp only [playersA] at h
    obtain ⟨j, -, h⟩ := List.mem_flatMap.mp h
    obtain ⟨q, hq, hqe⟩ := List.mem_map.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hqe
    exact nbr_nbIso n g j q (List.mem_of_mem_filter hq)
  · -- type B1
    dsimp only [playersB1] at h
    split_ifs at h
    all_goals
      obtain ⟨j, -, hqe⟩ := List.mem_map.mp h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hqe
      exact nbr_outward n g j
  · -- type B2
    dsimp only [playersB2] at h
    obtain ⟨a, ha, hqe⟩ := List.mem_map.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hqe
    have ha2 := List.mem_of_mem_filter (List.mem_of_mem_filter ha)
    obtain ⟨j, -, hj⟩ := List.mem_flatMap.mp ha2
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hj
    exact nbr_nbBlk n g j q (List.mem_of_mem_filter hq)
  · -- type C
    dsimp only [playersC] at h
    obtain ⟨j, -, hqe⟩ := List.mem_map.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hqe
    exact nbr_inward n g j
  · -- type D
    exact nbr_tc n k hk hkn hc g hsum ⟨hfree, hkd⟩ (x, y) h

/-- Walker pairs are neighbours. -/
theorem nbr_walker (n : ℕ) (hn : 0 < n) (W : List (ℕ × ℕ × Bool)) (steps : List ℕ) (x y : ℕ)
    (h : (x, y) ∈ walkerPlayers n W steps) : y = fw n x 1 ∨ y = bw n x 1 := by
  unfold walkerPlayers at h
  obtain ⟨⟨⟨s, L, d⟩, t⟩, -, hqe⟩ := List.mem_map.mp h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hqe
  cases d
  · simp only [stepFrom, Bool.false_eq_true, ↓reduceIte]
    exact Or.inr (nbr_bw_succ n s t hn).symm
  · simp only [stepFrom, ↓reduceIte]
    exact Or.inl (nbr_fw_succ n s t).symm

theorem playsAt_neighbour (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (g : ℕ → ℕ) (hsum : ∑ z ∈ Finset.range n, g z = k) (x y : ℕ) (hx : x < n)
    (h : PlaysAt n g x y) : y = fw n x 1 ∨ y = bw n x 1 := by
  have hn : 0 < n := by omega
  unfold PlaysAt at h
  split_ifs at h with hfree
  · exact nbr_setup n k hk hkn hc g hsum hfree x y h
  · rcases h with ⟨D, done, ⟨hfin, hsel, hsame⟩, hmem⟩ | ⟨D, done, steps, -, hmem⟩
    · have hD := nbr_sum n k hn g D done hsel hsame hsum
      unfold tcRest at hmem
      exact nbr_tc n k hk hkn hc D hD hfin (x, y) (List.mem_of_mem_filter hmem)
    · exact nbr_walker n hn _ steps x y hmem

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams
