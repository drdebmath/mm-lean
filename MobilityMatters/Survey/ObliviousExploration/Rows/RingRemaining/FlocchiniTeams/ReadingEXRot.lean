module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.Rules
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.ReadingTCRot
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.TowersEXMass

@[expose] public section

/-!
# Exploration readings commute with rotations

Subtask of hub task 2394 (FlocchiniTeams/Reading.lean, `moveOf_spec`). See the brief.
[Flocchini2013Ring] Algorithmica 65(3) 2013, Section 3: Tower-Creation p.15, Exploration pp.17-18.
Statement with the cap `g z ≤ 2` added by the coordinator ruling of 4 Dec 2026 (the uncapped
statement is false: counterexample `n = 24`, `k = 17` in the task notes).

Proof.  An origin `D` (moves `done`, walker steps `steps`) of `g` has `k` robots
(`tc_ex_origin_mass`, which needs the cap), so by `final_blocks` it has one block for odd `k`, at most
two blocks, each of at least `k / 2 ≥ 9` robots.  The rotated origin is `D' z = D (fw n r z)`; as in
`tcRot_back` its selection `done'` is the duplicate-free list of the Tower-Creation players of `D'`
whose rotated pair lies in `done` (a permutation of `done` moved back by `r`), so no Tower-Creation
move remains.  The first robots of the blocks of `D'` are those of `D` shifted by the index shift `s`
of `setupRot_shift` (`F1`, `F2` in `exRot_walkers`), and the blocks of `D'` are those of `D` moved back
by `r`.  Hence the walkers of `D'`, moved by `r`, are the walkers of `D` listed from another block:
for odd `k` the same single walker (the start, the length mod `n` and the test on `done` are rotation
invariant: `exRot_W1_rot`); for even `k` with one block the same pair, with two blocks the same four
walkers possibly rotated by two (`exRot_W2_rot`).  The steps are rotated the same way
(`steps.rotate m`): the step bounds, the walker moves (a rotated permutation, `exRot_moves`, counted by
`exRot_cnt`) and the walker players (`exRot_players`) follow.  The converse applies this to the
inverse rotation `n - r % n` (`tcRot_inv`, `tcRot_sum`).

| Item | Lean | Status | `#print axioms` |
|---|---|---|---|
| Exploration readings commute with rotations | `ex_rot` | PROVED from `tc_ex_origin_mass` | propext, Classical.choice, Quot.sound |
| one direction, for any rotation | `exRot_back` | PROVED from `tc_ex_origin_mass` | as `ex_rot` |
| the walkers of the rotated origin | `exRot_walkers` | PROVED | propext, Classical.choice, Quot.sound |
| steps, moves, players under a rotation | `exRot_bound`, `exRot_moves`, `exRot_players` | PROVED | propext, Classical.choice, Quot.sound |
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

open MobilityMatters.Assemble.GraphRobots

/-- A walker `(start, length, forward?)` rotated by `r`. -/
def exRotW (n r : ℕ) (w : ℕ × ℕ × Bool) : ℕ × ℕ × Bool := (fw n r w.1, w.2.1, w.2.2)

/-- The walker of odd `k`, read from the block `b`; `c`: the second central move was made. -/
def exW1 (n : ℕ) (b : List ℕ) (c : Bool) : List (ℕ × ℕ × Bool) :=
  let m := b.length
  let first := b.getD 0 0
  let last := b.getD (m - 1) 0
  if c then [(last, (first + 2 * n - 1 - last) % n, true)]
  else [(first, (first + 2 * n - last - 1) % n, false)]

/-- The two walkers of even `k` between the blocks `A` and `B`. -/
def exW2 (n : ℕ) (A B : List ℕ) : List (ℕ × ℕ × Bool) :=
  let lo := bw n (A.getD (A.length - 1) 0) 1
  let hi := fw n (B.getD 0 0) 1
  let L := (hi + n - lo) % n - 1
  [(A.getD (A.length - 1) 0, (L - 1) / 2, true), (B.getD 0 0, (L - 1) / 2, false)]

/-- When `h : kk n g % 2 = 1`, so the number of occupied nodes is odd, `walkers n g done` is the single `exW1` walker for the block `blockNodes n g ((firsts n g).getD 0 0)` — the block of the first entry of `firsts n g`, defaulting to `0`. The boolean argument is whether `done` contains the central pair of that block, at positions `(blockNodes n g ((firsts n g).getD 0 0)).length / 2` and one more. -/
theorem exRot_walkers_odd (n : ℕ) (g : ℕ → ℕ) (done : List (ℕ × ℕ)) (h : kk n g % 2 = 1) :
    walkers n g done = exW1 n (blockNodes n g ((firsts n g).getD 0 0))
      (done.contains ((blockNodes n g ((firsts n g).getD 0 0)).getD
        ((blockNodes n g ((firsts n g).getD 0 0)).length / 2) 0,
        (blockNodes n g ((firsts n g).getD 0 0)).getD
        ((blockNodes n g ((firsts n g).getD 0 0)).length / 2 + 1) 0)) := by
  unfold walkers; simp only [h, ↓reduceIte]; rfl

/-- When `h : ¬ kk n g % 2 = 1`, so the number of occupied nodes is not odd, `walkers n g done` is the `flatMap` over `List.range (firsts n g).length` of `exW2` applied to each block `blockNodes n g ((firsts n g).getD i 0)` and the next block cyclically, `blockNodes n g ((firsts n g).getD ((i + 1) % (firsts n g).length) 0)`. -/
theorem exRot_walkers_even (n : ℕ) (g : ℕ → ℕ) (done : List (ℕ × ℕ)) (h : ¬ kk n g % 2 = 1) :
    walkers n g done = (List.range (firsts n g).length).flatMap fun i =>
      exW2 n (blockNodes n g ((firsts n g).getD i 0))
        (blockNodes n g ((firsts n g).getD ((i + 1) % (firsts n g).length) 0)) := by
  unfold walkers; simp only [h, ↓reduceIte]; rfl

/-- The odd case with a single first: under `h : kk n g % 2 = 1` and `ha : firsts n g = [a]`, `walkers n g done` is `exW1 n (blockNodes n g a) c`, where `c` tests whether `done` contains the central pair of `blockNodes n g a`, at positions `(blockNodes n g a).length / 2` and one more. -/
theorem exRot_walk_odd (n : ℕ) (g : ℕ → ℕ) (done : List (ℕ × ℕ)) (h : kk n g % 2 = 1) (a : ℕ)
    (ha : firsts n g = [a]) :
    walkers n g done = exW1 n (blockNodes n g a)
      (done.contains ((blockNodes n g a).getD ((blockNodes n g a).length / 2) 0,
        (blockNodes n g a).getD ((blockNodes n g a).length / 2 + 1) 0)) := by
  rw [exRot_walkers_odd n g done h, ha]; rfl

/-- The non-odd case with a single first: under `h : ¬ kk n g % 2 = 1` and `ha : firsts n g = [a]`, `walkers n g done` is the one `exW2` term for the block `blockNodes n g a` paired cyclically with itself. -/
theorem exRot_walk_one (n : ℕ) (g : ℕ → ℕ) (done : List (ℕ × ℕ)) (h : ¬ kk n g % 2 = 1) (a : ℕ)
    (ha : firsts n g = [a]) :
    walkers n g done = exW2 n (blockNodes n g a) (blockNodes n g a) := by
  rw [exRot_walkers_even n g done h, ha]
  simp [List.range_succ]

/-- The non-odd case with two firsts: under `h : ¬ kk n g % 2 = 1` and `ha : firsts n g = [a, b]`, `walkers n g done` is `exW2 n (blockNodes n g a) (blockNodes n g b)` concatenated with `exW2 n (blockNodes n g b) (blockNodes n g a)`. -/
theorem exRot_walk_two (n : ℕ) (g : ℕ → ℕ) (done : List (ℕ × ℕ)) (h : ¬ kk n g % 2 = 1) (a b : ℕ)
    (ha : firsts n g = [a, b]) :
    walkers n g done = exW2 n (blockNodes n g a) (blockNodes n g b) ++
      exW2 n (blockNodes n g b) (blockNodes n g a) := by
  rw [exRot_walkers_even n g done h, ha]
  simp [List.range_succ]

/-! ### Bounds -/

/-- For `hn : 0 < n`, every index `j` gives `pj n g j < n`. Here `pj n g j` is `(occ n g).getD (j % kk n g) 0`, where `occ n g` lists nodes `x` with `0 < g x` below `n`; an out-of-range lookup defaults to `0`, which is below `n` by `hn`. -/
theorem exRot_pj_lt (n : ℕ) (g : ℕ → ℕ) (hn : 0 < n) (j : ℕ) : pj n g j < n := by
  unfold pj
  rw [List.getD_eq_getElem?_getD]
  rcases h : (occ n g)[j % kk n g]? with _ | z
  · simpa using hn
  · have := List.mem_of_getElem? h
    unfold occ at this
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at this
    simpa using this.1

/-- For `hn : 0 < n`, every node `z` in `blockNodes n g f` satisfies `z < n`. The block `blockNodes n g f` consists of values `pj n g (f + t)` for `t` in its range, so this follows from `exRot_pj_lt`. -/
theorem exRot_bn_lt (n : ℕ) (g : ℕ → ℕ) (hn : 0 < n) (f : ℕ) : ∀ z ∈ blockNodes n g f, z < n := by
  intro z hz
  unfold blockNodes at hz
  obtain ⟨t, -, rfl⟩ := List.mem_map.mp hz
  exact exRot_pj_lt n g hn _

/-- If `hn : 0 < n` and `hb : ∀ z ∈ b, z < n`, then `b.getD i 0 < n` for every index `i`: an in-range entry satisfies `hb`, and an out-of-range lookup defaults to `0`. -/
theorem exRot_getD_lt (n : ℕ) (hn : 0 < n) (b : List ℕ) (hb : ∀ z ∈ b, z < n) (i : ℕ) :
    b.getD i 0 < n := by
  rw [List.getD_eq_getElem?_getD]
  rcases h : b[i]? with _ | z
  · simpa using hn
  · simpa using hb z (List.mem_of_getElem? h)

/-- If `hn : 0 < n` and `hb : ∀ z ∈ b, z < n`, then every walker `w ∈ exW1 n b c` has start `w.1 < n`. The start is `b.getD 0 0` when `c` is `false` and `b.getD (b.length - 1) 0` when `c` is `true`, so both cases follow from `exRot_getD_lt`. -/
theorem exRot_W1_lt (n : ℕ) (hn : 0 < n) (b : List ℕ) (hb : ∀ z ∈ b, z < n) (c : Bool) :
    ∀ w ∈ exW1 n b c, w.1 < n := by
  intro w hw
  unfold exW1 at hw
  dsimp only at hw
  split at hw <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hw <;> subst hw <;>
    exact exRot_getD_lt n hn b hb _

/-- If `hn : 0 < n`, `hA : ∀ z ∈ A, z < n` and `hB : ∀ z ∈ B, z < n`, then every walker `w ∈ exW2 n A B` has start `w.1 < n`: the two starts are `A.getD (A.length - 1) 0` and `B.getD 0 0`, bounded by `exRot_getD_lt` from `hA` and `hB`. -/
theorem exRot_W2_lt (n : ℕ) (hn : 0 < n) (A B : List ℕ) (hA : ∀ z ∈ A, z < n)
    (hB : ∀ z ∈ B, z < n) : ∀ w ∈ exW2 n A B, w.1 < n := by
  intro w hw
  unfold exW2 at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact exRot_getD_lt n hn A hA _
  · exact exRot_getD_lt n hn B hB _

/-! ### Distances -/

/-- Rotating both endpoints by `r` does not change the forward cyclic distance: with `[NeZero n]`, `hb : b < n` and `_ha : a < n`, `(fw n r a + n - fw n r b) % n = (a + n - b) % n`, where `fw n r x = (x + r) % n`. -/
theorem exRot_dist (n : ℕ) [NeZero n] (r a b : ℕ) (_ha : a < n) (hb : b < n) :
    (fw n r a + n - fw n r b) % n = (a + n - b) % n := by
  have h2 := sRot_fw_lt n r b
  apply (ZMod.natCast_eq_natCast_iff' _ _ _).1
  rw [Nat.cast_sub (show fw n r b ≤ fw n r a + n by omega), Nat.cast_sub (show b ≤ a + n by omega)]
  simp only [Nat.cast_add, ZMod.natCast_self, sRot_fw_cast]
  ring

/-- The `2 * n - 1` version of rotation invariance for distances: with `[NeZero n]`, `ha : a < n` and `hb : b < n`, `(fw n r a + 2 * n - 1 - fw n r b) % n = (a + 2 * n - 1 - b) % n`, where `fw n r x = (x + r) % n`. -/
theorem exRot_d2 (n : ℕ) [NeZero n] (r a b : ℕ) (ha : a < n) (hb : b < n) :
    (fw n r a + 2 * n - 1 - fw n r b) % n = (a + 2 * n - 1 - b) % n := by
  have h1 := sRot_fw_lt n r a
  have h2 := sRot_fw_lt n r b
  apply (ZMod.natCast_eq_natCast_iff' _ _ _).1
  rw [Nat.cast_sub (show fw n r b ≤ fw n r a + 2 * n - 1 by omega),
    Nat.cast_sub (show 1 ≤ fw n r a + 2 * n by omega),
    Nat.cast_sub (show b ≤ a + 2 * n - 1 by omega), Nat.cast_sub (show 1 ≤ a + 2 * n by omega)]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_self, sRot_fw_cast,
    Nat.cast_one]
  ring

theorem exRot_d3 (n : ℕ) [NeZero n] (r a b : ℕ) (ha : a < n) (hb : b < n) :
    (fw n r a + 2 * n - fw n r b - 1) % n = (a + 2 * n - b - 1) % n := by
  have h1 := sRot_fw_lt n r a
  have h2 := sRot_fw_lt n r b
  apply (ZMod.natCast_eq_natCast_iff' _ _ _).1
  rw [Nat.cast_sub (show 1 ≤ fw n r a + 2 * n - fw n r b by omega),
    Nat.cast_sub (show fw n r b ≤ fw n r a + 2 * n by omega),
    Nat.cast_sub (show 1 ≤ a + 2 * n - b by omega), Nat.cast_sub (show b ≤ a + 2 * n by omega)]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_self, sRot_fw_cast,
    Nat.cast_one]
  ring

/-! ### The walkers under the rotation -/

theorem exRot_W1_rot (n : ℕ) [NeZero n] (r : ℕ) (b : List ℕ) (hb : ∀ z ∈ b, z < n)
    (h0 : 0 < b.length) (c : Bool) :
    (exW1 n b c).map (exRotW n r) = exW1 n (b.map (fw n r)) c := by
  have h1 := exRot_getD_lt n (NeZero.pos n) b hb 0
  have h2 := exRot_getD_lt n (NeZero.pos n) b hb (b.length - 1)
  dsimp only [exW1]
  simp only [List.length_map]
  rw [sRot_getD_map _ _ _ h0, sRot_getD_map _ _ _ (by omega : b.length - 1 < b.length)]
  split <;> simp only [List.map_cons, List.map_nil, exRotW]
  · rw [exRot_d2 n r _ _ h1 h2]
  · rw [exRot_d3 n r _ _ h1 h2]

theorem exRot_W2_rot (n : ℕ) [NeZero n] (r : ℕ) (A B : List ℕ) (hA : 0 < A.length)
    (hB : 0 < B.length) :
    (exW2 n A B).map (exRotW n r) = exW2 n (A.map (fw n r)) (B.map (fw n r)) := by
  dsimp only [exW2]
  simp only [List.length_map, List.map_cons, List.map_nil, exRotW]
  rw [sRot_getD_map _ _ _ (by omega : A.length - 1 < A.length), sRot_getD_map _ _ _ hB,
    ← sRot_rot_fw, ← sRot_rot_bw,
    exRot_dist n r _ _ (sRot_fw_lt n _ _) (sRot_bw_lt n _ _)]

theorem exRot_len12 (l : List ℕ) (h1 : 1 ≤ l.length) (h2 : l.length ≤ 2) :
    (∃ a, l = [a]) ∨ ∃ a b, l = [a, b] := by
  match l, h1, h2 with
  | [a], _, _ => exact Or.inl ⟨a, rfl⟩
  | [a, b], _, _ => exact Or.inr ⟨a, b, rfl⟩
  | [], h, _ => simp at h
  | _ :: _ :: _ :: _, _, h => simp at h

/-- The walkers of the rotated origin are those of the origin, moved back by `r` and listed from
another block. -/
theorem exRot_walkers (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (D : ℕ → ℕ) (r : ℕ) (hsumD : ∑ z ∈ Finset.range n, D z = k) (hfin : IsFinal n D)
    (hfin' : IsFinal n (fun z => D (fw n r z))) (done done' : List (ℕ × ℕ))
    (hdone : ∀ x y, x < n → y < n → ((x, y) ∈ done' ↔ (fw n r x, fw n r y) ∈ done)) :
    (∃ m, (walkers n (fun z => D (fw n r z)) done').map (exRotW n r) =
        (walkers n D done).rotate m) ∧
      ∀ w ∈ walkers n (fun z => D (fw n r z)) done', w.1 < n := by
  have hn : 0 < n := by omega
  have : NeZero n := ⟨by omega⟩
  have hfb := final_blocks n k hk hkn hc D hsumD hfin
  have hsumD' : ∑ z ∈ Finset.range n, D (fw n r z) = k := (tcRot_sum n D r).trans hsumD
  have hfb' := final_blocks n k hk hkn hc _ hsumD' hfin'
  have hk0 : 0 < kk n D := by rw [hfb.1]; omega
  obtain ⟨hK, s, hS⟩ := setupRot_shift n D r hn hk0
  have F1 : ∀ f' ∈ firsts n (fun z => D (fw n r z)), (f' + s) % kk n D ∈ firsts n D ∧
      (blockNodes n (fun z => D (fw n r z)) f').map (fw n r) =
        blockNodes n D ((f' + s) % kk n D) := by
    intro f' hf'
    simp only [firsts, robots, List.mem_filter, List.mem_range, beq_iff_eq] at hf' ⊢
    have e := setupRot_firstOf n D r hn hk0 hK s hS f'
    rw [hf'.2] at e
    refine ⟨⟨Nat.mod_lt _ hk0, ?_⟩, ?_⟩
    · rw [sRot_firstOf_congr n D _ (f' + s) (Nat.mod_mod _ _), ← e]
    · rw [sRot_blockNodes_rot n D r hn hk0 hK s hS,
        sRot_blockNodes_congr n D _ _ (Nat.mod_mod _ _).symm]
  have F2 : ∀ f ∈ firsts n D, ∃ f' ∈ firsts n (fun z => D (fw n r z)), (f' + s) % kk n D = f := by
    intro f hf
    simp only [firsts, robots, List.mem_filter, List.mem_range, beq_iff_eq] at hf
    obtain ⟨j', _, hj'e⟩ := sRot_shift_surj (kk n D) s f hk0 hf.1
    have e1 := setupRot_firstOf n D r hn hk0 hK s hS j'
    have e2 : firstOf n D (j' + s) = f := by
      rw [sRot_firstOf_congr n D (j' + s) f (by rw [hj'e, Nat.mod_eq_of_lt hf.1]), hf.2]
    rw [e2] at e1
    refine ⟨firstOf n (fun z => D (fw n r z)) j', ?_, e1⟩
    simp only [firsts, robots, List.mem_filter, List.mem_range, beq_iff_eq]
    have hlt := setupRot_firstOf_lt n D r hn hk0 hK s hS j'
    refine ⟨by rw [hK]; exact hlt, ?_⟩
    have e3 := setupRot_firstOf n D r hn hk0 hK s hS (firstOf n (fun z => D (fw n r z)) j')
    rw [sRot_firstOf_congr n D _ f (by rw [e1, Nat.mod_eq_of_lt hf.1]), hf.2, ← e1] at e3
    exact sRot_mod_inj _ s _ _ (setupRot_firstOf_lt n D r hn hk0 hK s hS _) hlt e3
  have hlt' : ∀ f' ∈ firsts n (fun z => D (fw n r z)), f' < kk n D := by
    intro f' hf'
    simp only [firsts, robots, List.mem_filter, List.mem_range, beq_iff_eq] at hf'
    rw [← hK]; exact hf'.1
  have hnd : (firsts n D).Nodup := List.Nodup.filter _ List.nodup_range
  have hnd' : (firsts n (fun z => D (fw n r z))).Nodup := List.Nodup.filter _ List.nodup_range
  have hlen3 : ∀ f ∈ firsts n D, 3 ≤ (blockNodes n D f).length := by
    intro f hf
    have := hfb.2.2.2.2.1 f hf
    simp only [blockNodes, List.length_map, List.length_range]
    omega
  have hpos' : ∀ f' ∈ firsts n (fun z => D (fw n r z)),
      3 ≤ (blockNodes n (fun z => D (fw n r z)) f').length := by
    intro f' hf'
    have := hlen3 _ (F1 f' hf').1
    rw [← (F1 f' hf').2, List.length_map] at this
    exact this
  have hbl := fun f => exRot_bn_lt n D hn f
  have hbl' := fun f => exRot_bn_lt n (fun z => D (fw n r z)) hn f
  have hpar : kk n (fun z => D (fw n r z)) % 2 = kk n D % 2 := by rw [hK]
  by_cases hodd : kk n D % 2 = 1
  · have h1 := hfb.2.2.2.2.2 (by rw [← hfb.1]; exact hodd)
    have h1' := hfb'.2.2.2.2.2 (by rw [← hfb.1]; exact hodd)
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.1 h1
    obtain ⟨a', ha'⟩ := List.length_eq_one_iff.1 h1'
    have ma' : a' ∈ firsts n (fun z => D (fw n r z)) := by rw [ha']; simp
    obtain ⟨hm, hbn⟩ := F1 a' ma'
    rw [ha] at hm
    simp only [List.mem_singleton] at hm
    rw [hm] at hbn
    have h3 := hpos' a' ma'
    rw [exRot_walk_odd n _ done' (by rw [hpar]; exact hodd) a' ha', exRot_walk_odd n D done hodd a ha]
    refine ⟨⟨0, ?_⟩, exRot_W1_lt n hn _ (hbl' a') _⟩
    rw [List.rotate_zero, exRot_W1_rot n r _ (hbl' a') (by omega), hbn]
    congr 1
    have hlen : (blockNodes n (fun z => D (fw n r z)) a').length = (blockNodes n D a).length := by
      rw [← hbn, List.length_map]
    rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem,
      hdone _ _ (exRot_getD_lt n hn _ (hbl' a') _) (exRot_getD_lt n hn _ (hbl' a') _),
      ← sRot_getD_map _ (fw n r) _ (by omega : (blockNodes n (fun z => D (fw n r z)) a').length / 2 <
        (blockNodes n (fun z => D (fw n r z)) a').length),
      ← sRot_getD_map _ (fw n r) _ (by omega : (blockNodes n (fun z => D (fw n r z)) a').length / 2 + 1 <
        (blockNodes n (fun z => D (fw n r z)) a').length), hbn, hlen]
  · have hodd' : ¬ kk n (fun z => D (fw n r z)) % 2 = 1 := by rw [hpar]; exact hodd
    have W2 : ∀ f' ∈ firsts n (fun z => D (fw n r z)), ∀ g' ∈ firsts n (fun z => D (fw n r z)),
        (exW2 n (blockNodes n (fun z => D (fw n r z)) f')
          (blockNodes n (fun z => D (fw n r z)) g')).map (exRotW n r) =
          exW2 n (blockNodes n D ((f' + s) % kk n D)) (blockNodes n D ((g' + s) % kk n D)) := by
      intro f' hf' g' hg'
      have := hpos' f' hf'
      have := hpos' g' hg'
      rw [exRot_W2_rot n r _ _ (by omega) (by omega), (F1 f' hf').2, (F1 g' hg').2]
    rcases exRot_len12 _ hfb.2.2.1 hfb.2.2.2.1 with ⟨a, ha⟩ | ⟨a, b, hab⟩ <;>
      rcases exRot_len12 _ hfb'.2.2.1 hfb'.2.2.2.1 with ⟨a', ha'⟩ | ⟨a', b', hab'⟩
    · have ma' : a' ∈ firsts n (fun z => D (fw n r z)) := by rw [ha']; simp
      have hm := (F1 a' ma').1
      rw [ha] at hm
      simp only [List.mem_singleton] at hm
      rw [exRot_walk_one n _ done' hodd' a' ha', exRot_walk_one n D done hodd a ha]
      refine ⟨⟨0, ?_⟩, exRot_W2_lt n hn _ _ (hbl' a') (hbl' a')⟩
      rw [List.rotate_zero, W2 a' ma' a' ma', hm]
    · exfalso
      have ma' : a' ∈ firsts n (fun z => D (fw n r z)) := by rw [hab']; simp
      have mb' : b' ∈ firsts n (fun z => D (fw n r z)) := by rw [hab']; simp
      have h1 := (F1 a' ma').1
      have h2 := (F1 b' mb').1
      rw [ha] at h1 h2
      simp only [List.mem_singleton] at h1 h2
      have : a' = b' := sRot_mod_inj _ s _ _ (hlt' a' ma') (hlt' b' mb') (h1.trans h2.symm)
      rw [hab'] at hnd'
      simp [this] at hnd'
    · exfalso
      have ma : a ∈ firsts n D := by rw [hab]; simp
      have mb : b ∈ firsts n D := by rw [hab]; simp
      obtain ⟨f1, hf1, e1⟩ := F2 a ma
      obtain ⟨f2, hf2, e2⟩ := F2 b mb
      rw [ha'] at hf1 hf2
      simp only [List.mem_singleton] at hf1 hf2
      subst hf1 hf2
      rw [hab] at hnd
      simp [← e1, ← e2] at hnd
    · have ma' : a' ∈ firsts n (fun z => D (fw n r z)) := by rw [hab']; simp
      have mb' : b' ∈ firsts n (fun z => D (fw n r z)) := by rw [hab']; simp
      have h1 := (F1 a' ma').1
      have h2 := (F1 b' mb').1
      have hne : (a' + s) % kk n D ≠ (b' + s) % kk n D := by
        intro h
        have : a' = b' := sRot_mod_inj _ s _ _ (hlt' a' ma') (hlt' b' mb') h
        rw [hab'] at hnd'
        simp [this] at hnd'
      rw [hab] at h1 h2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
      rw [exRot_walk_two n _ done' hodd' a' b' hab', exRot_walk_two n D done hodd a b hab]
      refine ⟨?_, fun w hw => ?_⟩
      · rw [List.map_append, W2 a' ma' b' mb', W2 b' mb' a' ma']
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact absurd (h1.trans h2.symm) hne
        · exact ⟨0, by rw [List.rotate_zero, h1, h2]⟩
        · refine ⟨(exW2 n (blockNodes n D a) (blockNodes n D b)).length, ?_⟩
          rw [List.rotate_append_length_eq, h1, h2]
        · exact absurd (h1.trans h2.symm) hne
      · rcases List.mem_append.1 hw with hw | hw
        · exact exRot_W2_lt n hn _ _ (hbl' a') (hbl' b') w hw
        · exact exRot_W2_lt n hn _ _ (hbl' b') (hbl' a') w hw

/-! ### Steps, moves and players under the rotation -/

theorem exRot_step (n : ℕ) [NeZero n] (r x t : ℕ) (d : Bool) :
    fw n r (stepFrom n x t d) = stepFrom n (fw n r x) t d := by
  cases d <;> simp [stepFrom, sRot_rot_fw, sRot_rot_bw]

theorem exRot_step_lt (n : ℕ) [NeZero n] (x t : ℕ) (d : Bool) : stepFrom n x t d < n := by
  unfold stepFrom
  split
  · exact sRot_fw_lt n _ _
  · exact sRot_bw_lt n _ _

theorem exRot_zip_rotate {α β : Type} (l : List α) (l' : List β) (m : ℕ)
    (h : l.length = l'.length) : (l.rotate m).zip (l'.rotate m) = (l.zip l').rotate m := by
  apply List.ext_getElem
  · simp [h]
  · intro i h1 h2
    simp only [List.getElem_zip, List.getElem_rotate, List.length_zip, h, min_self]

theorem exRot_moves (n : ℕ) [NeZero n] (r : ℕ) (W W' : List (ℕ × ℕ × Bool)) (steps : List ℕ)
    (m : ℕ) (hW : W'.map (exRotW n r) = W.rotate m) (hlen : steps.length = W.length) :
    (walkerMoves n W' (steps.rotate m)).map (tcRotPair n r) = (walkerMoves n W steps).rotate m := by
  unfold walkerMoves
  rw [List.map_map, ← List.map_rotate, ← exRot_zip_rotate _ _ _ hlen.symm, ← hW,
    List.zip_map_left, List.map_map]
  apply List.map_congr_left
  intro q _
  simp [tcRotPair, exRotW, exRot_step]

theorem exRot_players (n : ℕ) [NeZero n] (r : ℕ) (W W' : List (ℕ × ℕ × Bool)) (steps : List ℕ)
    (m : ℕ) (hW : W'.map (exRotW n r) = W.rotate m) (hlen : steps.length = W.length) (a b : ℕ)
    (ha : a < n) (hb : b < n) (hmem : (fw n r a, fw n r b) ∈ walkerPlayers n W steps) :
    (a, b) ∈ walkerPlayers n W' (steps.rotate m) := by
  unfold walkerPlayers at hmem ⊢
  simp only [List.mem_map, List.mem_filter] at hmem ⊢
  obtain ⟨q, ⟨hq, hP⟩, hG⟩ := hmem
  have hq' : q ∈ (W'.zip (steps.rotate m)).map (Prod.map (exRotW n r) id) := by
    rw [← List.zip_map_left, hW, exRot_zip_rotate _ _ _ hlen.symm, List.mem_rotate]; exact hq
  obtain ⟨q', hq'm, rfl⟩ := List.mem_map.1 hq'
  refine ⟨q', ⟨hq'm, hP⟩, ?_⟩
  simp only [Prod.map_fst, Prod.map_snd, exRotW, id_eq, Prod.mk.injEq, ← exRot_step] at hG
  rw [Prod.mk.injEq]
  exact ⟨sRot_fw_inj n r _ _ (exRot_step_lt n _ _ _) ha hG.1,
    sRot_fw_inj n r _ _ (exRot_step_lt n _ _ _) hb hG.2⟩

theorem exRot_bound (n r : ℕ) (W W' : List (ℕ × ℕ × Bool)) (steps : List ℕ)
    (m : ℕ) (hW : W'.map (exRotW n r) = W.rotate m) (hlen : steps.length = W.length)
    (hb : ∀ i, steps.getD i 0 ≤ (W.getD i (0, 0, true)).2.1) (i : ℕ) :
    (steps.rotate m).getD i 0 ≤ (W'.getD i (0, 0, true)).2.1 := by
  have hlen' : W'.length = W.length := by simpa using congrArg List.length hW
  by_cases hi : i < W.length
  · have e1 : (steps.rotate m).getD i 0 = steps.getD ((i + m) % W.length) 0 := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_rotate (by omega), hlen]
    have e2 : (W'.getD i (0, 0, true)).2.1 = (W.getD ((i + m) % W.length) (0, 0, true)).2.1 := by
      have := congrArg (fun L => L[i]?) hW
      simp only [List.getElem?_map, List.getElem?_rotate hi] at this
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, ← this]
      cases W'[i]? <;> rfl
    rw [e1, e2]; exact hb _
  · rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by simp only [List.length_rotate]; omega)]
    exact Nat.zero_le _

/-- Counting the moves into (or out of) a node of the rotated list. -/
theorem exRot_cnt (n : ℕ) [NeZero n] (r : ℕ) (l' l : List (ℕ × ℕ))
    (hperm : (l'.map (tcRotPair n r)).Perm l) (f : ℕ × ℕ → ℕ) (hf : ∀ q ∈ l', f q < n)
    (hfr : ∀ q, f (tcRotPair n r q) = fw n r (f q)) (z : ℕ) (hz : z < n) :
    (l'.filter fun q => f q == z).length = (l.filter fun q => f q == fw n r z).length := by
  rw [← (hperm.filter (fun q => f q == fw n r z)).length_eq, List.filter_map, List.length_map]
  congr 1
  apply List.filter_congr
  intro q hq
  simp only [Function.comp_apply, hfr]
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq]
  exact ⟨fun h => by rw [h], fun h => sRot_fw_inj n r _ _ (hf q hq) hz h⟩

/-! ### The origin of the rotated configuration -/

/-- An origin of `g` whose walkers play the rotated pair gives an origin of the rotated
configuration whose walkers play the pair. -/
theorem exRot_back (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (g : ℕ → ℕ) (hsum : ∑ z ∈ Finset.range n, g z = k) (hcap : ∀ z < n, g z ≤ 2)
    (r a b : ℕ) (ha : a < n) (hb : b < n)
    (D : ℕ → ℕ) (done : List (ℕ × ℕ)) (steps : List ℕ) (hEX : EXFrom n g D done steps)
    (hmem : (fw n r a, fw n r b) ∈ walkerPlayers n (walkers n D done) steps) :
    ∃ D' done' steps', EXFrom n (fun z => g (fw n r z)) D' done' steps' ∧
      (a, b) ∈ walkerPlayers n (walkers n D' done') steps' := by
  have hn : 0 < n := by omega
  have : NeZero n := ⟨by omega⟩
  have hsumD : ∑ z ∈ Finset.range n, D z = k :=
    tc_ex_origin_mass n k hk hkn g D done steps hsum hcap hEX
  obtain ⟨hfin, hsel, hrest, hslen, hsb, hsame⟩ := hEX
  have hfb := final_blocks n k hk hkn hc D hsumD hfin
  have hk0 : 0 < kk n D := by rw [hfb.1]; omega
  obtain ⟨hK, s, hS⟩ := setupRot_shift n D r hn hk0
  have hbig : ∀ f ∈ firsts n D, 3 ≤ bsize n D f := fun f hf => by
    have := hfb.2.2.2.2.1 f hf; omega
  have hP : ∀ x y, x < n → y < n →
      ((x, y) ∈ tcPlayers n (fun z => D (fw n r z)) ↔ (fw n r x, fw n r y) ∈ tcPlayers n D) :=
    fun x y hx hy => setupRot_D' n D r hn hk0 hK s hS hbig x y hx hy
  obtain ⟨done', hmem', hnd', hsub'⟩ : ∃ l : List (ℕ × ℕ),
      (∀ q, q ∈ l ↔ q ∈ tcPlayers n (fun z => D (fw n r z)) ∧ tcRotPair n r q ∈ done) ∧
        l.Nodup ∧ l.Sublist (tcPlayers n (fun z => D (fw n r z))) :=
    ⟨((tcPlayers n (fun z => D (fw n r z))).filter fun q => decide (tcRotPair n r q ∈ done)).dedup,
      fun q => by simp only [List.mem_dedup, List.mem_filter, decide_eq_true_eq],
      List.nodup_dedup _, (List.dedup_sublist _).trans (List.filter_sublist ..)⟩
  have hlt' : ∀ q ∈ done', q.1 < n ∧ q.2 < n := fun q hq =>
    tcRot_lt n hn _ q ((hmem' q).1 hq).1
  have hinj : ∀ q ∈ done', ∀ q' ∈ done', tcRotPair n r q = tcRotPair n r q' → q = q' := by
    intro q hq q' hq' h
    simp only [tcRotPair, Prod.mk.injEq] at h
    exact Prod.ext (sRot_fw_inj n r _ _ (hlt' q hq).1 (hlt' q' hq').1 h.1)
      (sRot_fw_inj n r _ _ (hlt' q hq).2 (hlt' q' hq').2 h.2)
  have hperm : (done'.map (tcRotPair n r)).Perm done := by
    rw [List.perm_ext_iff_of_nodup (List.Nodup.map_on hinj hnd') (List.Nodup.of_map Prod.fst hsel.2)]
    intro z
    constructor
    · intro hz
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hz
      exact ((hmem' q).1 hq).2
    · intro hz
      have hzl := tcRot_lt n hn D z (hsel.1.subset hz)
      have e1 := tcRot_inv n r z.1 hzl.1
      have e2 := tcRot_inv n r z.2 hzl.2
      have hz' : tcRotPair n r (fw n (n - r % n) z.1, fw n (n - r % n) z.2) = z := by
        simp only [tcRotPair, e1.1, e2.1]
      refine List.mem_map.2 ⟨(fw n (n - r % n) z.1, fw n (n - r % n) z.2), ?_, hz'⟩
      rw [hmem']
      refine ⟨(hP _ _ (sRot_fw_lt n _ _) (sRot_fw_lt n _ _)).2 ?_, by rw [hz']; exact hz⟩
      rw [e1.1, e2.1]; exact hsel.1.subset hz
  have hfst : (done'.map Prod.fst).Nodup := by
    apply List.Nodup.of_map (fw n r)
    rw [List.map_map]
    have h := (hperm.map Prod.fst).symm
    rw [List.map_map] at h
    exact h.nodup_iff.1 hsel.2
  have hfin' : IsFinal n (fun z => D (fw n r z)) :=
    ⟨fun z _ => hfin.1 _ (sRot_fw_lt n _ _), (setupRot_kind n D r hn hk0 hK s hS).trans hfin.2⟩
  have hdone : ∀ x y, x < n → y < n → ((x, y) ∈ done' ↔ (fw n r x, fw n r y) ∈ done) := by
    intro x y hx hy
    rw [hmem']
    exact ⟨fun h => h.2, fun h => ⟨(hP x y hx hy).2 (hsel.1.subset h), h⟩⟩
  have hrest' : tcRest n (fun z => D (fw n r z)) done' = [] := by
    unfold tcRest
    rw [List.filter_eq_nil_iff]
    rintro ⟨x, y⟩ hq
    have hql := tcRot_lt n hn _ (x, y) hq
    have hq2 : (fw n r x, fw n r y) ∈ tcPlayers n D := (hP x y hql.1 hql.2).1 hq
    have h := List.filter_eq_nil_iff.1 hrest _ hq2
    simp only [List.elem_eq_mem, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not,
      not_not, List.mem_map, Prod.exists, exists_and_right, exists_eq_right] at h ⊢
    obtain ⟨c, hcd⟩ := h
    obtain ⟨⟨p1, p2⟩, hp, hpe⟩ := List.mem_map.1 (hperm.mem_iff.2 hcd)
    simp only [tcRotPair, Prod.mk.injEq] at hpe
    have e : p1 = x := sRot_fw_inj n r _ _ (hlt' _ hp).1 hql.1 hpe.1
    subst e
    exact ⟨p2, hp⟩
  obtain ⟨⟨m, hWm⟩, hWlt⟩ := exRot_walkers n k hk hkn hc D r hsumD hfin hfin' done done' hdone
  have hlenW := hslen
  refine ⟨_, done', steps.rotate m, ⟨hfin', ⟨hsub', hfst⟩, hrest', ?_, ?_, ?_⟩, ?_⟩
  · have := congrArg List.length hWm
    simp only [List.length_map, List.length_rotate] at this
    rw [List.length_rotate, hslen, this]
  · exact exRot_bound n r _ _ steps m hWm hslen hsb
  · intro z hz
    have h := hsame (fw n r z) (sRot_fw_lt n _ _)
    have hMp : ((walkerMoves n (walkers n (fun z => D (fw n r z)) done') (steps.rotate m)).map
        (tcRotPair n r)).Perm (walkerMoves n (walkers n D done) steps) := by
      rw [exRot_moves n r _ _ steps m hWm hslen]; exact List.rotate_perm _ _
    have hMlt : ∀ q ∈ walkerMoves n (walkers n (fun z => D (fw n r z)) done') (steps.rotate m),
        q.1 < n ∧ q.2 < n := by
      intro q hq
      unfold walkerMoves at hq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
      exact ⟨hWlt _ (List.of_mem_zip hp).1, exRot_step_lt n _ _ _⟩
    have hc1 : applyMoves (fun z => D (fw n r z)) done' z = applyMoves D done (fw n r z) := by
      simp only [applyMoves]
      rw [exRot_cnt n r done' done hperm Prod.snd (fun q hq => (hlt' q hq).2) (fun _ => rfl) z hz,
        exRot_cnt n r done' done hperm Prod.fst (fun q hq => (hlt' q hq).1) (fun _ => rfl) z hz]
    show g (fw n r z) = _
    rw [h]
    show applyMoves D done (fw n r z) + _ - _ = applyMoves (fun z => D (fw n r z)) done' z + _ - _
    rw [hc1, exRot_cnt n r _ _ hMp Prod.snd (fun q hq => (hMlt q hq).2) (fun _ => rfl) z hz,
      exRot_cnt n r _ _ hMp Prod.fst (fun q hq => (hMlt q hq).1) (fun _ => rfl) z hz]
  · exact exRot_players n r _ _ steps m hWm hslen a b ha hb hmem

/-- **Exploration readings commute with rotations** (for at most 2 robots on a node). -/
theorem ex_rot (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (g : ℕ → ℕ) (hsum : ∑ z ∈ Finset.range n, g z = k)
    (hcap : ∀ z < n, g z ≤ 2) (r x y : ℕ) (hx : x < n) (hy : y < n) :
    (∃ D done steps, EXFrom n (fun z => g (fw n r z)) D done steps ∧
        (x, y) ∈ walkerPlayers n (walkers n D done) steps) ↔
      ∃ D done steps, EXFrom n g D done steps ∧
        (fw n r x, fw n r y) ∈ walkerPlayers n (walkers n D done) steps := by
  have : NeZero n := ⟨by omega⟩
  constructor
  · rintro ⟨D, done, steps, hEX, hmem⟩
    have hsum' : ∑ z ∈ Finset.range n, g (fw n r z) = k := (tcRot_sum n g r).trans hsum
    have hcap' : ∀ z < n, g (fw n r z) ≤ 2 := fun z _ => hcap _ (sRot_fw_lt n _ _)
    have hx' := tcRot_inv n r x hx
    have hy' := tcRot_inv n r y hy
    obtain ⟨D', done', steps', hEX', hmem'⟩ := exRot_back n k hk hkn hc (fun z => g (fw n r z))
      hsum' hcap' (n - r % n) (fw n r x) (fw n r y) (sRot_fw_lt n _ _) (sRot_fw_lt n _ _) D done
      steps hEX (by rw [hx'.2, hy'.2]; exact hmem)
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hEX'
    refine ⟨D', done', steps', ⟨h1, h2, h3, h4, h5, fun z hz => ?_⟩, hmem'⟩
    rw [← h6 z hz]
    show g z = g (fw n r (fw n (n - r % n) z))
    rw [(tcRot_inv n r z hz).1]
  · rintro ⟨D, done, steps, hEX, hmem⟩
    exact exRot_back n k hk hkn hc g hsum hcap r x y hx hy D done steps hEX hmem

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams
