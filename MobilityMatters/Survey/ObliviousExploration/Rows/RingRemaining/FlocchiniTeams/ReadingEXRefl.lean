module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.Rules
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.ReadingEXRot
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.ReadingTCRefl

@[expose] public section

/-!
# Exploration readings commute with reflections

Subtask of hub task 2394 (FlocchiniTeams/Reading.lean, `moveOf_spec`). See the brief.
[Flocchini2013Ring] Algorithmica 65(3) 2013, Section 3: Tower-Creation p.15, Exploration pp.17-18.
Statement with the cap `g z ≤ 2` added by the coordinator ruling of 4 Dec 2026 (the uncapped
statement is false: counterexample `n = 36`, `k = 19` in the task notes).

Proof.  The reflection `z ↦ a - z` is the reflection `z ↦ -z` followed by the rotation by `a`
(`sRefl_bw_fw`), so `ex_refl` is `exRefl_zero` followed by `ex_rot` (ReadingEXRot.lean).  For the
reflection about `0`: an origin `D` (moves `done`, steps `steps`) of `g` has `k` robots
(`tc_ex_origin_mass`, which needs the cap), so by `final_blocks` it has one block for odd `k` and at
most two blocks.  The reflected origin is `D' z = D (-z)`; it is no-towers-final with the reflected
Tower-Creation players (`tcRefl_final`), and as in `tcRefl_back` its selection `done'` is the
duplicate-free list of the players of `D'` whose reflected pair lies in `done`.  The robot order
reverses (`sRefl_index`, `sRefl_link`), so every block of `D'` is a block of `D` reflected and listed
from the other end (`exRefl_block`).  Hence the walkers of `D'`, reflected with their directions
reversed (`exReflW`), are the walkers of `D` in reverse order, possibly listed from the other block:
for odd `k` first and last swap and the done test moves to the other central move, of which exactly
one was made (`exRefl_center`, `exRefl_W1`); for even `k` the walker `(A.last, L, true)` of the pair
`(A, B)` becomes `(B'.first, L, false)` (`exRefl_W2`).  The steps are permuted the same way
(`(steps.rotate m).reverse`): the step bounds, the walker moves (`exRefl_moves`, counted by
`exRefl_cnt`) and the walker players (`exRefl_players`) follow.  The converse applies this to the
reflected configuration, the reflection being an involution.

| Item | Lean | Status | `#print axioms` |
|---|---|---|---|
| Exploration readings commute with reflections | `ex_refl` | PROVED (uses `tc_ex_origin_mass`, hub task 2898, and `sRefl_index`, `sRefl_link`, `tcRefl_final`, hub tasks 2900-2905) | propext, Classical.choice, Quot.sound |
| the reflection about `0`; one direction | `exRefl_zero`, `exRefl_back` | PROVED | propext, Classical.choice, Quot.sound |
| the walkers of the reflected origin | `exRefl_walkers`, `exRefl_block` | PROVED | propext, Classical.choice, Quot.sound |
| one central move made, odd block | `exRefl_center` | PROVED | propext, Classical.choice, Quot.sound |
| steps, moves, players under a reflection | `exRefl_bound`, `exRefl_moves`, `exRefl_players`, `exRefl_cnt` | PROVED | propext, Classical.choice, Quot.sound |
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

open MobilityMatters.Assemble.GraphRobots

/-- A walker reflected by `z ↦ -z`: its start reflected, its direction reversed. -/
def exReflW (n : ℕ) (w : ℕ × ℕ × Bool) : ℕ × ℕ × Bool := (bw n 0 w.1, w.2.1, !w.2.2)

/-- A block reflected by `z ↦ -z`, listed from the other end. -/
def exReflB (n : ℕ) (b : List ℕ) : List ℕ := b.reverse.map (bw n 0)

/-! ### Arithmetic -/

/-- Splitting `a < 3 * K` into the three residue ranges modulo `K`: either `a < K` with
`a % K = a`, or `K ≤ a < 2 * K` with `a % K = a - K`, or `2 * K ≤ a` (hence `a < 3 * K`)
with `a % K = a - 2 * K`. -/
theorem exRefl_mod3 (a K : ℕ) (h : a < 3 * K) :
    (a < K ∧ a % K = a) ∨ (K ≤ a ∧ a < 2 * K ∧ a % K = a - K) ∨ (2 * K ≤ a ∧ a % K = a - 2 * K) := by
  by_cases h2 : a < 2 * K
  · rcases exc_mod2 a K h2 with h3 | h3
    · exact Or.inl h3
    · exact Or.inr (Or.inl ⟨h3.1, h2, h3.2⟩)
  · have e : a % K = (a - K) % K := Nat.mod_eq_sub_mod (by omega)
    rcases exc_mod2 (a - K) K (by omega) with h3 | h3
    · omega
    · exact Or.inr (Or.inr ⟨by omega, by omega⟩)

/-- The reflection `z ↦ -z` (written `bw n 0`) commutes with a step: stepping `t` places
from `x` in direction `d` and then reflecting gives the same node as reflecting `x` first
and stepping `t` places in the reversed direction `!d`. -/
theorem exRefl_step (n : ℕ) [NeZero n] (x t : ℕ) (d : Bool) :
    bw n 0 (stepFrom n x t d) = stepFrom n (bw n 0 x) t (!d) := by
  apply eq_of_cast_eq (sRot_bw_lt n _ _) (exRot_step_lt n _ _ _)
  cases d <;> simp only [stepFrom, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true,
    ite_false, sRot_bw_cast, sRot_fw_cast, Nat.cast_zero] <;> ring

/-- With `ha : a < n` and `hb : b < n`, the distance term of `exW1` with `c = false`
(`x + 2 * n - y - 1`) at the reflected positions `bw n 0 a` and `bw n 0 b` is congruent
modulo `n` to the `c = true` term `b + 2 * n - 1 - a` at `a` and `b`. -/
theorem exRefl_d1 (n : ℕ) [NeZero n] (a b : ℕ) (ha : a < n) (hb : b < n) :
    (bw n 0 a + 2 * n - bw n 0 b - 1) % n = (b + 2 * n - 1 - a) % n := by
  have h1 := sRot_bw_lt n 0 a
  have h2 := sRot_bw_lt n 0 b
  apply (ZMod.natCast_eq_natCast_iff' _ _ _).1
  rw [Nat.cast_sub (show 1 ≤ bw n 0 a + 2 * n - bw n 0 b by omega),
    Nat.cast_sub (show bw n 0 b ≤ bw n 0 a + 2 * n by omega),
    Nat.cast_sub (show a ≤ b + 2 * n - 1 by omega), Nat.cast_sub (show 1 ≤ b + 2 * n by omega)]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_self, sRot_bw_cast,
    Nat.cast_one, Nat.cast_zero]
  ring

/-- With `ha : a < n` and `hb : b < n`, the distance term of `exW1` with `c = true`
(`x + 2 * n - 1 - y`) at the reflected positions `bw n 0 a` and `bw n 0 b` is congruent
modulo `n` to the `c = false` term `b + 2 * n - a - 1` at `a` and `b`. -/
theorem exRefl_d2 (n : ℕ) [NeZero n] (a b : ℕ) (ha : a < n) (hb : b < n) :
    (bw n 0 a + 2 * n - 1 - bw n 0 b) % n = (b + 2 * n - a - 1) % n := by
  have h1 := sRot_bw_lt n 0 a
  have h2 := sRot_bw_lt n 0 b
  apply (ZMod.natCast_eq_natCast_iff' _ _ _).1
  rw [Nat.cast_sub (show bw n 0 b ≤ bw n 0 a + 2 * n - 1 by omega),
    Nat.cast_sub (show 1 ≤ bw n 0 a + 2 * n by omega),
    Nat.cast_sub (show 1 ≤ b + 2 * n - a by omega), Nat.cast_sub (show a ≤ b + 2 * n by omega)]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_self, sRot_bw_cast,
    Nat.cast_one, Nat.cast_zero]
  ring

/-- The gap `L` computed from the reflected endpoints `bw n (bw n 0 a) 1` and
`fw n (bw n 0 b) 1` (as in `exW2`) agrees modulo `n` with the gap computed from the
unreflected endpoints `bw n b 1` and `fw n a 1`, swapping the roles of `a` and `b`. -/
theorem exRefl_dist (n : ℕ) [NeZero n] (a b : ℕ) :
    (fw n (bw n 0 b) 1 + n - bw n (bw n 0 a) 1) % n = (fw n a 1 + n - bw n b 1) % n := by
  have h1 := sRot_bw_lt n (bw n 0 a) 1
  have h2 := sRot_bw_lt n b 1
  apply (ZMod.natCast_eq_natCast_iff' _ _ _).1
  rw [Nat.cast_sub (show bw n (bw n 0 a) 1 ≤ fw n (bw n 0 b) 1 + n by omega),
    Nat.cast_sub (show bw n b 1 ≤ fw n a 1 + n by omega)]
  simp only [Nat.cast_add, ZMod.natCast_self, sRot_bw_cast, sRot_fw_cast, Nat.cast_one,
    Nat.cast_zero]
  ring

/-! ### Reflected blocks and walkers -/

/-- Reflecting a block with `exReflB` (reversing it and applying `bw n 0` to each entry)
does not change its length. -/
theorem exReflB_length (n : ℕ) (b : List ℕ) : (exReflB n b).length = b.length := by
  simp [exReflB]

/-- The `i`-th entry (default `0`) of the reflected block `exReflB n b` is the reflection
`bw n 0` of the entry of `b` at the mirrored index `b.length - 1 - i`, provided
`hi : i < b.length`. -/
theorem exRefl_getD (n : ℕ) (b : List ℕ) (i : ℕ) (hi : i < b.length) :
    (exReflB n b).getD i 0 = bw n 0 (b.getD (b.length - 1 - i) 0) := by
  unfold exReflB
  rw [sRot_getD_map _ _ _ (by simpa using hi)]
  congr 1
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_reverse hi]

/-- Every entry of the reflected block `exReflB n b` lies in the ring, i.e. is `< n`,
whenever `n` is nonzero (`NeZero n`). -/
theorem exReflB_lt (n : ℕ) [NeZero n] (b : List ℕ) : ∀ z ∈ exReflB n b, z < n := by
  intro z hz
  unfold exReflB at hz
  obtain ⟨_, _, rfl⟩ := List.mem_map.1 hz
  exact sRot_bw_lt n _ _

/-- The one-entry walker list `exW1` of a block is preserved by reflection: under `hb` (every entry
of `b` is `< n`) and `h0 : 0 < b.length`, reflecting the block with `exReflB`, taking
`exW1` with the reversed flag `!c`, and mapping every walker through `exReflW` gives
`exW1 n b c`. -/
theorem exRefl_W1 (n : ℕ) [NeZero n] (b : List ℕ) (hb : ∀ z ∈ b, z < n) (h0 : 0 < b.length)
    (c : Bool) : (exW1 n (exReflB n b) (!c)).map (exReflW n) = exW1 n b c := by
  have h1 := exRot_getD_lt n (NeZero.pos n) b hb 0
  have h2 := exRot_getD_lt n (NeZero.pos n) b hb (b.length - 1)
  dsimp only [exW1]
  rw [exReflB_length, exRefl_getD n b 0 h0, exRefl_getD n b (b.length - 1) (by omega),
    show b.length - 1 - 0 = b.length - 1 by omega, show b.length - 1 - (b.length - 1) = 0 by omega]
  cases c <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false,
    List.map_cons, List.map_nil, exReflW, tcRefl_inv n 0 _ h1, tcRefl_inv n 0 _ h2]
  · rw [exRefl_d2 n _ _ h2 h1]
  · rw [exRefl_d1 n _ _ h2 h1]

/-- The single-walker list `exW1 n b c` is already reversed, i.e. equals its own
`List.reverse`, for any block `b` and flag `c`. -/
theorem exRefl_W1_rev (n : ℕ) (b : List ℕ) (c : Bool) : (exW1 n b c).reverse = exW1 n b c := by
  unfold exW1; split <;> rfl

/-- The two walkers of even `k` are preserved by reflection with the blocks swapped:
under `hA`, `hB` (entries of `A` and `B` are `< n`) and `hA0`, `hB0` (both blocks are
nonempty), mapping `exW2` of the reflected blocks through `exReflW` gives the reverse of
`exW2 n B A`. -/
theorem exRefl_W2 (n : ℕ) [NeZero n] (A B : List ℕ) (hA : ∀ z ∈ A, z < n) (hB : ∀ z ∈ B, z < n)
    (hA0 : 0 < A.length) (hB0 : 0 < B.length) :
    (exW2 n (exReflB n A) (exReflB n B)).map (exReflW n) = (exW2 n B A).reverse := by
  have h1 := exRot_getD_lt n (NeZero.pos n) A hA 0
  have h2 := exRot_getD_lt n (NeZero.pos n) B hB (B.length - 1)
  dsimp only [exW2]
  rw [exReflB_length, exRefl_getD n A (A.length - 1) (by omega), exRefl_getD n B 0 hB0,
    show A.length - 1 - (A.length - 1) = 0 by omega, show B.length - 1 - 0 = B.length - 1 by omega,
    exRefl_dist n]
  simp only [List.map_cons, List.map_nil, exReflW, tcRefl_inv n 0 _ h1, tcRefl_inv n 0 _ h2,
    Bool.not_true, Bool.not_false, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append]

/-! ### Blocks of the reflected configuration -/

/-- `blockNodes n g f` lists exactly the robots of the block of `f`, one per entry of
`List.range (bsize n g f)`, so its length is `bsize n g f`. -/
theorem exRefl_bn_length (n : ℕ) (g : ℕ → ℕ) (f : ℕ) : (blockNodes n g f).length = bsize n g f := by
  simp [blockNodes]

/-- With one block, the block holds every robot. -/
theorem exRefl_single (n : ℕ) (g : ℕ → ℕ) (hK2 : 2 ≤ kk n g) (m0 : ℕ) (hm0 : link n g m0 = false)
    (a : ℕ) (ha : firsts n g = [a]) : bsize n g a = kk n g := by
  have haf : a ∈ firsts n g := by rw [ha]; simp
  obtain ⟨haK, _, r, hr, hbs, _, hfalse⟩ := fb_first_data n g hK2 m0 hm0 a haf
  have h := exc_next_first n g (a + r) (by omega) hfalse
  rw [ha, List.mem_singleton] at h
  have := exc_mod2 (a + r + 1) (kk n g) (by omega)
  omega

/-- A block holding every robot is the only block. -/
theorem exRefl_full (n : ℕ) (g : ℕ → ℕ) (hK2 : 2 ≤ kk n g) (m0 : ℕ) (hm0 : link n g m0 = false)
    (f : ℕ) (hf : f ∈ firsts n g) (hbs : bsize n g f = kk n g) (b : ℕ) (hb : b ∈ firsts n g) :
    b = f := by
  obtain ⟨hfK, _, r, hr, hbs2, hall, _⟩ := fb_first_data n g hK2 m0 hm0 f hf
  obtain ⟨hbK, hbl⟩ := exc_of_mem_firsts n g m0 hm0 b hb
  by_contra hne
  have hm := exRefl_mod3 (b + 2 * kk n g - 1 - f) (kk n g) (by omega)
  have h := hall ((b + 2 * kk n g - 1 - f) % kk n g) (by omega)
  have e : (f + (b + 2 * kk n g - 1 - f) % kk n g) % kk n g = (b + kk n g - 1) % kk n g := by
    have := exc_mod2 (f + (b + 2 * kk n g - 1 - f) % kk n g) (kk n g) (by omega)
    have := exc_mod2 (b + kk n g - 1) (kk n g) (by omega)
    omega
  rw [exc_link_congr n g _ _ e, hbl] at h
  simp at h

set_option maxHeartbeats 1000000 in
/-- The blocks of the reflection `z ↦ -z` are the reflected blocks. -/
theorem exRefl_block (n : ℕ) (D : ℕ → ℕ) (hn : 0 < n) (hK2 : 2 ≤ kk n D)
    (hKK : kk n (fun z => D (bw n 0 z)) = kk n D) (c : ℕ) (hc : c < kk n D)
    (hσ : ∀ j, pj n (fun z => D (bw n 0 z)) j = bw n 0 (pj n D (c + kk n D - j % kk n D)))
    (m0 : ℕ) (hm0 : link n (fun z => D (bw n 0 z)) m0 = false)
    (f' : ℕ) (hf' : f' ∈ firsts n (fun z => D (bw n 0 z))) :
    ∃ f ∈ firsts n D, blockNodes n (fun z => D (bw n 0 z)) f' = exReflB n (blockNodes n D f) := by
  have hK2' : 2 ≤ kk n (fun z => D (bw n 0 z)) := by rw [hKK]; exact hK2
  obtain ⟨hf'K, hfl', r, hr, hbs', hall', hfalse'⟩ := fb_first_data n _ hK2' m0 hm0 f' hf'
  rw [hKK] at hf'K hr hfl'
  have hL : ∀ j, link n (fun z => D (bw n 0 z)) j =
      link n D (c + kk n D - j % kk n D + kk n D - 1) :=
    sRefl_link n D hn (by omega) c hc hKK hσ
  obtain ⟨f, hfdef⟩ : ∃ f, f = (c + 2 * kk n D - f' - r) % kk n D := ⟨_, rfl⟩
  have hfK : f < kk n D := by rw [hfdef]; exact Nat.mod_lt _ (by omega)
  have hm3 := exRefl_mod3 (c + 2 * kk n D - f' - r) (kk n D) (by omega)
  have hD1 : ∀ u < r, link n D (f + u) = true := by
    intro u hu
    have h := hall' (r - 1 - u) (by omega)
    rw [hL] at h
    have a1 := exc_mod2 (f' + (r - 1 - u)) (kk n D) (by omega)
    have a2 := exRefl_mod3 (c + kk n D - (f' + (r - 1 - u)) % kk n D + kk n D - 1) (kk n D)
      (by omega)
    have a3 := exc_mod2 (f + u) (kk n D) (by omega)
    rw [exc_link_congr n D (f + u) (c + kk n D - (f' + (r - 1 - u)) % kk n D + kk n D - 1)
      (by omega)]
    exact h
  have hD2 : link n D (f + r) = false := by
    have h := hfl'
    rw [hL] at h
    have a1 := exc_mod2 (f' + kk n D - 1) (kk n D) (by omega)
    have a2 := exRefl_mod3 (c + kk n D - (f' + kk n D - 1) % kk n D + kk n D - 1) (kk n D)
      (by omega)
    have a3 := exc_mod2 (f + r) (kk n D) (by omega)
    rw [exc_link_congr n D (f + r) (c + kk n D - (f' + kk n D - 1) % kk n D + kk n D - 1)
      (by omega)]
    exact h
  have hD3 : link n D (f + kk n D - 1) = false := by
    have h := hfalse'
    rw [hL] at h
    have a1 := exc_mod2 (f' + r) (kk n D) (by omega)
    have a2 := exRefl_mod3 (c + kk n D - (f' + r) % kk n D + kk n D - 1) (kk n D) (by omega)
    have a3 := exc_mod2 (f + kk n D - 1) (kk n D) (by omega)
    rw [exc_link_congr n D (f + kk n D - 1) (c + kk n D - (f' + r) % kk n D + kk n D - 1)
      (by omega)]
    exact h
  have hfirst : f ∈ firsts n D := by
    simp only [firsts, robots, List.mem_filter, List.mem_range, beq_iff_eq]
    exact ⟨hfK, (exc_first_iff n D f _ hfK hD3).2 hD3⟩
  obtain ⟨_, _, r2, hr2, hbs2, hall2, hfalse2⟩ := fb_first_data n D hK2 _ hD3 f hfirst
  have hrr : r2 = r := by
    rcases lt_trichotomy r2 r with h | h | h
    · have := hD1 r2 h; rw [hfalse2] at this; simp at this
    · exact h
    · have := hall2 r h; rw [hD2] at this; simp at this
  refine ⟨f, hfirst, ?_⟩
  unfold blockNodes exReflB
  rw [hbs', hbs2, hrr]
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.length_map, List.length_range] at h1
  simp only [List.getElem_map, List.getElem_reverse, List.getElem_range, List.length_map,
    List.length_range]
  rw [hσ]
  congr 1
  apply exc_pj_congr
  have a1 := exc_mod2 (f' + i) (kk n D) (by omega)
  have a2 := exc_mod2 (c + kk n D - (f' + i) % kk n D) (kk n D) (by omega)
  have a3 := exc_mod2 (f + (r + 1 - 1 - i)) (kk n D) (by omega)
  omega

/-- With one odd block, exactly one of the two central moves was made. -/
theorem exRefl_center (n : ℕ) (D : ℕ → ℕ) (hK0 : 0 < kk n D) (a : ℕ) (ha : firsts n D = [a])
    (hlen : (blockNodes n D a).length = kk n D) (hodd : kk n D % 2 = 1) (h3 : 3 ≤ kk n D)
    (done : List (ℕ × ℕ)) (hsel : Selection n D done) (hrest : tcRest n D done = []) :
    ((blockNodes n D a).getD (kk n D / 2) 0, (blockNodes n D a).getD (kk n D / 2 - 1) 0) ∈ done ↔
      ((blockNodes n D a).getD (kk n D / 2) 0, (blockNodes n D a).getD (kk n D / 2 + 1) 0) ∉ done := by
  have haK : a < kk n D := by
    have : a ∈ firsts n D := by rw [ha]; simp
    simp only [firsts, robots, List.mem_filter, List.mem_range] at this
    exact this.1
  have hT : tcPlayers n D = sRotTC n D (blockNodes n D a) := by
    show (firsts n D).flatMap (fun f => sRotTC n D (blockNodes n D f)) = _
    rw [ha]; simp
  generalize hc : (blockNodes n D a).getD (kk n D / 2) 0 = c
  generalize hl : (blockNodes n D a).getD (kk n D / 2 - 1) 0 = l
  generalize hr : (blockNodes n D a).getD (kk n D / 2 + 1) 0 = r
  have hTC : sRotTC n D (blockNodes n D a) =
      (if lexLe (viewAt n D r) (viewAt n D l) then [(c, l)] else []) ++
        (if lexLe (viewAt n D l) (viewAt n D r) then [(c, r)] else []) := by
    unfold sRotTC
    simp only [hlen, hodd, ite_true, hc, hl, hr]
  have hne : l ≠ r := by
    intro e
    have hbs : bsize n D a = kk n D := by rw [← exRefl_bn_length]; exact hlen
    rw [← hl, ← hr, exc_block_getD n D a _ (by omega), exc_block_getD n D a _ (by omega)] at e
    have := sRot_pj_mod_inj n D hK0 _ _ e
    have := exc_mod2 (a + (kk n D / 2 - 1)) (kk n D) (by omega)
    have := exc_mod2 (a + (kk n D / 2 + 1)) (kk n D) (by omega)
    omega
  have hmemT : ∀ y, (c, y) ∈ tcPlayers n D → y = l ∨ y = r := by
    intro y hy
    rw [hT, hTC, List.mem_append] at hy
    rcases hy with h | h
    · split at h
      · left; simpa using h
      · simp at h
    · split at h
      · right; simpa using h
      · simp at h
  have hsome : ∃ y, (c, y) ∈ tcPlayers n D := by
    rw [hT, hTC]
    cases hlr : lexLe (viewAt n D r) (viewAt n D l)
    · exact ⟨r, by simp [fb_lexLe_total _ _ hlr]⟩
    · exact ⟨l, by simp⟩
  obtain ⟨y0, hy0⟩ := hsome
  have hcd : c ∈ done.map Prod.fst := by
    have h := List.filter_eq_nil_iff.1 hrest _ hy0
    simpa using h
  obtain ⟨⟨c', y⟩, hyd, hyc⟩ := List.mem_map.1 hcd
  simp only at hyc
  subst hyc
  have hy := hmemT y (hsel.1.subset hyd)
  constructor
  · intro h1 h2
    have := List.inj_on_of_nodup_map hsel.2 h1 h2 rfl
    simp only [Prod.mk.injEq, true_and] at this
    exact hne this
  · intro h2
    rcases hy with rfl | rfl
    · exact hyd
    · exact absurd hyd h2

/-- The walkers of the reflected origin are those of the origin, reflected, in reverse order and
possibly listed from the other block. -/
theorem exRefl_walkers (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (D : ℕ → ℕ) (hsumD : ∑ z ∈ Finset.range n, D z = k) (hfin : IsFinal n D)
    (hfin' : IsFinal n (fun z => D (bw n 0 z))) (done done' : List (ℕ × ℕ))
    (hsel : Selection n D done) (hrest : tcRest n D done = [])
    (hdone : ∀ x y, x < n → y < n → ((x, y) ∈ done' ↔ (bw n 0 x, bw n 0 y) ∈ done)) :
    (∃ m, (walkers n (fun z => D (bw n 0 z)) done').map (exReflW n) =
        ((walkers n D done).rotate m).reverse) ∧
      ∀ w ∈ walkers n (fun z => D (bw n 0 z)) done', w.1 < n := by
  have hn : 0 < n := by omega
  have : NeZero n := ⟨by omega⟩
  have hfb := final_blocks n k hk hkn hc D hsumD hfin
  have hsumD' : ∑ z ∈ Finset.range n, D (bw n 0 z) = k := (tcRefl_sum n D 0).trans hsumD
  have hfb' := final_blocks n k hk hkn hc _ hsumD' hfin'
  have hk0 : 0 < kk n D := by rw [hfb.1]; omega
  have hK2 : 2 ≤ kk n D := by rw [hfb.1]; omega
  have hKK : kk n (fun z => D (bw n 0 z)) = kk n D := by rw [hfb.1, hfb'.1]
  have hK2' : 2 ≤ kk n (fun z => D (bw n 0 z)) := by rw [hKK]; exact hK2
  obtain ⟨m0, hm0⟩ := fb_exists_false n D hK2 (by rw [hfb.1]; exact hkn) hfb.2.1
  obtain ⟨m0', hm0'⟩ := fb_exists_false n _ hK2' (by rw [hfb'.1]; exact hkn) hfb'.2.1
  obtain ⟨_, c, hcK, hσ⟩ := sRefl_index n D hn hk0
  have F1 := fun f' hf' => exRefl_block n D hn hK2 hKK c hcK hσ m0' hm0' f' hf'
  have hlt' : ∀ f' ∈ firsts n (fun z => D (bw n 0 z)), f' < kk n D := by
    intro f' hf'
    simp only [firsts, robots, List.mem_filter, List.mem_range, beq_iff_eq] at hf'
    rw [← hKK]; exact hf'.1
  have hinj : ∀ f' ∈ firsts n (fun z => D (bw n 0 z)), ∀ g' ∈ firsts n (fun z => D (bw n 0 z)),
      blockNodes n (fun z => D (bw n 0 z)) f' = blockNodes n (fun z => D (bw n 0 z)) g' →
        f' = g' := by
    intro f' hf' g' hg' e
    have e0 : (blockNodes n (fun z => D (bw n 0 z)) f').getD 0 0 =
        (blockNodes n (fun z => D (bw n 0 z)) g').getD 0 0 := by rw [e]
    rw [exc_block_getD _ _ f' 0 (by unfold bsize; omega),
      exc_block_getD _ _ g' 0 (by unfold bsize; omega)] at e0
    have h1 := hlt' f' hf'
    have h2 := hlt' g' hg'
    rw [← hKK] at h1 h2
    exact fb_pj_inj n _ (by omega) f' g' h1 h2 (by simpa using e0)
  have hnd : (firsts n D).Nodup := List.Nodup.filter _ List.nodup_range
  have hnd' : (firsts n (fun z => D (bw n 0 z))).Nodup := List.Nodup.filter _ List.nodup_range
  have hlen3 : ∀ f ∈ firsts n D, 3 ≤ (blockNodes n D f).length := by
    intro f hf
    have := hfb.2.2.2.2.1 f hf
    rw [exRefl_bn_length]
    omega
  have hbl := fun f => exRot_bn_lt n D hn f
  have hpar : kk n (fun z => D (bw n 0 z)) % 2 = kk n D % 2 := by rw [hKK]
  by_cases hodd : kk n D % 2 = 1
  · have hodd' : kk n (fun z => D (bw n 0 z)) % 2 = 1 := by rw [hpar]; exact hodd
    have h1 := hfb.2.2.2.2.2 (by rw [← hfb.1]; exact hodd)
    have h1' := hfb'.2.2.2.2.2 (by rw [← hfb.1]; exact hodd)
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.1 h1
    obtain ⟨a', ha'⟩ := List.length_eq_one_iff.1 h1'
    obtain ⟨f, hf, hbn⟩ := F1 a' (by rw [ha']; simp)
    rw [ha, List.mem_singleton] at hf
    subst hf
    have hsz : bsize n D f = kk n D := exRefl_single n D hK2 m0 hm0 f ha
    have hlenA : (blockNodes n D f).length = kk n D := by rw [exRefl_bn_length, hsz]
    have hfa : f ∈ firsts n D := by rw [ha]; simp
    rw [exRot_walk_odd n _ done' hodd' a' ha', exRot_walk_odd n D done hodd f ha, hbn]
    refine ⟨⟨0, ?_⟩, exRot_W1_lt n hn _ (exReflB_lt n _) _⟩
    rw [List.rotate_zero, exRefl_W1_rev]
    have key : (done'.contains ((exReflB n (blockNodes n D f)).getD
          ((exReflB n (blockNodes n D f)).length / 2) 0,
        (exReflB n (blockNodes n D f)).getD ((exReflB n (blockNodes n D f)).length / 2 + 1) 0)) =
        !(done.contains ((blockNodes n D f).getD ((blockNodes n D f).length / 2) 0,
          (blockNodes n D f).getD ((blockNodes n D f).length / 2 + 1) 0)) := by
      rw [exReflB_length, exRefl_getD n _ _ (by omega), exRefl_getD n _ _ (by omega), hlenA,
        show kk n D - 1 - kk n D / 2 = kk n D / 2 by omega,
        show kk n D - 1 - (kk n D / 2 + 1) = kk n D / 2 - 1 by omega]
      have hb := exRefl_center n D hk0 f ha hlenA hodd (by omega) done hsel hrest
      have l1 := exRot_getD_lt n hn _ (hbl f) (kk n D / 2)
      have l2 := exRot_getD_lt n hn _ (hbl f) (kk n D / 2 - 1)
      have hd := hdone _ _ (sRot_bw_lt n 0 ((blockNodes n D f).getD (kk n D / 2) 0))
        (sRot_bw_lt n 0 ((blockNodes n D f).getD (kk n D / 2 - 1) 0))
      rw [tcRefl_inv n 0 _ l1, tcRefl_inv n 0 _ l2] at hd
      have bb : ∀ b1 b2 : Bool, (b1 = true ↔ ¬ b2 = true) → b1 = !b2 := by decide
      apply bb
      rw [List.contains_iff_mem, List.contains_iff_mem, hd, hb]
    rw [key, exRefl_W1 n _ (hbl f) (by omega)]
  · have hodd' : ¬ kk n (fun z => D (bw n 0 z)) % 2 = 1 := by rw [hpar]; exact hodd
    have W2 : ∀ f ∈ firsts n D, ∀ g ∈ firsts n D,
        (exW2 n (exReflB n (blockNodes n D f)) (exReflB n (blockNodes n D g))).map (exReflW n) =
          (exW2 n (blockNodes n D g) (blockNodes n D f)).reverse := by
      intro f hf g hg
      have := hlen3 f hf
      have := hlen3 g hg
      exact exRefl_W2 n _ _ (hbl f) (hbl g) (by omega) (by omega)
    rcases exRot_len12 _ hfb.2.2.1 hfb.2.2.2.1 with ⟨a, ha⟩ | ⟨a, b, hab⟩ <;>
      rcases exRot_len12 _ hfb'.2.2.1 hfb'.2.2.2.1 with ⟨a', ha'⟩ | ⟨a', b', hab'⟩
    · obtain ⟨f, hf, hbn⟩ := F1 a' (by rw [ha']; simp)
      have hfa := hf
      rw [ha, List.mem_singleton] at hf
      subst hf
      rw [exRot_walk_one n _ done' hodd' a' ha', exRot_walk_one n D done hodd f ha, hbn]
      refine ⟨⟨0, ?_⟩, exRot_W2_lt n hn _ _ (exReflB_lt n _) (exReflB_lt n _)⟩
      rw [List.rotate_zero, W2 f hfa f hfa]
    · exfalso
      obtain ⟨x, hx, hbx⟩ := F1 a' (by rw [hab']; simp)
      obtain ⟨y, hy, hby⟩ := F1 b' (by rw [hab']; simp)
      rw [ha, List.mem_singleton] at hx hy
      subst hx hy
      have := hinj a' (by rw [hab']; simp) b' (by rw [hab']; simp) (hbx.trans hby.symm)
      rw [hab'] at hnd'
      simp [this] at hnd'
    · exfalso
      have hs' := exRefl_single n _ hK2' m0' hm0' a' ha'
      obtain ⟨x, hx, hbx⟩ := F1 a' (by rw [ha']; simp)
      have hsx : bsize n D x = kk n D := by
        have := congrArg List.length hbx
        rw [exReflB_length, exRefl_bn_length, exRefl_bn_length, hs', hKK] at this
        exact this.symm
      have e1 := exRefl_full n D hK2 m0 hm0 x hx hsx a (by rw [hab]; simp)
      have e2 := exRefl_full n D hK2 m0 hm0 x hx hsx b (by rw [hab]; simp)
      rw [hab] at hnd
      simp [e1, e2] at hnd
    · have ma' : a' ∈ firsts n (fun z => D (bw n 0 z)) := by rw [hab']; simp
      have mb' : b' ∈ firsts n (fun z => D (bw n 0 z)) := by rw [hab']; simp
      obtain ⟨x, hx, hbx⟩ := F1 a' ma'
      obtain ⟨y, hy, hby⟩ := F1 b' mb'
      have hne : x ≠ y := by
        intro e
        subst e
        have := hinj a' ma' b' mb' (hbx.trans hby.symm)
        rw [hab'] at hnd'
        simp [this] at hnd'
      have ma : a ∈ firsts n D := by rw [hab]; simp
      have mb : b ∈ firsts n D := by rw [hab]; simp
      rw [exRot_walk_two n _ done' hodd' a' b' hab', exRot_walk_two n D done hodd a b hab, hbx, hby]
      refine ⟨?_, fun w hw => ?_⟩
      · rw [List.map_append, W2 x hx y hy, W2 y hy x hx, ← List.reverse_append]
        rw [hab] at hx hy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact absurd rfl hne
        · exact ⟨0, by rw [List.rotate_zero]⟩
        · refine ⟨(exW2 n (blockNodes n D y) (blockNodes n D x)).length, ?_⟩
          rw [List.rotate_append_length_eq]
        · exact absurd rfl hne
      · rcases List.mem_append.1 hw with hw | hw
        · exact exRot_W2_lt n hn _ _ (exReflB_lt n _) (exReflB_lt n _) w hw
        · exact exRot_W2_lt n hn _ _ (exReflB_lt n _) (exReflB_lt n _) w hw

/-! ### Steps, moves and players under the reflection -/

theorem exRefl_zip_reverse {α β : Type} (l : List α) (l' : List β) (h : l.length = l'.length) :
    l.reverse.zip l'.reverse = (l.zip l').reverse := by
  apply List.ext_getElem
  · simp [h]
  · intro i h1 h2
    simp only [List.getElem_zip, List.getElem_reverse, List.length_zip, h, min_self]

theorem exRefl_zip (n : ℕ) (W W' : List (ℕ × ℕ × Bool)) (steps : List ℕ) (m : ℕ)
    (hW : W'.map (exReflW n) = (W.rotate m).reverse) (hlen : steps.length = W.length) :
    (W'.zip (steps.rotate m).reverse).map (Prod.map (exReflW n) id) =
      ((W.zip steps).rotate m).reverse := by
  rw [← List.zip_map_left, hW, exRefl_zip_reverse _ _ (by simp [hlen]),
    exRot_zip_rotate _ _ _ hlen.symm]

theorem exRefl_moves (n : ℕ) [NeZero n] (W W' : List (ℕ × ℕ × Bool)) (steps : List ℕ) (m : ℕ)
    (hW : W'.map (exReflW n) = (W.rotate m).reverse) (hlen : steps.length = W.length) :
    (walkerMoves n W' (steps.rotate m).reverse).map (tcReflPair n 0) =
      ((walkerMoves n W steps).rotate m).reverse := by
  unfold walkerMoves
  rw [List.map_map, ← List.map_rotate, ← List.map_reverse, ← exRefl_zip n W W' steps m hW hlen,
    List.map_map]
  apply List.map_congr_left
  intro q _
  simp [tcReflPair, exReflW, exRefl_step]

theorem exRefl_players (n : ℕ) [NeZero n] (W W' : List (ℕ × ℕ × Bool)) (steps : List ℕ) (m : ℕ)
    (hW : W'.map (exReflW n) = (W.rotate m).reverse) (hlen : steps.length = W.length) (a b : ℕ)
    (ha : a < n) (hb : b < n) (hmem : (bw n 0 a, bw n 0 b) ∈ walkerPlayers n W steps) :
    (a, b) ∈ walkerPlayers n W' (steps.rotate m).reverse := by
  unfold walkerPlayers at hmem ⊢
  simp only [List.mem_map, List.mem_filter] at hmem ⊢
  obtain ⟨q, ⟨hq, hP⟩, hG⟩ := hmem
  have hq' : q ∈ (W'.zip (steps.rotate m).reverse).map (Prod.map (exReflW n) id) := by
    rw [exRefl_zip n W W' steps m hW hlen, List.mem_reverse, List.mem_rotate]; exact hq
  obtain ⟨q', hq'm, rfl⟩ := List.mem_map.1 hq'
  refine ⟨q', ⟨hq'm, hP⟩, ?_⟩
  simp only [Prod.map_fst, Prod.map_snd, exReflW, id_eq, Prod.mk.injEq,
    ← exRefl_step] at hG
  rw [Prod.mk.injEq]
  exact ⟨tcRefl_inj n 0 _ _ (exRot_step_lt n _ _ _) ha hG.1,
    tcRefl_inj n 0 _ _ (exRot_step_lt n _ _ _) hb hG.2⟩

theorem exRefl_bound_iff (W : List (ℕ × ℕ × Bool)) (steps : List ℕ)
    (hlen : steps.length = W.length) :
    (∀ i, steps.getD i 0 ≤ (W.getD i (0, 0, true)).2.1) ↔ ∀ q ∈ W.zip steps, q.2 ≤ q.1.2.1 := by
  constructor
  · intro h q hq
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
    have hi1 : i < W.length := by simp at hi; omega
    have hi2 : i < steps.length := by omega
    have := h i
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1,
      List.getElem?_eq_getElem hi2] at this
    simpa [List.getElem_zip] using this
  · intro h i
    by_cases hi : i < W.length
    · have hi2 : i < steps.length := by omega
      have hm : (W[i], steps[i]) ∈ W.zip steps := by
        have : (W.zip steps)[i]'(by simp; omega) = (W[i], steps[i]) := by simp [List.getElem_zip]
        rw [← this]; exact List.getElem_mem _
      have := h _ hm
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
        List.getElem?_eq_getElem hi2]
      simpa using this
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      exact Nat.zero_le _

theorem exRefl_bound (n : ℕ) (W W' : List (ℕ × ℕ × Bool)) (steps : List ℕ) (m : ℕ)
    (hW : W'.map (exReflW n) = (W.rotate m).reverse) (hlen : steps.length = W.length)
    (hb : ∀ i, steps.getD i 0 ≤ (W.getD i (0, 0, true)).2.1) (i : ℕ) :
    ((steps.rotate m).reverse).getD i 0 ≤ (W'.getD i (0, 0, true)).2.1 := by
  have hlen' : W'.length = W.length := by simpa using congrArg List.length hW
  revert i
  rw [exRefl_bound_iff W' _ (by simp [hlen, hlen'])]
  intro q hq
  have h1 := (exRefl_bound_iff W steps hlen).1 hb
  have : Prod.map (exReflW n) id q ∈ W.zip steps := by
    have := List.mem_map_of_mem (f := Prod.map (exReflW n) id) hq
    rw [exRefl_zip n W W' steps m hW hlen, List.mem_reverse, List.mem_rotate] at this
    exact this
  exact h1 (Prod.map (exReflW n) id q) this

/-- Counting the moves into (or out of) a node of the reflected list. -/
theorem exRefl_cnt (n : ℕ) [NeZero n] (l' l : List (ℕ × ℕ))
    (hperm : (l'.map (tcReflPair n 0)).Perm l) (f : ℕ × ℕ → ℕ) (hf : ∀ q ∈ l', f q < n)
    (hfr : ∀ q, f (tcReflPair n 0 q) = bw n 0 (f q)) (z : ℕ) (hz : z < n) :
    (l'.filter fun q => f q == z).length = (l.filter fun q => f q == bw n 0 z).length := by
  rw [← (hperm.filter (fun q => f q == bw n 0 z)).length_eq, List.filter_map, List.length_map]
  congr 1
  apply List.filter_congr
  intro q hq
  simp only [Function.comp_apply, hfr]
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq]
  exact ⟨fun h => by rw [h], fun h => tcRefl_inj n 0 _ _ (hf q hq) hz h⟩

/-! ### The origin of the reflected configuration -/

/-- An origin of `g` whose walkers play the reflected pair gives an origin of the configuration
reflected about `0` whose walkers play the pair. -/
theorem exRefl_back (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (g : ℕ → ℕ) (hsum : ∑ z ∈ Finset.range n, g z = k) (hcap : ∀ z < n, g z ≤ 2)
    (a b : ℕ) (ha : a < n) (hb : b < n)
    (D : ℕ → ℕ) (done : List (ℕ × ℕ)) (steps : List ℕ) (hEX : EXFrom n g D done steps)
    (hmem : (bw n 0 a, bw n 0 b) ∈ walkerPlayers n (walkers n D done) steps) :
    ∃ D' done' steps', EXFrom n (fun z => g (bw n 0 z)) D' done' steps' ∧
      (a, b) ∈ walkerPlayers n (walkers n D' done') steps' := by
  have hn : 0 < n := by omega
  have : NeZero n := ⟨by omega⟩
  have hsumD : ∑ z ∈ Finset.range n, D z = k :=
    tc_ex_origin_mass n k hk hkn g D done steps hsum hcap hEX
  obtain ⟨hfin, hsel, hrest, hslen, hsb, hsame⟩ := hEX
  obtain ⟨hfin', hP⟩ := tcRefl_final n k hk hkn hc D hsumD hfin 0
  obtain ⟨done', hmem', hnd', hsub'⟩ : ∃ l : List (ℕ × ℕ),
      (∀ q, q ∈ l ↔ q ∈ tcPlayers n (fun z => D (bw n 0 z)) ∧ tcReflPair n 0 q ∈ done) ∧
        l.Nodup ∧ l.Sublist (tcPlayers n (fun z => D (bw n 0 z))) :=
    ⟨((tcPlayers n (fun z => D (bw n 0 z))).filter
        fun q => decide (tcReflPair n 0 q ∈ done)).dedup,
      fun q => by simp only [List.mem_dedup, List.mem_filter, decide_eq_true_eq],
      List.nodup_dedup _, (List.dedup_sublist _).trans (List.filter_sublist ..)⟩
  have hlt' : ∀ q ∈ done', q.1 < n ∧ q.2 < n := fun q hq =>
    tcRot_lt n hn _ q ((hmem' q).1 hq).1
  have hinj : ∀ q ∈ done', ∀ q' ∈ done', tcReflPair n 0 q = tcReflPair n 0 q' → q = q' := by
    intro q hq q' hq' h
    simp only [tcReflPair, Prod.mk.injEq] at h
    exact Prod.ext (tcRefl_inj n 0 _ _ (hlt' q hq).1 (hlt' q' hq').1 h.1)
      (tcRefl_inj n 0 _ _ (hlt' q hq).2 (hlt' q' hq').2 h.2)
  have hperm : (done'.map (tcReflPair n 0)).Perm done := by
    rw [List.perm_ext_iff_of_nodup (List.Nodup.map_on hinj hnd')
      (List.Nodup.of_map Prod.fst hsel.2)]
    intro z
    constructor
    · intro hz
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hz
      exact ((hmem' q).1 hq).2
    · intro hz
      have hzl := tcRot_lt n hn D z (hsel.1.subset hz)
      have e1 := tcRefl_inv n 0 z.1 hzl.1
      have e2 := tcRefl_inv n 0 z.2 hzl.2
      have hz' : tcReflPair n 0 (bw n 0 z.1, bw n 0 z.2) = z := by
        simp only [tcReflPair, e1, e2]
      refine List.mem_map.2 ⟨(bw n 0 z.1, bw n 0 z.2), ?_, hz'⟩
      rw [hmem']
      refine ⟨(hP _ _ (sRot_bw_lt n _ _) (sRot_bw_lt n _ _)).2 ?_, by rw [hz']; exact hz⟩
      rw [e1, e2]; exact hsel.1.subset hz
  have hfst : (done'.map Prod.fst).Nodup := by
    apply List.Nodup.of_map (bw n 0)
    rw [List.map_map]
    have h := (hperm.map Prod.fst).symm
    rw [List.map_map] at h
    exact h.nodup_iff.1 hsel.2
  have hdone : ∀ x y, x < n → y < n → ((x, y) ∈ done' ↔ (bw n 0 x, bw n 0 y) ∈ done) := by
    intro x y hx hy
    rw [hmem']
    exact ⟨fun h => h.2, fun h => ⟨(hP x y hx hy).2 (hsel.1.subset h), h⟩⟩
  have hrest' : tcRest n (fun z => D (bw n 0 z)) done' = [] := by
    unfold tcRest
    rw [List.filter_eq_nil_iff]
    rintro ⟨x, y⟩ hq
    have hql := tcRot_lt n hn _ (x, y) hq
    have hq2 : (bw n 0 x, bw n 0 y) ∈ tcPlayers n D := (hP x y hql.1 hql.2).1 hq
    have h := List.filter_eq_nil_iff.1 hrest _ hq2
    simp only [List.elem_eq_mem, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not,
      not_not, List.mem_map, Prod.exists, exists_and_right, exists_eq_right] at h ⊢
    obtain ⟨c, hcd⟩ := h
    obtain ⟨⟨p1, p2⟩, hp, hpe⟩ := List.mem_map.1 (hperm.mem_iff.2 hcd)
    simp only [tcReflPair, Prod.mk.injEq] at hpe
    have e : p1 = x := tcRefl_inj n 0 _ _ (hlt' _ hp).1 hql.1 hpe.1
    subst e
    exact ⟨p2, hp⟩
  obtain ⟨⟨m, hWm⟩, hWlt⟩ :=
    exRefl_walkers n k hk hkn hc D hsumD hfin hfin' done done' hsel hrest hdone
  refine ⟨_, done', (steps.rotate m).reverse,
    ⟨hfin', ⟨hsub', hfst⟩, hrest', ?_, ?_, ?_⟩, ?_⟩
  · have := congrArg List.length hWm
    simp only [List.length_map, List.length_reverse, List.length_rotate] at this
    rw [List.length_reverse, List.length_rotate, hslen, this]
  · exact exRefl_bound n _ _ steps m hWm hslen hsb
  · intro z hz
    have h := hsame (bw n 0 z) (sRot_bw_lt n _ _)
    have hMp : ((walkerMoves n (walkers n (fun z => D (bw n 0 z)) done')
        (steps.rotate m).reverse).map (tcReflPair n 0)).Perm (walkerMoves n (walkers n D done) steps) := by
      rw [exRefl_moves n _ _ steps m hWm hslen]
      exact (List.reverse_perm _).trans (List.rotate_perm _ _)
    have hMlt : ∀ q ∈ walkerMoves n (walkers n (fun z => D (bw n 0 z)) done')
        (steps.rotate m).reverse, q.1 < n ∧ q.2 < n := by
      intro q hq
      unfold walkerMoves at hq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
      exact ⟨hWlt _ (List.of_mem_zip hp).1, exRot_step_lt n _ _ _⟩
    have hc1 : applyMoves (fun z => D (bw n 0 z)) done' z = applyMoves D done (bw n 0 z) := by
      simp only [applyMoves]
      rw [exRefl_cnt n done' done hperm Prod.snd (fun q hq => (hlt' q hq).2) (fun _ => rfl) z hz,
        exRefl_cnt n done' done hperm Prod.fst (fun q hq => (hlt' q hq).1) (fun _ => rfl) z hz]
    show g (bw n 0 z) = _
    rw [h]
    show applyMoves D done (bw n 0 z) + _ - _ =
      applyMoves (fun z => D (bw n 0 z)) done' z + _ - _
    rw [hc1, exRefl_cnt n _ _ hMp Prod.snd (fun q hq => (hMlt q hq).2) (fun _ => rfl) z hz,
      exRefl_cnt n _ _ hMp Prod.fst (fun q hq => (hMlt q hq).1) (fun _ => rfl) z hz]
  · exact exRefl_players n _ _ steps m hWm hslen a b ha hb hmem

/-- The reflection about `0`. -/
theorem exRefl_zero (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (g : ℕ → ℕ) (hsum : ∑ z ∈ Finset.range n, g z = k)
    (hcap : ∀ z < n, g z ≤ 2) (x y : ℕ) (hx : x < n) (hy : y < n) :
    (∃ D done steps, EXFrom n (fun z => g (bw n 0 z)) D done steps ∧
        (x, y) ∈ walkerPlayers n (walkers n D done) steps) ↔
      ∃ D done steps, EXFrom n g D done steps ∧
        (bw n 0 x, bw n 0 y) ∈ walkerPlayers n (walkers n D done) steps := by
  have : NeZero n := ⟨by omega⟩
  constructor
  · rintro ⟨D, done, steps, hEX, hmem⟩
    have hsum' : ∑ z ∈ Finset.range n, g (bw n 0 z) = k := (tcRefl_sum n g 0).trans hsum
    have hcap' : ∀ z < n, g (bw n 0 z) ≤ 2 := fun z _ => hcap _ (sRot_bw_lt n _ _)
    obtain ⟨D', done', steps', hEX', hmem'⟩ := exRefl_back n k hk hkn hc (fun z => g (bw n 0 z))
      hsum' hcap' (bw n 0 x) (bw n 0 y) (sRot_bw_lt n _ _) (sRot_bw_lt n _ _) D done
      steps hEX (by rw [tcRefl_inv n 0 x hx, tcRefl_inv n 0 y hy]; exact hmem)
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hEX'
    refine ⟨D', done', steps', ⟨h1, h2, h3, h4, h5, fun z hz => ?_⟩, hmem'⟩
    rw [← h6 z hz]
    show g z = g (bw n 0 (bw n 0 z))
    rw [tcRefl_inv n 0 z hz]
  · rintro ⟨D, done, steps, hEX, hmem⟩
    exact exRefl_back n k hk hkn hc g hsum hcap x y hx hy D done steps hEX hmem

/-- **Exploration readings commute with reflections** (for at most 2 robots on a node). -/
theorem ex_refl (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (g : ℕ → ℕ) (hsum : ∑ z ∈ Finset.range n, g z = k)
    (hcap : ∀ z < n, g z ≤ 2) (a x y : ℕ) (hx : x < n) (hy : y < n) :
    (∃ D done steps, EXFrom n (fun z => g (bw n a z)) D done steps ∧
        (x, y) ∈ walkerPlayers n (walkers n D done) steps) ↔
      ∃ D done steps, EXFrom n g D done steps ∧
        (bw n a x, bw n a y) ∈ walkerPlayers n (walkers n D done) steps := by
  have hn : 0 < n := by omega
  have : NeZero n := ⟨by omega⟩
  have hfun : (fun z => g (bw n a z)) = fun z => (fun w => g (fw n a w)) (bw n 0 z) := by
    funext z
    show g (bw n a z) = g (fw n a (bw n 0 z))
    rw [sRefl_bw_fw n hn]
  have hrot := ex_rot n k hk hkn hc g hsum hcap a (bw n 0 x) (bw n 0 y)
    (sRot_bw_lt n _ _) (sRot_bw_lt n _ _)
  rw [sRefl_bw_fw n hn, sRefl_bw_fw n hn] at hrot
  rw [hfun]
  exact (exRefl_zero n k hk hkn hc (fun w => g (fw n a w)) ((sRefl_sum_rot n hn g a).trans hsum)
    (fun z _ => hcap _ (sRot_fw_lt n _ _)) x y hx hy).trans hrot

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams
