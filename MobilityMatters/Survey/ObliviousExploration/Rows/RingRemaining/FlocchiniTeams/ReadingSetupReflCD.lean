module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.Rules
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpOcc
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.ExploreCover
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.ReadingBlocks
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.ReadingSetupRot
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.ReadingSetupReflIdx
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.ReadingSetupReflBlocks
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.ReadingSetupReflMirror
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.ReadingSetupReflAB2
public import MobilityMatters.Survey.ObliviousExploration.Shared.DupCdrPlayersCongr

@[expose] public section

/-!
# Type C and D players under the reflection `z ↦ -z`

Subtask of hub task 2512 (FlocchiniTeams/ReadingSetupRefl.lean, `setupPlayers_refl`).
[Flocchini2013Ring] Algorithmica 65(3) 2013, Section 3 (Set-Up types pp.8-9, Tower-Creation p.15).
`g'` is the reflection `fun z => g (bw n 0 z)`; robot `j` of `g'` is robot `c + kk - j % kk` of `g` (`sRefl_index`).

Proof.  Type C: the leaders correspond (`sRefl_leader`); a leader is a border robot
(`sRefl_leader_border`) and no robot is isolated (type C), so its two links differ and `inward`
reflects (`sRefl_inward`); transfer through `j ↦ c + kk - j % kk` (`sRAB_transfer`).
Type D: every block of `g'` is the reversed reflected block of a block of `g` (`cdR_block`, as
`exRefl_block` of ReadingEXRefl.lean, which cannot be imported here); by `final_blocks` blocks have
at least `k / 2 ≥ 9` robots, and the players of a reversed reflected block are the reflected players
(`cdR_tc`: odd block, `l` and `r` swap with the two view tests; even block, the two pairs swap).
This gives one inclusion; the other is the same inclusion for `g'`, whose reflection agrees with `g`
on the nodes (`cdR_players_congr`, as `to_players_congr`).

| Item | Lean | Status | `#print axioms` |
|---|---|---|---|
| type C players commute with the reflection | `sRefl_playersC` | PROVED | propext, Classical.choice, Quot.sound |
| type D players commute with the reflection | `sRefl_playersD` | PROVED | propext, Classical.choice, Quot.sound |
| blocks of the reflection are reflected blocks | `cdR_block` | PROVED | propext, Classical.choice, Quot.sound |
| players of a reflected block | `cdR_tc` | PROVED | propext, Classical.choice, Quot.sound |
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

open MobilityMatters.Assemble.GraphRobots

/-! ### Type C -/

/-- Type C players commute with the reflection `z ↦ -z`. For `n`, `k` with `17 ≤ k < n`, `n` coprime to `k`, a configuration `g` with at most one robot per node, `k` robots in total and `kind n g = .C`, the pair `(x, y)` of nodes below `n` is in `playersC` of the reflected configuration `fun z => g (bw n 0 z)` iff the reflected pair `(bw n 0 x, bw n 0 y)` is in `playersC n g`. The type C half of the parent `setupPlayers_refl` (task 2512); proved via `sRefl_index`, `sRefl_leader` and `sRefl_inward`. -/
theorem sRefl_playersC (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (g : ℕ → ℕ) (hsum : ∑ z ∈ Finset.range n, g z = k) (hfree : ∀ z < n, g z ≤ 1)
    (hkind : kind n g = .C) (x y : ℕ) (hx : x < n) (hy : y < n) :
    (x, y) ∈ playersC n (fun z => g (bw n 0 z)) ↔ (bw n 0 x, bw n 0 y) ∈ playersC n g := by
  have hn : 0 < n := by omega
  have : NeZero n := ⟨by omega⟩
  have hK0 : kk n g = k := (filter_length_eq_sum g n hfree).trans hsum
  have hk0 : 0 < kk n g := by omega
  obtain ⟨hK, c, hc', hσ⟩ := sRefl_index n g hn hk0
  have hbr := sRefl_exists_broken n k (by omega) hkn hc g hsum hfree
  have hnoiso : ∀ j < kk n g, isolated n g j = false := by
    intro j hj
    unfold kind at hkind
    by_cases h1 : (robots n g).any (isolated n g) = true
    · simp only [h1, ↓reduceIte] at hkind; exact absurd hkind (by decide)
    · cases hi : isolated n g j
      · rfl
      · exact absurd (List.any_eq_true.mpr ⟨j, List.mem_range.mpr hj, hi⟩) h1
  have hbord : ∀ j, leader n g j = true → link n g j ≠ link n g (j + kk n g - 1) := by
    intro j hl
    have hjm := Nat.mod_lt j hk0
    have e1 := sRot_link_congr n g j (j % kk n g) (Nat.mod_mod _ _).symm
    have e2 : link n g (j + kk n g - 1) = link n g (j % kk n g + kk n g - 1) := by
      apply sRot_link_congr
      rw [show j + kk n g - 1 = j + (kk n g - 1) by omega,
        show j % kk n g + kk n g - 1 = j % kk n g + (kk n g - 1) by omega]
      exact Nat.ModEq.add_right _ (Nat.mod_mod _ _).symm
    have hl' : leader n g (j % kk n g) = true := by
      rwa [sRot_leader_congr n g _ j (Nat.mod_mod _ _)]
    have hb := sRefl_leader_border n g hfree (by omega) hbr _ hjm hl'
    have hi := hnoiso _ hjm
    unfold isolated at hi
    rw [e1, e2]
    cases h1 : link n g (j % kk n g) <;> cases h2 : link n g (j % kk n g + kk n g - 1) <;>
      simp_all
  have hb' : ∀ j, leader n g (c + kk n g - j % kk n g) = true →
      link n (fun z => g (bw n 0 z)) j ≠ link n (fun z => g (bw n 0 z)) (j + kk n g - 1) := by
    intro j hl
    rw [sRefl_link n g hn hk0 c hc' hK hσ j, sRefl_link n g hn hk0 c hc' hK hσ (j + kk n g - 1),
      sRot_link_congr n g (c + kk n g - (j + kk n g - 1) % kk n g + kk n g - 1)
        (c + kk n g - j % kk n g) (sRAB_idx3 _ c j hk0)]
    exact (hbord _ hl).symm
  rw [sRot_mem_playersC, sRot_mem_playersC, hK]
  apply sRAB_transfer _ c hk0
  · intro j _
    rw [sRefl_leader n g hn hk0 c hc' hK hσ, hσ]
    constructor
    · rintro ⟨hl, h1, h2⟩
      refine ⟨hl, ?_, ?_⟩
      · rw [← h1, sRB_bw0_bw0 n _ (pj_occupied n g hk0 _).1]
      · rw [← h2, sRefl_inward n g hn hk0 c hc' hK hσ j (hb' j hl),
          sRB_bw0_bw0 n _ (sRot_inward_lt n g _)]
    · rintro ⟨hl, h1, h2⟩
      refine ⟨hl, ?_, ?_⟩
      · rw [h1, sRB_bw0_bw0 n x hx]
      · rw [sRefl_inward n g hn hk0 c hc' hK hσ j (hb' j hl), h2, sRB_bw0_bw0 n y hy]
  · intro a b h
    rw [sRot_leader_congr n g a b h, sRot_pj_congr n g a b h, sRot_inward_congr n g a b h]

/-! ### Type D: reflected blocks -/

/-- A block reflected by `z ↦ -z`, listed from the other end. -/
def cdReflB (n : ℕ) (b : List ℕ) : List ℕ := b.reverse.map (bw n 0)

/-- Three-way case split of `a % K` for `a < 3 * K`: `a % K` equals `a`, `a - K` or `a - 2 * K` according to whether `a < K`, `K ≤ a < 2 * K` or `2 * K ≤ a`. Extends `exc_mod2` (two cases, `a < 2 * K`); used in `cdR_block` to reduce the indices `c + 2 * kk n D - f' - r` and the link indices modulo `kk n D`. -/
theorem cdR_mod3 (a K : ℕ) (h : a < 3 * K) :
    (a < K ∧ a % K = a) ∨ (K ≤ a ∧ a < 2 * K ∧ a % K = a - K) ∨ (2 * K ≤ a ∧ a % K = a - 2 * K) := by
  by_cases h2 : a < 2 * K
  · rcases exc_mod2 a K h2 with h3 | h3
    · exact Or.inl h3
    · exact Or.inr (Or.inl ⟨h3.1, h2, h3.2⟩)
  · have e : a % K = (a - K) % K := Nat.mod_eq_sub_mod (by omega)
    rcases exc_mod2 (a - K) K (by omega) with h3 | h3
    · omega
    · exact Or.inr (Or.inr ⟨by omega, by omega⟩)

/-- Reflecting a block (`cdReflB`) keeps its length. Used when `cdR_tc` unfolds `sRotTC` on a reflected block. -/
theorem cdReflB_length (n : ℕ) (b : List ℕ) : (cdReflB n b).length = b.length := by
  simp [cdReflB]

/-- Entry `i` of the reflected block `cdReflB n b` (with `i < b.length`) is the reflection `bw n 0` of the entry of `b` at the mirrored position `b.length - 1 - i`. Used by `cdR_tc` to rewrite the view-test positions of `sRotTC` on a reversed reflected block. -/
theorem cdR_getD (n : ℕ) (b : List ℕ) (i : ℕ) (hi : i < b.length) :
    (cdReflB n b).getD i 0 = bw n 0 (b.getD (b.length - 1 - i) 0) := by
  unfold cdReflB
  rw [sRot_getD_map _ _ _ (by simpa using hi)]
  congr 1
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_reverse hi]

/-- The node list `blockNodes n g f` of the block starting at `f` has length `bsize n g f`. Used in `cdR_D_fwd` to turn the block-size bound `3 ≤ bsize` from `final_blocks` into `3 ≤ (blockNodes n g f).length` for `cdR_tc`. -/
theorem cdR_bn_length (n : ℕ) (g : ℕ → ℕ) (f : ℕ) : (blockNodes n g f).length = bsize n g f := by
  simp [blockNodes]

set_option maxHeartbeats 1000000 in
/-- The blocks of the reflection `z ↦ -z` are the reflected blocks (as `exRefl_block`). -/
theorem cdR_block (n : ℕ) (D : ℕ → ℕ) (hn : 0 < n) (hK2 : 2 ≤ kk n D)
    (hKK : kk n (fun z => D (bw n 0 z)) = kk n D) (c : ℕ) (hc : c < kk n D)
    (hσ : ∀ j, pj n (fun z => D (bw n 0 z)) j = bw n 0 (pj n D (c + kk n D - j % kk n D)))
    (m0 : ℕ) (hm0 : link n (fun z => D (bw n 0 z)) m0 = false)
    (f' : ℕ) (hf' : f' ∈ firsts n (fun z => D (bw n 0 z))) :
    ∃ f ∈ firsts n D, blockNodes n (fun z => D (bw n 0 z)) f' = cdReflB n (blockNodes n D f) := by
  have hK2' : 2 ≤ kk n (fun z => D (bw n 0 z)) := by rw [hKK]; exact hK2
  obtain ⟨hf'K, hfl', r, hr, hbs', hall', hfalse'⟩ := fb_first_data n _ hK2' m0 hm0 f' hf'
  rw [hKK] at hf'K hr hfl'
  have hL : ∀ j, link n (fun z => D (bw n 0 z)) j =
      link n D (c + kk n D - j % kk n D + kk n D - 1) :=
    sRefl_link n D hn (by omega) c hc hKK hσ
  obtain ⟨f, hfdef⟩ : ∃ f, f = (c + 2 * kk n D - f' - r) % kk n D := ⟨_, rfl⟩
  have hfK : f < kk n D := by rw [hfdef]; exact Nat.mod_lt _ (by omega)
  have hm3 := cdR_mod3 (c + 2 * kk n D - f' - r) (kk n D) (by omega)
  have hD1 : ∀ u < r, link n D (f + u) = true := by
    intro u hu
    have h := hall' (r - 1 - u) (by omega)
    rw [hL] at h
    have a1 := exc_mod2 (f' + (r - 1 - u)) (kk n D) (by omega)
    have a2 := cdR_mod3 (c + kk n D - (f' + (r - 1 - u)) % kk n D + kk n D - 1) (kk n D)
      (by omega)
    have a3 := exc_mod2 (f + u) (kk n D) (by omega)
    rw [exc_link_congr n D (f + u) (c + kk n D - (f' + (r - 1 - u)) % kk n D + kk n D - 1)
      (by omega)]
    exact h
  have hD2 : link n D (f + r) = false := by
    have h := hfl'
    rw [hL] at h
    have a1 := exc_mod2 (f' + kk n D - 1) (kk n D) (by omega)
    have a2 := cdR_mod3 (c + kk n D - (f' + kk n D - 1) % kk n D + kk n D - 1) (kk n D)
      (by omega)
    have a3 := exc_mod2 (f + r) (kk n D) (by omega)
    rw [exc_link_congr n D (f + r) (c + kk n D - (f' + kk n D - 1) % kk n D + kk n D - 1)
      (by omega)]
    exact h
  have hD3 : link n D (f + kk n D - 1) = false := by
    have h := hfalse'
    rw [hL] at h
    have a1 := exc_mod2 (f' + r) (kk n D) (by omega)
    have a2 := cdR_mod3 (c + kk n D - (f' + r) % kk n D + kk n D - 1) (kk n D) (by omega)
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
  unfold blockNodes cdReflB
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

theorem cdR_mem_ite (P : Prop) [Decidable P] (q p : ℕ × ℕ) :
    q ∈ (if P then [p] else []) ↔ P ∧ q = p := by
  split <;> simp [*]

/-- The Tower-Creation players of a reversed reflected block are the reflected players. -/
theorem cdR_tc (n : ℕ) (g : ℕ → ℕ) (hn : 0 < n) (b : List ℕ) (hb : ∀ z ∈ b, z < n)
    (h3 : 3 ≤ b.length) (x y : ℕ) (hx : x < n) (hy : y < n) :
    (x, y) ∈ sRotTC n (fun z => g (bw n 0 z)) (cdReflB n b) ↔
      (bw n 0 x, bw n 0 y) ∈ sRotTC n g b := by
  have : NeZero n := ⟨by omega⟩
  have hg : ∀ i, b.getD i 0 < n := by
    intro i
    rw [List.getD_eq_getElem?_getD]
    rcases h : b[i]? with _ | z
    · simpa using hn
    · simpa using hb z (List.mem_of_getElem? h)
  have hv : ∀ p < n, viewAt n (fun z => g (bw n 0 z)) (bw n 0 p) = viewAt n g p := by
    intro p hp; rw [sRefl_viewAt n g hn, sRB_bw0_bw0 n p hp]
  have hpair : ∀ a d, a < n → d < n →
      ((x, y) = (bw n 0 a, bw n 0 d) ↔ (bw n 0 x, bw n 0 y) = (a, d)) := by
    intro a d ha hd
    simp only [Prod.mk.injEq]
    rw [sRAB_bw0_iff n x a hx ha, sRAB_bw0_iff n y d hy hd]
  unfold sRotTC
  simp only [cdReflB_length]
  by_cases hodd : b.length % 2 = 1
  · simp only [hodd, ↓reduceIte]
    rw [cdR_getD n b _ (by omega), cdR_getD n b _ (by omega), cdR_getD n b _ (by omega),
      show b.length - 1 - b.length / 2 = b.length / 2 by omega,
      show b.length - 1 - (b.length / 2 - 1) = b.length / 2 + 1 by omega,
      show b.length - 1 - (b.length / 2 + 1) = b.length / 2 - 1 by omega,
      hv _ (hg _), hv _ (hg _)]
    simp only [List.mem_append, cdR_mem_ite]
    rw [hpair _ _ (hg _) (hg _), hpair _ _ (hg _) (hg _)]
    tauto
  · simp only [hodd, ↓reduceIte]
    rw [cdR_getD n b _ (by omega), cdR_getD n b _ (by omega), cdR_getD n b _ (by omega),
      cdR_getD n b _ (by omega),
      show b.length - 1 - (b.length / 2 - 1) = b.length / 2 by omega,
      show b.length - 1 - (b.length / 2 - 2) = b.length / 2 + 1 by omega,
      show b.length - 1 - b.length / 2 = b.length / 2 - 1 by omega,
      show b.length - 1 - (b.length / 2 + 1) = b.length / 2 - 2 by omega]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rw [hpair _ _ (hg _) (hg _), hpair _ _ (hg _) (hg _)]
    tauto

/-- The Tower-Creation players read only the nodes `0, …, n - 1` (as `to_players_congr`). -/
theorem cdR_players_congr (n : ℕ) (hn : 0 < n) (g D : ℕ → ℕ) (h : SameOn n g D) :
    tcPlayers n g = tcPlayers n D := by
  exact dup_tcPlayers_congr n hn g D h

/-- One inclusion of type D. -/
theorem cdR_D_fwd (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (g : ℕ → ℕ) (hsum : ∑ z ∈ Finset.range n, g z = k) (hfree : ∀ z < n, g z ≤ 1)
    (hkind : kind n g = .D) (x y : ℕ) (hx : x < n) (hy : y < n)
    (h : (x, y) ∈ tcPlayers n (fun z => g (bw n 0 z))) : (bw n 0 x, bw n 0 y) ∈ tcPlayers n g := by
  have hn : 0 < n := by omega
  have : NeZero n := ⟨by omega⟩
  have hK0 : kk n g = k := (filter_length_eq_sum g n hfree).trans hsum
  have hk0 : 0 < kk n g := by omega
  obtain ⟨hK, c, hc', hσ⟩ := sRefl_index n g hn hk0
  have hfree' : ∀ z < n, (fun z => g (bw n 0 z)) z ≤ 1 := fun z _ => hfree _ (sRot_bw_lt n _ _)
  have hsum' : ∑ z ∈ Finset.range n, g (bw n 0 z) = k :=
    (filter_length_eq_sum (fun z => g (bw n 0 z)) n hfree').symm.trans (hK.trans hK0)
  obtain ⟨m0, hm0⟩ := sRefl_exists_broken n k (by omega) hkn hc _ hsum' hfree'
  have h' : (x, y) ∈ (firsts n (fun z => g (bw n 0 z))).flatMap
      (fun f => sRotTC n (fun z => g (bw n 0 z)) (blockNodes n (fun z => g (bw n 0 z)) f)) := h
  obtain ⟨f', hf', hmem⟩ := List.mem_flatMap.mp h'
  obtain ⟨f, hf, hbe⟩ := cdR_block n g hn (by omega) hK c hc' hσ m0 hm0 f' hf'
  rw [hbe] at hmem
  have hfb := (final_blocks n k hk hkn hc g hsum ⟨hfree, hkind⟩).2.2.2.2.1 f hf
  have hlen : 3 ≤ (blockNodes n g f).length := by rw [cdR_bn_length]; omega
  have hblt : ∀ z ∈ blockNodes n g f, z < n := by
    intro z hz
    unfold blockNodes at hz
    obtain ⟨t, -, rfl⟩ := List.mem_map.mp hz
    exact (pj_occupied n g hk0 _).1
  have := (cdR_tc n g hn _ hblt hlen x y hx hy).1 hmem
  show (bw n 0 x, bw n 0 y) ∈ (firsts n g).flatMap (fun f => sRotTC n g (blockNodes n g f))
  exact List.mem_flatMap.mpr ⟨f, hf, this⟩

theorem sRefl_playersD (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (g : ℕ → ℕ) (hsum : ∑ z ∈ Finset.range n, g z = k) (hfree : ∀ z < n, g z ≤ 1)
    (hkind : kind n g = .D) (x y : ℕ) (hx : x < n) (hy : y < n) :
    (x, y) ∈ tcPlayers n (fun z => g (bw n 0 z)) ↔ (bw n 0 x, bw n 0 y) ∈ tcPlayers n g := by
  have hn : 0 < n := by omega
  have : NeZero n := ⟨by omega⟩
  have hK0 : kk n g = k := (filter_length_eq_sum g n hfree).trans hsum
  have hk0 : 0 < kk n g := by omega
  obtain ⟨hK, c, hc', hσ⟩ := sRefl_index n g hn hk0
  have hbr := sRefl_exists_broken n k (by omega) hkn hc g hsum hfree
  have hfree' : ∀ z < n, (fun z => g (bw n 0 z)) z ≤ 1 := fun z _ => hfree _ (sRot_bw_lt n _ _)
  have hsum' : ∑ z ∈ Finset.range n, g (bw n 0 z) = k :=
    (filter_length_eq_sum (fun z => g (bw n 0 z)) n hfree').symm.trans (hK.trans hK0)
  have hkind' : kind n (fun z => g (bw n 0 z)) = .D :=
    (sRefl_kind n g hn hk0 c hc' hK hσ hbr).trans hkind
  constructor
  · exact cdR_D_fwd n k hk hkn hc g hsum hfree hkind x y hx hy
  · intro h
    have hT : tcPlayers n (fun z => g (bw n 0 (bw n 0 z))) = tcPlayers n g :=
      cdR_players_congr n hn _ _ (fun z hz => by
        show g (bw n 0 (bw n 0 z)) = g z
        rw [sRB_bw0_bw0 n z hz])
    rw [← hT] at h
    have hG := cdR_D_fwd n k hk hkn hc (fun z => g (bw n 0 z)) hsum' hfree' hkind' (bw n 0 x)
      (bw n 0 y) (sRot_bw_lt n _ _) (sRot_bw_lt n _ _) h
    rwa [sRB_bw0_bw0 n x hx, sRB_bw0_bw0 n y hy] at hG

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams
