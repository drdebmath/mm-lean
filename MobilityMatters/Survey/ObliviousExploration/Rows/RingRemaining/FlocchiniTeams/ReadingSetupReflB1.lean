module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.Rules
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.ReadingSetupRot
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.ReadingSetupReflIdx
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.ReadingSetupReflBlocks
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.ReadingSetupReflMirror
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.ReadingSetupReflAB2

@[expose] public section

/-!
# Type B1 players under the reflection `z ↦ -z`

Subtask of hub task 2512 (FlocchiniTeams/ReadingSetupRefl.lean, `setupPlayers_refl`).
[Flocchini2013Ring] Algorithmica 65(3) 2013, Section 3 (Set-Up types pp.8-9, Tower-Creation p.15).
`g'` is the reflection `fun z => g (bw n 0 z)`; robot `j` of `g'` is robot `c + kk - j % kk` of `g` (`sRefl_index`).

Proof.  Robot `j < kk` of `g'` is read at robot `τ j = (c + kk - j) % kk` of `g`; `τ` is an involution
of `0..kk-1` (`sB1_inv`), so existential, universal and uniqueness statements transfer through it
(`sB1_ex`, `sB1_all`, `sB1_unique`).  Leaders, views and positions transfer (`sRefl_leader`,
`sRefl_rview`, `sRefl_index`); the two links of a robot swap (`sRefl_link`, `sRAB_idx3`), so the border
test is invariant and the outward node reflects (`sRefl_outward`).  One leader: the number of leaders
is invariant (`sB1_unique`), and a leader of a B1 configuration is a border robot
(`sRefl_leader_border`, no isolated robot in B1: `sB1_noiso`).  Several leaders: `g` is symmetric
(`sRot_sym_of_leaders`), the mirror reflects (`sRefl_mirror`), so `τ (mirror' j) = mirror (τ j)`.
Blocks of size 2: every robot is a border robot (`sB1_border2`), the two `blocksBetween` tests swap
(`sRefl_blocksBetween`), and first robots agree iff last robots agree (`sRefl_same_block`).  Larger
blocks: the index difference to the mirror negates, so the tests `≠ 1` and `≠ kk - 1` swap
(`sB1_sub`), and the distance to the mirror is symmetric under `bw n 0` (`sB1_dist`), so the least
distance is the same.

| Item | Lean | Status | `#print axioms` |
|---|---|---|---|
| type B1 players commute with the reflection | `sRefl_playersB1` | PROVED | propext, Classical.choice, Quot.sound |
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

open MobilityMatters.Assemble.GraphRobots

/-! ### The involution `j ↦ (c + K - j) % K` -/

/-- The map `j ↦ (c + K - j) % K` is an involution of `0..K-1`: applying it to `(c + K - a) % K` returns `a` (for `0 < K`, `a < K`). Used by `sB1_ex`, `sB1_unique` and in `sRefl_playersB1` (`hJm`, `e2`). -/
theorem sB1_inv (K c a : ℕ) (hK : 0 < K) (ha : a < K) : (c + K - (c + K - a) % K) % K = a := by
  have := sRB_pre K c a hK ha
  rwa [Nat.mod_mod, Nat.mod_eq_of_lt ha] at this

/-- Existential transfer along the involution `j ↦ (c + K - j) % K`: if `Q' j ↔ Q ((c + K - j) % K)` for all `j < K`, then `∃ j < K, Q' j ↔ ∃ j < K, Q j`. Uses `sB1_inv` for the converse direction. Used by `sB1_unique` and repeatedly in `sRefl_playersB1`. -/
theorem sB1_ex (K c : ℕ) (hK : 0 < K) (Q' Q : ℕ → Prop)
    (h : ∀ j < K, (Q' j ↔ Q ((c + K - j) % K))) : (∃ j < K, Q' j) ↔ ∃ j < K, Q j := by
  constructor
  · rintro ⟨j, hj, hq⟩; exact ⟨_, Nat.mod_lt _ hK, (h j hj).1 hq⟩
  · rintro ⟨i, hi, hq⟩
    refine ⟨(c + K - i) % K, Nat.mod_lt _ hK, (h _ (Nat.mod_lt _ hK)).2 ?_⟩
    rwa [sB1_inv K c i hK hi]

/-- Universal transfer along the involution `j ↦ (c + K - j) % K`: under the same pointwise hypothesis as `sB1_ex`, `(∀ j < K, Q' j) ↔ ∀ j < K, Q j`. Uses `sB1_inv`. Used in `sRefl_playersB1` for the view-equality clause of the size-2 block case. -/
theorem sB1_all (K c : ℕ) (hK : 0 < K) (Q' Q : ℕ → Prop)
    (h : ∀ j < K, (Q' j ↔ Q ((c + K - j) % K))) : (∀ j < K, Q' j) ↔ ∀ j < K, Q j := by
  constructor
  · intro hq i hi
    have := (h ((c + K - i) % K) (Nat.mod_lt _ hK)).1 (hq _ (Nat.mod_lt _ hK))
    rwa [sB1_inv K c i hK hi] at this
  · intro hq j hj; exact (h j hj).2 (hq _ (Nat.mod_lt _ hK))

/-- Uniqueness transfer along the involution `j ↦ (c + K - j) % K`: if `p' j ↔ p ((c + K - j) % K)` for all `j < K`, then `p'` has a unique witness below `K` iff `p` does. Built from `sB1_ex`, `sB1_inv` and `sRB_neg_inj`. Used in `sRefl_playersB1` (`hL1`) to show the number of leaders is invariant under the reflection. -/
theorem sB1_unique (K c : ℕ) (hK : 0 < K) (p' p : ℕ → Prop)
    (h : ∀ j < K, (p' j ↔ p ((c + K - j) % K))) :
    (∃ j < K, p' j ∧ ∀ j' < K, p' j' → j' = j) ↔ ∃ j < K, p j ∧ ∀ j' < K, p j' → j' = j := by
  apply sB1_ex K c hK
  intro j hj
  rw [h j hj]
  apply and_congr_right; intro _
  constructor
  · intro hu j' hj' hp
    have e := hu _ (Nat.mod_lt _ hK) (by rw [h _ (Nat.mod_lt _ hK), sB1_inv K c j' hK hj']; exact hp)
    rw [← e, sB1_inv K c j' hK hj']
  · intro hu j' hj' hp
    exact sRB_neg_inj K c j' j hj' hj (hu _ (Nat.mod_lt _ hK) ((h j' hj').1 hp))

/-- Reducing `a` modulo `K` before subtracting one does not change the result: `(a % K + K - 1) % K = (a + K - 1) % K` for `0 < K`. Proved via `sRB_mod` in `ZMod K`. Used in `sRefl_playersB1` (`hlink1`) to match the predecessor link index. -/
theorem sB1_m1 (K a : ℕ) (hK : 0 < K) : (a % K + K - 1) % K = (a + K - 1) % K := by
  have := Nat.mod_lt a hK
  apply sRB_mod; (simp (disch := omega) only [Nat.cast_add, Nat.cast_sub, Nat.cast_one, ZMod.natCast_mod, ZMod.natCast_self]; try ring)

theorem sB1_sub (K a b : ℕ) (ha : a < K) (hb : b < K) :
    (a + K - b) % K = if b ≤ a then a - b else a + K - b := by
  split_ifs with h
  · rw [show a + K - b = (a - b) + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

theorem sB1_dist (n : ℕ) [NeZero n] (a b : ℕ) (ha : a < n) :
    (bw n 0 a + n - bw n 0 b) % n = (b + n - a) % n := by
  apply fb_cast_inj (Nat.mod_lt _ (NeZero.pos n)) (Nat.mod_lt _ (NeZero.pos n))
  rw [sRot_dist_cast n _ _ (sRot_bw_lt n _ _), sRot_dist_cast n _ _ ha]
  simp only [ZMod.natCast_zmod_val, sRot_bw_cast, Nat.cast_zero]
  ring

/-! ### Type B1 facts -/

theorem sB1_noiso (n : ℕ) (g : ℕ → ℕ) (h : kind n g = .B1) (j : ℕ) (hj : j < kk n g) :
    isolated n g j = false := by
  unfold kind at h
  by_cases h1 : (robots n g).any (isolated n g) = true
  · simp only [h1, ↓reduceIte] at h; exact absurd h (by decide)
  · cases hi : isolated n g j
    · rfl
    · exact absurd (List.any_eq_true.mpr ⟨j, List.mem_range.mpr hj, hi⟩) h1

theorem sB1_border2 (n : ℕ) (g : ℕ → ℕ) (J : ℕ) (hiso : isolated n g J = false)
    (hb : bsize n g J = 2) : link n g J ≠ link n g (J + kk n g - 1) := by
  intro he
  unfold isolated at hiso
  obtain ⟨hf1, -, hf3⟩ := sRB_fwd_spec n g J
  obtain ⟨hb1, -, hb3⟩ := sRB_bwd_spec n g J
  unfold bsize at hb
  cases hl : link n g J
  · rw [hl] at he; rw [hl, ← he] at hiso; exact absurd hiso (by decide)
  · rw [hl] at he
    rcases Nat.eq_zero_or_pos (fwdRun n g J) with h0 | h0
    · have := hf3 (by omega); rw [h0, Nat.add_zero, hl] at this; exact absurd this (by decide)
    rcases Nat.eq_zero_or_pos (bwdRun n g J) with h1 | h1
    · have := hb3 (by omega); rw [h1, Nat.sub_zero, ← he] at this; exact absurd this (by decide)
    omega

theorem sB1_lborder (n : ℕ) (g : ℕ → ℕ) (hfree : ∀ z < n, g z ≤ 1) (hK : 2 ≤ kk n g)
    (hbr : ∃ j, link n g j = false) (hB1 : kind n g = .B1) (J : ℕ) (hJ : J < kk n g)
    (hl : leader n g J = true) : link n g J ≠ link n g (J + kk n g - 1) := by
  have hi := sB1_noiso n g hB1 J hJ
  unfold isolated at hi
  rcases sRefl_leader_border n g hfree hK hbr J hJ hl with h | h
  · intro he; rw [h] at he; rw [h, ← he] at hi; exact absurd hi (by decide)
  · intro he; rw [h] at he; rw [he, h] at hi; exact absurd hi (by decide)

theorem sRefl_playersB1 (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (g : ℕ → ℕ) (hsum : ∑ z ∈ Finset.range n, g z = k) (hfree : ∀ z < n, g z ≤ 1)
    (hkind : kind n g = .B1) (x y : ℕ) (hx : x < n) (hy : y < n) :
    (x, y) ∈ playersB1 n (fun z => g (bw n 0 z)) ↔ (bw n 0 x, bw n 0 y) ∈ playersB1 n g := by
  have hn : 0 < n := by omega
  have : NeZero n := ⟨by omega⟩
  have hK0 : kk n g = k := (filter_length_eq_sum g n hfree).trans hsum
  have hk0 : 0 < kk n g := by omega
  have hK2 : 2 ≤ kk n g := by omega
  obtain ⟨hK, c, hc', hσ⟩ := sRefl_index n g hn hk0
  have hbr := sRefl_exists_broken n k (by omega) hkn hc g hsum hfree
  have hpj : ∀ a < kk n g, pj n (fun z => g (bw n 0 z)) a =
      bw n 0 (pj n g ((c + kk n g - a) % kk n g)) := by
    intro a ha
    rw [hσ, Nat.mod_eq_of_lt ha,
      sRot_pj_congr n g (c + kk n g - a) ((c + kk n g - a) % kk n g) (Nat.mod_mod _ _).symm]
  have hleader : ∀ a < kk n g, leader n (fun z => g (bw n 0 z)) a =
      leader n g ((c + kk n g - a) % kk n g) := by
    intro a ha
    rw [sRefl_leader n g hn hk0 c hc' hK hσ, Nat.mod_eq_of_lt ha]
    exact sRot_leader_congr n g _ _ (Nat.mod_mod _ _).symm
  have hrview : ∀ a < kk n g, rview n (fun z => g (bw n 0 z)) a =
      rview n g ((c + kk n g - a) % kk n g) := by
    intro a ha
    rw [sRefl_rview n g hn hk0 c hc' hK hσ, Nat.mod_eq_of_lt ha]
    exact sRot_rview_congr n g _ _ (Nat.mod_mod _ _).symm
  have hlink1 : ∀ a < kk n g, link n (fun z => g (bw n 0 z)) a =
      link n g ((c + kk n g - a) % kk n g + kk n g - 1) := by
    intro a ha
    rw [sRefl_link n g hn hk0 c hc' hK hσ, Nat.mod_eq_of_lt ha]
    exact sRot_link_congr n g _ _ (sB1_m1 (kk n g) (c + kk n g - a) hk0).symm
  have hlink2 : ∀ a < kk n g, link n (fun z => g (bw n 0 z)) (a + kk n g - 1) =
      link n g ((c + kk n g - a) % kk n g) := by
    intro a ha
    rw [sRefl_link n g hn hk0 c hc' hK hσ]
    exact sRot_link_congr n g _ _ (by rw [sRAB_idx3 _ _ _ hk0, Nat.mod_eq_of_lt ha, Nat.mod_mod])
  have hbd : ∀ a < kk n g, (link n (fun z => g (bw n 0 z)) a ≠
      link n (fun z => g (bw n 0 z)) (a + kk n g - 1) ↔
        link n g ((c + kk n g - a) % kk n g) ≠
          link n g ((c + kk n g - a) % kk n g + kk n g - 1)) := by
    intro a ha
    rw [hlink1 a ha, hlink2 a ha]
    exact ne_comm
  have hout : ∀ a < kk n g, link n (fun z => g (bw n 0 z)) a ≠
      link n (fun z => g (bw n 0 z)) (a + kk n g - 1) →
        outward n (fun z => g (bw n 0 z)) a = bw n 0 (outward n g ((c + kk n g - a) % kk n g)) := by
    intro a ha hb
    rw [sRefl_outward n g hn hk0 c hc' hK hσ a hb, Nat.mod_eq_of_lt ha,
      sRot_outward_congr n g (c + kk n g - a) ((c + kk n g - a) % kk n g) (Nat.mod_mod _ _).symm]
  have hL1 : ((robots n (fun z => g (bw n 0 z))).filter
      (leader n (fun z => g (bw n 0 z)))).length = 1 ↔
        ((robots n g).filter (leader n g)).length = 1 := by
    unfold robots
    rw [hK, sRot_len_one, sRot_len_one]
    apply sB1_unique _ c hk0
    intro j hj
    rw [hleader j hj]
  by_cases h1 : ((robots n g).filter (leader n g)).length = 1
  · rw [sRot_mem_B1_one _ _ _ _ (hL1.2 h1), sRot_mem_B1_one _ _ _ _ h1, hK]
    apply sB1_ex _ c hk0
    intro j hj
    rw [hleader j hj]
    by_cases hl : leader n g ((c + kk n g - j) % kk n g) = true
    · have hb := (hbd j hj).2 (sB1_lborder n g hfree hK2 hbr hkind _ (Nat.mod_lt _ hk0) hl)
      rw [hpj j hj, hout j hj hb, sRAB_bw0_iff n _ _ (pj_occupied n g hk0 _).1 hx,
        sRAB_bw0_iff n _ _ (sRot_outward_lt n g _) hy]
    · exact ⟨fun h => absurd h.1 hl, fun h => absurd h.1 hl⟩
  have h1' : ¬ ((robots n (fun z => g (bw n 0 z))).filter
      (leader n (fun z => g (bw n 0 z)))).length = 1 := fun h => h1 (hL1.1 h)
  have hsym : ∃ a < n, sRotSym n g a := by
    obtain ⟨a, ha, hla⟩ := sRot_leader_exists n g hk0
    have : ∃ b < kk n g, leader n g b = true ∧ b ≠ a := by
      by_contra hcon
      apply h1
      unfold robots
      rw [sRot_len_one]
      exact ⟨a, ha, hla, fun j' hj' hl => by
        by_contra hne
        exact hcon ⟨j', hj', hl, hne⟩⟩
    obtain ⟨b, hb, hlb, hba⟩ := this
    exact sRot_sym_of_leaders hc g hfree (fb_sum_zmod n k g hsum) hk0 a b ha hb (Ne.symm hba) hla hlb
  have hax := (sRot_axis_spec n g hsym).2
  have hml : ∀ z, mirror n g z < kk n g := fun z => (sRot_mirror_spec n g hk0 hax z).1
  have hmir : ∀ a < kk n g, mirror n (fun z => g (bw n 0 z)) a =
      (c + kk n g - mirror n g ((c + kk n g - a) % kk n g)) % kk n g := by
    intro a ha
    rw [sRefl_mirror n k hk hkn hc g hsum hfree c hc' hK hσ hsym, Nat.mod_eq_of_lt ha,
      sRot_mirror_congr n g (c + kk n g - a) ((c + kk n g - a) % kk n g) (Nat.mod_mod _ _).symm]
  have hm' : ∀ a < kk n g, mirror n (fun z => g (bw n 0 z)) a < kk n g := by
    intro a ha; rw [hmir a ha]; exact Nat.mod_lt _ hk0
  have hJm : ∀ a < kk n g, (c + kk n g - mirror n (fun z => g (bw n 0 z)) a) % kk n g =
      mirror n g ((c + kk n g - a) % kk n g) := by
    intro a ha; rw [hmir a ha, sB1_inv _ _ _ hk0 (hml _)]
  have hfirst : ∀ a < kk n g, firstOf n (fun z => g (bw n 0 z)) a =
      (c + kk n g - lastOf n g ((c + kk n g - a) % kk n g)) % kk n g := by
    intro a ha
    rw [sRefl_firstOf n g hn hk0 c hc' hK hσ, Nat.mod_eq_of_lt ha,
      sRot_lastOf_congr n g (c + kk n g - a) ((c + kk n g - a) % kk n g) (Nat.mod_mod _ _).symm]
  have hblk : ∀ a < kk n g, ∀ b < kk n g, blocksBetween n (fun z => g (bw n 0 z)) a b =
      blocksBetween n g ((c + kk n g - b) % kk n g) ((c + kk n g - a) % kk n g) := by
    intro a ha b hb
    rw [sRefl_blocksBetween n g hn hk0 c hc' hK hσ hbr, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
    exact sRot_blocksBetween_congr n g _ _ _ _ (Nat.mod_mod _ _).symm (Nat.mod_mod _ _).symm
  have hb0 : bsize n (fun z => g (bw n 0 z)) 0 = bsize n g 0 := by
    rw [sRefl_bsize n g hn hk0 c hc' hK hσ, Nat.zero_mod, Nat.sub_zero,
      sRot_bsize_congr n g (c + kk n g) ((c + kk n g) % kk n g) (Nat.mod_mod _ _).symm]
    exact sRot_kind_B1 n g hkind _ (Nat.mod_lt _ hk0)
  by_cases h2 : bsize n g 0 = 2
  · rw [sRot_mem_B1_two _ _ _ _ h1' (hb0.trans h2), sRot_mem_B1_two _ _ _ _ h1 h2, hK]
    have hQ : ∀ j < kk n g, sRotB1Qb n (fun z => g (bw n 0 z)) j =
        sRotB1Qb n g ((c + kk n g - j) % kk n g) := by
      intro j hj
      have e : (c + kk n g - lastOf n g (mirror n g ((c + kk n g - j) % kk n g))) % kk n g =
          (c + kk n g - lastOf n g ((c + kk n g - j) % kk n g)) % kk n g ↔
            firstOf n g (mirror n g ((c + kk n g - j) % kk n g)) =
              firstOf n g ((c + kk n g - j) % kk n g) := by
        rw [sRefl_same_block n g hk0 hbr]
        exact ⟨sRB_neg_inj _ c _ _ (Nat.mod_lt _ hk0) (Nat.mod_lt _ hk0), fun h => by rw [h]⟩
      unfold sRotB1Qb
      rw [hfirst _ (hm' j hj), hfirst j hj, hJm j hj, hblk j hj _ (hm' j hj),
        hblk _ (hm' j hj) j hj, hJm j hj]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, e]
      constructor <;> rintro ⟨⟨a, b⟩, d⟩ <;> exact ⟨⟨a, d⟩, b⟩
    have hborder : ∀ j < kk n g, link n (fun z => g (bw n 0 z)) j ≠
        link n (fun z => g (bw n 0 z)) (j + kk n g - 1) := fun j hj =>
      (hbd j hj).2 (sB1_border2 n g _ (sB1_noiso n g hkind _ (Nat.mod_lt _ hk0))
        ((sRot_kind_B1 n g hkind _ (Nat.mod_lt _ hk0)).trans h2))
    apply sB1_ex _ c hk0
    intro j hj
    rw [hQ j hj, hpj j hj, hout j hj (hborder j hj),
      sRAB_bw0_iff n _ _ (pj_occupied n g hk0 _).1 hx, sRAB_bw0_iff n _ _ (sRot_outward_lt n g _) hy]
    apply and_congr_right; intro _; apply and_congr_left; intro _
    apply sB1_all _ c hk0
    intro j' hj'
    rw [hQ j' hj', hrview j hj, hrview j' hj']
  · have h2' : ¬ bsize n (fun z => g (bw n 0 z)) 0 = 2 := by rw [hb0]; exact h2
    rw [sRot_mem_B1_three _ _ _ _ h1' h2', sRot_mem_B1_three _ _ _ _ h1 h2, hK]
    have hC : ∀ j < kk n g, sRotB1Cb n (fun z => g (bw n 0 z)) j =
        sRotB1Cb n g ((c + kk n g - j) % kk n g) := by
      intro j hj
      have hJ := Nat.mod_lt (c + kk n g - j) hk0
      have hmJ := hml ((c + kk n g - j) % kk n g)
      have hd : (mirror n (fun z => g (bw n 0 z)) j + kk n g - j) % kk n g =
          ((c + kk n g - j) % kk n g + kk n g - mirror n g ((c + kk n g - j) % kk n g)) % kk n g := by
        rw [hmir j hj]
        apply sRB_mod
        simp (disch := omega) only [Nat.cast_add, Nat.cast_sub, ZMod.natCast_mod, ZMod.natCast_self]
        ring
      have e1 : link n (fun z => g (bw n 0 z)) j = link n (fun z => g (bw n 0 z)) (j + kk n g - 1) ↔
          link n g ((c + kk n g - j) % kk n g) =
            link n g ((c + kk n g - j) % kk n g + kk n g - 1) := by
        rw [hlink1 j hj, hlink2 j hj]; exact eq_comm
      have e2 : mirror n (fun z => g (bw n 0 z)) j = j ↔
          mirror n g ((c + kk n g - j) % kk n g) = (c + kk n g - j) % kk n g := by
        rw [hmir j hj]
        constructor
        · intro h
          have := sB1_inv _ c _ hk0 hmJ
          rw [h] at this
          exact this.symm
        · intro h; rw [h, sB1_inv _ _ _ hk0 hj]
      have e3 : (mirror n (fun z => g (bw n 0 z)) j + kk n g - j) % kk n g = 1 ↔
          (mirror n g ((c + kk n g - j) % kk n g) + kk n g - (c + kk n g - j) % kk n g) % kk n g =
            kk n g - 1 := by
        rw [hd, sB1_sub _ _ _ hJ hmJ, sB1_sub _ _ _ hmJ hJ]
        split_ifs <;> constructor <;> intro <;> omega
      have e4 : (mirror n (fun z => g (bw n 0 z)) j + kk n g - j) % kk n g = kk n g - 1 ↔
          (mirror n g ((c + kk n g - j) % kk n g) + kk n g - (c + kk n g - j) % kk n g) % kk n g =
            1 := by
        rw [hd, sB1_sub _ _ _ hJ hmJ, sB1_sub _ _ _ hmJ hJ]
        split_ifs <;> constructor <;> intro <;> omega
      unfold sRotB1Cb
      rw [hK]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, e1, e2, e3, e4]
      constructor <;> rintro ⟨⟨⟨a, b⟩, d⟩, f⟩ <;> exact ⟨⟨⟨a, b⟩, f⟩, d⟩
    have hD : ∀ j < kk n g, sRotB1dist n (fun z => g (bw n 0 z)) j =
        sRotB1dist n g ((c + kk n g - j) % kk n g) := by
      intro j hj
      unfold sRotB1dist
      rw [hpj _ (hm' j hj), hJm j hj, hpj j hj,
        sB1_dist n _ _ (pj_occupied n g hk0 _).1, sB1_dist n _ _ (pj_occupied n g hk0 _).1]
      exact min_comm _ _
    have hdm : sRotB1dm n (fun z => g (bw n 0 z)) = sRotB1dm n g := by
      unfold sRotB1dm robots
      apply sRot_foldr_min_eq
      intro a
      simp only [List.mem_map, List.mem_filter, List.mem_range, hK]
      have e : ∀ (K : ℕ) (P : ℕ → Bool) (d : ℕ → ℕ),
          (∃ j, (j < K ∧ P j = true) ∧ d j = a) ↔ ∃ j < K, P j = true ∧ d j = a := by
        intro K P d
        exact ⟨fun ⟨j, ⟨hj, hp⟩, hd⟩ => ⟨j, hj, hp, hd⟩, fun ⟨j, hj, hp, hd⟩ => ⟨j, ⟨hj, hp⟩, hd⟩⟩
      rw [e, e]
      apply sB1_ex _ c hk0
      intro j hj
      rw [hC j hj, hD j hj]
    rw [hdm]
    apply sB1_ex _ c hk0
    intro j hj
    rw [hC j hj, hD j hj]
    by_cases hb : sRotB1Cb n g ((c + kk n g - j) % kk n g) = true
    · have hbd' : link n (fun z => g (bw n 0 z)) j ≠
          link n (fun z => g (bw n 0 z)) (j + kk n g - 1) := by
        have := (hC j hj).trans hb
        unfold sRotB1Cb at this
        rw [hK] at this
        simp only [Bool.and_eq_true, bne_iff_ne] at this
        exact this.1.1.1
      rw [hpj j hj, hout j hj hbd', sRAB_bw0_iff n _ _ (pj_occupied n g hk0 _).1 hx,
        sRAB_bw0_iff n _ _ (sRot_outward_lt n g _) hy]
    · exact ⟨fun h => absurd h.1 hb, fun h => absurd h.1 hb⟩

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams
