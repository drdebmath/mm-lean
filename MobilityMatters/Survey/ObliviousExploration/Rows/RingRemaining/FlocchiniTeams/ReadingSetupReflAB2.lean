module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.Rules
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.ReadingSetupRot
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.ReadingSetupReflIdx
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.ReadingSetupReflBlocks

@[expose] public section

/-!
# Type A and B2 players under the reflection `z ↦ -z`

Subtask of hub task 2512 (FlocchiniTeams/ReadingSetupRefl.lean, `setupPlayers_refl`).
[Flocchini2013Ring] Algorithmica 65(3) 2013, Section 3 (Set-Up types pp.8-9, Tower-Creation p.15).
`g'` is the reflection `fun z => g (bw n 0 z)`; robot `j` of `g'` is robot `σ j = c + kk - j % kk` of `g`
(`sRefl_index`).

Proof.  `σ (j + 1) ≡ σ j - 1` and `σ (j + kk - 1) ≡ σ j + 1` (`sRAB_idx1..3`, checked in `ZMod kk`), so
the forward neighbour entry of robot `j` of `g'` is the backward entry of robot `σ j` of `g` and
conversely, with destinations reflected (`sRAB_D1`, `sRAB_D2`): `sRAB_mem_nbIso`.  For type B2 the
border tests swap too (`lastOf` of `g'` at `j` is a border test of `firstOf` of `g` at `σ j`,
`sRAB_lastTest`, `sRAB_firstTest`, from `sRefl_lastOf`, `sRefl_firstOf`): `sRAB_mem_nbBlk`.  Every
extremum (`sRotSA`, `sRotMA`, `sRotB2s`, `sRotB2S`, `sRotB2dm`) is taken over equal sets
(`sRot_foldr_max_eq`, `sRot_foldr_min_eq`, the bijection `σ` of `0..kk-1`: `sRAB_transfer`), the view
test is invariant (`sRefl_rview`, `sRAB_W`), and the membership forms `sRot_mem_playersA`,
`sRot_mem_playersB2` transfer through `σ`, with `bw n 0` an involution on `0..n-1` (`sRAB_bw0_iff`).

| Item | Lean | Status | `#print axioms` |
|---|---|---|---|
| type A players commute with the reflection | `sRefl_playersA` | PROVED | propext, Classical.choice, Quot.sound |
| type B2 players commute with the reflection | `sRefl_playersB2` | PROVED | propext, Classical.choice, Quot.sound |
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

open MobilityMatters.Assemble.GraphRobots

/-! ### Index arithmetic and transfer through `σ j = c + kk - j % kk` -/

/-- Transfer of an existential statement over `0 ≤ j < K` between predicates `Q'` and `Q` under the index map `j ↦ c + K - j % K`. The hypothesis `hK` gives `0 < K`, `hQ` relates the predicates at each index below `K`, and `hper` says `Q` depends only on the index modulo `K`, which lets the quantifier over the image of the map be re-indexed. -/
theorem sRAB_transfer (K c : ℕ) (hK : 0 < K) (Q' Q : ℕ → Prop)
    (hQ : ∀ j < K, (Q' j ↔ Q (c + K - j % K)))
    (hper : ∀ a b, a % K = b % K → (Q a ↔ Q b)) : (∃ j < K, Q' j) ↔ ∃ j < K, Q j := by
  rw [← sRB_ex K c hK Q hper]
  exact ⟨fun ⟨j, hj, h⟩ => ⟨j, hj, (hQ j hj).1 h⟩, fun ⟨j, hj, h⟩ => ⟨j, hj, (hQ j hj).2 h⟩⟩

/-- Transfer of a universal statement over `0 ≤ j < K` between predicates `Q'` and `Q` under the index map `j ↦ c + K - j % K`. The hypothesis `hK` gives `0 < K`, `hQ` relates the predicates at each index below `K`, and `hper` says `Q` depends only on the index modulo `K`, which lets the quantifier over the image of the map be re-indexed. -/
theorem sRAB_all_transfer (K c : ℕ) (hK : 0 < K) (Q' Q : ℕ → Prop)
    (hQ : ∀ j < K, (Q' j ↔ Q (c + K - j % K)))
    (hper : ∀ a b, a % K = b % K → (Q a ↔ Q b)) : (∀ j < K, Q' j) ↔ ∀ j < K, Q j := by
  rw [← sRB_all K c hK Q hper]
  exact ⟨fun h j hj => (hQ j hj).1 (h j hj), fun h j hj => (hQ j hj).2 (h j hj)⟩

/-- The reflection index map sends the successor `j + 1` to one step below the image of `j`, modulo `K`: the left side is `(c + K - (j + 1) % K) % K` and the right side is `(c + K - j % K + K - 1) % K`. The hypothesis `hK` gives `0 < K`. -/
theorem sRAB_idx1 (K c j : ℕ) (hK : 0 < K) :
    (c + K - (j + 1) % K) % K = (c + K - j % K + K - 1) % K := by
  have := Nat.mod_lt j hK
  have := Nat.mod_lt (j + 1) hK
  apply sRB_mod; (simp (disch := omega) only [Nat.cast_add, Nat.cast_sub, Nat.cast_one, ZMod.natCast_mod, ZMod.natCast_self]; try ring)

/-- The reflection index map sends the predecessor `j + K - 1` to one step above the image of `j`, modulo `K`: the left side is `(c + K - (j + K - 1) % K) % K` and the right side is `(c + K - j % K + 1) % K`. The hypothesis `hK` gives `0 < K`. -/
theorem sRAB_idx2 (K c j : ℕ) (hK : 0 < K) :
    (c + K - (j + K - 1) % K) % K = (c + K - j % K + 1) % K := by
  have := Nat.mod_lt j hK
  have := Nat.mod_lt (j + K - 1) hK
  apply sRB_mod; (simp (disch := omega) only [Nat.cast_add, Nat.cast_sub, Nat.cast_one, ZMod.natCast_mod, ZMod.natCast_self]; try ring)

/-- Stepping one below the predecessor image returns the image of `j` itself, modulo `K`: the left side is `(c + K - (j + K - 1) % K + K - 1) % K` and the right side is `(c + K - j % K) % K`. The hypothesis `hK` gives `0 < K`. -/
theorem sRAB_idx3 (K c j : ℕ) (hK : 0 < K) :
    (c + K - (j + K - 1) % K + K - 1) % K = (c + K - j % K) % K := by
  have := Nat.mod_lt j hK
  have := Nat.mod_lt (j + K - 1) hK
  apply sRB_mod; (simp (disch := omega) only [Nat.cast_add, Nat.cast_sub, Nat.cast_one, ZMod.natCast_mod, ZMod.natCast_self]; try ring)

/-- On indices below `n`, the reflection `bw n 0` is an involution: for `a < n` and `b < n`, `bw n 0 a = b` if and only if `a = bw n 0 b`. -/
theorem sRAB_bw0_iff (n : ℕ) [NeZero n] (a b : ℕ) (ha : a < n) (hb : b < n) :
    bw n 0 a = b ↔ a = bw n 0 b := by
  constructor
  · rintro rfl; exact (sRB_bw0_bw0 n a ha).symm
  · rintro rfl; exact sRB_bw0_bw0 n b hb

/-- Reflecting the forward neighbour of the reflected node `bw n 0 p` gives the backward neighbour of `p` itself: `bw n 0 (fw n (bw n 0 p) 1) = bw n p 1`. -/
theorem sRAB_D1 (n : ℕ) [NeZero n] (p : ℕ) : bw n 0 (fw n (bw n 0 p) 1) = bw n p 1 :=
  fb_cast_inj (sRot_bw_lt n _ _) (sRot_bw_lt n _ _)
    (by simp only [sRot_bw_cast, sRot_fw_cast, Nat.cast_zero, Nat.cast_one]; ring)

/-- Reflecting the backward neighbour of the reflected node `bw n 0 p` gives the forward neighbour of `p` itself: `bw n 0 (bw n (bw n 0 p) 1) = fw n p 1`. -/
theorem sRAB_D2 (n : ℕ) [NeZero n] (p : ℕ) : bw n 0 (bw n (bw n 0 p) 1) = fw n p 1 :=
  fb_cast_inj (sRot_bw_lt n _ _) (sRot_fw_lt n _ _)
    (by simp only [sRot_bw_cast, sRot_fw_cast, Nat.cast_zero, Nat.cast_one]; ring)

/-! ### Neighbouring blocks -/

/-- Membership in the isolated-neighbour set `nbIso` transfers through the reflection. The hypotheses `hn`, `hk` and `hc` give `0 < n`, `0 < kk n g` and `c < kk n g`; `hK` says the reflected configuration `fun z => g (bw n 0 z)` has the same number `kk` of robots, and `hσ` says robot `j` of the reflected configuration is at the reflection of robot `c + kk n g - j % kk n g` of `g`. The triple `q` lies in `nbIso n g` at the reflected index `c + kk n g - j % kk n g` if and only if it comes from a triple `q'` in `nbIso` of the reflected configuration at `j` with the first two components unchanged and the third component reflected by `bw n 0`. -/
theorem sRAB_mem_nbIso (n : ℕ) (g : ℕ → ℕ) (hn : 0 < n) (hk : 0 < kk n g) (c : ℕ) (hc : c < kk n g)
    (hK : kk n (fun z => g (bw n 0 z)) = kk n g)
    (hσ : ∀ j, pj n (fun z => g (bw n 0 z)) j = bw n 0 (pj n g (c + kk n g - j % kk n g))) (j : ℕ) (q : ℕ × ℕ × ℕ) :
    q ∈ nbIso n g (c + kk n g - j % kk n g) ↔
      ∃ q' ∈ nbIso n (fun z => g (bw n 0 z)) j, (q'.1, q'.2.1, bw n 0 q'.2.2) = q := by
  have : NeZero n := ⟨by omega⟩
  have e1 : isolated n (fun z => g (bw n 0 z)) (j + 1) =
      isolated n g (c + kk n g - j % kk n g + kk n g - 1) := by
    rw [sRefl_isolated n g hn hk c hc hK hσ]; exact sRot_isolated_congr n g _ _ (sRAB_idx1 _ c j hk)
  have e2 : bsize n (fun z => g (bw n 0 z)) (j + 1) =
      bsize n g (c + kk n g - j % kk n g + kk n g - 1) := by
    rw [sRefl_bsize n g hn hk c hc hK hσ]; exact sRot_bsize_congr n g _ _ (sRAB_idx1 _ c j hk)
  have e3 := sRefl_gap n g hn hk c hc hK hσ j
  have e4 : isolated n (fun z => g (bw n 0 z)) (j + kk n g - 1) =
      isolated n g (c + kk n g - j % kk n g + 1) := by
    rw [sRefl_isolated n g hn hk c hc hK hσ]; exact sRot_isolated_congr n g _ _ (sRAB_idx2 _ c j hk)
  have e5 : bsize n (fun z => g (bw n 0 z)) (j + kk n g - 1) =
      bsize n g (c + kk n g - j % kk n g + 1) := by
    rw [sRefl_bsize n g hn hk c hc hK hσ]; exact sRot_bsize_congr n g _ _ (sRAB_idx2 _ c j hk)
  have e6 : gap n (fun z => g (bw n 0 z)) (j + kk n g - 1) = gap n g (c + kk n g - j % kk n g) := by
    rw [sRefl_gap n g hn hk c hc hK hσ]; exact sRot_gap_congr n g _ _ (sRAB_idx3 _ c j hk)
  unfold nbIso
  rw [hK, e1, e2, e3, e4, e5, e6, hσ]
  cases isolated n g (c + kk n g - j % kk n g + 1) <;>
    cases isolated n g (c + kk n g - j % kk n g + kk n g - 1) <;>
    simp [sRAB_D1, sRAB_D2] <;> tauto

/-- The `lastOf` border test of the reflected configuration at `j` equals the `firstOf` border test of `g` at the reflected index `c + kk n g - j % kk n g`: the two `Bool` equality tests are exchanged by the reflection. The hypotheses `hn`, `hk` and `hc` give `0 < n`, `0 < kk n g` and `c < kk n g`; `hK` says the reflected configuration `fun z => g (bw n 0 z)` has the same number `kk` of robots, and `hσ` says robot `j` of the reflected configuration is at the reflection of robot `c + kk n g - j % kk n g` of `g`. -/
theorem sRAB_lastTest (n : ℕ) (g : ℕ → ℕ) (hn : 0 < n) (hk : 0 < kk n g) (c : ℕ) (hc : c < kk n g)
    (hK : kk n (fun z => g (bw n 0 z)) = kk n g)
    (hσ : ∀ j, pj n (fun z => g (bw n 0 z)) j = bw n 0 (pj n g (c + kk n g - j % kk n g))) (j : ℕ) :
    (lastOf n (fun z => g (bw n 0 z)) j == j % kk n (fun z => g (bw n 0 z))) =
      (firstOf n g (c + kk n g - j % kk n g) == (c + kk n g - j % kk n g) % kk n g) := by
  rw [sRefl_lastOf n g hn hk c hc hK hσ, hK]
  have hF : firstOf n g (c + kk n g - j % kk n g) < kk n g := by unfold firstOf; exact Nat.mod_lt _ hk
  have hpre := sRB_pre (kk n g) c (j % kk n g) hk (Nat.mod_lt _ hk)
  simp only [Nat.mod_mod] at hpre
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  constructor
  · intro h
    apply sRB_neg_inj _ c _ _ hF (Nat.mod_lt _ hk)
    rw [h, hpre]
  · intro h; rw [h, hpre]

/-- The `firstOf` border test of the reflected configuration at `j` equals the `lastOf` border test of `g` at the reflected index `c + kk n g - j % kk n g`: the two `Bool` equality tests are exchanged by the reflection. The hypotheses `hn`, `hk` and `hc` give `0 < n`, `0 < kk n g` and `c < kk n g`; `hK` says the reflected configuration `fun z => g (bw n 0 z)` has the same number `kk` of robots, and `hσ` says robot `j` of the reflected configuration is at the reflection of robot `c + kk n g - j % kk n g` of `g`. -/
theorem sRAB_firstTest (n : ℕ) (g : ℕ → ℕ) (hn : 0 < n) (hk : 0 < kk n g) (c : ℕ) (hc : c < kk n g)
    (hK : kk n (fun z => g (bw n 0 z)) = kk n g)
    (hσ : ∀ j, pj n (fun z => g (bw n 0 z)) j = bw n 0 (pj n g (c + kk n g - j % kk n g))) (j : ℕ) :
    (firstOf n (fun z => g (bw n 0 z)) j == j % kk n (fun z => g (bw n 0 z))) =
      (lastOf n g (c + kk n g - j % kk n g) == (c + kk n g - j % kk n g) % kk n g) := by
  rw [sRefl_firstOf n g hn hk c hc hK hσ, hK]
  have hF : lastOf n g (c + kk n g - j % kk n g) < kk n g := by unfold lastOf; exact Nat.mod_lt _ hk
  have hpre := sRB_pre (kk n g) c (j % kk n g) hk (Nat.mod_lt _ hk)
  simp only [Nat.mod_mod] at hpre
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  constructor
  · intro h
    apply sRB_neg_inj _ c _ _ hF (Nat.mod_lt _ hk)
    rw [h, hpre]
  · intro h; rw [h, hpre]

/-- Membership in the block-neighbour set `nbBlk` transfers through the reflection. The hypotheses `hn`, `hk` and `hc` give `0 < n`, `0 < kk n g` and `c < kk n g`; `hK` says the reflected configuration `fun z => g (bw n 0 z)` has the same number `kk` of robots, and `hσ` says robot `j` of the reflected configuration is at the reflection of robot `c + kk n g - j % kk n g` of `g`. The triple `q` lies in `nbBlk n g` at the reflected index `c + kk n g - j % kk n g` if and only if it comes from a triple `q'` in `nbBlk` of the reflected configuration at `j` with the first two components unchanged and the third component reflected by `bw n 0`. -/
theorem sRAB_mem_nbBlk (n : ℕ) (g : ℕ → ℕ) (hn : 0 < n) (hk : 0 < kk n g) (c : ℕ) (hc : c < kk n g)
    (hK : kk n (fun z => g (bw n 0 z)) = kk n g)
    (hσ : ∀ j, pj n (fun z => g (bw n 0 z)) j = bw n 0 (pj n g (c + kk n g - j % kk n g))) (j : ℕ) (q : ℕ × ℕ × ℕ) :
    q ∈ nbBlk n g (c + kk n g - j % kk n g) ↔
      ∃ q' ∈ nbBlk n (fun z => g (bw n 0 z)) j, (q'.1, q'.2.1, bw n 0 q'.2.2) = q := by
  have : NeZero n := ⟨by omega⟩
  have e2 : bsize n (fun z => g (bw n 0 z)) (j + 1) =
      bsize n g (c + kk n g - j % kk n g + kk n g - 1) := by
    rw [sRefl_bsize n g hn hk c hc hK hσ]; exact sRot_bsize_congr n g _ _ (sRAB_idx1 _ c j hk)
  have e3 := sRefl_gap n g hn hk c hc hK hσ j
  have e5 : bsize n (fun z => g (bw n 0 z)) (j + kk n g - 1) =
      bsize n g (c + kk n g - j % kk n g + 1) := by
    rw [sRefl_bsize n g hn hk c hc hK hσ]; exact sRot_bsize_congr n g _ _ (sRAB_idx2 _ c j hk)
  have e6 : gap n (fun z => g (bw n 0 z)) (j + kk n g - 1) = gap n g (c + kk n g - j % kk n g) := by
    rw [sRefl_gap n g hn hk c hc hK hσ]; exact sRot_gap_congr n g _ _ (sRAB_idx3 _ c j hk)
  unfold nbBlk
  rw [sRAB_lastTest n g hn hk c hc hK hσ, sRAB_firstTest n g hn hk c hc hK hσ, hK, e2, e3, e5, e6, hσ]
  cases (lastOf n g (c + kk n g - j % kk n g) == (c + kk n g - j % kk n g) % kk n g) <;>
    cases (firstOf n g (c + kk n g - j % kk n g) == (c + kk n g - j % kk n g) % kk n g) <;>
    simp [sRAB_D1, sRAB_D2] <;> tauto

theorem sRAB_ex_nbIso (n : ℕ) (g : ℕ → ℕ) (hn : 0 < n) (hk : 0 < kk n g) (c : ℕ) (hc : c < kk n g)
    (hK : kk n (fun z => g (bw n 0 z)) = kk n g)
    (hσ : ∀ j, pj n (fun z => g (bw n 0 z)) j = bw n 0 (pj n g (c + kk n g - j % kk n g))) (j : ℕ) (P : ℕ × ℕ × ℕ → Prop) :
    (∃ q ∈ nbIso n g (c + kk n g - j % kk n g), P q) ↔
      ∃ q ∈ nbIso n (fun z => g (bw n 0 z)) j, P (q.1, q.2.1, bw n 0 q.2.2) := by
  constructor
  · rintro ⟨q, hq, hP⟩
    obtain ⟨q', hq', rfl⟩ := (sRAB_mem_nbIso n g hn hk c hc hK hσ j q).1 hq
    exact ⟨q', hq', hP⟩
  · rintro ⟨q', hq', hP⟩
    exact ⟨_, (sRAB_mem_nbIso n g hn hk c hc hK hσ j _).2 ⟨q', hq', rfl⟩, hP⟩

theorem sRAB_ex_nbBlk (n : ℕ) (g : ℕ → ℕ) (hn : 0 < n) (hk : 0 < kk n g) (c : ℕ) (hc : c < kk n g)
    (hK : kk n (fun z => g (bw n 0 z)) = kk n g)
    (hσ : ∀ j, pj n (fun z => g (bw n 0 z)) j = bw n 0 (pj n g (c + kk n g - j % kk n g))) (j : ℕ) (P : ℕ × ℕ × ℕ → Prop) :
    (∃ q ∈ nbBlk n g (c + kk n g - j % kk n g), P q) ↔
      ∃ q ∈ nbBlk n (fun z => g (bw n 0 z)) j, P (q.1, q.2.1, bw n 0 q.2.2) := by
  constructor
  · rintro ⟨q, hq, hP⟩
    obtain ⟨q', hq', rfl⟩ := (sRAB_mem_nbBlk n g hn hk c hc hK hσ j q).1 hq
    exact ⟨q', hq', hP⟩
  · rintro ⟨q', hq', hP⟩
    exact ⟨_, (sRAB_mem_nbBlk n g hn hk c hc hK hσ j _).2 ⟨q', hq', rfl⟩, hP⟩

/-! ### Type A -/

theorem sRAB_SA (n : ℕ) (g : ℕ → ℕ) (hn : 0 < n) (hk : 0 < kk n g) (c : ℕ) (hc : c < kk n g)
    (hK : kk n (fun z => g (bw n 0 z)) = kk n g)
    (hσ : ∀ j, pj n (fun z => g (bw n 0 z)) j = bw n 0 (pj n g (c + kk n g - j % kk n g))) : sRotSA n (fun z => g (bw n 0 z)) = sRotSA n g := by
  unfold sRotSA
  apply sRot_foldr_max_eq
  intro a
  have e : ∀ h : ℕ → ℕ, a ∈ (sRotAllA n h).map (·.1) ↔
      ∃ j < kk n h, isolated n h j = true ∧ ∃ q ∈ nbIso n h j, q.1 = a := by
    intro h
    simp only [List.mem_map, sRot_mem_allA]
    constructor
    · rintro ⟨q, ⟨j, hj, hi, hq⟩, rfl⟩; exact ⟨j, hj, hi, q, hq, rfl⟩
    · rintro ⟨j, hj, hi, q, hq, rfl⟩; exact ⟨q, ⟨j, hj, hi, hq⟩, rfl⟩
  rw [e, e, hK]
  apply sRAB_transfer _ c hk
  · intro j _
    rw [sRefl_isolated n g hn hk c hc hK hσ]
    exact and_congr_right fun _ => (sRAB_ex_nbIso n g hn hk c hc hK hσ j (fun q => q.1 = a)).symm
  · intro a' b h
    rw [sRot_isolated_congr n g a' b h, sRot_nbIso_congr n g a' b h]

theorem sRAB_MA (n : ℕ) (g : ℕ → ℕ) (hn : 0 < n) (hk : 0 < kk n g) (c : ℕ) (hc : c < kk n g)
    (hK : kk n (fun z => g (bw n 0 z)) = kk n g)
    (hσ : ∀ j, pj n (fun z => g (bw n 0 z)) j = bw n 0 (pj n g (c + kk n g - j % kk n g))) : sRotMA n (fun z => g (bw n 0 z)) = sRotMA n g := by
  unfold sRotMA
  rw [sRAB_SA n g hn hk c hc hK hσ]
  apply sRot_foldr_min_eq
  intro a
  have e : ∀ h : ℕ → ℕ, a ∈ ((sRotAllA n h).filter fun q => q.1 == sRotSA n g).map (·.2.1) ↔
      ∃ j < kk n h, isolated n h j = true ∧ ∃ q ∈ nbIso n h j, q.1 = sRotSA n g ∧ q.2.1 = a := by
    intro h
    simp only [List.mem_map, List.mem_filter, sRot_mem_allA, beq_iff_eq]
    constructor
    · rintro ⟨q, ⟨⟨j, hj, hi, hq⟩, hS⟩, rfl⟩; exact ⟨j, hj, hi, q, hq, hS, rfl⟩
    · rintro ⟨j, hj, hi, q, hq, hS, rfl⟩; exact ⟨q, ⟨⟨j, hj, hi, hq⟩, hS⟩, rfl⟩
  rw [e, e, hK]
  apply sRAB_transfer _ c hk
  · intro j _
    rw [sRefl_isolated n g hn hk c hc hK hσ]
    exact and_congr_right fun _ =>
      (sRAB_ex_nbIso n g hn hk c hc hK hσ j (fun q => q.1 = sRotSA n g ∧ q.2.1 = a)).symm
  · intro a' b h
    rw [sRot_isolated_congr n g a' b h, sRot_nbIso_congr n g a' b h]

theorem sRAB_A (n : ℕ) (g : ℕ → ℕ) (hn : 0 < n) (hk : 0 < kk n g) (c : ℕ) (hc : c < kk n g)
    (hK : kk n (fun z => g (bw n 0 z)) = kk n g)
    (hσ : ∀ j, pj n (fun z => g (bw n 0 z)) j = bw n 0 (pj n g (c + kk n g - j % kk n g))) (x y : ℕ) (hx : x < n) (hy : y < n) :
    (x, y) ∈ playersA n (fun z => g (bw n 0 z)) ↔ (bw n 0 x, bw n 0 y) ∈ playersA n g := by
  have : NeZero n := ⟨by omega⟩
  rw [sRot_mem_playersA, sRot_mem_playersA, hK, sRAB_SA n g hn hk c hc hK hσ,
    sRAB_MA n g hn hk c hc hK hσ]
  apply sRAB_transfer _ c hk
  · intro j _
    rw [sRefl_isolated n g hn hk c hc hK hσ, hσ, sRAB_bw0_iff n _ _ (pj_occupied n g hk _).1 hx]
    apply and_congr_right; intro _
    constructor
    · rintro ⟨q, hq, h1, h2, h3, h4⟩
      exact ⟨_, (sRAB_mem_nbIso n g hn hk c hc hK hσ j _).2 ⟨q, hq, rfl⟩, h1, h2, h3, by rw [h4]⟩
    · rintro ⟨q, hq, h1, h2, h3, h4⟩
      obtain ⟨q', hq', rfl⟩ := (sRAB_mem_nbIso n g hn hk c hc hK hσ j q).1 hq
      refine ⟨q', hq', h1, h2, h3, ?_⟩
      have := (sRAB_bw0_iff n _ _ (sRot_nbIso_lt n _ j q' hq') (sRot_bw_lt n 0 y)).1 h4
      rwa [sRB_bw0_bw0 n y hy] at this
  · intro a b h
    rw [sRot_isolated_congr n g a b h, sRot_nbIso_congr n g a b h, sRot_pj_congr n g a b h]

/-! ### Type B2 -/

theorem sRAB_B2s (n : ℕ) (g : ℕ → ℕ) (hn : 0 < n) (hk : 0 < kk n g) (c : ℕ) (hc : c < kk n g)
    (hK : kk n (fun z => g (bw n 0 z)) = kk n g)
    (hσ : ∀ j, pj n (fun z => g (bw n 0 z)) j = bw n 0 (pj n g (c + kk n g - j % kk n g))) : sRotB2s n (fun z => g (bw n 0 z)) = sRotB2s n g := by
  unfold sRotB2s robots
  apply sRot_foldr_min_eq
  intro a
  simp only [List.mem_map, List.mem_range, hK, sRefl_bsize n g hn hk c hc hK hσ]
  exact sRB_ex _ c hk (fun j => bsize n g j = a) (fun a b h => by rw [sRot_bsize_congr n g a b h])

theorem sRAB_B2S (n : ℕ) (g : ℕ → ℕ) (hn : 0 < n) (hk : 0 < kk n g) (c : ℕ) (hc : c < kk n g)
    (hK : kk n (fun z => g (bw n 0 z)) = kk n g)
    (hσ : ∀ j, pj n (fun z => g (bw n 0 z)) j = bw n 0 (pj n g (c + kk n g - j % kk n g))) : sRotB2S n (fun z => g (bw n 0 z)) = sRotB2S n g := by
  unfold sRotB2S
  apply sRot_foldr_max_eq
  intro a
  simp only [List.mem_map, List.mem_flatMap, List.mem_filter, robots, List.mem_range, beq_iff_eq,
    hK, sRAB_B2s n g hn hk c hc hK hσ]
  have e : ∀ (K : ℕ) (P : ℕ → Prop) (L : ℕ → List (ℕ × ℕ × ℕ)),
      (∃ q, (∃ j, (j < K ∧ P j) ∧ q ∈ L j) ∧ q.1 = a) ↔ ∃ j < K, P j ∧ ∃ q ∈ L j, q.1 = a := by
    intro K P L
    constructor
    · rintro ⟨q, ⟨j, ⟨hj, hP⟩, hq⟩, rfl⟩; exact ⟨j, hj, hP, q, hq, rfl⟩
    · rintro ⟨j, hj, hP, q, hq, rfl⟩; exact ⟨q, ⟨j, ⟨hj, hP⟩, hq⟩, rfl⟩
  rw [e, e]
  apply sRAB_transfer _ c hk
  · intro j _
    rw [sRefl_bsize n g hn hk c hc hK hσ]
    exact and_congr_right fun _ => (sRAB_ex_nbBlk n g hn hk c hc hK hσ j (fun q => q.1 = a)).symm
  · intro a b h
    rw [sRot_bsize_congr n g a b h, sRot_nbBlk_congr n g a b h]

theorem sRAB_B2dm (n : ℕ) (g : ℕ → ℕ) (hn : 0 < n) (hk : 0 < kk n g) (c : ℕ) (hc : c < kk n g)
    (hK : kk n (fun z => g (bw n 0 z)) = kk n g)
    (hσ : ∀ j, pj n (fun z => g (bw n 0 z)) j = bw n 0 (pj n g (c + kk n g - j % kk n g))) : sRotB2dm n (fun z => g (bw n 0 z)) = sRotB2dm n g := by
  unfold sRotB2dm
  apply sRot_foldr_min_eq
  intro a
  rw [sRot_mem_B2dm_set, sRot_mem_B2dm_set, hK, sRAB_B2s n g hn hk c hc hK hσ,
    sRAB_B2S n g hn hk c hc hK hσ]
  apply sRAB_transfer _ c hk
  · intro j _
    rw [sRefl_bsize n g hn hk c hc hK hσ]
    exact and_congr_right fun _ =>
      (sRAB_ex_nbBlk n g hn hk c hc hK hσ j (fun q => q.1 = sRotB2S n g ∧ q.2.1 = a)).symm
  · intro a b h
    rw [sRot_bsize_congr n g a b h, sRot_nbBlk_congr n g a b h]

theorem sRAB_W (n : ℕ) (g : ℕ → ℕ) (hn : 0 < n) (hk : 0 < kk n g) (c : ℕ) (hc : c < kk n g)
    (hK : kk n (fun z => g (bw n 0 z)) = kk n g)
    (hσ : ∀ j, pj n (fun z => g (bw n 0 z)) j = bw n 0 (pj n g (c + kk n g - j % kk n g))) (j : ℕ) :
    sRotB2W n (fun z => g (bw n 0 z)) j ↔ sRotB2W n g (c + kk n g - j % kk n g) := by
  unfold sRotB2W
  rw [hK, sRAB_B2s n g hn hk c hc hK hσ, sRAB_B2S n g hn hk c hc hK hσ,
    sRAB_B2dm n g hn hk c hc hK hσ, sRefl_rview n g hn hk c hc hK hσ j]
  apply sRAB_all_transfer _ c hk
  · intro j2 _
    rw [sRefl_bsize n g hn hk c hc hK hσ, sRefl_rview n g hn hk c hc hK hσ j2]
    constructor
    · intro h q hq hb hq1 hq2
      obtain ⟨q', hq', rfl⟩ := (sRAB_mem_nbBlk n g hn hk c hc hK hσ j2 q).1 hq
      exact h q' hq' hb hq1 hq2
    · intro h q' hq' hb hq1 hq2
      exact h _ ((sRAB_mem_nbBlk n g hn hk c hc hK hσ j2 _).2 ⟨q', hq', rfl⟩) hb hq1 hq2
  · intro a b h
    rw [sRot_bsize_congr n g a b h, sRot_nbBlk_congr n g a b h, sRot_rview_congr n g a b h]

theorem sRAB_B2 (n : ℕ) (g : ℕ → ℕ) (hn : 0 < n) (hk : 0 < kk n g) (c : ℕ) (hc : c < kk n g)
    (hK : kk n (fun z => g (bw n 0 z)) = kk n g)
    (hσ : ∀ j, pj n (fun z => g (bw n 0 z)) j = bw n 0 (pj n g (c + kk n g - j % kk n g))) (x y : ℕ) (hx : x < n) (hy : y < n) :
    (x, y) ∈ playersB2 n (fun z => g (bw n 0 z)) ↔ (bw n 0 x, bw n 0 y) ∈ playersB2 n g := by
  have : NeZero n := ⟨by omega⟩
  rw [sRot_mem_playersB2, sRot_mem_playersB2, hK, sRAB_B2s n g hn hk c hc hK hσ,
    sRAB_B2S n g hn hk c hc hK hσ, sRAB_B2dm n g hn hk c hc hK hσ]
  apply sRAB_transfer _ c hk
  · intro j _
    rw [sRefl_bsize n g hn hk c hc hK hσ, sRAB_W n g hn hk c hc hK hσ j, hσ,
      sRAB_bw0_iff n _ _ (pj_occupied n g hk _).1 hx]
    apply and_congr_right; intro _; apply and_congr_right; intro _
    constructor
    · rintro ⟨q, hq, h1, h2, h3, h4⟩
      exact ⟨_, (sRAB_mem_nbBlk n g hn hk c hc hK hσ j _).2 ⟨q, hq, rfl⟩, h1, h2, h3, by rw [h4]⟩
    · rintro ⟨q, hq, h1, h2, h3, h4⟩
      obtain ⟨q', hq', rfl⟩ := (sRAB_mem_nbBlk n g hn hk c hc hK hσ j q).1 hq
      refine ⟨q', hq', h1, h2, h3, ?_⟩
      have := (sRAB_bw0_iff n _ _ (sRot_nbBlk_lt n _ j q' hq') (sRot_bw_lt n 0 y)).1 h4
      rwa [sRB_bw0_bw0 n y hy] at this
  · intro a b h
    unfold sRotB2W
    rw [sRot_bsize_congr n g a b h, sRot_nbBlk_congr n g a b h, sRot_pj_congr n g a b h,
      sRot_rview_congr n g a b h]


theorem sRefl_playersA (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (g : ℕ → ℕ) (hsum : ∑ z ∈ Finset.range n, g z = k) (hfree : ∀ z < n, g z ≤ 1)
    (hkind : kind n g = .A) (x y : ℕ) (hx : x < n) (hy : y < n) :
    (x, y) ∈ playersA n (fun z => g (bw n 0 z)) ↔ (bw n 0 x, bw n 0 y) ∈ playersA n g := by
  have _hunused : Nat.Coprime n k ∧ kind n g = kind n g := ⟨hc, hkind ▸ rfl⟩
  clear _hunused
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le k) hkn
  have hK0 : kk n g = k := (filter_length_eq_sum g n hfree).trans hsum
  have hk0 : 0 < kk n g := by omega
  obtain ⟨hK, c, hc', hσ⟩ := sRefl_index n g hn hk0
  exact sRAB_A n g hn hk0 c hc' hK hσ x y hx hy

theorem sRefl_playersB2 (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (g : ℕ → ℕ) (hsum : ∑ z ∈ Finset.range n, g z = k) (hfree : ∀ z < n, g z ≤ 1)
    (hkind : kind n g = .B2) (x y : ℕ) (hx : x < n) (hy : y < n) :
    (x, y) ∈ playersB2 n (fun z => g (bw n 0 z)) ↔ (bw n 0 x, bw n 0 y) ∈ playersB2 n g := by
  have _hunused : Nat.Coprime n k ∧ kind n g = kind n g := ⟨hc, hkind ▸ rfl⟩
  clear _hunused
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le k) hkn
  have hK0 : kk n g = k := (filter_length_eq_sum g n hfree).trans hsum
  have hk0 : 0 < kk n g := by omega
  obtain ⟨hK, c, hc', hσ⟩ := sRefl_index n g hn hk0
  exact sRAB_B2 n g hn hk0 c hc' hK hσ x y hx hy

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams
