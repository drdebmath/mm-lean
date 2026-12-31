module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.Rules
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.ReadingSetupRot

@[expose] public section

/-!
# Gaps, blocks, views, leaders and type under the reflection `z ↦ -z`

Subtask of hub task 2512 (FlocchiniTeams/ReadingSetupRefl.lean, `setupPlayers_refl`).
[Flocchini2013Ring] Algorithmica 65(3) 2013, Section 3 (Set-Up types pp.8-9, Tower-Creation p.15).
`g'` is the reflection `fun z => g (bw n 0 z)`; robot `j` of `g'` is robot `σ j = c + kk - j % kk` of `g`
(`sRefl_index`).

Proof.  Index identities are checked in `ZMod kk` (`sRB_mod`, then `simp` with `Nat.cast_sub` discharged by `omega`): `σ j ≡ c - j`,
so `σ (j + 1) ≡ σ j - 1` and the gap after robot `j` of `g'` is the gap before robot `σ j` of `g`
(`sRefl_gap`, casts into `ZMod n` with `sRot_dist_cast`, `sRot_bw_cast`).  `dmin` is a minimum over
the same set of gaps; the runs swap through `sRot_takeWhile_congr`.  `sRefl_same_block`: runs are
characterised as `takeWhile` lengths (`sRB_tw_spec`, `sRB_tw_eq`); with a broken link the two runs of a
robot do not cover the ring (`sRB_sum_lt`), so the first robot's forward run ends at the same last
robot (`sRB_last_first`) and dually (`sRB_first_last`).  Views: the forward and backward occupancy
sequences swap and `vmax` is symmetric (`sRB_vmax_comm`, from `fb_lexLe_antisymm`, `fb_lexLe_total`).
Leaders, leading blocks and the type transfer through the bijection `σ` of `0..kk-1`
(`sRB_ex`, `sRB_all`, `sRB_any`, `sRB_allb`).

| Item | Lean | Status | `#print axioms` |
|---|---|---|---|
| gaps / links reverse | `sRefl_gap, sRefl_link` | PROVED | propext, Classical.choice, Quot.sound |
| interdistance invariant | `sRefl_dmin` | PROVED | propext, Classical.choice, Quot.sound |
| forward and backward runs swap | `sRefl_fwdRun, sRefl_bwdRun` | PROVED | propext, Classical.choice, Quot.sound |
| isolated robots, block sizes | `sRefl_isolated, sRefl_bsize` | PROVED | propext, Classical.choice, Quot.sound |
| first and last robots swap | `sRefl_firstOf, sRefl_lastOf` | PROVED | propext, Classical.choice, Quot.sound |
| same first robot iff same last robot | `sRefl_same_block` | PROVED | propext, Classical.choice, Quot.sound |
| views invariant | `sRefl_viewAt, sRefl_rview` | PROVED | propext, Classical.choice, Quot.sound |
| leaders, leading blocks | `sRefl_leader, sRefl_leading` | PROVED | propext, Classical.choice, Quot.sound |
| the Set-Up type is invariant | `sRefl_kind` | PROVED | propext, Classical.choice, Quot.sound |
| outward / inward of a border robot | `sRefl_outward, sRefl_inward` | PROVED | propext, Classical.choice, Quot.sound |
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

open MobilityMatters.Assemble.GraphRobots

/-! ### Index arithmetic mod `kk` -/

/-- Equality of the casts of `a` and `b` in `ZMod K` implies equality of their residues modulo `K`: `a % K = b % K`. No positivity hypothesis on `K` is needed. -/
theorem sRB_mod (K a b : ℕ) (h : (a : ZMod K) = b) : a % K = b % K :=
  (ZMod.natCast_eq_natCast_iff' a b K).mp h

/-- Applying the reflection index map `j ↦ c + K - j % K` twice, modulo `K`, returns the original residue: for `hK : 0 < K` and `hi : i < K`, `(c + K - ((c + K - i) % K) % K) % K = i % K`. -/
theorem sRB_pre (K c i : ℕ) (hK : 0 < K) (hi : i < K) :
    (c + K - ((c + K - i) % K) % K) % K = i % K := by
  have := Nat.mod_lt (c + K - i) hK
  have := Nat.mod_lt ((c + K - i) % K) hK
  apply sRB_mod; (simp (disch := omega) only [Nat.cast_add, Nat.cast_sub, Nat.cast_one, Nat.cast_zero, ZMod.natCast_mod, ZMod.natCast_self]; try ring)

/-- Existence of an index `j < K` with `P (c + K - j % K)` is equivalent to existence of an index `i < K` with `P i`, provided `hK : 0 < K` and `P` respects equality modulo `K` (`hP`). The reflected index is `j ↦ c + K - j % K`. -/
theorem sRB_ex (K c : ℕ) (hK : 0 < K) (P : ℕ → Prop)
    (hP : ∀ a b, a % K = b % K → (P a ↔ P b)) :
    (∃ j < K, P (c + K - j % K)) ↔ ∃ j < K, P j := by
  constructor
  · rintro ⟨j, -, hj⟩
    exact ⟨_, Nat.mod_lt _ hK, (hP _ _ (Nat.mod_mod _ _).symm).1 hj⟩
  · rintro ⟨i, hi, hP'⟩
    exact ⟨(c + K - i) % K, Nat.mod_lt _ hK, (hP _ _ (sRB_pre K c i hK hi)).2 hP'⟩

/-- The universal statement `∀ j < K, P (c + K - j % K)` is equivalent to `∀ j < K, P j`, provided `hK : 0 < K` and `P` respects equality modulo `K` (`hP`). -/
theorem sRB_all (K c : ℕ) (hK : 0 < K) (P : ℕ → Prop)
    (hP : ∀ a b, a % K = b % K → (P a ↔ P b)) :
    (∀ j < K, P (c + K - j % K)) ↔ ∀ j < K, P j := by
  constructor
  · intro h i hi
    exact (hP _ _ (sRB_pre K c i hK hi)).1 (h _ (Nat.mod_lt _ hK))
  · intro h j _
    exact (hP _ _ (Nat.mod_mod _ _).symm).2 (h _ (Nat.mod_lt _ hK))

/-- The `Bool` function `f` being `true` at some reflected index `c + K - j % K` for `j ∈ List.range K` is the same as being `true` at some index in `List.range K`, provided `hK : 0 < K` and `f` respects equality modulo `K` (`hf`). -/
theorem sRB_any (K c : ℕ) (hK : 0 < K) (f : ℕ → Bool) (hf : ∀ a b, a % K = b % K → f a = f b) :
    (List.range K).any (fun j => f (c + K - j % K)) = (List.range K).any f := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range]
  exact sRB_ex K c hK (fun j => f j = true) (fun a b h => by rw [hf a b h])

/-- The `Bool` function `f` being `true` at every reflected index `c + K - j % K` for `j ∈ List.range K` is the same as being `true` at every index in `List.range K`, provided `hK : 0 < K` and `f` respects equality modulo `K` (`hf`). -/
theorem sRB_allb (K c : ℕ) (hK : 0 < K) (f : ℕ → Bool) (hf : ∀ a b, a % K = b % K → f a = f b) :
    (List.range K).all (fun j => f (c + K - j % K)) = (List.range K).all f := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, List.mem_range]
  exact sRB_all K c hK (fun j => f j = true) (fun a b h => by rw [hf a b h])

/-- The reflected index map is injective on indices below `K`: if `hx : x < K`, `hy : y < K` and `(c + K - x) % K = (c + K - y) % K`, then `x = y`. -/
theorem sRB_neg_inj (K c x y : ℕ) (hx : x < K) (hy : y < K)
    (h : (c + K - x) % K = (c + K - y) % K) : x = y := by
  have h' := (ZMod.natCast_eq_natCast_iff' _ _ K).mpr h
  simp (disch := omega) only [Nat.cast_add, Nat.cast_sub, ZMod.natCast_self] at h'
  have e : (x : ZMod K) = y := by linear_combination -h'
  have := sRB_mod K x y e
  rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this

/-! ### Runs as `takeWhile` lengths -/

/-- For a predicate `p : ℕ → Bool`, the length of the initial segment of `List.range' s K` satisfying `p` is at most `K`; `p (s + t) = true` for every `t` below that length; and if the length is below `K`, then `p (s + length) = false`, i.e. the run stops at the first failing position. -/
theorem sRB_tw_spec (p : ℕ → Bool) : ∀ (K s : ℕ),
    ((List.range' s K).takeWhile p).length ≤ K ∧
    (∀ t < ((List.range' s K).takeWhile p).length, p (s + t) = true) ∧
    (((List.range' s K).takeWhile p).length < K →
      p (s + ((List.range' s K).takeWhile p).length) = false)
  | 0, s => by simp
  | K + 1, s => by
    rw [List.range'_succ]
    by_cases hs : p s = true
    · rw [List.takeWhile_cons_of_pos hs, List.length_cons]
      obtain ⟨h1, h2, h3⟩ := sRB_tw_spec p K (s + 1)
      refine ⟨by omega, fun t ht => ?_, fun ht => ?_⟩
      · rcases t with _ | t
        · simpa using hs
        · rw [show s + (t + 1) = s + 1 + t by omega]; exact h2 t (by omega)
      · rw [show s + (((List.range' (s + 1) K).takeWhile p).length + 1) =
          s + 1 + ((List.range' (s + 1) K).takeWhile p).length by omega]
        exact h3 (by omega)
    · rw [List.takeWhile_cons_of_neg hs]
      simp only [Bool.not_eq_true] at hs
      simp [hs]

/-- The length of the initial `p`-segment of `List.range' s K` equals `r` when `hr : r ≤ K`, `p (s + t) = true` for all `t < r` (`h1`), and `r < K` implies `p (s + r) = false` (`h2`). -/
theorem sRB_tw_eq (p : ℕ → Bool) (K s r : ℕ) (hr : r ≤ K) (h1 : ∀ t < r, p (s + t) = true)
    (h2 : r < K → p (s + r) = false) : ((List.range' s K).takeWhile p).length = r := by
  obtain ⟨a, b, d⟩ := sRB_tw_spec p K s
  rcases lt_trichotomy ((List.range' s K).takeWhile p).length r with h | h | h
  · have := d (by omega); rw [h1 _ h] at this; exact absurd this (by simp)
  · exact h
  · have := h2 (by omega); rw [b r h] at this; exact absurd this (by simp)

/-- For robot `a`, `fwdRun n g a` — the number of consecutive forward `link` values starting at `a` — is at most `kk n g`; `link n g (a + t) = true` for all `t < fwdRun n g a`; and if `fwdRun n g a < kk n g` then `link n g (a + fwdRun n g a) = false`. -/
theorem sRB_fwd_spec (n : ℕ) (g : ℕ → ℕ) (a : ℕ) :
    fwdRun n g a ≤ kk n g ∧ (∀ t < fwdRun n g a, link n g (a + t) = true) ∧
      (fwdRun n g a < kk n g → link n g (a + fwdRun n g a) = false) := by
  have h := sRB_tw_spec (fun t => link n g (a + t)) (kk n g) 0
  rw [← List.range_eq_range'] at h
  simp only [Nat.zero_add] at h
  exact h

/-- For robot `a`, `bwdRun n g a` — the number of consecutive backward `link` values ending at `a` — is at most `kk n g`; `link n g (a + kk n g - 1 - t) = true` for all `t < bwdRun n g a`; and if `bwdRun n g a < kk n g` then `link n g (a + kk n g - 1 - bwdRun n g a) = false`. -/
theorem sRB_bwd_spec (n : ℕ) (g : ℕ → ℕ) (a : ℕ) :
    bwdRun n g a ≤ kk n g ∧ (∀ t < bwdRun n g a, link n g (a + kk n g - 1 - t) = true) ∧
      (bwdRun n g a < kk n g → link n g (a + kk n g - 1 - bwdRun n g a) = false) := by
  have h := sRB_tw_spec (fun t => link n g (a + kk n g - 1 - t)) (kk n g) 0
  rw [← List.range_eq_range'] at h
  simp only [Nat.zero_add] at h
  exact h

/-- The forward run `fwdRun n g a` equals `r` when `hr : r ≤ kk n g`, `link n g (a + t) = true` for all `t < r` (`h1`), and `r < kk n g` implies `link n g (a + r) = false` (`h2`). -/
theorem sRB_fwd_eq (n : ℕ) (g : ℕ → ℕ) (a r : ℕ) (hr : r ≤ kk n g)
    (h1 : ∀ t < r, link n g (a + t) = true) (h2 : r < kk n g → link n g (a + r) = false) :
    fwdRun n g a = r := by
  unfold fwdRun; rw [List.range_eq_range']
  exact sRB_tw_eq _ _ 0 r hr (fun t ht => by simpa using h1 t ht) (fun h => by simpa using h2 h)

/-- For robot `a`, the backward run `bwdRun n g a` — the number of consecutive `link` values `link n g (a + kk n g - 1 - t)` for `t = 0, 1, …` — equals `r` when `hr : r ≤ kk n g`, `link n g (a + kk n g - 1 - t) = true` for all `t < r` (`h1`), and `r < kk n g` implies `link n g (a + kk n g - 1 - r) = false` (`h2`), i.e. the run stops at the first failing position. The backward analogue of `sRB_fwd_eq`. -/
theorem sRB_bwd_eq (n : ℕ) (g : ℕ → ℕ) (a r : ℕ) (hr : r ≤ kk n g)
    (h1 : ∀ t < r, link n g (a + kk n g - 1 - t) = true)
    (h2 : r < kk n g → link n g (a + kk n g - 1 - r) = false) : bwdRun n g a = r := by
  unfold bwdRun; rw [List.range_eq_range']
  exact sRB_tw_eq _ _ 0 r hr (fun t ht => by simpa using h1 t ht) (fun h => by simpa using h2 h)

/-- With a broken link, the two runs of a robot do not cover the ring. -/
theorem sRB_sum_lt (n : ℕ) (g : ℕ → ℕ) (hk : 0 < kk n g) (hbr : ∃ j, link n g j = false) (a : ℕ) :
    bwdRun n g a + fwdRun n g a < kk n g := by
  obtain ⟨hb0, hb1, -⟩ := sRB_bwd_spec n g a
  obtain ⟨hr0, hr1, -⟩ := sRB_fwd_spec n g a
  obtain ⟨m, hm⟩ := hbr
  by_contra hc
  have hal := Nat.mod_lt a hk
  have hs : (m + kk n g - a % kk n g) % kk n g < kk n g := Nat.mod_lt _ hk
  have hsm : (a + (m + kk n g - a % kk n g) % kk n g) % kk n g = m % kk n g :=
    sRB_mod _ _ _ (by (simp (disch := omega) only [Nat.cast_add, Nat.cast_sub, Nat.cast_one, Nat.cast_zero, ZMod.natCast_mod, ZMod.natCast_self]; try ring))
  by_cases h : (m + kk n g - a % kk n g) % kk n g < fwdRun n g a
  · have := hr1 _ h
    rw [sRot_link_congr n g _ _ hsm, hm] at this; exact Bool.false_ne_true this
  · have := hb1 (kk n g - 1 - (m + kk n g - a % kk n g) % kk n g) (by omega)
    rw [show a + kk n g - 1 - (kk n g - 1 - (m + kk n g - a % kk n g) % kk n g) =
      a + (m + kk n g - a % kk n g) % kk n g by omega, sRot_link_congr n g _ _ hsm, hm] at this
    exact Bool.false_ne_true this

/-- When `hk : 0 < kk n g` and some link is broken (`hbr : ∃ j, link n g j = false`), the last robot of the block of the first robot of `a`'s block is the last robot of `a`'s block: `lastOf n g (firstOf n g a) = lastOf n g a`. Here `firstOf n g a = (a + kk n g - bwdRun n g a) % kk n g` and `lastOf n g a = (a + fwdRun n g a) % kk n g`; the broken link keeps `bwdRun n g a + fwdRun n g a < kk n g`, so the two runs do not wrap around the ring. -/
theorem sRB_last_first (n : ℕ) (g : ℕ → ℕ) (hk : 0 < kk n g) (hbr : ∃ j, link n g j = false)
    (a : ℕ) : lastOf n g (firstOf n g a) = lastOf n g a := by
  obtain ⟨hb0, hb1, hb2⟩ := sRB_bwd_spec n g a
  obtain ⟨hr0, hr1, hr2⟩ := sRB_fwd_spec n g a
  have hsum := sRB_sum_lt n g hk hbr a
  have hfe : firstOf n g a = (a + kk n g - bwdRun n g a) % kk n g := rfl
  have hff : fwdRun n g (firstOf n g a) = bwdRun n g a + fwdRun n g a := by
    apply sRB_fwd_eq n g _ _ (by omega)
    · intro t ht
      rw [hfe]
      by_cases h : t < bwdRun n g a
      · rw [sRot_link_congr n g _ (a + kk n g - 1 - (bwdRun n g a - 1 - t))
          (sRB_mod _ _ _ (by (simp (disch := omega) only [Nat.cast_add, Nat.cast_sub, Nat.cast_one, Nat.cast_zero, ZMod.natCast_mod, ZMod.natCast_self]; try ring)))]
        exact hb1 _ (by omega)
      · rw [sRot_link_congr n g _ (a + (t - bwdRun n g a)) (sRB_mod _ _ _ (by (simp (disch := omega) only [Nat.cast_add, Nat.cast_sub, Nat.cast_one, Nat.cast_zero, ZMod.natCast_mod, ZMod.natCast_self]; try ring)))]
        exact hr1 _ (by omega)
    · intro _
      rw [hfe, sRot_link_congr n g _ (a + fwdRun n g a) (sRB_mod _ _ _ (by (simp (disch := omega) only [Nat.cast_add, Nat.cast_sub, Nat.cast_one, Nat.cast_zero, ZMod.natCast_mod, ZMod.natCast_self]; try ring)))]
      exact hr2 (by omega)
  show (firstOf n g a + fwdRun n g (firstOf n g a)) % kk n g = (a + fwdRun n g a) % kk n g
  rw [hff, hfe]
  apply sRB_mod; (simp (disch := omega) only [Nat.cast_add, Nat.cast_sub, Nat.cast_one, Nat.cast_zero, ZMod.natCast_mod, ZMod.natCast_self]; try ring)

/-- When `hk : 0 < kk n g` and some link is broken (`hbr : ∃ j, link n g j = false`), the first robot of the block of the last robot of `a`'s block is the first robot of `a`'s block: `firstOf n g (lastOf n g a) = firstOf n g a`. Here `firstOf n g a = (a + kk n g - bwdRun n g a) % kk n g` and `lastOf n g a = (a + fwdRun n g a) % kk n g`; the broken link keeps `bwdRun n g a + fwdRun n g a < kk n g`, so the two runs do not wrap around the ring. -/
theorem sRB_first_last (n : ℕ) (g : ℕ → ℕ) (hk : 0 < kk n g) (hbr : ∃ j, link n g j = false)
    (a : ℕ) : firstOf n g (lastOf n g a) = firstOf n g a := by
  obtain ⟨hb0, hb1, hb2⟩ := sRB_bwd_spec n g a
  obtain ⟨hr0, hr1, hr2⟩ := sRB_fwd_spec n g a
  have hsum := sRB_sum_lt n g hk hbr a
  have hle : lastOf n g a = (a + fwdRun n g a) % kk n g := rfl
  have hl := Nat.mod_lt (a + fwdRun n g a) hk
  have hbb : bwdRun n g (lastOf n g a) = bwdRun n g a + fwdRun n g a := by
    apply sRB_bwd_eq n g _ _ (by omega)
    · intro t ht
      rw [hle]
      by_cases h : t < fwdRun n g a
      · rw [sRot_link_congr n g _ (a + (fwdRun n g a - 1 - t)) (sRB_mod _ _ _ (by (simp (disch := omega) only [Nat.cast_add, Nat.cast_sub, Nat.cast_one, Nat.cast_zero, ZMod.natCast_mod, ZMod.natCast_self]; try ring)))]
        exact hr1 _ (by omega)
      · rw [sRot_link_congr n g _ (a + kk n g - 1 - (t - fwdRun n g a))
          (sRB_mod _ _ _ (by (simp (disch := omega) only [Nat.cast_add, Nat.cast_sub, Nat.cast_one, Nat.cast_zero, ZMod.natCast_mod, ZMod.natCast_self]; try ring)))]
        exact hb1 _ (by omega)
    · intro _
      rw [hle, sRot_link_congr n g _ (a + kk n g - 1 - bwdRun n g a)
        (sRB_mod _ _ _ (by (simp (disch := omega) only [Nat.cast_add, Nat.cast_sub, Nat.cast_one, Nat.cast_zero, ZMod.natCast_mod, ZMod.natCast_self]; try ring)))]
      exact hb2 (by omega)
  show (lastOf n g a + kk n g - bwdRun n g (lastOf n g a)) % kk n g =
    (a + kk n g - bwdRun n g a) % kk n g
  rw [hbb, hle]
  apply sRB_mod; (simp (disch := omega) only [Nat.cast_add, Nat.cast_sub, Nat.cast_one, Nat.cast_zero, ZMod.natCast_mod, ZMod.natCast_self]; try ring)

/-! ### Gaps, links and blocks -/

/-- Under the reflection `z ↦ bw n 0 z`, the gap after robot `j` of the reflected configuration `fun z => g (bw n 0 z)` is the gap in `g` at the preceding reflected index: `gap n (fun z => g (bw n 0 z)) j = gap n g (c + kk n g - j % kk n g + kk n g - 1)`. The hypotheses are `hn : 0 < n`, `hk : 0 < kk n g`, `hc : c < kk n g`, `hK`, saying the reflection preserves the number `kk` of occupied nodes, and `hσ`, saying the `j`-th occupied node of the reflection is `bw n 0 (pj n g (c + kk n g - j % kk n g))`, i.e. the reflection of the occupied node at the reflected index `c + kk n g - j % kk n g`. -/
theorem sRefl_gap (n : ℕ) (g : ℕ → ℕ) (hn : 0 < n) (hk : 0 < kk n g) (c : ℕ) (hc : c < kk n g)
    (hK : kk n (fun z => g (bw n 0 z)) = kk n g)
    (hσ : ∀ j, pj n (fun z => g (bw n 0 z)) j = bw n 0 (pj n g (c + kk n g - j % kk n g))) (j : ℕ) :
    gap n (fun z => g (bw n 0 z)) j = gap n g (c + kk n g - j % kk n g + kk n g - 1) := by
  have : NeZero n := ⟨by omega⟩
  have hk' : 0 < kk n (fun z => g (bw n 0 z)) := hK ▸ hk
  have h1 := Nat.mod_lt j hk
  have h2 := Nat.mod_lt (j + 1) hk
  unfold gap
  rw [sRot_dist_cast n _ _ (pj_occupied n _ hk' j).1, sRot_dist_cast n _ _ (pj_occupied n g hk _).1]
  congr 1
  rw [hσ, hσ, sRot_bw_cast, sRot_bw_cast,
    sRot_pj_congr n g (c + kk n g - (j + 1) % kk n g) (c + kk n g - j % kk n g + kk n g - 1)
      (sRB_mod _ _ _ (by (simp (disch := omega) only [Nat.cast_add, Nat.cast_sub, Nat.cast_one, Nat.cast_zero, ZMod.natCast_mod, ZMod.natCast_self]; try ring))),
    sRot_pj_congr n g (c + kk n g - j % kk n g + kk n g - 1 + 1) (c + kk n g - j % kk n g)
      (sRB_mod _ _ _ (by (simp (disch := omega) only [Nat.cast_add, Nat.cast_sub, Nat.cast_one, Nat.cast_zero, ZMod.natCast_mod, ZMod.natCast_self]; try ring)))]
  ring

/-- The interdistance `dmin` — the minimum of `gap n g j` over `j ∈ List.range (kk n g)` — is unchanged by the reflection `z ↦ bw n 0 z`: `dmin n (fun z => g (bw n 0 z)) = dmin n g`. The hypotheses are `hn : 0 < n`, `hk : 0 < kk n g`, `hc : c < kk n g`, `hK` (the reflection preserves `kk n g`) and `hσ` (the reflected occupied nodes are the reflections of the occupied nodes at the reflected indices `c + kk n g - j % kk n g`); by `sRefl_gap` the reflected gaps are a permutation of the gaps of `g`. -/
theorem sRB_dmin (n : ℕ) (g : ℕ → ℕ) (hn : 0 < n) (hk : 0 < kk n g) (c : ℕ) (hc : c < kk n g)
    (hK : kk n (fun z => g (bw n 0 z)) = kk n g)
    (hσ : ∀ j, pj n (fun z => g (bw n 0 z)) j = bw n 0 (pj n g (c + kk n g - j % kk n g))) :
    dmin n (fun z => g (bw n 0 z)) = dmin n g := by
  unfold dmin
  rw [hK]
  apply sRot_foldr_min_eq
  intro v
  simp only [List.mem_map, List.mem_range, sRefl_gap n g hn hk c hc hK hσ]
  constructor
  · rintro ⟨j, -, rfl⟩
    exact ⟨(c + kk n g - j % kk n g + kk n g - 1) % kk n g, Nat.mod_lt _ hk,
      sRot_gap_congr n g _ _ (Nat.mod_mod _ _)⟩
  · rintro ⟨i, hi, rfl⟩
    have h1 := Nat.mod_lt (c + kk n g - 1 - i) hk
    have h2 := Nat.mod_lt ((c + kk n g - 1 - i) % kk n g) hk
    exact ⟨(c + kk n g - 1 - i) % kk n g, h1, sRot_gap_congr n g _ _ (sRB_mod _ _ _ (by (simp (disch := omega) only [Nat.cast_add, Nat.cast_sub, Nat.cast_one, Nat.cast_zero, ZMod.natCast_mod, ZMod.natCast_self]; try ring)))⟩

/-- Under the reflection `z ↦ bw n 0 z`, the link after robot `j` of the reflected configuration `fun z => g (bw n 0 z)` is the link in `g` at the preceding reflected index: `link n (fun z => g (bw n 0 z)) j = link n g (c + kk n g - j % kk n g + kk n g - 1)`. The hypotheses are `hn : 0 < n`, `hk : 0 < kk n g`, `hc : c < kk n g`, `hK` (the reflection preserves `kk n g`) and `hσ` (the reflected occupied nodes are the reflections of the occupied nodes at the reflected indices `c + kk n g - j % kk n g`); it follows from `sRefl_gap` and `sRB_dmin`, since `link n g j` is `gap n g j == dmin n g`. -/
theorem sRefl_link (n : ℕ) (g : ℕ → ℕ) (hn : 0 < n) (hk : 0 < kk n g) (c : ℕ) (hc : c < kk n g)
    (hK : kk n (fun z => g (bw n 0 z)) = kk n g)
    (hσ : ∀ j, pj n (fun z => g (bw n 0 z)) j = bw n 0 (pj n g (c + kk n g - j % kk n g))) (j : ℕ) :
    link n (fun z => g (bw n 0 z)) j = link n g (c + kk n g - j % kk n g + kk n g - 1) := by
  unfold link; rw [sRefl_gap n g hn hk c hc hK hσ, sRB_dmin n g hn hk c hc hK hσ]

/-- The interdistance `dmin` is unchanged by the reflection `z ↦ bw n 0 z`: `dmin n (fun z => g (bw n 0 z)) = dmin n g`. The hypotheses are `hn : 0 < n`, `hk : 0 < kk n g`, `hc : c < kk n g`, `hK` (the reflection preserves `kk n g`) and `hσ` (the reflected occupied nodes are the reflections of the occupied nodes at the reflected indices `c + kk n g - j % kk n g`). This is `sRB_dmin` under the same hypotheses. -/
theorem sRefl_dmin (n : ℕ) (g : ℕ → ℕ) (hn : 0 < n) (hk : 0 < kk n g) (c : ℕ) (hc : c < kk n g)
    (hK : kk n (fun z => g (bw n 0 z)) = kk n g)
    (hσ : ∀ j, pj n (fun z => g (bw n 0 z)) j = bw n 0 (pj n g (c + kk n g - j % kk n g))) :
    dmin n (fun z => g (bw n 0 z)) = dmin n g :=
  sRB_dmin n g hn hk c hc hK hσ

/-- Under the reflection `z ↦ bw n 0 z`, the forward run of robot `j` of the reflected configuration `fun z => g (bw n 0 z)` is the backward run of the reflected robot in `g`: `fwdRun n (fun z => g (bw n 0 z)) j = bwdRun n g (c + kk n g - j % kk n g)`. The hypotheses are `hn : 0 < n`, `hk : 0 < kk n g`, `hc : c < kk n g`, `hK` (the reflection preserves `kk n g`) and `hσ` (the reflected occupied nodes are the reflections of the occupied nodes at the reflected indices `c + kk n g - j % kk n g`); reflection reverses direction, so forward links become backward links, via `sRefl_link`. -/
theorem sRefl_fwdRun (n : ℕ) (g : ℕ → ℕ) (hn : 0 < n) (hk : 0 < kk n g) (c : ℕ) (hc : c < kk n g)
    (hK : kk n (fun z => g (bw n 0 z)) = kk n g)
    (hσ : ∀ j, pj n (fun z => g (bw n 0 z)) j = bw n 0 (pj n g (c + kk n g - j % kk n g))) (j : ℕ) :
    fwdRun n (fun z => g (bw n 0 z)) j = bwdRun n g (c + kk n g - j % kk n g) := by
  unfold fwdRun bwdRun
  rw [hK]
  congr 1
  apply sRot_takeWhile_congr
  intro t ht
  have ht' := List.mem_range.mp ht
  have h1 := Nat.mod_lt j hk
  have h2 := Nat.mod_lt (j + t) hk
  rw [sRefl_link n g hn hk c hc hK hσ]
  exact sRot_link_congr n g _ _ (sRB_mod _ _ _ (by (simp (disch := omega) only [Nat.cast_add, Nat.cast_sub, Nat.cast_one, Nat.cast_zero, ZMod.natCast_mod, ZMod.natCast_self]; try ring)))

/-- Under the reflection `z ↦ bw n 0 z`, the backward run of robot `j` of the reflected configuration `fun z => g (bw n 0 z)` is the forward run of the reflected robot in `g`: `bwdRun n (fun z => g (bw n 0 z)) j = fwdRun n g (c + kk n g - j % kk n g)`. The hypotheses are `hn : 0 < n`, `hk : 0 < kk n g`, `hc : c < kk n g`, `hK` (the reflection preserves `kk n g`) and `hσ` (the reflected occupied nodes are the reflections of the occupied nodes at the reflected indices `c + kk n g - j % kk n g`); reflection reverses direction, so backward links become forward links, via `sRefl_link`. -/
theorem sRefl_bwdRun (n : ℕ) (g : ℕ → ℕ) (hn : 0 < n) (hk : 0 < kk n g) (c : ℕ) (hc : c < kk n g)
    (hK : kk n (fun z => g (bw n 0 z)) = kk n g)
    (hσ : ∀ j, pj n (fun z => g (bw n 0 z)) j = bw n 0 (pj n g (c + kk n g - j % kk n g))) (j : ℕ) :
    bwdRun n (fun z => g (bw n 0 z)) j = fwdRun n g (c + kk n g - j % kk n g) := by
  unfold fwdRun bwdRun
  rw [hK]
  congr 1
  apply sRot_takeWhile_congr
  intro t ht
  have ht' := List.mem_range.mp ht
  have h1 := Nat.mod_lt j hk
  have h2 := Nat.mod_lt (j + kk n g - 1 - t) hk
  rw [sRefl_link n g hn hk c hc hK hσ]
  exact sRot_link_congr n g _ _ (sRB_mod _ _ _ (by (simp (disch := omega) only [Nat.cast_add, Nat.cast_sub, Nat.cast_one, Nat.cast_zero, ZMod.natCast_mod, ZMod.natCast_self]; try ring)))

/-- Isolation is preserved by the reflection `z ↦ bw n 0 z`: robot `j` of the reflected configuration `fun z => g (bw n 0 z)` is isolated (`!link … j && !link … (j + kk n g - 1)`) exactly when the reflected robot `c + kk n g - j % kk n g` of `g` is isolated. The hypotheses are `hn : 0 < n`, `hk : 0 < kk n g`, `hc : c < kk n g`, `hK` (the reflection preserves `kk n g`) and `hσ` (the reflected occupied nodes are the reflections of the occupied nodes at the reflected indices `c + kk n g - j % kk n g`); it follows from `sRefl_link`, swapping the two neighbouring links. -/
theorem sRefl_isolated (n : ℕ) (g : ℕ → ℕ) (hn : 0 < n) (hk : 0 < kk n g) (c : ℕ) (hc : c < kk n g)
    (hK : kk n (fun z => g (bw n 0 z)) = kk n g)
    (hσ : ∀ j, pj n (fun z => g (bw n 0 z)) j = bw n 0 (pj n g (c + kk n g - j % kk n g))) (j : ℕ) :
    isolated n (fun z => g (bw n 0 z)) j = isolated n g (c + kk n g - j % kk n g) := by
  have h1 := Nat.mod_lt j hk
  have h2 := Nat.mod_lt (j + kk n g - 1) hk
  unfold isolated
  rw [hK, sRefl_link n g hn hk c hc hK hσ, sRefl_link n g hn hk c hc hK hσ,
    sRot_link_congr n g (c + kk n g - (j + kk n g - 1) % kk n g + kk n g - 1)
      (c + kk n g - j % kk n g) (sRB_mod _ _ _ (by (simp (disch := omega) only [Nat.cast_add, Nat.cast_sub, Nat.cast_one, Nat.cast_zero, ZMod.natCast_mod, ZMod.natCast_self]; try ring))), Bool.and_comm]

/-- The block size is preserved by the reflection `z ↦ bw n 0 z`: `bsize n (fun z => g (bw n 0 z)) j = bsize n g (c + kk n g - j % kk n g)`. Here `bsize n g j = bwdRun n g j + fwdRun n g j + 1`, so this follows from `sRefl_fwdRun` and `sRefl_bwdRun`, which swap the forward and backward runs. The hypotheses are `hn : 0 < n`, `hk : 0 < kk n g`, `hc : c < kk n g`, `hK` (the reflection preserves `kk n g`) and `hσ` (the reflected occupied nodes are the reflections of the occupied nodes at the reflected indices `c + kk n g - j % kk n g`). -/
theorem sRefl_bsize (n : ℕ) (g : ℕ → ℕ) (hn : 0 < n) (hk : 0 < kk n g) (c : ℕ) (hc : c < kk n g)
    (hK : kk n (fun z => g (bw n 0 z)) = kk n g)
    (hσ : ∀ j, pj n (fun z => g (bw n 0 z)) j = bw n 0 (pj n g (c + kk n g - j % kk n g))) (j : ℕ) :
    bsize n (fun z => g (bw n 0 z)) j = bsize n g (c + kk n g - j % kk n g) := by
  unfold bsize
  rw [sRefl_bwdRun n g hn hk c hc hK hσ, sRefl_fwdRun n g hn hk c hc hK hσ]
  omega

/-- Under the reflection `z ↦ bw n 0 z`, the first robot of the block of robot `j` of the reflected configuration `fun z => g (bw n 0 z)` is the reflection of the last robot of the block of the reflected robot in `g`: `firstOf n (fun z => g (bw n 0 z)) j = (c + kk n g - lastOf n g (c + kk n g - j % kk n g)) % kk n g`. The hypotheses are `hn : 0 < n`, `hk : 0 < kk n g`, `hc : c < kk n g`, `hK` (the reflection preserves `kk n g`) and `hσ` (the reflected occupied nodes are the reflections of the occupied nodes at the reflected indices `c + kk n g - j % kk n g`); it uses `sRefl_bwdRun`, since reflection reverses the order of a block. -/
theorem sRefl_firstOf (n : ℕ) (g : ℕ → ℕ) (hn : 0 < n) (hk : 0 < kk n g) (c : ℕ) (hc : c < kk n g)
    (hK : kk n (fun z => g (bw n 0 z)) = kk n g)
    (hσ : ∀ j, pj n (fun z => g (bw n 0 z)) j = bw n 0 (pj n g (c + kk n g - j % kk n g))) (j : ℕ) :
    firstOf n (fun z => g (bw n 0 z)) j = (c + kk n g - lastOf n g (c + kk n g - j % kk n g)) % kk n g := by
  have h1 := Nat.mod_lt j hk
  have h2 := sRot_fwdRun_le n g (c + kk n g - j % kk n g)
  have h3 := Nat.mod_lt (c + kk n g - j % kk n g + fwdRun n g (c + kk n g - j % kk n g)) hk
  unfold firstOf lastOf
  rw [hK, sRefl_bwdRun n g hn hk c hc hK hσ]
  apply sRB_mod; (simp (disch := omega) only [Nat.cast_add, Nat.cast_sub, Nat.cast_one, Nat.cast_zero, ZMod.natCast_mod, ZMod.natCast_self]; try ring)

theorem sRefl_lastOf (n : ℕ) (g : ℕ → ℕ) (hn : 0 < n) (hk : 0 < kk n g) (c : ℕ) (hc : c < kk n g)
    (hK : kk n (fun z => g (bw n 0 z)) = kk n g)
    (hσ : ∀ j, pj n (fun z => g (bw n 0 z)) j = bw n 0 (pj n g (c + kk n g - j % kk n g))) (j : ℕ) :
    lastOf n (fun z => g (bw n 0 z)) j = (c + kk n g - firstOf n g (c + kk n g - j % kk n g)) % kk n g := by
  have h1 := Nat.mod_lt j hk
  have h2 := sRot_bwdRun_le n g (c + kk n g - j % kk n g)
  have h3 := Nat.mod_lt (c + kk n g - j % kk n g + kk n g - bwdRun n g (c + kk n g - j % kk n g)) hk
  unfold firstOf lastOf
  rw [hK, sRefl_fwdRun n g hn hk c hc hK hσ]
  apply sRB_mod; (simp (disch := omega) only [Nat.cast_add, Nat.cast_sub, Nat.cast_one, Nat.cast_zero, ZMod.natCast_mod, ZMod.natCast_self]; try ring)

/-- Two robots have the same first robot iff they have the same last robot. -/
theorem sRefl_same_block (n : ℕ) (g : ℕ → ℕ) (hk : 0 < kk n g) (hbr : ∃ j, link n g j = false)
    (a b : ℕ) : firstOf n g a = firstOf n g b ↔ lastOf n g a = lastOf n g b := by
  constructor
  · intro h
    rw [← sRB_last_first n g hk hbr a, h, sRB_last_first n g hk hbr b]
  · intro h
    rw [← sRB_first_last n g hk hbr a, h, sRB_first_last n g hk hbr b]

/-! ### Views, leaders, type -/

theorem sRB_vmax_comm (l m : List ℕ) : vmax l m = vmax m l := by
  unfold vmax
  split_ifs with h1 h2 h2
  · exact (fb_lexLe_antisymm l m h1 h2).symm
  · rfl
  · rfl
  · exact absurd (fb_lexLe_total l m (by simpa using h1)) h2

theorem sRB_bw0_bw0 (n : ℕ) [NeZero n] (p : ℕ) (hp : p < n) : bw n 0 (bw n 0 p) = p :=
  fb_cast_inj (sRot_bw_lt n _ _) hp (by simp only [sRot_bw_cast, Nat.cast_zero]; ring)

/-- The view of a node is that of the reflected node (the two occupancy sequences swap). -/
theorem sRefl_viewAt (n : ℕ) (g : ℕ → ℕ) (hn : 0 < n) (x : ℕ) :
    viewAt n (fun z => g (bw n 0 z)) x = viewAt n g (bw n 0 x) := by
  have : NeZero n := ⟨by omega⟩
  have hF : seqF n (fun z => g (bw n 0 z)) x = seqB n g (bw n 0 x) := by
    unfold seqF seqB
    congr 1; funext t
    dsimp only
    rw [fb_cast_inj (sRot_bw_lt n 0 (fw n x t)) (sRot_bw_lt n (bw n 0 x) t)
      (by simp only [sRot_bw_cast, sRot_fw_cast, Nat.cast_zero]; ring)]
  have hB : seqB n (fun z => g (bw n 0 z)) x = seqF n g (bw n 0 x) := by
    unfold seqF seqB
    congr 1; funext t
    dsimp only
    rw [fb_cast_inj (sRot_bw_lt n 0 (bw n x t)) (sRot_fw_lt n (bw n 0 x) t)
      (by simp only [sRot_bw_cast, sRot_fw_cast, Nat.cast_zero]; ring)]
  unfold viewAt
  rw [hF, hB, sRB_vmax_comm]

theorem sRefl_rview (n : ℕ) (g : ℕ → ℕ) (hn : 0 < n) (hk : 0 < kk n g) (c : ℕ) (hc : c < kk n g)
    (hK : kk n (fun z => g (bw n 0 z)) = kk n g)
    (hσ : ∀ j, pj n (fun z => g (bw n 0 z)) j = bw n 0 (pj n g (c + kk n g - j % kk n g))) (j : ℕ) :
    rview n (fun z => g (bw n 0 z)) j = rview n g (c + kk n g - j % kk n g) := by
  have : NeZero n := ⟨by omega⟩
  unfold rview
  rw [sRefl_viewAt n g hn, hσ, sRB_bw0_bw0 n _ (pj_occupied n g hk _).1]

theorem sRefl_leader (n : ℕ) (g : ℕ → ℕ) (hn : 0 < n) (hk : 0 < kk n g) (c : ℕ) (hc : c < kk n g)
    (hK : kk n (fun z => g (bw n 0 z)) = kk n g)
    (hσ : ∀ j, pj n (fun z => g (bw n 0 z)) j = bw n 0 (pj n g (c + kk n g - j % kk n g))) (j : ℕ) :
    leader n (fun z => g (bw n 0 z)) j = leader n g (c + kk n g - j % kk n g) := by
  unfold leader
  rw [hK]
  simp only [sRefl_rview n g hn hk c hc hK hσ]
  exact sRB_allb _ c hk (fun j' => lexLe (rview n g j') (rview n g (c + kk n g - j % kk n g)))
    (fun a b h => by simp only [sRot_rview_congr n g a b h])

theorem sRefl_leading (n : ℕ) (g : ℕ → ℕ) (hn : 0 < n) (hk : 0 < kk n g) (c : ℕ) (hc : c < kk n g)
    (hK : kk n (fun z => g (bw n 0 z)) = kk n g)
    (hσ : ∀ j, pj n (fun z => g (bw n 0 z)) j = bw n 0 (pj n g (c + kk n g - j % kk n g))) (hbr : ∃ j, link n g j = false) (j : ℕ) :
    leading n (fun z => g (bw n 0 z)) j = leading n g (c + kk n g - j % kk n g) := by
  unfold leading
  rw [hK]
  have e : ∀ j', (firstOf n (fun z => g (bw n 0 z)) j' == firstOf n (fun z => g (bw n 0 z)) j &&
      !isolated n (fun z => g (bw n 0 z)) j' && leader n (fun z => g (bw n 0 z)) j') =
      (firstOf n g (c + kk n g - j' % kk n g) == firstOf n g (c + kk n g - j % kk n g) &&
        !isolated n g (c + kk n g - j' % kk n g) && leader n g (c + kk n g - j' % kk n g)) := by
    intro j'
    rw [sRefl_isolated n g hn hk c hc hK hσ, sRefl_leader n g hn hk c hc hK hσ,
      sRefl_firstOf n g hn hk c hc hK hσ j', sRefl_firstOf n g hn hk c hc hK hσ j]
    congr 2
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    rw [sRefl_same_block n g hk hbr]
    constructor
    · exact sRB_neg_inj _ c _ _ (Nat.mod_lt _ hk) (Nat.mod_lt _ hk)
    · intro h; rw [h]
  simp only [e]
  exact sRB_any _ c hk (fun j' => firstOf n g j' == firstOf n g (c + kk n g - j % kk n g) &&
    !isolated n g j' && leader n g j') (fun a b h => by
      simp only [sRot_firstOf_congr n g a b h, sRot_isolated_congr n g a b h,
        sRot_leader_congr n g a b h])

theorem sRefl_kind (n : ℕ) (g : ℕ → ℕ) (hn : 0 < n) (hk : 0 < kk n g) (c : ℕ) (hc : c < kk n g)
    (hK : kk n (fun z => g (bw n 0 z)) = kk n g)
    (hσ : ∀ j, pj n (fun z => g (bw n 0 z)) j = bw n 0 (pj n g (c + kk n g - j % kk n g))) (hbr : ∃ j, link n g j = false) :
    kind n (fun z => g (bw n 0 z)) = kind n g := by
  unfold kind robots
  rw [hK]
  have e1 : (List.range (kk n g)).any (isolated n (fun z => g (bw n 0 z))) =
      (List.range (kk n g)).any (isolated n g) := by
    rw [show isolated n (fun z => g (bw n 0 z)) = fun j => isolated n g (c + kk n g - j % kk n g) from
      funext (sRefl_isolated n g hn hk c hc hK hσ)]
    exact sRB_any _ c hk _ (sRot_isolated_congr n g)
  have e2 : (List.range (kk n g)).any (fun j => !leading n (fun z => g (bw n 0 z)) j) =
      (List.range (kk n g)).any (fun j => !leading n g j) := by
    simp only [sRefl_leading n g hn hk c hc hK hσ hbr]
    exact sRB_any _ c hk (fun j => !leading n g j)
      (fun a b h => by simp only [sRot_leading_congr n g a b h])
  have e3 : (List.range (kk n g)).all (fun j => bsize n (fun z => g (bw n 0 z)) j ==
      bsize n (fun z => g (bw n 0 z)) 0) = (List.range (kk n g)).all (fun j => bsize n g j == bsize n g 0) := by
    simp only [sRefl_bsize n g hn hk c hc hK hσ]
    have h0 : bsize n g (c + kk n g - 0 % kk n g) = bsize n g c :=
      sRot_bsize_congr n g _ _ (by rw [Nat.zero_mod, Nat.sub_zero, Nat.add_mod_right])
    rw [h0]
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, List.mem_range, beq_iff_eq]
    rw [sRB_all _ c hk (fun i => bsize n g i = bsize n g c)
      (fun a b h => by rw [sRot_bsize_congr n g a b h])]
    constructor
    · intro h i hi; rw [h i hi, h 0 hk]
    · intro h i hi; rw [h i hi, h c hc]
  rw [e1, e2, e3, sRefl_dmin n g hn hk c hc hK hσ]

theorem sRefl_outward (n : ℕ) (g : ℕ → ℕ) (hn : 0 < n) (hk : 0 < kk n g) (c : ℕ) (hc : c < kk n g)
    (hK : kk n (fun z => g (bw n 0 z)) = kk n g)
    (hσ : ∀ j, pj n (fun z => g (bw n 0 z)) j = bw n 0 (pj n g (c + kk n g - j % kk n g))) (j : ℕ)
    (hb : link n (fun z => g (bw n 0 z)) j ≠ link n (fun z => g (bw n 0 z)) (j + kk n g - 1)) :
    outward n (fun z => g (bw n 0 z)) j = bw n 0 (outward n g (c + kk n g - j % kk n g)) := by
  have : NeZero n := ⟨by omega⟩
  have h1 := Nat.mod_lt j hk
  have h2 := Nat.mod_lt (j + kk n g - 1) hk
  have hA := sRefl_link n g hn hk c hc hK hσ j
  have hB : link n (fun z => g (bw n 0 z)) (j + kk n g - 1) = link n g (c + kk n g - j % kk n g) := by
    rw [sRefl_link n g hn hk c hc hK hσ]
    exact sRot_link_congr n g _ _ (sRB_mod _ _ _ (by (simp (disch := omega) only [Nat.cast_add, Nat.cast_sub, Nat.cast_one, Nat.cast_zero, ZMod.natCast_mod, ZMod.natCast_self]; try ring)))
  rw [hA, hB] at hb
  unfold outward
  rw [hA, hσ]
  cases e1 : link n g (c + kk n g - j % kk n g + kk n g - 1) <;>
    cases e2 : link n g (c + kk n g - j % kk n g) <;> simp only [e1, e2, Bool.false_eq_true, ↓reduceIte] at hb ⊢
  · exact absurd rfl hb
  · exact fb_cast_inj (sRot_fw_lt n _ _) (sRot_bw_lt n _ _)
      (by simp only [sRot_bw_cast, sRot_fw_cast, Nat.cast_zero, Nat.cast_one]; ring)
  · exact fb_cast_inj (sRot_bw_lt n _ _) (sRot_bw_lt n _ _)
      (by simp only [sRot_bw_cast, sRot_fw_cast, Nat.cast_zero, Nat.cast_one]; ring)
  · exact absurd rfl hb

theorem sRefl_inward (n : ℕ) (g : ℕ → ℕ) (hn : 0 < n) (hk : 0 < kk n g) (c : ℕ) (hc : c < kk n g)
    (hK : kk n (fun z => g (bw n 0 z)) = kk n g)
    (hσ : ∀ j, pj n (fun z => g (bw n 0 z)) j = bw n 0 (pj n g (c + kk n g - j % kk n g))) (j : ℕ)
    (hb : link n (fun z => g (bw n 0 z)) j ≠ link n (fun z => g (bw n 0 z)) (j + kk n g - 1)) :
    inward n (fun z => g (bw n 0 z)) j = bw n 0 (inward n g (c + kk n g - j % kk n g)) := by
  have : NeZero n := ⟨by omega⟩
  have h1 := Nat.mod_lt j hk
  have h2 := Nat.mod_lt (j + kk n g - 1) hk
  have hA := sRefl_link n g hn hk c hc hK hσ j
  have hB : link n (fun z => g (bw n 0 z)) (j + kk n g - 1) = link n g (c + kk n g - j % kk n g) := by
    rw [sRefl_link n g hn hk c hc hK hσ]
    exact sRot_link_congr n g _ _ (sRB_mod _ _ _ (by (simp (disch := omega) only [Nat.cast_add, Nat.cast_sub, Nat.cast_one, Nat.cast_zero, ZMod.natCast_mod, ZMod.natCast_self]; try ring)))
  rw [hA, hB] at hb
  unfold inward
  rw [hA, hσ]
  cases e1 : link n g (c + kk n g - j % kk n g + kk n g - 1) <;>
    cases e2 : link n g (c + kk n g - j % kk n g) <;> simp only [e1, e2, Bool.false_eq_true, ↓reduceIte] at hb ⊢
  · exact absurd rfl hb
  · exact fb_cast_inj (sRot_bw_lt n _ _) (sRot_bw_lt n _ _)
      (by simp only [sRot_bw_cast, sRot_fw_cast, Nat.cast_zero, Nat.cast_one]; ring)
  · exact fb_cast_inj (sRot_fw_lt n _ _) (sRot_bw_lt n _ _)
      (by simp only [sRot_bw_cast, sRot_fw_cast, Nat.cast_zero, Nat.cast_one]; ring)
  · exact absurd rfl hb

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams
