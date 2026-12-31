module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpFixedData
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpLiveB1Pairs
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpSafeB2
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpFixedB2

@[expose] public section

/-!
# Fixed-interdistance B1 round with size-two blocks: the post-round alternative

Subtask of hub task 2771 (FlocchiniTeams/SetUpFixedB1Pairs.lean), [Flocchini2013Ring] Lemmas 3.1–3.5,
pp. 10–13, in atomic rounds.

| Source item | Lean | Status |
|---|---|---|
| A far-apart outward step from size-two blocks joins a block or leaves type A with target size ≥ 2 | `fixed_b1_pairs_moves` | PROVED |
| Type B1 with blocks of size 2: links alternate | `b1pm_alt` | PROVED |
| Blocks with ≥ 3 blocks between them on both sides are ≥ 7 indices apart | `b1pm_far` | PROVED |
| Forward outward step (partner behind) | `b1pm_fwd` | PROVED |
| Backward outward step (partner ahead) | `b1pm_bwd` | PROVED |

Proof: all blocks have size 2, so links alternate (`b1pm_alt`, from `b1s_kind`). The other mover's
block is ≥ 3 blocks away on both sides, so its index is ≥ 7 away from `j0` (`b1pm_far`, counting block
starts in `blocksBetween` by parity). The mover's partner and the two robots of the neighbouring
block on the outward side then stay, and nothing lands in the gaps between them. If the outward gap
was `dmin + 1` the mover joins that block (run ≥ 2, size ≥ 3); otherwise it is isolated (type A)
next to a surviving block of size ≥ 2 (`b1pm_fwd`, `b1pm_bwd`, after the B2 template
`fixed_setup_B2`). The hypothesis `hone` is not needed.
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

open MobilityMatters.Assemble.GraphRobots

/-- In a type B1 configuration with `2 ≤ kk n g` and a block of size 2 at index `0`, every block has size 2, so successive links alternate: `link n g (j + 1) = !link n g j` for all `j`. -/
theorem b1pm_alt (n : ℕ) (g : ℕ → ℕ) (hK : 2 ≤ kk n g) (hB : kind n g = .B1)
    (h2 : bsize n g 0 = 2) : ∀ j, link n g (j + 1) = !link n g j := by
  intro j
  have hK0 : 0 < kk n g := by omega
  have hs : bsize n g (j + 1) = 2 := by
    rw [b2_bsize_congr n g (j + 1) ((j + 1) % kk n g) (Nat.mod_mod _ _).symm,
      b1s_kind n g hB _ (Nat.mod_lt _ hK0), h2]
  have hprev : link n g (j + 1 + kk n g - 1) = link n g j :=
    b2_link_congr n g _ _ (by
      rw [show j + 1 + kk n g - 1 = j + kk n g by omega, Nat.add_mod_right])
  unfold bsize at hs
  cases h : link n g (j + 1)
  · have hf := b1q_fwd_zero n g (j + 1) hK0 h
    cases hb : link n g (j + 1 + kk n g - 1)
    · have := b1q_bwd_zero n g (j + 1) hK0 hb; omega
    · rw [hprev] at hb; rw [hb]; rfl
  · have hf := b1q_fwd_pos n g (j + 1) hK0 h
    cases hb : link n g (j + 1 + kk n g - 1)
    · rw [hprev] at hb; rw [hb]; rfl
    · have := b1q_bwd_pos n g (j + 1) hK0 hb; omega

/-- Under alternating links (`halt`) and `2 ≤ kk n g`, the link one step before `j` cyclically, at `j + kk n g - 1`, is the negation of `link n g j`. -/
theorem b1pm_prev (n : ℕ) (g : ℕ → ℕ) (halt : ∀ j, link n g (j + 1) = !link n g j)
    (hK : 2 ≤ kk n g) (j : ℕ) : link n g (j + kk n g - 1) = !link n g j := by
  have h := halt (j + kk n g - 1)
  rw [b2_link_congr n g (j + kk n g - 1 + 1) j (by
    rw [show j + kk n g - 1 + 1 = j + kk n g by omega, Nat.add_mod_right])] at h
  rw [h, Bool.not_not]

/-- Under alternating links (`halt`) and `2 ≤ kk n g`, if `link n g j = true` then `j` is the first robot of its block: `firstOf n g j = j % kk n g` and `lastOf n g j = (j + 1) % kk n g`. -/
theorem b1pm_fo_true (n : ℕ) (g : ℕ → ℕ) (halt : ∀ j, link n g (j + 1) = !link n g j)
    (hK : 2 ≤ kk n g) (j : ℕ) (h : link n g j = true) :
    firstOf n g j = j % kk n g ∧ lastOf n g j = (j + 1) % kk n g := by
  have hb : bwdRun n g j = 0 :=
    b1q_bwd_zero n g j (by omega) (by rw [b1pm_prev n g halt hK, h]; rfl)
  have hf : fwdRun n g j = 1 :=
    b1q_fwd_one n g j hK h (by rw [halt, h]; rfl)
  refine ⟨?_, ?_⟩
  · unfold firstOf; rw [hb, Nat.sub_zero, Nat.add_mod_right]
  · unfold lastOf; rw [hf]

/-- Under alternating links (`halt`) and `2 ≤ kk n g`, if `link n g j = false` then `j` is the last robot of its block: `firstOf n g j = (j + kk n g - 1) % kk n g` and `lastOf n g j = j % kk n g`. -/
theorem b1pm_fo_false (n : ℕ) (g : ℕ → ℕ) (halt : ∀ j, link n g (j + 1) = !link n g j)
    (hK : 2 ≤ kk n g) (j : ℕ) (h : link n g j = false) :
    firstOf n g j = (j + kk n g - 1) % kk n g ∧ lastOf n g j = j % kk n g := by
  have hb1 : link n g (j + kk n g - 1) = true := by rw [b1pm_prev n g halt hK, h]; rfl
  have hb : bwdRun n g j = 1 := by
    apply b1q_bwd_one n g j hK hb1
    have := halt (j + kk n g - 1 - 1)
    rw [show j + kk n g - 1 - 1 + 1 = j + kk n g - 1 by omega, hb1] at this
    cases h' : link n g (j + kk n g - 1 - 1)
    · rfl
    · rw [h'] at this; exact absurd this (by simp)
  have hf : fwdRun n g j = 0 := b1q_fwd_zero n g j (by omega) h
  refine ⟨?_, ?_⟩
  · unfold firstOf; rw [hb]
  · unfold lastOf; rw [hf, Nat.add_zero]

/-- Under alternating links (`halt`), starting from `a` with `link n g a = false`, links have period 2: `link n g (a + t) = decide (t % 2 = 1)` for all `t`. -/
theorem b1pm_par (n : ℕ) (g : ℕ → ℕ) (halt : ∀ j, link n g (j + 1) = !link n g j)
    (a : ℕ) (ha : link n g a = false) : ∀ t, link n g (a + t) = decide (t % 2 = 1) := by
  intro t
  induction t with
  | zero => simpa using ha
  | succ t ih =>
    rw [← Nat.add_assoc, halt, ih]
    by_cases h : t % 2 = 1
    · have h' : ¬ (t + 1) % 2 = 1 := by omega
      simp [h, h']
    · have h' : (t + 1) % 2 = 1 := by omega
      simp [h, h']

/-- Under alternating links (`halt`) and `2 ≤ kk n g`, `firstOf n g m` equals `m % kk n g` exactly when `link n g m` is true: `(firstOf n g m == m % kk n g) = link n g m`. -/
theorem b1pm_start (n : ℕ) (g : ℕ → ℕ) (halt : ∀ j, link n g (j + 1) = !link n g j)
    (hK : 2 ≤ kk n g) (m : ℕ) : (firstOf n g m == m % kk n g) = link n g m := by
  cases h : link n g m
  · rw [(b1pm_fo_false n g halt hK m h).1]
    have e : (m + kk n g - 1) % kk n g = (m % kk n g + (kk n g - 1)) % kk n g := by
      rw [show m + kk n g - 1 = m + (kk n g - 1) by omega, Nat.add_mod,
        Nat.mod_eq_of_lt (show kk n g - 1 < kk n g by omega)]
    rw [e]
    have hr := Nat.mod_lt m (show 0 < kk n g by omega)
    rcases b1q_mod2 (kk n g) (m % kk n g + (kk n g - 1)) (by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rw [h2] <;> simp <;> omega
  · rw [(b1pm_fo_true n g halt hK m h).1]; simp

/-- Under alternating links (`halt`) and `2 ≤ kk n g`, the first robot of any block `j` is linked forward: `link n g (firstOf n g j) = true`. -/
theorem b1pm_first_true (n : ℕ) (g : ℕ → ℕ) (halt : ∀ j, link n g (j + 1) = !link n g j)
    (hK : 2 ≤ kk n g) (j : ℕ) : link n g (firstOf n g j) = true := by
  cases h : link n g j
  · rw [(b1pm_fo_false n g halt hK j h).1, b2_link_congr n g _ _ (Nat.mod_mod _ _),
      b1pm_prev n g halt hK, h]; rfl
  · rw [(b1pm_fo_true n g halt hK j h).1, b2_link_congr n g _ _ (Nat.mod_mod _ _), h]

/-- Under alternating links (`halt`) and `2 ≤ kk n g`, the last robot of any block `j` is not linked forward: `link n g (lastOf n g j) = false`. -/
theorem b1pm_last_false (n : ℕ) (g : ℕ → ℕ) (halt : ∀ j, link n g (j + 1) = !link n g j)
    (hK : 2 ≤ kk n g) (j : ℕ) : link n g (lastOf n g j) = false := by
  cases h : link n g j
  · rw [(b1pm_fo_false n g halt hK j h).2, b2_link_congr n g _ _ (Nat.mod_mod _ _), h]
  · rw [(b1pm_fo_true n g halt hK j h).2, b2_link_congr n g _ _ (Nat.mod_mod _ _), halt, h]; rfl

/-- Under alternating links (`halt`) and `2 ≤ kk n g`, if at least 3 blocks lie strictly between the blocks of `j0` and `j1` forward, then the cyclic distance from `lastOf n g j0` to `firstOf n g j1` is at least 7: `7 ≤ (firstOf n g j1 + kk n g - lastOf n g j0) % kk n g`. -/
theorem b1pm_seven (n : ℕ) (g : ℕ → ℕ) (halt : ∀ j, link n g (j + 1) = !link n g j)
    (hK : 2 ≤ kk n g) (j0 j1 : ℕ) (h : 3 ≤ blocksBetween n g j0 j1) :
    7 ≤ (firstOf n g j1 + kk n g - lastOf n g j0) % kk n g := by
  set K := kk n g with hKdef
  set a := lastOf n g j0 with ha
  set L := (firstOf n g j1 + K - a) % K with hL
  have haK : a < K := by rw [ha]; unfold lastOf; exact Nat.mod_lt _ (by omega)
  have hfK : firstOf n g j1 < K := by unfold firstOf; exact Nat.mod_lt _ (by omega)
  have hpar := b1pm_par n g halt a (b1pm_last_false n g halt hK j0)
  have hpred : ∀ t, (firstOf n g (a + t) == (a + t) % K) = decide (t % 2 = 1) := fun t => by
    rw [b1pm_start n g halt hK, hpar]
  have hL1 : L % 2 = 1 := by
    have e : (a + L) % K = firstOf n g j1 % K := by
      rcases b1q_mod2 K (firstOf n g j1 + K - a) (by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [hL, h2, show a + (firstOf n g j1 + K - a) = firstOf n g j1 + K by omega,
          Nat.add_mod_right]
      · rw [hL, h2, show a + (firstOf n g j1 + K - a - K) = firstOf n g j1 by omega]
    have := hpar L
    rw [b2_link_congr n g _ (firstOf n g j1) e, b1pm_first_true n g halt hK] at this
    simpa using this.symm
  have h6 : 6 ≤ L := by
    by_contra hlt
    have hsub : ((List.range K).filter fun t =>
        decide (0 < t) && decide (t < L) && (firstOf n g (a + t) == (a + t) % K)) ⊆ [1, 3] := by
      intro t ht
      rw [List.mem_filter, hpred] at ht
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
    have hnd := (List.nodup_range (n := K)).filter (fun t =>
        decide (0 < t) && decide (t < L) && (firstOf n g (a + t) == (a + t) % K))
    have hle := (hnd.subperm hsub).length_le
    have : blocksBetween n g j0 j1 ≤ 2 := by
      unfold blocksBetween; exact hle
    omega
  omega

/-- If `j0` and `j1` are distinct indices below `kk n g` with at least 3 blocks between their blocks in each direction, then neither index is within cyclic forward distance 6 of the other: for all `d ≤ 6`, `(j0 + d) % kk n g ≠ j1` and `(j1 + d) % kk n g ≠ j0`. -/
theorem b1pm_far (n : ℕ) (g : ℕ → ℕ) (halt : ∀ j, link n g (j + 1) = !link n g j)
    (j0 j1 : ℕ) (hj0 : j0 < kk n g) (hj1 : j1 < kk n g)
    (hf : firstOf n g j1 ≠ firstOf n g j0)
    (h1 : 3 ≤ blocksBetween n g j0 j1) (h2 : 3 ≤ blocksBetween n g j1 j0) :
    ∀ d ≤ 6, (j0 + d) % kk n g ≠ j1 ∧ (j1 + d) % kk n g ≠ j0 := by
  have hK : 2 ≤ kk n g := by
    by_contra h
    apply hf
    have e : kk n g = 1 := by omega
    unfold firstOf; rw [e, Nat.mod_one, Nat.mod_one]
  have s1 := b1pm_seven n g halt hK j0 j1 h1
  have s2 := b1pm_seven n g halt hK j1 j0 h2
  set K := kk n g with hKdef
  have hK8 : 8 ≤ K := by
    have := Nat.mod_lt (firstOf n g j1 + K - lastOf n g j0) (show 0 < K by omega); omega
  have hj0m : j0 % K = j0 := Nat.mod_eq_of_lt hj0
  have hj1m : j1 % K = j1 := Nat.mod_eq_of_lt hj1
  have hm1 : ∀ j, j < K → ((j + K - 1) % K = j + K - 1 ∧ j = 0) ∨ ((j + K - 1) % K = j - 1 ∧ 1 ≤ j) := by
    intro j hj
    rcases b1q_mod2 K (j + K - 1) (by omega) with ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inl ⟨b, by omega⟩
    · exact Or.inr ⟨by rw [b]; omega, by omega⟩
  have hp1 : ∀ j, j < K → ((j + 1) % K = j + 1 ∧ j + 1 < K) ∨ ((j + 1) % K = 0 ∧ j + 1 = K) := by
    intro j hj
    rcases b1q_mod2 K (j + 1) (by omega) with ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inl ⟨b, a⟩
    · exact Or.inr ⟨by rw [b]; omega, by omega⟩
  have hsub : ∀ x y, x < K → y < K → ((x + K - y) % K = x + K - y ∧ x < y) ∨
      ((x + K - y) % K = x - y ∧ y ≤ x) := by
    intro x y hx hy
    rcases b1q_mod2 K (x + K - y) (by omega) with ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inl ⟨b, by omega⟩
    · exact Or.inr ⟨by rw [b]; omega, by omega⟩
  have hfK : ∀ j, firstOf n g j < K := fun j => by unfold firstOf; exact Nat.mod_lt _ (by omega)
  have hlK : ∀ j, lastOf n g j < K := fun j => by unfold lastOf; exact Nat.mod_lt _ (by omega)
  have hfl : ∀ j, j < K → (firstOf n g j = j ∧ ((lastOf n g j = j + 1 ∧ j + 1 < K) ∨
      (lastOf n g j = 0 ∧ j + 1 = K))) ∨
      (lastOf n g j = j ∧ ((firstOf n g j = j + K - 1 ∧ j = 0) ∨
        (firstOf n g j = j - 1 ∧ 1 ≤ j))) := by
    intro j hj
    cases h : link n g j
    · obtain ⟨e1, e2⟩ := b1pm_fo_false n g halt hK j h
      right
      refine ⟨by rw [e2]; exact Nat.mod_eq_of_lt hj, ?_⟩
      rw [e1]; exact hm1 j hj
    · obtain ⟨e1, e2⟩ := b1pm_fo_true n g halt hK j h
      left
      refine ⟨by rw [e1]; exact Nat.mod_eq_of_lt hj, ?_⟩
      rw [e2]; exact hp1 j hj
  have A := hsub _ _ (hfK j1) (hlK j0)
  have B := hsub _ _ (hfK j0) (hlK j1)
  have F0 := hfl j0 hj0
  have F1 := hfl j1 hj1
  intro d hd
  have D0 := b1q_mod2 K (j0 + d) (by omega)
  have D1 := b1q_mod2 K (j1 + d) (by omega)
  constructor <;> omega

/-- `j1` is at cyclic index distance at least `7` from `j0`, both ways. -/
def b1pmFar (K j0 j1 : ℕ) : Prop := ∀ d ≤ 6, (j0 + d) % K ≠ j1 ∧ (j1 + d) % K ≠ j0

/-- Pure index arithmetic: if `j1` is at cyclic distance at least 7 from `j0` in a ring of size `K` (`b1pmFar K j0 j1`, with `j0, j1 < K`), then no `x` with `v ≤ 4` equal to `j0 + v` or `x + 1 = j0 + K + v` can satisfy `j1 % K = x % K`. -/
theorem b1pm_far_aux (K j0 j1 x v : ℕ) (_hK : 7 < K) (h0 : j0 < K) (h1 : j1 < K)
    (hfar : b1pmFar K j0 j1) (hv : v ≤ 4)
    (hx : x = j0 + v ∨ x + 1 = j0 + K + v) (h : j1 % K = x % K) : False := by
  rw [Nat.mod_eq_of_lt h1] at h
  rcases hx with rfl | hx
  · exact (hfar v (by omega)).1 h.symm
  · rcases v with _ | v
    · apply (hfar 1 (by omega)).2
      rw [h, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show x + 1 = j0 + K by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt h0]
    · apply (hfar v (by omega)).1
      rw [h, show x = j0 + v + K by omega, Nat.add_mod_right]

/-- Pure index arithmetic: in a ring of size `K ≥ 3` with `j0 < K`, none of `j0 + 1`, `j0 + 2`, or the predecessor of `j0` cyclically (`x + 1 = j0 + K`) is congruent to `j0` modulo `K`. -/
theorem b1pm_self_aux (K j0 x : ℕ) (hK : 3 ≤ K) (h0 : j0 < K)
    (hx : x = j0 + 1 ∨ x = j0 + 2 ∨ x + 1 = j0 + K) (h : j0 % K = x % K) : False := by
  rw [Nat.mod_eq_of_lt h0] at h
  rcases Nat.lt_or_ge x K with hl | hl
  · rw [Nat.mod_eq_of_lt hl] at h; omega
  · rw [Nat.mod_eq_sub_mod hl, Nat.mod_eq_of_lt (by omega)] at h; omega

theorem b1pm_fwd (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (_hc : Nat.Coprime n k)
    (c c' : Fin k → ZMod n) (hr : FixedSetupRound n k c c')
    (halt : ∀ j, link n (cfgOf c) (j + 1) = !link n (cfgOf c) j)
    (j0 : ℕ) (hj0 : j0 < kk n (cfgOf c)) (i0 : Fin k)
    (hi0 : (c i0).val = pj n (cfgOf c) j0)
    (hl : link n (cfgOf c) j0 = false)
    (hmv : (c' i0).val = fw n (pj n (cfgOf c) j0) 1)
    (hrest : ∀ i, i ≠ i0 → c' i = c i ∨
      ∃ j1 < kk n (cfgOf c), (c i).val = pj n (cfgOf c) j1 ∧
        (c' i).val = outward n (cfgOf c) j1 ∧
        ∀ d ≤ 6, (j0 + d) % kk n (cfgOf c) ≠ j1 ∧ (j1 + d) % kk n (cfgOf c) ≠ j0) :
    (∃ i, 2 < fixedBlockSize c' i) ∨
      (kind n (cfgOf c') = .A ∧ 2 ≤ fixedATargetSize n (cfgOf c')) := by
  have hn : 0 < n := by omega
  have : NeZero n := ⟨by omega⟩
  have hkk : kk n (cfgOf c) = k := kk_cfgOf n k hn c hr.free
  have hkk' : kk n (cfgOf c') = k := kk_cfgOf n k hn c' hr.freeNext
  have hK0 : 0 < kk n (cfgOf c) := by omega
  have hk2 : 2 ≤ kk n (cfgOf c) := by omega
  have hk2' : 2 ≤ kk n (cfgOf c') := by omega
  have hinj := injective_of_free c hr.free
  have hpos : ∀ i, 0 < cfgOf c (c i).val := fun i => by
    unfold cfgOf ringCount; rw [ZMod.natCast_zmod_val]; exact Finset.card_pos.mpr ⟨i, by simp⟩
  have hpos' : ∀ i, 0 < cfgOf c' (c' i).val := fun i => by
    unfold cfgOf ringCount; rw [ZMod.natCast_zmod_val]; exact Finset.card_pos.mpr ⟨i, by simp⟩
  have hval : ∀ x, x < n → 0 < cfgOf c x → ∃ i, (c i).val = x := fun x hx h => by
    obtain ⟨i, hi⟩ := b2m_exists_robot n k c x h
    exact ⟨i, by rw [hi, ZMod.val_natCast, Nat.mod_eq_of_lt hx]⟩
  have hval' : ∀ x, x < n → 0 < cfgOf c' x → ∃ i, (c' i).val = x := fun x hx h => by
    obtain ⟨i, hi⟩ := b2m_exists_robot n k c' x h
    exact ⟨i, by rw [hi, ZMod.val_natCast, Nat.mod_eq_of_lt hx]⟩
  have hd := hr.sameDistance
  have hdpos := b2_dmin_pos n (cfgOf c) hn hk2
  have hfar : ∀ j1 x v, j1 < kk n (cfgOf c) → b1pmFar (kk n (cfgOf c)) j0 j1 → v ≤ 4 →
      (x = j0 + v ∨ x + 1 = j0 + kk n (cfgOf c) + v) →
      j1 % kk n (cfgOf c) = x % kk n (cfgOf c) → False :=
    fun j1 x v h1 hf hv hx h => b1pm_far_aux _ j0 j1 x v (by omega) hj0 h1 hf hv hx h
  have hself : ∀ x, (x = j0 + 1 ∨ x = j0 + 2 ∨ x + 1 = j0 + kk n (cfgOf c)) →
      j0 % kk n (cfgOf c) = x % kk n (cfgOf c) → False :=
    fun x hx h => b1pm_self_aux _ j0 x (by omega) hj0 hx h
  -- the links around robot `j0`
  have hlp : link n (cfgOf c) (j0 + kk n (cfgOf c) - 1) = true := by
    have h := halt (j0 + kk n (cfgOf c) - 1)
    rw [b2_link_congr n (cfgOf c) _ j0 (by
      rw [show j0 + kk n (cfgOf c) - 1 + 1 = j0 + kk n (cfgOf c) by omega, Nat.add_mod_right]),
      hl] at h
    cases h' : link n (cfgOf c) (j0 + kk n (cfgOf c) - 1)
    · rw [h'] at h; exact absurd h (by decide)
    · rfl
  have hl1 : link n (cfgOf c) (j0 + 1) = true := by rw [halt, hl]; rfl
  have hgp : gap n (cfgOf c) (j0 + kk n (cfgOf c) - 1) = dmin n (cfgOf c) := by
    simpa [link] using hlp
  have hg1 : gap n (cfgOf c) (j0 + 1) = dmin n (cfgOf c) := by simpa [link] using hl1
  have hGne : gap n (cfgOf c) j0 ≠ dmin n (cfgOf c) := by simpa [link] using hl
  have hGge := dmin_le_gap n (cfgOf c) hK0 j0
  have hx0 := pj_occupied n (cfgOf c) hK0 j0
  have hxP := pj_occupied n (cfgOf c) hK0 (j0 + kk n (cfgOf c) - 1)
  have hx1 := pj_occupied n (cfgOf c) hK0 (j0 + 1)
  have hx2 := pj_occupied n (cfgOf c) hK0 (j0 + 1 + 1)
  have hpx : fw n (pj n (cfgOf c) (j0 + kk n (cfgOf c) - 1)) (dmin n (cfgOf c)) =
      pj n (cfgOf c) j0 := by
    rw [← hgp, b2_fw_gap n (cfgOf c) hK0]
    exact fxb2_pj_congr n (cfgOf c) _ _ (by
      rw [show j0 + kk n (cfgOf c) - 1 + 1 = j0 + kk n (cfgOf c) by omega, Nat.add_mod_right])
  have hy1 : fw n (pj n (cfgOf c) j0) (gap n (cfgOf c) j0) = pj n (cfgOf c) (j0 + 1) :=
    b2_fw_gap n (cfgOf c) hK0 j0
  have hy2 : fw n (pj n (cfgOf c) (j0 + 1)) (dmin n (cfgOf c)) = pj n (cfgOf c) (j0 + 1 + 1) := by
    rw [← hg1]; exact b2_fw_gap n (cfgOf c) hK0 (j0 + 1)
  -- what can occupy a node after the round
  have hland : ∀ y < n, 0 < cfgOf c' y →
      (∃ i, i ≠ i0 ∧ (c i).val = y ∧ c' i = c i) ∨ y = (c' i0).val ∨
      ∃ j1 < kk n (cfgOf c), b1pmFar (kk n (cfgOf c)) j0 j1 ∧
        ((y : ZMod n) = (pj n (cfgOf c) j1 : ZMod n) + 1 ∨
          (y : ZMod n) = (pj n (cfgOf c) j1 : ZMod n) - 1) := by
    intro y hy hgy
    obtain ⟨i, hi⟩ := hval' y hy hgy
    by_cases hii : i = i0
    · right; left; rw [← hi, hii]
    · rcases hrest i hii with hm | ⟨j1, hj1, -, he, hf⟩
      · left; exact ⟨i, hii, by rw [← hm]; exact hi, hm⟩
      · right; right
        refine ⟨j1, hj1, hf, ?_⟩
        have hyc : (y : ZMod n) = (((c' i).val : ℕ) : ZMod n) := by rw [hi]
        rw [hyc, he]
        unfold outward
        split_ifs
        · right; rw [cast_bw n _ _ hn, Nat.cast_one]
        · left; rw [cast_fw, Nat.cast_one]
  have hnode1 : ∀ j u x, 0 < u → u < gap n (cfgOf c) j → x < n → 0 < cfgOf c x →
      ((fw n (pj n (cfgOf c) j) u : ℕ) : ZMod n) = (x : ZMod n) + 1 →
      u = 1 ∧ x = pj n (cfgOf c) j := by
    intro j u x hu0 hug hx hgx he
    have hxj := pj_occupied n (cfgOf c) hK0 j
    rw [cast_fw] at he
    rcases Nat.lt_or_ge 1 u with hu1 | hu1
    · exfalso
      have e : x = fw n (pj n (cfgOf c) j) (u - 1) := fxb2_node n hn _ _ _ hx (by
        push_cast [Nat.cast_sub (show 1 ≤ u by omega)]; linear_combination -he)
      have := between_empty n (cfgOf c) j (u - 1) (by omega) (by omega)
      rw [← e] at this; omega
    · have hu : u = 1 := by omega
      subst hu
      exact ⟨rfl, eq_of_cast_eq hx hxj.1 (by push_cast at he; linear_combination -he)⟩
  have hnode2 : ∀ j u x, 0 < u → u < gap n (cfgOf c) j → x < n → 0 < cfgOf c x →
      ((fw n (pj n (cfgOf c) j) u : ℕ) : ZMod n) = (x : ZMod n) - 1 →
      u + 1 = gap n (cfgOf c) j ∧ x = pj n (cfgOf c) (j + 1) := by
    intro j u x hu0 hug hx hgx he
    rw [cast_fw] at he
    have e : x = fw n (pj n (cfgOf c) j) (u + 1) := fxb2_node n hn _ _ _ hx (by
      push_cast; linear_combination -he)
    rcases Nat.lt_or_ge (u + 1) (gap n (cfgOf c) j) with hu1 | hu1
    · exfalso
      have := between_empty n (cfgOf c) j (u + 1) (by omega) hu1
      rw [← e] at this; omega
    · have hu : u + 1 = gap n (cfgOf c) j := by omega
      exact ⟨hu, by rw [e, hu, b2_fw_gap n (cfgOf c) hK0 j]⟩
  -- the inside of a gap after the round
  have hint : ∀ j u, 0 < u → u < gap n (cfgOf c) j →
      0 < cfgOf c' (fw n (pj n (cfgOf c) j) u) →
      (u = 1 ∧ j0 % kk n (cfgOf c) = j % kk n (cfgOf c)) ∨
      ∃ j1 < kk n (cfgOf c), b1pmFar (kk n (cfgOf c)) j0 j1 ∧
        (j1 % kk n (cfgOf c) = j % kk n (cfgOf c) ∨
          j1 % kk n (cfgOf c) = (j + 1) % kk n (cfgOf c)) := by
    intro j u hu0 hug hgy
    have hlt : fw n (pj n (cfgOf c) j) u < n := Nat.mod_lt _ hn
    rcases hland _ hlt hgy with ⟨i, -, hi, -⟩ | hz | ⟨j1, hj1, hf, hc'⟩
    · have h1 := hpos i; rw [hi, between_empty n (cfgOf c) j u hu0 hug] at h1; omega
    · left
      obtain ⟨h1, h2⟩ := hnode1 j u _ hu0 hug hx0.1 hx0.2
        (by rw [hz, hmv, cast_fw, Nat.cast_one])
      exact ⟨h1, b2_pj_inj n (cfgOf c) hK0 _ _ h2⟩
    · right
      have hxj1 := pj_occupied n (cfgOf c) hK0 j1
      refine ⟨j1, hj1, hf, ?_⟩
      rcases hc' with he | he
      · exact Or.inl (b2_pj_inj n (cfgOf c) hK0 _ _ (hnode1 j u _ hu0 hug hxj1.1 hxj1.2 he).2)
      · exact Or.inr (b2_pj_inj n (cfgOf c) hK0 _ _ (hnode2 j u _ hu0 hug hxj1.1 hxj1.2 he).2)
  have hE1 : ∀ u, 0 < u → u < dmin n (cfgOf c) →
      cfgOf c' (fw n (pj n (cfgOf c) (j0 + kk n (cfgOf c) - 1)) u) = 0 := by
    intro u hu0 hu
    by_contra hne
    rcases hint _ u hu0 (by omega) (Nat.pos_of_ne_zero hne) with ⟨-, h⟩ | ⟨j1, hj1, hf, h | h⟩
    · exact hself _ (Or.inr (Or.inr (by omega))) h
    · exact hfar j1 _ 0 hj1 hf (by omega) (Or.inr (by omega)) h
    · exact hfar j1 _ 1 hj1 hf (by omega) (Or.inr (by omega)) h
  have hE2 : ∀ u, 1 < u → u < gap n (cfgOf c) j0 →
      cfgOf c' (fw n (pj n (cfgOf c) j0) u) = 0 := by
    intro u hu1 hu
    by_contra hne
    rcases hint _ u (by omega) hu (Nat.pos_of_ne_zero hne) with ⟨h, -⟩ | ⟨j1, hj1, hf, h | h⟩
    · omega
    · exact hfar j1 _ 0 hj1 hf (by omega) (Or.inl (by omega)) h
    · exact hfar j1 _ 1 hj1 hf (by omega) (Or.inl (by omega)) h
  have hE3 : ∀ u, 0 < u → u < dmin n (cfgOf c) →
      cfgOf c' (fw n (pj n (cfgOf c) (j0 + 1)) u) = 0 := by
    intro u hu0 hu
    by_contra hne
    rcases hint _ u hu0 (by omega) (Nat.pos_of_ne_zero hne) with ⟨-, h⟩ | ⟨j1, hj1, hf, h | h⟩
    · exact hself _ (Or.inl rfl) h
    · exact hfar j1 _ 1 hj1 hf (by omega) (Or.inl (by omega)) h
    · exact hfar j1 _ 2 hj1 hf (by omega) (Or.inl (by omega)) h
  -- robots that stay
  have hO : ∀ j, (j0 % kk n (cfgOf c) = j % kk n (cfgOf c) → False) →
      (∀ j1 < kk n (cfgOf c), b1pmFar (kk n (cfgOf c)) j0 j1 →
        j1 % kk n (cfgOf c) = j % kk n (cfgOf c) → False) →
      0 < cfgOf c' (pj n (cfgOf c) j) := by
    intro j hj hj'
    have hxj := pj_occupied n (cfgOf c) hK0 j
    obtain ⟨i, hi⟩ := hval _ hxj.1 hxj.2
    have hii : i ≠ i0 := by
      rintro rfl
      exact hj (b2_pj_inj n (cfgOf c) hK0 _ _ (hi0.symm.trans hi))
    rcases hrest i hii with hm | ⟨j1, hj1, he, -, hf⟩
    · have h1 := hpos' i; rw [hm, hi] at h1; exact h1
    · exact (hj' j1 hj1 hf (b2_pj_inj n (cfgOf c) hK0 _ _ (he.symm.trans hi))).elim
  have hOP : 0 < cfgOf c' (pj n (cfgOf c) (j0 + kk n (cfgOf c) - 1)) :=
    hO _ (hself _ (Or.inr (Or.inr (by omega))))
      (fun j1 hj1 hf h => hfar j1 _ 0 hj1 hf (by omega) (Or.inr (by omega)) h)
  have hO1 : 0 < cfgOf c' (pj n (cfgOf c) (j0 + 1)) :=
    hO _ (hself _ (Or.inl rfl))
      (fun j1 hj1 hf h => hfar j1 _ 1 hj1 hf (by omega) (Or.inl (by omega)) h)
  have hO2 : 0 < cfgOf c' (pj n (cfgOf c) (j0 + 1 + 1)) :=
    hO _ (hself _ (Or.inr (Or.inl rfl)))
      (fun j1 hj1 hf h => hfar j1 _ 2 hj1 hf (by omega) (Or.inl (by omega)) h)
  -- the node of `i0` empties
  have hz_ne : fw n (pj n (cfgOf c) j0) 1 ≠ pj n (cfgOf c) j0 := by
    unfold fw
    rcases Nat.lt_or_ge (pj n (cfgOf c) j0 + 1) n with h | h
    · rw [Nat.mod_eq_of_lt h]; omega
    · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]; omega
  have hE0 : cfgOf c' (pj n (cfgOf c) j0) = 0 := by
    by_contra hne
    rcases hland _ hx0.1 (Nat.pos_of_ne_zero hne) with ⟨i, hii, hi, -⟩ | hz | ⟨j1, hj1, hf, he | he⟩
    · exact hii (hinj (ZMod.val_injective n (hi.trans hi0.symm)))
    · exact hz_ne (hmv.symm.trans hz.symm)
    · -- `pj j0 = pj j1 + 1`: then `j0 = j1 + 1`
      have hxj1 := pj_occupied n (cfgOf c) hK0 j1
      have e : pj n (cfgOf c) j0 = fw n (pj n (cfgOf c) j1) 1 :=
        fxb2_node n hn _ _ _ hx0.1 (by rw [he]; push_cast; ring)
      have hg1' := gap_pos n (cfgOf c) hk2 j1
      have hgj1 : gap n (cfgOf c) j1 = 1 := by
        by_contra hne'
        have := between_empty n (cfgOf c) j1 1 (by omega) (by omega)
        rw [← e] at this; omega
      have e2 : pj n (cfgOf c) j0 = pj n (cfgOf c) (j1 + 1) := by
        have h3 := b2_fw_gap n (cfgOf c) hK0 j1
        rw [hgj1] at h3; rw [e, h3]
      have hm := b2_pj_inj n (cfgOf c) hK0 _ _ e2
      rw [Nat.mod_eq_of_lt hj0] at hm
      exact (hf 1 (by omega)).2 hm.symm
    · -- `pj j1 = pj j0 + 1`, inside gap `j0`
      have hxj1 := pj_occupied n (cfgOf c) hK0 j1
      have e : pj n (cfgOf c) j1 = fw n (pj n (cfgOf c) j0) 1 :=
        fxb2_node n hn _ _ _ hxj1.1 (by push_cast; linear_combination -he)
      have := between_empty n (cfgOf c) j0 1 (by omega) (by omega)
      rw [← e] at this; omega
  -- the new configuration around `i0`
  have hzn : (c' i0).val < n := ZMod.val_lt _
  have hzocc := hpos' i0
  have hzz : ∀ t, fw n (c' i0).val t = fw n (pj n (cfgOf c) j0) (1 + t) := fun t => by
    rw [hmv, fxb2_fw_fw]
  obtain ⟨hgz, hpz⟩ := fxb2_succ n (cfgOf c') hk2' (c' i0).val (gap n (cfgOf c) j0 - 1) hzn
    hzocc (by omega) (fun t ht0 ht => by rw [hzz]; exact hE2 _ (by omega) (by omega))
    (by rw [hzz, show 1 + (gap n (cfgOf c) j0 - 1) = gap n (cfgOf c) j0 by omega, hy1]
        exact hO1)
  obtain ⟨hg1', -⟩ := fxb2_succ n (cfgOf c') hk2' (pj n (cfgOf c) (j0 + 1)) (dmin n (cfgOf c))
    hx1.1 hO1 hdpos hE3 (by rw [hy2]; exact hO2)
  have hm'lt := (fxb2_pj_idx n (cfgOf c') _ hzn hzocc).2
  have hy'p := (fxb2_pj_idx n (cfgOf c') _ hx1.1 hO1).1
  have hmy : ((occ n (cfgOf c')).idxOf (c' i0).val + 1) % kk n (cfgOf c') =
      ((occ n (cfgOf c')).idxOf (pj n (cfgOf c) (j0 + 1))) % kk n (cfgOf c') :=
    b2_pj_inj n (cfgOf c') (by omega) _ _ (by
      rw [hpz, hzz, show 1 + (gap n (cfgOf c) j0 - 1) = gap n (cfgOf c) j0 by omega, hy'p, hy1])
  have hlk1 : link n (cfgOf c') ((occ n (cfgOf c')).idxOf (pj n (cfgOf c) (j0 + 1))) = true := by
    simp [link, hg1', hd]
  have hlk1' : link n (cfgOf c') ((occ n (cfgOf c')).idxOf (c' i0).val + 1) = true := by
    rw [b2_link_congr n (cfgOf c') _ _ hmy]; exact hlk1
  rcases Nat.lt_or_ge (dmin n (cfgOf c) + 1) (gap n (cfgOf c) j0) with hG | hG
  · -- `i0` is isolated: type A with a target of size at least `2`
    right
    have hfwd : dmin n (cfgOf c') <
        gap n (cfgOf c') ((occ n (cfgOf c')).idxOf (c' i0).val) := by
      rw [hgz, hd]; omega
    have hbwd : dmin n (cfgOf c') <
        gap n (cfgOf c') ((occ n (cfgOf c')).idxOf (c' i0).val + kk n (cfgOf c') - 1) := by
      rw [hd]
      apply fxb2_gap_gt_bwd n (cfgOf c') hk2' _ _ hzn hzocc
      intro t ht0 htd w hw hwe
      have hzc : (((c' i0).val : ℕ) : ZMod n) = (pj n (cfgOf c) j0 : ZMod n) + 1 := by
        rw [hmv, cast_fw, Nat.cast_one]
      have hxc : (pj n (cfgOf c) j0 : ZMod n) =
          (pj n (cfgOf c) (j0 + kk n (cfgOf c) - 1) : ZMod n) + (dmin n (cfgOf c) : ZMod n) := by
        rw [← hpx, cast_fw]
      rcases Nat.lt_or_ge 1 t with ht1 | ht1
      · have hw' : w = fw n (pj n (cfgOf c) (j0 + kk n (cfgOf c) - 1))
            (dmin n (cfgOf c) + 1 - t) :=
          fxb2_node n hn _ _ _ hw (by
            rw [hwe, hzc, hxc]
            push_cast [Nat.cast_sub (show t ≤ dmin n (cfgOf c) + 1 by omega)]; ring)
        rw [hw']
        exact hE1 _ (by omega) (by omega)
      · have hwx : w = pj n (cfgOf c) j0 := eq_of_cast_eq hw hx0.1 (by
          rw [hwe, hzc, show t = 1 by omega]; push_cast; ring)
        rw [hwx]; exact hE0
    have hiso' := fxb2_iso n (cfgOf c') _ (fxb2_link_false n (cfgOf c') _ hfwd)
      (fxb2_link_false n (cfgOf c') _ hbwd)
    refine ⟨fxb2_kind_A n (cfgOf c') _ hm'lt hiso', ?_⟩
    have hb2 : 2 ≤ bsize n (cfgOf c') ((occ n (cfgOf c')).idxOf (c' i0).val + 1) := by
      have hr1 : 1 ≤ fwdRun n (cfgOf c') ((occ n (cfgOf c')).idxOf (c' i0).val + 1) := by
        rw [b2_fwdRun_eq]
        apply fxb2_tw_ge _ _ _ (by omega)
        intro t ht
        have h0 : t = 0 := by omega
        subst h0
        simpa using hlk1'
      unfold bsize; omega
    have ht := fxb2_target_fwd n (cfgOf c') _ hm'lt hiso' (fxb2_not_iso n (cfgOf c') _ hb2)
    omega
  · -- `i0` joins the block `{j0 + 1, j0 + 2}`
    left
    refine ⟨i0, ?_⟩
    have hgd : gap n (cfgOf c) j0 - 1 = dmin n (cfgOf c) := by omega
    have hrun : 2 ≤ fwdRun n (cfgOf c') ((occ n (cfgOf c')).idxOf (c' i0).val) := by
      rw [b2_fwdRun_eq]
      apply fxb2_tw_ge _ _ _ (by omega)
      intro t ht
      rcases (show t = 0 ∨ t = 1 by omega) with h0 | h0
      · subst h0
        simp [link, hgz, hd, hgd]
      · subst h0
        exact hlk1'
    show 2 < bsize n (cfgOf c') ((occ n (cfgOf c')).idxOf (c' i0).val)
    unfold bsize; omega

theorem b1pm_far_ne (K j0 j1 x e : ℕ) (hK : 13 ≤ K) (hj0 : j0 < K) (hj1 : j1 < K)
    (hfar : ∀ d ≤ 6, (j0 + d) % K ≠ j1 ∧ (j1 + d) % K ≠ j0)
    (hx : x % K = (j0 + K - 6 + e) % K) (he : e ≤ 12) (h : j1 % K = x % K) : False := by
  have hj1' : j1 % K = j1 := Nat.mod_eq_of_lt hj1
  rw [hx] at h
  rcases Nat.lt_or_ge e 6 with h6 | h6
  · apply (hfar (6 - e) (by omega)).2
    rw [Nat.add_mod, h, ← Nat.add_mod, show j0 + K - 6 + e + (6 - e) = j0 + K by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hj0]
  · apply (hfar (e - 6) (by omega)).1
    rw [← hj1', h, show j0 + K - 6 + e = j0 + (e - 6) + K by omega, Nat.add_mod_right]

theorem b1pm_mk (K j0 x e : ℕ) (h : x + K = j0 + K - 6 + e ∨ x = j0 + K - 6 + e) :
    x % K = (j0 + K - 6 + e) % K := by
  rcases h with h | h
  · rw [← h, Nat.add_mod_right]
  · rw [h]

theorem b1pm_idx_ne (K j0 x y e e' : ℕ) (hK : 13 ≤ K) (hx : x % K = (j0 + K - 6 + e) % K)
    (hy : y % K = (j0 + K - 6 + e') % K) (he : e ≤ 12) (he' : e' ≤ 12) (hne : e ≠ e')
    (h : x % K = y % K) : False := by
  rw [hx, hy] at h
  have h' : (j0 + K - 6) + e ≡ (j0 + K - 6) + e' [MOD K] := h
  have := Nat.ModEq.add_left_cancel' _ h'
  unfold Nat.ModEq at this
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  exact hne this

theorem b1pm_bwd (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (_hc : Nat.Coprime n k)
    (c c' : Fin k → ZMod n) (hr : FixedSetupRound n k c c')
    (halt : ∀ j, link n (cfgOf c) (j + 1) = !link n (cfgOf c) j)
    (j0 : ℕ) (hj0 : j0 < kk n (cfgOf c)) (i0 : Fin k)
    (hi0 : (c i0).val = pj n (cfgOf c) j0)
    (hl : link n (cfgOf c) j0 = true)
    (hmv : (c' i0).val = bw n (pj n (cfgOf c) j0) 1)
    (hrest : ∀ i, i ≠ i0 → c' i = c i ∨
      ∃ j1 < kk n (cfgOf c), (c i).val = pj n (cfgOf c) j1 ∧
        (c' i).val = outward n (cfgOf c) j1 ∧
        ∀ d ≤ 6, (j0 + d) % kk n (cfgOf c) ≠ j1 ∧ (j1 + d) % kk n (cfgOf c) ≠ j0) :
    (∃ i, 2 < fixedBlockSize c' i) ∨
      (kind n (cfgOf c') = .A ∧ 2 ≤ fixedATargetSize n (cfgOf c')) := by
  have hn : 0 < n := by omega
  have : NeZero n := ⟨by omega⟩
  have hkk : kk n (cfgOf c) = k := kk_cfgOf n k hn c hr.free
  have hkk' : kk n (cfgOf c') = k := kk_cfgOf n k hn c' hr.freeNext
  have hK0 : 0 < kk n (cfgOf c) := by omega
  have hK13 : 13 ≤ kk n (cfgOf c) := by omega
  have hk2 : 2 ≤ kk n (cfgOf c) := by omega
  have hk2' : 2 ≤ kk n (cfgOf c') := by omega
  have hinj := injective_of_free c hr.free
  have hpos : ∀ i, 0 < cfgOf c (c i).val := fun i => by
    unfold cfgOf ringCount; rw [ZMod.natCast_zmod_val]; exact Finset.card_pos.mpr ⟨i, by simp⟩
  have hpos' : ∀ i, 0 < cfgOf c' (c' i).val := fun i => by
    unfold cfgOf ringCount; rw [ZMod.natCast_zmod_val]; exact Finset.card_pos.mpr ⟨i, by simp⟩
  have hval : ∀ x, x < n → 0 < cfgOf c x → ∃ i, (c i).val = x := fun x hx h => by
    obtain ⟨i, hi⟩ := b2m_exists_robot n k c x h
    exact ⟨i, by rw [hi, ZMod.val_natCast, Nat.mod_eq_of_lt hx]⟩
  have hval' : ∀ x, x < n → 0 < cfgOf c' x → ∃ i, (c' i).val = x := fun x hx h => by
    obtain ⟨i, hi⟩ := b2m_exists_robot n k c' x h
    exact ⟨i, by rw [hi, ZMod.val_natCast, Nat.mod_eq_of_lt hx]⟩
  have hd := hr.sameDistance
  have hdpos := b2_dmin_pos n (cfgOf c) hn hk2
  obtain ⟨hxn1, hxn2⟩ := pj_occupied n (cfgOf c) hK0 j0
  -- the links around `j0`
  have hlP : link n (cfgOf c) (j0 + kk n (cfgOf c) - 1) = false := by
    have h1 := halt (j0 + kk n (cfgOf c) - 1)
    rw [b2_link_congr n (cfgOf c) (j0 + kk n (cfgOf c) - 1 + 1) j0 (by
      rw [show j0 + kk n (cfgOf c) - 1 + 1 = j0 + kk n (cfgOf c) by omega, Nat.add_mod_right]),
      hl] at h1
    cases h : link n (cfgOf c) (j0 + kk n (cfgOf c) - 1)
    · rfl
    · rw [h] at h1; simp at h1
  have hlQ : link n (cfgOf c) (j0 + kk n (cfgOf c) - 2) = true := by
    have h1 := halt (j0 + kk n (cfgOf c) - 2)
    rw [show j0 + kk n (cfgOf c) - 2 + 1 = j0 + kk n (cfgOf c) - 1 by omega, hlP] at h1
    cases h : link n (cfgOf c) (j0 + kk n (cfgOf c) - 2)
    · rw [h] at h1; simp at h1
    · rfl
  have hgj0 : gap n (cfgOf c) j0 = dmin n (cfgOf c) := by simpa [link] using hl
  have hgQ : gap n (cfgOf c) (j0 + kk n (cfgOf c) - 2) = dmin n (cfgOf c) := by
    simpa [link] using hlQ
  have hGne : gap n (cfgOf c) (j0 + kk n (cfgOf c) - 1) ≠ dmin n (cfgOf c) := by
    simpa [link] using hlP
  have hGge := dmin_le_gap n (cfgOf c) hK0 (j0 + kk n (cfgOf c) - 1)
  have hpx : fw n (pj n (cfgOf c) (j0 + kk n (cfgOf c) - 1))
      (gap n (cfgOf c) (j0 + kk n (cfgOf c) - 1)) = pj n (cfgOf c) j0 := by
    rw [b2_fw_gap n (cfgOf c) hK0]
    exact fxb2_pj_congr n (cfgOf c) _ _ (by
      rw [show j0 + kk n (cfgOf c) - 1 + 1 = j0 + kk n (cfgOf c) by omega, Nat.add_mod_right])
  have hxc : (pj n (cfgOf c) j0 : ZMod n) =
      (pj n (cfgOf c) (j0 + kk n (cfgOf c) - 1) : ZMod n) +
        (gap n (cfgOf c) (j0 + kk n (cfgOf c) - 1) : ZMod n) := by
    rw [← hpx, cast_fw]
  have hpn := pj_occupied n (cfgOf c) hK0 (j0 + kk n (cfgOf c) - 1)
  have hzn : (c' i0).val < n := ZMod.val_lt _
  have hzocc := hpos' i0
  have hzc : (((c' i0).val : ℕ) : ZMod n) = (pj n (cfgOf c) j0 : ZMod n) - 1 := by
    rw [hmv, cast_bw n _ _ hn, Nat.cast_one]
  have hzfw : (c' i0).val = fw n (pj n (cfgOf c) (j0 + kk n (cfgOf c) - 1))
      (gap n (cfgOf c) (j0 + kk n (cfgOf c) - 1) - 1) :=
    fxb2_node n hn _ _ _ hzn (by
      rw [hzc, hxc]
      push_cast [Nat.cast_sub (show 1 ≤ gap n (cfgOf c) (j0 + kk n (cfgOf c) - 1) by omega)]
      ring)
  -- what can occupy a node after the round
  have hland : ∀ y < n, 0 < cfgOf c' y → y = (c' i0).val ∨
      (∃ i, (c i).val = y ∧ c' i = c i ∧ i ≠ i0) ∨
      ∃ j1 < kk n (cfgOf c),
        (∀ d ≤ 6, (j0 + d) % kk n (cfgOf c) ≠ j1 ∧ (j1 + d) % kk n (cfgOf c) ≠ j0) ∧
        ((y : ZMod n) = (pj n (cfgOf c) j1 : ZMod n) + 1 ∨
          (y : ZMod n) = (pj n (cfgOf c) j1 : ZMod n) - 1) := by
    intro y hy hgy
    obtain ⟨i, hi⟩ := hval' y hy hgy
    by_cases hii : i = i0
    · left; rw [← hi, hii]
    rcases hrest i hii with hm | ⟨j1, hj1, -, hout, hfar⟩
    · exact Or.inr (Or.inl ⟨i, by rw [← hm]; exact hi, hm, hii⟩)
    · refine Or.inr (Or.inr ⟨j1, hj1, hfar, ?_⟩)
      have hyc : (y : ZMod n) = (((c' i).val : ℕ) : ZMod n) := by rw [hi]
      rw [hyc, hout]
      unfold outward
      split_ifs
      · right; rw [cast_bw n _ _ hn, Nat.cast_one]
      · left; rw [cast_fw, Nat.cast_one]
  -- the inside of the gaps near `j0` stays empty
  have hgapE : ∀ j e, j % kk n (cfgOf c) = (j0 + kk n (cfgOf c) - 6 + e) % kk n (cfgOf c) → (e = 4 ∨ e = 5 ∨ e = 6) →
      ∀ u, 0 < u → u < gap n (cfgOf c) j → (u + 1 = gap n (cfgOf c) j → e ≠ 5) →
      cfgOf c' (fw n (pj n (cfgOf c) j) u) = 0 := by
    intro j e hje he u hu0 hug h2
    by_contra hne'
    have hlt : fw n (pj n (cfgOf c) j) u < n := Nat.mod_lt _ hn
    have hem := between_empty n (cfgOf c) j u hu0 hug
    have hxj := pj_occupied n (cfgOf c) hK0 j
    rcases hland _ hlt (Nat.pos_of_ne_zero hne') with hz | ⟨i, hi, -, -⟩ | ⟨j1, hj1, hfar, hc'⟩
    · have e1 : pj n (cfgOf c) j0 = fw n (pj n (cfgOf c) j) (u + 1) :=
        fxb2_node n hn _ _ _ hxn1 (by
          have := congrArg (fun y : ℕ => (y : ZMod n)) hz
          simp only [cast_fw] at this
          rw [hzc] at this
          push_cast; linear_combination -this)
      rcases Nat.lt_or_ge (u + 1) (gap n (cfgOf c) j) with h1 | h1
      · have := between_empty n (cfgOf c) j (u + 1) (by omega) h1
        rw [← e1] at this; omega
      · have hu : u + 1 = gap n (cfgOf c) j := by omega
        rw [hu, b2_fw_gap n (cfgOf c) hK0 j] at e1
        have hm := b2_pj_inj n (cfgOf c) hK0 _ _ e1
        have he5 := h2 hu
        exact b1pm_idx_ne _ j0 j0 (j + 1) 6 (e + 1) hK13 (b1pm_mk _ _ _ _ (by omega))
          (fxb2_succ_mod _ _ _ hje) (by omega) (by omega) (by omega) hm
    · have := hpos i; rw [hi] at this; omega
    · have hxj' := pj_occupied n (cfgOf c) hK0 j1
      rcases hc' with he' | he'
      · rw [cast_fw] at he'
        rcases Nat.lt_or_ge 1 u with hu1 | hu1
        · have e1 : pj n (cfgOf c) j1 = fw n (pj n (cfgOf c) j) (u - 1) :=
            fxb2_node n hn _ _ _ hxj'.1 (by
              push_cast [Nat.cast_sub (show 1 ≤ u by omega)]; linear_combination -he')
          have := between_empty n (cfgOf c) j (u - 1) (by omega) (by omega)
          rw [← e1] at this; omega
        · have hu : u = 1 := by omega
          subst hu
          have e1 : pj n (cfgOf c) j1 = pj n (cfgOf c) j :=
            eq_of_cast_eq hxj'.1 hxj.1 (by push_cast at he'; linear_combination -he')
          have hm := b2_pj_inj n (cfgOf c) hK0 _ _ e1
          exact b1pm_far_ne _ j0 j1 j e hK13 hj0 hj1 hfar hje (by omega) hm
      · rw [cast_fw] at he'
        have e1 : pj n (cfgOf c) j1 = fw n (pj n (cfgOf c) j) (u + 1) :=
          fxb2_node n hn _ _ _ hxj'.1 (by push_cast; linear_combination -he')
        rcases Nat.lt_or_ge (u + 1) (gap n (cfgOf c) j) with hu1 | hu1
        · have := between_empty n (cfgOf c) j (u + 1) (by omega) hu1
          rw [← e1] at this; omega
        · have hu : u + 1 = gap n (cfgOf c) j := by omega
          rw [hu, b2_fw_gap n (cfgOf c) hK0 j] at e1
          have hm := b2_pj_inj n (cfgOf c) hK0 _ _ e1
          exact b1pm_far_ne _ j0 j1 (j + 1) (e + 1) hK13 hj0 hj1 hfar (fxb2_succ_mod _ _ _ hje)
            (by omega) hm
  -- robots near `j0` (other than `i0`) stay
  have hocc : ∀ j e, j % kk n (cfgOf c) = (j0 + kk n (cfgOf c) - 6 + e) % kk n (cfgOf c) → e ≠ 6 → e ≤ 12 →
      0 < cfgOf c' (pj n (cfgOf c) j) := by
    intro j e hje he6 he12
    obtain ⟨i, hi⟩ := hval _ (pj_occupied n (cfgOf c) hK0 j).1 (pj_occupied n (cfgOf c) hK0 j).2
    have hii : i ≠ i0 := by
      intro h
      rw [h] at hi
      have hm := b2_pj_inj n (cfgOf c) hK0 _ _ (hi.symm.trans hi0)
      exact b1pm_idx_ne _ j0 j j0 e 6 hK13 hje (b1pm_mk _ _ _ _ (by omega)) he12 (by omega) he6 hm
    rcases hrest i hii with hm | ⟨j1, hj1, hx1, -, hfar⟩
    · have h1 := hpos' i; rw [hm, hi] at h1; exact h1
    · have hm := b2_pj_inj n (cfgOf c) hK0 _ _ (hx1.symm.trans hi)
      exact (b1pm_far_ne _ j0 j1 j e hK13 hj0 hj1 hfar hje he12 hm).elim
  -- the node `i0` left stays empty
  have hx0 : cfgOf c' (pj n (cfgOf c) j0) = 0 := by
    by_contra hne'
    rcases hland _ hxn1 (Nat.pos_of_ne_zero hne') with hz | ⟨i, hi, -, hii⟩ |
      ⟨j1, hj1, hfar, hc'⟩
    · rw [hzfw] at hz
      have := between_empty n (cfgOf c) (j0 + kk n (cfgOf c) - 1)
        (gap n (cfgOf c) (j0 + kk n (cfgOf c) - 1) - 1) (by omega) (by omega)
      rw [← hz] at this; omega
    · exact hii (hinj (ZMod.val_injective n (hi.trans hi0.symm)))
    · have hpj' := pj_occupied n (cfgOf c) hK0 j1
      rcases hc' with he | he
      · have e : pj n (cfgOf c) j1 = (c' i0).val :=
          eq_of_cast_eq hpj'.1 hzn (by rw [hzc]; linear_combination -he)
        rw [hzfw] at e
        have := between_empty n (cfgOf c) (j0 + kk n (cfgOf c) - 1)
          (gap n (cfgOf c) (j0 + kk n (cfgOf c) - 1) - 1) (by omega) (by omega)
        rw [← e] at this; omega
      · have e : pj n (cfgOf c) j1 = fw n (pj n (cfgOf c) j0) 1 :=
          fxb2_node n hn _ _ _ hpj'.1 (by push_cast; linear_combination -he)
        rcases Nat.lt_or_ge 1 (dmin n (cfgOf c)) with hd1 | hd1
        · have := between_empty n (cfgOf c) j0 1 (by omega) (by omega)
          rw [← e] at this; omega
        · have e2 : pj n (cfgOf c) j1 = pj n (cfgOf c) (j0 + 1) := by
            rw [e, ← b2_fw_gap n (cfgOf c) hK0 j0, hgj0, show dmin n (cfgOf c) = 1 by omega]
          have hm := b2_pj_inj n (cfgOf c) hK0 _ _ e2
          exact b1pm_far_ne _ j0 j1 (j0 + 1) 7 hK13 hj0 hj1 hfar (b1pm_mk _ _ _ _ (by omega))
            (by omega) hm
  -- the link between `j0 - 2` and `j0 - 1` survives
  have hQ := pj_occupied n (cfgOf c) hK0 (j0 + kk n (cfgOf c) - 2)
  have hQocc := hocc (j0 + kk n (cfgOf c) - 2) 4 (b1pm_mk _ _ _ _ (by omega)) (by omega) (by omega)
  have hPocc := hocc (j0 + kk n (cfgOf c) - 1) 5 (b1pm_mk _ _ _ _ (by omega)) (by omega) (by omega)
  have hQP : fw n (pj n (cfgOf c) (j0 + kk n (cfgOf c) - 2)) (dmin n (cfgOf c)) =
      pj n (cfgOf c) (j0 + kk n (cfgOf c) - 1) := by
    rw [← hgQ, b2_fw_gap n (cfgOf c) hK0,
      show j0 + kk n (cfgOf c) - 2 + 1 = j0 + kk n (cfgOf c) - 1 by omega]
  obtain ⟨hgq', hpq'⟩ := fxb2_succ n (cfgOf c') hk2' _ (dmin n (cfgOf c)) hQ.1 hQocc hdpos
    (fun t ht0 ht => hgapE (j0 + kk n (cfgOf c) - 2) 4 (b1pm_mk _ _ _ _ (by omega)) (by omega) t ht0 (by omega) (fun _ => by norm_num))
    (by rw [hQP]; exact hPocc)
  rw [hQP] at hpq'
  have hP'p := (fxb2_pj_idx n (cfgOf c') _ hpn.1 hPocc).1
  have hmq : ((occ n (cfgOf c')).idxOf (pj n (cfgOf c) (j0 + kk n (cfgOf c) - 2)) + 1) %
      kk n (cfgOf c') =
      (occ n (cfgOf c')).idxOf (pj n (cfgOf c) (j0 + kk n (cfgOf c) - 1)) % kk n (cfgOf c') :=
    b2_pj_inj n (cfgOf c') (by omega) _ _ (hpq'.trans hP'p.symm)
  have hpq := fxb2_pred_mod _ _ _ (by omega) hmq.symm
  -- the robot before `i0` in `c'`
  have hint : ∀ u, 0 < u → u < gap n (cfgOf c) (j0 + kk n (cfgOf c) - 1) - 1 →
      cfgOf c' (fw n (pj n (cfgOf c) (j0 + kk n (cfgOf c) - 1)) u) = 0 :=
    fun u hu0 hu => hgapE (j0 + kk n (cfgOf c) - 1) 5 (b1pm_mk _ _ _ _ (by omega)) (by omega) u hu0 (by omega)
      (fun h => absurd h (by omega))
  obtain ⟨hgp', hpp'⟩ := fxb2_succ n (cfgOf c') hk2' _
    (gap n (cfgOf c) (j0 + kk n (cfgOf c) - 1) - 1) hpn.1 hPocc (by omega) hint
    (by rw [← hzfw]; exact hzocc)
  rw [← hzfw] at hpp'
  have hz'lt := (fxb2_pj_idx n (cfgOf c') _ hzn hzocc).2
  have hz'p := (fxb2_pj_idx n (cfgOf c') _ hzn hzocc).1
  have hmz : ((occ n (cfgOf c')).idxOf (c' i0).val) % kk n (cfgOf c') =
      ((occ n (cfgOf c')).idxOf (pj n (cfgOf c) (j0 + kk n (cfgOf c) - 1)) + 1) %
        kk n (cfgOf c') :=
    b2_pj_inj n (cfgOf c') (by omega) _ _ (hz'p.trans hpp'.symm)
  have hpred := fxb2_pred_mod _ _ _ (by omega) hmz
  rcases Nat.lt_or_ge (dmin n (cfgOf c) + 1) (gap n (cfgOf c) (j0 + kk n (cfgOf c) - 1))
    with hG | hG
  · -- `i0` is isolated: type A with a target of size at least 2
    right
    have hbwd : dmin n (cfgOf c') <
        gap n (cfgOf c') ((occ n (cfgOf c')).idxOf (c' i0).val + kk n (cfgOf c') - 1) := by
      rw [hd]
      apply fxb2_gap_gt_bwd n (cfgOf c') hk2' _ _ hzn hzocc
      intro t ht0 htd w hw hwe
      have hw' : w = fw n (pj n (cfgOf c) (j0 + kk n (cfgOf c) - 1))
          (gap n (cfgOf c) (j0 + kk n (cfgOf c) - 1) - 1 - t) :=
        fxb2_node n hn _ _ _ hw (by
          rw [hwe, hzc, hxc]
          push_cast [Nat.cast_sub (show t ≤ gap n (cfgOf c) (j0 + kk n (cfgOf c) - 1) - 1 by omega),
            Nat.cast_sub (show 1 ≤ gap n (cfgOf c) (j0 + kk n (cfgOf c) - 1) by omega)]
          ring)
      rw [hw']
      exact hint _ (by omega) (by omega)
    have hfwd : dmin n (cfgOf c') <
        gap n (cfgOf c') ((occ n (cfgOf c')).idxOf (c' i0).val) := by
      rw [hd]
      apply fxb2_gap_gt n (cfgOf c') hk2' _ _ hzn hzocc
      intro t ht0 htd
      have hwc : ((fw n (c' i0).val t : ℕ) : ZMod n) =
          (pj n (cfgOf c) j0 : ZMod n) + ((t - 1 : ℕ) : ZMod n) := by
        rw [cast_fw, hzc]; push_cast [Nat.cast_sub (show 1 ≤ t by omega)]; ring
      rcases Nat.lt_or_ge 1 t with ht1 | ht1
      · rw [fxb2_node n hn (fw n (c' i0).val t) _ _ (Nat.mod_lt _ hn) hwc]
        exact hgapE j0 6 (b1pm_mk _ _ _ _ (by omega)) (by omega) (t - 1) (by omega) (by omega)
          (fun _ => by norm_num)
      · have hwx : fw n (c' i0).val t = pj n (cfgOf c) j0 :=
          eq_of_cast_eq (Nat.mod_lt _ hn) hxn1 (by rw [hwc, show t - 1 = 0 by omega]; simp)
        rw [hwx]; exact hx0
    have hiso' := fxb2_iso n (cfgOf c') _ (fxb2_link_false n (cfgOf c') _ hfwd)
      (fxb2_link_false n (cfgOf c') _ hbwd)
    refine ⟨fxb2_kind_A n (cfgOf c') _ hz'lt hiso', ?_⟩
    have hb1 : 1 ≤ bwdRun n (cfgOf c')
        ((occ n (cfgOf c')).idxOf (pj n (cfgOf c) (j0 + kk n (cfgOf c) - 1))) := by
      rw [b2_bwdRun_eq]
      apply fxb2_tw_ge _ _ _ (by omega)
      intro t ht
      have ht0 : t = 0 := by omega
      subst ht0
      show link n (cfgOf c') ((occ n (cfgOf c')).idxOf
        (pj n (cfgOf c) (j0 + kk n (cfgOf c) - 1)) + kk n (cfgOf c') - 1 - 0) = true
      rw [Nat.sub_zero, b2_link_congr n (cfgOf c') _ _ hpq]
      simp [link, hgq', hd]
    have hb2 : 2 ≤ bsize n (cfgOf c')
        ((occ n (cfgOf c')).idxOf (pj n (cfgOf c) (j0 + kk n (cfgOf c) - 1))) := by
      unfold bsize; omega
    have hbs : bsize n (cfgOf c')
          ((occ n (cfgOf c')).idxOf (c' i0).val + kk n (cfgOf c') - 1) =
        bsize n (cfgOf c')
          ((occ n (cfgOf c')).idxOf (pj n (cfgOf c) (j0 + kk n (cfgOf c) - 1))) :=
      b2_bsize_congr n (cfgOf c') _ _ hpred
    have ht := fxb2_target_bwd n (cfgOf c') _ hz'lt hiso'
      (fxb2_not_iso n (cfgOf c') _ (by rw [hbs]; exact hb2))
    rw [hbs] at ht
    omega
  · -- `i0` joins the block of `j0 - 1`
    left
    refine ⟨i0, ?_⟩
    have hgd : gap n (cfgOf c) (j0 + kk n (cfgOf c) - 1) = dmin n (cfgOf c) + 1 := by omega
    have hh : ((occ n (cfgOf c')).idxOf (c' i0).val + kk n (cfgOf c') - 1) % kk n (cfgOf c') =
        ((occ n (cfgOf c')).idxOf (pj n (cfgOf c) (j0 + kk n (cfgOf c) - 2)) + 1) %
          kk n (cfgOf c') := hpred.trans hmq.symm
    have h2 := fxb2_pred_mod _ _ _ (by omega) hh
    rw [show (occ n (cfgOf c')).idxOf (c' i0).val + kk n (cfgOf c') - 1 + kk n (cfgOf c') - 1 =
      (occ n (cfgOf c')).idxOf (c' i0).val + kk n (cfgOf c') - 1 - 1 + kk n (cfgOf c') by omega,
      Nat.add_mod_right] at h2
    have hrun : 2 ≤ bwdRun n (cfgOf c') ((occ n (cfgOf c')).idxOf (c' i0).val) := by
      rw [b2_bwdRun_eq]
      apply fxb2_tw_ge _ _ _ (by omega)
      intro t ht
      show link n (cfgOf c')
        ((occ n (cfgOf c')).idxOf (c' i0).val + kk n (cfgOf c') - 1 - t) = true
      rcases Nat.lt_or_ge t 1 with h0 | h0
      · rw [show t = 0 by omega, Nat.sub_zero, b2_link_congr n (cfgOf c') _ _ hpred]
        simp [link, hgp', hd, hgd]
      · rw [show t = 1 by omega, b2_link_congr n (cfgOf c') _ _ h2]
        simp [link, hgq', hd]
    show 2 < bsize n (cfgOf c') ((occ n (cfgOf c')).idxOf (c' i0).val)
    unfold bsize; omega

/-- Type B1, every block of size 2. Robot `i0` (robot `j0`) steps `outward`; at most one other robot
moves, also outward from its block, and that block is at least three blocks away on each side. The
interdistance is unchanged. Then a mover joins a block (size above 2), or the result is of type A
with an isolated robot next to a block of size at least 2. -/
theorem fixed_b1_pairs_moves (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (c c' : Fin k → ZMod n) (hr : FixedSetupRound n k c c') (hB : kind n (cfgOf c) = .B1)
    (h2 : bsize n (cfgOf c) 0 = 2)
    (j0 : ℕ) (hj0 : j0 < kk n (cfgOf c)) (i0 : Fin k)
    (hi0 : (c i0).val = pj n (cfgOf c) j0)
    (hmv : (c' i0).val = outward n (cfgOf c) j0)
    (hrest : ∀ i, i ≠ i0 → c' i = c i ∨
      ∃ j1 < kk n (cfgOf c), (c i).val = pj n (cfgOf c) j1 ∧
        (c' i).val = outward n (cfgOf c) j1 ∧
        firstOf n (cfgOf c) j1 ≠ firstOf n (cfgOf c) j0 ∧
        3 ≤ blocksBetween n (cfgOf c) j0 j1 ∧ 3 ≤ blocksBetween n (cfgOf c) j1 j0)
    (hone : ∀ i i', i ≠ i0 → i' ≠ i0 → c' i ≠ c i → c' i' ≠ c i' → i = i') :
    (∃ i, 2 < fixedBlockSize c' i) ∨
      (kind n (cfgOf c') = .A ∧ 2 ≤ fixedATargetSize n (cfgOf c')) := by
  clear hone
  have hkk : kk n (cfgOf c) = k := kk_cfgOf n k (by omega) c hr.free
  have halt := b1pm_alt n (cfgOf c) (by omega) hB h2
  have hrest' : ∀ i, i ≠ i0 → c' i = c i ∨
      ∃ j1 < kk n (cfgOf c), (c i).val = pj n (cfgOf c) j1 ∧
        (c' i).val = outward n (cfgOf c) j1 ∧
        ∀ d ≤ 6, (j0 + d) % kk n (cfgOf c) ≠ j1 ∧ (j1 + d) % kk n (cfgOf c) ≠ j0 := by
    intro i hi
    rcases hrest i hi with h | ⟨j1, hj1, hx, hy, hf, hb1, hb2⟩
    · exact Or.inl h
    · exact Or.inr ⟨j1, hj1, hx, hy, b1pm_far n (cfgOf c) halt j0 j1 hj0 hj1 hf hb1 hb2⟩
  unfold outward at hmv
  cases hl : link n (cfgOf c) j0
  · rw [hl] at hmv
    exact b1pm_fwd n k hk hkn hc c c' hr halt j0 hj0 i0 hi0 hl (by simpa using hmv) hrest'
  · rw [hl] at hmv
    exact b1pm_bwd n k hk hkn hc c c' hr halt j0 hj0 i0 hi0 hl (by simpa using hmv) hrest'

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams
