module

public import MobilityMatters.Theorems.RingProbabilisticTime

@[expose] public section

/-!
# Randomized SSYNC exploration on rings

The survey variant is anonymous randomized oblivious robots on an unoriented static ring,
with strong multiplicity detection, tower-free starts, an SSYNC scheduler, and terminating
exploration. Since 12 Nov 2026 the variant has no generated model (defect queue item 38,
`UNIMPLEMENTED_VALUES` of `scripts/generate_models.py`: the current graph-robots engine
`Assemble/GraphRobots` has no random source; hub task 298).

| source (statement, page) | Lean name | status |
|---|---|---|
| Devismes, Petit, Tixeuil 2013, Lemma 5, p. 10: count of distinguishable tower configurations | `distinguishable_tower_offsets_card_le_half`, `orbit_count_conflicts_with_required_count` | PROVED (the orbit-counting step only) |
| Devismes, Petit, Tixeuil 2013, Theorem 2, p. 11: three randomized robots do not solve every ring | — | STATED ONLY; the extraction of `n - 2` distinguishable tower configurations from an arbitrary sequential computation is not formalised |
| Devismes, Petit, Tixeuil 2013, four-robot randomized algorithm, §4 | `Theorems.RingProbabilisticTime.trap` | possible gap in the report's proof of Lemma 7, case 4(c), printed p. 21, for `n = 4L+3 ≥ 11`; caveats: only the 2009 report RR-6838 was read (the survey cites the TCS 2013 article), only rule 4(c) of Algorithm 2 is formalised, and the trap scheduler is fair with probability 1, not on every path (`trap_not_pathwise_fair`), while the paper's fairness is a predicate on computations (p. 6) |
| Devismes et al., algorithm repair and expected-time analysis, §§4.2–4.3 | — | STATED ONLY |

The lower-bound proof was attempted by (1) transferring the deterministic perpetual theorem for
three myopic robots, which has a different visibility and goal; (2) applying the divisibility
obstruction, which only handles `3 ∣ n`; and (3) formalising the Devismes configuration-orbit
argument. Attempt (3) proves the bound on distinguishable tower offsets below, but the preceding
computation-to-configuration extraction remains open. The paper's four-node last case is proved
there by enumeration; this formalisation does not replace it with a brute-force search.

The trap theorem concerns rule 4(c) of Algorithm 2 of the report and a sequential scheduler,
which is a special case of SSYNC, fair with probability 1 but not on every path. It points to a
possible gap in the report's proof of Lemma 7 (case 4(c), printed p. 21); it does not refute the
paper's theorem as stated, and does not prove that no four-robot randomized algorithm exists. The bridge to the
generated survey framework is not formalised.

## Survey linkage (artifact audit, hub task 337, 21 Nov 2026)

Classification **(c) result in its own model, partial**. Record
`oblivious-exploration/ring-randomized-ssync/lower_bound/Devismes2013Probabilistic`, generated
declaration `Claims.oblivious_exploration.obligation_lb_Devismes2013Probabilistic_ring_randomized_ssync_0`
(a `QuestionOn` with at most three agents). The lemmas here are bare counting facts on `ZMod n`,
not statements over any robot model. The missing bridge: the variant has no generated model
(the claims file states the rows over an arbitrary `M` with `assumptions_ring_randomized_ssync`;
no `Models/RingRandomizedSsync.lean` exists), and the configuration-extraction step of Lemma 5
is open. The record `result/Devismes2013Probabilistic`
(`obligation_Devismes2013Probabilistic_ring_randomized_ssync_0`, stated on the rings of more than
eight nodes since hub task 298) is the one whose cited proof the trap of
`Theorems.RingProbabilisticTime` flags (possible gap in Lemma 7, case 4(c)). Only the root
`MobilityMatters.lean` imports this module.
-/

namespace MobilityMatters.Variants.ObliviousExploration.RingRandomizedSsync

/-- The canonical distance between a tower and the single robot in a three-robot
configuration, identified with its mirror image. -/
def towerOffsetKey (n : ℕ) (d : ZMod n) : ℕ := min d.val (-d).val

/-- Two offsets describe the same tower configuration up to ring rotation and reflection. -/
def sameTowerOrbit (a b : ZMod n) : Prop := b = a ∨ b = -a

/-- The distance key identifies offsets exactly up to reflection for nonzero ring offsets. -/
theorem towerOffsetKey_eq_iff_sameOrbit {n : ℕ} [NeZero n] {a b : ZMod n}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    towerOffsetKey n a = towerOffsetKey n b ↔ sameTowerOrbit a b := by
  have hna : (-a).val = n - a.val :=
    @ZMod.val_neg_of_ne_zero n (inferInstance : NeZero n) a ⟨ha⟩
  have hnb : (-b).val = n - b.val :=
    @ZMod.val_neg_of_ne_zero n (inferInstance : NeZero n) b ⟨hb⟩
  unfold towerOffsetKey sameTowerOrbit
  constructor
  · intro h
    rw [hna, hnb] at h
    by_cases hA : a.val ≤ n - a.val
    · rw [min_eq_left hA] at h
      by_cases hB : b.val ≤ n - b.val
      · rw [min_eq_left hB] at h
        left
        exact (ZMod.val_injective n h).symm
      · rw [min_eq_right (Nat.le_of_not_ge hB)] at h
        right
        have hltA : a.val < n := ZMod.val_lt a
        have hltB : b.val < n := ZMod.val_lt b
        have hsum : a.val + b.val = n := by omega
        have hvNat : b.val = n - a.val := by omega
        have hv : b.val = (-a).val := by
          rw [hna]
          exact hvNat
        exact ZMod.val_injective n hv
    · rw [min_eq_right (Nat.le_of_not_ge hA)] at h
      by_cases hB : b.val ≤ n - b.val
      · rw [min_eq_left hB] at h
        right
        have hltA : a.val < n := ZMod.val_lt a
        have hltB : b.val < n := ZMod.val_lt b
        rw [← hna] at h
        exact (ZMod.val_injective n h).symm
      · rw [min_eq_right (Nat.le_of_not_ge hB)] at h
        left
        have hltA : a.val < n := ZMod.val_lt a
        have hltB : b.val < n := ZMod.val_lt b
        have hv : a.val = b.val := by omega
        exact (ZMod.val_injective n hv).symm
  · rintro (rfl | h)
    · rfl
    · subst b
      rw [neg_neg]
      exact min_comm _ _

/-- For a tower-free three-robot configuration, the tower-to-single-robot offset is nonzero;
up to rotations and reflections, there are at most `⌊n/2⌋` such offsets. This is the counting
step of Devismes et al., Lemma 5. -/
theorem distinguishable_tower_offsets_card_le_half {n : ℕ} [NeZero n] (hn : 4 < n)
    (D : Finset (ZMod n)) (hzero : ∀ d ∈ D, d ≠ 0)
    (hdist : ∀ a ∈ D, ∀ b ∈ D, a ≠ b → ¬ sameTowerOrbit a b) :
    D.card ≤ n / 2 := by
  have hkey_le : ∀ d : ZMod n, towerOffsetKey n d ≤ n / 2 := by
    intro d
    by_cases hd : d = 0
    · simp [towerOffsetKey, hd]
    · have hneg : (-d).val = n - d.val :=
        @ZMod.val_neg_of_ne_zero n (inferInstance : NeZero n) d ⟨hd⟩
      rw [towerOffsetKey, hneg]
      have hval : d.val < n := ZMod.val_lt d
      omega
  let f : ZMod n → Fin (n / 2) := fun d =>
    ⟨towerOffsetKey n d - 1, by have := hkey_le d; omega⟩
  calc
    D.card ≤ (Finset.univ : Finset (Fin (n / 2))).card := by
      apply Finset.card_le_card_of_injOn f
      · intro d hd
        simp
      · intro a ha b hb hab
        have hkey : towerOffsetKey n a = towerOffsetKey n b := by
          have hval := congrArg Fin.val hab
          have hposA : 0 < towerOffsetKey n a := by
            have hnot : a ≠ 0 := hzero a ha
            have hvalne : a.val ≠ 0 := by
              intro hval
              exact hnot ((ZMod.val_injective n) (by simpa using hval))
            have h1 : 0 < a.val := Nat.pos_of_ne_zero hvalne
            have h2 : 0 < (-a).val := by
              have hlt : a.val < n := ZMod.val_lt a
              have hnval : 0 < n - a.val := by omega
              rw [@ZMod.val_neg_of_ne_zero n (inferInstance : NeZero n) a ⟨hnot⟩]
              exact hnval
            exact lt_min h1 h2
          have hposB : 0 < towerOffsetKey n b := by
            have hnot : b ≠ 0 := hzero b hb
            have hvalne : b.val ≠ 0 := by
              intro hval
              exact hnot ((ZMod.val_injective n) (by simpa using hval))
            have h1 : 0 < b.val := Nat.pos_of_ne_zero hvalne
            have h2 : 0 < (-b).val := by
              have hlt : b.val < n := ZMod.val_lt b
              have hnval : 0 < n - b.val := by omega
              rw [@ZMod.val_neg_of_ne_zero n (inferInstance : NeZero n) b ⟨hnot⟩]
              exact hnval
            exact lt_min h1 h2
          dsimp [f] at hval
          omega
        have horbit := (towerOffsetKey_eq_iff_sameOrbit (hzero a ha) (hzero b hb)).mp hkey
        rcases horbit with hab' | hab'
        · exact hab'.symm
        · by_contra habneq
          exact (hdist a ha b hb habneq) (Or.inr hab')
    _ = n / 2 := by simp

/-- The upper bound used in Lemma 5 conflicts with the `n - 2` distinguishable tower
configurations required by Corollary 1 whenever `n > 4`; the missing premise is precisely
the paper's computation-to-configuration extraction. -/
theorem orbit_count_conflicts_with_required_count {n : ℕ} (hn : 4 < n) :
    n / 2 < n - 2 := by omega

end MobilityMatters.Variants.ObliviousExploration.RingRandomizedSsync
