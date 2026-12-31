module

public import MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAHT1Run
public import MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAHRun

@[expose] public section

/-!
# Algorithm `A_H` on `Q_3`: gathering within `rank + 1 ≤ 10` epochs (13 Nov 2026, session 3)

* `shapeFacts3 : ShapeFacts 3`: the facts about classes 2.1, 3.3 and their entries, read back
  from the checks `chkP2`, `chkP3`, `chkEntry` of `HypercubeAHQ3Facts.lean`.
* `rankQ3_le_nine`, `rankQ3_full`: the rank of a set of at most seven nodes is at most `9`, the
  full cube has rank `15` (by `decide`), so a run from a set of at most seven nodes never fills
  the cube (`card_le_seven`).
* **`gather_Q3`**: under round robin, from a start that is neither a `P₂` nor a `P₃` and does
  not fill `Q_3`, all robots are on one node, for good, from round `(rankQ3 S₀ + 1) k` on, so
  after at most `10` epochs.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAH

variable {k : ℕ}

/-! ## Reading the shapes on masks -/

theorem testBit_flip_iff (S : Finset (W 3)) (x : W 3) (j : Fin 3) :
    (maskOf S).testBit (enc3 x ^^^ 2 ^ j.val) = true ↔ flip x j ∈ S := by
  rw [← enc3_flip, ← mem_iff_testBit_maskOf]

theorem isP2N_of {T : Finset (W 3)} (h : IsP2 T) : isP2N (maskOf T) = true := by
  obtain ⟨x, j, rfl⟩ := h
  unfold isP2N
  rw [← card_eq_cardN, card_P2]
  simp only [beq_self_eq_true, Bool.true_and]
  refine (anyLt_iff _ _).2 ⟨enc3 x, enc3_lt x, ?_⟩
  rw [Bool.and_eq_true]
  refine ⟨(mem_iff_testBit_maskOf _ _).1 (by simp), (anyLt_iff _ _).2 ⟨j, j.isLt, ?_⟩⟩
  rw [testBit_flip_iff]; simp

theorem isP3N_of {T : Finset (W 3)} (h : IsP3 T) : isP3N (maskOf T) = true := by
  obtain ⟨c, i, j, hij, rfl⟩ := h
  unfold isP3N
  rw [← card_eq_cardN, card_P3 c hij]
  simp only [beq_self_eq_true, Bool.true_and]
  refine (anyLt_iff _ _).2 ⟨enc3 c, enc3_lt c, ?_⟩
  rw [Bool.and_eq_true]
  refine ⟨(mem_iff_testBit_maskOf _ _).1 (by simp), (anyLt_iff _ _).2 ⟨i, i.isLt, ?_⟩⟩
  refine (anyLt_iff _ _).2 ⟨j, j.isLt, ?_⟩
  have hij' : (i.val != j.val) = true := by
    simp only [bne_iff_ne, ne_eq]; exact fun e => hij (Fin.ext e)
  rw [hij']
  simp only [Bool.true_and, Bool.and_eq_true]
  exact ⟨(testBit_flip_iff _ _ _).2 (by simp), (testBit_flip_iff _ _ _).2 (by simp)⟩

theorem isP3_of_isP3N {S : Finset (W 3)} (h : isP3N (maskOf S) = true) : IsP3 S := by
  unfold isP3N at h
  rw [Bool.and_eq_true, beq_iff_eq, ← card_eq_cardN] at h
  obtain ⟨h3, h⟩ := h
  obtain ⟨c, hc8, h⟩ := (anyLt_iff _ _).1 h
  rw [Bool.and_eq_true] at h
  obtain ⟨hc, h⟩ := h
  obtain ⟨i, hi3, h⟩ := (anyLt_iff _ _).1 h
  obtain ⟨j, hj3, h⟩ := (anyLt_iff _ _).1 h
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨hij, hi⟩, hj⟩ := h
  have e := enc3_dec3 c hc8
  rw [← e] at hc hi hj
  rw [← mem_iff_testBit_maskOf] at hc
  rw [show i = (⟨i, hi3⟩ : Fin 3).val from rfl, testBit_flip_iff] at hi
  rw [show j = (⟨j, hj3⟩ : Fin 3).val from rfl, testBit_flip_iff] at hj
  have hij' : (⟨i, hi3⟩ : Fin 3) ≠ ⟨j, hj3⟩ := fun e' => hij (Fin.mk.inj_iff.1 e')
  refine ⟨dec3 c, ⟨i, hi3⟩, ⟨j, hj3⟩, hij', ?_⟩
  refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
  · intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  · rw [h3, card_P3 _ hij']

theorem isD2_of {S : Finset (W 3)} (h2 : cardN (maskOf S) = 2) {p : W 3} (hp : p ∈ S)
    (hd : dist2N (maskOf S) (enc3 p) = true) : IsD2 S := by
  obtain ⟨a, ha3, h⟩ := (anyLt_iff _ _).1 hd
  obtain ⟨b, hb3, h⟩ := (anyLt_iff _ _).1 h
  rw [Bool.and_eq_true, bne_iff_ne] at h
  obtain ⟨hab, hw⟩ := h
  rw [show a = (⟨a, ha3⟩ : Fin 3).val from rfl, ← enc3_flip,
    show b = (⟨b, hb3⟩ : Fin 3).val from rfl, testBit_flip_iff] at hw
  have hab' : (⟨a, ha3⟩ : Fin 3) ≠ ⟨b, hb3⟩ := fun e' => hab (Fin.mk.inj_iff.1 e')
  have hD : Dist2 p (flip (flip p ⟨a, ha3⟩) ⟨b, hb3⟩) := ⟨_, _, hab', rfl⟩
  refine ⟨p, _, hD, (Finset.eq_of_subset_of_card_le ?_ ?_).symm⟩
  · intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  · rw [card_eq_cardN, h2, Finset.card_pair hD.ne]

/-! ## The facts of classes 2.1 and 3.3 on `Q_3` -/

theorem entry3 {S S' : Finset (W 3)} {p q : W 3} (hp : p ∈ S) (hq : q ∈ ahNext S p)
    (hS' : S' = insert q S ∨ S' = insert q (S.erase p)) (hne : S' ≠ S) :
    (IsP3 S' → IsD2 S ∧ q ∉ S) ∧ (IsP2 S' → (IsD2 S ∧ q ∉ S) ∨ (IsP3 S ∧ q ∈ S)) := by
  rcases mem_ahNext hq with ⟨_, rfl⟩ | ⟨j, hj, rfl⟩
  · exfalso; apply hne
    rcases hS' with rfl | rfl
    · exact Finset.insert_eq_of_mem hp
    · exact Finset.insert_erase hp
  have hb := (mem_iff_testBit_maskOf S p).1 hp
  have hmv := movesN_of_mem_ahFlips hj
  obtain ⟨keep, hkeep⟩ : ∃ keep,
      maskOf S' = stepN (maskOf S) (enc3 p) (enc3 p ^^^ 2 ^ j.val) keep := by
    rcases hS' with rfl | rfl
    · exact ⟨true, by rw [maskOf_step_keep S p, enc3_flip]⟩
    · exact ⟨false, by rw [maskOf_step_leave hp, enc3_flip]⟩
  have hne' : stepN (maskOf S) (enc3 p) (enc3 p ^^^ 2 ^ j.val) keep ≠ maskOf S :=
    fun e => hne (maskOf_injective (hkeep.trans e))
  obtain ⟨E3, E2⟩ := factEntry (maskOf_lt S) (enc3_lt p) hb j.isLt hmv keep hne'
  rw [← hkeep] at E3 E2
  have hnot : ∀ {b : Bool}, (maskOf S).testBit (enc3 p ^^^ 2 ^ j.val) = b →
      (b = false → flip p j ∉ S) ∧ (b = true → flip p j ∈ S) := by
    intro b hb'
    refine ⟨fun hb0 hm => ?_, fun hb1 => ?_⟩
    · rw [← testBit_flip_iff, hb', hb0] at hm; exact Bool.false_ne_true hm
    · rw [← testBit_flip_iff, hb', hb1]
  refine ⟨fun h3 => ?_, fun h2 => ?_⟩
  · obtain ⟨hc2, hd, hnq⟩ := E3 (isP3N_of h3)
    exact ⟨isD2_of hc2 hp hd, (hnot hnq).1 rfl⟩
  · rcases E2 (isP2N_of h2) with ⟨hc2, hd, hnq⟩ | ⟨h3, hq'⟩
    · exact Or.inl ⟨isD2_of hc2 hp hd, (hnot hnq).1 rfl⟩
    · exact Or.inr ⟨isP3_of_isP3N h3, (hnot hq').2 rfl⟩

theorem P3_next3 {c : W 3} {i j : Fin 3} (hij : i ≠ j) :
    ∀ u ∈ ({c, flip c i, flip c j} : Finset (W 3)), ahNext {c, flip c i, flip c j} u = {c} := by
  intro u hu
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl
  · exact (ahNext_P3 (card_P3 _ hij) hij (by simp) (by simp) (by simp)).1
  · exact (ahNext_P3 (card_P3 _ hij) hij (by simp) (by simp) (by simp)).2
  · rw [Finset.pair_comm]
    exact (ahNext_P3 (card_P3 _ (Ne.symm hij)) (Ne.symm hij) (by simp) (by simp) (by simp)).2

/-- **The facts of classes 2.1 and 3.3 hold on `Q_3`.** -/
theorem shapeFacts3 : ShapeFacts 3 where
  P2 := fun h2 hp hq => ahNext_P2 h2 hp hq
  P3 := fun hij => P3_next3 hij
  entry := fun hp hq hS' hne => entry3 hp hq hS' hne

/-! ## The rank bound -/

theorem factRankNine : ∀ m < 256, cardN m ≤ 7 → rankN m ≤ 9 := by decide +kernel

theorem factRankFull : ∀ m < 256, cardN m = 8 → rankN m = 15 := by decide +kernel

theorem rankQ3_le_nine {S : Finset (W 3)} (h : S.card ≤ 7) : rankQ3 S ≤ 9 :=
  factRankNine _ (maskOf_lt S) (by rw [← card_eq_cardN]; exact h)

theorem rankQ3_full {S : Finset (W 3)} (h : S.card = 8) : rankQ3 S = 15 :=
  factRankFull _ (maskOf_lt S) (by rw [← card_eq_cardN]; exact h)

theorem card_le_eight (S : Finset (W 3)) : S.card ≤ 8 := by
  have := Finset.card_le_univ S
  simpa using this

/-! ## Gathering on `Q_3` -/

/-- **Gathering on `Q_3` within `rankQ3 S₀ + 1 ≤ 10` epochs.** -/
theorem gather_Q3 {σ : Equiv.Perm (Fin k)} {hk : 0 < k} {pos : ℕ → Fin k → W 3}
    (h : IsRun pos (rrAct σ hk)) (h7 : (occ (pos 0)).card ≤ 7)
    (hn2 : ¬ IsP2 (occ (pos 0))) (hn3 : ¬ IsP3 (occ (pos 0))) :
    ∃ x, ∀ t, (rankQ3 (occ (pos 0)) + 1) * k ≤ t → ∀ r, pos t r = x := by
  have h3 : IsRun3 pos (rrAct σ hk) := ⟨h.lands, h.stays⟩
  set R := rankQ3 (occ (pos 0)) with hRdef
  have hR9 : R ≤ 9 := rankQ3_le_nine h7
  have card7 : ∀ t, (occ (pos t)).card ≤ 7 := by
    intro t
    by_contra hc
    have h8 : (occ (pos t)).card = 8 := by have := card_le_eight (occ (pos t)); omega
    have := h3.rank_mono (Nat.zero_le t)
    rw [rankQ3_full h8] at this
    omega
  have claim : ∀ i, (∃ t, t ≤ i * k ∧ (IsP2 (occ (pos t)) ∨ (occ (pos t)).card ≤ 1)) ∨
      rankQ3 (occ (pos (i * k))) + i ≤ R := by
    intro i
    induction i with
    | zero => right; simp [hRdef]
    | succ i ih =>
      have hik : (i + 1) * k = i * k + k := Nat.succ_mul i k
      rcases ih with ⟨t, ht, hh⟩ | hr
      · left; exact ⟨t, by rw [hik]; omega, hh⟩
      · by_cases hc : IsP2 (occ (pos (i * k))) ∨ (occ (pos (i * k))).card ≤ 1
        · left; exact ⟨i * k, by rw [hik]; omega, hc⟩
        · right
          push Not at hc
          have hlt := rank_epoch h3 (s := i * k)
            ⟨fun r => rrAct_cover σ hk (i * k) r,
              fun t t' h1 h2 h3 h4 e => rrAct_window_inj σ hk h1 h2 h3 h4 e⟩
            (by omega) (card7 _) (fun p j e => hc.1 ⟨p, j, e⟩)
          rw [hik]
          omega
  have hRk : R * k + k = (R + 1) * k := (Nat.succ_mul R k).symm
  rcases claim R with ⟨t, ht, hh | hh⟩ | hr
  · obtain ⟨T, hT, x, hx⟩ := gathers_of_P2 shapeFacts3 h hn2 hn3 hh
    exact ⟨x, fun t' ht' => h.gathered_stays hx t' (by omega)⟩
  · exact ⟨_, fun t' ht' => h.gathered_stays (gathered_of_card hk _ hh) t' (by omega)⟩
  · have h0 : rankQ3 (occ (pos (R * k))) = 0 := by omega
    exact ⟨_, fun t' ht' =>
      h.gathered_stays (gathered_of_card hk _ (rankQ3_eq_zero h0)) t' (by omega)⟩

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAH
