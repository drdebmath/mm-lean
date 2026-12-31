module

public import MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAHFrames

@[expose] public section

/-!
# Algorithm `A_H` on `Q_d`, `d ≥ 3`: the phase `b ≤ 3` gathers within ten epochs (session 4)

`rankD S` is the rank of `Q_3` of `S`, read in any frame (`rankD_eq`, by `rank_frame`).  By
the transport, the facts of Task T1 on `Q_3` hold on `Q_d` for sets with `b ≤ 3` and at most
seven nodes:

* `step_d`: a move keeps `b ≤ 3` and at most seven nodes, and leaves the set unchanged or lowers
  `rankD`;
* `mover_lands_d`, `exists_mover_d`, `rankD_zero`;
* **`gather_T1_d`**: under round robin, from a start with `b ≤ 3`, at most seven nodes, neither a
  `P₂` nor a `P₃`, all robots are on one node, for good, from round `(rankD S₀ + 1) k` on
  (`rankD S₀ ≤ 9`).
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAH

variable {d k : ℕ}

/-- The rank of a set with `b ≤ 3`, in a chosen frame. -/
noncomputable def rankD (hd : 3 ≤ d) (S : Finset (W d)) : ℕ :=
  if h : (free S).card ≤ 3 ∧ S.Nonempty then
    rankQ3 (Classical.choose (Classical.choose_spec (exists_frame3 hd h.1 h.2)))
  else 0

theorem rankD_eq (hd : 3 ≤ d) {S : Finset (W d)} {h : Auto d} {T : Finset (W 3)}
    (hST : S = T.image (phi hd h)) (hne : S.Nonempty) : rankD hd S = rankQ3 T := by
  have hb : (free S).card ≤ 3 := hST ▸ card_free_image_phi hd h T
  unfold rankD
  split_ifs with hh
  · exact rank_frame hd ((Classical.choose_spec (Classical.choose_spec
      (exists_frame3 hd hh.1 hh.2))).symm.trans hST)
  · exact absurd ⟨hb, hne⟩ hh

theorem card_image_phi (hd : 3 ≤ d) (h : Auto d) (T : Finset (W 3)) :
    (T.image (phi hd h)).card = T.card :=
  Finset.card_image_of_injective _ (phi_injective hd h)

/-- The set after the move, in the frame of the move. -/
theorem step_frame (hd : 3 ≤ d) {S S' : Finset (W d)} {p q : W d} {h : Auto d}
    {T : Finset (W 3)} {y z : W 3} (hST : S = T.image (phi hd h)) (hpy : p = phi hd h y)
    (hqz : q = phi hd h z) (hS' : S' = insert q S ∨ S' = insert q (S.erase p)) :
    ∃ T', (T' = insert z T ∨ T' = insert z (T.erase y)) ∧ S' = T'.image (phi hd h) := by
  rcases hS' with rfl | rfl
  · exact ⟨insert z T, Or.inl rfl, by rw [Finset.image_insert, ← hST, hqz]⟩
  · refine ⟨insert z (T.erase y), Or.inr rfl, ?_⟩
    rw [Finset.image_insert, Finset.image_erase (phi_injective hd h), ← hST, hqz, hpy]

/-- **One move in the phase `b ≤ 3`.** -/
theorem step_d (hd : 3 ≤ d) {S S' : Finset (W d)} {p q : W d} (hb : (free S).card ≤ 3)
    (h7 : S.card ≤ 7) (hp : p ∈ S) (hq : q ∈ ahNext S p)
    (hS' : S' = insert q S ∨ S' = insert q (S.erase p)) :
    (free S').card ≤ 3 ∧ S'.card ≤ 7 ∧ (S' = S ∨ rankD hd S' < rankD hd S) := by
  by_cases h1 : S.card ≤ 1
  · rw [ahNext_gathered h1, Finset.mem_singleton] at hq
    subst hq
    have : S' = S := by
      rcases hS' with rfl | rfl
      · exact Finset.insert_eq_of_mem hp
      · exact Finset.insert_erase hp
    subst this
    exact ⟨hb, h7, Or.inl rfl⟩
  obtain ⟨h, T, y, z, hST, hpy, hqz, hz⟩ := ahNext_frame hd h1 hb (by omega) hp hq
  have hy : y ∈ T := (mem_image_phi_iff hd h).1 (by rw [← hpy, ← hST]; exact hp)
  obtain ⟨T', hT', hS'T'⟩ := step_frame hd hST hpy hqz hS'
  have hrs := rank_step hy hz
  have hT'r : T' = T ∨ rankQ3 T' < rankQ3 T := by
    rcases hT' with rfl | rfl
    · exact hrs.1
    · exact hrs.2
  have hTc : T.card = S.card := by rw [hST, card_image_phi]
  have hT9 : rankQ3 T ≤ 9 := rankQ3_le_nine (by omega)
  have hne : S.Nonempty := ⟨p, hp⟩
  have hne' : S'.Nonempty := ⟨q, by rcases hS' with rfl | rfl <;> simp⟩
  refine ⟨hS'T' ▸ card_free_image_phi hd h T', ?_, ?_⟩
  · rw [hS'T', card_image_phi]
    by_contra hc
    have h8 : T'.card = 8 := by have := card_le_eight T'; omega
    rw [rankQ3_full h8] at hT'r
    rcases hT'r with e | e
    · rw [e] at h8; omega
    · omega
  · rcases hT'r with e | e
    · left; rw [hS'T', e, ← hST]
    · right; rw [rankD_eq hd hS'T' hne', rankD_eq hd hST hne]; exact e

theorem rankD_le_nine (hd : 3 ≤ d) {S : Finset (W d)} (hb : (free S).card ≤ 3)
    (h7 : S.card ≤ 7) (hne : S.Nonempty) : rankD hd S ≤ 9 := by
  obtain ⟨h, T, hST⟩ := exists_frame3 hd hb hne
  rw [rankD_eq hd hST hne]
  exact rankQ3_le_nine (by rw [hST, card_image_phi] at h7; exact h7)

theorem rankD_zero (hd : 3 ≤ d) {S : Finset (W d)} (hb : (free S).card ≤ 3)
    (hne : S.Nonempty) (h0 : rankD hd S = 0) : S.card ≤ 1 := by
  obtain ⟨h, T, hST⟩ := exists_frame3 hd hb hne
  rw [rankD_eq hd hST hne] at h0
  rw [hST, card_image_phi]; exact rankQ3_eq_zero h0

/-- **A mover never lands on a mover node** (unless the set is the two adjacent nodes). -/
theorem mover_lands_d (hd : 3 ≤ d) {S : Finset (W d)} (hb : (free S).card ≤ 3)
    (h7 : S.card ≤ 7) {p q : W d} (hp : p ∈ S) (hf : ahFlips S p ≠ ∅)
    (hq : q ∈ ahNext S p) (hqS : q ∈ S) : ahFlips S q = ∅ ∨ S = {p, q} := by
  have h1 : ¬ S.card ≤ 1 := fun hc => hf (ahFlips_gathered hc p)
  have h8 : S.card ≠ 8 := by omega
  obtain ⟨h, T, y, z, hST, rfl, rfl, hz⟩ := ahNext_frame hd h1 hb h8 hp hq
  have hy : y ∈ T := (mem_image_phi_iff hd h).1 (hST ▸ hp)
  have hzT : z ∈ T := (mem_image_phi_iff hd h).1 (hST ▸ hqS)
  have hfT : ahFlips T y ≠ ∅ := fun e => hf ((flips_empty_frame hd h1 hb h8 hST hy).2 e)
  rcases mover_lands hy hfT hz hzT with e | e
  · left; exact (flips_empty_frame hd h1 hb h8 hST hzT).2 e
  · right; rw [hST, e, Finset.image_insert, Finset.image_singleton]

theorem exists_mover_d (hd : 3 ≤ d) {S : Finset (W d)} (hb : (free S).card ≤ 3)
    (h2 : 2 ≤ S.card) (h7 : S.card ≤ 7) : ∃ p ∈ S, ahFlips S p ≠ ∅ := by
  obtain ⟨h, T, hST⟩ := exists_frame3 hd hb (Finset.card_pos.1 (by omega))
  have hTc : T.card = S.card := by rw [hST, card_image_phi]
  obtain ⟨y, hy, hf⟩ := exists_mover (S := T) (by omega) (by omega)
  refine ⟨phi hd h y, by rw [hST]; exact Finset.mem_image_of_mem _ hy, fun e => hf ?_⟩
  exact (flips_empty_frame hd (by omega) hb (by omega) hST hy).1 e

/-! ## Runs in the phase `b ≤ 3` -/

section run

variable {pos : ℕ → Fin k → W d} {act : ℕ → Fin k}

/-- The phase is stable: `b ≤ 3` and at most seven nodes, from a start with both. -/
theorem IsRun.phase_stable (hd : 3 ≤ d) (h : IsRun pos act) {s : ℕ}
    (hb : (free (occ (pos s))).card ≤ 3) (h7 : (occ (pos s)).card ≤ 7) :
    ∀ t, s ≤ t → (free (occ (pos t))).card ≤ 3 ∧ (occ (pos t)).card ≤ 7 := by
  intro t hst
  induction t, hst using Nat.le_induction with
  | base => exact ⟨hb, h7⟩
  | succ t _ ih =>
    have := step_d hd ih.1 ih.2 ((mem_occ _ _).2 ⟨_, rfl⟩) (h.lands t) (h.occ_step t)
    exact ⟨this.1, this.2.1⟩

theorem IsRun.rankD_round (hd : 3 ≤ d) (h : IsRun pos act) {t : ℕ}
    (hb : (free (occ (pos t))).card ≤ 3) (h7 : (occ (pos t)).card ≤ 7) :
    occ (pos (t + 1)) = occ (pos t) ∨ rankD hd (occ (pos (t + 1))) < rankD hd (occ (pos t)) :=
  (step_d hd hb h7 ((mem_occ _ _).2 ⟨_, rfl⟩) (h.lands t) (h.occ_step t)).2.2

theorem IsRun.rankD_mono (hd : 3 ≤ d) (h : IsRun pos act) {s : ℕ}
    (hinv : ∀ t, s ≤ t → (free (occ (pos t))).card ≤ 3 ∧ (occ (pos t)).card ≤ 7)
    {t t' : ℕ} (hst : s ≤ t) (htt : t ≤ t') :
    rankD hd (occ (pos t')) ≤ rankD hd (occ (pos t)) := by
  induction t', htt using Nat.le_induction with
  | base => exact le_rfl
  | succ t' ht ih =>
    rcases h.rankD_round hd (hinv t' (by omega)).1 (hinv t' (by omega)).2 with e | e
    · rw [e]; exact ih
    · exact e.le.trans ih

theorem epoch_const_false_d (hd : 3 ≤ d) (h : IsRun pos act) {s : ℕ} (he : EpochAt act s)
    {S : Finset (W d)} (hconst : ∀ t, s ≤ t → t ≤ s + k → occ (pos t) = S)
    (hb : (free S).card ≤ 3) (h2 : 2 ≤ S.card) (h7 : S.card ≤ 7)
    (hP2 : ∀ p j, S ≠ {p, flip p j}) : False := by
  have after : ∀ r t₀, s ≤ t₀ → t₀ < s + k → act t₀ = r →
      ∀ t, t₀ < t → t ≤ s + k → ahFlips S (pos t r) = ∅ := by
    intro r t₀ hs₀ ht₀ hact t hlt hle
    induction t with
    | zero => omega
    | succ t ih =>
      by_cases hte : t = t₀
      · subst hte
        have hp : pos t (act t) ∈ S := by
          rw [← hconst t hs₀ (by omega)]; exact (mem_occ _ _).2 ⟨_, rfl⟩
        have hq := h.lands t
        rw [hconst t hs₀ (by omega)] at hq
        rw [← hact]
        rcases mem_ahNext hq with ⟨hem, hqe⟩ | ⟨i, hi, hqe⟩
        · rw [hqe]; exact hem
        · have hqS : pos (t + 1) (act t) ∈ S := by
            rw [← hconst (t + 1) (by omega) hle]; exact (mem_occ _ _).2 ⟨_, rfl⟩
          rcases mover_lands_d hd hb h7 hp (Finset.ne_empty_of_mem hi) hq hqS with hem | hpair
          · exact hem
          · rw [hqe] at hpair; exact absurd hpair (hP2 _ _)
      · have hne : r ≠ act t := by
          intro e
          have := he.inj t₀ t hs₀ ht₀ (by omega) (by omega) (by rw [hact, e])
          omega
        rw [h.stays t r hne]
        exact ih (by omega) (by omega)
  obtain ⟨p, hpS, hpm⟩ := exists_mover_d hd hb h2 h7
  rw [← hconst (s + k) (by omega) le_rfl, mem_occ] at hpS
  obtain ⟨r, hr⟩ := hpS
  obtain ⟨t₀, hs₀, ht₀, hact⟩ := he.cover r
  exact hpm (hr ▸ after r t₀ hs₀ ht₀ hact (s + k) ht₀ le_rfl)

theorem rankD_epoch (hd : 3 ≤ d) (h : IsRun pos act) {s₀ s : ℕ} (hs : s₀ ≤ s)
    (hinv : ∀ t, s₀ ≤ t → (free (occ (pos t))).card ≤ 3 ∧ (occ (pos t)).card ≤ 7)
    (he : EpochAt act s) (h2 : 2 ≤ (occ (pos s)).card)
    (hP2 : ∀ p j, occ (pos s) ≠ {p, flip p j}) :
    rankD hd (occ (pos (s + k))) < rankD hd (occ (pos s)) := by
  set S := occ (pos s)
  have claim : ∀ t, t ≤ k → occ (pos (s + t)) = S ∨
      rankD hd (occ (pos (s + t))) < rankD hd S := by
    intro t
    induction t with
    | zero => intro _; left; rfl
    | succ t ih =>
      intro ht
      have hi := hinv (s + t) (by omega)
      rcases ih (by omega) with he' | hlt
      · rcases h.rankD_round hd hi.1 hi.2 with hr | hr
        · left; rw [← Nat.add_assoc, hr, he']
        · right; rw [← Nat.add_assoc]; rwa [he'] at hr
      · right
        exact lt_of_le_of_lt (by
          rw [← Nat.add_assoc]
          exact h.rankD_mono hd hinv (by omega) (Nat.le_succ _)) hlt
  by_contra hge
  push Not at hge
  have hend : occ (pos (s + k)) = S := by
    rcases claim k le_rfl with he' | hlt
    · exact he'
    · omega
  apply epoch_const_false_d hd h he (S := S) _ (hinv s hs).1 h2 (hinv s hs).2 hP2
  intro t hst hts
  obtain ⟨u, rfl⟩ : ∃ u, t = s + u := ⟨t - s, by omega⟩
  rcases claim u (by omega) with he' | hlt
  · exact he'
  · have := h.rankD_mono hd hinv (t := s + u) (t' := s + k) (by omega) (by omega)
    rw [hend] at this
    omega

end run

/-- **The phase `b ≤ 3` gathers within `rankD S₀ + 1 ≤ 10` epochs on every `Q_d`.** -/
theorem gather_T1_d (hd : 3 ≤ d) {σ : Equiv.Perm (Fin k)} {hk : 0 < k}
    {pos : ℕ → Fin k → W d} (h : IsRun pos (rrAct σ hk))
    (hb : (free (occ (pos 0))).card ≤ 3) (h7 : (occ (pos 0)).card ≤ 7)
    (hn2 : ¬ IsP2 (occ (pos 0))) (hn3 : ¬ IsP3 (occ (pos 0))) :
    ∃ x, ∀ t, (rankD hd (occ (pos 0)) + 1) * k ≤ t → ∀ r, pos t r = x := by
  have hinv := h.phase_stable hd hb h7
  set R := rankD hd (occ (pos 0)) with hRdef
  have hne : ∀ t, (occ (pos t)).Nonempty := fun t => ⟨_, (mem_occ _ _).2 ⟨⟨0, hk⟩, rfl⟩⟩
  have claim : ∀ i, (∃ t, t ≤ i * k ∧ (IsP2 (occ (pos t)) ∨ (occ (pos t)).card ≤ 1)) ∨
      rankD hd (occ (pos (i * k))) + i ≤ R := by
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
          have hlt := rankD_epoch hd h (s₀ := 0) (Nat.zero_le _) hinv (s := i * k)
            ⟨fun r => rrAct_cover σ hk (i * k) r,
              fun t t' h1 h2 h3 h4 e => rrAct_window_inj σ hk h1 h2 h3 h4 e⟩
            (by omega) (fun p j e => hc.1 ⟨p, j, e⟩)
          rw [hik]
          omega
  rcases claim R with ⟨t, ht, hh | hh⟩ | hr
  · obtain ⟨T, hT, x, hx⟩ := gathers_of_P2_d hd h hn2 hn3 hh
    exact ⟨x, fun t' ht' => h.gathered_stays hx t' (by rw [Nat.succ_mul] at ht'; omega)⟩
  · exact ⟨_, fun t' ht' => h.gathered_stays (gathered_of_card hk _ hh) t'
      (by rw [Nat.succ_mul] at ht'; omega)⟩
  · have h0 : rankD hd (occ (pos (R * k))) = 0 := by omega
    have hc := rankD_zero hd (hinv _ (Nat.zero_le _)).1 (hne _) h0
    exact ⟨_, fun t' ht' => h.gathered_stays (gathered_of_card hk _ hc) t'
      (by rw [Nat.succ_mul] at ht'; omega)⟩

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAH
