module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpOcc

@[expose] public section

/-!
# a type-B2 configuration has a player [Flocchini2013Ring pp.8-9]

Subtask of hub task 2419 (FlocchiniTeams/SetUpLive.lean, `setup_has_player`). See the brief.

Route. In a type-B2 configuration not every link holds (if all did, every block size would be
`2k + 1` and the configuration would be of type B1, C or D), so some robot `j0` has a broken link,
its forward run is `0` and its block size is at most `k + 1 ≤ n`; hence the least block size `s`
(a `foldr min n`) is attained by some robot `j1`. Walking forward from `j1` to the end of its run
gives a robot `j2` whose forward link is broken (so it is the last of its block and `nbBlk j2 ≠ []`)
and whose block size is at most that of `j1`, hence `s` (`b2_player`). The rest is list
arithmetic (`players_of_lists`): `S` (a `foldr max 0` over a nonempty list) and `dm` (a `foldr min n`
over gaps `< n`) are attained, so `T'` is nonempty, and `lexLe` is a total preorder
(`lexLe_refl`, `lexLe_total`, `lexLe_trans`), so `T'` has a maximal view (`exists_lexMax`).
A robot index gives an actual robot `i` on node `pj j` (`pj_occupied`, `Finset.card_pos`).

| Item | Lean | Status | `#print axioms` |
|---|---|---|---|
| In a tower-free type-B2 configuration some robot is a Set-Up player | `setup_player_B2` | PROVED | propext, Classical.choice, Quot.sound |
| a broken link gives a member of `playersB2` | `b2_player` | PROVED | propext, Classical.choice, Quot.sound |
| `lexLe` has a maximum on a nonempty list | `exists_lexMax` | PROVED | propext, Classical.choice, Quot.sound |
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

open MobilityMatters.Assemble.GraphRobots

/-- `lexLe` is total. -/
theorem lexLe_total : ∀ l m : List ℕ, lexLe l m = true ∨ lexLe m l = true
  | [], _ => Or.inl rfl
  | _ :: _, [] => Or.inr rfl
  | a :: l, b :: m => by
    rcases lt_trichotomy a b with h | rfl | h
    · left; simp [lexLe, h]
    · rcases lexLe_total l m with h | h
      · left; simp [lexLe, h]
      · right; simp [lexLe, h]
    · right; simp [lexLe, h]

/-- `lexLe` is transitive. -/
theorem lexLe_trans : ∀ a b c : List ℕ, lexLe a b = true → lexLe b c = true → lexLe a c = true
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, h, _ => by simp [lexLe] at h
  | _ :: _, _ :: _, [], _, h => by simp [lexLe] at h
  | x :: a, y :: b, z :: c, h1, h2 => by
    simp only [lexLe, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at h1 h2 ⊢
    rcases h1 with h1 | ⟨rfl, h1⟩ <;> rcases h2 with h2 | ⟨rfl, h2⟩
    · left; omega
    · left; omega
    · left; omega
    · right; exact ⟨rfl, lexLe_trans a b c h1 h2⟩

/-- A nonempty list has a `lexLe`-largest element under any key. -/
theorem exists_lexMax {α : Type} (f : α → List ℕ) :
    ∀ l : List α, l ≠ [] → ∃ q ∈ l, ∀ q' ∈ l, lexLe (f q') (f q) = true
  | [], h => absurd rfl h
  | [a], _ => ⟨a, by simp, by simp [lexLe_refl]⟩
  | a :: b :: l, _ => by
    obtain ⟨m, hm, hmax⟩ := exists_lexMax f (b :: l) (by simp)
    rcases lexLe_total (f a) (f m) with h | h
    · refine ⟨m, List.mem_cons_of_mem _ hm, fun q' hq' => ?_⟩
      rcases List.mem_cons.mp hq' with rfl | h'
      · exact h
      · exact hmax _ h'
    · refine ⟨a, List.mem_cons_self, fun q' hq' => ?_⟩
      rcases List.mem_cons.mp hq' with rfl | h'
      · exact lexLe_refl _
      · exact lexLe_trans _ _ _ (hmax _ h') h

/-- A `foldr min n` over a list is either the default `n` or one of the entries. Used by `b2_foldr_min_mem` to show the minimum is attained. -/
theorem foldr_min_eq_or (n : ℕ) : ∀ l : List ℕ, l.foldr min n = n ∨ l.foldr min n ∈ l
  | [] => Or.inl rfl
  | a :: l => by
    simp only [List.foldr_cons, List.mem_cons]
    rcases foldr_min_eq_or n l with h | h
    · rw [h, Nat.min_def]; split_ifs <;> simp
    · rw [Nat.min_def]; split_ifs
      · simp
      · exact Or.inr (Or.inr h)

/-- The minimum is attained when some entry is at most the default. -/
theorem b2_foldr_min_mem (n : ℕ) (l : List ℕ) (h : ∃ x ∈ l, x ≤ n) : l.foldr min n ∈ l := by
  obtain ⟨x, hx, hxn⟩ := h
  rcases foldr_min_eq_or n l with e | e
  · have := foldr_min_le n l x hx
    have hx' : x = n := by omega
    rw [e, ← hx']; exact hx
  · exact e

/-- The maximum of a nonempty list is attained. -/
theorem foldr_max_mem : ∀ l : List ℕ, l ≠ [] → l.foldr max 0 ∈ l
  | [], h => absurd rfl h
  | [a], _ => by simp
  | a :: b :: l, _ => by
    have ih := foldr_max_mem (b :: l) (by simp)
    rw [List.foldr_cons, Nat.max_def]
    split_ifs
    · exact List.mem_cons_of_mem _ ih
    · exact List.mem_cons_self

/-- The length of a `takeWhile` over `range K`: every index before it passes, the next one fails. -/
theorem tw_spec (K : ℕ) : ∀ p : ℕ → Bool,
    ((List.range K).takeWhile p).length ≤ K ∧
    (∀ t < ((List.range K).takeWhile p).length, p t = true) ∧
    (((List.range K).takeWhile p).length < K →
      p ((List.range K).takeWhile p).length = false) := by
  induction K with
  | zero => intro p; simp
  | succ K ih =>
    intro p
    rw [List.range_succ_eq_map]
    cases h0 : p 0
    · rw [List.takeWhile_cons_of_neg (by simp [h0])]
      simp [h0]
    · rw [List.takeWhile_cons_of_pos (by simp [h0]), List.takeWhile_map, List.length_cons,
        List.length_map]
      obtain ⟨h1, h2, h3⟩ := ih (p ∘ Nat.succ)
      refine ⟨by omega, fun t ht => ?_, fun hl => ?_⟩
      · cases t with
        | zero => exact h0
        | succ t => exact h2 t (by omega)
      · exact h3 (by omega)

/-- If `p m = false` for some `m < K`, the `takeWhile p` prefix of `List.range K` has length at most `m`: it stops at or before the first failing index. Used in `b2_player` to bound `bwdRun` of the last robot of a block. -/
theorem tw_le (K : ℕ) (p : ℕ → Bool) (m : ℕ) (_hm : m < K) (hp : p m = false) :
    ((List.range K).takeWhile p).length ≤ m := by
  by_contra h
  have := (tw_spec K p).2.1 m (by omega)
  rw [hp] at this; exact absurd this (by simp)

/-- If `p t = true` for every `t < K`, the `takeWhile p` prefix of `List.range K` has full length `K`. Used in `setup_player_B2` to show that if every link holds then `fwdRun` and `bwdRun` equal `kk`. -/
theorem tw_full (K : ℕ) (p : ℕ → Bool) (hp : ∀ t < K, p t = true) :
    ((List.range K).takeWhile p).length = K := by
  obtain ⟨h1, -, h3⟩ := tw_spec K p
  by_contra h
  have := h3 (by omega)
  rw [hp _ (by omega)] at this; exact absurd this (by simp)

/-- `link n g` depends only on the index modulo `kk n g`, because the gap does (`gap_mod`). Used in `b2_player` to move robot indices into range `< kk n g`. -/
theorem link_mod (n : ℕ) (g : ℕ → ℕ) (x : ℕ) : link n g (x % kk n g) = link n g x := by
  unfold link; rw [gap_mod]

/-- A robot whose forward link is broken (`link n g j = false`) has forward run `0`. Used in `b2_player` for the robots `j0` and the end of a run. -/
theorem fwdRun_zero (n : ℕ) (g : ℕ → ℕ) (j : ℕ) (h : link n g j = false) : fwdRun n g j = 0 := by
  by_contra hne
  have := (tw_spec (kk n g) (fun t => link n g (j + t))).2.1 0 (by unfold fwdRun at hne; omega)
  simp only [Nat.add_zero] at this
  rw [h] at this; exact absurd this (by simp)

/-- The entries of `nbBlk`: gaps and neighbouring nodes are `< n`. -/
theorem nbBlk_lt (n : ℕ) (g : ℕ → ℕ) (hn : 0 < n) (j : ℕ) (q : ℕ × ℕ × ℕ) (hq : q ∈ nbBlk n g j) :
    q.2.1 < n ∧ q.2.2 < n := by
  unfold nbBlk at hq
  rw [List.mem_append] at hq
  rcases hq with hq | hq <;> (split_ifs at hq <;> simp only [List.mem_cons, List.not_mem_nil,
    or_false] at hq) <;> subst hq <;>
    exact ⟨Nat.mod_lt _ hn, Nat.mod_lt _ hn⟩

/-- The last selection steps of `playersB2`, on abstract lists. -/
theorem players_of_lists (n : ℕ) (sl : List ℕ) (nb : ℕ → List (ℕ × ℕ × ℕ)) (rv : ℕ → List ℕ)
    (pp : ℕ → ℕ) (hlt : ∀ j ∈ sl, ∀ q ∈ nb j, q.2.1 < n ∧ q.2.2 < n)
    (hne : ∃ j ∈ sl, nb j ≠ []) (S : ℕ) (T : List (ℕ × ℕ × ℕ)) (dm : ℕ)
    (T' : List (ℕ × ℕ × ℕ))
    (hS : S = ((sl.flatMap nb).map (·.1)).foldr max 0)
    (hT : T = sl.flatMap fun j => ((nb j).filter fun q => q.1 == S).map fun q => (j, q.2))
    (hdm : dm = (T.map (·.2.1)).foldr min n) (hT' : T' = T.filter fun q => q.2.1 == dm) :
    ∃ j y, y < n ∧ (pp j, y) ∈
      (T'.filter fun q => T'.all fun q' => lexLe (rv q'.1) (rv q.1)).map
        fun q => (pp q.1, q.2.2) := by
  obtain ⟨j, hj, hnb⟩ := hne
  obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _ hnb
  have hSmem : S ∈ (sl.flatMap nb).map (·.1) := by
    rw [hS]; apply foldr_max_mem
    simp only [ne_eq, List.map_eq_nil_iff, List.flatMap_eq_nil_iff, not_forall]
    exact ⟨j, hj, hnb⟩
  obtain ⟨q3, hq3, hq3S⟩ := List.mem_map.mp hSmem
  obtain ⟨j3, hj3, hq3'⟩ := List.mem_flatMap.mp hq3
  have hTlt : ∀ p ∈ T, p.2.1 < n ∧ p.2.2 < n := by
    intro p hp
    rw [hT] at hp
    obtain ⟨j', hj', hp'⟩ := List.mem_flatMap.mp hp
    obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hp'
    exact hlt j' hj' q' (List.mem_filter.mp hq').1
  have h3T : (j3, q3.2) ∈ T := by
    rw [hT]
    exact List.mem_flatMap.mpr ⟨j3, hj3, List.mem_map.mpr
      ⟨q3, List.mem_filter.mpr ⟨hq3', by simp [hq3S]⟩, rfl⟩⟩
  have hdmem : dm ∈ T.map (·.2.1) := by
    rw [hdm]; apply b2_foldr_min_mem
    exact ⟨q3.2.1, List.mem_map.mpr ⟨_, h3T, rfl⟩, (hTlt _ h3T).1.le⟩
  obtain ⟨p4, hp4, hp4d⟩ := List.mem_map.mp hdmem
  have hT'ne : T' ≠ [] := by
    rw [hT']; exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨hp4, by simp [hp4d]⟩)
  obtain ⟨q5, hq5, hmax⟩ := exists_lexMax (fun q => rv q.1) T' hT'ne
  have hq5T : q5 ∈ T := by rw [hT'] at hq5; exact (List.mem_filter.mp hq5).1
  refine ⟨q5.1, q5.2.2, (hTlt _ hq5T).2, List.mem_map.mpr ⟨q5, List.mem_filter.mpr
    ⟨hq5, List.all_eq_true.mpr fun q' hq' => hmax q' hq'⟩, rfl⟩⟩

/-- A configuration with a broken link (some gap above the interdistance) has a B2 player. -/
theorem b2_player (n : ℕ) (g : ℕ → ℕ) (hK0 : 0 < kk n g) (hKn : kk n g < n)
    (j0 : ℕ) (hj0 : link n g j0 = false) :
    ∃ j y, y < n ∧ (pj n g j, y) ∈ playersB2 n g := by
  have hn : 0 < n := by omega
  have fwd_le : ∀ j, fwdRun n g j ≤ kk n g := fun j => (tw_spec _ _).1
  have bwd_le : ∀ j, bwdRun n g j ≤ kk n g := fun j => (tw_spec _ _).1
  have hr : ∀ j, j ∈ robots n g ↔ j < kk n g := fun j => List.mem_range
  -- the least block size is attained
  have hl0 : link n g (j0 % kk n g) = false := by rw [link_mod]; exact hj0
  have hb0 : bsize n g (j0 % kk n g) ≤ n := by
    have := bwd_le (j0 % kk n g)
    unfold bsize; rw [fwdRun_zero n g _ hl0]; omega
  have hmin_mem : ((robots n g).map (bsize n g)).foldr min n ∈ (robots n g).map (bsize n g) :=
    b2_foldr_min_mem _ _ ⟨_, List.mem_map.mpr ⟨_, (hr _).mpr (Nat.mod_lt _ hK0), rfl⟩, hb0⟩
  obtain ⟨j1, hj1r, hj1⟩ := List.mem_map.mp hmin_mem
  have hle : ∀ j < kk n g, ((robots n g).map (bsize n g)).foldr min n ≤ bsize n g j :=
    fun j hj => foldr_min_le n _ _ (List.mem_map.mpr ⟨j, (hr j).mpr hj, rfl⟩)
  -- a block of least size, seen from its last robot
  obtain ⟨j2, hj2r, hj2s, hj2l⟩ : ∃ j2, j2 < kk n g ∧ bsize n g j2 = bsize n g j1 ∧
      lastOf n g j2 = j2 % kk n g := by
    rcases Nat.lt_or_ge (fwdRun n g j1) (kk n g) with hf | hf
    · have hstop : link n g (j1 + fwdRun n g j1) = false := (tw_spec _ _).2.2 hf
      have hl2 : link n g ((j1 + fwdRun n g j1) % kk n g) = false := by rw [link_mod]; exact hstop
      have hf2 := fwdRun_zero n g _ hl2
      refine ⟨(j1 + fwdRun n g j1) % kk n g, Nat.mod_lt _ hK0, ?_, ?_⟩
      · apply le_antisymm
        · have hb2 : bwdRun n g ((j1 + fwdRun n g j1) % kk n g) ≤
              fwdRun n g j1 + bwdRun n g j1 := by
            rcases Nat.lt_or_ge (fwdRun n g j1 + bwdRun n g j1) (kk n g) with hfb | hfb
            · have hblt : bwdRun n g j1 < kk n g := by omega
              have hbstop : link n g (j1 + kk n g - 1 - bwdRun n g j1) = false :=
                (tw_spec (kk n g) (fun t => link n g (j1 + kk n g - 1 - t))).2.2 hblt
              apply tw_le (kk n g) _ _ hfb
              have hdm := Nat.div_add_mod (j1 + fwdRun n g j1) (kk n g)
              generalize (j1 + fwdRun n g j1) / kk n g = q at hdm
              generalize (j1 + fwdRun n g j1) % kk n g = r at hdm ⊢
              have e : j1 + kk n g - 1 - bwdRun n g j1 =
                  (r + kk n g - 1 - (fwdRun n g j1 + bwdRun n g j1)) + kk n g * q := by omega
              have hm : (r + kk n g - 1 - (fwdRun n g j1 + bwdRun n g j1)) % kk n g =
                  (j1 + kk n g - 1 - bwdRun n g j1) % kk n g := by
                rw [e, Nat.add_mul_mod_self_left]
              show link n g (r + kk n g - 1 - (fwdRun n g j1 + bwdRun n g j1)) = false
              rw [← link_mod, hm, link_mod]; exact hbstop
            · exact le_trans (bwd_le _) hfb
          show bwdRun n g ((j1 + fwdRun n g j1) % kk n g) + fwdRun n g ((j1 + fwdRun n g j1) % kk n g) + 1
            ≤ bwdRun n g j1 + fwdRun n g j1 + 1
          rw [hf2]; omega
        · rw [hj1]; exact hle _ (Nat.mod_lt _ hK0)
      · unfold lastOf; rw [hf2, Nat.add_zero, Nat.mod_mod]
    · have e : fwdRun n g j1 = kk n g := le_antisymm (fwd_le j1) hf
      exact ⟨j1, (hr _).mp hj1r, rfl, by unfold lastOf; rw [e, Nat.add_mod_right]⟩
  unfold playersB2
  exact players_of_lists n _ (nbBlk n g) (rview n g) (pj n g)
    (fun j _ q hq => nbBlk_lt n g hn j q hq)
    ⟨j2, List.mem_filter.mpr ⟨(hr _).mpr hj2r, by simp [hj2s, hj1]⟩,
      by simp [nbBlk, hj2l]⟩ _ _ _ _ rfl rfl rfl rfl

/-- In a tower-free type-B2 configuration some robot is a Set-Up player. -/
theorem setup_player_B2 (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (c : Fin k → ZMod n) (hfree : ∀ x < n, cfgOf c x ≤ 1)
    (hB : kind n (cfgOf c) = .B2) :
    ∃ i : Fin k, ∃ y < n, ((c i).val, y) ∈ setupPlayers n (cfgOf c) := by
  -- coprimality is not needed here: B2 alone gives a broken link
  clear hc
  have hn : 0 < n := by omega
  have hkk : kk n (cfgOf c) = k := kk_cfgOf n k hn c hfree
  have hj0 : ∃ j0, link n (cfgOf c) j0 = false := by
    by_contra hcon
    have hall : ∀ j, link n (cfgOf c) j = true := fun j => by
      cases h : link n (cfgOf c) j
      · exact absurd ⟨j, h⟩ hcon
      · rfl
    have hf : ∀ j, fwdRun n (cfgOf c) j = kk n (cfgOf c) :=
      fun j => tw_full _ _ (fun t _ => hall _)
    have hb : ∀ j, bwdRun n (cfgOf c) j = kk n (cfgOf c) :=
      fun j => tw_full _ _ (fun t _ => hall _)
    have hA : ((robots n (cfgOf c)).all fun j => bsize n (cfgOf c) j == bsize n (cfgOf c) 0)
        = true := by
      simp [List.all_eq_true, bsize, hf, hb]
    unfold kind at hB
    split_ifs at hB
  obtain ⟨j0, hj0⟩ := hj0
  obtain ⟨j, y, hy, hmem⟩ := b2_player n (cfgOf c) (by omega) (by omega) j0 hj0
  have hocc := pj_occupied n (cfgOf c) (by omega) j
  have : NeZero n := ⟨by omega⟩
  obtain ⟨i, hi⟩ : ∃ i : Fin k, (c i).val = pj n (cfgOf c) j := by
    have h2 : 0 < ringCount c ((pj n (cfgOf c) j : ℕ) : ZMod n) := hocc.2
    unfold ringCount at h2
    obtain ⟨i, hi⟩ := Finset.card_pos.mp h2
    refine ⟨i, ?_⟩
    rw [(Finset.mem_filter.mp hi).2, ZMod.val_natCast_of_lt hocc.1]
  refine ⟨i, y, hy, ?_⟩
  rw [hi]; unfold setupPlayers; rw [hB]; exact hmem

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams
