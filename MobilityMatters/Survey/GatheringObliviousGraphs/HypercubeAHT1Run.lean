module

public import MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAHT1

@[expose] public section

/-!
# Algorithm `A_H` on `Q_3`, step 3d: the rank drops in every epoch (13 Nov 2026)

A run on `Q_3`, stated abstractly: positions `pos t : Fin k → W 3`, the robot `act t` active in
round `t`, which lands in `ahNext` of the occupied set (`ahRule_dest`), the others staying.  On a
window `[s, s + k)` in which every robot is active exactly once (an epoch of round robin):

* `occ_update`: a move changes the occupied set into `insert q S` or `insert q (S.erase p)`;
* `rank_mono`: the rank `rankQ3` of the occupied set never increases, and drops when the set
  changes (`rank_step`);
* **`epoch_const_false`**: the occupied set cannot stay equal to an `S` with `2 ≤ |S| ≤ 7` that is
  not two adjacent nodes for a whole epoch (a robot on a mover node lands on a node where nobody
  moves, `mover_lands`; after the epoch no robot is on a mover node, but some node of `S` is one,
  `exists_mover`);
* **`rank_epoch`**: hence the rank drops in every such epoch.

Two adjacent nodes (class 2.1) are excluded: there the outcome depends on the round-robin phase
(see the report).
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAH

variable {k : ℕ}

/-- A move changes the occupied set into `insert q S` (another robot stays) or
`insert q (S.erase p)` (it was alone). -/
theorem occ_update (c : Fin k → W 3) (a : Fin k) (q : W 3) :
    occ (Function.update c a q) = insert q (occ c) ∨
      occ (Function.update c a q) = insert q ((occ c).erase (c a)) := by
  by_cases h : ∃ r, r ≠ a ∧ c r = c a
  · left
    obtain ⟨r0, hr0, hr0a⟩ := h
    ext x
    rw [mem_occ, Finset.mem_insert, mem_occ]
    constructor
    · rintro ⟨r, rfl⟩
      by_cases hr : r = a
      · subst hr; left; simp
      · right; exact ⟨r, by rw [Function.update_of_ne hr]⟩
    · rintro (rfl | ⟨r, rfl⟩)
      · exact ⟨a, by simp⟩
      · by_cases hr : r = a
        · subst hr; exact ⟨r0, by rw [Function.update_of_ne hr0, hr0a]⟩
        · exact ⟨r, by rw [Function.update_of_ne hr]⟩
  · right
    push Not at h
    ext x
    rw [mem_occ, Finset.mem_insert, Finset.mem_erase, mem_occ]
    constructor
    · rintro ⟨r, rfl⟩
      by_cases hr : r = a
      · subst hr; left; simp
      · right; rw [Function.update_of_ne hr]; exact ⟨h r hr, r, rfl⟩
    · rintro (rfl | ⟨hx, r, rfl⟩)
      · exact ⟨a, by simp⟩
      · have hr : r ≠ a := fun e => hx (by rw [e])
        exact ⟨r, by rw [Function.update_of_ne hr]⟩

/-- A run on `Q_3`: the active robot lands in `ahNext`, the others stay. -/
structure IsRun3 (pos : ℕ → Fin k → W 3) (act : ℕ → Fin k) : Prop where
  lands : ∀ t, pos (t + 1) (act t) ∈ ahNext (occ (pos t)) (pos t (act t))
  stays : ∀ t r, r ≠ act t → pos (t + 1) r = pos t r

theorem IsRun3.update {pos : ℕ → Fin k → W 3} {act : ℕ → Fin k} (h : IsRun3 pos act) (t : ℕ) :
    pos (t + 1) = Function.update (pos t) (act t) (pos (t + 1) (act t)) := by
  funext r
  by_cases hr : r = act t
  · subst hr; simp
  · rw [Function.update_of_ne hr, h.stays t r hr]

/-- **One round**: the occupied set is unchanged, or its rank drops. -/
theorem IsRun3.rank_round {pos : ℕ → Fin k → W 3} {act : ℕ → Fin k} (h : IsRun3 pos act)
    (t : ℕ) : occ (pos (t + 1)) = occ (pos t) ∨ rankQ3 (occ (pos (t + 1))) < rankQ3 (occ (pos t)) := by
  have hp : pos t (act t) ∈ occ (pos t) := (mem_occ _ _).2 ⟨_, rfl⟩
  have hs := rank_step hp (h.lands t)
  rw [h.update t]
  rcases occ_update (pos t) (act t) (pos (t + 1) (act t)) with he | he <;> rw [he]
  · exact hs.1
  · exact hs.2

theorem IsRun3.rank_le_succ {pos : ℕ → Fin k → W 3} {act : ℕ → Fin k} (h : IsRun3 pos act)
    (t : ℕ) : rankQ3 (occ (pos (t + 1))) ≤ rankQ3 (occ (pos t)) := by
  rcases h.rank_round t with he | he
  · rw [he]
  · exact he.le

/-- **The rank never increases.** -/
theorem IsRun3.rank_mono {pos : ℕ → Fin k → W 3} {act : ℕ → Fin k} (h : IsRun3 pos act)
    {t t' : ℕ} (htt : t ≤ t') : rankQ3 (occ (pos t')) ≤ rankQ3 (occ (pos t)) := by
  induction htt with
  | refl => exact le_rfl
  | step _ ih => exact (h.rank_le_succ _).trans ih

/-- Every robot is active exactly once in the rounds `[s, s + k)`. -/
structure EpochAt (act : ℕ → Fin k) (s : ℕ) : Prop where
  cover : ∀ r, ∃ t, s ≤ t ∧ t < s + k ∧ act t = r
  inj : ∀ t t', s ≤ t → t < s + k → s ≤ t' → t' < s + k → act t = act t' → t = t'

/-- **The occupied set cannot stay put for an epoch** (unless it is two adjacent nodes, or has
fewer than two or all eight nodes). -/
theorem epoch_const_false {pos : ℕ → Fin k → W 3} {act : ℕ → Fin k} (h : IsRun3 pos act)
    {s : ℕ} (he : EpochAt act s) {S : Finset (W 3)}
    (hconst : ∀ t, s ≤ t → t ≤ s + k → occ (pos t) = S)
    (h2 : 2 ≤ S.card) (h7 : S.card ≤ 7) (hP2 : ∀ p j, S ≠ {p, flip p j}) : False := by
  -- after its activation, a robot is on a node where nobody moves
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
          rcases mover_lands hp (Finset.ne_empty_of_mem hi) hq hqS with hem | hpair
          · exact hem
          · rw [hqe] at hpair; exact absurd hpair (hP2 _ _)
      · have hne : r ≠ act t := by
          intro e
          have := he.inj t₀ t hs₀ ht₀ (by omega) (by omega) (by rw [hact, e])
          omega
        rw [h.stays t r hne]
        exact ih (by omega) (by omega)
  obtain ⟨p, hpS, hpm⟩ := exists_mover h2 h7
  rw [← hconst (s + k) (by omega) le_rfl, mem_occ] at hpS
  obtain ⟨r, hr⟩ := hpS
  obtain ⟨t₀, hs₀, ht₀, hact⟩ := he.cover r
  exact hpm (hr ▸ after r t₀ hs₀ ht₀ hact (s + k) ht₀ le_rfl)

/-- **The rank drops in every epoch** that starts from an occupied set with `2 ≤ |S| ≤ 7` other
than two adjacent nodes. -/
theorem rank_epoch {pos : ℕ → Fin k → W 3} {act : ℕ → Fin k} (h : IsRun3 pos act)
    {s : ℕ} (he : EpochAt act s) (h2 : 2 ≤ (occ (pos s)).card) (h7 : (occ (pos s)).card ≤ 7)
    (hP2 : ∀ p j, occ (pos s) ≠ {p, flip p j}) :
    rankQ3 (occ (pos (s + k))) < rankQ3 (occ (pos s)) := by
  set S := occ (pos s)
  -- once the set has changed, the rank stays below
  have claim : ∀ t, t ≤ k → occ (pos (s + t)) = S ∨ rankQ3 (occ (pos (s + t))) < rankQ3 S := by
    intro t
    induction t with
    | zero => intro _; left; rfl
    | succ t ih =>
      intro ht
      rcases ih (by omega) with he' | hlt
      · rcases h.rank_round (s + t) with hr | hr
        · left; rw [← Nat.add_assoc, hr, he']
        · right; rw [← Nat.add_assoc]; rwa [he'] at hr
      · right
        exact lt_of_le_of_lt (by rw [← Nat.add_assoc]; exact h.rank_le_succ (s + t)) hlt
  by_contra hge
  push Not at hge
  have hend : occ (pos (s + k)) = S := by
    rcases claim k le_rfl with he' | hlt
    · exact he'
    · omega
  apply epoch_const_false h he (S := S) _ h2 h7 hP2
  intro t hst hts
  obtain ⟨u, rfl⟩ : ∃ u, t = s + u := ⟨t - s, by omega⟩
  rcases claim u (by omega) with he' | hlt
  · exact he'
  · have := h.rank_mono (t := s + u) (t' := s + k) (by omega)
    rw [hend] at this
    omega

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAH
