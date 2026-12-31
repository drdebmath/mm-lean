module

public import MobilityMatters.Survey.BfsAgents.Dispersed.LevelBfsDefs
public import MobilityMatters.Survey.BfsAgents.Dispersed.Shared.Helpers21

@[expose] public section

/-!
# bfs-agents / dispersed: run shape: counter, pointer, home or visiting (subtask of hub task 3008)

Proves `LvShape` (LevelBfsDefs.lean) by induction on the round: the input record is kept, the counter is `min t lvEnd`, the pointer stays `≤ deg`, and each agent is home or visiting a neighbour (odd round of the first `4L` of a slot, back by a valid port).

| source | Lean name | status |
|---|---|---|
| Alg. 7: records of the rule are read back | `lvView_lvCode` | PROVED |
| Alg. 7: reading changes only level, parent, restart | `lvRead_fields` | PROVED |
| Alg. 7: frozen, returning and home rounds | `lvStep_frozen`, `lvStep_away`, `lvStep_home` | PROVED |
| departures fall in even rounds `j ≤ 4L - 2` of a slot | `lv_depart_arith` | PROVED |
| run shape | `lvShape` | PROVED |
-/

namespace MobilityMatters.Survey.BfsAgents.DispersedAbs

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- Reading the visitors changes only the level, the parent port and the restart flag. -/
theorem lvRead_fields (s : LvState) (obs : Multiset (ℕ × ℕ)) :
    (lvRead s obs).info = s.info ∧ (lvRead s obs).ptr = s.ptr ∧
      (lvRead s obs).away = s.away ∧ (lvRead s obs).clk = s.clk := by
  unfold lvRead
  split
  · split_ifs <;> simp
  · simp

/-- Frozen round: once the counter has reached `lvEnd` of the record, Alg. 7 leaves the record `r` unchanged and does not move (`none`). Used in the frozen case of `lvShape`. -/
theorem lvStep_frozen (d : ℕ) (arr : ℕ → ℕ) (l r : ℕ) (obs : Multiset (ℕ × ℕ))
    (h : lvEnd (lvView r).info ≤ (lvView r).clk) : lvStep d arr l r obs = (r, none) := by
  simp only [lvStep, h, ↓reduceIte]

/-- Returning round: when the counter has not reached `lvEnd` and the agent is visiting a neighbour (`away ≠ 0`), it clears `away`, advances the counter by one and leaves by the stored return port `away - 1`. Used in the visiting case of `lvShape`. -/
theorem lvStep_away (d : ℕ) (arr : ℕ → ℕ) (l r : ℕ) (obs : Multiset (ℕ × ℕ))
    (h1 : ¬ lvEnd (lvView r).info ≤ (lvView r).clk) (h2 : (lvView r).away ≠ 0) :
    lvStep d arr l r obs =
      (lvCode { lvView r with away := 0, clk := (lvView r).clk + 1 }, some ((lvView r).away - 1)) := by
  simp only [lvStep, h1, h2, ne_eq, not_false_eq_true, ↓reduceIte]

/-- Home round: when the counter has not reached `lvEnd`, the agent is home (`away = 0`) and the pointer is at most the degree, the step keeps the input record, advances the counter by one and keeps the pointer `≤ deg`. Either the agent stays (no move, still home), or it departs by a valid port `q < d` in an even round `j` of a slot with `j / 2 < 2L`, and `away` becomes the reverse port plus one. Used in the home case of `lvShape`. -/
theorem lvStep_home (d : ℕ) (arr : ℕ → ℕ) (l r : ℕ) (obs : Multiset (ℕ × ℕ))
    (h1 : ¬ lvEnd (lvView r).info ≤ (lvView r).clk) (h2 : (lvView r).away = 0)
    (h3 : (lvView r).ptr ≤ infoDeg (lvView r).info) :
    (lvView (lvStep d arr l r obs).1).info = (lvView r).info ∧
    (lvView (lvStep d arr l r obs).1).clk = (lvView r).clk + 1 ∧
    (lvView (lvStep d arr l r obs).1).ptr ≤ infoDeg (lvView r).info ∧
    (((lvStep d arr l r obs).2 = none ∧ (lvView (lvStep d arr l r obs).1).away = 0) ∨
      ∃ q, (lvStep d arr l r obs).2 = some q ∧ q < d ∧
        (lvView r).clk % lvPer (lvView r).info % 2 = 0 ∧
        (lvView r).clk % lvPer (lvView r).info / 2 < 2 * infoLen (lvView r).info ∧
        (lvView (lvStep d arr l r obs).1).away = arr q + 1) := by
  obtain ⟨hi, hp, ha, hc⟩ := lvRead_fields (lvView r) obs
  simp only [lvStep, h1, h2, ne_eq, not_true_eq_false, ↓reduceIte]
  split_ifs with hgo hj hr
  all_goals
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [lvView_lvCode]; exact hi
    · rw [lvView_lvCode]
    · rw [lvView_lvCode]
      dsimp only
      first
        | with_reducible exact Nat.zero_le _
        | with_reducible exact min_le_right _ _
        | with_reducible exact (le_of_eq hp).trans h3
    · first
        | exact Or.inl ⟨rfl, by rw [lvView_lvCode]; exact ha.trans h2⟩
        | (simp only [Bool.and_eq_true, decide_eq_true_eq] at hgo
           exact Or.inr ⟨_, rfl, hgo.1.2, hgo.1.1.1, hgo.1.1.2, by rw [lvView_lvCode]⟩)

/-- Arithmetic of a departure: an even round `j = t mod P` with `j / 2 < 2L` of a slot. -/
theorem lv_depart_arith (t L K : ℕ) (hlt : t < (4 * L + 4) * K)
    (h1 : t % (4 * L + 4) % 2 = 0) (h2 : t % (4 * L + 4) / 2 < 2 * L) :
    (t + 1) % 2 = 1 ∧ t + 1 < (4 * L + 4) * K ∧ (t + 1) % (4 * L + 4) < 4 * L := by
  have hd := Nat.div_add_mod t (4 * L + 4)
  have hj : t % (4 * L + 4) + 1 < 4 * L := by omega
  have h3 : (t + 1) % (4 * L + 4) = t % (4 * L + 4) + 1 := by
    have e : t + 1 = (t % (4 * L + 4) + 1) + (4 * L + 4) * (t / (4 * L + 4)) := by
      linarith
    rw [e, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by omega)
  have hdv : 2 ∣ 4 * L + 4 := ⟨2 * L + 2, by ring⟩
  have hpar : t % 2 = 0 := by rw [← Nat.mod_mod_of_dvd t hdv]; exact h1
  refine ⟨by omega, ?_, by omega⟩
  rcases Nat.lt_or_ge (t + 1) ((4 * L + 4) * K) with h | h
  · exact h
  · exfalso
    have heq : t + 1 = (4 * L + 4) * K := by omega
    have : (t + 1) % (4 * L + 4) = 0 := by rw [heq, Nat.mul_mod_right]
    omega

/-- Round zero of the run: each agent sits at its start node with the encoding of its input record. Holds by definitional unfolding; used in the base case of `lvShape`. -/
theorem lvRun_zero (w : GraphAgentInstance) (info : Fin w.team → LeaderInfo) (i : Fin w.team) :
    lvRun w info 0 i = (w.start i, encInfo (info i)) := rfl

theorem lvRun_succ (w : GraphAgentInstance) (info : Fin w.team → LeaderInfo) (t : ℕ)
    (i : Fin w.team) : lvRun w info (t + 1) i = absNext lvStep w (lvRun w info t) i := rfl

/-- The shape of the run of Alg. 7. -/
theorem lvShape : LvShape := by
  intro w _hw info _hpost t
  induction t with
  | zero =>
    intro i
    simp only [lvSt]
    rw [lvRun_zero]
    dsimp only
    rw [lvView_encInfo]
    refine ⟨rfl, by simp [lvInit], ?_, Or.inl ⟨rfl, rfl⟩⟩
    simp only [lvInit]
    split_ifs
    · exact Nat.zero_le _
    · rw [infoDeg_encInfo]
  | succ t ih =>
    intro i
    obtain ⟨hinfo, hclk, hptr, hdisj⟩ := ih i
    have hP : lvPer (encInfo (info i)) = 4 * (info i).len + 4 := by
      simp [lvPer, infoLen_encInfo]
    have hE : lvEnd (encInfo (info i)) =
        (4 * (info i).len + 4) * (2 * (info i).edges + 2) := by
      simp [lvEnd, hP, infoEdges_encInfo]
    simp only [lvSt] at hinfo hclk hptr hdisj ⊢
    rw [lvRun_succ]
    simp only [absNext]
    set c := lvRun w info t with hc
    set v := (c i).1 with hv
    set r := (c i).2 with hr
    set arr : ℕ → ℕ := fun q => if h : q < w.D then (w.G.rev v ⟨q, h⟩).val else 0 with harr
    by_cases hfz : lvEnd (lvView r).info ≤ (lvView r).clk
    · rw [lvStep_frozen _ _ _ _ _ hfz]
      dsimp only
      rw [hinfo, hclk] at hfz
      have hEt : lvEnd (encInfo (info i)) ≤ t := le_trans hfz (min_le_left _ _)
      refine ⟨hinfo, by rw [hclk, Nat.min_eq_right hEt, Nat.min_eq_right (Nat.le_succ_of_le hEt)],
        hptr, Or.inl ?_⟩
      rcases hdisj with h | ⟨_, hlt, _⟩
      · exact h
      · exact absurd hlt (not_lt.mpr hEt)
    · have hlt : t < lvEnd (encInfo (info i)) := by
        rw [hinfo, hclk] at hfz
        by_contra hc'
        exact hfz (by rw [Nat.min_eq_right (Nat.le_of_not_lt hc')])
      have hclkt : (lvView r).clk = t := by rw [hclk]; exact Nat.min_eq_left hlt.le
      by_cases haw : (lvView r).away = 0
      · have hvs : v = w.start i := by
          rcases hdisj with h | ⟨_, _, _, q, hq, ha, _, _⟩
          · exact h.2
          · exact absurd (haw.symm.trans ha) (Nat.succ_ne_zero q).symm
        obtain ⟨h1, h2, h3, h4⟩ := lvStep_home (w.G.degree v) arr (w.labels i) r (absObs w c i)
          hfz haw (by rw [hinfo, infoDeg_encInfo]; exact hptr)
        generalize lvStep (w.G.degree v) arr (w.labels i) r (absObs w c i) = o at h1 h2 h3 h4 ⊢
        rw [hinfo] at h1 h3
        rw [hclkt] at h2
        rw [infoDeg_encInfo] at h3
        refine ⟨h1, by rw [h2]; exact (Nat.min_eq_left hlt).symm, h3, ?_⟩
        rcases h4 with ⟨hn, ha0⟩ | ⟨q, hq, hqd, he, hl, ha⟩
        · left
          refine ⟨ha0, ?_⟩
          rw [hn]
          exact hvs
        · right
          have hqD : q < w.D := lt_of_lt_of_le hqd (w.G.degree_le v)
          have harq : arr q = (w.G.rev v ⟨q, hqD⟩).val := by
            simp only [harr, hqD, ↓reduceDIte]
          rw [hinfo, hclkt, hP] at he
          rw [hinfo, hclkt, hP, infoLen_encInfo] at hl
          obtain ⟨a1, a2, a3⟩ :=
            lv_depart_arith t (info i).len (2 * (info i).edges + 2) (by rw [← hE]; exact hlt) he hl
          rw [hq]
          have hqd' : q < w.G.degree (c i).1 := hqd
          simp only [hqD, hqd', and_self, ↓reduceDIte]
          refine ⟨a1, by rw [hE]; exact a2, by rw [hP]; exact a3,
            (w.G.rev v ⟨q, hqD⟩).val, (w.G.rev v ⟨q, hqD⟩).isLt, by rw [ha, harq],
            w.G.rev_valid v ⟨q, hqD⟩ hqd, ?_⟩
          rw [← hvs]
          exact w.G.rev_spec v ⟨q, hqD⟩ hqd
      · rcases hdisj with h | ⟨_, _, _, q, hq, ha, hqd, hnb⟩
        · exact absurd h.1 haw
        · rw [lvStep_away _ _ _ _ _ hfz haw]
          dsimp only
          rw [lvView_lvCode]
          refine ⟨hinfo, ?_, hptr, Or.inl ⟨rfl, ?_⟩⟩
          · show (lvView r).clk + 1 = _
            rw [hclkt]; exact (Nat.min_eq_left hlt).symm
          · rw [ha]
            have hqd' : q < w.G.degree (c i).1 := hqd
            simp only [Nat.add_sub_cancel, hq, hqd', and_self, ↓reduceDIte]
            exact hnb

end MobilityMatters.Survey.BfsAgents.DispersedAbs
