module

public import MobilityMatters.Survey.BfsAgents.Dispersed.DegBfsCoreDefs
public import MobilityMatters.Survey.BfsAgents.Dispersed.Shared.Helpers21

@[expose] public section

/-!
# bfs-agents / dispersed: shape of the run (subtask of hub task 3046)

Proves `DbShape` (DegBfsCoreDefs.lean) by induction on the round, in the pattern of
`LevelBfsShape.lean`: the input record is kept, the counter is `min t R`, the records from
round `1` on are the rule's own (tag `2`), and each agent is home on its start node or visiting a
neighbour (in a round `t < R` of odd offset), back by the port `rev` of its departure port.
Departures happen only at home, at even offsets `j ≤ 2 dg + 2 < λ`, when `clk + 2 ≤ R`.

| source | Lean name | status |
|---|---|---|
| reading changes only level, parent, `mx`, stop | `dbRead_info`, `dbRead_away`, `dbRead_clk` | PROVED |
| departures: a real port, even offset `≤ 2 dg + 2` | `dbGo_some` | PROVED |
| frozen, returning and home rounds | `dbStep_frozen` (Shared/Helpers21.lean), `dbStep_away`, `dbStep_home` | PROVED |
| departure arithmetic | `db_depart_arith` | PROVED |
| [Chand2025Trees] §5 after [8], shape of the run | `db_shape` | PROVED |
-/

namespace MobilityMatters.Survey.BfsAgents.DispersedAbs

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- The record written by `dbCode` always has tag `2`: the first component of its unpairing is `2`. Used in `dbStep_away` and `dbStep_home` to show the records from round `1` on are the rule's own. -/
theorem dbCode_tag (s : DbState) : (dbCode s).unpair.1 = 2 := by
  simp [dbCode]

/-- Reading the observation leaves the input record `info` of the state unchanged (`dbRead` only changes level, parent, `mx` and stop). Keeps the input record fixed through the run. -/
theorem dbRead_info (dg j ph : ℕ) (s : DbState) (obs : Multiset (ℕ × ℕ)) :
    (dbRead dg j ph s obs).info = s.info := by
  unfold dbRead; split_ifs <;> rfl

/-- Reading the observation leaves the `away` field unchanged. Used in `dbStep_home` (step `hA`): a robot at home is still at home after reading. -/
theorem dbRead_away (dg j ph : ℕ) (s : DbState) (obs : Multiset (ℕ × ℕ)) :
    (dbRead dg j ph s obs).away = s.away := by
  unfold dbRead; split_ifs <;> rfl

/-- Reading the observation leaves the clock `clk` of the state unchanged. -/
theorem dbRead_clk (dg j ph : ℕ) (s : DbState) (obs : Multiset (ℕ × ℕ)) :
    (dbRead dg j ph s obs).clk = s.clk := by
  unfold dbRead; split_ifs <;> rfl

theorem ite_stop_info (c : Prop) [Decidable c] (s : DbState) (b : Bool) :
    (if c then { s with stop := b } else s).info = s.info := by
  split <;> rfl

/-- A departure is by a real port, at an even offset `j ≤ 2 dg + 2`. -/
theorem dbGo_some {d dg j ph : ℕ} {s : DbState} {q : ℕ} (h : dbGo d dg j ph s = some q) :
    q < d ∧ j % 2 = 0 ∧ j ≤ 2 * dg + 2 := by
  unfold dbGo at h
  split_ifs at h with h1 h2 h3
  · simp only [Option.some.injEq] at h; subst h; omega
  · simp only [Option.some.injEq] at h; subst h; omega
  · simp only [Option.some.injEq] at h; subst h; omega

theorem dbStep_away (d : ℕ) (arr : ℕ → ℕ) (l r : ℕ) (obs : Multiset (ℕ × ℕ))
    (h1 : ¬ dbCut (dbView r).info ≤ (dbView r).clk) (h2 : (dbView r).away ≠ 0) :
    (dbStep d arr l r obs).1.unpair.1 = 2 ∧
    (dbView (dbStep d arr l r obs).1).info = (dbView r).info ∧
    (dbView (dbStep d arr l r obs).1).clk = (dbView r).clk + 1 ∧
    (dbView (dbStep d arr l r obs).1).away = 0 ∧
    (dbStep d arr l r obs).2 = some ((dbView r).away - 1) := by
  have hs : ¬ ((dbView r).stop = true ∧ (dbView r).away = 0) := fun h => h2 h.2
  unfold dbStep
  dsimp only
  rw [ite_eq_right h1, ite_eq_right hs, ite_eq_left h2]
  refine ⟨dbCode_tag _, ?_, ?_, ?_, rfl⟩ <;> rw [dbView_dbCode]
  · exact (ite_stop_info _ _ _).trans (dbRead_info _ _ _ _ _)

theorem dbStep_home (d : ℕ) (arr : ℕ → ℕ) (l r : ℕ) (obs : Multiset (ℕ × ℕ))
    (h1 : ¬ dbCut (dbView r).info ≤ (dbView r).clk) (h2 : (dbView r).away = 0) :
    (dbStep d arr l r obs).1.unpair.1 = 2 ∧
    (dbView (dbStep d arr l r obs).1).info = (dbView r).info ∧
    (dbView (dbStep d arr l r obs).1).clk = (dbView r).clk + 1 ∧
    (((dbStep d arr l r obs).2 = none ∧ (dbView (dbStep d arr l r obs).1).away = 0) ∨
      ∃ q, (dbStep d arr l r obs).2 = some q ∧ q < d ∧
        (dbView r).clk + 2 ≤ dbCut (dbView r).info ∧
        (dbView r).clk % dbPer (dbView r).info % 2 = 0 ∧
        (dbView r).clk % dbPer (dbView r).info ≤ 2 * dbDeg (dbView r).info + 2 ∧
        (dbView (dbStep d arr l r obs).1).away = arr q + 1) := by
  unfold dbStep
  dsimp only
  rw [ite_eq_right h1]
  by_cases hs : (dbView r).stop = true
  · rw [ite_eq_left ⟨hs, h2⟩]
    refine ⟨dbCode_tag _, ?_, ?_, Or.inl ⟨rfl, ?_⟩⟩ <;> rw [dbView_dbCode]
    exact h2
  · have hs' : ¬ ((dbView r).stop = true ∧ (dbView r).away = 0) := fun h => hs h.1
    have h2' : ¬ (dbView r).away ≠ 0 := fun h => h h2
    rw [ite_eq_right hs', ite_eq_right h2']
    set S1 := dbRead (dbDeg (dbView r).info) ((dbView r).clk % dbPer (dbView r).info)
      ((dbView r).clk / dbPer (dbView r).info) (dbView r) obs with hS1
    set S2 := (if (dbView r).clk % dbPer (dbView r).info = dbPer (dbView r).info - 1 then
      { S1 with stop := (S1.stop || dbRootStop (dbPer (dbView r).info) (dbCut (dbView r).info)
        ((dbView r).clk / dbPer (dbView r).info) S1) } else S1) with hS2
    have hI : S2.info = (dbView r).info :=
      (ite_stop_info _ _ _).trans (dbRead_info _ _ _ _ _)
    have hA : S2.away = 0 := by
      rw [hS2]; split
      · exact (dbRead_away _ _ _ _ _).trans h2
      · exact (dbRead_away _ _ _ _ _).trans h2
    clear_value S2
    cases hg : dbGo d (dbDeg (dbView r).info) ((dbView r).clk % dbPer (dbView r).info)
          ((dbView r).clk / dbPer (dbView r).info) S2 with
    | some q =>
      obtain ⟨hqd, he, hl⟩ := dbGo_some hg
      dsimp only
      by_cases hR : (dbView r).clk + 2 ≤ dbCut (dbView r).info
      · rw [ite_eq_left hR]
        refine ⟨dbCode_tag _, ?_, ?_, Or.inr ⟨q, rfl, hqd, hR, he, hl, ?_⟩⟩ <;> rw [dbView_dbCode]
        exact hI
      · rw [ite_eq_right hR]
        refine ⟨dbCode_tag _, ?_, ?_, Or.inl ⟨rfl, ?_⟩⟩ <;> rw [dbView_dbCode]
        · exact hI
        · exact hA
    | none =>
      dsimp only
      refine ⟨dbCode_tag _, ?_, ?_, Or.inl ⟨rfl, ?_⟩⟩ <;> rw [dbView_dbCode]
      · exact hI
      · exact hA

/-- Arithmetic of a departure: from an even offset `j ≤ 2 dg + 2` of round `t` with
`t + 2 ≤ R`, round `t + 1` has odd offset and is before `R`. -/
theorem db_depart_arith (t dg R : ℕ) (hR : t + 2 ≤ R)
    (h1 : t % (2 * dg + 4) % 2 = 0) (h2 : t % (2 * dg + 4) ≤ 2 * dg + 2) :
    (t + 1) % (2 * dg + 4) % 2 = 1 ∧ t + 1 < R := by
  have hd := Nat.div_add_mod t (2 * dg + 4)
  have h3 : (t + 1) % (2 * dg + 4) = t % (2 * dg + 4) + 1 := by
    have e : t + 1 = (t % (2 * dg + 4) + 1) + (2 * dg + 4) * (t / (2 * dg + 4)) := by omega
    rw [e, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨?_, by omega⟩
  rw [h3]; omega

theorem dbRun_zero (w : GraphAgentInstance) (info : Fin w.team → LeaderInfo) (i : Fin w.team) :
    dbRun w info 0 i = (w.start i, encInfo (info i)) := rfl

theorem dbRun_succ (w : GraphAgentInstance) (info : Fin w.team → LeaderInfo) (t : ℕ)
    (i : Fin w.team) : dbRun w info (t + 1) i = absNext dbStep w (dbRun w info t) i := rfl

/-- **Shape of the run** of `dbStep` (counter `min t R`, input record kept, own records from
round `1`, home or visiting a neighbour back by a port). -/
theorem db_shape : DbShape := by
  intro w _hw info _hpost t
  induction t with
  | zero =>
    intro i
    simp only [dbSt]
    rw [dbRun_zero]
    dsimp only
    rw [dbView_encInfo]
    exact ⟨rfl, by simp [dbInit], fun h => absurd h (by omega), Or.inl ⟨rfl, rfl⟩⟩
  | succ t ih =>
    intro i
    obtain ⟨hinfo, hclk, htag, hdisj⟩ := ih i
    have hP : dbPer (encInfo (info i)) = 2 * (info i).deg + 4 := by
      rw [dbPer_encInfo]; rfl
    have hL : dbLam (info i) = 2 * (info i).deg + 4 := rfl
    have hRpos : 1 ≤ dbR (info i) := by simp [dbR]
    simp only [dbSt] at hinfo hclk hdisj ⊢
    rw [dbRun_succ]
    simp only [absNext]
    set c := dbRun w info t with hc
    set v := (c i).1 with hv
    set r := (c i).2 with hr
    set arr : ℕ → ℕ := fun q => if h : q < w.D then (w.G.rev v ⟨q, h⟩).val else 0 with harr
    by_cases hfz : dbCut (dbView r).info ≤ (dbView r).clk
    · rw [dbStep_frozen _ _ _ _ _ hfz]
      dsimp only
      rw [hinfo, hclk, dbCut_encInfo] at hfz
      have hRt : dbR (info i) ≤ t := le_trans hfz (min_le_left _ _)
      refine ⟨hinfo, by rw [hclk, Nat.min_eq_right hRt, Nat.min_eq_right (Nat.le_succ_of_le hRt)],
        fun _ => htag (by omega), Or.inl ?_⟩
      rcases hdisj with h | ⟨_, hlt, _⟩
      · exact h
      · exact absurd hlt (not_lt.mpr hRt)
    · have hlt : t < dbR (info i) := by
        rw [hinfo, hclk, dbCut_encInfo] at hfz
        by_contra hc'
        exact hfz (by rw [Nat.min_eq_right (Nat.le_of_not_lt hc')])
      have hclkt : (dbView r).clk = t := by rw [hclk]; exact Nat.min_eq_left hlt.le
      by_cases haw : (dbView r).away = 0
      · have hvs : v = w.start i := by
          rcases hdisj with h | ⟨_, _, q, hq, ha, _, _⟩
          · exact h.2
          · exact absurd (haw.symm.trans ha) (Nat.succ_ne_zero q).symm
        obtain ⟨h0, h1, h2, h4⟩ := dbStep_home (w.G.degree v) arr (w.labels i) r (absObs w c i)
          hfz haw
        generalize dbStep (w.G.degree v) arr (w.labels i) r (absObs w c i) = o at h0 h1 h2 h4 ⊢
        rw [hinfo] at h1
        rw [hclkt] at h2
        refine ⟨h1, by rw [h2]; exact (Nat.min_eq_left hlt).symm, fun _ => h0, ?_⟩
        rcases h4 with ⟨hn, ha0⟩ | ⟨q, hq, hqd, hR2, he, hl, ha⟩
        · left
          refine ⟨ha0, ?_⟩
          rw [hn]
          exact hvs
        · right
          have hqD : q < w.D := lt_of_lt_of_le hqd (w.G.degree_le v)
          have harq : arr q = (w.G.rev v ⟨q, hqD⟩).val := by
            simp only [harr, hqD, ↓reduceDIte]
          rw [hinfo, hclkt, hP] at he hl
          rw [hinfo, hclkt, dbCut_encInfo] at hR2
          rw [dbDeg_encInfo] at hl
          obtain ⟨a1, a2⟩ := db_depart_arith t (info i).deg (dbR (info i)) hR2 he hl
          rw [hq]
          have hqd' : q < w.G.degree (c i).1 := hqd
          simp only [hqD, hqd', and_self, ↓reduceDIte]
          refine ⟨by rw [hL]; exact a1, a2,
            (w.G.rev v ⟨q, hqD⟩).val, (w.G.rev v ⟨q, hqD⟩).isLt, by rw [ha, harq],
            w.G.rev_valid v ⟨q, hqD⟩ hqd, ?_⟩
          rw [← hvs]
          exact w.G.rev_spec v ⟨q, hqD⟩ hqd
      · rcases hdisj with h | ⟨_, _, q, hq, ha, hqd, hnb⟩
        · exact absurd h.1 haw
        · obtain ⟨h0, h1, h2, h3, h4⟩ := dbStep_away (w.G.degree v) arr (w.labels i) r
            (absObs w c i) hfz haw
          generalize dbStep (w.G.degree v) arr (w.labels i) r (absObs w c i) = o at h0 h1 h2 h3 h4 ⊢
          refine ⟨by rw [h1, hinfo], ?_, fun _ => h0, Or.inl ⟨h3, ?_⟩⟩
          · rw [h2, hclkt]; exact (Nat.min_eq_left hlt).symm
          · rw [h4, ha]
            have hqd' : q < w.G.degree (c i).1 := hqd
            simp only [Nat.add_sub_cancel, hq, hqd', and_self, ↓reduceDIte]
            exact hnb

end MobilityMatters.Survey.BfsAgents.DispersedAbs
