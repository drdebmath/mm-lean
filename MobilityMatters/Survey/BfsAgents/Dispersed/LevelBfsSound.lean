module

public import MobilityMatters.Survey.BfsAgents.Dispersed.LevelBfsDefs
public import MobilityMatters.Survey.BfsAgents.Dispersed.Shared.Helpers21
public import MobilityMatters.Survey.BfsAgents.Shared.DslInfMem

@[expose] public section

/-!
# bfs-agents / dispersed: Lemma 5.1: levels bound distances, parents descend, monotone (subtask of hub task 3008)

Proves `LvSound` (LevelBfsDefs.lean) from `LvShape`: the leader keeps level `0`, levels are at most the counter plus one, bound the distance from the leader's node, never get worse, and a non-leader's parent port leads to an agent with a smaller level.

| source | Lean name | status |
|---|---|---|
| Alg. 7: records of the rule are read back | `lvView_lvCode` | PROVED |
| minimum-level rule: the least offer is an offer | `sd_inf_mem`, `sd_read` | PROVED |
| Alg. 7: one round keeps level and parent, or adopts a visitor's offer | `sd_step`, `sd_run_step` | PROVED |
| levels never get worse | `sd_mono` | PROVED |
| [Chand2025Trees] Lemma 5.1 (with monotonicity) | `lvSound_of` | PROVED (from `LvShape`) |
-/

namespace MobilityMatters.Survey.BfsAgents.DispersedAbs

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- A finite infimum in `WithTop ℕ` that is finite is attained. -/
theorem sd_inf_mem (s : Multiset (WithTop ℕ)) (k : ℕ) (h : s.inf = (k : WithTop ℕ)) :
    (k : WithTop ℕ) ∈ s :=
  Shared.withTop_inf_mem s k h

/-- **Reading** keeps level and parent, or adopts the offer `(lev + 1, away - 1)` of a visitor
with a level, strictly better than the old level. -/
theorem sd_read (s : LvState) (obs : Multiset (ℕ × ℕ)) :
    ((lvRead s obs).lev = s.lev ∧ (lvRead s obs).par = s.par) ∨
      ∃ p ∈ obs, (lvView p.2).away ≠ 0 ∧ (lvView p.2).lev ≠ 0 ∧
        (lvRead s obs).lev = (lvView p.2).lev + 1 ∧
        (lvRead s obs).par = (lvView p.2).away - 1 ∧
        (s.lev = 0 ∨ (lvView p.2).lev + 1 < s.lev) := by
  unfold lvRead
  split
  · next k hk =>
    split_ifs with hc
    · right
      have hm := sd_inf_mem _ k hk
      obtain ⟨c, hc1, hck⟩ := Multiset.mem_map.1 hm
      have hcF : c ∈ (lvCands obs).filter fun c => (c.1 : WithTop ℕ) = lvBest obs := by
        rw [Multiset.mem_filter]; exact ⟨hc1, by rw [hck]; exact hk.symm⟩
      have hle : lvBestPort obs ≤ (c.2 : WithTop ℕ) :=
        Multiset.inf_le (Multiset.mem_map_of_mem _ hcF)
      obtain ⟨q, hq⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top hle)
      replace hq := hq.symm
      have hm2 := sd_inf_mem _ q hq
      obtain ⟨c', hc'F, hc'q⟩ := Multiset.mem_map.1 hm2
      rw [Multiset.mem_filter] at hc'F
      obtain ⟨hc'C, hc'k⟩ := hc'F
      rw [hk] at hc'k
      have hc'1 : c'.1 = k := WithTop.coe_eq_coe.1 hc'k
      have hc'2 : c'.2 = q := WithTop.coe_eq_coe.1 hc'q
      obtain ⟨p, hp, hpc⟩ := (Multiset.mem_filterMap _ _).1 hc'C
      split_ifs at hpc with hcond
      · simp only [Option.some.injEq] at hpc
        refine ⟨p, hp, hcond.1, hcond.2, ?_, ?_, ?_⟩
        · show k = _
          rw [← hc'1, ← hpc]
        · show Option.getD (lvBestPort obs) 0 = _
          rw [hq, ← hc'2, ← hpc]; rfl
        · rw [← hpc] at hc'1
          dsimp only at hc'1
          rw [hc'1]; exact hc
    · left; exact ⟨rfl, rfl⟩
  · left; exact ⟨rfl, rfl⟩

/-- One step of the rule keeps level and parent, or (home and not frozen) adopts a visitor's
offer. -/
theorem sd_step (d : ℕ) (arr : ℕ → ℕ) (l r : ℕ) (obs : Multiset (ℕ × ℕ)) :
    ((lvView (lvStep d arr l r obs).1).lev = (lvView r).lev ∧
        (lvView (lvStep d arr l r obs).1).par = (lvView r).par) ∨
      ((lvView r).away = 0 ∧ ¬ lvEnd (lvView r).info ≤ (lvView r).clk ∧
        ∃ p ∈ obs, (lvView p.2).away ≠ 0 ∧ (lvView p.2).lev ≠ 0 ∧
          (lvView (lvStep d arr l r obs).1).lev = (lvView p.2).lev + 1 ∧
          (lvView (lvStep d arr l r obs).1).par = (lvView p.2).away - 1 ∧
          ((lvView r).lev = 0 ∨ (lvView p.2).lev + 1 < (lvView r).lev)) := by
  by_cases h1 : lvEnd (lvView r).info ≤ (lvView r).clk
  · left
    have e : lvStep d arr l r obs = (r, none) := by simp only [lvStep, h1, ↓reduceIte]
    rw [e]; exact ⟨rfl, rfl⟩
  by_cases h2 : (lvView r).away ≠ 0
  · left
    have e : lvStep d arr l r obs =
        (lvCode { lvView r with away := 0, clk := (lvView r).clk + 1 },
          some ((lvView r).away - 1)) := by
      simp only [lvStep, h1, h2, ne_eq, not_false_eq_true, ↓reduceIte]
    rw [e, lvView_lvCode]; exact ⟨rfl, rfl⟩
  have h2' : (lvView r).away = 0 := not_not.1 h2
  have key : (lvView (lvStep d arr l r obs).1).lev = (lvRead (lvView r) obs).lev ∧
      (lvView (lvStep d arr l r obs).1).par = (lvRead (lvView r) obs).par := by
    simp only [lvStep, h1, h2', ne_eq, not_true_eq_false, ↓reduceIte]
    split_ifs <;> exact ⟨by rw [lvView_lvCode], by rw [lvView_lvCode]⟩
  rw [key.1, key.2]
  rcases sd_read (lvView r) obs with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h2', h1, h⟩

/-- One round of agent `i` in the run, in terms of the states. -/
theorem sd_run_step (w : GraphAgentInstance) (info : Fin w.team → LeaderInfo) (t : ℕ)
    (i : Fin w.team) :
    ((lvSt w info (t + 1) i).lev = (lvSt w info t i).lev ∧
        (lvSt w info (t + 1) i).par = (lvSt w info t i).par) ∨
      ((lvSt w info t i).away = 0 ∧
        ¬ lvEnd (lvSt w info t i).info ≤ (lvSt w info t i).clk ∧
        ∃ j : Fin w.team, j ≠ i ∧ (lvRun w info t j).1 = (lvRun w info t i).1 ∧
          (lvSt w info t j).away ≠ 0 ∧ (lvSt w info t j).lev ≠ 0 ∧
          (lvSt w info (t + 1) i).lev = (lvSt w info t j).lev + 1 ∧
          (lvSt w info (t + 1) i).par = (lvSt w info t j).away - 1 ∧
          ((lvSt w info t i).lev = 0 ∨ (lvSt w info t j).lev + 1 < (lvSt w info t i).lev)) := by
  have e : lvSt w info (t + 1) i =
      lvView (lvStep (w.G.degree (lvRun w info t i).1)
        (fun q => if h : q < w.D then (w.G.rev (lvRun w info t i).1 ⟨q, h⟩).val else 0)
        (w.labels i) (lvRun w info t i).2 (absObs w (lvRun w info t) i)).1 := rfl
  rw [e]
  rcases sd_step (w.G.degree (lvRun w info t i).1)
      (fun q => if h : q < w.D then (w.G.rev (lvRun w info t i).1 ⟨q, h⟩).val else 0)
      (w.labels i) (lvRun w info t i).2 (absObs w (lvRun w info t) i) with h | ⟨ha, hf, p, hp, h⟩
  · exact Or.inl h
  · right
    refine ⟨ha, hf, ?_⟩
    simp only [absObs, Multiset.mem_map, Finset.mem_val, Finset.mem_filter, Finset.mem_univ,
      true_and] at hp
    obtain ⟨j, ⟨hji, hpos⟩, rfl⟩ := hp
    exact ⟨j, hji, hpos, h⟩

/-- Levels never get worse. -/
theorem sd_mono (w : GraphAgentInstance) (info : Fin w.team → LeaderInfo) (t : ℕ)
    (i : Fin w.team) (h : (lvSt w info t i).lev ≠ 0) :
    (lvSt w info (t + 1) i).lev ≠ 0 ∧ (lvSt w info (t + 1) i).lev ≤ (lvSt w info t i).lev := by
  rcases sd_run_step w info t i with ⟨hl, -⟩ | ⟨-, -, j, -, -, -, -, hl, -, hlt⟩
  · rw [hl]; exact ⟨h, le_rfl⟩
  · rw [hl]; omega

/-- The level in round `0`. -/
theorem sd_lev_zero (w : GraphAgentInstance) (info : Fin w.team → LeaderInfo) (i : Fin w.team) :
    (lvSt w info 0 i).lev = cond (info i).leader 1 0 ∧ (lvSt w info 0 i).par = 0 := by
  show (lvView (encInfo (info i))).lev = _ ∧ (lvView (encInfo (info i))).par = _
  rw [lvView_encInfo]
  cases hx : (info i).leader <;> simp [lvInit, encInfo, hx]

/-- The stopping round depends only on the label length and the number of edges. -/
theorem sd_end (x : LeaderInfo) : lvEnd (encInfo x) = (4 * x.len + 4) * (2 * x.edges + 2) := by
  simp [lvEnd, lvPer, infoLen_encInfo, infoEdges_encInfo]

/-- [Chand2025Trees] Lemma 5.1 for Alg. 7. -/
theorem lvSound_of (hS : LvShape) : LvSound := by
  intro w hw info hpost i₀ hi₀
  have hsh := hS w hw info hpost
  obtain ⟨⟨-, -, -, -, -, hconn, -⟩, -⟩ := hw
  obtain ⟨⟨i₁, -, huniq⟩, -, hedges, ⟨dg, -, hdv, -, hdn⟩, ⟨L, hlen, -, -⟩⟩ := hpost
  have hld : ∀ i, (info i).leader = true → i = i₀ := fun i hi =>
    (huniq i hi).trans (huniq i₀ hi₀).symm
  have hE : ∀ i j, lvEnd (encInfo (info i)) = lvEnd (encInfo (info j)) := by
    intro i j; rw [sd_end, sd_end, hlen, hlen, hedges, hedges]
  have hdeg : ∀ v, w.G.degree v < w.n := fun v => lt_of_le_of_lt (hdv v) hdn
  have hmono := sd_mono w info
  have main : ∀ t (i : Fin w.team),
      (i = i₀ → (lvSt w info t i).lev = 1) ∧
      (lvSt w info t i).lev ≤ min t (lvEnd (encInfo (info i))) + 1 ∧
      (lvSt w info t i).par < w.n ∧
      ((lvSt w info t i).lev ≠ 0 →
        w.H.dist (w.start i₀) (w.start i) + 1 ≤ (lvSt w info t i).lev) ∧
      (i ≠ i₀ → (lvSt w info t i).lev ≠ 0 →
        ∃ hp : (lvSt w info t i).par < w.D, ∃ j : Fin w.team,
          (lvSt w info t i).par < w.G.degree (w.start i) ∧
          w.G.nbr (w.start i) ⟨(lvSt w info t i).par, hp⟩ = w.start j ∧
          (lvSt w info t j).lev ≠ 0 ∧ (lvSt w info t j).lev + 1 ≤ (lvSt w info t i).lev) := by
    intro t
    induction t with
    | zero =>
      intro i
      obtain ⟨hl, hp⟩ := sd_lev_zero w info i
      rw [hl, hp]
      have hn : 0 < w.n := Fin.pos (w.start i)
      cases hx : (info i).leader
      · refine ⟨fun h => by rw [h, hi₀] at hx; exact absurd hx (by simp), by simp, hn,
          fun h => absurd rfl h, fun _ h => absurd rfl h⟩
      · have := hld i hx
        subst this
        refine ⟨fun _ => rfl, by simp, hn, fun _ => by simp, fun h => absurd rfl h⟩
    | succ t ih =>
      intro i
      obtain ⟨c1, c2, c3, c4, c5⟩ := ih i
      rcases sd_run_step w info t i with ⟨hl, hp⟩ |
          ⟨hia, hnf, j, hji, hpos, haw, hlv, hl, hp, hlt⟩
      · rw [hl, hp]
        refine ⟨c1, c2.trans (Nat.add_le_add_right (min_le_min_right _ (Nat.le_succ t)) 1),
          c3, c4, fun hi h => ?_⟩
        obtain ⟨hpd, j, a, b, c, d⟩ := c5 hi h
        have := hmono t j c
        exact ⟨hpd, j, a, b, this.1, le_trans (Nat.add_le_add_right this.2 1) d⟩
      · obtain ⟨hinfo_i, hclk_i, -, hd_i⟩ := hsh t i
        obtain ⟨-, -, -, hd_j⟩ := hsh t j
        have hvi : (lvRun w info t i).1 = w.start i := by
          rcases hd_i with h | ⟨-, -, -, q, -, h, -⟩
          · exact h.2
          · exact absurd (hia.symm.trans h) (Nat.succ_ne_zero q).symm
        obtain ⟨q, hq, hqa, hqd, hqn⟩ : ∃ q, ∃ hq : q < w.D, (lvSt w info t j).away = q + 1 ∧
            q < w.G.degree (w.start i) ∧ w.G.nbr (w.start i) ⟨q, hq⟩ = w.start j := by
          rcases hd_j with h | ⟨-, -, -, q, hq, ha, hqd, hqn⟩
          · exact absurd h.1 haw
          · rw [hpos, hvi] at hqd hqn
            exact ⟨q, hq, ha, hqd, hqn⟩
        have hpq : (lvSt w info (t + 1) i).par = q := by rw [hp, hqa]; rfl
        have htE : t < lvEnd (encInfo (info i)) := by
          rw [hinfo_i, hclk_i] at hnf
          by_contra hc
          exact hnf (by rw [Nat.min_eq_right (Nat.le_of_not_lt hc)])
        obtain ⟨-, j2, -, j4, -⟩ := ih j
        have hj4 := j4 hlv
        have hj2 : (lvSt w info t j).lev ≤ min t (lvEnd (encInfo (info i))) + 1 := by
          rw [hE i j]; exact j2
        have hadj : w.H.Adj (w.start i) (w.start j) := (w.compat _ _).2 ⟨⟨q, hq⟩, hqd, hqn⟩
        have hdist : w.H.dist (w.start i₀) (w.start i) ≤
            w.H.dist (w.start i₀) (w.start j) + 1 := by
          have := hconn.dist_triangle (u := w.start i₀) (v := w.start j) (w := w.start i)
          rw [SimpleGraph.dist_eq_one_iff_adj.2 hadj.symm] at this
          exact this
        refine ⟨fun h => ?_, ?_, ?_, fun _ => ?_, fun _ _ => ?_⟩
        · have := c1 h; omega
        · rw [hl]; omega
        · rw [hpq]; exact lt_of_lt_of_le hqd (hdeg _).le
        · rw [hl]; omega
        · rw [hpq]
          have := hmono t j hlv
          exact ⟨hq, j, hqd, hqn, this.1, by rw [hl]; omega⟩
  intro t i
  obtain ⟨c1, c2, c3, c4, c5⟩ := main t i
  exact ⟨c1, c2, c3, c4, c5, hmono t i⟩

end MobilityMatters.Survey.BfsAgents.DispersedAbs
