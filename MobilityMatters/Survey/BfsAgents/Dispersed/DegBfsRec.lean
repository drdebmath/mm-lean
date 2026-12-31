module

public import MobilityMatters.Survey.BfsAgents.Dispersed.DegBfsCoreDefs
public import MobilityMatters.Survey.BfsAgents.Dispersed.Shared.Helpers21
public import MobilityMatters.Survey.BfsAgents.Shared.DbrSizeAdd

@[expose] public section

/-!
# bfs-agents / dispersed: records of O(log n) bits (subtask of hub task 3046)

Proves `DbRec` (DegBfsCoreDefs.lean) from `DbShape`: every record of the run of `dbStep` has
`O(log n)` bits.

Every record of the run is the input record `encInfo (info i)` or a rule record `dbCode s`
(`dbr_run_form`, through the branches of `dbStep`), and `dbView (dbCode s) = s`. With
`R = m log₂ n + 1` (the same for all agents, by `LeaderPost`), an induction over the run
(`dbr_run_bd`, all agents at once) gives `lev ≤ R + 2`, `mx ≤ R + 2` (new levels are `ph + 2`
with `ph ≤ clk < R`; `mx` takes `ph + 1` or the `mx` of co-located agents) and `par ≤ n` (a new
parent port is the arrival port `away - 1` of a co-located visitor, and `away ≤ n` by `DbShape`).
`DbShape` also gives `info = encInfo (info i)` and `clk ≤ R`. Since `m ≤ n²`, each field has
`O(log n)` bits, and `size_pair_le` (Shared/Helpers21.lean) gives
`C log₂ n + C` bits with `C = 10000`.

| source | Lean name | status |
|---|---|---|
| [Chand2025Trees] §5 after [8], records of O(log n) bits | `db_rec` | PROVED (from `DbShape`) |
| records are the input or `dbCode s` | `dbr_step_rec`, `dbr_run_form` | PROVED |
| field bounds along the run | `dbr_firstPort_le`, `dbr_read_bd`, `dbr_step_bd`, `dbr_run_bd` | PROVED |
-/

namespace MobilityMatters.Survey.BfsAgents.DispersedAbs

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- Bit size under addition: `size (a + b) ≤ size a + size b + 1`. Used in `db_rec` to bound the size of the cutoff `R + 2` once `R = m log₂ n + 1` is known. -/
theorem dbr_size_add (a b : ℕ) : Nat.size (a + b) ≤ Nat.size a + Nat.size b + 1 :=
  nat_size_add_le a b

/-- A Boolean flag encoded as `cond b 1 0` has bit size at most `1`. Used for the `leader` and `stop` flags inside `encInfo` and `dbCode` in `db_rec`. -/
theorem dbr_size_cond (b : Bool) : Nat.size (cond b 1 0) ≤ 1 := by
  cases b <;> simp

/-- The number of edges of a graph-agent instance is at most `n * n`, since a simple graph on `n` nodes has at most `n.choose 2 ≤ n²` edges. It gives `size m ≤ 2 log₂ n + 2` in `db_rec`, i.e. `O(log n)` bits for the edge count. -/
theorem dbr_edges_le (w : GraphAgentInstance) : instanceEdges w ≤ w.n * w.n := by
  have h1 : instanceEdges w ≤ w.n.choose 2 := by
    unfold instanceEdges
    let _ := w.hAdj
    simpa using SimpleGraph.card_edgeFinset_le_card_choose_two (G := w.H)
  refine le_trans h1 ?_
  rw [Nat.choose_two_right]
  exact le_trans (Nat.div_le_self _ _) (Nat.mul_le_mul_left _ (Nat.sub_le _ _))

/-- A step keeps the record or writes a rule record. -/
theorem dbr_step_rec (d : ℕ) (arr : ℕ → ℕ) (l r : ℕ) (obs : Multiset (ℕ × ℕ)) :
    (dbStep d arr l r obs).1 = r ∨ ∃ s, (dbStep d arr l r obs).1 = dbCode s := by
  by_cases h1 : dbCut (dbView r).info ≤ (dbView r).clk
  · left
    simp only [dbStep, h1, ite_true]
  · right
    unfold dbStep
    dsimp only
    rw [ite_eq_right h1]
    by_cases hs : (dbView r).stop = true ∧ (dbView r).away = 0
    · rw [ite_eq_left hs]; exact ⟨_, rfl⟩
    rw [ite_eq_right hs]
    set S2 := (if (dbView r).clk % dbPer (dbView r).info = dbPer (dbView r).info - 1 then
      { dbRead (dbDeg (dbView r).info) ((dbView r).clk % dbPer (dbView r).info)
          ((dbView r).clk / dbPer (dbView r).info) (dbView r) obs with
        stop := ((dbRead (dbDeg (dbView r).info) ((dbView r).clk % dbPer (dbView r).info)
          ((dbView r).clk / dbPer (dbView r).info) (dbView r) obs).stop ||
          dbRootStop (dbPer (dbView r).info) (dbCut (dbView r).info)
          ((dbView r).clk / dbPer (dbView r).info)
          (dbRead (dbDeg (dbView r).info) ((dbView r).clk % dbPer (dbView r).info)
            ((dbView r).clk / dbPer (dbView r).info) (dbView r) obs)) }
      else dbRead (dbDeg (dbView r).info) ((dbView r).clk % dbPer (dbView r).info)
          ((dbView r).clk / dbPer (dbView r).info) (dbView r) obs) with hS2
    clear_value S2
    by_cases ha : (dbView r).away ≠ 0
    · rw [ite_eq_left ha]; exact ⟨_, rfl⟩
    rw [ite_eq_right ha]
    cases dbGo d (dbDeg (dbView r).info) ((dbView r).clk % dbPer (dbView r).info)
          ((dbView r).clk / dbPer (dbView r).info) S2 with
    | some q =>
      dsimp only
      by_cases hR : (dbView r).clk + 2 ≤ dbCut (dbView r).info
      · rw [ite_eq_left hR]; dsimp only; exact ⟨_, rfl⟩
      · rw [ite_eq_right hR]; dsimp only; exact ⟨_, rfl⟩
    | none =>
      dsimp only
      exact ⟨_, rfl⟩

/-- Every record of the run is the input record or a rule record. -/
theorem dbr_run_form (w : GraphAgentInstance) (info : Fin w.team → LeaderInfo) (t : ℕ)
    (i : Fin w.team) :
    (dbRun w info t i).2 = encInfo (info i) ∨ ∃ s, (dbRun w info t i).2 = dbCode s := by
  induction t with
  | zero => exact Or.inl rfl
  | succ t ih =>
    have hr : (dbRun w info (t + 1) i).2 =
        (dbStep (w.G.degree (dbRun w info t i).1)
          (fun q => if h : q < w.D then (w.G.rev (dbRun w info t i).1 ⟨q, h⟩).val else 0)
          (w.labels i) (dbRun w info t i).2 (absObs w (dbRun w info t) i)).1 := rfl
    rcases dbr_step_rec (w.G.degree (dbRun w info t i).1)
        (fun q => if h : q < w.D then (w.G.rev (dbRun w info t i).1 ⟨q, h⟩).val else 0)
        (w.labels i) (dbRun w info t i).2 (absObs w (dbRun w info t) i) with h | ⟨s, h⟩
    · rw [hr, h]; exact ih
    · rw [hr, h]; exact Or.inr ⟨s, rfl⟩

/-- A new parent port is the arrival port of a co-located visitor, so it is `≤ N` when every
co-located agent has `away ≤ N + 1`. -/
theorem dbr_firstPort_le (obs : Multiset (ℕ × ℕ)) (N : ℕ)
    (h : ∀ p ∈ obs, (dbView p.2).away ≤ N + 1) : dbFirstPort obs ≤ N := by
  have hE : ∀ c ∈ dbExplorers obs, c ≤ N := by
    intro c hc
    unfold dbExplorers at hc
    rw [Multiset.mem_filterMap] at hc
    obtain ⟨p, hp, hpc⟩ := hc
    by_cases h1 : (dbView p.2).away ≠ 0 ∧ (dbView p.2).lev ≠ 0
    · rw [ite_eq_left h1, Option.some.injEq] at hpc
      have := h p hp
      omega
    · rw [ite_eq_right h1] at hpc
      exact absurd hpc (by simp)
  unfold dbFirstPort
  generalize dbExplorers obs = M at hE
  rcases Multiset.empty_or_exists_mem M with h0 | ⟨c, hc⟩
  · subst h0; exact Nat.zero_le N
  · have hle : (M.map fun c : ℕ => (c : WithTop ℕ)).inf ≤ (c : WithTop ℕ) :=
      Multiset.inf_le (Multiset.mem_map_of_mem _ hc)
    cases hx : (M.map fun c : ℕ => (c : WithTop ℕ)).inf with
    | top => exact Nat.zero_le N
    | coe a =>
      rw [hx] at hle
      have h3 : a ≤ c := WithTop.coe_le_coe.1 hle
      have h4 := hE c hc
      show a ≤ N
      omega

/-- Reading keeps the level and `mx` below `B` and the parent port below `N`. -/
theorem dbr_read_bd (dg j ph : ℕ) (s : DbState) (obs : Multiset (ℕ × ℕ)) (B N : ℕ)
    (hph : ph + 2 ≤ B) (hlev : s.lev ≤ B) (hmx : s.mx ≤ B) (hpar : s.par ≤ N)
    (hobs : ∀ p ∈ obs, (dbView p.2).mx ≤ B ∧ (dbView p.2).away ≤ N + 1) :
    (dbRead dg j ph s obs).lev ≤ B ∧ (dbRead dg j ph s obs).mx ≤ B ∧
      (dbRead dg j ph s obs).par ≤ N := by
  have hcm : dbChildMax obs ≤ B := by
    unfold dbChildMax
    refine Multiset.sup_le.2 ?_
    intro x hx
    rw [Multiset.mem_map] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    exact (hobs p (Multiset.mem_of_mem_filter hp)).1
  have hfp := dbr_firstPort_le obs N (fun p hp => (hobs p hp).2)
  unfold dbRead
  split_ifs <;> refine ⟨?_, ?_, ?_⟩ <;> (try dsimp only) <;> omega

/-- One step keeps the level and `mx` below `B` and the parent port below `N`. -/
theorem dbr_step_bd (d : ℕ) (arr : ℕ → ℕ) (l r : ℕ) (obs : Multiset (ℕ × ℕ)) (B N : ℕ)
    (hB : dbCut (dbView r).info + 2 ≤ B)
    (hlev : (dbView r).lev ≤ B) (hmx : (dbView r).mx ≤ B) (hpar : (dbView r).par ≤ N)
    (hobs : ∀ p ∈ obs, (dbView p.2).mx ≤ B ∧ (dbView p.2).away ≤ N + 1) :
    (dbView (dbStep d arr l r obs).1).lev ≤ B ∧ (dbView (dbStep d arr l r obs).1).mx ≤ B ∧
      (dbView (dbStep d arr l r obs).1).par ≤ N := by
  by_cases h1 : dbCut (dbView r).info ≤ (dbView r).clk
  · simp only [dbStep, h1, ite_true]
    exact ⟨hlev, hmx, hpar⟩
  by_cases h2 : (dbView r).stop = true ∧ (dbView r).away = 0
  · unfold dbStep
    dsimp only
    rw [ite_eq_right h1, ite_eq_left h2, dbView_dbCode]
    exact ⟨hlev, hmx, hpar⟩
  have hph : (dbView r).clk / dbPer (dbView r).info + 2 ≤ B := by
    have := Nat.div_le_self (dbView r).clk (dbPer (dbView r).info)
    omega
  have hrd := dbr_read_bd (dbDeg (dbView r).info) ((dbView r).clk % dbPer (dbView r).info)
    ((dbView r).clk / dbPer (dbView r).info) (dbView r) obs B N hph hlev hmx hpar hobs
  unfold dbStep
  dsimp only
  rw [ite_eq_right h1, ite_eq_right h2]
  set S1 := dbRead (dbDeg (dbView r).info) ((dbView r).clk % dbPer (dbView r).info)
    ((dbView r).clk / dbPer (dbView r).info) (dbView r) obs with hS1
  set S2 := (if (dbView r).clk % dbPer (dbView r).info = dbPer (dbView r).info - 1 then
    { S1 with stop := (S1.stop || dbRootStop (dbPer (dbView r).info) (dbCut (dbView r).info)
      ((dbView r).clk / dbPer (dbView r).info) S1) } else S1) with hS2
  have h2b : S2.lev ≤ B ∧ S2.mx ≤ B ∧ S2.par ≤ N := by
    rw [hS2]; split
    · exact hrd
    · exact hrd
  clear_value S2
  by_cases ha : (dbView r).away ≠ 0
  · rw [ite_eq_left ha, dbView_dbCode]; exact h2b
  rw [ite_eq_right ha]
  cases dbGo d (dbDeg (dbView r).info) ((dbView r).clk % dbPer (dbView r).info)
        ((dbView r).clk / dbPer (dbView r).info) S2 with
  | some q =>
    dsimp only
    by_cases hR : (dbView r).clk + 2 ≤ dbCut (dbView r).info
    · rw [ite_eq_left hR, dbView_dbCode]; exact h2b
    · rw [ite_eq_right hR, dbView_dbCode]; exact h2b
  | none =>
    dsimp only
    rw [dbView_dbCode]; exact h2b

/-- **Field bounds along the run**: `lev, mx ≤ R + 2` and `par ≤ n` for every agent. -/
theorem dbr_run_bd (hS : DbShape) (w : GraphAgentInstance) (hw : Admitted w)
    (info : Fin w.team → LeaderInfo) (hL : LeaderPost w info) (R0 : ℕ)
    (hR : ∀ i, dbR (info i) = R0) (t : ℕ) :
    ∀ i, (dbSt w info t i).lev ≤ R0 + 2 ∧ (dbSt w info t i).mx ≤ R0 + 2 ∧
      (dbSt w info t i).par ≤ w.n := by
  have hL' := hL
  obtain ⟨-, -, -, ⟨dg, -, hdeg, -, hdgn⟩, -⟩ := hL'
  have hsn : instanceSize w = w.n := rfl
  rw [hsn] at hdgn
  induction t with
  | zero =>
    intro i
    show (dbView (encInfo (info i))).lev ≤ _ ∧ (dbView (encInfo (info i))).mx ≤ _ ∧
      (dbView (encInfo (info i))).par ≤ _
    rw [dbView_encInfo]
    unfold dbInit
    dsimp only
    refine ⟨?_, by omega, by omega⟩
    split <;> omega
  | succ t ih =>
    intro i
    show (dbView (dbStep (w.G.degree (dbRun w info t i).1)
          (fun q => if h : q < w.D then (w.G.rev (dbRun w info t i).1 ⟨q, h⟩).val else 0)
          (w.labels i) (dbRun w info t i).2 (absObs w (dbRun w info t) i)).1).lev ≤ _ ∧
      (dbView (dbStep (w.G.degree (dbRun w info t i).1)
          (fun q => if h : q < w.D then (w.G.rev (dbRun w info t i).1 ⟨q, h⟩).val else 0)
          (w.labels i) (dbRun w info t i).2 (absObs w (dbRun w info t) i)).1).mx ≤ _ ∧
      (dbView (dbStep (w.G.degree (dbRun w info t i).1)
          (fun q => if h : q < w.D then (w.G.rev (dbRun w info t i).1 ⟨q, h⟩).val else 0)
          (w.labels i) (dbRun w info t i).2 (absObs w (dbRun w info t) i)).1).par ≤ _
    have hI := (hS w hw info hL t i).1
    have hst : dbView (dbRun w info t i).2 = dbSt w info t i := rfl
    refine dbr_step_bd _ _ _ _ _ (R0 + 2) w.n ?_ ?_ ?_ ?_ ?_
    · rw [hst, hI, dbCut_encInfo, hR i]
    · rw [hst]; exact (ih i).1
    · rw [hst]; exact (ih i).2.1
    · rw [hst]; exact (ih i).2.2
    · intro p hp
      unfold absObs at hp
      rw [Multiset.mem_map] at hp
      obtain ⟨j, -, rfl⟩ := hp
      have hj : dbView (dbRun w info t j).2 = dbSt w info t j := rfl
      refine ⟨by rw [hj]; exact (ih j).2.1, ?_⟩
      rw [hj]
      rcases (hS w hw info hL t j).2.2.2 with ⟨h0, -⟩ | ⟨-, -, q, -, hq1, hqd, -⟩
      · omega
      · have := hdeg (dbRun w info t j).1
        omega

/-- **Records of `O(log n)` bits** for the run of `dbStep`. -/
theorem db_rec (hS : DbShape) : DbRec := by
  refine ⟨10000, ?_⟩
  intro w hw info hL t i
  have hL' := hL
  obtain ⟨-, hsz, hed, ⟨dg, hdg, hdeg, -, hdgn⟩, ⟨L, hLen, -, hLle⟩⟩ := hL'
  have hsn : instanceSize w = w.n := rfl
  have hR : ∀ j, dbR (info j) = instanceEdges w * Nat.log2 (instanceSize w) + 1 := by
    intro j; simp only [dbR, hsz j, hed j]
  rw [hsn] at hdgn hLle hR
  have hn : Nat.size w.n ≤ Nat.log2 w.n + 1 := Nat.size_le.2 Nat.lt_log2_self
  have hmS : Nat.size (instanceEdges w) ≤ 2 * Nat.log2 w.n + 2 :=
    le_trans (Nat.size_le_size (dbr_edges_le w)) (le_trans (nat_size_mul_le _ _) (by omega))
  -- the input record
  have hsizeS : Nat.size (info i).size ≤ Nat.log2 w.n + 1 := by rw [hsz i, hsn]; exact hn
  have hedS : Nat.size (info i).edges ≤ 2 * Nat.log2 w.n + 2 := by rw [hed i]; exact hmS
  have hdegS : Nat.size (info i).deg ≤ Nat.log2 w.n + 1 :=
    le_trans (Nat.size_le_size (le_of_lt (hdg i ▸ hdgn))) hn
  have hlen : (info i).len ≤ 4 * Nat.log2 w.n + 4 := hLen i ▸ hLle
  have hlenS : Nat.size (info i).len ≤ 4 * Nat.log2 w.n + 4 :=
    le_trans (nat_size_le_self _) hlen
  have hinfo : Nat.size (encInfo (info i)) ≤ 100 * Nat.log2 w.n + 132 := by
    unfold encInfo
    have e1 := size_pair_le (info i).deg (info i).len
    have e2 := size_pair_le (info i).edges (Nat.pair (info i).deg (info i).len)
    have e3 := size_pair_le (info i).size
      (Nat.pair (info i).edges (Nat.pair (info i).deg (info i).len))
    have e4 := size_pair_le (cond (info i).leader 1 0)
      (Nat.pair (info i).size (Nat.pair (info i).edges (Nat.pair (info i).deg (info i).len)))
    have e5 := dbr_size_cond (info i).leader
    omega
  rcases dbr_run_form w info t i with h | ⟨s, h⟩
  · show Nat.size (dbRun w info t i).2 ≤ _
    rw [h]; omega
  · show Nat.size (dbRun w info t i).2 ≤ _
    have hs : dbSt w info t i = s := by unfold dbSt; rw [h, dbView_dbCode]
    obtain ⟨hI, hC, -, hA⟩ := hS w hw info hL t i
    obtain ⟨hLev, hMx, hPar⟩ := dbr_run_bd hS w hw info hL _ hR t i
    rw [hs] at hI hC hA hLev hMx hPar
    rw [hR i] at hC
    -- the cutoff
    have hRS : Nat.size (instanceEdges w * Nat.log2 w.n + 1 + 2) ≤ 3 * Nat.log2 w.n + 6 := by
      have a1 := nat_size_mul_le (instanceEdges w) (Nat.log2 w.n)
      have a2 := nat_size_le_self (Nat.log2 w.n)
      have a3 := dbr_size_add (instanceEdges w * Nat.log2 w.n) 3
      have a4 := nat_size_le_self 3
      have e : instanceEdges w * Nat.log2 w.n + 1 + 2 = instanceEdges w * Nat.log2 w.n + 3 := by
        omega
      rw [e]
      omega
    have hlevS : Nat.size s.lev ≤ 3 * Nat.log2 w.n + 6 :=
      le_trans (Nat.size_le_size hLev) hRS
    have hmxS : Nat.size s.mx ≤ 3 * Nat.log2 w.n + 6 :=
      le_trans (Nat.size_le_size hMx) hRS
    have hclkS : Nat.size s.clk ≤ 3 * Nat.log2 w.n + 6 := by
      rw [hC]
      exact le_trans (Nat.size_le_size (le_trans (min_le_right _ _) (by omega))) hRS
    have hparS : Nat.size s.par ≤ Nat.log2 w.n + 1 :=
      le_trans (Nat.size_le_size hPar) hn
    have haway : s.away ≤ w.n := by
      rcases hA with ⟨h0, -⟩ | ⟨-, -, q, -, hq1, hqd, -⟩
      · omega
      · have := hdeg (dbRun w info t i).1
        omega
    have hawayS : Nat.size s.away ≤ Nat.log2 w.n + 1 := le_trans (Nat.size_le_size haway) hn
    have hinfoS : Nat.size s.info ≤ 100 * Nat.log2 w.n + 132 := by rw [hI]; exact hinfo
    rw [h]
    unfold dbCode
    have c1 := size_pair_le (cond s.stop 1 0) s.clk
    have c2 := size_pair_le s.mx (Nat.pair (cond s.stop 1 0) s.clk)
    have c3 := size_pair_le s.away (Nat.pair s.mx (Nat.pair (cond s.stop 1 0) s.clk))
    have c4 := size_pair_le s.par
      (Nat.pair s.away (Nat.pair s.mx (Nat.pair (cond s.stop 1 0) s.clk)))
    have c5 := size_pair_le s.lev (Nat.pair s.par
      (Nat.pair s.away (Nat.pair s.mx (Nat.pair (cond s.stop 1 0) s.clk))))
    have c6 := size_pair_le s.info (Nat.pair s.lev (Nat.pair s.par
      (Nat.pair s.away (Nat.pair s.mx (Nat.pair (cond s.stop 1 0) s.clk)))))
    have c7 := size_pair_le 2 (Nat.pair s.info (Nat.pair s.lev (Nat.pair s.par
      (Nat.pair s.away (Nat.pair s.mx (Nat.pair (cond s.stop 1 0) s.clk))))))
    have c8 := dbr_size_cond s.stop
    have c9 := nat_size_le_self 2
    omega

end MobilityMatters.Survey.BfsAgents.DispersedAbs
