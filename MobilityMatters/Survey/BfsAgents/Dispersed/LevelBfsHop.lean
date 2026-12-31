module

public import Mathlib.Data.Nat.Bitwise
public import MobilityMatters.Survey.BfsAgents.Shared.LhTestbitNe
public import MobilityMatters.Survey.BfsAgents.Dispersed.LevelBfsDefs
public import MobilityMatters.Survey.BfsAgents.Shared.LhBestPos
public import MobilityMatters.Survey.BfsAgents.Shared.LhArith
public import MobilityMatters.Survey.BfsAgents.Shared.DupLhReadPtr
public import MobilityMatters.Survey.BfsAgents.Dispersed.Shared.Helpers21

@[expose] public section

/-!
# bfs-agents / dispersed: one hop by Meeting with Neighbor (subtask of hub task 3008)

Proves `LvHop` (LevelBfsDefs.lean) from `LvShape` and `LvSound`: an agent with a level whose pointer is at a port toward agent `j` at the start of a slot gives `j` a level at most one more by the end of the slot ([Chand2025Trees] Alg. 1, Obs. 4.1).

Proof. The labels of `i` and `j` are distinct (unique identifiers; `i ≠ j` because a port leads
to an adjacent node) and below `2^L` (`LeaderPost`), so Meeting with Neighbor has a sub-slot
`s < 2L` where `i` moves and `j` stays (`lh_sep`, a copy of `meetMove_sep` of `Meeting.lean`).
In round `t₁ = P k + 2s` both are home (`LvShape`: visits only in odd rounds); the pointer of `i`
is still the slot's pointer `p` (`lh_inv`, shared with `LevelBfsSlot.lean` via `Shared/DupLhReadPtr.lean`),
so `i` leaves by port `p` (`lh_go`) and is on the start node of `j` in round `t₁ + 1` as a
visitor with a level `≤` its level at the slot start; `j` stays home (`lh_stay`), so in its next
step it reads the offer of `i` (`lh_read_le`) and gets a level `≤ lev_i + 1`. Levels never get
worse (`LvSound`), which carries this to the end of the slot.

| source | Lean name | status |
|---|---|---|
| Alg. 1 / Obs. 4.1: a sub-slot where `i` moves and `j` stays | `lh_testBit_ne`, `lh_sep` | PROVED |
| Alg. 7: records read back; reading; returning and home rounds | `lvView_lvCode`, `lh_read_fields`, `lh_read`, `lh_away`, `lh_home` | PROVED |
| pointer constant inside a slot; levels never get worse | `lh_inv`, `lh_mono` | PROVED |
| Alg. 7: a home agent whose bit is set leaves by its pointer; otherwise it stays | `lh_go`, `lh_stay` | PROVED |
| Alg. 7: reading a visitor's offer | `lh_read_le` | PROVED |
| one hop | `lvHop_of` | PROVED |
-/

namespace MobilityMatters.Survey.BfsAgents.DispersedAbs

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- Two distinct labels below `2^L` differ in some bit `i < L` (copy of `Meeting.lean`). -/
theorem lh_testBit_ne {L a b : ℕ} (hab : a ≠ b) (ha : a < 2 ^ L) (hb : b < 2 ^ L) :
    ∃ i < L, a.testBit i ≠ b.testBit i :=
  nat_testBit_ne_lt hab ha hb

/-- [Chand2025Trees] Alg. 1 (copy of `meetMove_sep`, `Meeting.lean`). -/
theorem lh_sep {L a b : ℕ} (hab : a ≠ b) (ha : a < 2 ^ L) (hb : b < 2 ^ L) :
    ∃ s < 2 * L, meetMove L a s = true ∧ meetMove L b s = false := by
  obtain ⟨i, hi, hne⟩ := lh_testBit_ne hab ha hb
  cases hA : a.testBit i with
  | true =>
    have hB : b.testBit i = false := by
      rw [hA] at hne; cases h : b.testBit i <;> simp_all
    exact ⟨i, by omega, by simp [meetMove, hi, hA], by simp [meetMove, hi, hB]⟩
  | false =>
    have hB : b.testBit i = true := by
      rw [hA] at hne; cases h : b.testBit i <;> simp_all
    refine ⟨L + i, by omega, ?_, ?_⟩
    · simp [meetMove, hA, show ¬ L + i < L by omega]
    · simp [meetMove, hB, show ¬ L + i < L by omega]

/-- Reading the visitors changes only the level, the parent port and the restart flag. -/
theorem lh_read_fields (s : LvState) (obs : Multiset (ℕ × ℕ)) :
    (lvRead s obs).info = s.info ∧ (lvRead s obs).ptr = s.ptr ∧
      (lvRead s obs).away = s.away ∧ (lvRead s obs).clk = s.clk := by
  unfold lvRead
  split
  · split_ifs <;> simp
  · simp


/-- Reading the visitors keeps the pointer. -/
theorem lh_read_ptr (s : LvState) (obs : Multiset (ℕ × ℕ)) : (lvRead s obs).ptr = s.ptr := lv_read_ptr s obs
/-- Every offered level is at least `1`. -/
theorem lh_best_pos (obs : Multiset (ℕ × ℕ)) (k : ℕ) (h : lvBest obs = some k) : k ≠ 0 :=
  lvBest_ne_zero obs k h

/-- A reading keeps the state, or sets a strictly better nonzero level and the restart flag. -/
theorem lh_read (s : LvState) (obs : Multiset (ℕ × ℕ)) :
    lvRead s obs = s ∨ ((lvRead s obs).lev ≠ 0 ∧ (s.lev = 0 ∨ (lvRead s obs).lev < s.lev) ∧
      (lvRead s obs).rst = true) := lv_read s obs
/-- A returning round keeps the level, the pointer and the flag. -/
theorem lh_away (d : ℕ) (arr : ℕ → ℕ) (l r : ℕ) (obs : Multiset (ℕ × ℕ))
    (h1 : ¬ lvEnd (lvView r).info ≤ (lvView r).clk) (h2 : (lvView r).away ≠ 0) :
    (lvView (lvStep d arr l r obs).1).lev = (lvView r).lev ∧
    (lvView (lvStep d arr l r obs).1).ptr = (lvView r).ptr ∧
    (lvView (lvStep d arr l r obs).1).rst = (lvView r).rst := lv_away d arr l r obs h1 h2
/-- A home round: the level is read, and only the last round of a slot moves the pointer and
clears the flag. -/
theorem lh_home (d : ℕ) (arr : ℕ → ℕ) (l r : ℕ) (obs : Multiset (ℕ × ℕ))
    (h1 : ¬ lvEnd (lvView r).info ≤ (lvView r).clk) (h2 : (lvView r).away = 0) :
    (lvView (lvStep d arr l r obs).1).lev = (lvRead (lvView r) obs).lev ∧
    (lvView (lvStep d arr l r obs).1).ptr =
      (if (lvView r).clk % lvPer (lvView r).info = lvPer (lvView r).info - 1 then
        (if (lvRead (lvView r) obs).rst then 0 else
          min ((lvRead (lvView r) obs).ptr + 1) (infoDeg (lvView r).info))
      else (lvRead (lvView r) obs).ptr) ∧
    (lvView (lvStep d arr l r obs).1).rst =
      (if (lvView r).clk % lvPer (lvView r).info = lvPer (lvView r).info - 1 then false
      else (lvRead (lvView r) obs).rst) := lv_home d arr l r obs h1 h2
/-- "`y` is at least as good a level as `x`" (`0` = no level is the worst). -/
def lhBetter (x y : ℕ) : Prop := x = 0 ∨ (y ≠ 0 ∧ y ≤ x)

/-- `lhBetter` is transitive: if `y` is at least as good a level as `x` and `z` at least as good as `y`, then `z` is at least as good as `x`. -/
theorem lhBetter_trans {x y z : ℕ} (h1 : lhBetter x y) (h2 : lhBetter y z) :
    lhBetter x z := lvBetter_trans h1 h2
/-- A strict improvement of a level that is at least as good as `b` differs from `b`. -/
theorem lh_adopt_ne {b x y : ℕ} (hR : lhBetter b x) (hy : y ≠ 0) (hlt : x = 0 ∨ y < x) :
    y ≠ b := lv_adopt_ne hR hy hlt
/-- The state of agent `i` after round `t` is the view of the state returned by one `lvStep` on the round-`t` record, for some degree, return-port table, label and observation multiset (true by definition). -/
theorem lh_next (w : GraphAgentInstance) (info : Fin w.team → LeaderInfo) (t : ℕ)
    (i : Fin w.team) : ∃ d arr l obs,
      lvSt w info (t + 1) i = lvView (lvStep d arr l (lvRun w info t i).2 obs).1 := lv_next w info t i
/-- Levels never get worse. -/
theorem lh_mono (hD : LvSound) {w : GraphAgentInstance} (hw : Admitted w)
    {info : Fin w.team → LeaderInfo} (hpost : LeaderPost w info) (i : Fin w.team) (a b : ℕ)
    (hab : a ≤ b) : lhBetter (lvSt w info a i).lev (lvSt w info b i).lev := lv_mono hD hw hpost i a b hab
/-- Arithmetic of slot boundaries for a positive slot length `P`: either `t + 1` is a multiple of `P` (so `t` is the last round of a slot and `P * ((t + 1) / P) = t + 1`), or it is not and `t + 1` lies in the same slot as `t`. -/
theorem lh_arith (t P : ℕ) (hP : 0 < P) :
    ((t + 1) % P = 0 ∧ t % P = P - 1 ∧ P * ((t + 1) / P) = t + 1) ∨
      ((t + 1) % P ≠ 0 ∧ t % P ≠ P - 1 ∧ (t + 1) / P = t / P) :=
  slotBoundary_cases t P hP

/-- Inside a slot the pointer is the pointer at the slot start, and the restart flag says
whether the level differs from the level at the slot start. -/
theorem lh_inv (hS : LvShape) (hD : LvSound) {w : GraphAgentInstance} (hw : Admitted w)
    {info : Fin w.team → LeaderInfo} (hpost : LeaderPost w info) (i : Fin w.team) :
    ∀ t, t ≤ lvEnd (encInfo (info i)) →
      (lvSt w info t i).rst = decide ((lvSt w info t i).lev ≠
          (lvSt w info (lvPer (encInfo (info i)) * (t / lvPer (encInfo (info i)))) i).lev) ∧
      (lvSt w info t i).ptr =
        (lvSt w info (lvPer (encInfo (info i)) * (t / lvPer (encInfo (info i)))) i).ptr := lv_inv hS hD hw hpost i
/-- A home agent whose bit is set in an even sub-slot round leaves by its pointer. -/
theorem lh_go (d : ℕ) (arr : ℕ → ℕ) (l r : ℕ) (obs : Multiset (ℕ × ℕ))
    (h1 : ¬ lvEnd (lvView r).info ≤ (lvView r).clk) (h2 : (lvView r).away = 0)
    (he : (lvView r).clk % lvPer (lvView r).info % 2 = 0)
    (hs : (lvView r).clk % lvPer (lvView r).info / 2 < 2 * infoLen (lvView r).info)
    (hp : (lvView r).ptr < d)
    (hm : meetMove (infoLen (lvView r).info) l ((lvView r).clk % lvPer (lvView r).info / 2) = true) :
    (lvStep d arr l r obs).2 = some (lvView r).ptr ∧
      (lvView (lvStep d arr l r obs).1).away = arr (lvView r).ptr + 1 := by
  obtain ⟨-, hrp, -, -⟩ := lh_read_fields (lvView r) obs
  have hp' : (lvRead (lvView r) obs).ptr < d := hrp ▸ hp
  simp only [lvStep, h1, h2, ne_eq, not_true_eq_false, ↓reduceIte, he, hs, hp', hm,
    decide_true, Bool.and_self]
  split_ifs <;> simp [lvView_lvCode, hrp]

/-- A home agent whose bit is clear stays home. -/
theorem lh_stay (d : ℕ) (arr : ℕ → ℕ) (l r : ℕ) (obs : Multiset (ℕ × ℕ))
    (h1 : ¬ lvEnd (lvView r).info ≤ (lvView r).clk) (h2 : (lvView r).away = 0)
    (hm : meetMove (infoLen (lvView r).info) l ((lvView r).clk % lvPer (lvView r).info / 2) = false) :
    (lvStep d arr l r obs).2 = none ∧ (lvView (lvStep d arr l r obs).1).away = 0 := by
  obtain ⟨-, -, hra, -⟩ := lh_read_fields (lvView r) obs
  simp only [lvStep, h1, h2, ne_eq, not_true_eq_false, ↓reduceIte, hm, Bool.and_false,
    Bool.false_eq_true]
  split_ifs <;> simp [lvView_lvCode, hra, h2]

/-- Reading a visitor with a level gives a level at most one more than the visitor's. -/
theorem lh_read_le (s : LvState) (obs : Multiset (ℕ × ℕ)) (x : ℕ × ℕ) (hx : x ∈ obs)
    (ha : (lvView x.2).away ≠ 0) (hl : (lvView x.2).lev ≠ 0) :
    (lvRead s obs).lev ≠ 0 ∧ (lvRead s obs).lev ≤ (lvView x.2).lev + 1 := by
  have hc : ((lvView x.2).lev + 1, (lvView x.2).away - 1) ∈ lvCands obs := by
    rw [lvCands, Multiset.mem_filterMap]
    exact ⟨x, hx, by rw [ite_eq_left ⟨ha, hl⟩]⟩
  have hb : lvBest obs ≤ (((lvView x.2).lev + 1 : ℕ) : WithTop ℕ) := by
    unfold lvBest
    exact Multiset.inf_le (Multiset.mem_map.mpr ⟨_, hc, rfl⟩)
  unfold lvRead
  split
  · rename_i k hk
    have hk' : k ≤ (lvView x.2).lev + 1 := by
      rw [hk] at hb; exact WithTop.coe_le_coe.mp hb
    have hk0 := lh_best_pos obs k hk
    split_ifs with h
    · exact ⟨hk0, hk'⟩
    · push Not at h; exact ⟨h.1, by omega⟩
  · rename_i hk
    rw [hk] at hb
    exact absurd hb (WithTop.not_top_le_coe _)

/-- The step taken by agent `i` in round `t` of `lvRun`. -/
def lhOut (w : GraphAgentInstance) (info : Fin w.team → LeaderInfo) (t : ℕ) (i : Fin w.team) :
    ℕ × Option ℕ :=
  lvStep (w.G.degree (lvRun w info t i).1)
    (fun q => if h : q < w.D then (w.G.rev (lvRun w info t i).1 ⟨q, h⟩).val else 0)
    (w.labels i) (lvRun w info t i).2 (absObs w (lvRun w info t) i)

/-- The state of agent `i` in round `t + 1` is the view of the state produced by its step `lhOut` in round `t` (true by definition). -/
theorem lh_st_succ (w : GraphAgentInstance) (info : Fin w.team → LeaderInfo) (t : ℕ)
    (i : Fin w.team) : lvSt w info (t + 1) i = lvView (lhOut w info t i).1 := rfl

/-- If the step of agent `i` in round `t` is a move by port `q`, with `q` below the port bound `w.D` and below the degree of its current node, then in round `t + 1` the agent is on the neighbour of its current node through port `q`. -/
theorem lh_pos_some (w : GraphAgentInstance) (info : Fin w.team → LeaderInfo) (t : ℕ)
    (i : Fin w.team) (q : ℕ) (h : (lhOut w info t i).2 = some q) (hq : q < w.D)
    (hd : q < w.G.degree (lvRun w info t i).1) :
    (lvRun w info (t + 1) i).1 = w.G.nbr (lvRun w info t i).1 ⟨q, hq⟩ := by
  change (match (lhOut w info t i).2 with
    | some q => if h : q < w.D ∧ q < w.G.degree (lvRun w info t i).1 then
        w.G.nbr (lvRun w info t i).1 ⟨q, h.1⟩ else (lvRun w info t i).1
    | none => (lvRun w info t i).1) = _
  rw [h]
  dsimp only
  rw [dite_eq_left ⟨hq, hd⟩]

/-- If the step of agent `i` in round `t` is no move, the agent is on the same node in round `t + 1`. -/
theorem lh_pos_none (w : GraphAgentInstance) (info : Fin w.team → LeaderInfo) (t : ℕ)
    (i : Fin w.team) (h : (lhOut w info t i).2 = none) :
    (lvRun w info (t + 1) i).1 = (lvRun w info t i).1 := by
  change (match (lhOut w info t i).2 with
    | some q => if h : q < w.D ∧ q < w.G.degree (lvRun w info t i).1 then
        w.G.nbr (lvRun w info t i).1 ⟨q, h.1⟩ else (lvRun w info t i).1
    | none => (lvRun w info t i).1) = _
  rw [h]

/-- One hop of Alg. 7 through Meeting with Neighbor. -/
theorem lvHop_of (hS : LvShape) (hD : LvSound) : LvHop := by
  intro w hw info hpost i j p k hpd hnb hk hlev hptr
  obtain ⟨L, hlen, hlab, -⟩ := hpost.2.2.2.2
  have hedges := hpost.2.2.1
  have hPi : lvPer (encInfo (info i)) = 4 * L + 4 := by rw [lvPer, infoLen_encInfo, hlen]
  have hPj : lvPer (encInfo (info j)) = 4 * L + 4 := by rw [lvPer, infoLen_encInfo, hlen]
  have hLi : infoLen (encInfo (info i)) = L := by rw [infoLen_encInfo, hlen]
  have hLj : infoLen (encInfo (info j)) = L := by rw [infoLen_encInfo, hlen]
  have hEj : lvEnd (encInfo (info j)) = lvEnd (encInfo (info i)) := by
    unfold lvEnd
    rw [infoEdges_encInfo, infoEdges_encInfo, hedges i, hedges j, lvPer, lvPer,
      infoLen_encInfo, infoLen_encInfo, hlen, hlen]
  -- `i ≠ j` and distinct labels
  have hadj : w.H.Adj (w.start i) (w.start j) := (w.compat _ _).mpr ⟨p, hpd, hnb⟩
  have hij : i ≠ j := by
    rintro rfl
    exact hadj.ne rfl
  have hinj : Function.Injective w.labels := hw.1.2.1
  obtain ⟨s, hs, hmi, hmj⟩ := lh_sep (fun h => hij (hinj h)) (hlab i) (hlab j)
  -- the round `t₁ = P k + 2 s`
  set N := lvEnd (encInfo (info i)) with hN
  rw [hPi] at hk hlev hptr ⊢
  obtain ⟨t1, ht1⟩ : ∃ t1, t1 = (4 * L + 4) * k + 2 * s := ⟨_, rfl⟩
  have hkN : (4 * L + 4) * k + (4 * L + 4) ≤ N := by rw [← Nat.mul_succ]; exact hk
  have ht1N : t1 + 2 < N := by omega
  have ht1mod : t1 % (4 * L + 4) = 2 * s := by
    rw [ht1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have ht1div : t1 / (4 * L + 4) = k := by
    rw [ht1, Nat.add_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega),
      Nat.zero_add]
  have ht1par : t1 % 2 = 0 := by
    have hdv : 2 ∣ 4 * L + 4 := ⟨2 * L + 2, by ring⟩
    rw [← Nat.mod_mod_of_dvd t1 hdv, ht1mod]; omega
  -- agent `i` in round `t₁`: home, pointer `p`, a level
  obtain ⟨hinfo_i, hclk_i, -, hpos_i⟩ := hS w hw info hpost t1 i
  rw [min_eq_left (by omega : t1 ≤ N)] at hclk_i
  obtain ⟨haway_i, hposi⟩ : (lvSt w info t1 i).away = 0 ∧ (lvRun w info t1 i).1 = w.start i := by
    rcases hpos_i with h | ⟨h, -⟩
    · exact h
    · omega
  have hptr1 : (lvSt w info t1 i).ptr = p.val := by
    have h := (lh_inv hS hD hw hpost i t1 (by omega)).2
    rw [hPi, ht1div] at h
    rw [h, hptr]
  have hgo := lh_go (w.G.degree (lvRun w info t1 i).1)
    (fun q => if h : q < w.D then (w.G.rev (lvRun w info t1 i).1 ⟨q, h⟩).val else 0)
    (w.labels i) (lvRun w info t1 i).2 (absObs w (lvRun w info t1) i)
    (by change ¬ lvEnd (lvSt w info t1 i).info ≤ (lvSt w info t1 i).clk
        rw [hinfo_i, hclk_i]; omega)
    haway_i
    (by change (lvSt w info t1 i).clk % lvPer (lvSt w info t1 i).info % 2 = 0
        rw [hinfo_i, hclk_i, hPi, ht1mod]; omega)
    (by change (lvSt w info t1 i).clk % lvPer (lvSt w info t1 i).info / 2 <
          2 * infoLen (lvSt w info t1 i).info
        rw [hinfo_i, hclk_i, hPi, ht1mod, hLi]; omega)
    (by change (lvSt w info t1 i).ptr < _
        rw [hptr1, hposi]; exact hpd)
    (by change meetMove (infoLen (lvSt w info t1 i).info) (w.labels i)
          ((lvSt w info t1 i).clk % lvPer (lvSt w info t1 i).info / 2) = true
        rw [hinfo_i, hclk_i, hPi, ht1mod, hLi, show 2 * s / 2 = s by omega]; exact hmi)
  have hgo1 : (lhOut w info t1 i).2 = some p.val := by
    rw [← hptr1]; exact hgo.1
  have hpos1 : (lvRun w info (t1 + 1) i).1 = w.start j := by
    rw [lh_pos_some w info t1 i p.val hgo1 p.isLt (by rw [hposi]; exact hpd)]
    rw [← hnb]
    congr 1
  have haway1 : (lvSt w info (t1 + 1) i).away ≠ 0 := by
    rw [lh_st_succ]
    change (lvView (lvStep _ _ _ _ _).1).away ≠ 0
    rw [hgo.2]; omega
  have hlev1 : (lvSt w info (t1 + 1) i).lev ≠ 0 ∧
      (lvSt w info (t1 + 1) i).lev ≤ (lvSt w info ((4 * L + 4) * k) i).lev := by
    have h := lh_mono hD hw hpost i ((4 * L + 4) * k) (t1 + 1) (by omega)
    unfold lhBetter at h
    omega
  -- agent `j` in round `t₁`: home, its bit clear, it stays
  obtain ⟨hinfo_j, hclk_j, -, hpos_j⟩ := hS w hw info hpost t1 j
  rw [hEj, min_eq_left (by omega : t1 ≤ N)] at hclk_j
  obtain ⟨haway_j, hposj⟩ : (lvSt w info t1 j).away = 0 ∧ (lvRun w info t1 j).1 = w.start j := by
    rcases hpos_j with h | ⟨h, -⟩
    · exact h
    · omega
  have hstay := lh_stay (w.G.degree (lvRun w info t1 j).1)
    (fun q => if h : q < w.D then (w.G.rev (lvRun w info t1 j).1 ⟨q, h⟩).val else 0)
    (w.labels j) (lvRun w info t1 j).2 (absObs w (lvRun w info t1) j)
    (by change ¬ lvEnd (lvSt w info t1 j).info ≤ (lvSt w info t1 j).clk
        rw [hinfo_j, hclk_j, hEj]; omega)
    haway_j
    (by change meetMove (infoLen (lvSt w info t1 j).info) (w.labels j)
          ((lvSt w info t1 j).clk % lvPer (lvSt w info t1 j).info / 2) = false
        rw [hinfo_j, hclk_j, hPj, ht1mod, hLj, show 2 * s / 2 = s by omega]; exact hmj)
  have hposj1 : (lvRun w info (t1 + 1) j).1 = w.start j := by
    rw [lh_pos_none w info t1 j hstay.1, hposj]
  have hawayj1 : (lvSt w info (t1 + 1) j).away = 0 := by
    rw [lh_st_succ]; exact hstay.2
  -- agent `j` in round `t₁ + 1` reads the offer of `i`
  obtain ⟨hinfo_j1, hclk_j1, -, -⟩ := hS w hw info hpost (t1 + 1) j
  rw [hEj, min_eq_left (by omega : t1 + 1 ≤ N)] at hclk_j1
  have hmem : (w.labels i, (lvRun w info (t1 + 1) i).2) ∈ absObs w (lvRun w info (t1 + 1)) j := by
    unfold absObs
    refine Multiset.mem_map.mpr ⟨i, Finset.mem_val.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hij, ?_⟩), rfl⟩
    rw [hpos1, hposj1]
  have hread := lh_read_le (lvSt w info (t1 + 1) j) _ _ hmem haway1 hlev1.1
  have hj2 : (lvSt w info (t1 + 1 + 1) j).lev = (lvRead (lvSt w info (t1 + 1) j)
      (absObs w (lvRun w info (t1 + 1)) j)).lev := by
    rw [lh_st_succ]
    exact (lh_home _ _ _ _ _ (by change ¬ lvEnd (lvSt w info (t1 + 1) j).info ≤
        (lvSt w info (t1 + 1) j).clk
                                 rw [hinfo_j1, hclk_j1, hEj]; omega) hawayj1).1
  have hlevj : (lvSt w info (t1 + 1 + 1) j).lev ≠ 0 ∧
      (lvSt w info (t1 + 1 + 1) j).lev ≤ (lvSt w info ((4 * L + 4) * k) i).lev + 1 := by
    rw [hj2]
    exact ⟨hread.1, hread.2.trans (by have := hlev1.2; change (lvSt w info (t1 + 1) i).lev + 1 ≤ _; omega)⟩
  have hm := lh_mono hD hw hpost j (t1 + 1 + 1) ((4 * L + 4) * (k + 1)) (by rw [Nat.mul_succ]; omega)
  unfold lhBetter at hm
  omega

end MobilityMatters.Survey.BfsAgents.DispersedAbs

