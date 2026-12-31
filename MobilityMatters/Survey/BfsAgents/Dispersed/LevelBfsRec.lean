module

public import MobilityMatters.Survey.BfsAgents.Dispersed.LevelBfsDefs
public import MobilityMatters.Survey.BfsAgents.Dispersed.Shared.Helpers21
public import MobilityMatters.Survey.BfsAgents.Shared.DbrSizeAdd

@[expose] public section

/-!
# bfs-agents / dispersed: records of O(log n) bits (subtask of hub task 3008)

Proves `LvRec` (LevelBfsDefs.lean) from `LvShape` and `LvSound`: every record of the run has `O(log n)` bits.

Every record of the run is the input record `encInfo (info i)` or a record `lvCode s` of the rule
(`lv_rec_form`, by induction through the branches of `lvStep`), and `lvView (lvCode s) = s`
(`lvView_lvCode`). The components of the input record are `< n`, `≤ n²` or `≤ 4 log₂ n + 4`; by
`LvShape` and `LvSound` the components of a rule record are `≤ lvEnd + 1 = poly(n)`, `< n`, `≤ n` or
a bit. `size_pair_le` (Shared/Helpers21.lean) then gives `C log₂ n + C` bits with `C = 10000`.

| source | Lean name | status |
|---|---|---|
| [Chand2025Trees] Alg. 7, records of O(log n) bits | `lvRec_of` | PROVED (from `LvShape`, `LvSound`) |
| records are the input or `lvCode s` | `lv_rec_form`, `lvView_lvCode` | PROVED |
-/

namespace MobilityMatters.Survey.BfsAgents.DispersedAbs

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- Bit lengths add with one carry bit over a sum: `Nat.size (a + b) ≤ Nat.size a + Nat.size b + 1`. Used in `lvRec_of` to bound `lvEnd (encInfo x) + 1`, the largest level a rule record can carry. -/
theorem lvr_size_add (a b : ℕ) : Nat.size (a + b) ≤ Nat.size a + Nat.size b + 1 :=
  nat_size_add_le a b

/-- A Boolean flag costs one bit: `Nat.size (cond b 1 0) ≤ 1`. Charges the `leader` and `rst` flag fields of the encoded records in `lvRec_of`. -/
theorem lvr_size_cond (b : Bool) : Nat.size (cond b 1 0) ≤ 1 := by
  cases b <;> simp

theorem lvr_edges_le (w : GraphAgentInstance) : instanceEdges w ≤ w.n * w.n := by
  have h1 : instanceEdges w ≤ w.n.choose 2 := by
    unfold instanceEdges
    let _ := w.hAdj
    simpa using SimpleGraph.card_edgeFinset_le_card_choose_two (G := w.H)
  refine le_trans h1 ?_
  rw [Nat.choose_two_right]
  exact le_trans (Nat.div_le_self _ _) (Nat.mul_le_mul_left _ (Nat.sub_le _ _))

theorem lvr_fst_ite {α β : Type} (p : Prop) [Decidable p] (a b : α × β) :
    (if p then a else b).1 = if p then a.1 else b.1 := by
  split <;> rfl

/-- A step keeps the record or writes a rule record. -/
theorem lvStep_rec (d : ℕ) (arr : ℕ → ℕ) (l r : ℕ) (obs : Multiset (ℕ × ℕ)) :
    (lvStep d arr l r obs).1 = r ∨ ∃ s, (lvStep d arr l r obs).1 = lvCode s := by
  by_cases h1 : lvEnd (lvView r).info ≤ (lvView r).clk
  · left
    simp only [lvStep, h1, ite_true]
  · right
    simp only [lvStep, h1, ite_false, lvr_fst_ite]
    split
    · exact ⟨_, rfl⟩
    · split
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩

/-- Every record of the run is the input record or a rule record. -/
theorem lv_rec_form (w : GraphAgentInstance) (info : Fin w.team → LeaderInfo) (t : ℕ)
    (i : Fin w.team) :
    (lvRun w info t i).2 = encInfo (info i) ∨ ∃ s, (lvRun w info t i).2 = lvCode s := by
  induction t with
  | zero => exact Or.inl rfl
  | succ t ih =>
    have hr : (lvRun w info (t + 1) i).2 =
        (lvStep (w.G.degree (lvRun w info t i).1)
          (fun q => if h : q < w.D then (w.G.rev (lvRun w info t i).1 ⟨q, h⟩).val else 0)
          (w.labels i) (lvRun w info t i).2 (absObs w (lvRun w info t) i)).1 := rfl
    rcases lvStep_rec (w.G.degree (lvRun w info t i).1)
        (fun q => if h : q < w.D then (w.G.rev (lvRun w info t i).1 ⟨q, h⟩).val else 0)
        (w.labels i) (lvRun w info t i).2 (absObs w (lvRun w info t) i) with h | ⟨s, h⟩
    · rw [hr, h]; exact ih
    · rw [hr, h]; exact Or.inr ⟨s, rfl⟩

theorem lvEnd_encInfo (x : LeaderInfo) :
    lvEnd (encInfo x) = (4 * x.len + 4) * (2 * x.edges + 2) := by
  simp [lvEnd, lvPer, infoLen_encInfo, infoEdges_encInfo]

/-- Records of Alg. 7 have `O(log n)` bits. -/
theorem lvRec_of (hS : LvShape) (hD : LvSound) : LvRec := by
  refine ⟨10000, ?_⟩
  intro w hw info hL t i
  have hL' := hL
  obtain ⟨⟨i₀, hi₀, -⟩, hsz, hed, ⟨dg, hdg, hdeg, -, hdgn⟩, ⟨L, hLen, -, hLle⟩⟩ := hL'
  have hsn : instanceSize w = w.n := rfl
  rw [hsn] at hdgn hLle
  have hn : Nat.size w.n ≤ Nat.log2 w.n + 1 := Nat.size_le.2 Nat.lt_log2_self
  have hmS : Nat.size (instanceEdges w) ≤ 2 * Nat.log2 w.n + 2 :=
    le_trans (Nat.size_le_size (lvr_edges_le w)) (le_trans (nat_size_mul_le _ _) (by omega))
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
    have e5 := lvr_size_cond (info i).leader
    omega
  rcases lv_rec_form w info t i with h | ⟨s, h⟩
  · show Nat.size (lvRun w info t i).2 ≤ _
    rw [h]; omega
  · show Nat.size (lvRun w info t i).2 ≤ _
    have hs : lvSt w info t i = s := by unfold lvSt; rw [h, lvView_lvCode]
    obtain ⟨hI, hC, hP, hA⟩ := hS w hw info hL t i
    obtain ⟨-, hLev, hPar, -⟩ := hD w hw info hL i₀ hi₀ t i
    rw [hs] at hI hC hP hA hLev hPar
    -- the end round
    have hE := lvEnd_encInfo (info i)
    have hES : Nat.size (lvEnd (encInfo (info i))) ≤ 18 * Nat.log2 w.n + 27 := by
      rw [hE]
      have a1 := nat_size_mul_le (4 * (info i).len + 4) (2 * (info i).edges + 2)
      have a2 := nat_size_le_self (4 * (info i).len + 4)
      have a3 := lvr_size_add (2 * (info i).edges) 2
      have a4 := nat_size_mul_le 2 (info i).edges
      have a5 := nat_size_le_self 2
      omega
    have hlevS : Nat.size s.lev ≤ 18 * Nat.log2 w.n + 29 := by
      have b1 : s.lev ≤ lvEnd (encInfo (info i)) + 1 := le_trans hLev (by omega)
      have b2 := lvr_size_add (lvEnd (encInfo (info i))) 1
      have b3 := nat_size_le_self 1
      have b4 := Nat.size_le_size b1
      omega
    have hclkS : Nat.size s.clk ≤ 18 * Nat.log2 w.n + 27 := by
      rw [hC]; exact le_trans (Nat.size_le_size (min_le_right _ _)) hES
    have hparS : Nat.size s.par ≤ Nat.log2 w.n + 1 :=
      le_trans (Nat.size_le_size (le_of_lt hPar)) hn
    have hptrS : Nat.size s.ptr ≤ Nat.log2 w.n + 1 :=
      le_trans (Nat.size_le_size (le_trans hP (le_of_lt (hdg i ▸ hdgn)))) hn
    have haway : s.away ≤ w.n := by
      rcases hA with ⟨h0, -⟩ | ⟨-, -, -, q, -, hq1, hqd, -⟩
      · omega
      · have := hdeg (lvRun w info t i).1
        omega
    have hawayS : Nat.size s.away ≤ Nat.log2 w.n + 1 := le_trans (Nat.size_le_size haway) hn
    have hinfoS : Nat.size s.info ≤ 100 * Nat.log2 w.n + 132 := by rw [hI]; exact hinfo
    rw [h]
    unfold lvCode
    have c1 := size_pair_le s.away s.clk
    have c2 := size_pair_le (cond s.rst 1 0) (Nat.pair s.away s.clk)
    have c3 := size_pair_le s.ptr (Nat.pair (cond s.rst 1 0) (Nat.pair s.away s.clk))
    have c4 := size_pair_le s.par
      (Nat.pair s.ptr (Nat.pair (cond s.rst 1 0) (Nat.pair s.away s.clk)))
    have c5 := size_pair_le s.lev
      (Nat.pair s.par (Nat.pair s.ptr (Nat.pair (cond s.rst 1 0) (Nat.pair s.away s.clk))))
    have c6 := size_pair_le s.info (Nat.pair s.lev
      (Nat.pair s.par (Nat.pair s.ptr (Nat.pair (cond s.rst 1 0) (Nat.pair s.away s.clk)))))
    have c7 := size_pair_le 2 (Nat.pair s.info (Nat.pair s.lev
      (Nat.pair s.par (Nat.pair s.ptr (Nat.pair (cond s.rst 1 0) (Nat.pair s.away s.clk))))))
    have c8 := lvr_size_cond s.rst
    have c9 := nat_size_le_self 2
    omega

end MobilityMatters.Survey.BfsAgents.DispersedAbs
