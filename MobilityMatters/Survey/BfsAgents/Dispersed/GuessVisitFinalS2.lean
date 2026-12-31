module

public import MobilityMatters.Survey.BfsAgents.Dispersed.GuessVisitDefs
public import MobilityMatters.Survey.BfsAgents.Dispersed.GuessVisitStamp

@[expose] public section

/-!
# bfs-agents / dispersed: stage S2 of the last gvProg phase keeps every agent closed (GuessVisitFinalS2.lean, gvFin_s2) (piece of hub task 3178)

Proves `gvFin_s2`: when every agent is stamped `ph + 1` with one common fragment id and `lopen = false` at offset `T`, the meeting stage `S2` keeps `lopen = false` and the stamp, id, depth, parent and decision stamp of every agent, up to offset `E2`.

Proof: one round of `S2` leaves the state of every agent unchanged except the clock
(`gvFinS2_round`: the degree is at most `K`, the agent is stamped and closed, and any host is
stamped `ph + 1` with the common id and a fitting label), then induction on the offset
(`gvFinS2_iter`).

| source | Lean name | status |
|---|---|---|
| [Chand2025Trees] Alg. 1 (Meeting with Neighbor) in S2 | `gvFin_s2` | PROVED |
-/

namespace MobilityMatters.Survey.BfsAgents.DispersedAbs

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- A host of the meeting node is some agent's label and record. -/
theorem gvFinS2_host (w : GraphAgentInstance) (s : Fin w.team → ℕ) (i : Fin w.team)
    (h : ℕ × ℕ) (hh : gvHost (vObs gvProg w s i) = some h) :
    ∃ j, h = (w.labels j, s j) := by
  unfold gvHost at hh
  have hmem := List.mem_of_mem_head? hh
  rw [Multiset.mem_toList, Multiset.mem_map] at hmem
  obtain ⟨o, ho, rfl⟩ := hmem
  rw [Multiset.mem_filter] at ho
  obtain ⟨ho, -⟩ := ho
  unfold vObs at ho
  rw [Multiset.mem_map] at ho
  obtain ⟨j, -, rfl⟩ := ho
  exact ⟨j, rfl⟩

/-- `gvS2` keeps a closed, stamped agent of degree `≤ K` whose hosts are all fitting, stamped and
of its fragment. -/
theorem gvFinS2_s2 (d l : ℕ) (x : GvState) (st p : ℕ) (me : Option ℕ)
    (obs : Multiset (ℕ × ℕ × Option ℕ))
    (hd : d ≤ gvK x.L x.B) (hlo : x.lopen = false) (hst : x.fst = st)
    (hobs : ∀ h, gvHost obs = some h →
      h.1 < 2 ^ x.L ∧ (gvView h.2).fst = st ∧ (gvView h.2).fid = x.fid) :
    gvS2 d l x st p me obs = x := by
  have e : { x with lopen := x.lopen || decide (gvK x.L x.B < d) || decide (x.fst ≠ st) } = x := by
    have : (x.lopen || decide (gvK x.L x.B < d) || decide (x.fst ≠ st)) = x.lopen := by
      simp [hlo, hst, Nat.not_lt.mpr hd]
    rw [this]
  unfold gvS2
  simp only []
  split
  · rename_i h hh
    obtain ⟨h1, h2, h3⟩ := hobs h hh
    rw [ite_eq_left h1, ite_eq_left ⟨h2, hst, h3⟩, e]
  · exact e

/-- One round of `S2` in the last phase: the state is kept, the clock advances. -/
theorem gvFinS2_round (w : GraphAgentInstance) (L B : ℕ) (hfits : Fits w L)
    (hK : maxDeg w ≤ gvK L B) (hfit : gvFit L B) (ph : ℕ) (hph : ph < gvP B) (k c : ℕ)
    (hk1 : k / gvPhi B = ph) (hk2 : gvT B ≤ k % gvPhi B) (hk3 : k % gvPhi B < gvE2 L B)
    (hinv : ∀ i : Fin w.team,
      (gvSt w L B k i).ok = false ∧ (gvSt w L B k i).L = L ∧ (gvSt w L B k i).B = B ∧
      (gvSt w L B k i).clk = k ∧ (gvSt w L B k i).fst = ph + 1 ∧
      (gvSt w L B k i).lopen = false ∧ (gvSt w L B k i).fid = c)
    (i : Fin w.team) :
    gvSt w L B (k + 1) i = { gvSt w L B k i with clk := k + 1 } := by
  obtain ⟨hok, hL', hB', hclk, hfst, hlo, hfid⟩ := hinv i
  have hl : w.labels i < 2 ^ (gvSt w L B k i).L := by rw [hL']; exact hfits i
  have hon : gvOn (gvSt w L B k i) = true := by
    unfold gvOn
    rw [hL', hB', hclk, hk1]
    simp [hfit, hph]
  have hs : gvStage (w.G.degree (w.start i)) (w.labels i) (gvSt w L B k i)
      (vArr gvProg w (gvRun w L B k) i) (vObs gvProg w (gvRun w L B k) i) = gvSt w L B k i := by
    unfold gvStage
    rw [hB', hL', hclk, ite_eq_right (Nat.not_lt.mpr hk2), ite_eq_left hk3, hk1]
    apply gvFinS2_s2
    · rw [hL', hB']
      exact le_trans (Finset.le_sup (f := fun v => w.G.degree v) (Finset.mem_univ _)) hK
    · exact hlo
    · exact hfst
    · intro h hh
      obtain ⟨j, rfl⟩ := gvFinS2_host w _ i h hh
      obtain ⟨-, -, -, -, hfstj, -, hfidj⟩ := hinv j
      refine ⟨by rw [hL']; exact hfits j, hfstj, ?_⟩
      show (gvSt w L B k j).fid = (gvSt w L B k i).fid
      rw [hfidj, hfid]
  rw [gvStamp_st_succ, ite_eq_left ⟨hl, hok⟩, ite_eq_left hon, hs, hclk]

/-- `S2` of the last phase, by induction on the offset. -/
theorem gvFinS2_iter (w : GraphAgentInstance) (L B : ℕ) (hfits : Fits w L)
    (hK : maxDeg w ≤ gvK L B) (hfit : gvFit L B) (ph : ℕ) (hph : ph < gvP B) (c : ℕ)
    (h1 : ∀ i : Fin w.team,
      (gvSt w L B (ph * gvPhi B + gvT B) i).ok = false ∧
      (gvSt w L B (ph * gvPhi B + gvT B) i).L = L ∧
      (gvSt w L B (ph * gvPhi B + gvT B) i).B = B ∧
      (gvSt w L B (ph * gvPhi B + gvT B) i).clk = ph * gvPhi B + gvT B ∧
      (gvSt w L B (ph * gvPhi B + gvT B) i).fst = ph + 1 ∧
      (gvSt w L B (ph * gvPhi B + gvT B) i).lopen = false ∧
      (gvSt w L B (ph * gvPhi B + gvT B) i).fid = c) :
    ∀ t, t ≤ 2 * L * gvK L B → ∀ i : Fin w.team,
      gvSt w L B (ph * gvPhi B + gvT B + t) i =
        { gvSt w L B (ph * gvPhi B + gvT B) i with clk := ph * gvPhi B + gvT B + t } := by
  have hE : gvE5 L B < gvPhi B := hfit
  have hΦ : 0 < gvPhi B := by omega
  have hE25 : gvE2 L B ≤ gvE5 L B := by unfold gvE5 gvE4 gvE3; omega
  intro t
  induction t with
  | zero =>
    intro _ i
    have hc := (h1 i).2.2.2.1
    rw [Nat.add_zero]
    revert hc
    generalize gvSt w L B (ph * gvPhi B + gvT B) i = x
    intro hc
    rw [← hc]
  | succ t ih =>
    intro ht i
    have ih' := ih (by omega)
    have hdm : (ph * gvPhi B + gvT B + t) / gvPhi B = ph ∧
        (ph * gvPhi B + gvT B + t) % gvPhi B = gvT B + t := by
      rw [Nat.div_mod_unique hΦ]
      constructor
      · rw [Nat.mul_comm]; omega
      · unfold gvE2 at hE25; omega
    rw [← Nat.add_assoc, gvFinS2_round w L B hfits hK hfit ph hph _ c hdm.1 (by omega)
      (by rw [hdm.2]; unfold gvE2; omega)]
    · rw [ih' i]
    · intro j
      rw [ih' j]
      obtain ⟨a1, a2, a3, -, a5, a6, a7⟩ := h1 j
      exact ⟨a1, a2, a3, rfl, a5, a6, a7⟩

/-- Stage `S2` of the last phase: one fragment, no agent opens. -/
theorem gvFin_s2 (w : GraphAgentInstance) (hw : Admitted w) (L B : ℕ) (hL : 0 < L)
    (hfits : Fits w L) (hK : maxDeg w ≤ gvK L B) (hT : 2 * w.n + 2 ≤ gvT B) (hfit : gvFit L B)
    (ph : ℕ) (hph : ph < gvP B)
    (h1 : ∀ i : Fin w.team,
      (gvSt w L B (ph * gvPhi B + gvT B) i).ok = false ∧
      (gvSt w L B (ph * gvPhi B + gvT B) i).L = L ∧
      (gvSt w L B (ph * gvPhi B + gvT B) i).B = B ∧
      (gvSt w L B (ph * gvPhi B + gvT B) i).clk = ph * gvPhi B + gvT B ∧
      (gvSt w L B (ph * gvPhi B + gvT B) i).fst = ph + 1 ∧
      (gvSt w L B (ph * gvPhi B + gvT B) i).lopen = false)
    (hid : ∀ i j : Fin w.team,
      (gvSt w L B (ph * gvPhi B + gvT B) i).fid = (gvSt w L B (ph * gvPhi B + gvT B) j).fid)
    (i : Fin w.team) :
    (gvSt w L B (ph * gvPhi B + gvE2 L B) i).ok = false ∧
    (gvSt w L B (ph * gvPhi B + gvE2 L B) i).L = L ∧
    (gvSt w L B (ph * gvPhi B + gvE2 L B) i).B = B ∧
    (gvSt w L B (ph * gvPhi B + gvE2 L B) i).clk = ph * gvPhi B + gvE2 L B ∧
    (gvSt w L B (ph * gvPhi B + gvE2 L B) i).fst = ph + 1 ∧
    (gvSt w L B (ph * gvPhi B + gvE2 L B) i).dst = (gvSt w L B (ph * gvPhi B + gvT B) i).dst ∧
    (gvSt w L B (ph * gvPhi B + gvE2 L B) i).par = (gvSt w L B (ph * gvPhi B + gvT B) i).par ∧
    (gvSt w L B (ph * gvPhi B + gvE2 L B) i).dep = (gvSt w L B (ph * gvPhi B + gvT B) i).dep ∧
    (gvSt w L B (ph * gvPhi B + gvE2 L B) i).lopen = false := by
  -- `hw`, `hL`, `hT` are part of the fixed statement and not needed here
  have _ := And.intro hw (And.intro hL hT)
  have hit := gvFinS2_iter w L B hfits hK hfit ph hph
    (gvSt w L B (ph * gvPhi B + gvT B) i).fid
    (fun j => ⟨(h1 j).1, (h1 j).2.1, (h1 j).2.2.1, (h1 j).2.2.2.1, (h1 j).2.2.2.2.1,
      (h1 j).2.2.2.2.2, hid j i⟩) (2 * L * gvK L B) le_rfl i
  have he : ph * gvPhi B + gvE2 L B = ph * gvPhi B + gvT B + 2 * L * gvK L B := by
    unfold gvE2; omega
  rw [he, hit]
  obtain ⟨a1, a2, a3, -, a5, a6⟩ := h1 i
  exact ⟨a1, a2, a3, rfl, a5, rfl, rfl, rfl, a6⟩

end MobilityMatters.Survey.BfsAgents.DispersedAbs
