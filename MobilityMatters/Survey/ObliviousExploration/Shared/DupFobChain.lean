module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpFixedData
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpFixedB2
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpMonoB1One
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpB1Sym
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.ReadingSetupReflBlocks

@[expose] public section

/-!
# Shared chain lemma of the B1 border-robot steps

One proof of the chain lemma used by `fixed_b1_one_forward` and `fixed_b1_one_backward`
([Flocchini2013Ring] Lemmas 3.1–3.5, pp. 10–13).

| Source item | Lean | Status |
|---|---|---|
| A chain of linked robots that stay, with empty link interiors, stays linked | `dup_fob_chain` | PROVED |
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

open MobilityMatters.Assemble.GraphRobots

/-- Robots `a, …, a + m` linked in `g`, all occupied in `g'` with empty link interiors, are
consecutive and linked in `g'` when the interdistance is unchanged. -/
theorem dup_fob_chain (n : ℕ) (g g' : ℕ → ℕ) (hK : 0 < kk n g) (hk2' : 2 ≤ kk n g')
    (hd : dmin n g' = dmin n g) (hdpos : 0 < dmin n g) (a m : ℕ)
    (hl : ∀ v < m, link n g (a + v) = true)
    (hocc : ∀ u ≤ m, 0 < g' (pj n g (a + u)))
    (hemp : ∀ v < m, ∀ t, 0 < t → t < dmin n g → g' (fw n (pj n g (a + v)) t) = 0) :
    ∀ u ≤ m, pj n g' ((occ n g').idxOf (pj n g a) + u) = pj n g (a + u) ∧
      (u < m → link n g' ((occ n g').idxOf (pj n g a) + u) = true) := by
  have hK' : 0 < kk n g' := by omega
  have h0 : 0 < g' (pj n g a) := by simpa using hocc 0 (Nat.zero_le _)
  have base : pj n g' ((occ n g').idxOf (pj n g a)) = pj n g a :=
    (fxb2_pj_idx n g' _ (pj_occupied n g hK a).1 h0).1
  have step : ∀ u < m, pj n g' ((occ n g').idxOf (pj n g a) + u) = pj n g (a + u) →
      pj n g' ((occ n g').idxOf (pj n g a) + u + 1) = pj n g (a + u + 1) ∧
        link n g' ((occ n g').idxOf (pj n g a) + u) = true := by
    intro u hu ih
    have hgap : gap n g (a + u) = dmin n g := by simpa [link] using hl u hu
    have hfw := b2_fw_gap n g hK (a + u)
    rw [hgap] at hfw
    obtain ⟨hg1, hg2⟩ := fxb2_succ n g' hk2' (pj n g (a + u)) (dmin n g)
      (pj_occupied n g hK _).1 (hocc u hu.le) hdpos
      (fun t ht0 ht => hemp u hu t ht0 ht) (by rw [hfw]; exact hocc (u + 1) hu)
    have hJ : pj n g' ((occ n g').idxOf (pj n g (a + u))) = pj n g (a + u) :=
      (fxb2_pj_idx n g' _ (pj_occupied n g hK _).1 (hocc u hu.le)).1
    have hm := b2_pj_inj n g' hK' _ _ (hJ.trans ih.symm)
    refine ⟨?_, ?_⟩
    · rw [exc_pj_congr n g' _ _ (fxb2_succ_mod _ _ _ hm.symm), hg2, hfw]
    · rw [exc_link_congr n g' _ _ hm.symm]
      simp [link, hg1, hd]
  have hpos : ∀ u ≤ m, pj n g' ((occ n g').idxOf (pj n g a) + u) = pj n g (a + u) := by
    intro u
    induction u with
    | zero => intro _; exact base
    | succ u ih =>
      intro hu
      rw [← Nat.add_assoc, ← Nat.add_assoc]
      exact (step u (by omega) (ih (by omega))).1
  intro u hu
  exact ⟨hpos u hu, fun h => (step u h (hpos u hu)).2⟩

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams
